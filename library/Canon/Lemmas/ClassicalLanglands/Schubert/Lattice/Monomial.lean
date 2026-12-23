/-
Monomial lattices, torus points and root points in a weight basis.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WeightRep
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Iwahori

/-!
# Monomial lattices and weights

In a weight basis a torus point is diagonal, a translation carries the standard lattice to a
monomial one, and a root point only mixes weights differing by multiples of the root.  The window
of a monomial lattice is a coordinate subspace.

## Main definitions

* `LaurentSeries.monomial`: monomial lattices.
* `HopfAlgebra.WeightRep.exps`: the exponents of the lattice of a translation.

## Main results

* `LaurentSeries.finrank_window_monomial`: the codimension of its window.
* `HopfAlgebra.WeightRep.lattice_tpow`: the lattice of a translation.
* `HopfAlgebra.WeightRep.exists_mat_x`: the entries of a root point.
* `HopfAlgebra.WeightRep.exps_injective`: the exponents determine the coweight.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open scoped Matrix

universe u

namespace LaurentSeries

variable {k : Type*} [Field k] {n : ℕ}

/-- The lattice with entries of orders at least `a i`. -/
def monomial (a : Fin n → ℤ) : Submodule k (Fin n → LaurentSeries k) where
  carrier := {v | ∀ i, v i ∈ degreeGE (a i)}
  add_mem' hv hw i := add_mem (hv i) (hw i)
  zero_mem' _ := zero_mem _
  smul_mem' c v hv i j hj := by simp [mem_degreeGE.1 (hv i) j hj]

/-- Membership in a monomial lattice. -/
theorem mem_monomial {a : Fin n → ℤ} {v : Fin n → LaurentSeries k} :
    v ∈ monomial a ↔ ∀ i, v i ∈ degreeGE (a i) :=
  Iff.rfl

/-- Bounded exponents give a lattice in the band. -/
theorem inBand_monomial {a : Fin n → ℤ} {N : ℕ} (h : ∀ i, -(N : ℤ) ≤ a i ∧ a i ≤ N) :
    InBand N (monomial a : Submodule k (Fin n → LaurentSeries k)) :=
  ⟨fun _ hv i => degreeGE_anti (h i).2 (hv i), fun _ hv i => degreeGE_anti (h i).1 (hv i)⟩

/-- The positions of the window outside a monomial lattice. -/
def outside (N : ℕ) (a : Fin n → ℤ) : Finset (Fin n × Fin (2 * N)) :=
  Finset.univ.filter fun p => (p.2 : ℤ) - N < a p.1

/-- Sums over the positions outside a monomial lattice. -/
theorem sum_outside {A : Type*} [AddCommMonoid A] {N : ℕ} {a : Fin n → ℤ}
    (h : ∀ i, -(N : ℤ) ≤ a i ∧ a i ≤ N) (f : Fin n → A) :
    ∑ p ∈ outside N a, f p.1 = ∑ i, (a i + N).toNat • f i := by
  rw [outside, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle : (a i + N).toNat ≤ 2 * N := by have := h i; omega
  simp only
  rw [← Finset.sum_filter, Finset.sum_const]
  conv_rhs => rw [← min_eq_right hle, ← Fin.card_filter_val_lt]
  exact congrArg (· • f i) (congrArg Finset.card
    (Finset.filter_congr fun j _ => by have := h i; omega))

/-- The number of positions outside a monomial lattice. -/
theorem card_outside {N : ℕ} {a : Fin n → ℤ} (h : ∀ i, -(N : ℤ) ≤ a i ∧ a i ≤ N) :
    ((outside N a).card : ℤ) = n * N + ∑ i, a i := by
  rw [Finset.card_eq_sum_ones, sum_outside h (fun _ => 1)]
  simp only [smul_eq_mul, mul_one]
  rw [Nat.cast_sum, Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg
    (show (0 : ℤ) ≤ a i + N by have := h i; omega), Finset.sum_add_distrib]
  simp [add_comm]

/-- The window of a monomial lattice is a coordinate subspace. -/
theorem mem_window_monomial {N : ℕ} {a : Fin n → ℤ} (h : ∀ i, -(N : ℤ) ≤ a i ∧ a i ≤ N)
    {x : Fin n × Fin (2 * N) → k} :
    x ∈ bandWindow N (monomial a) ↔ ∀ p ∈ outside N a, x p = 0 := by
  simp only
      [bandWindow, Submodule.mem_comap, mem_monomial, mem_degreeGE, outside, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun hx p hp => ?_, fun hx i m hm => ?_⟩
  · rw [← congr_fun (truncate_windowVec x) p]
    exact hx p.1 _ hp
  · rcases lt_or_ge m (-N : ℤ) with h' | h'
    · exact coeff_windowVec_of_not_mem x i (Or.inl h')
    · have := h i
      have hj : (m + N).toNat < 2 * N := by omega
      have h0 := hx (i, ⟨(m + N).toNat, hj⟩) (by simp only; omega)
      rw [← congr_fun (truncate_windowVec x) (i, ⟨(m + N).toNat, hj⟩)] at h0
      simp only [truncate, LinearMap.coe_mk, AddHom.coe_mk] at h0
      rwa [show (((m + N).toNat : ℕ) : ℤ) - N = m by omega] at h0

/-- The codimension of the window of a monomial lattice. -/
theorem finrank_window_monomial {N : ℕ} {a : Fin n → ℤ} (h : ∀ i, -(N : ℤ) ≤ a i ∧ a i ≤ N) :
    Module.finrank k ((Fin n × Fin (2 * N) → k) ⧸ bandWindow N (monomial a : Submodule k _)) =
      (outside N a).card := by
  have hker : bandWindow N (monomial a) =
      LinearMap.ker (LinearMap.funLeft k k ((↑) : outside N a → Fin n × Fin (2 * N))) := by
    ext x
    rw [mem_window_monomial h, LinearMap.mem_ker]
    exact ⟨fun hx => funext fun p => hx p.1 p.2, fun hx p hp => congr_fun hx ⟨p, hp⟩⟩
  rw [hker, (LinearMap.quotKerEquivOfSurjective _
    (LinearMap.funLeft_surjective_of_injective k k _ Subtype.val_injective)).finrank_eq,
    Module.finrank_pi, Fintype.card_coe]

end LaurentSeries

namespace HopfAlgebra.WeightRep

open LaurentSeries

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)

/-- The exponents of the lattice of a translation. -/
def exps (y : Y) : Fin n → ℤ := fun i => D.P.toLinearMap (V.χ i) y

/-- The exponents are additive. -/
theorem exps_add (y z : Y) : V.exps (y + z) = V.exps y + V.exps z :=
  funext fun _ => map_add _ _ _

/-- A torus point is diagonal. -/
theorem mat_tor {R : Type*} [CommRing R] [Algebra k R] (t : Multiplicative X →* R) :
    V.mat (D.tor t) = Matrix.diagonal fun i => t (ofAdd (V.χ i)) := by
  ext i j
  change AddMonoidAlgebra.lift k R X t (D.torus (V.c i j)) = _
  rw [V.torus_c, Matrix.diagonal_apply]
  split_ifs
  · rw [AddMonoidAlgebra.lift_single, one_smul]
  · rw [map_zero]

/-- The matrix of a translation. -/
theorem mat_tpow (y : Y) :
    V.mat (D.tpow (ofAdd y)) = Matrix.diagonal fun i => HahnSeries.single (V.exps y i) 1 := by
  rw [show D.tpow (ofAdd y) = D.tor (cocharacterPoint (D.P.toLinearMap.flip y) (unitT k)) from rfl,
    mat_tor]
  congr 1
  funext i
  exact coe_unitT_zpow _

/-- The lattice of a translation is monomial. -/
theorem lattice_tpow (y : Y) : V.lattice (D.tpow (ofAdd y)) = monomial (V.exps y) := by
  ext v
  rw [V.mem_lattice, ← map_inv, ← ofAdd_neg, mat_tpow, mem_monomial, mem_bound]
  refine forall_congr' fun i => ?_
  rw [Matrix.mulVec_diagonal, mem_degreeGE, mem_degreeGE]
  have hexp : V.exps (-y) i = -V.exps y i := map_neg _ _
  simp only [HahnSeries.coeff_single_mul, one_mul, hexp, sub_neg_eq_add]
  exact ⟨fun h m hm => by simpa using h (m - V.exps y i) (by omega),
    fun h m hm => h _ (by omega)⟩

/-- The degree of a translation. -/
theorem degree_tpow (y : Y) : V.degree (D.tpow (ofAdd y)) = ∑ i, V.exps y i := by
  classical
  rw [degree, mat_tpow, Matrix.det_diagonal]
  have h : ∀ s : Finset (Fin n), ∏ i ∈ s, HahnSeries.single (V.exps y i) (1 : k) =
      HahnSeries.single (∑ i ∈ s, V.exps y i) 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, HahnSeries.single_mul_single, mul_one]
  rw [h, HahnSeries.order_single one_ne_zero]

/-- The entries of a root point are monomials in the parameter, of weight a multiple of the
root, and the diagonal ones are `1`. -/
theorem exists_mat_x [NeZero (2 : k)] (i : ι) (l m : Fin n) :
    ∃ P : Polynomial k, (∀ (R : Type u) [CommRing R] [Algebra k R] (r : R),
      V.mat (D.x i r) l m = Polynomial.aeval r P) ∧
      (∀ p, P.coeff p ≠ 0 → V.χ l - V.χ m = (p : ℤ) • D.P.root i) ∧
      P.coeff 0 = if l = m then 1 else 0 := by
  classical
  refine ⟨D.root i (V.c l m), fun R _ _ r => rfl, fun p hp => ?_, ?_⟩
  · have h := congrArg (fun g => V.mat g l m)
      (eq_mul_inv_iff_mul_eq.1
          (D.tor_x (AddMonoidAlgebra.of k X) i (1 : AddMonoidAlgebra k X)).symm)
    simp only [mat_mul, mat_tor, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    have hx : ∀ r : AddMonoidAlgebra k X,
        V.mat (D.x i r) l m = Polynomial.aeval r (D.root i (V.c l m)) := fun r => rfl
    rw [hx, hx, mul_one] at h
    simp only [Polynomial.aeval_eq_sum_range, AddMonoidAlgebra.of_apply, toAdd_ofAdd,
      AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.smul_single', Finset.sum_mul,
      Finset.mul_sum] at h
    have h2 := congrArg (fun f => f.coeff (p • D.P.root i + V.χ m)) h
    have hinj : ∀ q : ℕ, q • D.P.root i + V.χ m = p • D.P.root i + V.χ m → q = p := by
      intro q hq
      by_contra hne
      have h3 : ((q : ℤ) - p) • D.P.root i = 0 := by
        rw [sub_smul, natCast_zsmul, natCast_zsmul, sub_eq_zero]
        exact add_right_cancel hq
      obtain ⟨φ, hφ⟩ := D.exists_addMonoidHom_ne_zero _ (D.P.ne_zero i)
      have h4 := congrArg φ h3
      rw [map_zsmul, map_zero, smul_eq_mul] at h4
      exact hφ ((mul_eq_zero.1 h4).resolve_left (by omega))
    by_contra hne
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h2
    rw [Finset.sum_eq_single p (fun q _ hq => if_neg fun he => hq (hinj q he))
      (fun hp' =>
          absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hp)))
        hp'), if_pos rfl] at h2
    refine hp (h2.trans (Finset.sum_eq_zero fun q _ => if_neg fun he => hne ?_))
    rw [natCast_zsmul, sub_eq_iff_eq_add]
    simpa using he
  · have h := congrArg (fun g => V.mat g l m) (D.x_zero (R := k) i)
    simp only [mat_one, Matrix.one_apply] at h
    rw [← h]
    change _ = Polynomial.aeval (0 : k) (D.root i (V.c l m))
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
    rfl

variable [Finite ι] [D.P.IsReduced]

/-- The exponents determine the coweight. -/
theorem exps_injective (b : D.P.Base) (hsurj : Function.Surjective D.torus) :
    Function.Injective V.exps := by
  intro x y hxy
  have hlat : V.lattice (D.tpow (ofAdd x)) = V.lattice (D.tpow (ofAdd y)) := by
    rw [V.lattice_tpow, V.lattice_tpow, hxy]
  have h2 := V.lattice_eq_iff.1 hlat
  rw [← mul_one (D.tpow (ofAdd x))⁻¹] at h2
  exact D.eq_of_tpow_mul_mem_range b hsurj (one_mem _) h2

end HopfAlgebra.WeightRep
