/-
Lattices near the translate of the standard one by a polynomial loop.
-/
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.CosetLattice
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Lift
import Canon.Lemmas.ClassicalLanglands.LoopQuotient.LaurentLoops
import Canon.Lemmas.LanglandsSatake.Graph.InvariantCriterion
import Mathlib.RingTheory.Nakayama

/-!
# The open cell of the affine Grassmannian

A lattice over `A((t))` that at one point of `Spec A` is the standard one has, near this point, a
frame whose matrix is the identity plus terms of negative degree.  If the lattice is admissible for
a group, this matrix is a point of the group over the polynomials in `t⁻¹`.  So a lattice that at
one point is the translate of the standard one by a polynomial loop is so near this point.

## Main definitions

* `HopfAlgebra.PolynomialLoop.polarHom`: polynomials in `t⁻¹` as Laurent polynomials.
* `HopfAlgebra.PolynomialLoop.loopLattice`: the translate of the standard lattice by a polynomial
  loop.

## Main results

* `HopfAlgebra.PolynomialLoop.exists_polarFrame`: the frame.
* `HopfAlgebra.PolynomialLoop.exists_polarPoint`: its matrix is a point of the group.
* `HopfAlgebra.PolynomialLoop.exists_loopLattice_near`: polynomial loops near a point.
-/

noncomputable section

open Matrix PowerSeries LaurentSeries

universe u

namespace HopfAlgebra.PolynomialLoop

section Frame

variable {k A κ : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing κ] [Algebra k κ]
  (ε : A →ₐ[k] κ) {n m : ℕ} {v φ : Fin m → Fin n → LaurentSeries A}

/-- Finitely many series have bounded poles. -/
theorem exists_coeff_eq_zero {ι : Type*} [Finite ι] (r : ι → LaurentSeries A) :
    ∃ N : ℕ, ∀ i, ∀ d : ℤ, d < -N → (r i).coeff d = 0 := by
  have := Fintype.ofFinite ι
  refine ⟨∑ i, (r i).order.natAbs, fun i d hd => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
  have : (r i).order.natAbs ≤ ∑ i, (r i).order.natAbs :=
    Finset.single_le_sum (f := fun i => (r i).order.natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

/-- The coefficients of a multiple by a power of `t`. -/
theorem coeff_X_pow_smul (N : ℕ) (r : LaurentSeries A) (d : ℤ) :
    ((X ^ N : A⟦X⟧) • r).coeff d = r.coeff (d - N) := by
  rw [Algebra.smul_def]
  change (HahnSeries.ofPowerSeries ℤ A (X ^ N) * r).coeff d = _
  rw [HahnSeries.ofPowerSeries_X_pow, ← sub_add_cancel d (N : ℤ), HahnSeries.coeff_single_mul_add,
    one_mul, add_sub_cancel_right]

/-- The coefficients of a multiple by a constant. -/
theorem coeff_C_smul (c : A) (r : LaurentSeries A) (d : ℤ) :
    ((C c : A⟦X⟧) • r).coeff d = c * r.coeff d := by
  rw [Algebra.smul_def]
  change (HahnSeries.ofPowerSeries ℤ A (C c) * r).coeff d = _
  rw [HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

/-- The terms of degree at least zero. -/
def plusPart (r : LaurentSeries A) : A⟦X⟧ :=
  PowerSeries.mk fun n => r.coeff n

/-- The coefficients of the terms of degree at least zero. -/
theorem coeff_plusPart (r : LaurentSeries A) (d : ℤ) :
    (algebraMap A⟦X⟧ (LaurentSeries A) (plusPart r)).coeff d = if 0 ≤ d then r.coeff d else 0 := by
  refine (PowerSeries.coeff_coe _ d).trans ?_
  split_ifs with h₁ h₂ h₂
  · omega
  · rfl
  · rw [plusPart, PowerSeries.coeff_mk, Int.natAbs_of_nonneg h₂]
  · omega

/-- **Frames near the standard lattice**: if the covectors of a resolution of the identity are
integral at a point of the base, the lattice of its vectors has, up to a function that is one at
this point, the standard frame modulo terms of negative degree. -/
theorem exists_polarFrame (hres : ∑ a, vecMulVec (v a) (φ a) = 1)
    (hφ : ∀ a i, ∀ d : ℤ, d < 0 → ε ((φ a i).coeff d) = 0) :
    ∃ f : A, ε f = 1 ∧ ∀ j, ∃ w ∈ Submodule.span A⟦X⟧ (Set.range v), ∀ i, ∀ d : ℤ, 0 ≤ d →
      (w i).coeff d = if i = j ∧ d = 0 then f else 0 := by
  classical
  set Λ := Submodule.span A⟦X⟧ (Set.range v)
  -- vectors of the lattice with the standard frame as values at the point
  let w : Fin n → Fin n → LaurentSeries A := fun i => ∑ a, plusPart (φ a i) • v a
  have hw : ∀ i, w i ∈ Λ := fun i =>
    sum_mem fun a _ => Λ.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩)
  have hwε : ∀ i l (d : ℤ), ε ((w i l).coeff d) = if l = i ∧ d = 0 then 1 else 0 := fun i l d => by
    have hplus : ∀ a, mapCoeffAlgHom ε (algebraMap A⟦X⟧ A⸨X⸩ (plusPart (φ a i))) =
        mapCoeffAlgHom ε (φ a i) := fun a => HahnSeries.ext (funext fun e => by
      rw [coeff_mapCoeffAlgHom, coeff_mapCoeffAlgHom, coeff_plusPart]
      split_ifs with he
      · rfl
      · rw [map_zero, hφ a i e (not_le.1 he)])
    have h := congrArg (mapCoeffAlgHom ε) (congrFun (congrFun hres l) i)
    rw [Matrix.sum_apply, map_sum] at h
    have h' : mapCoeffAlgHom ε (w i l) = mapCoeffAlgHom ε ((1 : Matrix _ _ A⸨X⸩) l i) := by
      rw [← h, show w i l = ∑ a, (plusPart (φ a i) • v a) l from Finset.sum_apply _ _ _, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.smul_apply, Algebra.smul_def, map_mul, hplus, vecMulVec_apply, map_mul, mul_comm]
    rw [← coeff_mapCoeffAlgHom, h', coeff_mapCoeffAlgHom, Matrix.one_apply]
    split_ifs with h₁ h₂ h₂
    · rw [h₂.2, HahnSeries.coeff_one, if_pos rfl, map_one]
    · rw [HahnSeries.coeff_one, if_neg fun h => h₂ ⟨h₁, h⟩, map_zero]
    · exact absurd h₂.1 h₁
    · rw [HahnSeries.coeff_zero, map_zero]
  obtain ⟨N, hN⟩ := exists_coeff_eq_zero fun p : Fin m × Fin n => φ p.1 p.2
  -- the coefficients of degree between zero and `N`
  let P : Submodule A (Fin n × Fin (N + 1) → A) :=
    { carrier := {y | ∃ w ∈ Λ, ∀ p, (w p.1).coeff (p.2 : ℕ) = y p}
      add_mem' := by
        rintro _ _ ⟨w, hw, h⟩ ⟨w', hw', h'⟩
        exact ⟨w + w', add_mem hw hw', fun p => by simp [h, h']⟩
      zero_mem' := ⟨0, zero_mem _, fun p => by simp⟩
      smul_mem' := by
        rintro c _ ⟨w, hw, h⟩
        exact ⟨(C c : A⟦X⟧) • w, Λ.smul_mem _ hw, fun p => by
          rw [Pi.smul_apply, coeff_C_smul, h, Pi.smul_apply, smul_eq_mul]⟩ }
  have hP : ⊤ ≤ P ⊔ RingHom.ker ε • (⊤ : Submodule A (Fin n × Fin (N + 1) → A)) := fun y _ => by
    rw [pi_eq_sum_univ y]
    refine sum_mem fun p _ => Submodule.smul_mem _ _ ?_
    let y' : Fin n × Fin (N + 1) → A := fun q => (w p.1 q.1).coeff ((q.2 : ℕ) - (p.2 : ℕ) : ℤ)
    have hy' : y' ∈ P := ⟨(X ^ (p.2 : ℕ) : A⟦X⟧) • w p.1, Λ.smul_mem _ (hw _), fun q => by
      rw [Pi.smul_apply, coeff_X_pow_smul]⟩
    rw [← add_sub_cancel y' fun q => if p = q then (1 : A) else 0]
    refine add_mem (Submodule.mem_sup_left hy') (Submodule.mem_sup_right ?_)
    rw [pi_eq_sum_univ ((fun q => if p = q then (1 : A) else 0) - y')]
    refine sum_mem fun q _ => Submodule.smul_mem_smul ?_ trivial
    rw [RingHom.mem_ker, Pi.sub_apply, map_sub, hwε, sub_eq_zero]
    simp only [Prod.ext_iff, Fin.ext_iff, eq_comm (a := p.1), sub_eq_zero, Nat.cast_inj,
      eq_comm (a := (p.2 : ℕ))]
    split_ifs <;> simp
  obtain ⟨f, hf, hfP⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Module.Finite.fg_top (R := A) (M := Fin n × Fin (N + 1) → A)) le_top hP
  refine ⟨f, ?_, fun j => ?_⟩
  · rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hf
    exact hf
  -- a vector with the right coefficients up to degree `N`, and its tail
  obtain ⟨w', hw', hwf⟩ := hfP (Submodule.smul_mem_pointwise_smul
    (fun p => if p = (j, 0) then 1 else 0) f ⊤ trivial)
  let u : Fin n → A⸨X⸩ := fun i => (X ^ (N + 1) : A⟦X⟧) •
    algebraMap A⟦X⟧ A⸨X⸩ (PowerSeries.mk fun d => (w' i).coeff (d + (N + 1) : ℕ))
  have hu : u ∈ Λ := by
    have hexp : u = ∑ a, (φ a ⬝ᵥ u) • v a := by
      conv_lhs => rw [← Matrix.one_mulVec u, ← hres, Matrix.sum_mulVec]
      simp [Matrix.vecMulVec_mulVec]
    rw [hexp]
    refine sum_mem fun a _ => ?_
    obtain ⟨s, hs⟩ : φ a ⬝ᵥ u ∈ (algebraMap A⟦X⟧ A⸨X⸩).range := sum_mem fun i _ => by
      rw [mul_smul_comm, ← smul_mul_assoc]
      refine mul_mem (mem_range_algebraMap_iff.2 fun d hd => ?_) ⟨_, rfl⟩
      rw [coeff_X_pow_smul]
      exact hN (a, i) _ (by push_cast; omega)
    rw [← hs, algebraMap_smul]
    exact Λ.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩)
  refine ⟨w' - u, sub_mem hw' hu, fun i d hd => ?_⟩
  have hud : (u i).coeff d = if d ≤ N then 0 else (w' i).coeff d := by
    rw [coeff_X_pow_smul]
    refine (PowerSeries.coeff_coe _ _).trans ?_
    split_ifs with h₁ h₂ h₂
    · rfl
    · push_cast at h₁; omega
    · push_cast at h₁; omega
    · rw [PowerSeries.coeff_mk, Nat.cast_add, Int.natAbs_of_nonneg (not_lt.1 h₁)]
      congr 1
      ring
  rw [Pi.sub_apply, HahnSeries.coeff_sub, hud]
  split_ifs with h₁ h₂ h₂
  · obtain ⟨rfl, rfl⟩ := h₂
    simpa using hwf (i, 0)
  · obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    have h := hwf (i, ⟨e, by omega⟩)
    rw [Pi.smul_apply, if_neg fun he => h₂ ⟨congrArg Prod.fst he, by
      exact_mod_cast congrArg (fun q : Fin n × Fin (N + 1) => (q.2 : ℕ)) he⟩, smul_zero] at h
    rw [sub_zero]
    exact h
  · omega
  · exact sub_self _

end Frame

section Polar

open Polynomial LaurentPolynomial

variable (k : Type*) [CommRing k] (B : Type*) [CommRing B] [Algebra k B]

/-- Polynomials in `t⁻¹` as Laurent polynomials. -/
def polarHom : B[X] →ₐ[k] B[T;T⁻¹] :=
  ((LaurentPolynomial.invert (R := B)).toAlgHom.restrictScalars k).comp (laurentPolynomialHom k B)

variable {B}

/-- The coefficients of a polynomial in `t⁻¹`. -/
theorem coeff_polarHom (p : B[X]) (d : ℤ) :
    (laurentSeriesHom k B (polarHom k B p)).coeff d = if d ≤ 0 then p.coeff d.natAbs else 0 := by
  rw [coeff_laurentSeriesHom]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> simp
  | monomial n r =>
    change (LaurentPolynomial.invert (toLaurent (monomial n r))).coeff d = _
    rw [LaurentPolynomial.invert_apply, toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Polynomial.coeff_monomial]
    split_ifs <;> first | rfl | omega

/-- A series without terms of positive degree is a polynomial in `t⁻¹`. -/
theorem exists_polarHom_eq {r : LaurentSeries B} (hr : ∀ d : ℤ, 0 < d → r.coeff d = 0) :
    ∃ p, laurentSeriesHom k B (polarHom k B p) = r := by
  obtain ⟨N, hN⟩ := exists_coeff_eq_zero fun _ : Unit => r
  refine ⟨∑ e ∈ Finset.range (N + 1), monomial e (r.coeff (-e)),
    HahnSeries.ext (funext fun d => ?_)⟩
  simp only [coeff_polarHom, finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with h₁ h₂
  · rw [Int.natCast_natAbs, abs_of_nonpos h₁, neg_neg]
  · exact (hN () d (by omega)).symm
  · exact (hr d (by omega)).symm

end Polar

section Cell

open Polynomial LaurentPolynomial GeneralLinearQuotient Module.GeneralLinearBasis WithConv

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Values of functions on invertible matrices are natural. -/
theorem map_points_symm {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
    {n : ℕ} (f : S →ₐ[k] S') (U : (Matrix (Fin n) (Fin n) S)ˣ) (U' : (Matrix (Fin n) (Fin n) S')ˣ)
    (hU : ∀ i j, f (U.val i j) = U'.val i j) (b : CoordRing k n) :
    f ((points k n S).symm U b) = (points k n S').symm U' b := by
  refine DFunLike.congr_fun (GeneralLinearQuotient.algHom_ext (f := f.comp ((points k n S).symm U))
    (g := (points k n S').symm U') fun i j => ?_) b
  exact (congrArg f (points_symm_apply (k := k) _ U false i j)).trans
    ((hU i j).trans (points_symm_apply (k := k) _ U' false i j).symm)

variable {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)

/-- The value at the identity matrix is that of the restriction to the subgroup at the unit. -/
theorem points_symm_one {S : Type u} [CommRing S] [Algebra k S] (b : CoordRing k n) :
    (points k n S).symm 1 b = algebraMap k S (Coalgebra.counit (restriction hc b)) := by
  have h : (points k n S).symm 1 = (Algebra.ofId k S).comp
      ((Bialgebra.counitAlgHom k H).comp (restriction hc)) :=
    GeneralLinearQuotient.algHom_ext fun i j => by
      refine (points_symm_apply (k := k) S 1 false i j).trans ?_
      have h1 : restriction hc (entry k n i j) = c i j :=
        (points_symm_apply (k := k) _ _ false i j).trans rfl
      simp [h1, hc.2, Matrix.one_apply, apply_ite (Algebra.ofId k S)]
  exact DFunLike.congr_fun h b

variable (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
  {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) [Algebra.Smooth k H]
  {B : Type u} [CommRing B] [Algebra k B]
include hc hgen hμ

/-- **The open cell**: near a translate `γ B⟦t⟧ⁿ` of the standard lattice, the frame of an
admissible lattice without terms of positive degree is the matrix of a point of the group over
`B[t⁻¹]`. -/
theorem exists_polarPoint {Λ : Submodule B⟦X⟧ (Fin n → B⸨X⸩)} (hΛ : IsFrameLattice Λ)
    (hadm : IsAdmissible k c Λ) (γ : H →ₐ[k] B⸨X⸩) (q p : Fin n → Fin n → B⸨X⸩)
    (hq : ∀ j, q j ∈ Λ) (hp : ∀ i, p i ∈ dualFrame B⟦X⟧ Λ)
    (hq0 : ∀ j i (d : ℤ), 0 ≤ d →
      ((pointMatrix c (inversePoint γ) *ᵥ q j) i).coeff d = if i = j ∧ d = 0 then 1 else 0)
    (hp0 : ∀ i j (d : ℤ), 0 ≤ d →
      ((p i ᵥ* pointMatrix c γ) j).coeff d = if j = i ∧ d = 0 then 1 else 0) :
    (∀ i j, p i ⬝ᵥ q j = if i = j then 1 else 0) ∧ ∃ g : H →ₐ[k] B[X], ∀ i j,
      laurentSeriesHom k B (polarHom k B (g (c i j))) = (p i ᵥ* pointMatrix c γ) j := by
  choose U hU using fun i j => exists_polarHom_eq k (r := (pointMatrix c (inversePoint γ) *ᵥ q j) i)
    fun d hd => by rw [hq0 j i d hd.le, if_neg fun h => hd.ne' h.2]
  choose U' hU' using fun i j => exists_polarHom_eq k (r := (p i ᵥ* pointMatrix c γ) j)
    fun d hd => by rw [hp0 i j d hd.le, if_neg fun h => hd.ne' h.2]
  let θ : B[X] →ₐ[k] B⸨X⸩ := (laurentSeriesHom k B).comp (polarHom k B)
  have hθ : ∀ x (e : ℕ), (θ x).coeff (-e) = x.coeff e := fun x e => by
    refine (coeff_polarHom k x (-e)).trans ?_
    rw [if_pos (by omega), Int.natAbs_neg, Int.natAbs_natCast]
  have hU0 : ∀ i j, (U i j).coeff 0 = if i = j then 1 else 0 := fun i j => by
    rw [← hθ]
    refine (congrArg (fun r : B⸨X⸩ => r.coeff _) (hU i j)).trans ?_
    simpa using hq0 j i 0 le_rfl
  have hU'0 : ∀ i j, (U' i j).coeff 0 = if i = j then 1 else 0 := fun i j => by
    rw [← hθ]
    refine (congrArg (fun r : B⸨X⸩ => r.coeff _) (hU' i j)).trans ?_
    simpa [eq_comm] using hp0 i j 0 le_rfl
  -- the two frames are inverse to each other
  have hpq : ∀ i j, θ (∑ l, U' i l * U l j) = p i ⬝ᵥ q j := fun i j => by
    rw [map_sum]
    refine (Finset.sum_congr rfl fun l _ => (map_mul θ _ _).trans
      (congrArg₂ (· * ·) (hU' i l) (hU l j))).trans ?_
    change p i ᵥ* pointMatrix c γ ⬝ᵥ pointMatrix c (inversePoint γ) *ᵥ q j = _
    rw [← dotProduct_mulVec, mulVec_mulVec, pointMatrix_mul_inv hc, one_mulVec]
  have hmul : (Matrix.of U' : Matrix _ _ B[X]) * Matrix.of U = 1 := by
    ext i j e
    rw [Matrix.mul_apply, Matrix.one_apply]
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp only [Matrix.of_apply, finsetSum_coeff, mul_coeff_zero, hU0, hU'0]
      split_ifs with h <;> simp [h]
    · rw [← hθ]
      refine (congrArg (fun r : B⸨X⸩ => r.coeff _) (hpq i j)).trans ?_
      rw [mem_range_algebraMap_iff.1 (hp i _ (hq j)) _ (by omega)]
      split_ifs
      · rw [Polynomial.coeff_one, if_neg he.ne']
      · simp
  let W : (Matrix (Fin n) (Fin n) B[X])ˣ :=
    ⟨Matrix.of U', Matrix.of U, hmul, mul_eq_one_comm.1 hmul⟩
  obtain ⟨B', _, _, φ, hflat, -, g', hg'⟩ := exists_fppf_pointLattice hμ hc hgen hadm hΛ
  have hgen' : Algebra.adjoin k (⋃ i, ⋃ j, ({c i j, HopfAlgebra.antipode k (c i j)} : Set H)) = ⊤ :=
    eq_top_iff.2 (hgen.ge.trans (Algebra.adjoin_mono (by
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simp only [Set.mem_iUnion]
      exact ⟨i, j, Or.inl rfl⟩)))
  obtain ⟨g, hg⟩ := exists_pointMatrix_of_invariant hc hμ hgen' W fun b hb hb0 => by
    set x := (points k n B[X]).symm W b
    -- locally the frame differs from a point of the group by a matrix of power series
    let ψ : B⸨X⸩ →ₐ[k] B'⸨X⸩ := mapCoeffAlgHom φ
    let W' : (Matrix (Fin n) (Fin n) B'⸨X⸩)ˣ :=
      Units.map (ψ.comp θ).toRingHom.mapMatrix.toMonoidHom W
    let r : H →ₐ[k] B'⸨X⸩ := (toConv (inversePoint (ψ.comp γ)) * toConv g').ofConv
    have hx : (ψ.comp θ) x ∈ (algebraMap B'⟦X⟧ B'⸨X⸩).range := by
      rw [map_points_symm (ψ.comp θ) W W' (fun _ _ => rfl) b,
        ← apply_eq_of_mul_pointMatrix hc hb W' r]
      have hP : ∀ i j, ψ ∘ p i ⬝ᵥ (fun l => pointMatrix c g' l j) ∈
          (algebraMap B'⟦X⟧ B'⸨X⸩).range := fun i j =>
        comp_mem_dualFrame (mapCoeffAlgHom_mem_range φ) (hp i) _
          (hg' ▸ col_mem_pointLattice hc g' j)
      have hQ : ∀ i j, (pointMatrix c (inversePoint g') *ᵥ (ψ ∘ q j)) i ∈
          (algebraMap B'⟦X⟧ B'⸨X⸩).range := fun i j =>
        (hg' ▸ comp_mem_mapLattice ψ (hq j) : ψ ∘ q j ∈ pointLattice B'⟦X⟧ c g') i
      choose P hP using hP
      choose Q hQ using hQ
      have hPQ : (Matrix.of P : Matrix _ _ B'⟦X⟧) * Matrix.of Q = 1 := by
        ext1 i j
        refine FaithfulSMul.algebraMap_injective B'⟦X⟧ B'⸨X⸩ ?_
        rw [Matrix.mul_apply, map_sum]
        refine (Finset.sum_congr rfl fun l _ => (map_mul _ _ _).trans
          (congrArg₂ (· * ·) (hP i l) (hQ l j))).trans ?_
        change (ψ ∘ p i) ᵥ* pointMatrix c g' ⬝ᵥ pointMatrix c (inversePoint g') *ᵥ (ψ ∘ q j) = _
        rw [← dotProduct_mulVec, mulVec_mulVec, pointMatrix_mul_inv hc, one_mulVec]
        have h := congrArg ψ (hpq i j)
        rw [show ∑ l, U' i l * U l j = (1 : Matrix _ _ B[X]) i j from congrFun (congrFun hmul i) j,
          show ψ (p i ⬝ᵥ q j) = ψ ∘ p i ⬝ᵥ ψ ∘ q j by simp [dotProduct]] at h
        rw [← h, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      let V : (Matrix (Fin n) (Fin n) B'⟦X⟧)ˣ :=
        ⟨Matrix.of P, Matrix.of Q, hPQ, mul_eq_one_comm.1 hPQ⟩
      refine ⟨(points k n B'⟦X⟧).symm V b,
        map_points_symm (LaurentSeries.ofPowerSeriesAlgHom k B') V _ (fun i j => ?_) b⟩
      refine (hP i j).trans ?_
      have hr : (pointUnit hc r).val = pointMatrix c (inversePoint (ψ.comp γ)) * pointMatrix c g' :=
        pointMatrix_mul hc _ _
      have hrow : W'.val i = (ψ ∘ p i) ᵥ* pointMatrix c (ψ.comp γ) := funext fun l => by
        refine (congrArg ψ (hU' i l)).trans ?_
        simp only [vecMul, dotProduct, map_sum, map_mul]
        rfl
      rw [Units.val_mul, hr]
      change _ = (W'.val i ᵥ* (pointMatrix c (inversePoint (ψ.comp γ)) * pointMatrix c g')) j
      rw [hrow, vecMul_vecMul, ← Matrix.mul_assoc, pointMatrix_mul_inv hc, Matrix.one_mul]
      rfl
    refine Polynomial.ext fun e => ?_
    rw [Polynomial.coeff_zero]
    rcases Nat.eq_zero_or_pos e with rfl | he
    · have h := map_points_symm (evalAt k (0 : B)) W 1 (fun i j => by
        refine Eq.trans ?_ ((hU'0 i j).trans (Matrix.one_apply (i := i) (j := j)).symm)
        exact (Polynomial.coeff_zero_eq_aeval_zero (U' i j)).symm) b
      rw [points_symm_one hc, hb0, map_zero, map_zero] at h
      exact (Polynomial.coeff_zero_eq_aeval_zero x).trans h
    · have h := mem_range_algebraMap_iff.1 hx (-e) (by omega)
      have hinj : Function.Injective φ := hflat.injective
      refine hinj ((congrArg φ (hθ x e)).symm.trans (h.trans (map_zero φ).symm))
  refine ⟨fun i j => ?_, g, fun i j => (congrArg θ (congrFun (congrFun hg i) j)).trans (hU' i j)⟩
  rw [← hpq, show ∑ l, U' i l * U l j = (1 : Matrix _ _ B[X]) i j from congrFun (congrFun hmul i) j,
    Matrix.one_apply]
  split_ifs <;> simp

/-- An admissible lattice in the open cell of a loop is that of its product with a point over
`B[t⁻¹]`. -/
theorem exists_polarPoint_eq {Λ : Submodule B⟦X⟧ (Fin n → B⸨X⸩)} (hΛ : IsFrameLattice Λ)
    (hadm : IsAdmissible k c Λ) (γ : Points k H B⸨X⸩) (q p : Fin n → Fin n → B⸨X⸩)
    (hq : ∀ j, q j ∈ Λ) (hp : ∀ i, p i ∈ dualFrame B⟦X⟧ Λ)
    (hq0 : ∀ j i (d : ℤ), 0 ≤ d → ((pointMatrix c (inversePoint γ.val.ofConv) *ᵥ q j) i).coeff d =
      if i = j ∧ d = 0 then 1 else 0)
    (hp0 : ∀ i j (d : ℤ), 0 ≤ d → ((p i ᵥ* pointMatrix c γ.val.ofConv) j).coeff d =
      if j = i ∧ d = 0 then 1 else 0) :
    ∃ g : Points k H B[X], Λ = pointLattice B⟦X⟧ c
      (γ * pointsMap k H ((laurentSeriesHom k B).comp (polarHom k B)) g).val.ofConv := by
  obtain ⟨hpq, g, hg⟩ := exists_polarPoint hc hgen hμ hΛ hadm γ.val.ofConv q p hq hp hq0 hp0
  refine ⟨(Points.ofAlgHom k H g)⁻¹, ?_⟩
  set θ := (laurentSeriesHom k B).comp (polarHom k B)
  set δ := γ * pointsMap k H θ (Points.ofAlgHom k H g)⁻¹
  have hδ : δ⁻¹ = pointsMap k H θ (Points.ofAlgHom k H g) * γ⁻¹ := by
    simp only [δ, map_inv, _root_.mul_inv_rev, inv_inv]
  have hrow : ∀ i, pointMatrix c (inversePoint δ.val.ofConv) i = p i := fun i => by
    have h : pointMatrix c (inversePoint δ.val.ofConv) =
        pointMatrix c (θ.comp g) * pointMatrix c (inversePoint γ.val.ofConv) := by
      rw [← ofConv_val_inv hc hgen, hδ, ← ofConv_val_inv hc hgen]
      exact pointMatrix_mul hc _ _
    rw [h]
    change pointMatrix c (θ.comp g) i ᵥ* pointMatrix c (inversePoint γ.val.ofConv) = _
    rw [show pointMatrix c (θ.comp g) i = p i ᵥ* pointMatrix c γ.val.ofConv from funext (hg i),
      vecMul_vecMul, pointMatrix_mul_inv hc, vecMul_one]
  have hQ : (Matrix.of fun i j => q j i) * Matrix.of p = 1 :=
    mul_eq_one_comm.1 (Matrix.ext fun i j => (hpq i j).trans Matrix.one_apply.symm)
  refine le_antisymm (fun w hw i => ?_) fun w hw => ?_
  · change pointMatrix c (inversePoint δ.val.ofConv) i ⬝ᵥ w ∈ _
    rw [hrow]
    exact hp i w hw
  · have hexp : w = ∑ i, (p i ⬝ᵥ w) • q i := by
      conv_lhs => rw [← one_mulVec w, ← hQ, ← mulVec_mulVec]
      ext l
      simp [mulVec, dotProduct, mul_comm]
    rw [hexp]
    refine sum_mem fun i _ => ?_
    obtain ⟨s, hs⟩ := hw i
    rw [show (pointMatrix c (inversePoint δ.val.ofConv) *ᵥ w) i = p i ⬝ᵥ w by
      rw [← hrow]; rfl] at hs
    rw [← hs, algebraMap_smul]
    exact Λ.smul_mem _ (hq i)

end Cell

section Near

open Polynomial LaurentPolynomial WithConv

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} (c : Fin n → Fin n → H)

/-- The translate of the standard lattice by a polynomial loop. -/
def loopLattice {B : Type u} [CommRing B] [Algebra k B] (p : Points k H B[T;T⁻¹]) :
    Submodule B⟦X⟧ (Fin n → B⸨X⸩) :=
  pointLattice B⟦X⟧ c (pointsMap k H (laurentSeriesHom k B) p).val.ofConv

variable {c} (hc : FDComod.IsComatrix (k := k) c)
  (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
  {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) [Algebra.Smooth k H]
include hc hgen hμ

/-- **Polynomial loops near a point**: an admissible lattice that at a rational point of the base is
the translate of the standard one by a polynomial loop is so near this point. -/
theorem exists_loopLattice_near {A : Type u} [CommRing A] [Algebra k A] (ε : A →ₐ[k] k)
    {Λ : Submodule A⟦X⟧ (Fin n → A⸨X⸩)} (hΛ : IsFrameLattice Λ) (hadm : IsAdmissible k c Λ)
    (p₀ : Points k H k[T;T⁻¹]) (h₀ : mapLattice k⟦X⟧ (mapCoeffAlgHom ε) Λ = loopLattice c p₀) :
    ∃ f : A, ε f = 1 ∧ ∀ (B : Type u) [CommRing B] [Algebra k B] (φ : A →ₐ[k] B), IsUnit (φ f) →
      ∃ p : Points k H B[T;T⁻¹], mapLattice B⟦X⟧ (mapCoeffAlgHom φ) Λ = loopLattice c p := by
  set γ₀ := pointsMap k H (laurentSeriesHom k k) p₀ with hγ₀
  let γ : H →ₐ[k] A⸨X⸩ := (mapCoeffAlgHom (Algebra.ofId k A)).comp γ₀.val.ofConv
  obtain ⟨m, v, ξ, hv, hξ, hres⟩ := hΛ
  let v' : Fin m → Fin n → A⸨X⸩ := fun a => pointMatrix c (inversePoint γ) *ᵥ v a
  let ξ' : Fin m → Fin n → A⸨X⸩ := fun a => ξ a ᵥ* pointMatrix c γ
  have hres' : ∑ a, vecMulVec (v' a) (ξ' a) = 1 := by
    rw [← pointMatrix_inv_mul hc γ, ← Matrix.mul_one (pointMatrix c (inversePoint γ)), ← hres,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_vecMulVec, vecMulVec_mul]
  have hres'' : ∑ a, vecMulVec (ξ' a) (v' a) = 1 := by
    rw [← Matrix.transpose_one, ← hres', Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun a _ => (transpose_vecMulVec _ _).symm
  -- the lattice at the point
  have hε : (mapCoeffAlgHom ε).comp γ = γ₀.val.ofConv := AlgHom.ext fun x =>
    HahnSeries.ext (funext fun d => by simp [γ, Algebra.ofId_apply])
  have hξ' : ∀ a i, ∀ d : ℤ, d < 0 → ε ((ξ' a i).coeff d) = 0 := fun a i => by
    refine (mem_range_algebraMap_iff (x := mapCoeffAlgHom ε (ξ' a i))).1 ?_
    have h := comp_mem_dualFrame (mapCoeffAlgHom_mem_range ε) (hξ a)
      (fun l => pointMatrix c γ₀.val.ofConv l i) (by
        rw [h₀]; exact col_mem_pointLattice hc γ₀.val.ofConv i)
    convert h using 1
    simp only [ξ', vecMul, dotProduct, map_sum, map_mul, ← hε]
    rfl
  have hv' : ∀ a i, ∀ d : ℤ, d < 0 → ε ((v' a i).coeff d) = 0 := fun a i => by
    refine (mem_range_algebraMap_iff (x := mapCoeffAlgHom ε (v' a i))).1 ?_
    have h := (h₀ ▸ comp_mem_mapLattice (mapCoeffAlgHom ε) (hv a) :
      mapCoeffAlgHom ε ∘ v a ∈ loopLattice c p₀) i
    convert h using 1
    simp only [v', mulVec, dotProduct, map_sum, map_mul, ← hγ₀, ← hε]
    rfl
  obtain ⟨f₁, hf₁, hw⟩ := exists_polarFrame ε hres' hξ'
  obtain ⟨f₂, hf₂, hu⟩ := exists_polarFrame ε hres'' hv'
  choose w hw hw0 using hw
  choose u hu hu0 using hu
  have hV : ∀ x ∈ Submodule.span A⟦X⟧ (Set.range v'), pointMatrix c γ *ᵥ x ∈ Λ := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [mulVec_mulVec, pointMatrix_mul_inv hc, one_mulVec]
      exact hv a
    | zero => rw [mulVec_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mulVec_add]; exact add_mem hx hy
    | smul s x _ hx => rw [mulVec_smul]; exact Λ.smul_mem s hx
  have hV' : ∀ x ∈ Submodule.span A⟦X⟧ (Set.range ξ'),
      x ᵥ* pointMatrix c (inversePoint γ) ∈ dualFrame A⟦X⟧ Λ := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [vecMul_vecMul, pointMatrix_mul_inv hc, vecMul_one]
      exact hξ a
    | zero => rw [zero_vecMul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_vecMul]; exact add_mem hx hy
    | smul s x _ hx => rw [smul_vecMul]; exact Submodule.smul_mem _ s hx
  refine ⟨f₁ * f₂, by rw [map_mul, hf₁, hf₂, one_mul], fun B _ _ φ hφ => ?_⟩
  rw [map_mul] at hφ
  obtain ⟨⟨F₁, hF₁⟩, ⟨F₂, hF₂⟩⟩ := IsUnit.mul_iff.1 hφ
  let ψ : A⸨X⸩ →ₐ[k] B⸨X⸩ := mapCoeffAlgHom φ
  let γB : Points k H B⸨X⸩ := pointsMap k H (mapCoeffAlgHom (Algebra.ofId k B)) γ₀
  have hγB : γB.val.ofConv = ψ.comp γ := AlgHom.ext fun x =>
    HahnSeries.ext (funext fun d => (φ.commutes _).symm)
  let q : Fin n → Fin n → B⸨X⸩ := fun j =>
    (PowerSeries.C (↑F₁⁻¹ : B) : B⟦X⟧) • (ψ ∘ (pointMatrix c γ *ᵥ w j))
  let p : Fin n → Fin n → B⸨X⸩ := fun i =>
    (PowerSeries.C (↑F₂⁻¹ : B) : B⟦X⟧) • (ψ ∘ (u i ᵥ* pointMatrix c (inversePoint γ)))
  obtain ⟨g, hg⟩ := exists_polarPoint_eq hc hgen hμ (Λ := mapLattice B⟦X⟧ ψ Λ)
    (isFrameLattice_mapLattice (mapCoeffAlgHom_mem_range φ) ⟨m, v, ξ, hv, hξ, hres⟩)
    (hadm.map hv hξ hres hμ hc (mapCoeffAlgHom_mem_range φ)) γB q p
    (fun j => Submodule.smul_mem _ _ (comp_mem_mapLattice ψ (hV _ (hw j))))
    (fun i => Submodule.smul_mem _ _
      (comp_mem_dualFrame (mapCoeffAlgHom_mem_range φ) (hV' _ (hu i))))
    (fun j i d hd => by
      have h : (pointMatrix c (inversePoint γB.val.ofConv) *ᵥ q j) i =
          (PowerSeries.C (↑F₁⁻¹ : B) : B⟦X⟧) • ψ (w j i) := by
        have h₁ : w j i = (pointMatrix c (inversePoint γ) *ᵥ (pointMatrix c γ *ᵥ w j)) i := by
          rw [mulVec_mulVec, pointMatrix_inv_mul hc, one_mulVec]
        rw [h₁, mulVec_smul, Pi.smul_apply, hγB]
        exact congrArg _ (RingHom.map_mulVec (ψ : A⸨X⸩ →+* B⸨X⸩) _ _ i).symm
      rw [h, coeff_C_smul, coeff_mapCoeffAlgHom, hw0 j i d hd]
      split_ifs <;> simp [← hF₁])
    (fun i j d hd => by
      have h : (p i ᵥ* pointMatrix c γB.val.ofConv) j =
          (PowerSeries.C (↑F₂⁻¹ : B) : B⟦X⟧) • ψ (u i j) := by
        have h₁ : u i j = (u i ᵥ* pointMatrix c (inversePoint γ) ᵥ* pointMatrix c γ) j := by
          rw [vecMul_vecMul, pointMatrix_inv_mul hc, vecMul_one]
        rw [h₁, smul_vecMul, Pi.smul_apply, hγB]
        exact congrArg _ (RingHom.map_vecMul (ψ : A⸨X⸩ →+* B⸨X⸩) _ _ j).symm
      rw [h, coeff_C_smul, coeff_mapCoeffAlgHom, hu0 i j d hd]
      split_ifs <;> simp [← hF₂])
  refine ⟨pointsMap k H (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k B)) p₀ *
    pointsMap k H (polarHom k B) g, hg.trans ?_⟩
  have h : pointsMap k H (laurentSeriesHom k B)
      (pointsMap k H (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k B)) p₀) = γB :=
    points_ext fun x => laurentSeriesHom_mapAlgHom k (Algebra.ofId k B) (p₀.val.ofConv x)
  rw [loopLattice, map_mul, h]
  rfl

end Near

end HopfAlgebra.PolynomialLoop

end
