/-
Weighted parity of the states of a side flow.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Orbits
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Weighted parity of states

A state chooses a permutation and, for each zero of index one, a component of a connection, and
is the union of these components; so the states are as many as these choices.  If each connection
carries a weight, the states, counted mod two and sorted by the sum of their weights, are the
determinant of the matrix of numbers of components, each times the power of the variable given by
its weight.

## Main results

* `FarFloer.FibredDetection.finite_setOf_isState`
* `FarFloer.FibredDetection.det_connectionMatrix`
* `FarFloer.FibredDetection.isUnit_det_connectionMatrix`
-/

noncomputable section

open Set Filter Topology Canon Canon.Sutured
open scoped Manifold ContDiff LaurentPolynomial

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ}

/-- The components of a connection. -/
def connectionOrbits (F : SideFlow o h s) (i j : Fin F.size) : Set (Set N) :=
  connectedComponentIn (F.connection i j) '' F.connection i j

/-- The numbers of components of the connections, weighted by powers of the variable. -/
def connectionMatrix (F : SideFlow o h s) (δ : Fin F.size → Fin F.size → ℤ) :
    Matrix (Fin F.size) (Fin F.size) (ZMod 2)[T;T⁻¹] :=
  Matrix.of fun i j => ((connectionOrbits F i j).ncard : (ZMod 2)[T;T⁻¹]) *
    LaurentPolynomial.T (δ i j)

/-- The set of a permutation and a choice of components. -/
def stateOfChoice (F : SideFlow o h s)
    (c : Σ σ : Equiv.Perm (Fin F.size), ∀ i, connectionOrbits F i (σ i)) : Set N :=
  ⋃ i, (c.2 i : Set N)

variable [T2Space N] (F : SideFlow o h s) {φ : ℝ → N → N}

/-- Different connections are disjoint. -/
theorem eq_of_mem_connection (hφ : IsFlowOf φ F.field) {x : N} {i j k l : Fin F.size}
    (hij : x ∈ F.connection i j) (hkl : x ∈ F.connection k l) : i = k ∧ j = l :=
  ⟨Sum.inl.inj (F.injective (a₁ := .inl i) (a₂ := .inl k)
      (tendsto_nhds_unique ((mem_unstableIn_iff F.contMDiff_field hφ).1 hij.1).2
        ((mem_unstableIn_iff F.contMDiff_field hφ).1 hkl.1).2)),
    Sum.inr.inj (F.injective (a₁ := .inr j) (a₂ := .inr l)
      (tendsto_nhds_unique ((mem_stableIn_iff F.contMDiff_field hφ).1 hij.2).2
        ((mem_stableIn_iff F.contMDiff_field hφ).1 hkl.2).2))⟩

/-- The set of a choice meets a connection in the component chosen there, or not at all. -/
theorem stateOfChoice_inter (hφ : IsFlowOf φ F.field)
    (c : Σ σ : Equiv.Perm (Fin F.size), ∀ i, connectionOrbits F i (σ i)) (i j : Fin F.size) :
    stateOfChoice F c ∩ F.connection i j = if c.1 i = j then (c.2 i : Set N) else ∅ := by
  have hsub : ∀ k, (c.2 k : Set N) ⊆ F.connection k (c.1 k) := fun k => by
    obtain ⟨p, -, hp⟩ := (c.2 k).2
    exact hp ▸ connectedComponentIn_subset _ _
  ext x
  simp only [stateOfChoice, mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨⟨k, hk⟩, hx⟩
    obtain ⟨rfl, rfl⟩ := eq_of_mem_connection F hφ (hsub k hk) hx
    simpa using hk
  · split_ifs with e
    · exact fun hx => ⟨⟨i, hx⟩, e ▸ hsub i hx⟩
    · exact False.elim

/-- Different choices give different sets. -/
theorem injective_stateOfChoice (hφ : IsFlowOf φ F.field) :
    Function.Injective (stateOfChoice F) := by
  intro c d hcd
  have key : ∀ i, c.1 i = d.1 i ∧ (c.2 i : Set N) = d.2 i := fun i => by
    have h := stateOfChoice_inter F hφ d i (c.1 i)
    rw [← hcd, stateOfChoice_inter F hφ c i (c.1 i), if_pos rfl] at h
    split_ifs at h with e
    · exact ⟨e.symm, h⟩
    · obtain ⟨p, hp, hpc⟩ := (c.2 i).2
      exact absurd (hpc.trans h ▸ mem_connectedComponentIn hp : p ∈ (∅ : Set N)) id
  obtain ⟨σ, f⟩ := c
  obtain ⟨τ, g⟩ := d
  obtain rfl : σ = τ := Equiv.ext fun i => (key i).1
  exact congrArg _ (funext fun i => Subtype.ext (key i).2)

omit [T2Space N] in
/-- The states are the sets of the choices. -/
theorem range_stateOfChoice : range (stateOfChoice F) = {x | F.IsState x} := by
  ext x
  constructor
  · rintro ⟨⟨σ, f⟩, rfl⟩
    choose p hp hpf using fun i => (f i).2
    exact ⟨σ, p, hp, iUnion_congr fun i => (hpf i).symm⟩
  · rintro ⟨σ, p, hp, rfl⟩
    exact ⟨⟨σ, fun i => ⟨_, mem_image_of_mem _ (hp i)⟩⟩, rfl⟩

omit [T2Space N] in
/-- With finitely many components in every connection there are finitely many states. -/
theorem finite_setOf_isState (hfin : ∀ i j, (connectionOrbits F i j).Finite) :
    {x | F.IsState x}.Finite := by
  have : ∀ i j, Finite (connectionOrbits F i j) := fun i j => (hfin i j).to_subtype
  rw [← range_stateOfChoice F]
  exact finite_range _

/-- **Weighted parity of states.** The coefficient of a power in the determinant of the weighted
numbers of components is the parity of the number of states of that weight. -/
theorem det_connectionMatrix (hφ : IsFlowOf φ F.field)
    (hfin : ∀ i j, (connectionOrbits F i j).Finite) (δ : Fin F.size → Fin F.size → ℤ)
    (lev : Set N → ℤ)
    (hlev : ∀ (σ : Equiv.Perm (Fin F.size)) (p : Fin F.size → N),
      (∀ i, p i ∈ F.connection i (σ i)) →
      lev (⋃ i, connectedComponentIn (F.connection i (σ i)) (p i)) = ∑ i, δ i (σ i)) :
    (connectionMatrix F δ).det =
      ∑ x ∈ (finite_setOf_isState F hfin).toFinset, LaurentPolynomial.T (lev x) := by
  classical
  have : CharP (ZMod 2)[T;T⁻¹] 2 :=
    charP_of_injective_ringHom (f := (LaurentPolynomial.C : ZMod 2 →+* (ZMod 2)[T;T⁻¹]))
      (fun a b hab => by
        have h := congrArg (fun q : (ZMod 2)[T;T⁻¹] => q.coeff 0) hab
        simpa only [LaurentPolynomial.C_apply, if_true] using h) 2
  have : ∀ i j, Fintype (connectionOrbits F i j) := fun i j => (hfin i j).fintype
  have hval : ∀ c, lev (stateOfChoice F c) = ∑ i, δ i (c.1 i) := by
    rintro ⟨σ, f⟩
    choose p hp hpf using fun i => (f i).2
    rw [← hlev σ p hp]
    exact congrArg lev (iUnion_congr fun i => (hpf i).symm)
  have hsum : ∑ x ∈ (finite_setOf_isState F hfin).toFinset, LaurentPolynomial.T (lev x) =
      ∑ c, (LaurentPolynomial.T (lev (stateOfChoice F c)) : (ZMod 2)[T;T⁻¹]) := by
    rw [show (finite_setOf_isState F hfin).toFinset =
      (Finset.univ).image (stateOfChoice F) by
        rw [← Finset.coe_inj]; simp [range_stateOfChoice F],
      Finset.sum_image (injective_stateOfChoice F hφ).injOn]
  rw [hsum, ← Matrix.det_transpose, Matrix.det_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsign : ∀ a : (ZMod 2)[T;T⁻¹], Equiv.Perm.sign σ • a = a := fun a => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e, CharTwo.neg_eq]
  rw [hsign]
  simp only [hval, Matrix.transpose_apply, connectionMatrix, Matrix.of_apply,
    Finset.prod_mul_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul,
    Nat.cast_prod]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  · have key : ∀ (t : Finset (Fin F.size)) (f : Fin F.size → ℤ),
        ∏ i ∈ t, LaurentPolynomial.T (f i) = (LaurentPolynomial.T (∑ i ∈ t, f i) :
          (ZMod 2)[T;T⁻¹]) := fun t f => by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
          LaurentPolynomial.T_add]
    exact key _ _

/-- If one weight alone has an odd number of states the determinant is a unit. -/
theorem isUnit_det_connectionMatrix (hφ : IsFlowOf φ F.field)
    (hfin : ∀ i j, (connectionOrbits F i j).Finite) (δ : Fin F.size → Fin F.size → ℤ)
    (lev : Set N → ℤ)
    (hlev : ∀ (σ : Equiv.Perm (Fin F.size)) (p : Fin F.size → N),
      (∀ i, p i ∈ F.connection i (σ i)) →
      lev (⋃ i, connectedComponentIn (F.connection i (σ i)) (p i)) = ∑ i, δ i (σ i))
    {k₀ : ℤ} (hodd : ∀ k, Odd {x | F.IsState x ∧ lev x = k}.ncard ↔ k = k₀) :
    IsUnit (connectionMatrix F δ).det := by
  classical
  set S := (finite_setOf_isState F hfin).toFinset
  have hk : ∀ k, ((S.filter fun x => lev x = k).card : ZMod 2) = if k = k₀ then 1 else 0 := by
    intro k
    have e : {x | F.IsState x ∧ lev x = k}.ncard = (S.filter fun x => lev x = k).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext; simp [S]
    split_ifs with hkk
    · exact ZMod.natCast_eq_one_iff_odd.2 (e ▸ (hodd k).2 hkk)
    · exact ZMod.natCast_eq_zero_iff_even.2 (Nat.not_odd_iff_even.1
        fun h => hkk ((hodd k).1 (e ▸ h)))
  have hdet : (connectionMatrix F δ).det = LaurentPolynomial.T k₀ := by
    rw [det_connectionMatrix F hφ hfin δ lev hlev]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_boole]
    rw [hk k]
    simp only [eq_comm]
  rw [hdet]
  exact LaurentPolynomial.isUnit_T k₀

end FarFloer.FibredDetection
