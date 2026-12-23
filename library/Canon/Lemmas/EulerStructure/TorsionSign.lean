/-
The torsion of an Euler structure changes sign with the homology orientation.
-/
import Canon.Lemmas.EulerStructure.TorsionFamily

/-!
# The torsion and the opposite homology orientation

The torsion changes sign with the homology orientation: `τ^φ(X, e, -ω) = -τ^φ(X, e, ω)`.
Negating one vector of the basis of the real homology reverses the orientation and negates the
sign-refined torsion of the real cellular chain complex.

## Main results

* `Topology.CWComplex.IsEulerTorsion.neg`, `Topology.CWComplex.IsEulerTorsion.neg_iff`: the
  values of the torsion for the opposite homology orientation.
-/

namespace Topology.CWComplex.IsEulerTorsion

universe u v

open CategoryTheory AlgebraicTopology

section Neg

/-- The class of the negative of a chain is the negative of its class, for every chain: the
negative of a chain that is not a cycle is not a cycle. -/
theorem cycleClass_neg_apply {R : Type v} [CommRing R]
    (K : ChainComplex (ModuleCat.{max u v} R) ℕ) (n : ℕ) (x : K.X n) :
    cycleClass R K n (-x) = -cycleClass R K n x := by
  by_cases hc : IsCycle R K n x
  · exact cycleClass_neg R n x hc
  · rw [cycleClass_of_not_isCycle R n x hc,
      cycleClass_of_not_isCycle R n (-x) (fun h' => hc ?_), neg_zero]
    have := h'.neg R n
    rwa [neg_neg] at this

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {F : Type v} [Field F]

omit fin in
/-- The correspondence between cellular and singular homology classes is compatible with
negation. -/
theorem isCellularRepresentative_neg {n : ℕ}
    {a : (RelCWComplex.cellularChainComplexB ℝ (id : X → X) (Set.univ : Set X)).homology n}
    {ξ : (singularChainComplexB ℝ X).homology n}
    (h : RelCWComplex.IsCellularRepresentative ℝ (id : X → X) n a ξ) :
    RelCWComplex.IsCellularRepresentative ℝ (id : X → X) n (-a) (-ξ) := by
  obtain ⟨y, rfl, rfl⟩ := h
  refine ⟨-y, ?_, map_neg _ _⟩
  rw [map_neg]
  exact cycleClass_neg_apply _ n _

/-- **The torsion changes sign with the homology orientation**:
`τ^φ(X, e, -ω) = -τ^φ(X, e, ω)`. -/
theorem neg
    {φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}
    (h : IsEulerTorsion φ e ω t) : IsEulerTorsion φ e (-ω) (-t) := by
  have hpc := pathConnectedSpace h
  obtain ⟨E, _, _, p, hp, f, N, ord, ε, cR, k, hR, hS, m, t₀, hfam, htor, hcR, hrep, hω, hm,
    rfl⟩ := h
  -- the zeroth homology is not zero
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨aug, haug⟩ := exists_linearMap_pointClass_eq_one ℝ (X := X)
  have hnt' : Nontrivial ((singularChainComplexB ℝ X).homology 0) :=
    ⟨⟨pointClass ℝ x₀, 0, fun h0 => by
      have h1 := haug x₀
      rw [h0, map_zero] at h1
      exact zero_ne_one h1⟩⟩
  have hnt : Nontrivial (((singularHomologyFunctor (ModuleCat.{u} ℝ) 0).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)) := hnt'
  obtain ⟨j₀⟩ := (hS 0).index_nonempty
  classical
  let hS' : ∀ n, Module.Basis (Fin (k n)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)) :=
    Function.update hS 0 ((hS 0).unitsSMul (Function.update 1 j₀ (-1)))
  let hR' : ∀ n, Module.Basis (Fin (k n)) ℝ
      ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (Set.univ : Set X)).homology n) :=
    Function.update hR 0 ((hR 0).unitsSMul (Function.update 1 j₀ (-1)))
  have hm' : ∀ i, m < i → N i = 0 := fun i hi => by
    by_contra hne
    exact absurd (Finset.mem_Iic.1 (hm i hne)) (not_le.2 hi)
  have hsign : Torsion.signRefinedTorsion m _ cR hR' = -Torsion.signRefinedTorsion m _ cR hR := by
    unfold Torsion.signRefinedTorsion
    rw [if_pos hm', if_pos hm', Torsion.torsion_homology_basis_change _ cR hR hR' m hm',
      Finset.prod_eq_single 0]
    · have hdet : (hR 0).det (hR' 0) = -1 := by
        show (hR 0).det (Function.update hR 0 ((hR 0).unitsSMul (Function.update 1 j₀ (-1))) 0) = -1
        rw [Function.update_self, Module.Basis.det_unitsSMul_self, Finset.prod_eq_single j₀]
        · simp
        · intro j _ hj
          simp [Function.update_of_ne hj]
        · intro hj
          exact absurd (Finset.mem_univ j₀) hj
      rw [hdet]
      simp
    · intro i _ hi
      have : hR' i = hR i := Function.update_of_ne hi _ _
      rw [this, Module.Basis.det_self, one_zpow]
    · intro h0
      exact absurd (Finset.mem_range.2 (Nat.succ_pos m)) h0
  refine ⟨E, inferInstance, inferInstance, p, hp, f, N, ord, ε, cR, k, hR', hS', m, t₀, hfam,
    htor, hcR, ?_, hω.neg_update_unitsSMul 0 j₀, hm, ?_⟩
  · intro n j
    by_cases hn : n = 0
    · subst hn
      have e1 : hR' 0 = (hR 0).unitsSMul (Function.update 1 j₀ (-1)) := Function.update_self _ _ _
      have e2 : hS' 0 = (hS 0).unitsSMul (Function.update 1 j₀ (-1)) := Function.update_self _ _ _
      rw [e1, e2, Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply]
      by_cases hj : j = j₀
      · subst hj
        rw [Function.update_self, Units.neg_smul, Units.neg_smul, one_smul, one_smul]
        exact isCellularRepresentative_neg (hrep 0 j)
      · rw [Function.update_of_ne hj, Pi.one_apply, one_smul, one_smul]
        exact hrep 0 j
    · have e1 : hR' n = hR n := Function.update_of_ne hn _ _
      have e2 : hS' n = hS n := Function.update_of_ne hn _ _
      rw [e1, e2]
      exact hrep n j
  · rw [hsign, Left.sign_neg, SignType.coe_neg, neg_mul]

/-- The values of the torsion for the opposite homology orientation are the negatives of the
values of the torsion. -/
theorem neg_iff
    {φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F} :
    IsEulerTorsion φ e (-ω) t ↔ IsEulerTorsion φ e ω (-t) :=
  ⟨fun h => by
    have h' := h.neg
    rwa [neg_neg ω] at h', fun h => by
    have h' := h.neg
    rwa [neg_neg t] at h'⟩

end Neg

end Topology.CWComplex.IsEulerTorsion
