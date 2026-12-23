/-
The flattened class of two idealizations with the same class at one point.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.RefinedValue
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.ValueLocal
import Canon.Lemmas.Triangulation.OrderedGluingCycle

/-!
# Independence of the flattened class

The images of the tetrahedra of an idealization with the signs of an orientation form a cycle in
the compactification. Two idealizations whose cycles have one class at a point outside the ends
have the same flattened class, whatever their flattenings. Admissible data with the signs of
their lifts are such an idealization.

## Main results

* `Hyperbolic.CompleteStructure.IsCuspCoordinates.flatteningClass_eq_of_relativeClass_eq`
* `Hyperbolic.AdmissibleData.exists_strongFlattening`
* `Hyperbolic.AdmissibleData.toPreBloch_flatteningClass`
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree CuspChains
  SingularSubdivision Finsupp
open scoped MatrixGroups

/-- Forgetting the integers of flattenings gives the class of their shapes. -/
theorem FlattenedBloch.toPreBloch_flatteningClass {N : ℕ} (ε : Fin N → ℤ)
    (F : Fin N → Flattening) :
    toPreBloch (flatteningClass ε F) = ∑ t, ε t • PreBloch.Group.symbol (F t).z := by
  rw [flatteningClass, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_zsmul]
  exact congrArg (ε t • ·) ((Finsupp.liftAddHom_apply_single _ _ _).trans (one_zsmul _))

namespace Hyperbolic

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

namespace AdmissibleData

/-- **Admissible data have a strong flattening.** -/
theorem exists_strongFlattening (hΓ : S.IsOriented) {k : ℕ} {m l : Fin k → S.Γ}
    {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b)
    (D : AdmissibleData S.Γ) :
    ∃ F : Fin D.gluing.numTet → FlattenedBloch.Flattening,
      (∀ t, (F t).z = D.idealization.shape t) ∧
        FlattenedBloch.IsStrongFlattening D.gluing D.sign F :=
  h.exists_flattenings hΓ D.homeo.continuous D.idealization D.isOrientation_sign

/-- **The flattened class lies over the Bloch invariant.** -/
theorem toPreBloch_flatteningClass (D : AdmissibleData S.Γ)
    {F : Fin D.gluing.numTet → FlattenedBloch.Flattening}
    (hF : ∀ t, (F t).z = D.idealization.shape t) :
    FlattenedBloch.toPreBloch (FlattenedBloch.flatteningClass D.sign F) =
      D.idealization.blochClass :=
  (FlattenedBloch.toPreBloch_flatteningClass _ F).trans
    (Finset.sum_congr rfl fun t _ => by rw [hF t]; rfl)

end AdmissibleData

namespace CompleteStructure.IsCuspCoordinates

variable {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- The chain of the lifts lies over the chain of the images. -/
theorem push_hatLift (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {K : OrderedGluing} {φ : K.Space → CuspCompactification S.Γ} (hφ : Continuous φ)
    (D : IdealizationData S.Γ K φ) (ε : Fin K.numTet → ℤ) :
    letI := cuspAction hΓ
    push (h.hatProj hΓ) 3 (∑ t, single (h.hatLift hΓ hφ D t) (ε t)) = K.imageChain ε ⟨φ, hφ⟩ := by
  simp only [map_sum, OrderedGluing.imageChain, push_single]
  exact Finset.sum_congr rfl fun t _ => congrArg (single · (ε t))
    (ContinuousMap.ext (h.mk_closedLift hΓ hφ D t))

/-- **One class at a point gives one flattened class.** -/
theorem flatteningClass_eq_of_relativeClass_eq (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b)
    {K K' : OrderedGluing} {φ : K.Space → CuspCompactification S.Γ}
    {φ' : K'.Space → CuspCompactification S.Γ}
    (hφ : Continuous φ) (hφ' : Continuous φ')
    (D : IdealizationData S.Γ K φ) (D' : IdealizationData S.Γ K' φ')
    {ε : Fin K.numTet → ℤ} {ε' : Fin K'.numTet → ℤ} (hε : K.IsOrientation ε)
    (hε' : K'.IsOrientation ε') {F : Fin K.numTet → FlattenedBloch.Flattening}
    {F' : Fin K'.numTet → FlattenedBloch.Flattening} (hF : ∀ t, (F t).z = D.shape t)
    (hF' : ∀ t, (F' t).z = D'.shape t) (hc : FlattenedBloch.IsStrongFlattening K ε F)
    (hc' : FlattenedBloch.IsStrongFlattening K' ε' F') {p : UpperHalfSpace} :
    letI := cuspAction hΓ
    S.proj p ∉ (h.ballSystem hΓ).ends (projMap S) →
    relativeClass ({CuspCompactification.mk (CuspidalHalfSpace.ofPoint p)}ᶜ : Set _)
        (K.imageChain ε ⟨φ, hφ⟩) =
      relativeClass ({CuspCompactification.mk (CuspidalHalfSpace.ofPoint p)}ᶜ : Set _)
        (K'.imageChain ε' ⟨φ', hφ'⟩) →
    FlattenedBloch.flatteningClass ε F = FlattenedBloch.flatteningClass ε' F' := by
  let _ := cuspAction hΓ
  intro hp hcl
  obtain ⟨W, hWe, hWb, hW⟩ := h.exists_refined_value hΓ
  obtain ⟨hv, -, hcyc⟩ := hW K φ hφ D ε hε F hF hc
  obtain ⟨hv', -, hcyc'⟩ := hW K' φ' hφ' D' ε' hε' F' hF' hc'
  rw [hv, hv']
  refine h.value_eq_of_relativeClass_eq hΓ W hWe hWb _ _ hcyc hcyc' hp ?_ ?_ ?_
  · intro τ hτ
    rw [h.push_hatLift hΓ hφ D ε, OrderedGluing.sbdry_imageChain hε] at hτ
    simp at hτ
  · intro τ hτ
    rw [h.push_hatLift hΓ hφ' D' ε', OrderedGluing.sbdry_imageChain hε'] at hτ
    simp at hτ
  · rw [h.push_hatLift hΓ hφ D ε, h.push_hatLift hΓ hφ' D' ε']
    exact hcl

end CompleteStructure.IsCuspCoordinates

end Hyperbolic

end
