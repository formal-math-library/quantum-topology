import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Cylinder
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Attaching a cell together with its cancelling pairs

A configuration `B` contains old data `O`, and `O` with a long cell, `L`, such that maps out of
`L` extend over it in chosen components.  A diagram `X'` made from `X` by attaching the
configuration, up to local maps, and then a diagram `X''` made by joining the long cell to data in
`X` by a cylinder, up to local maps, is one extension of `X`: over the chosen components maps out
of `X''` are those out of `X`.

## Main results

* `CobordismLow.Local.isWeakEquivalence_restrictOver_of_isLocal`
* `CobordismLow.Local.ExtendsOver.of_pair`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open Canon (mapSpace componentsSubcomplex componentsLift)

namespace CobordismLow.Local

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {O L B X P Y X' R Y' X'' : Diagram N}

/-- Over any components, restriction along a local map is a weak equivalence. -/
theorem isWeakEquivalence_restrictOver_of_isLocal (hC : IsTarget C) {α : X ⟶ Y} (h : IsLocal α)
    (T : Set (SSet.π₀ (mapSpace X (model C)))) : Canon.IsWeakEquivalence (restrictOver α T) :=
  have := kanComplex_mapSpace_model hC X
  have := kanComplex_mapSpace_model hC Y
  Canon.isWeakEquivalence_componentsLift (h.isWeakEquivalence hC) (fun _ ↦ Iff.rfl)
    (restrictOver_ι α T)

/-- **A cell with its cancelling pairs.**  The squares are: `P` is `X` with a free long cell along
`w`, `Y` is `P` with the configuration, `Y'` is a cylinder `R` on `P` over `X` glued to `X'`
along the long cell. -/
theorem ExtendsOver.of_pair (hC : IsTarget C) {l : O ⟶ L} {b : L ⟶ B} [Mono b] {w : O ⟶ X}
    {T₀ : Set (SSet.π₀ (mapSpace O (model C)))} (hb : ExtendsOver C (classesOver l T₀) b)
    {a : X ⟶ P} {w' : L ⟶ P} (hP : IsPushout w l a w')
    {b' : P ⟶ Y} {w'' : B ⟶ Y} (hY : IsPushout w' b b' w'') {e : Y ⟶ X'} (he : IsLocal e)
    {j : P ⟶ R} [Mono j] {k : X ⟶ R} [Mono k] (hk : IsLocal k)
    (hkj : a ≫ j = k) {c : X' ⟶ Y'} {d : R ⟶ Y'} (hY' : IsPushout (b' ≫ e) j c d) {f : Y' ⟶ X''}
    (hf : IsLocal f) [Mono (k ≫ d)] [Mono ((k ≫ d) ≫ f)]
    {T : Set (SSet.π₀ (mapSpace X (model C)))} (hT : T ⊆ classesOver w T₀) :
    ExtendsOver C T ((k ≫ d) ≫ f) := by
  have : Mono b' := Adhesive.mono_of_isPushout_of_mono_right hY
  have hT' : classesOver a T ⊆ classesOver w' (classesOver l T₀) := by
    rw [← classesOver_comp l w', ← hP.w, classesOver_comp w a]
    exact Set.preimage_mono hT
  have hq : Canon.IsWeakEquivalence (restrictOver (b' ≫ e) (classesOver a T)) :=
    isWeakEquivalence_restrictOver_comp b' e
      ((extendsOver_iff hC b' _).1 (hb.of_isPushout hY hT'))
      (isWeakEquivalence_restrictOver_of_isLocal hC he _)
  exact (ExtendsOver.of_cylinder hC hk hY' (classesOver_comp a j T ▸ hkj ▸ subset_rfl)
    hq).comp_isLocal hC hf

end CobordismLow.Local
