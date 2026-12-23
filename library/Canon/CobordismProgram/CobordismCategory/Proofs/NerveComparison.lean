import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.Assembly
import Canon.CobordismProgram.CobordismCategory.Proofs.StringModel
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.StrictStrings
import Canon.Lemmas.ComparisonTheorems.CobordismComparison.SplitRealisation

/-!
# The nerves of the cobordism category by families and by embedded manifolds

The nerve of the cobordism category that is formed with smooth families over extended simplices is
weakly equivalent to that of the topological category of embedded manifolds, naturally in the number
of morphisms.

## Main results

* `ComparisonTheorems.CobordismCategory.areWeaklyEquivalent_nerve`
* `ComparisonTheorems.CobordismCategory.areWeaklyEquivalent_nerve_frames`
* `ComparisonTheorems.TopologicalCategory.areWeaklyEquivalent_classifyingSpace`
-/

open CategoryTheory CobordismProgram CobordismProgram.Bisimplicial CobordismProgram.LongManifold
open CobordismProgram.Stages CobordismProgram.Topological HigherCat ComparisonTheorems.CobordismComparison
open ComparisonTheorems.StringFamilies ComparisonTheorems.TopologicalCategory

noncomputable section

namespace ComparisonTheorems

/-- A functor that preserves natural weak equivalences preserves weak equivalence. -/
theorem areWeaklyEquivalent_map {D D' : Type*} [Category D] [Category D']
    (Φ : (D ⥤ SSet.{0}) ⥤ D' ⥤ SSet.{0}) (hΦ : ∀ {F G : D ⥤ SSet.{0}} (τ : F ⟶ G),
      (∀ x, IsWeakEquivalence (τ.app x)) → ∀ y, IsWeakEquivalence ((Φ.map τ).app y))
    {F G : D ⥤ SSet.{0}} (h : AreWeaklyEquivalent F G) :
    AreWeaklyEquivalent (Φ.obj F) (Φ.obj G) := by
  induction h with
  | rel F G h =>
    obtain ⟨τ, hτ⟩ := h
    exact .rel _ _ ⟨Φ.map τ, hΦ τ hτ⟩
  | refl F => exact .refl _
  | symm F G _ h => exact .symm _ _ h
  | trans F G H _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

/-- The diagonals of weakly equivalent simplicial spaces are weakly equivalent. -/
theorem areWeaklyEquivalent_diag {K L : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
    (h : AreWeaklyEquivalent K L) :
    AreWeaklyEquivalent ((Functor.const (Discrete PUnit.{1})).obj (diag.obj K))
      ((Functor.const (Discrete PUnit.{1})).obj (diag.obj L)) :=
  areWeaklyEquivalent_map (diag ⋙ Functor.const _) (fun τ h _ ↦ isWeakEquivalence_diag_map τ h) h

/-- The classifying space of a topological category with free identities is the diagonal of the
singular simplices of its nerve. -/
theorem TopologicalCategory.areWeaklyEquivalent_classifyingSpace {C : Type} [SmallCategory C]
    {t : TopologicalSpace (Arrow C)} (ht : HasFreeIdentities t) :
    AreWeaklyEquivalent
      ((Functor.const (Discrete PUnit.{1})).obj (diag.obj (nerve t ⋙ TopCat.toSSet)))
      ((Functor.const (Discrete PUnit.{1})).obj (TopCat.toSSet.obj (classifyingSpace t))) :=
  areWeaklyEquivalent_const (realise (nerve t)) (isWeakEquivalence_realise_of_iso ht.nerveIso)

/-- **The nerve for any tangential structure** `θ` is weakly equivalent to that of the topological
category of embedded manifolds with lifts through the frames of `θ`, a Serre fibration that replaces
`θ`. -/
theorem CobordismCategory.areWeaklyEquivalent_nerve_frames {d : ℕ} {B : Type} [TopologicalSpace B]
    (θ : C(B, TopCat.infiniteGrassmannian d)) :
    AreWeaklyEquivalent (nerveLevels (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d)
      (nerve (arrowTopology (frames θ)) ⋙ TopCat.toSSet) :=
  .rel _ _ ⟨_, (stringModel (frames θ)).isWeakEquivalence_evaluate
    (fun _ _ _ _ ↦ isMember_freeClass_of_isMember) (isWeakEquivalence_stringClass θ)⟩

/-- **The two nerves of the cobordism category** are weakly equivalent for a Serre fibration. -/
theorem CobordismCategory.areWeaklyEquivalent_nerve {d : ℕ} {B : Type} [TopologicalSpace B]
    {θ : C(B, TopCat.infiniteGrassmannian d)} (hθ : θ.IsSerreFibration) :
    AreWeaklyEquivalent (nerveLevels (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d)
      (nerve (arrowTopology θ) ⋙ TopCat.toSSet) :=
  .trans _ _ _ (areWeaklyEquivalent_nerve_frames θ)
    (.symm _ _ (.rel _ _ ⟨_, (stringModel θ).isWeakEquivalence_push (stringModel (frames θ))
      (toFrames θ) (fun _ _ _ _ ↦ isMember_push_toFrames) (isWeakEquivalence_push_toFrames hθ)⟩))

end ComparisonTheorems
