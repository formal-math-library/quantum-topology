import Canon.CobordismProgram.CobordismCategory.FrameReplacement
import Canon.CobordismProgram.CobordismCategory.Proofs.NerveComparison

/-!
# The classifying space of the topological cobordism category

The classifying space that smooth families of cobordisms form over extended simplices is that of the
topological category of embedded cobordisms of Galatius, Madsen, Tillmann and Weiss.

## Main results

* `CobordismProgram.exists_isWeakEquivalence_cobordismClassifyingSpace`
* `CobordismProgram.cobordismClassifyingSpace_areWeaklyEquivalent_embedded`
* `CobordismProgram.cobordismCategory_areWeaklyEquivalent_embedded`
-/

open ComparisonTheorems ComparisonTheorems.CobordismCategory ComparisonTheorems.CobordismComparison
open ComparisonTheorems.StringFamilies CategoryTheory CobordismProgram.Bisimplicial
open CobordismProgram.Topological HigherCat TopCat TopologicalCategory

namespace CobordismProgram

/-- **The classifying space is that of the topological cobordism category.** Let `θ : B → BO(d)` be
any map. Then a weak equivalence goes from `cobordismClassifyingSpace` for the bundle `θ^*γ_d` to
the singular simplices of the classifying space of the topological category of embedded cobordisms
with lifts of their Gauss maps through the Serre fibration that replaces `θ`. -/
theorem exists_isWeakEquivalence_cobordismClassifyingSpace {d : ℕ} {B : Type} [TopologicalSpace B]
    (θ : C(B, infiniteGrassmannian d)) :
    ∃ f : cobordismClassifyingSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d ⟶
      toSSet.obj (classifyingSpace (arrowTopology (frameReplacement θ))), IsWeakEquivalence f :=
  ⟨_, (isWeakEquivalence_diag_map _ ((stringModel (frames θ)).isWeakEquivalence_evaluate
    (fun _ _ _ _ ↦ isMember_freeClass_of_isMember) (isWeakEquivalence_stringClass θ))).comp
      (isWeakEquivalence_realise_of_iso (hasFreeIdentities _).nerveIso)⟩

/-- **The two classifying spaces for a Serre fibration** `θ`: `cobordismClassifyingSpace` for the
bundle `θ^*γ_d` is weakly equivalent to the classifying space of the topological category of
embedded cobordisms with lifts of their Gauss maps through `θ`. -/
theorem cobordismClassifyingSpace_areWeaklyEquivalent_embedded {d : ℕ} {B : Type}
    [TopologicalSpace B] {θ : C(B, infiniteGrassmannian d)} (hθ : θ.IsSerreFibration) :
    AreWeaklyEquivalent ((Functor.const (Discrete PUnit.{1})).obj
        (cobordismClassifyingSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d))
      ((Functor.const (Discrete PUnit.{1})).obj
        (toSSet.obj (classifyingSpace (arrowTopology θ)))) :=
  (areWeaklyEquivalent_diag (areWeaklyEquivalent_nerve hθ)).trans _ _ _
    (areWeaklyEquivalent_classifyingSpace (hasFreeIdentities θ))

/-- **The cobordism category is the topological one.** Let `θ : B → BO(d)` be a Serre fibration. The
nerve of `cobordismCategory` for the bundle `θ^*γ_d`, in each degree the simplicial set of chains of
smooth families, is weakly equivalent, naturally in the degree, to the singular simplices of the
nerve of the topological category of embedded cobordisms with lifts of their Gauss maps through
`θ`. -/
theorem cobordismCategory_areWeaklyEquivalent_embedded {d : ℕ} {B : Type} [TopologicalSpace B]
    {θ : C(B, infiniteGrassmannian d)} (hθ : θ.IsSerreFibration) :
    AreWeaklyEquivalent
      (cobordismCategory (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d ⋙ nerveFunctor).flip
      (TopologicalCategory.nerve (arrowTopology θ) ⋙ toSSet) :=
  areWeaklyEquivalent_nerve hθ

end CobordismProgram
