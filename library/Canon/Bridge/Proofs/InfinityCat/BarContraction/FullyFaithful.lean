import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.BarContraction.Restriction
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.FunctorTransformations
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps

/-!
# Restriction along the section of a contraction is fully faithful

Functors that invert coCartesian edges are restricted along the section `σ` of a contraction
fully faithfully, on any full subcategory of them and into any full subcategory.  For the
contraction of the bar construction with a regular module this says that balanced functors are
determined by their values on the objects `(b, 1)`.

## Main results

* `InfinityCat.isFullyFaithful_fullQCatMap_pre`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- **Restriction along the section of a contraction is fully faithful** on functors that invert
coCartesian edges. -/
theorem isFullyFaithful_fullQCatMap_pre {D B E : SSet.QCat.{u}} {S : SSet.{u}} {q : D.obj ⟶ S}
    {μ : D.obj ⟶ B.obj} (hμ : ∀ e, IsCoCartesianEdge q e → IsInvertibleEdge (Edge.mk' (μ.app _ e)))
    {σ : B ⟶ D} (hσμ : AreNaturallyEquivalent (σ.hom ≫ μ) (𝟙 _))
    {h₁ h₂ : D.obj ⊗ Δ[1] ⟶ D.obj} (h₀ : ι₀ ≫ h₁ = ι₀ ≫ h₂) (h₁₁ : ι₁ ≫ h₁ = 𝟙 _)
    (h₂₁ : ι₁ ≫ h₂ = μ ≫ σ.hom)
    (hc₁ : ∀ v, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₁)))
    (hc₂ : ∀ v, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₂)))
    {SD : Set ((funQCat D.obj E).obj _⦋0⦌)} {SB : Set ((funQCat B.obj E).obj _⦋0⦌)}
    (hSD : ∀ g ∈ SD, ∀ e, IsCoCartesianEdge q e →
      IsInvertibleEdge (Edge.mk' (((homVertexEquiv D.obj E.obj).symm g).app _ e)))
    (hσ : ∀ g ∈ SD, (funQCatPre E σ).hom.app _ g ∈ SB) :
    IsFullyFaithful (fullQCatMap (funQCatPre E σ) hσ).hom := by
  have := B.property
  have := E.property
  have := (funQCat D.obj E).property
  have := (funQCat B.obj E).property
  let W : Set (D.obj _⦋1⦌) := {e | IsCoCartesianEdge q e}
  let F := fullSubcomplex ((ihom D.obj).obj E.obj) (invertingFunctors W E.obj)
  let G := fullSubcomplex ((ihom D.obj).obj E.obj) SD
  have hle : Subcomplex.range G.ι ≤ F := range_le_fullSubcomplex _ fun x =>
    (CatTransfer.mem_invertingFunctors_iff W _).2
      (hSD _ ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  let j : (G : SSet.{u}) ⟶ F := Subcomplex.lift _ hle
  have : Quasicategory (G : SSet.{u}) := quasicategory_fullSubcomplex _
  have : Quasicategory (F : SSet.{u}) := quasicategory_fullSubcomplex _
  have : Quasicategory (fullQCat (funQCat B.obj E) SB).obj := (fullQCat _ _).property
  have : Quasicategory (fullQCat (funQCat D.obj E) SD).obj := (fullQCat _ _).property
  have hj : IsFullyFaithful j := by
    refine isFullyFaithful_of_comp_right (isFullyFaithful_fullSubcomplex_ι _) ?_
    rw [Subcomplex.lift_ι]
    exact isFullyFaithful_fullSubcomplex_ι _
  refine isFullyFaithful_of_comp_right (g := (fullSubcomplex _ SB).ι)
    (isFullyFaithful_fullSubcomplex_ι _) ?_
  rw [fullQCatMap_ι]
  change IsFullyFaithful (j ≫ F.ι ≫ (MonoidalClosed.pre σ.hom).app E.obj)
  exact isFullyFaithful_comp_of_quasicategory hj
    (isEquivalence_invertingFunctors_pre hμ hσμ h₀ h₁₁ h₂₁ hc₁ hc₂).isFullyFaithful

end InfinityCat
