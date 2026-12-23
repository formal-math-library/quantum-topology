/-
Factorization homology functors of surfaces with the same coefficients are equivalent.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.DiskSifted
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.Functor
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.Monoidal
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.SliceColimit
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Extension.Disks
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Extension.Surfaces
import Canon.FactorizationHomology.SurfaceHomologyFunctor
import Canon.HomologyTheories.Proofs.Parametrised.ExtensionComparison

/-!
# Uniqueness of factorization homology of surfaces

In a symmetric monoidal ∞-category with small colimits that the tensor product preserves in each
variable, the factorization homology functor with coefficients in an algebra over the disks `ℝ²`
is unique: two such functors are equivalent over the nerve of pointed finite sets, so as symmetric
monoidal functors and not only surface by surface.

## Main results

* `Checks.SurfaceFunctorUnique.areNaturallyEquivalentOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification FactorizationHomology FactorizationHomology.Bridge
open HomologyTheories

namespace Checks.SurfaceFunctorUnique

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- Two factorization homology functors with the same coefficients are equivalent: both are
equivalent to the extension of the coefficients by colimits. -/
theorem areNaturallyEquivalentOver [hq : IsSymmetricMonoidal q]
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    {A : (Disk2Op.{u} s false : SSet.{u + 1}) ⟶ V} (hA : IsDiskAlgebra s false q A)
    {F G : (Mfld2Op.{u} s).1 ⟶ V}
    (hF : IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A F)
    (hG : IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A G) :
    AreNaturallyEquivalentOver q F G := by
  have := Mfld2Op.quasicategory.{u} s
  have hc := hq.isCoCartesianFibration
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hc.1
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  obtain ⟨l, hl, Φ, g, hΦ, hΦc, hgq, hg, hgA⟩ :=
    Mfld2Op.exists_extension_of_isDiskAlgebra hq hV Mfld2Op.isSifted_memberSlice A hA
  have hgT : IsSymMonFunctor (Mfld2Op.{u} s).2 q (g ≫ elementsToTotal q) :=
    Mfld2Op.isSymMonFunctor_of_extension hq hA hΦc hgq hg hgA
  have hlA : AreNaturallyEquivalentOver q (l ≫ elementsToTotal q) (Mfld2Op.disksVertexMap s A) :=
    (areNaturallyEquivalentOver_restrict_extension hq hl Φ hΦ hg).symm_of_nerve.trans_of_nerve
      (Mfld2Op.areNaturallyEquivalentOver_disksVertex hgA)
  have key : ∀ {F : (Mfld2Op.{u} s).1 ⟶ V},
      IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A F →
      AreNaturallyEquivalentOver q (g ≫ elementsToTotal q) F := fun {F} hF ↦ by
    obtain ⟨H, H₀, H₁, Hq, b, hb, eb, Hi⟩ := exists_transformation_of_extension hq hl Φ hΦ hΦc hg
      hF.1.1 ((Mfld2Op.areNaturallyEquivalentOver_disksVertex hF.2.2).trans_of_nerve
        hlA.symm_of_nerve)
    refine areNaturallyEquivalentOver_of_transformation H H₀ H₁ ?_
      ((isInvertibleTransformation_iff_edges H).2 fun S ↦ ?_)
    · rw [Hq, hgT.1]
    · rw [← OperadicNerve.vertex_family S]
      refine isEquivalenceEdge_track_vertex hgT hF.1 H₀ H₁ Hq _ fun i ↦ Hi _ fun _ ↦ ?_
      exact (isLeftKanExtendedAt_iff_hasSectionColimit b hb _).1
        ((hF.2.1 _ inferInstance).of_areNaturallyEquivalentOver hF.1.1 eb.symm_of_nerve)
  exact (key hF).symm_of_nerve.trans_of_nerve (key hG)

end Checks.SurfaceFunctorUnique
