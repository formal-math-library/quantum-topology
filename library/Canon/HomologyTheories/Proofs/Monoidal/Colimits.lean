/-
Colimit cocones of sections on slices, kept by all maps of pointed finite sets.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.Total
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Bridge.Proofs.InfinityCat.Rectification.ExtensionAlong
import Canon.Bridge.Proofs.InfinityCat.SiftedColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension

/-!
# Colimit cocones of sections, kept by all maps of pointed finite sets

A section of the straightened diagram of a symmetric monoidal ∞-category has, at a vertex, a
colimit cocone for every map out of the pointed set of the vertex as soon as it has one for the
identity and the slice has a sifted right anodyne part with whose colimits the tensor products
are compatible.

## Main results

* `HomologyTheories.isColimitCylinder_sliceCocone`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension (PartialSection sliceCocone sliceCocone_comp vertexValue
  vertexValue_comp vertexObj)

namespace HomologyTheories

noncomputable section

variable {X V : SSet.{u + 1}} {π : X ⟶ NFin.{u + 1}} {q : V ⟶ NFin.{u + 1}} {P : X _⦋0⦌ → Prop}

/-- A colimit cocone of a section over the identity of the index of a vertex is carried to
colimit cocones by all maps of pointed finite sets, when the slice has a sifted right anodyne
part with whose colimits the tensor products are compatible. -/
theorem isColimitCylinder_sliceCocone (hq : IsSymmetricMonoidal q)
    (Φ : PartialSection (π ≫ toSegalNerve) (FinPtd.ofSegal.{u + 1} ⋙ straighten q)
      fun {_} _ ↦ True)
    (x : X _⦋0⦌) {K : SSet.{u + 1}} (i : K ⟶ (Canon.RelativeExtension.slice P x : SSet.{u + 1}))
    (hi : SSet.rightAnodyne i) (hK : SSet.IsSifted_o K)
    (hcomp : IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    (hcol : SSet.IsColimitCylinder (sliceCocone _ (P := P) Φ x (𝟙 _)) (vertexValue _ Φ x (𝟙 _)))
    {c : SegalGamma} (h : vertexObj (π ≫ toSegalNerve) x ⟶ c) :
    SSet.IsColimitCylinder (sliceCocone _ (P := P) Φ x h) (vertexValue _ Φ x h) := by
  have : ∀ b, SSet.Quasicategory ((straighten q).obj b) := fun _ =>
    quasicategory_straightenObj hq.isCoCartesianFibration _
  let k := sliceCocone (π ≫ toSegalNerve) (P := P) Φ x (𝟙 _)
  let F := FinPtd.ofSegal.{u + 1} ⋙ straighten q
  have : ∀ b, SSet.Quasicategory (F.obj b) := fun _ => this _
  have : Mono i := SSet.rightAnodyne_le_monomorphisms _ hi
  have hk₁ : SSet.ι₁ ≫ k = SSet.const (vertexValue _ Φ x (𝟙 _)) :=
    Canon.RelativeExtension.ι₁_comp_sliceCocone Φ x (𝟙 _)
  have hr : SSet.IsColimitCylinder (i ▷ Δ[1] ≫ k) (vertexValue _ Φ x (𝟙 _)) :=
    (SSet.IsColimitCylinder.precomp_iff_rightAnodyne hk₁ i hi).2 hcol
  have hc := preservesColimitOf_straighten_map hq hcomp hK h
    (SSet.ι₀ ≫ i ▷ Δ[1] ≫ k) (i ▷ Δ[1] ≫ k) _ rfl hr
  have hv : (F.map h).app _ (vertexValue _ Φ x (𝟙 _)) = vertexValue _ Φ x h :=
    (vertexValue_comp _ Φ x (𝟙 _) h).symm.trans
      (congrArg (vertexValue _ Φ x) (Category.id_comp h))
  have he : sliceCocone (π ≫ toSegalNerve) (P := P) Φ x h = k ≫ F.map h :=
    (congrArg (sliceCocone _ (P := P) Φ x) (Category.id_comp h)).symm.trans
      (sliceCocone_comp _ Φ x (𝟙 _) h)
  rw [he, ← hv]
  refine (SSet.IsColimitCylinder.precomp_iff_rightAnodyne ?_ i hi).1 ?_
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hk₁)).trans
      (SSet.const_comp _ _)
  · rw [← Category.assoc]
    exact hc

end

end HomologyTheories
