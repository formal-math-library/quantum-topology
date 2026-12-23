/-
The open sets of two affine charts.
-/
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.OpenPair
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points

/-!
# The open sets of two affine charts

## Main definitions

* `ClassicalLanglands.BunG.Chart.openLeft`, `ClassicalLanglands.BunG.Chart.openRight`: the images of
  an open pair of charts.

## Main results

* `ClassicalLanglands.BunG.Chart.coe_openLeft_inf_openRight`: the chart of the intersection has the
  intersection as its image.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry BeilinsonDrinfeldGrassmannian

namespace ClassicalLanglands.BunG.Chart

variable {k B : Type u} [Field k] [CommRing B] [Algebra k B] {Y : Over (Spec (CommRingCat.of k))}
  {B₀ B₁ : Type u} [CommRing B₀] [Algebra k B₀] [CommRing B₁] [Algebra k B₁]
  {φ₀ : B₀ →ₐ[k] B} {φ₁ : B₁ →ₐ[k] B} {j₀ : (Spec (.of B₀)).asOver (Spec (.of k)) ⟶ Y}
  {j₁ : (Spec (.of B₁)).asOver (Spec (.of k)) ⟶ Y} (hj : IsOpenPair j₀ j₁)

/-- The image of the first chart. -/
def openLeft : Y.left.Opens :=
  haveI := hj.left
  j₀.left.opensRange

/-- The image of the second chart. -/
def openRight : Y.left.Opens :=
  haveI := hj.right
  j₁.left.opensRange

/-- The two images cover. -/
theorem openLeft_sup_openRight : openLeft hj ⊔ openRight hj = ⊤ :=
  top_le_iff.1 fun x _ ↦ hj.covers x

variable (hpb : IsPullback (algHomEquivSpec φ₀) (algHomEquivSpec φ₁) j₀ j₁)

include hj hpb

/-- The chart of the intersection is an open immersion. -/
theorem isOpenImmersion_inter : IsOpenImmersion (algHomEquivSpec φ₀ ≫ j₀).left := by
  have : IsOpenImmersion j₀.left := hj.left
  have : IsOpenImmersion (algHomEquivSpec φ₀).left :=
    MorphismProperty.of_isPullback (hpb.map (Over.forget _)).flip hj.right
  rw [Over.comp_left]
  infer_instance

/-- The chart of the intersection has the intersection as its image. -/
theorem coe_openLeft_inf_openRight :
    ((openLeft hj ⊓ openRight hj : Y.left.Opens) : Set Y.left) =
      Set.range (algHomEquivSpec φ₀ ≫ j₀).left := by
  refine Set.ext fun y ↦ ⟨fun ⟨⟨a, ha⟩, c, hc⟩ ↦ ?_, ?_⟩
  · obtain ⟨x, hx, -⟩ := Scheme.exists_preimage_of_isPullback
      (hpb.map (Over.forget _)) a c (ha.trans hc.symm)
    exact ⟨x, (congrArg j₀.left hx).trans ha⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨_, rfl⟩, (algHomEquivSpec φ₁).left x, (congrArg (fun m ↦ m.left x) hpb.w).symm⟩

end ClassicalLanglands.BunG.Chart
