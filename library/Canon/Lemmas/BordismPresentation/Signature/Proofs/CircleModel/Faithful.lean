/-
The model of the circle data is faithful and full.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.CircleModel.Exact
import Canon.Lemmas.BordismPresentation.Signature.Proofs.CircleModel.Classes
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ClosedSplit
import Canon.Lemmas.BordismPresentation.Signature.Proofs.Faithful
import Canon.Lemmas.BordismPresentation.Signature.Proofs.WeightsDetermine

/-!
# The model of the circle data is faithful and full

Let the data of a circle in a componentwise-signature bordism bicategory be forwarded to an input
of the circle and let the signature of the anomaly on the cylinder be a unit.  Then every 2-cell
between values of sentences in the model of the data is the value of a paragraph, and paragraphs
with one value in it have one value in every model of the braided presentation.

## Main results

* `BordismPresentation.Signature.ForwardsData.exists_paragraph_eq`: fullness.
* `BordismPresentation.Signature.ForwardsData.paragraph_eq`: faithfulness.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig BordismPresentation.Model
open RibbonGen₁ RibbonGen₂ ParagraphCalculus
open scoped Manifold ContDiff

noncomputable section

universe w v u₁

namespace BordismPresentation.Signature.ForwardsData

variable {B : ComponentwiseSignatureBordismBicategory} {D : ModularObjectData B.toSymMonBicat}
  {I : BuildInput} {hx : (B.obj D.obj).manifold = circleObj}
  {em : B.cells.bord (B.cells.obj_tensor_eq hx hx) hx D.mul ≅ I.data.mul}
  {ec : B.cells.bord hx (B.cells.obj_tensor_eq hx hx) D.comul ≅ I.data.comul}
  {eu : B.cells.bord B.cells.obj_unit_eq hx D.unit ≅ I.data.unit}
  {ee : B.cells.bord hx B.cells.obj_unit_eq D.counit ≅ I.data.counit}
  (h : ForwardsData B.cells D I hx em ec eu ee) (hI : I.IsCircleInput) (hD : D.IsModular)
  {x : TwoHom (B.hom (𝟙 D.obj)) (B.hom (𝟙 D.obj))}
  (hx₀ : TwoClass.mk x = B.hom₂ (dataValue D anomalyCylinder.{0})) {n : ℤ} (hn : IsUnit n)
  (hsig : Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens ⊤) n)
  {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}

include h hI hx₀ hn hsig

/-- **Every 2-cell between values of sentences is the value of a paragraph.** -/
theorem exists_paragraph_eq
    (γ : (modularModelOfData D hD).sentence f ⟶ (modularModelOfData D hD).sentence g) :
    ∃ p : Paragraph RibbonGen₂.{0} f g, (modularModelOfData D hD).paragraph p = γ := by
  obtain ⟨p, hp⟩ := h.exists_paragraph_bordismClass_eq hI hI.isAnomalyFree_data
    (B.hom₂ γ).bordismClass
  exact exists_paragraph_eq_of_over (ψ := modularModelOfData D hD) (φ := modularModelOfData D hD)
    (h.isShiftExact hI hD _ hx₀ hn hsig) p hp

/-- **Paragraphs with one value in the model of the data have one value in every model.** -/
theorem paragraph_eq {N : SymMonBicat.{w, v, u₁}} (φ : braidedPresentation.{0}.Model N)
    {p q : Paragraph RibbonGen₂.{0} f g}
    (e : (modularModelOfData D hD).paragraph p = (modularModelOfData D hD).paragraph q) :
    φ.paragraph p = φ.paragraph q := by
  refine paragraph_eq_of_isShiftExact (h.isShiftExact hI hD φ hx₀ hn hsig) hI
    (h.tameClass_muLoop hI hD)
    (fun p q e => h.bordismClass_eq_iff.1 (congrArg (fun γ => (B.hom₂ γ).bordismClass) e))
    (fun p => ?_) e
  obtain ⟨q₀, k, r, hs, h₀, hr, heq⟩ := exists_split_paragraph hI hI.isAnomalyFree_data p
  obtain ⟨X, hX, hreach⟩ := h.exists_isReached (p := q₀) h₀
  have hc : ∀ i, IsConnectedClass (B.hom₂ (dataValue D (r i))).bordismClass :=
    fun i => h.isConnectedClass (r := r i) (hr i)
  refine ⟨q₀, k, r, hs, ⟨X, hX, IsTame.of_isReached hreach⟩, fun i => ?_, ?_⟩
  · obtain ⟨V, hV, _⟩ := hc i
    exact ⟨V, hV, IsTame.of_preconnectedSpace V⟩
  · exact isClosedSplit_of_weightsDetermine weightsDetermine (fun _ _ _ _ _ _ e => e)
      ⟨X, hX, hreach⟩ hc fun i j e => heq i j (h.bordismClass_eq_iff.1 e)

end BordismPresentation.Signature.ForwardsData

end
