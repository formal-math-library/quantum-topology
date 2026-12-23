import Canon.CobordismSingularities.Collar.Proofs.EncodeProduct
import Canon.CobordismSingularities.Collar.Proofs.NonemptyModel
import Canon.CobordismSingularities.Collar.Proofs.PointBelow
import Canon.CobordismSingularities.Proofs.Assembly.FromPresentation

/-!
# Functors are pairs, from products of configurations

The point datum is a datum, so a presentation of its bordisms makes its encodings equivalences.
A product of its configurations with the link at a label that is an equivalence onto the collar
part, also without top stratum, then gives the model of that label.  So functors out of the
bordisms of a datum are pairs as soon as the two presentations, smoothing, these products and
excision are there.

## Main results

* `CobordismSingularities.isLabelModel_of_product_presentation`
* `CobordismSingularities.isWeakEquivalence_evalPairs_of_products`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)
open Canon.Bordism (StructuredFamily fieldStructure)
open CobordismSingularities.Excision (SmoothPresentation HasConfigSmoothing lowerSub
  lowerSub_le_configSub collarPartSub configSub configType encode encodeConfig
  attached_le_configSub belowToConfig isEquivFor_belowToConfig isConfigPartOf_configSub)
open CobordismSingularities.Collar (IsLabelModel IsProductConfig IsEmptyLink pointDatum)

noncomputable section

namespace CobordismSingularities

variable {n k : ℕ} {X : SingularityDatum n (k + 1)}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {H₀ : SmoothPresentation (Set.univ : Set (Σ j, (pointDatum n k X.length_le).toShape.Label j))
    (encode (pointDatum n k X.length_le).toShape X.length_le)}

/-- **The model of a link that is not empty, from a product of configurations.** -/
theorem isLabelModel_of_product_presentation (hC : IsTarget C) (hH₀ : Collar.KeepsLabels H₀)
    (hs₀ : ∀ m K, HasConfigSmoothing (pointDatum n k X.length_le).toShape m K)
    {g : Functor.uncurry.obj X.below.bord ⟶ (lowerSub X.toShape).toDiagram}
    (wι : Functor.uncurry.map X.inclusion ≫ encodeConfig X.toShape X.length_le X.isLink =
      g ≫ Sub.homOfLE (lowerSub_le_configSub X.toShape))
    {x : X.Label (Fin.last (k + 1))}
    (r₁ : (configSub (pointDatum n k X.length_le).toShape).toDiagram ⟶
      (collarPartSub X.toShape x).toDiagram)
    (hr : ∀ {d : Index n} {L : SimplexCategoryᵒᵖ}
      (σ : ((configSub (pointDatum n k X.length_le).toShape).toDiagram.obj d).obj L),
      IsProductConfig (X := X.toShape) x (σ.1 : StructuredFamily
          (fieldStructure (configType (pointDatum n k X.length_le).toShape)) d.1
            (fun i ↦ (d.2.unop i).len) L.unop)
        (((r₁.app d).app L σ).1 : StructuredFamily (fieldStructure (configType X.toShape)) d.1
          (fun i ↦ (d.2.unop i).len) L.unop))
    (hr₀ : IsEquivFor C (Sub.lift
      (Sub.homOfLE (lowerSub_le_configSub (pointDatum n k X.length_le).toShape) ≫ r₁ ≫
        (collarPartSub X.toShape x).ι) _ (Collar.mem_lowerSub_product r₁ hr)))
    (hr₁ : IsEquivFor C r₁) :
    IsLabelModel C g (encodeConfig X.toShape X.length_le X.isLink)
      ((Collar.part_le_attached (lowerSub X.toShape) (collarPartSub X.toShape) x).trans
        (attached_le_configSub X.toShape))
      (Collar.phiBelow (Collar.isProductLabel X x))
      (Collar.sourcePhi (Collar.isProductLabel X x)) (Collar.toSource (n - (k + 1)) n) := by
  have := Collar.isIso_pointBelowHom (c := k) X.length_le
  exact Collar.isLabelModel_of_product (Collar.isProductLabel X x) r₁ hr
    (Collar.isProductConfig_encode_sourcePhi _) hC wι
    (g₀ := belowToConfig H₀ fun z => forall_hasLabelsIn_iff_topEmpty hH₀ z) rfl
    (isEquivFor_belowToConfig H₀ (fun z => forall_hasLabelsIn_iff_topEmpty hH₀ z) hC hs₀)
    (H₀.isEquivFor hC hs₀ isConfigPartOf_configSub)
    (Collar.toSource_pointBordHom X.length_le).symm (.of_isLocal (isLocal_of_isIso _) hC) hr₀ hr₁

/-- **Functors are pairs, from products of configurations.** -/
theorem isWeakEquivalence_evalPairs_of_products (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C)
    {H : SmoothPresentation (Set.univ : Set (Σ j, X.toShape.Label j))
      (encode X.toShape X.length_le)}
    (hH : Collar.KeepsLabels H) (hs : ∀ m K, HasConfigSmoothing X.toShape m K)
    (hH₀ : Collar.KeepsLabels H₀)
    (hs₀ : ∀ m K, HasConfigSmoothing (pointDatum n k X.length_le).toShape m K)
    (he : IsEquivFor C (Sub.homOfLE (attached_le_configSub X.toShape)))
    (r₁ : ∀ x, ¬ IsEmptyLink X x → ((configSub (pointDatum n k X.length_le).toShape).toDiagram ⟶
      (collarPartSub X.toShape x).toDiagram))
    (hr : ∀ x hx, ∀ {d : Index n} {L : SimplexCategoryᵒᵖ}
      (σ : ((configSub (pointDatum n k X.length_le).toShape).toDiagram.obj d).obj L),
      IsProductConfig (X := X.toShape) x (σ.1 : StructuredFamily
          (fieldStructure (configType (pointDatum n k X.length_le).toShape)) d.1
            (fun i ↦ (d.2.unop i).len) L.unop)
        ((((r₁ x hx).app d).app L σ).1 : StructuredFamily (fieldStructure (configType X.toShape))
          d.1 (fun i ↦ (d.2.unop i).len) L.unop))
    (hr₀ : ∀ x hx, IsEquivFor C (Sub.lift
      (Sub.homOfLE (lowerSub_le_configSub (pointDatum n k X.length_le).toShape) ≫ r₁ x hx ≫
        (collarPartSub X.toShape x).ι) _ (Collar.mem_lowerSub_product (r₁ x hx) (hr x hx))))
    (hr₁ : ∀ x hx, IsEquivFor C (r₁ x hx)) :
    IsWeakEquivalence (X.evalPairs C) :=
  isWeakEquivalence_evalPairs_of_presentation hC hD hH hs he fun x hx =>
    isLabelModel_of_product_presentation (isTarget_of_isSymmetricMonoidalComplete hC) hH₀ hs₀ rfl
      (r₁ x hx) (hr x hx) (hr₀ x hx) (hr₁ x hx)

end CobordismSingularities

end
