import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Map
import Canon.CobordismSingularities.Collar.Proofs.ProductEquiv
import Canon.CobordismSingularities.Proofs.Assembly.FromProducts
import Canon.CobordismSingularities.Proofs.Excision.TopCompressed

/-!
# Functors are pairs, from the decoding of collar parts

The products with the links are natural maps of configurations, and equivalences onto the collar
parts when the collar parts whose top stratum avoids the odd collar coordinates come from factors.
So functors out of the bordisms of a datum are pairs as soon as the two presentations, smoothing,
this decoding and excision are there.

## Main results

* `CobordismSingularities.isWeakEquivalence_evalPairs_of_decode`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)
open Canon.Bordism (StructuredFamily fieldStructure)
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Excision (SmoothPresentation HasConfigSmoothing collarPartSub configSub
  configType codim coordPart oddCollarCoords encode attached_le_configSub topCompressedSub
  isWeakEquivalence_topCompressed_collarPart)
open CobordismSingularities.Collar (IsProductConfig IsEmptyLink pointDatum pointShape productMap
  isProductConfig_productMap)

noncomputable section

namespace CobordismSingularities

variable {n k : ℕ} {X : SingularityDatum n (k + 1)}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {H₀ : SmoothPresentation (Set.univ : Set (Σ j, (pointDatum n k X.length_le).toShape.Label j))
    (encode (pointDatum n k X.length_le).toShape X.length_le)}

/-- **Functors are pairs, from decoding.** -/
theorem isWeakEquivalence_evalPairs_of_decode (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C)
    {H : SmoothPresentation (Set.univ : Set (Σ j, X.toShape.Label j))
      (encode X.toShape X.length_le)}
    (hH : Collar.KeepsLabels H) (hs : ∀ m K, HasConfigSmoothing X.toShape m K)
    (hH₀ : Collar.KeepsLabels H₀)
    (hs₀ : ∀ m K, HasConfigSmoothing (pointDatum n k X.length_le).toShape m K)
    (he : IsEquivFor C (Sub.homOfLE (attached_le_configSub X.toShape)))
    (hdec : ∀ x, ¬ IsEmptyLink X x → ∀ {d : Index n} {L : SimplexCategoryᵒᵖ}
      (τ : ((fieldBord (configType X.toShape)).obj d).obj L), (collarPartSub X.toShape x).Mem τ →
      (∀ p, codim (value (τ : StructuredFamily (fieldStructure (configType X.toShape)) d.1
          (fun i ↦ (d.2.unop i).len) L.unop) p) = k + 1 →
        ∀ q ∈ oddCollarCoords k, coordPart n p.1.1.1 q = 0) →
      ∃ σ : ((fieldBord (configType (pointShape n k))).obj d).obj L,
        (configSub (pointShape n k)).Mem σ ∧
          IsProductConfig (X := X.toShape) x
            (σ : StructuredFamily (fieldStructure (configType (pointShape n k))) d.1
              (fun i ↦ (d.2.unop i).len) L.unop)
            (τ : StructuredFamily (fieldStructure (configType X.toShape)) d.1
              (fun i ↦ (d.2.unop i).len) L.unop)) :
    IsWeakEquivalence (X.evalPairs C) := by
  have hT : IsTarget C := isTarget_of_isSymmetricMonoidalComplete hC
  have hne : ∀ x, ¬ IsEmptyLink X x → ∃ j, (X.link (Fin.last k) x j).Nonempty := fun x hx ↦
    (not_forall.1 hx).imp fun _ hj ↦ Set.nonempty_iff_ne_empty.2 hj
  refine isWeakEquivalence_evalPairs_of_products hC hD hH hs hH₀ hs₀ he
    (fun x _ ↦ productMap (X := X.toShape) X.length_le X.isLink x)
    (fun x _ _ _ σ ↦ isProductConfig_productMap (X := X.toShape) X.length_le X.isLink x σ)
    (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨j, hj⟩ := hne x hx
    exact Collar.isEquivFor_lowerProduct (productMap (X := X.toShape) X.length_le X.isLink x)
      (fun σ ↦ isProductConfig_productMap (X := X.toShape) X.length_le X.isLink x σ)
      X.length_le (X.isLink (Fin.last k) x) hj (hdec x hx) hT
  · obtain ⟨j, hj⟩ := hne x hx
    exact Collar.isEquivFor_product (productMap (X := X.toShape) X.length_le X.isLink x)
      (fun σ ↦ isProductConfig_productMap (X := X.toShape) X.length_le X.isLink x σ)
      X.length_le (X.isLink (Fin.last k) x) hj (hdec x hx) hT (T := topCompressedSub X.toShape)
      (fun _ ↦ Iff.rfl) (fun d ↦ isWeakEquivalence_topCompressed_collarPart (X := X.toShape) x d)

end CobordismSingularities

end
