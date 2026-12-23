import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct
import Canon.CobordismSingularities.Collar.Proofs.Export
import Canon.CobordismSingularities.Collar.Proofs.PointBord
import Canon.CobordismSingularities.Proofs.Excision.EncodeConfig
import Canon.CobordismSingularities.Proofs.Excision.StrataExt
import Canon.CobordismSingularities.Proofs.Excision.Theorem

/-!
# The model of a link that is not empty

The bordisms with free boundary with exact collar and supported wall are those of the datum of a
point.  Encoded there and multiplied with the link at a label they give collar parts at it.  When
these agree, stratum by stratum, with the encoded products with the link, and encoding and the
multiplication are equivalences for a target, the encoded products are a model of the collar part
of the label.

## Main results

* `CobordismSingularities.Collar.mem_lowerSub_product`: a product without top stratum.
* `CobordismSingularities.Collar.sourcePhi_comp_encodeConfig`: the equation from the strata.
* `CobordismSingularities.Collar.isLabelModel_of_product`: the model.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Canon.Bordism CobordismLow
  CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} {X : SingularityDatum n (k + 1)} {x : X.Label (Fin.last (k + 1))}
  (hx : IsProductLabel X x)
  (r₁ : (configSub (pointDatum n k X.length_le).toShape).toDiagram ⟶
    (collarPartSub X.toShape x).toDiagram)
  (hr : ∀ {d : Index n} {L : SimplexCategoryᵒᵖ}
    (σ : ((configSub (pointDatum n k X.length_le).toShape).toDiagram.obj d).obj L),
    IsProductConfig (X := X.toShape) x (σ.1 : StructuredFamily
        (fieldStructure (configType (pointDatum n k X.length_le).toShape)) d.1
          (fun i ↦ (d.2.unop i).len) L.unop)
      (((r₁.app d).app L σ).1 : StructuredFamily (fieldStructure (configType X.toShape)) d.1
        (fun i ↦ (d.2.unop i).len) L.unop))
  (hbulk : ∀ {d : Index n} {L : SimplexCategoryᵒᵖ}
    (p : ((sourceSub (n - (k + 1)) n).toDiagram.obj d).obj L),
    IsProductConfig (X := X.toShape) x
      (encodeFields (a := L.unop) (X := (pointDatum n k X.length_le).toShape) X.length_le
        (((pointBordHom (c := k) X.length_le).app d).app L p))
      (encodeFields (a := L.unop) (X := X.toShape) X.length_le
        (((sourcePhi hx).app d).app L p)))

include hr in
/-- The product of a configuration without top stratum has none. -/
theorem mem_lowerSub_product {d : Index n} {L : SimplexCategoryᵒᵖ}
    (σ : ((lowerSub (pointDatum n k X.length_le).toShape).toDiagram.obj d).obj L) :
    (Sub.inter (lowerSub X.toShape) (collarPartSub X.toShape x)).Mem
      (((Sub.homOfLE (lowerSub_le_configSub (pointDatum n k X.length_le).toShape) ≫ r₁ ≫
        (collarPartSub X.toShape x).ι).app d).app L σ) := by
  let σ₀ : ((configSub (pointDatum n k X.length_le).toShape).toDiagram.obj d).obj L :=
    ⟨σ.1, σ.2.1⟩
  let τ : StructuredFamily (fieldStructure (configType X.toShape)) d.1
    (fun i ↦ (d.2.unop i).len) L.unop := ((r₁.app d).app L σ₀).1
  refine ⟨⟨((r₁.app d).app L σ₀).2.1, fun q ↦ ?_⟩, ((r₁.app d).app L σ₀).2⟩
  show codim (Opens.value τ q) ≤ k
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 q.2
  have hmem : (((foldedCoord q.1.1.1 (Opens.value τ q), q.1.1.2), q.1.2), Opens.value τ q) ∈
      strata τ β := ⟨q.1, hβ, rfl⟩
  rcases ((hr σ₀).strata_eq β).subset hmem with ⟨-, zS, ⟨p, hp, rfl⟩, hc, -⟩ | h
  · have hle : codim (Opens.value
        (σ.1 : StructuredFamily (fieldStructure (configType (pointDatum n k X.length_le).toShape))
          d.1 (fun i ↦ (d.2.unop i).len) L.unop) ⟨p, Set.mem_iUnion.2 ⟨β, hp⟩⟩) ≤ k := σ.2.2 _
    exact absurd (hc.symm.trans_le hle) (by omega)
  · exact codim_le_of_mem_productSet h

include hr hbulk in
/-- **The equation from the strata**: the encoded product is the product of the encoded bordism of
the point datum, as configurations with the same strata are equal. -/
theorem sourcePhi_comp_encodeConfig :
    sourcePhi hx ≫ encodeConfig (X := X.toShape) X.length_le X.isLink =
      (pointBordHom (c := k) X.length_le ≫
        encodeConfig (X := (pointDatum n k X.length_le).toShape) X.length_le
          (pointDatum n k X.length_le).isLink ≫ r₁) ≫
        Sub.homOfLE ((part_le_attached (lowerSub X.toShape) (collarPartSub X.toShape) x).trans
          (attached_le_configSub X.toShape)) := by
  ext d L p
  let σ := ((encodeConfig (X := (pointDatum n k X.length_le).toShape) X.length_le
    (pointDatum n k X.length_le).isLink).app d).app L
      (((pointBordHom (c := k) X.length_le).app d).app L p)
  refine Subtype.ext (IsConfig.eq_of_strata_eq
    (σ := encodeFields (a := L.unop) (X := X.toShape) X.length_le
      (((sourcePhi hx).app d).app L p))
    (isConfig_encodeFields X.length_le X.isLink _) ((r₁.app d).app L σ).2.1
    ((hbulk p).intervals_eq.trans (hr σ).intervals_eq.symm)
    fun β => ((hbulk p).strata_eq β).trans ((hr σ).strata_eq β).symm)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {g : Functor.uncurry.obj X.below.bord ⟶ (lowerSub X.toShape).toDiagram}
  {g₀ : Functor.uncurry.obj (pointDatum n k X.length_le).below.bord ⟶
    (lowerSub (pointDatum n k X.length_le).toShape).toDiagram}
  {a₀ : Functor.uncurry.obj (PBordFrGamma (n - (k + 1) + 1) n) ⟶
    Functor.uncurry.obj (pointDatum n k X.length_le).below.bord}

include hr hbulk in
/-- **The model of a link that is not empty.** -/
theorem isLabelModel_of_product (hC : IsTarget C)
    (wι : Functor.uncurry.map X.inclusion ≫ encodeConfig (X := X.toShape) X.length_le X.isLink =
      g ≫ Sub.homOfLE (lowerSub_le_configSub X.toShape))
    (w₀ : Functor.uncurry.map (pointDatum n k X.length_le).inclusion ≫
        encodeConfig (X := (pointDatum n k X.length_le).toShape) X.length_le
          (pointDatum n k X.length_le).isLink =
      g₀ ≫ Sub.homOfLE (lowerSub_le_configSub (pointDatum n k X.length_le).toShape))
    (hg₀ : IsEquivFor C g₀)
    (hf₀ : IsEquivFor C (encodeConfig (X := (pointDatum n k X.length_le).toShape) X.length_le
      (pointDatum n k X.length_le).isLink))
    (wa : a₀ ≫ Functor.uncurry.map (pointDatum n k X.length_le).inclusion =
      toSource (n - (k + 1)) n ≫ pointBordHom (c := k) X.length_le)
    (ha₀ : IsEquivFor C a₀)
    (hr₀ : IsEquivFor C (Sub.lift
      (Sub.homOfLE (lowerSub_le_configSub (pointDatum n k X.length_le).toShape) ≫ r₁ ≫
        (collarPartSub X.toShape x).ι) _ (mem_lowerSub_product r₁ hr)))
    (hr₁ : IsEquivFor C r₁) :
    IsLabelModel C g (encodeConfig (X := X.toShape) X.length_le X.isLink)
      ((part_le_attached (lowerSub X.toShape) (collarPartSub X.toShape) x).trans
        (attached_le_configSub X.toShape))
      (phiBelow hx) (sourcePhi hx) (toSource (n - (k + 1)) n) := by
  have := isIso_pointBordHom (c := k) X.length_le
  exact isLabelModel_of_factor wι (phiBelow_comp_inclusion hx) wa ha₀
    (.of_isLocal (isLocal_of_isIso _) hC) w₀ hg₀ hf₀ ((cancel_mono (Sub.ι _)).1 rfl) hr₀ hr₁
    (sourcePhi_comp_encodeConfig hx r₁ hr hbulk)

end CobordismSingularities.Collar

end
