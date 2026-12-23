import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Existence
import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Injective

/-!
# The product with a link as a map of configurations

A configuration of the point of codimension `k + 1` has, for a label `x` of that codimension, one
configuration that is its product with the link at `x`.  So taking products is a natural map from
the configurations of the point to the configurations whose parts are collar parts at `x`.  It
takes configurations without top stratum to configurations without top stratum.

## Main definitions

* `CobordismSingularities.Collar.productConfig`: the product.
* `CobordismSingularities.Collar.productMap`: the natural map.

## Main results

* `CobordismSingularities.Collar.isProductConfig_productMap`: its strata are the products.
-/

open CategoryTheory Simplicial Opposite Canon.Bordism CobordismLow
open CobordismLow.Opens (fieldBord fieldBord_map_apply)
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  (hn : k < n) (hlink : ∀ i x, X.IsLink i x) (x : X.Label (Fin.last k).succ)

/-- The product of a configuration of the point with the link at a label. -/
def productConfig {σ : StructuredFamily (fieldStructure (configType (pointShape n k))) m K a}
    (hσ : IsConfig σ) : StructuredFamily (fieldStructure (configType X)) m K a :=
  (exists_isProductConfig hn hlink x hσ).choose

/-- The product is a configuration. -/
theorem isConfig_productConfig
    {σ : StructuredFamily (fieldStructure (configType (pointShape n k))) m K a}
    (hσ : IsConfig σ) : IsConfig (productConfig hn hlink x hσ) :=
  (exists_isProductConfig hn hlink x hσ).choose_spec.1

/-- Its strata are the products. -/
theorem isProductConfig_productConfig
    {σ : StructuredFamily (fieldStructure (configType (pointShape n k))) m K a}
    (hσ : IsConfig σ) : IsProductConfig x σ (productConfig hn hlink x hσ) :=
  (exists_isProductConfig hn hlink x hσ).choose_spec.2

/-- Each part of the product is a collar part at the label. -/
theorem isProductPart_productConfig
    {σ : StructuredFamily (fieldStructure (configType (pointShape n k))) m K a}
    (hσ : IsConfig σ) (β : Fin m) : IsProductPart x (productConfig hn hlink x hσ) β :=
  (isProductConfig_productConfig hn hlink x hσ).isProductPart
    (fun _ _ hz _ q hq ↦ ((strata_support_pointShape hn hσ hz).2 q).2 hq) β

/-- The product at one index and parameter, as a collar part configuration. -/
def productCell {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (σ : ((configSub (pointShape n k)).toDiagram.obj d).obj L) :
    ((collarPartSub X x).toDiagram.obj d).obj L :=
  ⟨productConfig (a := L.unop) hn hlink x σ.2,
    isConfig_productConfig hn hlink x σ.2, isProductPart_productConfig hn hlink x σ.2⟩

/-- **The product with the link at a label**, natural in the intervals, the parts and the
parameters. -/
def productMap : (configSub (pointShape n k)).toDiagram ⟶ (collarPartSub X x).toDiagram where
  app d :=
    { app := fun L ↦ ↾fun σ ↦ productCell hn hlink x σ
      naturality := fun L L' f ↦ by
        ext σ : 3
        refine Subtype.ext ?_
        let σ' := ((configSub (pointShape n k)).toDiagram.obj d).map f σ
        exact (isProductConfig_productConfig (a := L'.unop) hn hlink x σ'.2).unique
          ((isProductConfig_productConfig (a := L.unop) hn hlink x σ.2).reindex _ _ _)
          (isConfig_productConfig hn hlink x σ'.2)
          (((collarPartSub X x).toDiagram.obj d).map f (productCell hn hlink x σ)).2.1 }
  naturality d d' u := by
    ext L σ : 4
    refine Subtype.ext ?_
    let σ' := ((configSub (pointShape n k)).toDiagram.map u).app L σ
    let τ' := ((collarPartSub X x).toDiagram.map u).app L (productCell hn hlink x σ)
    refine (isProductConfig_productConfig (a := L.unop) hn hlink x σ'.2).unique ?_
      (isConfig_productConfig hn hlink x σ'.2) τ'.2.1
    show IsProductConfig x
      (((fieldBord (configType (pointShape n k))).map u).app L σ.1 :
        StructuredFamily (fieldStructure (configType (pointShape n k))) d'.1 _ L.unop)
      (((fieldBord (configType X)).map u).app L (productCell hn hlink x σ).1 :
        StructuredFamily (fieldStructure (configType X)) d'.1 _ L.unop)
    rw [fieldBord_map_apply, fieldBord_map_apply]
    exact (isProductConfig_productConfig (a := L.unop) hn hlink x σ.2).reindex _ _ _

/-- The strata of the image are the products. -/
theorem isProductConfig_productMap {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (σ : ((configSub (pointShape n k)).toDiagram.obj d).obj L) :
    IsProductConfig x
      (σ.1 : StructuredFamily (fieldStructure (configType (pointShape n k))) d.1
        (fun i ↦ (d.2.unop i).len) L.unop)
      (((productMap hn hlink x).app d).app L σ).1 :=
  isProductConfig_productConfig hn hlink x σ.2

end CobordismSingularities.Collar
