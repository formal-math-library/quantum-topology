import Canon.Other.Proofs.Category.GammaCategory.Map

/-!
# Monoidal transformations from transformations of categories over Segal's category

Two maps of diagrams of categories over finite pointed sets give braided monoidal functors at
`⟨1⟩`.  A family of natural transformations at every `⟨m⟩`, compatible with the maps to `⟨1⟩`,
gives a monoidal natural transformation between them.

## Main result

* `CobordismLow.DimensionOne.isMonoidal_of_levelwise`
-/

open CategoryTheory MonoidalCategory
open Canon Canon.GammaCategory Canon.SegalGamma

namespace CobordismLow.DimensionOne

variable {P Q : GammaCategory} {τ σ : P.diagram ⟶ Q.diagram}
  (η : ∀ m, GammaCategory.levelMap τ m ⟶ GammaCategory.levelMap σ m)
  (η₁ : underlyingMap τ ⟶ underlyingMap σ)
  (h : ∀ {m : ℕ} (a : SegalGamma.mk m ⟶ SegalGamma.mk 1) (W : P.Level m),
    (Q.pr a).map ((η m).app W) ≫ (mapCmp σ a W).hom =
      (mapCmp τ a W).hom ≫ η₁.app ((P.pr a).obj W))

include h

/-- The transformation at `⟨1⟩` commutes with the comparison at a decomposition. -/
theorem tensorMap_comp_mapSumIso {m : ℕ} {a b c : SegalGamma.mk m ⟶ SegalGamma.mk 1}
    (e : IsSum a b c) (W : P.Level m) :
    tensorMap (η₁.app ((P.pr a).obj W)) (η₁.app ((P.pr b).obj W)) ≫ (mapSumIso σ e W).hom =
      (mapSumIso τ e W).hom ≫ η₁.app ((P.pr c).obj W) := by
  have inv_nat : ∀ a : SegalGamma.mk m ⟶ SegalGamma.mk 1,
      η₁.app ((P.pr a).obj W) ≫ (mapCmp σ a W).inv =
        (mapCmp τ a W).inv ≫ (Q.pr a).map ((η m).app W) := fun a => by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [mapSumIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, tensorMap_comp, inv_nat, inv_nat, ← tensorMap_comp, Category.assoc,
    ← Category.assoc (tensorMap ((Q.pr a).map _) _), sumIso_naturality, Category.assoc, h]

/-- A family of transformations compatible with the maps to `⟨1⟩` is monoidal at `⟨1⟩`. -/
theorem isMonoidal_of_levelwise : NatTrans.IsMonoidal η₁ where
  unit := by
    let W := lift (P := P) fun i : Fin 0 => i.elim0
    change (mapUnitIso τ).hom ≫ η₁.app P.unitObj = (mapUnitIso σ).hom
    have n : η₁.app P.unitObj ≫ (underlyingMap σ).map (baseIso W).hom =
        (underlyingMap τ).map (baseIso W).hom ≫ η₁.app ((P.pr (base 0)).obj W) :=
      (η₁.naturality _).symm
    rw [← cancel_mono ((underlyingMap σ).mapIso (baseIso W)).hom, Functor.mapIso_hom,
      Category.assoc, n, ← Category.assoc, mapUnitIso_eq, mapUnitIso_eq]
    simp only [mapBaseIso, Iso.trans_hom, Category.assoc]
    rw [← h, ← Category.assoc, baseIso_naturality]
  tensor x y := by
    change (mapTensorIso τ x y).hom ≫ η₁.app (tensor x y) =
      tensorMap (η₁.app x) (η₁.app y) ≫ (mapTensorIso σ x y).hom
    let W := lift ![x, y]
    have key : (mapTensorIso τ ((P.pr (proj 2 0)).obj W) ((P.pr (proj 2 1)).obj W)).hom ≫
          η₁.app (tensor ((P.pr (proj 2 0)).obj W) ((P.pr (proj 2 1)).obj W)) =
        tensorMap (η₁.app _) (η₁.app _) ≫ (mapTensorIso σ _ _).hom := by
      rw [← cancel_mono ((underlyingMap σ).mapIso (sumIso isSum_two W)).hom, Functor.mapIso_hom,
        Category.assoc, Category.assoc, mapTensorIso_eq, tensorMap_comp_mapSumIso η η₁ h,
        ← η₁.naturality, ← Category.assoc, mapTensorIso_eq]
    let A := fstIso x y
    let B := sndIso x y
    rw [← cancel_epi (tensorIso' ((underlyingMap τ).mapIso A) ((underlyingMap τ).mapIso B)).hom,
      tensorIso'_hom, Functor.mapIso_hom, Functor.mapIso_hom, ← Category.assoc,
      mapTensorIso_naturality, Category.assoc, η₁.naturality, reassoc_of% key,
      ← mapTensorIso_naturality, ← Category.assoc, ← Category.assoc, tensorMap_comp,
      tensorMap_comp, η₁.naturality, η₁.naturality]

end CobordismLow.DimensionOne
