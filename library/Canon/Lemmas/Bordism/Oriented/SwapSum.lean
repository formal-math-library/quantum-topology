/-
The oriented bordism bicategory with the disjoint union read from the right.
-/
import Canon.Lemmas.Bordism.Oriented.SymmetricCompanions

/-!
# Disjoint union with the second factor first

`(X, Y) ↦ Y ⊔ X` is a tensor product of the oriented bordism bicategory as good as `(X, Y) ↦ X ⊔ Y`:
with the same diffeomorphisms of disjoint unions, read backwards, it is symmetric monoidal.

## Main definitions

* `Oriented.CobBicat.swapTensor m`: the reversed disjoint union.
* `Oriented.CobBicat.swapSymMonCompanions m`: its symmetric monoidal data.
-/

namespace Oriented.CobBicat

open CategoryTheory CategoryTheory.Bicategory BordismB BordismB.TwoBordism
open scoped ContDiff CategoryTheory.Prod

noncomputable section

variable {m : ℕ}

/-- The disjoint union with the second factor first. -/
def swapTensor (m : ℕ) : CobBicat m × CobBicat m ⥤ᵖ CobBicat m where
  obj p := p.2.sum p.1
  map f := BordismB.sum f.2 f.1
  map₂ η := Class.sum η.2 η.1
  map₂_id f := Class.sum_id_id f.2 f.1
  map₂_comp η θ := Class.sum_vcomp η.2 θ.2 η.1 θ.1
  mapId p := tensorMapId p.2 p.1
  mapComp f g := tensorMapComp f.2 g.2 f.1 g.1
  map₂_whisker_left {_ _ _} f {g h} η := by
    refine (sum_hglue (Class.id f.2) η.2 (Class.id f.1) η.1).trans ?_
    rw [Class.sum_id_id]
    rfl
  map₂_whisker_right {_ _ _ f g} η h := by
    refine (sum_hglue η.2 (Class.id h.2) η.1 (Class.id h.1)).trans ?_
    rw [Class.sum_id_id]
    rfl
  map₂_associator f g h := sum_assocDiffeo f.2 f.1 g.2 g.1 h.2 h.1
  map₂_left_unitor f := (sum_leftUnitDiffeo f.2 f.1).trans (by rw [← tensorMapId_hom]; rfl)
  map₂_right_unitor f := (sum_rightUnitDiffeo f.2 f.1).trans (by rw [← tensorMapId_hom]; rfl)

/-- The companion system with this product. -/
def swapCompanions (m : ℕ) : TensorCompanions.{0, 0} (CobBicat m) where
  toCompanions := companions m
  tensor := swapTensor m
  sumTight φ ψ := Tight.sum ψ φ
  sumTight_refl a b := Tight.sum_refl b a
  sumTight_trans φ φ' ψ ψ' := Tight.sum_trans ψ ψ' φ φ'
  sumIso φ ψ := companionSum ψ φ
  sumIso_id a b := (tensorCompanions m).sumIso_id b a
  sumIso_comp φ φ' ψ ψ' := (tensorCompanions m).sumIso_comp ψ ψ' φ φ'
  sumCore p q := Sum.map q p
  isOver_sumCore hp hq := isCellMap_sum hq hp
  cell_sumCore hp hq := cell_sum hq hp

/-- Regrouping, for this product. -/
def swapAssocFamily (m : ℕ) :
    SquareFamily (tensorLeftAssoc (swapTensor m)) (tensorRightAssoc (swapTensor m)) where
  app X := (Tight.sumAssoc X.2 X.1.2 X.1.1).symm
  core f := (sumAssocBordism f.2 f.1.2 f.1.1).symm
  isOver f := isCellMap_symm (isOver_sumAssocBordism f.2 f.1.2 f.1.1)
  related η := Related.symm (exists_related_sumAssoc η.2 η.1.2 η.1.1)
  mapId X :=
    ⟨rightAssocIdDiffeo ((X.2, X.1.2), X.1.1), leftAssocIdDiffeo ((X.2, X.1.2), X.1.1),
      (congrArg (Class.vcomp _) (tensorMapId_hom _ _)).trans
        (sum_comp_ofDiffeo (CollarDiffeo.refl _) (cylinderSumIso X.1.2 X.1.1)
          (Class.ofDiffeo_refl _).symm (tensorMapId_hom _ _) _),
      ((congrArg (· ≫ _) ((((Pseudofunctor.id (CobBicat m)).prod (swapTensor m)).comp
          (swapTensor m)).map₂_id _)).trans (Category.id_comp _)).trans
        ((congrArg (Class.vcomp _) (tensorMapId_hom _ _)).trans
          (sum_comp_ofDiffeo (cylinderSumIso X.2 X.1.2) (CollarDiffeo.refl _) (tensorMapId_hom _ _)
            (Class.ofDiffeo_refl _).symm _)),
      fun w => by
        rcases w with w | w | w <;> rfl⟩
  mapComp {a b c} f g := by
    let P : (CobBicat m × CobBicat m) × CobBicat m → (CobBicat m × CobBicat m) × CobBicat m :=
      fun X => ((X.2, X.1.2), X.1.1)
    let f' : P a ⟶ P b := (f.2 ×ₘ f.1.2) ×ₘ f.1.1
    let g' : P b ⟶ P c := (g.2 ×ₘ g.1.2) ×ₘ g.1.1
    obtain ⟨Q, Q', hQ, hQ', hL, hR⟩ := (assocFamily m).symm.mapComp f' g'
    refine ⟨Q, Q', ?_, ?_, hL, hR⟩
    · exact (sum_comp_ofDiffeo (CollarDiffeo.refl _) (sumGlueDiffeo f.1.2 f.1.1 g.1.2 g.1.1).symm
        (Class.ofDiffeo_refl _).symm rfl _).trans ((rightAssoc_mapComp_hom f' g').symm.trans hQ)
    · exact (((congrArg (· ≫ _) ((((Pseudofunctor.id (CobBicat m)).prod (swapTensor m)).comp
        (swapTensor m)).map₂_id _)).trans (Category.id_comp _)).trans
          (sum_comp_ofDiffeo (sumGlueDiffeo f.2 f.1.2 g.2 g.1.2).symm (CollarDiffeo.refl _) rfl
            (Class.ofDiffeo_refl _).symm _)).trans ((leftAssoc_mapComp_hom f' g').symm.trans hQ')

/-- Removal of an empty first factor, for this product. -/
def swapLeftFamily (m : ℕ) :
    SquareFamily ((Bicategory.Prod.sectR (emptyObj m)
      (CobBicat m)).toPseudofunctor.comp (swapTensor m)) (Pseudofunctor.id (CobBicat m)) where
  app X := Tight.sumEmpty X
  core f := sumEmptyBordism f
  isOver f := isOver_sumEmptyBordism f
  related η := exists_related_sumEmpty η
  mapId X :=
    ⟨cylinderSumIso X (ClosedOrientedManifold.empty m), CollarDiffeo.refl _,
      ((congrArg (· ≫ _) ((swapTensor m).map₂_id _)).trans (Category.id_comp _)).trans
        (tensorMapId_hom _ _),
      (Class.ofDiffeo_refl _).symm, sumEmptyBordism_cylinder⟩
  mapComp f g :=
    ⟨((CollarDiffeo.refl _).sum
        (rightUnitDiffeo (BordismB.cylinder (ClosedOrientedManifold.empty m)) 1 one_pos).symm).trans
          (sumGlueDiffeo f (BordismB.cylinder (ClosedOrientedManifold.empty m)) g
            (BordismB.cylinder (ClosedOrientedManifold.empty m))).symm,
      CollarDiffeo.refl _,
      sum_comp_ofDiffeo (CollarDiffeo.refl _)
        (rightUnitDiffeo (BordismB.cylinder (ClosedOrientedManifold.empty m)) 1 one_pos).symm
        (Class.ofDiffeo_refl _).symm rfl _,
      (Class.ofDiffeo_refl _).symm, sumEmptyBordism_sumGlueDiffeo_glueL f g _,
      sumEmptyBordism_sumGlueDiffeo_glueR f g _⟩

/-- Removal of an empty second factor, for this product. -/
def swapRightFamily (m : ℕ) :
    SquareFamily ((Bicategory.Prod.sectL (CobBicat m)
      (emptyObj m)).toPseudofunctor.comp (swapTensor m)) (Pseudofunctor.id (CobBicat m)) where
  app X := Tight.emptySum X
  core f := emptySumBordism f
  isOver f := isOver_emptySumBordism f
  related η := exists_related_emptySum η
  mapId X :=
    ⟨cylinderSumIso (ClosedOrientedManifold.empty m) X, CollarDiffeo.refl _,
      ((congrArg (· ≫ _) ((swapTensor m).map₂_id _)).trans (Category.id_comp _)).trans
        (tensorMapId_hom _ _),
      (Class.ofDiffeo_refl _).symm, emptySumBordism_cylinder⟩
  mapComp f g :=
    ⟨((leftUnitDiffeo (BordismB.cylinder (ClosedOrientedManifold.empty m)) 1 one_pos).symm.sum
        (CollarDiffeo.refl _)).trans (sumGlueDiffeo
            (BordismB.cylinder (ClosedOrientedManifold.empty m)) f
          (BordismB.cylinder (ClosedOrientedManifold.empty m)) g).symm,
      CollarDiffeo.refl _,
      sum_comp_ofDiffeo (leftUnitDiffeo (BordismB.cylinder (ClosedOrientedManifold.empty m)) 1
          one_pos).symm
        (CollarDiffeo.refl _) rfl (Class.ofDiffeo_refl _).symm _,
      (Class.ofDiffeo_refl _).symm, emptySumBordism_sumGlueDiffeo_glueL f g _,
      emptySumBordism_sumGlueDiffeo_glueR f g _⟩

/-- The monoidal data of this product. -/
def swapMonoidalCompanions (m : ℕ) : MonoidalCompanions (swapCompanions m) where
  unit := emptyObj m
  assoc := (swapAssocFamily m).naturalEquiv
  left := (swapLeftFamily m).naturalEquiv
  right := (swapRightFamily m).naturalEquiv
  assoc_hom_canonical φ ψ χ := assocInv_canonical χ ψ φ
  assoc_inv_canonical φ ψ χ := assoc_canonical χ ψ φ
  pentagon_app _ _ _ _ := ClosedOrientedManifold.OrientedDiffeo.ext fun x => by
    rcases x with x | x | x | x <;> rfl
  left_triangle_app _ _ := ClosedOrientedManifold.OrientedDiffeo.ext fun x => by
    rcases x with x | x | x
    · rfl
    · rfl
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) x
  middle_triangle_app _ _ := ClosedOrientedManifold.OrientedDiffeo.ext fun x => by
    rcases x with x | x | x
    · rfl
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) x
    · rfl
  right_triangle_app _ _ := ClosedOrientedManifold.OrientedDiffeo.ext fun x => by
    rcases x with x | x | x
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) x
    · rfl
    · rfl
  pentagon_core _ _ _ _ := funext fun x => by rcases x with x | x | x | x <;> rfl
  left_triangle_core _ _ := funext fun x => by
    rcases x with x | x | x
    · rfl
    · rfl
    · exact ((isEmpty_cylinder_empty m).false x).elim
  middle_triangle_core _ _ := funext fun x => by
    rcases x with x | x | x
    · rfl
    · exact ((isEmpty_cylinder_empty m).false x).elim
    · rfl
  right_triangle_core _ _ := funext fun x => by
    rcases x with x | x | x
    · exact ((isEmpty_cylinder_empty m).false x).elim
    · rfl
    · rfl

/-- The exchange, for this product. -/
def swapBraidFamily (m : ℕ) :
    SquareFamily (swapTensor m)
      ((Bicategory.Prod.swap (CobBicat m) (CobBicat m)).toPseudofunctor.comp (swapTensor m)) where
  app P := Tight.sumComm P.2 P.1
  core f := sumCommBordism f.2 f.1
  isOver f := isOver_sumCommBordism f.2 f.1
  related η := exists_related_sumComm η.2 η.1
  mapId P := (braidFamily m).mapId (P.2, P.1)
  mapComp f g := (braidFamily m).mapComp (f.2 ×ₘ f.1) (g.2 ×ₘ g.1)

/-- The symmetric monoidal data of this product. -/
def swapSymMonCompanions (m : ℕ) : SymMonCompanions (swapCompanions m) where
  toMonoidalCompanions := swapMonoidalCompanions m
  braid := (swapBraidFamily m).naturalEquiv
  braid_canonical φ ψ := braid_canonical ψ φ
  symm_app _ _ := ClosedOrientedManifold.OrientedDiffeo.ext fun x => by
    rcases x with x | x <;> rfl
  symm_core _ _ := funext fun x => by rcases x with x | x <;> rfl
  hexR_app _ _ _ := ClosedOrientedManifold.OrientedDiffeo.ext fun x => by
    rcases x with x | x | x <;> rfl
  hexS_app _ _ _ := ClosedOrientedManifold.OrientedDiffeo.ext fun x => by
    rcases x with (x | x) | x <;> rfl
  hexR_core _ _ _ := funext fun x => by rcases x with x | x | x <;> rfl
  hexS_core _ _ _ := funext fun x => by rcases x with (x | x) | x <;> rfl

end

end Oriented.CobBicat
