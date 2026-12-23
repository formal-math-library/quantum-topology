import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerPowerRestriction
import Canon.HigherFusion.Condensation.Proofs.Presheaves.EnrichmentSegal
import Canon.Lemmas.HigherCat.Suspension

/-!
# Maps into the morphisms of a family over a base

The maps of a diagram `A` into the morphisms over a base from `x` to `y` are the maps over the base
from `x` into the power of `y` by `A`, naturally in `A`. So restriction along a map of diagrams is
a weak equivalence into the morphisms as soon as restriction of the powers is one on the maps over
the base out of `x`.

## Main definitions

* `HigherFusion.Condensation.mapsAlongPowerIso`: the identification.

## Main results

* `HigherFusion.Condensation.isWeakEquivalence_precomp_mapsAlongLevels`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

attribute [local instance] Functor.functorCategoryMonoidalClosed

universe u

namespace HigherFusion.Condensation

open Canon Canon.MultiSimplicialSpace

section Swap

variable {J : Type} [SmallCategory J] {X Y Y' Z Z' : J ⥤ SSet.{u}}

/-- A map into an exponential goes, as a vertex, to its transpose. -/
theorem diagramExpIso_ofHom (h : Y ⟶ diagramExp X Z) :
    (mapSpace.diagramExpIso X Y Z).hom.app _ (mapSpace.ofHom h) =
      mapSpace.ofHom (uncurry h) := by
  let π : Y ⋙ tensorRight (Δ[0] : SSet.{u}) ⟶ Y := mapSpace.ofHom (𝟙 Y)
  have e : mapSpace.ofHom h = π ≫ h :=
    NatTrans.ext (funext fun _ => ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (Category.id_comp _))).symm)
  change (mapSpace.tensorAssocIso X Y (SSet.stdSimplex.obj ⦋0⦌)).hom ≫
    uncurry (mapSpace.ofHom h) = _
  rw [e]
  refine (congrArg (_ ≫ ·) (uncurry_natural_left π h)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine Eq.trans (congrArg (· ≫ uncurry h) (?_ : _ = mapSpace.ofHom (𝟙 (X ⊗ Y)))) ?_
  · refine NatTrans.ext (funext fun j => SSet.hom_ext fun m => ?_)
    ext z
    rfl
  · exact NatTrans.ext (funext fun _ => (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.id_comp _)))

/-- A transpose, as a vertex, comes from the map out of the product. -/
theorem diagramExpIso_inv_ofHom (g : X ⊗ Y ⟶ Z) :
    (mapSpace.diagramExpIso X Y Z).inv.app _ (mapSpace.ofHom g) =
      mapSpace.ofHom (curry g) := by
  have e := diagramExpIso_ofHom (curry g)
  rw [uncurry_curry] at e
  rw [← e, ← NatTrans.comp_app_apply, Iso.hom_inv_id]
  rfl

/-- Maps into exponentials with the two sources exchanged. -/
noncomputable def swapExp (X Y Z : J ⥤ SSet.{u}) :
    mapSpace Y (diagramExp X Z) ≅ mapSpace X (diagramExp Y Z) :=
  mapSpace.diagramExpIso X Y Z ≪≫
    { hom := mapSpace.precomp (β_ Y X).hom Z
      inv := mapSpace.precomp (β_ Y X).inv Z
      hom_inv_id := by rw [← mapSpace.precomp_comp, Iso.inv_hom_id, mapSpace.precomp_id]
      inv_hom_id := by rw [← mapSpace.precomp_comp, Iso.hom_inv_id, mapSpace.precomp_id] } ≪≫
    (mapSpace.diagramExpIso Y X Z).symm

/-- Exchanging the sources of a transpose. -/
theorem swapExp_ofHom (g : X ⊗ Y ⟶ Z) :
    (swapExp X Y Z).hom.app _ (mapSpace.ofHom (curry g)) =
      mapSpace.ofHom (curry ((β_ Y X).hom ≫ g)) := by
  change (mapSpace.diagramExpIso Y X Z).inv.app _ ((mapSpace.precomp (β_ Y X).hom Z).app _
    ((mapSpace.diagramExpIso X Y Z).hom.app _ (mapSpace.ofHom (curry g)))) = _
  rw [diagramExpIso_ofHom, uncurry_curry, mapSpace.precomp_ofHom, diagramExpIso_inv_ofHom]

/-- Exchanging the sources is natural in the target. -/
theorem swapExp_postcomp (g : Z ⟶ Z') :
    mapSpace.postcomp Y ((ihom X).map g) ≫ (swapExp X Y Z').hom =
      (swapExp X Y Z).hom ≫ mapSpace.postcomp X ((ihom Y).map g) := by
  have h : mapSpace.postcomp (X ⊗ Y) g ≫ mapSpace.precomp (β_ Y X).hom Z' =
      mapSpace.precomp (β_ Y X).hom Z ≫ mapSpace.postcomp (Y ⊗ X) g := postcomp_precomp g _
  simp only [swapExp, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, diagramExpIso_map, Category.assoc, reassoc_of% h]
  have e : (mapSpace.diagramExpIso Y X Z).inv ≫ mapSpace.postcomp X ((ihom Y).map g) =
      mapSpace.postcomp (Y ⊗ X) g ≫ (mapSpace.diagramExpIso Y X Z').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, diagramExpIso_map]
  simp only [Category.assoc, e]

/-- Exchanging the sources turns restriction into restriction of exponentials. -/
theorem swapExp_precomp (f : Y ⟶ Y') :
    mapSpace.precomp f (diagramExp X Z) ≫ (swapExp X Y Z).hom =
      (swapExp X Y' Z).hom ≫ mapSpace.postcomp X ((MonoidalClosed.pre f).app Z) := by
  have h : mapSpace.precomp (X ◁ f) Z ≫ mapSpace.precomp (β_ Y X).hom Z =
      mapSpace.precomp (β_ Y' X).hom Z ≫ mapSpace.precomp (f ▷ X) Z := by
    rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp,
      BraidedCategory.braiding_naturality_left]
  simp only [swapExp, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, mapSpace.diagramExpIso_precomp, Category.assoc, reassoc_of% h]
  have e : (mapSpace.diagramExpIso Y' X Z).inv ≫
      mapSpace.postcomp X ((MonoidalClosed.pre f).app Z) =
      mapSpace.precomp (f ▷ X) Z ≫ (mapSpace.diagramExpIso Y X Z).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, mapSpace.diagramExpIso_postcomp]
  simp only [Category.assoc, e]

end Swap

variable (n : ℕ)

/-- The values with first index the point, as the diagrams of morphisms read them. -/
abbrev rowSlice : MultiSimplicialSpace.{u} (n + 1) ⥤ MultiSimplicialSpace.{u} n :=
  (Functor.whiskeringLeft _ _ _).obj (zeroFirst n).op

/-- The two ways of putting a point in front of the indices agree. -/
def zeroFirstIso : vertexIndex n ≅ zeroFirst n :=
  NatIso.ofComponents
    (fun _ => Pi.isoMk fun i => eqToIso (by induction i using Fin.cases <;> rfl))
    fun {v v'} f => funext fun i => by
      induction i using Fin.cases with
      | zero => exact (Category.comp_id (𝟙 ⦋0⦌)).trans (Category.id_comp (𝟙 ⦋0⦌)).symm
      | succ j => exact (Category.comp_id (f j)).trans (Category.id_comp (f j)).symm

/-- Diagrams constant in the first index are left adjoint to the values with first index the
point. -/
def rowAdjunction : innerConst.{u} n ⊣ rowSlice.{u} n :=
  ((innerIndexAdjunction n).ofNatIsoRight (zeroFirstIso n)).op.whiskerLeft SSet.{u}

variable {n} (W : MultiSimplicialSpace.{u} (n + 1))

/-- Maps into the values with first index the point of an exponential are maps into the power. -/
noncomputable def rowMapSpaceIso (A : MultiSimplicialSpace.{u} n)
    (Z : MultiSimplicialSpace.{u} (n + 1)) :
    mapSpace A ((rowSlice n).obj (diagramExp W Z)) ≅
      mapSpace W (diagramExp ((innerConst n).obj A) Z) :=
  mapSpace.adjointIso (rowAdjunction n) A (diagramExp W Z) ≪≫ swapExp W ((innerConst n).obj A) Z

/-- The identification is natural in the target. -/
theorem rowMapSpaceIso_postcomp (A : MultiSimplicialSpace.{u} n)
    {Z Z' : MultiSimplicialSpace.{u} (n + 1)} (g : Z ⟶ Z') :
    mapSpace.postcomp A ((rowSlice n).map ((ihom W).map g)) ≫ (rowMapSpaceIso W A Z').hom =
      (rowMapSpaceIso W A Z).hom ≫
        mapSpace.postcomp W ((ihom ((innerConst n).obj A)).map g) := by
  simp only [rowMapSpaceIso, Iso.trans_hom]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (mapSpace.postcomp_adjointIso (rowAdjunction n) A ((ihom W).map g))).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) (swapExp_postcomp g)).trans (Category.assoc _ _ _).symm

/-- The identification turns restriction into restriction of powers. -/
theorem rowMapSpaceIso_precomp {A A' : MultiSimplicialSpace.{u} n} (f : A ⟶ A')
    (Z : MultiSimplicialSpace.{u} (n + 1)) :
    mapSpace.precomp f ((rowSlice n).obj (diagramExp W Z)) ≫ (rowMapSpaceIso W A Z).hom =
      (rowMapSpaceIso W A' Z).hom ≫
        mapSpace.postcomp W ((MonoidalClosed.pre ((innerConst n).map f)).app Z) := by
  simp only [rowMapSpaceIso, Iso.trans_hom]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (precomp_adjointIso (rowAdjunction n) f (diagramExp W Z))).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) (swapExp_precomp ((innerConst n).map f))).trans
    (Category.assoc _ _ _).symm

variable {B : MultiSimplicialSpace.{u} (n + 1)} (x y : Over B) (A : MultiSimplicialSpace.{u} n)

/-- The projection to the base at the levels with first index the point. -/
theorem mapsAlongPoint_eq_rowSlice_map :
    (mapsAlongPoint x : pointDiagram n ⟶ (rowSlice n).obj (diagramExp x.left B)) =
      (rowSlice n).map (curry (fst x.left (pointDiagram (n + 1)) ≫ x.hom)) := by
  refine NatTrans.ext (funext fun k => SSet.yonedaEquiv.injective ?_)
  let c := op ((zeroFirst n).obj k.unop)
  have e : curry (alongBase x k) = (isTerminalPointDiagram (n + 1)).from (mapSpace.uliftCorep c) ≫
      curry (fst x.left (pointDiagram (n + 1)) ≫ x.hom) := by
    rw [← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  have hv : SSet.yonedaEquiv (mapPoint (alongBase x k)) = mapSpace.ofHom (alongBase x k) :=
    Equiv.apply_symm_apply _ _
  change SSet.yonedaEquiv (mapPoint (alongBase x k) ≫ (rowIso x.left B k).hom) = _
  rw [SSet.yonedaEquiv_comp, hv]
  change (mapSpace.evalUliftCorep c (diagramExp x.left B)).hom.app _
    ((mapSpace.diagramExpIso x.left _ B).inv.app _ (mapSpace.ofHom (alongBase x k))) = _
  rw [diagramExpIso_inv_ofHom, e]
  exact congrArg (fun t => ((curry (fst x.left (pointDiagram (n + 1)) ≫ x.hom)).app c).app _ t)
    (HigherCat.point_obj_ext _ _)

/-- The projection to the base, as a map over it, is the projection to the base into the
exponential constant in the exponent. -/
theorem rowMapSpaceIso_mapsAlongPoint :
    (rowMapSpaceIso x.left A B).hom.app _
        (mapSpace.ofHom ((isTerminalPointDiagram n).from A ≫ mapsAlongPoint x)) =
      mapSpace.ofHom (x.hom ≫ constantSection ((innerConst n).obj A) B) := by
  let IA := (innerConst.{u} n).obj A
  let c := curry (fst x.left (pointDiagram (n + 1)) ≫ x.hom)
  have hA : ∀ φ : A ⟶ (rowSlice n).obj (diagramExp x.left B),
      (mapSpace.adjointIso (rowAdjunction n) A (diagramExp x.left B)).hom.app _
          (mapSpace.ofHom φ) =
        mapSpace.ofHom (((rowAdjunction n).homEquiv A _).symm φ) := fun φ => by
    have e : mapSpace.ofHom φ = mapSpace.ofHom (𝟙 A) ≫ φ :=
      NatTrans.ext (funext fun _ => ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.id_comp _))).symm)
    change ((rowAdjunction n).homEquiv (A ⋙ tensorRight (SSet.stdSimplex.obj ⦋0⦌)) _).symm
      (mapSpace.ofHom φ) = _
    refine (congrArg _ e).trans (((rowAdjunction n).homEquiv_naturality_left_symm
      (mapSpace.ofHom (𝟙 A)) φ).trans ?_)
    exact NatTrans.ext (funext fun _ => (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.id_comp _)))
  have hc : ((rowAdjunction n).homEquiv A _).symm
      ((isTerminalPointDiagram n).from A ≫ (rowSlice n).map c) =
        curry (fst x.left IA ≫ x.hom) := by
    have h : (rowSlice n).map c = 𝟙 (pointDiagram n) ≫ (rowSlice n).map c :=
      (Category.id_comp _).symm
    refine ((rowAdjunction n).homEquiv_naturality_left_symm _ _).trans ((congrArg (_ ≫ ·)
      ((congrArg _ h).trans ((rowAdjunction n).homEquiv_naturality_right_symm _ c))).trans ?_)
    rw [← Category.assoc]
    refine (congrArg (· ≫ c) ((isTerminalPointDiagram (n + 1)).hom_ext _
      ((isTerminalPointDiagram (n + 1)).from IA))).trans ?_
    rw [← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  change (swapExp x.left IA B).hom.app _
    ((mapSpace.adjointIso (rowAdjunction n) A (diagramExp x.left B)).hom.app _ _) = _
  rw [mapsAlongPoint_eq_rowSlice_map, hA, hc, swapExp_ofHom]
  congr 1
  rw [← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc]
  congr 2

/-- The underlying maps into the exponential of a map into the morphisms. -/
noncomputable def mapsAlongToPower :
    mapSpace A (mapsAlongLevels x y) ⟶
      mapSpace x.left (diagramExp ((innerConst n).obj A) y.left) :=
  mapSpace.postcomp A (mapsAlongToRow x y) ≫ (rowMapSpaceIso x.left A y.left).hom

/-- A space of maps into the constant point is the point. -/
noncomputable def mapSpacePointIso : mapSpace A (pointDiagram n) ≅ (Δ[0] : SSet.{u}) where
  hom := SSet.stdSimplex.isTerminalObj₀.from _
  inv := mapPoint ((isTerminalPointDiagram n).from A)
  hom_inv_id := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    (isTerminalPointDiagram n).hom_ext _ _
  inv_hom_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The morphisms as the fibre, over the projection, of composition on the values with first index
the point of exponentials. -/
theorem isPullback_mapsAlongLevels :
    IsPullback (mapsAlongToRow x y)
      (mapsAlongUnit x y : mapsAlongLevels x y ⟶ pointDiagram n)
      ((rowSlice n).map ((ihom x.left).map y.hom) :
        (rowSlice n).obj (diagramExp x.left y.left) ⟶ (rowSlice n).obj (diagramExp x.left B))
      (mapsAlongPoint x) :=
  IsPullback.of_forall_isPullback_app fun k => isPullback_mapsAlongToRow x y k

/-- Maps into the morphisms are the fibre of composition on maps into the exponential. -/
theorem isPullback_mapsAlongToPower :
    IsPullback (mapsAlongToPower x y A) (SSet.stdSimplex.isTerminalObj₀.from _)
      (mapSpace.postcomp x.left ((ihom ((innerConst n).obj A)).map y.hom))
      (mapPoint (x.hom ≫ constantSection ((innerConst n).obj A) B)) := by
  refine (mapSpace.isPullback_postcomp (isPullback_mapsAlongLevels x y) A).of_iso
    (Iso.refl _) (rowMapSpaceIso x.left A y.left) (mapSpacePointIso A) (rowMapSpaceIso x.left A B)
    (Category.id_comp _).symm
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (rowMapSpaceIso_postcomp x.left A y.hom) ?_
  rw [← cancel_epi (mapSpacePointIso A).inv, Iso.inv_hom_id_assoc]
  refine SSet.yonedaEquiv.injective ?_
  change SSet.yonedaEquiv (mapPoint _ ≫ _) = _
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    NatTrans.comp_app_apply]
  exact (congrArg _ (mapSpace.postcomp_ofHom _ _)).trans (rowMapSpaceIso_mapsAlongPoint x A)

/-- Maps over the base into a power are the same fibre. -/
theorem isPullback_mapsOver_power :
    IsPullback (mapsOver.forget (powerProj y.hom A) x.hom ≫
        mapSpace.postcomp x.left (pullback.fst _ _))
      (mapsOver.toPoint (powerProj y.hom A) x.hom)
      (mapSpace.postcomp x.left ((ihom ((innerConst n).obj A)).map y.hom))
      (mapPoint (x.hom ≫ constantSection ((innerConst n).obj A) B)) := by
  have e : mapPoint x.hom ≫ mapSpace.postcomp x.left (constantSection ((innerConst n).obj A) B) =
      mapPoint (x.hom ≫ constantSection ((innerConst n).obj A) B) := by
    rw [mapPoint, SSet.yonedaEquiv_symm_comp, mapSpace.postcomp_ofHom]
  exact e ▸ (mapsOver.isPullback (powerProj y.hom A) x.hom).paste_horiz
    (mapSpace.isPullback_postcomp (IsPullback.of_hasPullback
      ((ihom ((innerConst n).obj A)).map y.hom)
      (constantSection ((innerConst n).obj A) B)) x.left)

/-- **Maps into the morphisms** over a base are maps over the base into the power. -/
noncomputable def mapsAlongPowerIso :
    mapSpace A (mapsAlongLevels x y) ≅ mapsOver (powerProj y.hom A) x.hom :=
  (isPullback_mapsAlongToPower x y A).isoIsPullback _ _ (isPullback_mapsOver_power x y A)

/-- The identification turns restriction into restriction of powers. -/
theorem mapsAlongPowerIso_precomp {A A' : MultiSimplicialSpace.{u} n} (f : A ⟶ A') :
    mapSpace.precomp f (mapsAlongLevels x y) ≫ (mapsAlongPowerIso x y A).hom =
      (mapsAlongPowerIso x y A').hom ≫
        postcompOver (powerMap y.hom f) (powerMap_proj y.hom f) x.hom := by
  refine (isPullback_mapsOver_power x y A).hom_ext ?_
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h₁ := (isPullback_mapsAlongToPower x y A).isoIsPullback_hom_fst _ _
    (isPullback_mapsOver_power x y A)
  have h₂ := (isPullback_mapsAlongToPower x y A').isoIsPullback_hom_fst _ _
    (isPullback_mapsOver_power x y A')
  have h₃ : postcompOver (powerMap y.hom f) (powerMap_proj y.hom f) x.hom ≫
      mapsOver.forget (powerProj y.hom A) x.hom ≫ mapSpace.postcomp x.left (pullback.fst _ _) =
      (mapsOver.forget (powerProj y.hom A') x.hom ≫
        mapSpace.postcomp x.left (pullback.fst _ _)) ≫
        mapSpace.postcomp x.left ((MonoidalClosed.pre ((innerConst n).map f)).app y.left) := by
    rw [postcompOver, IsPullback.lift_fst_assoc, Category.assoc, Category.assoc,
      ← mapSpace.postcomp_comp, ← mapSpace.postcomp_comp, powerMap, pullback.lift_fst]
  rw [Category.assoc, Category.assoc, mapsAlongPowerIso, mapsAlongPowerIso, h₁, h₃,
    ← Category.assoc _ _ (mapSpace.postcomp x.left _), h₂, mapsAlongToPower, mapsAlongToPower]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (postcomp_precomp (mapsAlongToRow x y) f).symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (rowMapSpaceIso_precomp x.left f y.left)).trans
        (Category.assoc _ _ _).symm)))

variable {x y}

/-- The morphisms into an injective fibration form an injectively fibrant
diagram. -/
theorem isInjectivelyFibrant_mapsAlongLevels (hy : IsInjectiveFibration y.hom) :
    IsInjectivelyFibrant (mapsAlongLevels x y) :=
  (((isInjectiveFibration_ihom_map y.hom hy x.left).map_of_adjunction
    (rowAdjunction n)).of_isPullback (isPullback_mapsAlongLevels x y)).isInjectivelyFibrant
      isInjectivelyFibrant_pointDiagram

/-- **Locality of the morphisms.** Over a complete base, into a right fibration whose fibres
invert the products with `f`, restriction along `f` is a weak equivalence of maps into the
morphisms out of an inner constant source. -/
theorem isWeakEquivalence_precomp_mapsAlongLevels (hy : IsRightFibration y.hom)
    (hB : IsInjectivelyFibrant B) (hBc : B.IsCompleteNFoldSegalSpace)
    (hfib : ∀ z,
      ((pullback y.hom (constSection z)).slice.obj (op ⦋0⦌)).IsCompleteNFoldSegalSpace)
    (hx : IsInnerConstant x.left) {A A' : MultiSimplicialSpace.{u} n} (f : A ⟶ A')
    (hloc : ∀ z (T : MultiSimplicialSpace.{u} n), T.IsCompleteNFoldSegalSpace →
      IsWeakEquivalence
        (mapSpace.precomp (T ◁ f) ((pullback y.hom (constSection z)).slice.obj (op ⦋0⦌)))) :
    IsWeakEquivalence (mapSpace.precomp f (mapsAlongLevels x y)) := by
  rw [← IsWeakEquivalence.comp_iff_left
    (IsWeakEquivalence.of_isIso (mapsAlongPowerIso x y A).hom), mapsAlongPowerIso_precomp,
    IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso _)]
  exact hy.isWeakEquivalence_postcompOver_powerMap hB hBc hfib f hloc hx x.hom

end HigherFusion.Condensation
