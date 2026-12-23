import Canon.Lemmas.CobordismLow.DimensionOne.BarArrows
import Canon.Lemmas.CobordismProgram.HalfDualizable.Relabel
import Canon.Lemmas.CobordismProgram.TwoObjectsLevels

/-!
# Adjoint arrows when there is one object

When the levels with first index `0` of a 2-uple simplicial space have one point, every labelling
of the vertices of a point of a level gives a point of the full sub-(∞,2)-category on two objects.
So an arrow is right adjoint to another with fixed ends exactly when the two arrows form an
adjoint pair of the bisimplicial space of the levels.

## Main definitions and results

* `CobordismProgram.labelledCells`: the levels with labelled vertices.
* `CobordismProgram.isRightAdjointArrow_iff_of_subsingleton`
-/

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram

/-- Maps to the powers of levels with one point in every degree agree. -/
theorem vertexPower_hom_eq {Z : SSet.{0}} (h : ∀ d, Subsingleton (Z.obj d)) {W : SSet.{0}}
    (a : SimplexCategoryᵒᵖ) (f g : W ⟶ (vertexPower.obj a).obj Z) : f = g :=
  NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ => funext fun _ =>
    (h d).elim _ _)

/-- A constant labelling by `t`. -/
def labelling {W : SSet.{0}} {k : SimplexCategory} (t : Fin (k.len + 1) → Fin 2) :
    W ⟶ (vertexPower.obj (op k)).obj ((SimplicialObject.const Type).obj (Fin 2)) where
  app _ := ↾fun _ => t
  naturality _ _ _ := rfl

/-- Over a base with one point in every degree a point of a homotopy fibre product is determined
by its two projections. -/
theorem hoPullback_point_ext {A B Z : SSet.{0}} {f : A ⟶ Z} {g : B ⟶ Z}
    (hZ : ∀ n, Subsingleton (Z.obj n)) {u v : (hoPullback f g) _⦋0⦌}
    (h₁ : (hoPullback.fst f g).app (op ⦋0⦌) u = (hoPullback.fst f g).app (op ⦋0⦌) v)
    (h₂ : (hoPullback.snd f g).app (op ⦋0⦌) u = (hoPullback.snd f g).app (op ⦋0⦌) v) : u = v := by
  apply SSet.yonedaEquiv.symm.injective
  apply hoPullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    simp [h₁]
  · apply SSet.yonedaEquiv.injective
    simp [h₂]
  · apply MonoidalClosed.uncurry_injective
    exact hom_ext_of_subsingleton hZ _ _

variable (X : NUpleSimplicialSpace.{0} 2)
  (h₀ : ∀ (b : (Fin 1 → SimplexCategory)ᵒᵖ) (d : SimplexCategoryᵒᵖ),
    Subsingleton (((((splitFirst 1).obj X).obj (op ⦋0⦌)).obj b).obj d))

include h₀ in
/-- Both composites to the levels with one point agree. -/
theorem labelledCells_condition (x : Fin 2 → X.Obj) (k : SimplexCategory) (b : SimplexCategoryᵒᵖ)
    (t : Fin (k.len + 1) → Fin 2) :
    𝟙 (((pairLevels X).obj (op k)).obj b) ≫
        (((vertexMaps 1).app ((splitFirst 1).obj X)).app (op k)).app
          (op fun _ : Fin 1 => b.unop) =
      labelling t ≫ (((vertexPowers 1).map (labelPoints X x)).app (op k)).app
        (op fun _ : Fin 1 => b.unop) :=
  vertexPower_hom_eq
    (Z := (((splitFirst 1).obj X).obj (op ⦋0⦌)).obj (op fun _ : Fin 1 => b.unop))
    (h₀ _) (op k) _ _

/-- The points of the levels with their vertices labelled by `t`. -/
def labelledCells (x : Fin 2 → X.Obj) (k : SimplexCategory) (t : Fin (k.len + 1) → Fin 2) :
    (pairLevels X).obj (op k) ⟶ (twoObjects X x).obj (op k) where
  app b := hoPullback.lift
      (f := (((vertexMaps 1).app ((splitFirst 1).obj X)).app (op k)).app
        (op fun _ : Fin 1 => b.unop))
      (g := (((vertexPowers 1).map (labelPoints X x)).app (op k)).app (op fun _ : Fin 1 => b.unop))
      (a := 𝟙 _) (b := labelling t) (labelledCells_condition X h₀ x k b t)
  naturality b b' θ := by
    dsimp only [twoObjects, hoPullbackFunctor, Functor.curry_obj_obj_map, Functor.comp_obj,
      Functor.comp_map, Functor.whiskeringLeft_obj_obj]
    refine (hoPullback.comp_lift _ _).trans (Eq.trans ?_ (hoPullback.lift_map _ _ _ _ _ _).symm)
    refine hoPullback.lift_congr _ ?_ rfl
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    have key : ∀ {D : Type} [Category.{0} D] (F : SimplexCategoryᵒᵖ ⥤ D ⥤ SSet.{0})
        {c c' : D} (g : c ⟶ c'), (F.obj (op k)).map g =
          (Functor.uncurry.obj F).map (Prod.mkHom (𝟙 (op k)) g) := fun F _ _ g => by simp
    exact key _ _

/-- Labelling commutes with the simplicial operators. -/
theorem labelledCells_comp_map (x : Fin 2 → X.Obj) {k k' : SimplexCategory} (θ : k' ⟶ k)
    (t : Fin (k.len + 1) → Fin 2) :
    labelledCells X h₀ x k t ≫ (twoObjects X x).map θ.op =
      (pairLevels X).map θ.op ≫ labelledCells X h₀ x k' (t ∘ θ.toOrderHom) := by
  refine NatTrans.ext (funext fun b => ?_)
  dsimp only [labelledCells, twoObjects, hoPullbackFunctor, Functor.curry_obj_map_app,
    Functor.comp_obj, Functor.comp_map, Functor.whiskeringLeft_obj_obj,
    Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, NatTrans.comp_app]
  erw [hoPullback.lift_map, hoPullback.comp_lift]
  congr 1
  refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
  exact (Functor.uncurry_obj_map _ _).trans ((congrArg (_ ≫ ·)
    (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))

/-- Forgetting the labels undoes the labelling. -/
theorem labelledCells_comp_twoObjectsFst (x : Fin 2 → X.Obj) (k : SimplexCategory)
    (t : Fin (k.len + 1) → Fin 2) :
    labelledCells X h₀ x k t ≫ (twoObjectsFst X x).app (op k) = 𝟙 _ := by
  refine NatTrans.ext (funext fun b => ?_)
  rw [NatTrans.comp_app, twoObjectsFst_app_app]
  exact hoPullback.lift_fst (labelledCells_condition X h₀ x k b t)

/-- The level point of an arrow of the truncation. -/
abbrev levelPoint {a b : ((truncation 1 1).obj X).Obj}
    (f : (((truncation 1 1).obj X).homSpace a b).Obj) : (((pairLevels X) _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  (X.map (levelRelabel ⦋1⦌).op).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) f)

/-- An arrow with labelled ends is the labelled level point. -/
theorem labelledArrow_eq_labelledCells (x : Fin 2 → ((truncation 1 1).obj X).Obj) (i j : Fin 2)
    (f : (((truncation 1 1).obj X).homSpace (x i) (x j)).Obj) :
    labelledArrow X x i j f =
      ((labelledCells X h₀ (fun p => ofTruncObj X (x p)) ⦋1⦌ ![i, j]).app (op ⦋0⦌)).app (op ⦋0⦌)
        (levelPoint X f) := by
  refine hoPullback_point_ext (fun n => ⟨fun u v => funext fun _ => (h₀ _ n).elim _ _⟩) ?_ ?_
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (NatTrans.congr_app (hoPullback.lift_fst (labelledCells_condition X h₀
        (fun p => ofTruncObj X (x p)) ⦋1⦌ (op ⦋0⦌) ![i, j])) (op ⦋0⦌)) (levelPoint X f)).symm
    refine (NatTrans.comp_app_apply ..).symm.trans ?_
    erw [hoPullback.map_fst]
    rfl
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (NatTrans.congr_app (hoPullback.lift_snd (labelledCells_condition X h₀
        (fun p => ofTruncObj X (x p)) ⦋1⦌ (op ⦋0⦌) ![i, j])) (op ⦋0⦌)) (levelPoint X f)).symm
    refine (NatTrans.comp_app_apply ..).symm.trans ?_
    erw [hoPullback.map_snd]
    rfl

include h₀ in
/-- **With one object, adjoint arrows with fixed ends are the adjoint pairs of the levels.** -/
theorem isRightAdjointArrow_iff_of_subsingleton {a b : ((truncation 1 1).obj X).Obj}
    (f : (((truncation 1 1).obj X).homSpace a b).Obj)
    (g : (((truncation 1 1).obj X).homSpace b a).Obj) :
    IsRightAdjointArrow X f g ↔
      AdmitsAdjoints.IsAdjointPair (pairLevels X) (levelPoint X f) (levelPoint X g) := by
  constructor
  · intro h
    have h' := CobordismLow.DualLink.isAdjointPair_map (twoObjectsFst X _) h
    rw [twoObjectsFst_labelledArrow X ![a, b] 0 1 f,
      twoObjectsFst_labelledArrow X ![a, b] 1 0 g] at h'
    exact h'
  · intro h
    unfold IsRightAdjointArrow
    rw [labelledArrow_eq_labelledCells X h₀ ![a, b] 0 1 f,
      labelledArrow_eq_labelledCells X h₀ ![a, b] 1 0 g]
    exact isAdjointPair_of_labelFamily _ (fun θ t => labelledCells_comp_map X h₀ _ θ t) h

end CobordismProgram
