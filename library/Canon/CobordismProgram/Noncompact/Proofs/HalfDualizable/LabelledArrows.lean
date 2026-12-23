import Canon.CobordismProgram.HalfDualizable
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.ArrowClasses
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.LabelledPins

/-!
# The two objects as labelled pins

The full sub-(∞,2)-category on two objects is that of pins with two labels in the cells, and an
arrow of the truncation with two labels goes there to the pinned edge of the arrow with its paths.

## Main definitions and results

* `CobordismProgram.Noncompact.twoObjectsPins`, an isomorphism.
* `CobordismProgram.Noncompact.labelPins_labelledArrow`: the image of a labelled arrow.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismGeneral.Values CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

noncomputable section

namespace CobordismProgram.Noncompact

variable (X : NUpleSimplicialSpace.{0} 2)

/-- The index of a level of the cells, written with the first entry apart. -/
def cellLevel (a b : SimplexCategory) :
    (cellIndexFunctor 1 2).obj (a, b) ≅ (consFunctor 1).obj (a, fun _ => b) :=
  Pi.isoMk fun i ↦ match i with
    | ⟨0, _⟩ => Iso.refl a
    | ⟨1, _⟩ => Iso.refl b

/-- A level with the first entry apart as one of the cells. -/
def levelIso (a b : SimplexCategoryᵒᵖ) :
    X.obj (op ((consFunctor 1).obj (a.unop, fun _ => b.unop))) ≅ ((X.cells 1).obj a).obj b :=
  X.mapIso (cellLevel a.unop b.unop).op

/-- The marks of two labels. -/
def labelMarks (x : Fin 2 → X.Obj) (p : Fin 2) : levelPoint (X.cells 1) 0 :=
  (levelIso X (op ⦋0⦌) (op ⦋0⦌)).hom.app (op ⦋0⦌)
    ((X.map (toZero ((consFunctor 1).obj (⦋0⦌, fun _ => ⦋0⦌))).op).app (op ⦋0⦌) (x p))

/-- The marks of objects of the truncation are their points. -/
theorem labelMarks_ofTruncObj (x : Fin 2 → ((truncation 1 1).obj X).Obj) (p : Fin 2) :
    labelMarks X (fun q ↦ ofTruncObj X (x q)) p = cellPoint (x p) := by
  have key : ∀ {A B D : Fin 2 → SimplexCategory} (f : A ⟶ B) (g : B ⟶ D)
      (z : (X.obj (op D)) _⦋0⦌), (X.map f.op).app (op ⦋0⦌) ((X.map g.op).app (op ⦋0⦌) z) =
        (X.map (f ≫ g).op).app (op ⦋0⦌) z := fun f g z ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (mapOp_comp X f g) (op ⦋0⦌)) z).symm
  show _ = (X.map (cellsIndexIso ⦋0⦌).hom.op).app (op ⦋0⦌) ((X.map ((appendZeroFunctor 1 1).map
    (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).op).app (op ⦋0⦌) (x p))
  simp only [labelMarks, ofTruncObj, levelIso, Functor.mapIso_hom, Iso.op_hom]
  erw [key, key, key]
  exact congrArg (fun t : (cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌) ⟶
    (appendZeroFunctor 1 1).obj (zeroIndex 1) => (X.map t.op).app (op ⦋0⦌) (x p))
      (hom_truncIndex_ext _ _)

variable (x : Fin 2 → X.Obj)

/-- A level with the first entry apart keeps the vertices. -/
theorem levelIso_vertexLeg (a b : SimplexCategoryᵒᵖ) :
    (Functor.uncurry.map ((vertexMaps 1).app ((splitFirst 1).obj X))).app
          (a, op fun _ => b.unop) ≫
        (vertexPower.obj a).map (levelIso X (op ⦋0⦌) b).hom =
      (levelIso X a b).hom ≫ ((vertexLeg (X.cells 1)).app a).app b := by
  refine vertexPower.hom_ext fun v ↦ ?_
  have e : (cellLevel ⦋0⦌ b.unop).hom ≫
      (consFunctor 1).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ a.unop v)
        (𝟙 (fun _ : Fin 1 => b.unop))) =
      (cellIndexFunctor 1 2).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ a.unop v) (𝟙 b.unop)) ≫
        (cellLevel a.unop b.unop).hom :=
    funext fun i ↦ match i with
      | ⟨0, _⟩ => (Category.id_comp (SimplexCategory.const ⦋0⦌ a.unop v)).trans
          (Category.comp_id (SimplexCategory.const ⦋0⦌ a.unop v)).symm
      | ⟨1, _⟩ => rfl
  exact (mapOp_comp X _ _).symm.trans ((congrArg (fun t => X.map t.op) e).trans (mapOp_comp X _ _))

/-- A level with the first entry apart keeps the points of the labels. -/
theorem levelIso_labelLeg (a b : SimplexCategoryᵒᵖ) :
    (Functor.uncurry.map ((vertexPowers 1).map (labelPoints X x))).app (a, op fun _ => b.unop) ≫
        (vertexPower.obj a).map (levelIso X (op ⦋0⦌) b).hom =
      𝟙 _ ≫ ((labelLeg (labelMarks X x)).app a).app b := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun g ↦ funext fun v ↦ ?_)
  let i : Fin 2 := g v
  let c : SimplexCategory.mk 0 ⟶ ⦋0⦌ := 𝟙 _
  let φ : (cellIndexFunctor 1 2).obj (⦋0⦌, b.unop) ⟶
      (consFunctor 1).obj (⦋0⦌, fun _ => b.unop) := (cellLevel ⦋0⦌ b.unop).hom
  let φ₀ : (cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌) ⟶
      (consFunctor 1).obj (⦋0⦌, fun _ => ⦋0⦌) := (cellLevel ⦋0⦌ ⦋0⦌).hom
  let β : (cellIndexFunctor 1 2).obj (⦋0⦌, b.unop) ⟶ (cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌) :=
    (cellIndexFunctor 1 2).map
      (Prod.mkHom (𝟙 ⦋0⦌) (SimplexCategory.const b.unop ⦋0⦌ 0))
  let τ := toZero ((consFunctor 1).obj (⦋0⦌, fun _ : Fin 1 => b.unop))
  let τ₀ := toZero ((consFunctor 1).obj (⦋0⦌, fun _ : Fin 1 => ⦋0⦌))
  have key : ∀ {A B : Fin 2 → SimplexCategory} (f : A ⟶ B) (z : (X.obj (op B)) _⦋0⦌),
      (X.map f.op).app d ((X.obj (op B)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op z) =
        (X.obj (op A)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op ((X.map f.op).app _ z) :=
    fun f z ↦ ConcreteCategory.congr_hom ((X.map f.op).naturality _) z
  show (X.map φ.op).app d ((X.obj (op _)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      ((X.map τ.op).app (op ⦋0⦌) (x i))) =
    (X.map β.op).app d ((X.obj (op _)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      ((X.map φ₀.op).app (op ⦋0⦌) ((X.map τ₀.op).app (op ⦋0⦌) (x i))))
  rw [key, key]
  refine congrArg _ ?_
  have e : ∀ {A B D : Fin 2 → SimplexCategory} (f : A ⟶ B) (g : B ⟶ D)
      (z : (X.obj (op D)) _⦋0⦌), (X.map f.op).app (op ⦋0⦌) ((X.map g.op).app (op ⦋0⦌) z) =
        (X.map (f ≫ g).op).app (op ⦋0⦌) z := fun f g z ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (mapOp_comp X f g) (op ⦋0⦌)) z).symm
  rw [e, e, e]
  exact congrArg (fun t => (X.map t.op).app (op ⦋0⦌) (x i)) (hom_zeroIndex_ext _ _)

/-- The two objects as labelled pins, at one level. -/
def twoObjectsLevel (a b : SimplexCategoryᵒᵖ) :
    ((twoObjects X x).obj a).obj b ⟶ ((labelledPins (labelMarks X x)).obj a).obj b :=
  hoPullback.map (levelIso X a b).hom (𝟙 _) ((vertexPower.obj a).map (levelIso X (op ⦋0⦌) b).hom)
    (levelIso_vertexLeg X a b) (levelIso_labelLeg X x a b)

/-- The two objects as labelled pins. -/
def twoObjectsPins : twoObjects X x ⟶ labelledPins (labelMarks X x) where
  app a :=
    { app := twoObjectsLevel X x a
      naturality := fun b b' ψ ↦ by
        simp only [twoObjectsLevel, twoObjects, labelledPins, hoPullbackRows, hoPullbackFunctor,
          Functor.comp_map, Functor.comp_obj, Functor.curry_obj_obj_map, Functor.whiskeringLeft]
        erw [hoPullback.map_comp, hoPullback.map_comp]
        refine hoPullback.map_congr _ _ ?_ ?_ ?_
        · have e : (cellIndexFunctor 1 2).map (Prod.mkHom (𝟙 a.unop) ψ.unop) ≫
              (cellLevel a.unop b.unop).hom = (cellLevel a.unop b'.unop).hom ≫
                (consFunctor 1).map (Prod.mkHom (𝟙 a.unop)
                  (fun _ => ψ.unop : (fun _ : Fin 1 => b'.unop) ⟶ (fun _ => b.unop))) :=
            funext fun i ↦ match i with
              | ⟨0, _⟩ => rfl
              | ⟨1, _⟩ => (Category.comp_id ψ.unop).trans (Category.id_comp ψ.unop).symm
          simp
          exact (mapOp_comp X _ _).symm.trans
            ((congrArg (fun t => X.map t.op) e.symm).trans (mapOp_comp X _ _))
        · simp
          rfl
        · simp
          refine ((vertexPower.obj a).map_comp _ _).symm.trans
            (Eq.trans (congrArg (vertexPower.obj a).map ?_) ((vertexPower.obj a).map_comp _ _))
          have e : (cellIndexFunctor 1 2).map (Prod.mkHom (𝟙 ⦋0⦌) ψ.unop) ≫
              (cellLevel ⦋0⦌ b.unop).hom = (cellLevel ⦋0⦌ b'.unop).hom ≫
                (consFunctor 1).map (Prod.mkHom (𝟙 ⦋0⦌)
                  (fun _ => ψ.unop : (fun _ : Fin 1 => b'.unop) ⟶ (fun _ => b.unop))) :=
            funext fun i ↦ match i with
              | ⟨0, _⟩ => rfl
              | ⟨1, _⟩ => (Category.comp_id ψ.unop).trans (Category.id_comp ψ.unop).symm
          exact (mapOp_comp X _ _).symm.trans
            ((congrArg (fun t => X.map t.op) e.symm).trans (mapOp_comp X _ _)) }
  naturality a a' φ := by
    refine NatTrans.ext (funext fun b ↦ ?_)
    simp only [twoObjectsLevel, twoObjects, labelledPins, hoPullbackRows, hoPullbackFunctor,
      hoPullbackFunctor.map, Functor.comp_map, Functor.comp_obj,
      Functor.whiskeringLeft, NatTrans.comp_app]
    erw [hoPullback.map_comp, hoPullback.map_comp]
    refine hoPullback.map_congr _ _ ?_ ?_ ?_
    · have e : (cellIndexFunctor 1 2).map (Prod.mkHom φ.unop (𝟙 b.unop)) ≫
          (cellLevel a.unop b.unop).hom = (cellLevel a'.unop b.unop).hom ≫
            (consFunctor 1).map (Prod.mkHom φ.unop (𝟙 (fun _ : Fin 1 => b.unop))) :=
        funext fun i ↦ match i with
          | ⟨0, _⟩ => (Category.comp_id φ.unop).trans (Category.id_comp φ.unop).symm
          | ⟨1, _⟩ => rfl
      simp
      exact (mapOp_comp X _ _).symm.trans
        ((congrArg (fun t => X.map t.op) e.symm).trans (mapOp_comp X _ _))
    · simp
      rfl
    · simp
      rfl
    all_goals exact ((Functor.uncurry.map _).naturality _).symm

/-- The pins at two objects are all the cells with these ends. -/
instance : IsIso (twoObjectsPins X x) := by
  have : ∀ a, IsIso ((twoObjectsPins X x).app a) := fun a ↦ by
    have : ∀ b, IsIso (((twoObjectsPins X x).app a).app b) := fun b ↦ by
      have h₁ : IsComponentInclusion (levelIso X a b).hom := .of_isIso _
      have h₃ : IsComponentInclusion
          ((vertexPower.obj a).map (levelIso X (op ⦋0⦌) b).hom) := .of_isIso _
      refine h₁.isIso_hoPullback_map (.of_isIso (𝟙 _)) h₃ (levelIso_vertexLeg X a b)
        (levelIso_labelLeg X x a b) (fun y ↦ ⟨y, rfl⟩) fun y _ ↦
          ⟨((levelIso X a b).inv).app (op ⦋0⦌) y, ?_⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (levelIso X a b).inv_hom_id _) y
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- Composites of three and of two maps of homotopy fibre products agree as soon as those of
their components do. -/
theorem hoPullback_map_chain_eq {X₀ Y₀ Z₀ X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₃ Y₃ Z₃ A B D : SSet.{0}}
    {f₀ : X₀ ⟶ Z₀} {g₀ : Y₀ ⟶ Z₀} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
    {f₃ : X₃ ⟶ Z₃} {g₃ : Y₃ ⟶ Z₃} {p : A ⟶ D} {q : B ⟶ D}
    {a : X₀ ⟶ X₁} {b : Y₀ ⟶ Y₁} {c : Z₀ ⟶ Z₁} {h₁ : f₀ ≫ c = a ≫ f₁} {h₂ : g₀ ≫ c = b ≫ g₁}
    {a' : X₁ ⟶ X₂} {b' : Y₁ ⟶ Y₂} {c' : Z₁ ⟶ Z₂} {h₁' : f₁ ≫ c' = a' ≫ f₂}
    {h₂' : g₁ ≫ c' = b' ≫ g₂}
    {a'' : X₂ ⟶ X₃} {b'' : Y₂ ⟶ Y₃} {c'' : Z₂ ⟶ Z₃} {h₁'' : f₂ ≫ c'' = a'' ≫ f₃}
    {h₂'' : g₂ ≫ c'' = b'' ≫ g₃}
    {d : X₀ ⟶ A} {e : Y₀ ⟶ B} {l : Z₀ ⟶ D} {k₁ : f₀ ≫ l = d ≫ p} {k₂ : g₀ ≫ l = e ≫ q}
    {d' : A ⟶ X₃} {e' : B ⟶ Y₃} {l' : D ⟶ Z₃} {k₁' : p ≫ l' = d' ≫ f₃}
    {k₂' : q ≫ l' = e' ≫ g₃}
    (ha : a ≫ a' ≫ a'' = d ≫ d') (hb : b ≫ b' ≫ b'' = e ≫ e') (hc : c ≫ c' ≫ c'' = l ≫ l') :
    hoPullback.map a b c h₁ h₂ ≫ hoPullback.map a' b' c' h₁' h₂' ≫
        hoPullback.map a'' b'' c'' h₁'' h₂'' =
      hoPullback.map d e l k₁ k₂ ≫ hoPullback.map d' e' l' k₁' k₂' := by
  rw [hoPullback.map_comp, hoPullback.map_comp, hoPullback.map_comp]
  exact hoPullback.map_congr _ _ ha hb hc

/-- The labels of the two objects at the vertices of an arrow give the pinned edge of the arrow
with its paths. -/
theorem labelPins_labelledArrow (x : Fin 2 → ((truncation 1 1).obj X).Obj) (i j : Fin 2)
    (f : (((truncation 1 1).obj X).homSpace (x i) (x j)).Obj) :
    mapPoint (twoObjectsPins X (fun p ↦ ofTruncObj X (x p)) ≫ labelsToMarks _)
        (labelledArrow X x i j f) =
      (arrowPins (cellPoint (x i)) (cellPoint (x j))).app (op ⦋0⦌)
        ((mapSpace.map (cellsColumnIso X).inv (((truncation 1 1).obj X).objZero (x i))
          (((truncation 1 1).obj X).objZero (x j))).app (op ⦋0⦌) f) := by
  simp only [mapPoint, labelledArrow]
  erw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
  congr 3
  show _ ≫ twoObjectsLevel X (fun p ↦ ofTruncObj X (x p)) (op ⦋1⦌) (op ⦋0⦌) ≫
    ((labelsToMarks _).app (op ⦋1⦌)).app (op ⦋0⦌) = _
  simp only [twoObjectsLevel, labelsToMarks, arrowPins, mapSpace.map, hoPullbackRows.map,
    hoPullbackFunctor.map]
  refine hoPullback_map_chain_eq ?_ ?_ ?_
  · have e : (cellLevel ⦋1⦌ ⦋0⦌).hom ≫ levelRelabel ⦋1⦌ = (cellsIndexIso ⦋1⦌).hom :=
      funext fun q ↦ match q with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
    simp
    exact (mapOp_comp X _ _).symm.trans (congrArg (fun t => X.map t.op) e)
  · refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ funext fun v ↦ ?_)
    match v with
    | (0 : Fin 2) => exact labelMarks_ofTruncObj X x i
    | (1 : Fin 2) => exact labelMarks_ofTruncObj X x j
  · refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ funext fun v ↦ ?_)
    have e : (cellLevel ⦋0⦌ ⦋0⦌).hom ≫ levelRelabel ⦋0⦌ = (cellsIndexIso ⦋0⦌).hom :=
      funext fun q ↦ match q with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
    have h := fun w ↦ ConcreteCategory.congr_hom (NatTrans.congr_app
      ((mapOp_comp X _ _).symm.trans (congrArg (fun t => X.map t.op) e)) d) w
    match v with
    | (0 : Fin 2) => exact h z.1
    | (1 : Fin 2) => exact h z.2

end CobordismProgram.Noncompact
