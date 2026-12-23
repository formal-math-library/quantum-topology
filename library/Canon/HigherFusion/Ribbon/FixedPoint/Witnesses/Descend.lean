import Canon.HigherFusion.Ribbon.FixedPoint.RigidBraided

/-!
# Families of frames and descent along them

A homotopy fixed point of the rotations on rigid braided categories is a diagram on the boxes with a
family of frames.  Its sections over the families of frames form a diagram on the boxes alone.

## Main definitions

* `Supplements.descend H`: the sections of a diagram on elements.
* `Supplements.frameFamilies`: the families of frames of a box.

## Main result

* `Supplements.isInjectivelyFibrant_descend`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

section Descend

variable {C : Type} [SmallCategory C] {P : C ⥤ Type}

/-- The sections of a diagram on elements over the arrows out of an object: the right Kan extension
along the projection to the category. -/
def descend (H : P.Elements ⥤ SSet.{0}) : C ⥤ SSet.{0} where
  obj c :=
    { obj := fun m => {s : ∀ w : P.Elements, (c ⟶ w.1) → (H.obj w).obj m //
        ∀ {w w' : P.Elements} (u : w ⟶ w') (f : c ⟶ w.1),
          (H.map u).app m (s w f) = s w' (f ≫ u.1)}
      map := fun θ => ↾fun s => ⟨fun w f => (H.obj w).map θ (s.1 w f), fun u f =>
        (NatTrans.naturality_apply (H.map u) θ _).trans (congrArg _ (s.2 u f))⟩
      map_id := fun m => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext <| funext fun w =>
        funext fun f => (H.obj w).map_id_apply m (s.1 w f)
      map_comp := fun θ φ => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext <| funext fun w =>
        funext fun f => (H.obj w).map_comp_apply θ φ (s.1 w f) }
  map g :=
    { app := fun m => ↾fun s => ⟨fun w f => s.1 w (g ≫ f), fun u f =>
        (s.2 u (g ≫ f)).trans (congrArg (s.1 _) (Category.assoc g f u.1))⟩ }
  map_id c := NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun s =>
    Subtype.ext <| funext fun w => funext fun f => congrArg (s.1 w) (Category.id_comp f)
  map_comp g h := NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun s =>
    Subtype.ext <| funext fun w => funext fun f => congrArg (s.1 w) (Category.assoc g h f)

/-- The evaluation of sections at the identity. -/
def descend.counit (H : P.Elements ⥤ SSet.{0}) : CategoryOfElements.π P ⋙ descend H ⟶ H where
  app w := { app := fun m => ↾fun s => s.1 w (𝟙 w.1) }
  naturality w w' u := NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun s =>
    (congrArg (s.1 w') ((Category.comp_id u.1).trans (Category.id_comp u.1).symm)).trans
      (s.2 u (𝟙 w.1)).symm

/-- The map to the sections that a map to the values gives. -/
def descend.lift {H : P.Elements ⥤ SSet.{0}} {B : C ⥤ SSet.{0}}
    (g : CategoryOfElements.π P ⋙ B ⟶ H) : B ⟶ descend H where
  app c :=
    { app := fun m => ↾fun b => ⟨fun w u => (g.app w).app m ((B.map u).app m b),
        fun {_ w'} v u => Eq.trans
          (congrArg (fun t => t.app m ((B.map u).app m b)) (g.naturality v)).symm
          (congrArg ((g.app w').app m) (congrArg (fun t => t.app m b) (B.map_comp u v.1)).symm)⟩
      naturality := fun m m' θ => by
        refine ConcreteCategory.hom_ext _ _ fun b => Subtype.ext <| funext fun w =>
          funext fun u => ?_
        refine (congrArg ((g.app w).app m') (NatTrans.naturality_apply (B.map u) θ b)).trans ?_
        exact NatTrans.naturality_apply (g.app w) θ _ }
  naturality c c' v := by
    refine NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun b =>
      Subtype.ext <| funext fun w => funext fun u => congrArg ((g.app w).app m) ?_
    exact congrArg (fun t => t.app m b) (B.map_comp v u).symm

/-- The sections of an injectively fibrant diagram are injectively fibrant. -/
theorem isInjectivelyFibrant_descend {H : P.Elements ⥤ SSet.{0}} (hH : IsInjectivelyFibrant H) :
    IsInjectivelyFibrant (descend H) := by
  intro A B i _ hi f
  have : ∀ w, Mono ((Functor.whiskerLeft (CategoryOfElements.π P) i).app w) := fun w =>
    inferInstanceAs (Mono (i.app w.1))
  have : Mono (Functor.whiskerLeft (CategoryOfElements.π P) i) := NatTrans.mono_of_mono_app _
  obtain ⟨g, hg⟩ := hH (Functor.whiskerLeft (CategoryOfElements.π P) i) (fun w => hi _)
    (Functor.whiskerLeft (CategoryOfElements.π P) f ≫ descend.counit H)
  refine ⟨descend.lift g, NatTrans.ext <| funext fun c => NatTrans.ext <| funext fun m =>
    ConcreteCategory.hom_ext _ _ fun a => Subtype.ext <| funext fun w => funext fun u => ?_⟩
  change (g.app w).app m ((B.map u).app m ((i.app c).app m a)) = ((f.app c).app m a).1 w u
  have h := congrArg (fun t => t.app m a) (i.naturality u)
  have h' := congrArg (fun t => (t.app w).app m ((A.map u).app m a)) hg
  refine (congrArg ((g.app w).app m) h.symm).trans (h'.trans ?_)
  have h'' := congrArg (fun t => (t.app m a).1 w (𝟙 _)) (f.naturality u)
  exact h''.trans (congrArg (((f.app c).app m a).1 w) (Category.comp_id u))

end Descend

/-- The families of frames: a family of rotations for every vertex of the simplex of parameters. A
picture turns and restricts each of them. -/
def frameFamilies : PictureCellᵒᵖ ⥤ Type where
  obj J := Fin (J.unop.cell.dim + 1) → C(ExtSimplex J.unop.cell.dim, Matrix.rotationGroup 3)
  map {K J} f := ↾fun x i =>
    ⟨fun s => (Picture.rot f.unop s)⁻¹ *
        x ((Picture.tube f.unop).param i) (ExtSimplex.map (Picture.tube f.unop).param s),
      (Picture.rot f.unop).continuous.inv.mul
        ((x _).continuous.comp' (ExtSimplex.continuous_map _))⟩
  map_id J := by
    apply ConcreteCategory.hom_ext
    intro x
    refine funext fun i => ContinuousMap.ext fun s => ?_
    change (1 : Matrix.rotationGroup 3)⁻¹ * x i (ExtSimplex.map id s) = x i s
    rw [ExtSimplex.map_id, inv_one, one_mul]
  map_comp {L K J} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    refine funext fun i => ContinuousMap.ext fun s => ?_
    change (Picture.rot f.unop (ExtSimplex.map (Picture.tube g.unop).param s) *
        Picture.rot g.unop s)⁻¹ *
          x _ (ExtSimplex.map ((Picture.tube f.unop).param.comp (Picture.tube g.unop).param) s) =
      (Picture.rot g.unop s)⁻¹ * ((Picture.rot f.unop _)⁻¹ * x _ _)
    rw [mul_inv_rev, mul_assoc, OrderHom.comp_coe, ExtSimplex.map_comp]
    rfl

end Supplements
