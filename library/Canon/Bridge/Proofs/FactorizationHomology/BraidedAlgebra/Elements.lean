/-
The category of the objects in the values of a functor on objects and isotopies.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskFunctor

/-!
# Elements of a functor on objects and isotopies

The objects of the values of a functor on objects and isotopies form a category: a morphism is a
morphism of objects with a map out of the image of the source. Equations between composites of
comparisons become equations of morphisms, in which composites are strictly associative.

## Main definitions

* `DiskFunctor.Elements`: the category; `Elements.Hom.base`, `Elements.Hom.fibre`.
* `Elements.lift`: the morphism of a map in one value.
* `Elements.move`: a morphism carried along a path of its base.
* `Elements.fac`: the factor of a morphism through one with invertible fibre.

## Main results

* `Elements.map_fibre_eq_of_comp_eq`, `Elements.eq_of_comp_eq`, `Elements.move_comp`,
  `Elements.comp_move`.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge

universe v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} (F : DiskFunctor.{v, u} hC P)

namespace DiskFunctor

/-- An object with the property and an object of its value. -/
structure Elements where
  /-- The object. -/
  base : {D : C // P D}
  /-- The object of its value. -/
  fibre : F.obj base

variable {F}

/-- The functor of a morphism. -/
abbrev app (F : DiskFunctor.{v, u} hC P) {X Y : {D : C // P D}} (f : X.1 ⟶ Y.1) :
    F.obj X ⥤ F.obj Y :=
  (F.map X Y).obj ⟨f⟩

namespace Elements

/-- A morphism of objects and a map out of the image of the source. -/
@[ext]
structure Hom (X Y : F.Elements) where
  /-- The morphism of objects. -/
  base : X.base.1 ⟶ Y.base.1
  /-- The map in the value of the target. -/
  fibre : (F.app base).obj X.fibre ⟶ Y.fibre

/-- The composite of two morphisms. -/
def Hom.comp {X Y Z : F.Elements} (m : Hom X Y) (n : Hom Y Z) : Hom X Z where
  base := m.base ≫ n.base
  fibre := (F.mapComp m.base n.base _ rfl).hom.app X.fibre ≫ (F.app n.base).map m.fibre ≫ n.fibre

/-- A composite, with its base replaced by an equal morphism. -/
theorem Hom.comp_eq {X Y Z : F.Elements} (m : Hom X Y) (n : Hom Y Z) {h : X.base.1 ⟶ Z.base.1}
    (w : m.base ≫ n.base = h) :
    m.comp n = ⟨h, (F.mapComp m.base n.base h w).hom.app X.fibre ≫
      (F.app n.base).map m.fibre ≫ n.fibre⟩ := by
  subst w
  rfl

instance : Category F.Elements where
  Hom := Hom
  id X := ⟨𝟙 X.base.1, (F.mapId X.base).hom.app X.fibre⟩
  comp := Hom.comp
  id_comp {X Y} m := (Hom.comp_eq _ m (Category.id_comp m.base)).trans <|
    congrArg (Hom.mk m.base) <| (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ m.fibre) (F.mapId_comp m.base X.fibre)).trans (Category.id_comp _)
  comp_id {X Y} m := (Hom.comp_eq m _ (Category.comp_id m.base)).trans <|
    congrArg (Hom.mk m.base) <|
      (congrArg (_ ≫ ·) ((F.mapId Y.base).hom.naturality m.fibre)).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ m.fibre) (F.mapComp_id m.base X.fibre)).trans (Category.id_comp _)
  assoc {W X Y Z} l m n := (Hom.comp_eq (l.comp m) n (Category.assoc _ _ _)).trans <|
    congrArg (Hom.mk _) <| by
      dsimp only [Hom.comp]
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
        ← Category.assoc ((F.mapComp _ _ _ _).hom.app W.fibre),
        F.mapComp_assoc l.base m.base n.base _ (m.base ≫ n.base) (l.base ≫ m.base ≫ n.base) rfl rfl
          (Category.assoc _ _ _) rfl W.fibre, Category.assoc]
      congr 1
      exact ((F.mapComp m.base n.base _ rfl).hom.naturality_assoc l.fibre _).symm

@[simp]
theorem id_base (X : F.Elements) : Hom.base (𝟙 X) = 𝟙 X.base.1 :=
  rfl

@[simp]
theorem comp_base {X Y Z : F.Elements} (m : X ⟶ Y) (n : Y ⟶ Z) :
    Hom.base (m ≫ n) = Hom.base m ≫ Hom.base n :=
  rfl

theorem comp_fibre {X Y Z : F.Elements} (m : X ⟶ Y) (n : Y ⟶ Z) :
    Hom.fibre (m ≫ n) = (F.mapComp (Hom.base m) (Hom.base n) _ rfl).hom.app X.fibre ≫
      (F.app (Hom.base n)).map (Hom.fibre m) ≫ Hom.fibre n :=
  rfl

/-! ### Maps in one value -/

variable {X : {D : C // P D}}

/-- The morphism of a map in one value. -/
def lift {u v : F.obj X} (φ : u ⟶ v) : (⟨X, u⟩ : F.Elements) ⟶ ⟨X, v⟩ :=
  ⟨𝟙 X.1, (F.mapId X).hom.app u ≫ φ⟩

theorem lift_id (u : F.obj X) : lift (𝟙 u) = 𝟙 (⟨X, u⟩ : F.Elements) :=
  congrArg (Hom.mk (X := ⟨X, u⟩) (Y := ⟨X, u⟩) (𝟙 X.1)) (Category.comp_id _)

theorem comp_lift {Y : F.Elements} {u v : F.obj X} (m : Y ⟶ ⟨X, u⟩) (φ : u ⟶ v) :
    m ≫ lift φ = (Hom.mk (Hom.base (Y := ⟨X, u⟩) m) (Hom.fibre (Y := ⟨X, u⟩) m ≫ φ) :
      Hom Y ⟨X, v⟩) :=
  (Hom.comp_eq m _ (Category.comp_id (Hom.base m))).trans <| congrArg (Hom.mk _) <|
    (congrArg (_ ≫ ·) (((F.mapId X).hom.naturality_assoc (Hom.fibre m) φ))).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ Hom.fibre m ≫ φ) (F.mapComp_id (Hom.base m) Y.fibre)).trans
          (Category.id_comp _)

theorem lift_comp {Y : F.Elements} {u v : F.obj X} (φ : u ⟶ v) (m : (⟨X, v⟩ : F.Elements) ⟶ Y) :
    lift φ ≫ m = (Hom.mk (Hom.base (X := ⟨X, v⟩) m)
      ((F.app (Hom.base (X := ⟨X, v⟩) m)).map φ ≫ Hom.fibre (X := ⟨X, v⟩) m) : Hom ⟨X, u⟩ Y) := by
  refine (Hom.comp_eq _ m (Category.id_comp (Hom.base m))).trans (congrArg (Hom.mk _) ?_)
  refine (congrArg (fun e => _ ≫ e ≫ _) ((F.app (Hom.base m)).map_comp _ φ)).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) (F.mapId_comp (Hom.base m) u)).trans (Category.id_comp _)

@[reassoc]
theorem lift_comp_lift {u v w : F.obj X} (φ : u ⟶ v) (ψ : v ⟶ w) :
    lift φ ≫ lift ψ = lift (φ ≫ ψ) :=
  (comp_lift _ ψ).trans
    (congrArg (Hom.mk (X := ⟨X, u⟩) (Y := ⟨X, w⟩) (𝟙 X.1)) (Category.assoc _ _ _))

instance {u v : F.obj X} (φ : u ⟶ v) [IsIso φ] : IsIso (lift φ) :=
  ⟨lift (inv φ), by rw [lift_comp_lift, IsIso.hom_inv_id, lift_id],
    by rw [lift_comp_lift, IsIso.inv_hom_id, lift_id]⟩

/-! ### Paths of bases -/

variable {Y Z : F.Elements}

/-- A morphism carried along a path of its base. -/
def move (m : Y ⟶ Z) {g : Y.base.1 ⟶ Z.base.1} (γ : Path (Hom.base m) g) : Y ⟶ Z :=
  ⟨g, ((F.map Y.base Z.base).map (X := ⟨g⟩) (Y := ⟨Hom.base m⟩)
    (Path.Homotopic.Quotient.mk γ.symm)).app Y.fibre ≫ Hom.fibre m⟩

theorem move_congr (m : Y ⟶ Z) {g : Y.base.1 ⟶ Z.base.1} {γ γ' : Path (Hom.base m) g}
    (h : γ.Homotopic γ') : move m γ = move m γ' := by
  unfold move
  rw [Path.Homotopic.Quotient.eq.2 h.symm₂]

theorem move_refl (m : Y ⟶ Z) : move m (Path.refl _) = m := by
  refine congrArg (Hom.mk (Hom.base m)) ?_
  rw [Path.refl_symm, show Path.Homotopic.Quotient.mk (Path.refl (Hom.base m)) =
    𝟙 (⟨Hom.base m⟩ : FundamentalGroupoid (Y.base.1 ⟶ Z.base.1)) from rfl,
    CategoryTheory.Functor.map_id]
  exact Category.id_comp _

theorem move_trans (m : Y ⟶ Z) {g g' : Y.base.1 ⟶ Z.base.1} (γ : Path (Hom.base m) g)
    (δ : Path g g') : move (move m γ) δ = move m (γ.trans δ) := by
  refine congrArg (Hom.mk g') ?_
  rw [Path.trans_symm, show Path.Homotopic.Quotient.mk (δ.symm.trans γ.symm) =
    CategoryStruct.comp (obj := FundamentalGroupoid (Y.base.1 ⟶ Z.base.1)) (X := ⟨g'⟩) (Y := ⟨g⟩)
      (Z := ⟨Hom.base m⟩) (Path.Homotopic.Quotient.mk δ.symm) (Path.Homotopic.Quotient.mk γ.symm)
    from Path.Homotopic.Quotient.mk_trans _ _, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rfl

@[reassoc]
theorem comp_move {W : F.Elements} (l : W ⟶ Y) (m : Y ⟶ Z) {g : Y.base.1 ⟶ Z.base.1}
    (γ : Path (Hom.base m) g) :
    l ≫ move m γ = move (l ≫ m) (pathPrecomp hC (Hom.base l) γ rfl rfl) := by
  refine congrArg (Hom.mk (Hom.base l ≫ g)) ?_
  have h := F.mapComp_right (Hom.base l) γ.symm (h := Hom.base l ≫ g)
    (h' := Hom.base l ≫ Hom.base m) rfl rfl W.fibre
  refine Eq.trans ?_ ((reassoc_of% h) _).symm
  exact congrArg (_ ≫ ·) (((F.map Y.base Z.base).map (X := ⟨g⟩) (Y := ⟨Hom.base m⟩)
    (Path.Homotopic.Quotient.mk γ.symm)).naturality_assoc (Hom.fibre l) (Hom.fibre m))

@[reassoc]
theorem move_comp {W : F.Elements} (m : W ⟶ Y) (n : Y ⟶ Z) {g : W.base.1 ⟶ Y.base.1}
    (γ : Path (Hom.base m) g) :
    move m γ ≫ n = move (m ≫ n) (pathPostcomp hC γ (Hom.base n) rfl rfl) := by
  refine congrArg (Hom.mk (g ≫ Hom.base n)) ?_
  have h := F.mapComp_left γ.symm (Hom.base n) (h := g ≫ Hom.base n)
    (h' := Hom.base m ≫ Hom.base n) rfl rfl W.fibre
  refine Eq.trans ?_ ((reassoc_of% h) _).symm
  exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) ((F.app (Hom.base n)).map_comp _ _)).trans
    (Category.assoc _ _ _))

/-- Equal morphisms carried along paths with the same stages are equal. -/
theorem move_ext {m m' : Y ⟶ Z} {g g' : Y.base.1 ⟶ Z.base.1} (h : m = m')
    (γ : Path (Hom.base m) g) (γ' : Path (Hom.base m') g') (ht : ∀ t, γ t = γ' t) :
    move m γ = move m' γ' := by
  subst h
  obtain rfl : g = g' := γ.target.symm.trans ((ht 1).trans γ'.target)
  rw [Path.ext (funext ht)]

/-- A morphism carried along a path that does not move is itself. -/
theorem move_eq_self (m : Y ⟶ Z) {g : Y.base.1 ⟶ Z.base.1} (γ : Path (Hom.base m) g)
    (ht : ∀ t, γ t = Hom.base m) : move m γ = m :=
  (move_ext rfl γ (Path.refl _) ht).trans (move_refl m)

/-! ### Invertible fibres -/

theorem map_fibre_eq_of_comp_eq {W : F.Elements} (p : Z ⟶ W) [IsIso (Hom.fibre p)]
    {f : Y.base.1 ⟶ Z.base.1} {a b : (F.app f).obj Y.fibre ⟶ Z.fibre}
    (h : Hom.comp ⟨f, a⟩ p = Hom.comp ⟨f, b⟩ p) :
    (F.app (Hom.base p)).map a = (F.app (Hom.base p)).map b :=
  (cancel_mono (Hom.fibre p)).1 ((cancel_epi
    ((F.mapComp f (Hom.base p) _ rfl).hom.app Y.fibre)).1 (eq_of_heq (Hom.mk.inj h).2))

/-- The factor of a morphism through one with an invertible fibre. -/
def fac {W : F.Elements} (m : W ⟶ Y) [IsIso (Hom.fibre m)] (n : W ⟶ Z)
    (g : Y.base.1 ⟶ Z.base.1) (h : Hom.base m ≫ g = Hom.base n) : Y ⟶ Z :=
  ⟨g, (F.app g).map (inv (Hom.fibre m)) ≫
    (F.mapComp (Hom.base m) g _ h).inv.app W.fibre ≫ Hom.fibre n⟩

theorem comp_fac {W : F.Elements} (m : W ⟶ Y) [IsIso (Hom.fibre m)] (n : W ⟶ Z)
    (g : Y.base.1 ⟶ Z.base.1) (h : Hom.base m ≫ g = Hom.base n) : m ≫ fac m n g h = n := by
  refine (Hom.comp_eq m _ h).trans (congrArg (Hom.mk (Hom.base n)) ?_)
  simp only [fac, ← Functor.map_comp_assoc, IsIso.hom_inv_id]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc]

/-- Two morphisms out of an object with the same base are equal when they are after a morphism
into it with an invertible fibre. -/
theorem eq_of_comp_eq {W : F.Elements} (m : W ⟶ Y) [IsIso (Hom.fibre m)] {n n' : Y ⟶ Z}
    (h : Hom.base n = Hom.base n') (e : m ≫ n = m ≫ n') : n = n' := by
  obtain ⟨f, a⟩ := n
  obtain ⟨g, b⟩ := n'
  dsimp only at h
  subst h
  exact congrArg (Hom.mk f) ((cancel_epi ((F.app f).map (Hom.fibre m))).1
    ((cancel_epi ((F.mapComp (Hom.base m) f _ rfl).hom.app W.fibre)).1
      (eq_of_heq (Hom.mk.inj e).2)))

end Elements

end DiskFunctor

end FactorizationHomology.Bridge

end
