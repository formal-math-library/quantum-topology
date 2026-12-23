/-
An object of triples: an object beside two discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachData

/-!
# An object beside two discs

For a fixed object `m₀` of the value of `X₀`, an object `Xt` stands for `X₀` beside two discs when
pairs of labels give objects of its value, read by three morphisms: multiplying the discs,
attaching the first, and keeping the two discs. Multiplying beside `X₀` is multiplying the discs,
and a path between the two ways of attaching both discs reads the associativity.

## Main definitions

* `FactorizationHomology.Bridge.labelPair`: two labels as a family of two.
* `FactorizationHomology.Bridge.TwoDiscElements`: the data, with the elements `pt`, `mul`, `left`,
  `two`, `fst`.

## Main results

* `TwoDiscElements.isPairing`: such an element is given by `fst` and `two`.
-/

universe vA uA v u w vM uM

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements

/-- Two objects as a family of two. -/
def labelPair (A : Type uA) [Category.{vA} A] : A × A ⥤ (Fin 2 → A) where
  obj p := Fin.cons p.1 (Fin.cons p.2 Fin.elim0)
  map f := Fin.cases f.1 (Fin.cases f.2 fun i => i.elim0)
  map_id _ := funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  map_comp _ _ := funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {K : PlaneCoordinates F A}
  {X₀ : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}
  {M : Type uM} [Category.{vM} M] {e : M ≌ F.obj X₀} {Φ : A ⥤ M ⥤ M}
  {Xd : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}

/-- An object beside two discs, on pairs of labels beside one object of `M`. -/
structure TwoDiscElements (D : DiscElements K e Φ Xd) (m₀ : M)
    (Xt : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
      P D}) where
  /-- The morphism multiplying the discs. -/
  mulBase : Xt.1 ⟶ Xd.1
  /-- The morphism attaching the first disc. -/
  leftBase : Xt.1 ⟶ Xd.1
  /-- The morphism keeping the two discs. -/
  twoBase : Xt.1 ⟶ planes 2
  /-- The object of two labels. -/
  value : A × A ⥤ F.obj Xt
  /-- Multiplying takes the product. -/
  mulIso : value ⋙ F.app mulBase ≅
    MonoidalCategory.tensor A ⋙ Prod.sectR m₀ A ⋙ D.value
  /-- Attaching the first disc acts by the first label. -/
  leftIso : value ⋙ F.app leftBase ≅
    ((CategoryTheory.Prod.fst A A ⋙ Φ.flip.obj m₀).prod' (CategoryTheory.Prod.snd A A)) ⋙ D.value
  /-- The two discs have the two labels. -/
  twoIso : value ⋙ F.app (Y := K.planesObj 2) twoBase ≅ labelPair A ⋙ K.mult 2
  base_ext : ∀ {X} (f g : X ⟶ Xt.1), f ≫ mulBase ≫ D.fstBase = g ≫ mulBase ≫ D.fstBase →
    f ≫ twoBase = g ≫ twoBase → f = g
  exists_map : ∀ {p q : F.obj Xt} (a : (F.app (mulBase ≫ D.fstBase)).obj p ⟶
      (F.app (mulBase ≫ D.fstBase)).obj q)
    (b : (F.app (Y := K.planesObj 2) twoBase).obj p ⟶ (F.app (Y := K.planesObj 2) twoBase).obj q),
    ∃ φ : p ⟶ q, (F.app (mulBase ≫ D.fstBase)).map φ = a ∧
      (F.app (Y := K.planesObj 2) twoBase).map φ = b
  map_ext : ∀ {p q : F.obj Xt} (φ ψ : p ⟶ q),
    (F.app (mulBase ≫ D.fstBase)).map φ = (F.app (mulBase ≫ D.fstBase)).map ψ →
    (F.app (Y := K.planesObj 2) twoBase).map φ = (F.app (Y := K.planesObj 2) twoBase).map ψ →
    φ = ψ

namespace TwoDiscElements

variable {D : DiscElements K e Φ Xd} {m₀ : M}
  {Xt : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}} (T : TwoDiscElements D m₀ Xt) (a b : A)

/-- The element of two labels. -/
abbrev pt : F.Elements :=
  ⟨Xt, T.value.obj (a, b)⟩

/-- Multiplying. -/
def mul : T.pt a b ⟶ D.pt m₀ (a ⊗ b) :=
  ⟨T.mulBase, T.mulIso.hom.app (a, b)⟩

/-- Attaching the first. -/
def left : T.pt a b ⟶ D.pt ((Φ.obj a).obj m₀) b :=
  ⟨T.leftBase, T.leftIso.hom.app (a, b)⟩

/-- The two discs. -/
def two : T.pt a b ⟶ K.pt 2 (Fin.cons a (Fin.cons b Fin.elim0)) :=
  ⟨T.twoBase, T.twoIso.hom.app (a, b)⟩

/-- The object kept. -/
abbrev fst : T.pt a b ⟶ PlaneMultiplication.surfacePt e m₀ :=
  T.mul a b ≫ D.fst m₀ (a ⊗ b)

@[simp]
theorem mul_base : Hom.base (T.mul a b) = T.mulBase :=
  rfl

@[simp]
theorem left_base : Hom.base (T.left a b) = T.leftBase :=
  rfl

@[simp]
theorem two_base : Hom.base (T.two a b) = T.twoBase :=
  rfl

instance : IsIso (Hom.fibre (T.mul a b)) :=
  (T.mulIso.app (a, b)).isIso_hom

instance : IsIso (Hom.fibre (T.left a b)) :=
  (T.leftIso.app (a, b)).isIso_hom

instance : IsIso (Hom.fibre (T.two a b)) :=
  (T.twoIso.app (a, b)).isIso_hom

/-- An element beside two discs is given by the object kept and the two discs. -/
theorem isPairing : IsPairing (T.fst a b) (T.two a b) where
  base_ext := T.base_ext
  isIso₁ := isIso_fibre_comp' _ _
  isIso₂ := inferInstance
  exists_map := T.exists_map
  map_ext := T.map_ext

variable {a b} {a' b' : A} (f : a ⟶ a') (g : b ⟶ b')

/-- A map of the labels, as a morphism of elements. -/
abbrev liftMap : T.pt a b ⟶ T.pt a' b' :=
  Elements.lift (T.value.map (show (a, b) ⟶ (a', b') from (f, g)))

@[reassoc]
theorem liftMap_mul : T.liftMap f g ≫ T.mul a' b' = T.mul a b ≫ D.liftMap (𝟙 m₀) (f ⊗ₘ g) := by
  rw [lift_comp, comp_lift]
  exact congrArg (Hom.mk _) (T.mulIso.hom.naturality (show (a, b) ⟶ (a', b') from (f, g)))

@[reassoc]
theorem liftMap_left :
    T.liftMap f g ≫ T.left a' b' = T.left a b ≫ D.liftMap ((Φ.map f).app m₀) g := by
  rw [lift_comp, comp_lift]
  exact congrArg (Hom.mk _) (T.leftIso.hom.naturality (show (a, b) ⟶ (a', b') from (f, g)))

@[reassoc]
theorem liftMap_two : T.liftMap f g ≫ T.two a' b' =
    T.two a b ≫ Elements.lift ((K.mult 2).map ((labelPair A).map
      (show (a, b) ⟶ (a', b') from (f, g)))) := by
  rw [lift_comp, comp_lift]
  exact congrArg (Hom.mk _) (T.twoIso.hom.naturality (show (a, b) ⟶ (a', b') from (f, g)))

@[reassoc]
theorem liftMap_fst : T.liftMap f g ≫ T.fst a' b' = T.fst a b := by
  rw [fst, liftMap_mul_assoc, DiscElements.liftMap_fst, CategoryTheory.Functor.map_id, lift_id,
    Category.comp_id]

end TwoDiscElements

end FactorizationHomology.Bridge

end
