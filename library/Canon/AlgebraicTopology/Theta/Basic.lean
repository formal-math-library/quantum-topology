import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Square
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.CategoryTheory.WithTerminal.Basic
import Mathlib.CategoryTheory.Yoneda

universe u v w w'

open CategoryTheory Limits Opposite Simplicial

abbrev Pointed.Nonbase (X : Pointed.{u}) : Type u := {x : X // x ≠ X.point}

abbrev FinitePointed : Type 1 := ObjectProperty.FullSubcategory fun X : Pointed.{0} => Finite X

abbrev FinitePointed.starPlus : FinitePointed :=
  ⟨Pointed.of (none : Option Unit), inferInstanceAs (Finite (Option Unit))⟩

abbrev FinPointedStar : Type 1 :=
  ObjectProperty.FullSubcategory fun f : Under FinitePointed.starPlus =>
    f.hom.hom.toFun (some ()) ≠ f.right.obj.point

def FinPointedStar.proj : FinPointedStar ⥤ FinitePointed :=
  ObjectProperty.ι _ ⋙ Under.forget _

structure FinPointedStar.BaseChange {E : Type u} [Category.{v} E] (q : E ⥤ FinitePointed) where
  fst : E
  snd : FinPointedStar
  eq : q.obj fst = FinPointedStar.proj.obj snd

namespace FinPointedStar.BaseChange

variable {E : Type u} [Category.{v} E] {q : E ⥤ FinitePointed}

structure Hom (X Y : BaseChange q) where
  fst : X.fst ⟶ Y.fst
  snd : X.snd ⟶ Y.snd
  w : q.map fst ≫ eqToHom Y.eq = eqToHom X.eq ≫ FinPointedStar.proj.map snd

instance : Category (BaseChange q) where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _, by
    rw [q.map_id, FinPointedStar.proj.map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.fst ≫ g.fst, f.snd ≫ g.snd, by
    rw [q.map_comp, Category.assoc, g.w, ← Category.assoc, f.w, Category.assoc,
      FinPointedStar.proj.map_comp]⟩

def fstFunctor : BaseChange q ⥤ E where
  obj X := X.fst
  map f := Hom.fst f

def sndFunctor : BaseChange q ⥤ FinPointedStar where
  obj X := X.snd
  map f := Hom.snd f

end FinPointedStar.BaseChange

namespace CategoryTheory

variable {D : Type u} [Category.{v} D] (p : D ⥤ FinitePointed) (C : Type w) [Category.{w'} C]

structure Wreath where
  base : D
  fiber : (p.obj base).obj.Nonbase → C

namespace Wreath

variable {p C}

structure Hom (X Y : Wreath p C) where
  base : X.base ⟶ Y.base
  fiber (i : (p.obj X.base).obj.Nonbase) (j : (p.obj Y.base).obj.Nonbase) :
    (p.map base).hom.toFun i.1 = j.1 → (X.fiber i ⟶ Y.fiber j)

theorem Hom.ext' {X Y : Wreath p C} {f g : Hom X Y} (hb : f.base = g.base)
    (hf : ∀ i j h h', f.fiber i j h = g.fiber i j h') : f = g := by
  obtain ⟨b, φ⟩ := f
  obtain ⟨b', ψ⟩ := g
  dsimp only at hb
  subst hb
  congr 1
  funext i j h
  exact hf i j h h

instance : Category (Wreath p C) where
  Hom := Hom
  id X := ⟨𝟙 _, fun i j h => eqToHom (congrArg X.fiber (Subtype.ext
    ((congrArg (fun φ => φ.hom.toFun i.1) (p.map_id X.base)).symm.trans h)))⟩
  comp {X Y Z} f g := ⟨f.base ≫ g.base, fun i k h =>
    f.fiber i ⟨(p.map f.base).hom.toFun i.1, fun e => k.2 (h.symm.trans
      ((congrArg (fun φ => φ.hom.toFun i.1) (p.map_comp f.base g.base)).trans
        ((congrArg (p.map g.base).hom.toFun e).trans (p.map g.base).hom.map_point)))⟩ rfl ≫
      g.fiber _ k ((congrArg (fun φ => φ.hom.toFun i.1) (p.map_comp f.base g.base)).symm.trans h)⟩
  id_comp {X Y} f := Hom.ext' (Category.id_comp _) fun i k h h' => by
    have key : ∀ (j : (p.obj X.base).obj.Nonbase) (e : i = j) hj,
        eqToHom (congrArg X.fiber e) ≫ f.fiber j k hj = f.fiber i k h' := by
      rintro _ rfl _; simp only [eqToHom_refl, Category.id_comp]
    exact key _ (Subtype.ext ((congrArg (fun φ => φ.hom.toFun i.1) (p.map_id X.base)).symm)) _
  comp_id {X Y} f := Hom.ext' (Category.comp_id _) fun i k h h' => by
    have key : ∀ (j : (p.obj Y.base).obj.Nonbase) (e : j = k) hj,
        f.fiber i j hj ≫ eqToHom (congrArg Y.fiber e) = f.fiber i k h' := by
      rintro _ rfl _; simp only [eqToHom_refl, Category.comp_id]
    exact key _ (Subtype.ext h') _
  assoc {W X Y Z} f g h := Hom.ext' (Category.assoc _ _ _) fun i l hl hl' => by
    have key : ∀ (a : (p.obj X.base).obj.Nonbase) (j j' : (p.obj Y.base).obj.Nonbase)
        (_ : j = j') hg hg' hh hh',
        g.fiber a j hg ≫ h.fiber j l hh = g.fiber a j' hg' ≫ h.fiber j' l hh' := by
      rintro _ _ _ rfl _ _ _ _; rfl
    refine (Category.assoc _ _ _).trans (congrArg (f.fiber i _ rfl ≫ ·)
      (key _ _ _ (Subtype.ext ?_) _ _ _ _))
    exact congrArg (fun φ => φ.hom.toFun i.1) (p.map_comp f.base g.base)

def proj : Wreath p C ⥤ D where
  obj X := X.base
  map f := f.base

def map {C' : Type*} [Category C'] (F : C ⥤ C') : Wreath p C ⥤ Wreath p C' where
  obj X := ⟨X.base, fun i => F.obj (X.fiber i)⟩
  map f := ⟨f.base, fun i j h => F.map (f.fiber i j h)⟩
  map_id X := Hom.ext' rfl fun i _ h _ => eqToHom_map F (congrArg X.fiber (Subtype.ext
    ((congrArg (fun φ => φ.hom.toFun i.1) (p.map_id X.base)).symm.trans h)))
  map_comp _ _ := Hom.ext' rfl fun _ _ _ _ => F.map_comp _ _

end Wreath

def _root_.SimplexCategory.intervalModBoundaryMap {l m : SimplexCategory} (f : l ⟶ m) :
    Option {g : m ⟶ ⦋1⦌ // Function.Surjective g.toOrderHom} →
      Option {g : l ⟶ ⦋1⦌ // Function.Surjective g.toOrderHom} :=
  fun x => x.bind fun g =>
    if h : Function.Surjective (f ≫ g.1).toOrderHom then some ⟨_, h⟩ else none

def _root_.SimplexCategory.intervalModBoundary : SimplexCategoryᵒᵖ ⥤ FinitePointed where
  obj m := ⟨Pointed.of (none : Option {g : m.unop ⟶ ⦋1⦌ // Function.Surjective g.toOrderHom}),
    inferInstanceAs (Finite (Option _))⟩
  map f := ⟨⟨SimplexCategory.intervalModBoundaryMap f.unop, rfl⟩⟩
  map_id m := by
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_))
    show SimplexCategory.intervalModBoundaryMap (𝟙 m.unop) x = x
    rcases x with _ | ⟨g, hg⟩
    · rfl
    · simp only [SimplexCategory.intervalModBoundaryMap, Option.bind_some, Category.id_comp]
      exact dif_pos hg
  map_comp f g := by
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_))
    show SimplexCategory.intervalModBoundaryMap (g.unop ≫ f.unop) x =
      SimplexCategory.intervalModBoundaryMap g.unop
        (SimplexCategory.intervalModBoundaryMap f.unop x)
    rcases x with _ | ⟨a, ha⟩
    · rfl
    · simp only [SimplexCategory.intervalModBoundaryMap, Option.bind_some, Category.assoc]
      by_cases h : Function.Surjective (f.unop ≫ a).toOrderHom
      · rw [dif_pos h, Option.bind_some]
      · rw [dif_neg h, Option.bind_none, dif_neg (show ¬ Function.Surjective
          (g.unop ≫ f.unop ≫ a).toOrderHom from
            fun hs => h (Function.Surjective.of_comp (g := g.unop.toOrderHom) hs))]

def thetaOp : ℕ → Cat.{0, 0}
  | 0 => Cat.of (Discrete PUnit)
  | n + 1 => Cat.of (Wreath SimplexCategory.intervalModBoundary (thetaOp n))

abbrev Theta (n : ℕ) : Type := (thetaOp n)ᵒᵖ

namespace Theta

abbrev toWreath {n : ℕ} (T : Theta (n + 1)) :
    Wreath SimplexCategory.intervalModBoundary (thetaOp n) := T.unop

abbrev toWreathHom {n : ℕ} {X Y : Theta (n + 1)} (f : X ⟶ Y) :
    Wreath.Hom Y.toWreath X.toWreath := f.unop

def cell : (n i : ℕ) → i ≤ n → Theta n
  | 0, _, _ => op ⟨default⟩
  | n + 1, 0, _ => op (⟨op ⦋0⦌, fun _ => (cell n 0 n.zero_le).unop⟩ : Wreath _ (thetaOp n))
  | n + 1, i + 1, h =>
    op (⟨op ⦋1⦌, fun _ => (cell n i (Nat.le_of_succ_le_succ h)).unop⟩ : Wreath _ (thetaOp n))

def dimLE : (n k : ℕ) → ObjectProperty (Theta n)
  | 0, _ => fun _ => True
  | _ + 1, 0 => fun T => T.toWreath.base = op ⦋0⦌
  | n + 1, k + 1 => fun T => ∀ i, dimLE n k (op (T.toWreath.fiber i))

def cellBoundary (n i : ℕ) (h : i ≤ n) : Subfunctor (yoneda.obj (cell n i h)) where
  obj T := {g | i ≠ 0 ∧ ∃ (S : Theta n) (a : T.unop ⟶ S) (b : S ⟶ cell n i h),
    dimLE n (i - 1) S ∧ a ≫ b = g}
  map f := by
    rintro _ ⟨hi, S, a, b, hS, rfl⟩
    exact ⟨hi, S, f.unop ≫ a, b, hS, by
      simp only [Category.assoc, yoneda_obj_map, yoneda_obj_obj, TypeCat.hom_ofHom,
        TypeCat.Fun.coe_mk]⟩

end Theta

def _root_.SimplexCategory.inert : MorphismProperty SimplexCategory :=
  fun a _ f => ∃ c : ℕ, ∀ j : Fin (a.len + 1), (f.toOrderHom j : ℕ) = c + j

def Theta.inert : (n : ℕ) → MorphismProperty (Theta n)
  | 0 => ⊤
  | n + 1 => fun _ _ f => SimplexCategory.inert (Theta.toWreathHom f).base.unop ∧
      ∀ i j h, Theta.inert n ((Theta.toWreathHom f).fiber i j h).op

def Theta.IsSegalCovering {n : ℕ} (sq : Square (Theta n)) : Prop :=
  IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄ ∧ Theta.inert n sq.f₁₂ ∧ Theta.inert n sq.f₁₃ ∧
    Theta.inert n sq.f₂₄ ∧ Theta.inert n sq.f₃₄ ∧ Theta.inert n (sq.f₁₂ ≫ sq.f₂₄)

inductive WithZeroObject (C : Type u) : Type u
  | of : C → WithZeroObject C
  | zero : WithZeroObject C

namespace WithZeroObject

variable {C : Type u} [Category.{v} C]

def Hom : WithZeroObject C → WithZeroObject C → Type v
  | of X, of Y => Option (X ⟶ Y)
  | _, _ => PUnit.{v + 1}

def comp : ∀ {X Y Z : WithZeroObject C}, Hom X Y → Hom Y Z → Hom X Z
  | of _, of _, of _, some f, some g => some (f ≫ g)
  | of _, of _, of _, _, _ => none
  | of _, zero, of _, _, _ => none
  | zero, _, of _, _, _ => ⟨⟩
  | of _, _, zero, _, _ => ⟨⟩
  | zero, _, zero, _, _ => ⟨⟩

instance : Category (WithZeroObject C) where
  Hom := Hom
  id X := match X with
    | of X => some (𝟙 X)
    | zero => ⟨⟩
  comp := comp
  id_comp {X Y} f := by
    rcases X with X | _ <;> rcases Y with Y | _ <;> cases f <;>
      first | rfl | exact congrArg some (Category.id_comp _)
  comp_id {X Y} f := by
    rcases X with X | _ <;> rcases Y with Y | _ <;> cases f <;>
      first | rfl | exact congrArg some (Category.comp_id _)
  assoc {W X Y Z} f g h := by
    rcases W with W | _ <;> rcases X with X | _ <;> rcases Y with Y | _ <;>
      rcases Z with Z | _ <;> cases f <;> cases g <;> cases h <;>
      first | rfl | exact congrArg some (Category.assoc _ _ _)

def incl : C ⥤ WithZeroObject C where
  obj := of
  map f := some f

end WithZeroObject

abbrev Theta.ZeroPointed (n : ℕ) : Type := WithZeroObject (Theta n)

def Theta.suspend (n : ℕ) : Theta n ⥤ Theta (n + 1) where
  obj T := op (⟨op ⦋1⦌, fun _ => T.unop⟩ : Wreath _ (thetaOp n))
  map f := Quiver.Hom.op ⟨𝟙 _, fun _ _ _ => f.unop⟩
  map_id T := Quiver.Hom.unop_inj
    (Wreath.Hom.ext' rfl fun _ _ _ _ => (eqToHom_refl T.unop rfl).symm)
  map_comp _ _ := Quiver.Hom.unop_inj (Wreath.Hom.ext' (Category.comp_id _).symm fun _ _ _ _ => rfl)

def Theta.horizontal (n : ℕ) : SimplexCategory ⥤ Theta (n + 1) where
  obj m := op (⟨op m, fun _ => (Theta.cell n 0 n.zero_le).unop⟩ : Wreath _ (thetaOp n))
  map f := Quiver.Hom.op ⟨f.op, fun _ _ _ => 𝟙 _⟩
  map_id _ := Quiver.Hom.unop_inj (Wreath.Hom.ext' rfl fun _ _ _ _ =>
    (eqToHom_refl (Theta.cell n 0 n.zero_le).unop rfl).symm)
  map_comp _ _ := Quiver.Hom.unop_inj (Wreath.Hom.ext' rfl fun _ _ _ _ => (Category.comp_id _).symm)

def Theta.univalenceShape : MultispanShape.{0, 0} where
  L := Bool
  R := Option Bool
  fst _ := none
  snd b := some b

def _root_.SimplexCategory.univalenceDiagram :
    WithTerminal (WalkingMultispan Theta.univalenceShape) ⥤ SimplexCategory :=
  WithTerminal.lift (MultispanIndex.multispan
    { left := fun _ => ⦋1⦌
      right := fun r => r.elim ⦋3⦌ fun _ => ⦋0⦌
      fst := fun b => SimplexCategory.mkHom ⟨fun i => ⟨2 * i.val + b.toNat, by
          have := i.isLt; cases b <;>
            simp only [Nat.reduceAdd, Bool.toNat_false, Bool.toNat_true, add_zero, gt_iff_lt] <;>
            omega⟩,
        fun x y (hxy : x.val ≤ y.val) => Fin.mk_le_mk.mpr (by omega)⟩
      snd := fun _ => SimplexCategory.isTerminalZero.from _ })
    (fun _ => SimplexCategory.isTerminalZero.from _)
    (fun _ _ _ => SimplexCategory.isTerminalZero.hom_ext _ _)

def WithTerminal.cocone {J : Type*} [Category J] {E : Type*} [Category E]
    (F : WithTerminal J ⥤ E) : Cocone (WithTerminal.incl ⋙ F) where
  pt := F.obj .star
  ι := { app j := F.map (WithTerminal.homFrom j)
         naturality j j' f := by
           simp only [Functor.comp_map, Functor.const_obj_map, ← F.map_comp]
           exact (congrArg F.map (Subsingleton.elim (α := WithTerminal.incl.obj j ⟶
             WithTerminal.star) _ _)).trans (Category.comp_id _).symm }

def Theta.IsUnivalenceDiagram :
    (n : ℕ) → (WithTerminal (WalkingMultispan Theta.univalenceShape) ⥤ Theta n) → Prop
  | 0, _ => False
  | n + 1, F => Nonempty (IsColimit (WithTerminal.cocone F)) ∧
      (Nonempty (F ≅ SimplexCategory.univalenceDiagram ⋙ Theta.horizontal n) ∨
        ∃ G, Theta.IsUnivalenceDiagram n G ∧ Nonempty (F ≅ G ⋙ Theta.suspend n))

end CategoryTheory
