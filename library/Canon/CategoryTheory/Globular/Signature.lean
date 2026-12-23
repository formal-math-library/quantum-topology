import Canon.CategoryTheory.Globular.Basic
import Mathlib.CategoryTheory.Presentable.Finite

namespace CategoryTheory

open Limits Opposite

namespace GlobularSet

variable {n : ℕ}

structure Signature (n : ℕ) where
  Arity : Type
  arity : Arity → GlobularSet n
  isFinitelyPresentable : ∀ i, IsFinitelyPresentable.{0} (arity i)
  ops : Arity → GlobularSet n

namespace Signature

variable (S : Signature n)

abbrev Operation (i : S.Arity) (k : ℕ) (hk : k ≤ n) : Type := (S.ops i).obj (op ⟨k, hk⟩)

def ofOperations {J : Type} (f : J → GlobularSet n) (hf : ∀ j, IsFinitelyPresentable.{0} (f j))
    (k : J → ℕ) (hk : ∀ j, k j ≤ n) : Signature n where
  Arity := J
  arity := f
  isFinitelyPresentable := hf
  ops j := cell (k j) (hk j)

structure Algebra where
  A : GlobularSet n
  act : ∀ i, (S.arity i ⟶ A) → (S.ops i ⟶ A)

variable {S}

@[ext]
structure Algebra.Hom (A B : S.Algebra) where
  f : A.A ⟶ B.A
  comm : ∀ i (φ : S.arity i ⟶ A.A), A.act i φ ≫ f = B.act i (φ ≫ f)

instance : Category S.Algebra where
  Hom := Algebra.Hom
  id A := ⟨𝟙 A.A, fun i φ => by simp only [Category.comp_id]⟩
  comp g h := ⟨g.f ≫ h.f, fun i φ => by rw [← Category.assoc, g.comm, h.comm, Category.assoc]⟩
  id_comp _ := Algebra.Hom.ext (Category.id_comp _)
  comp_id _ := Algebra.Hom.ext (Category.comp_id _)
  assoc _ _ _ := Algebra.Hom.ext (Category.assoc _ _ _)

variable (S)

def polynomialFunctor : GlobularSet n ⥤ GlobularSet n where
  obj X :=
    { obj j := Σ i : S.Arity, (S.arity i ⟶ X) × (S.ops i).obj j
      map g := TypeCat.ofHom fun c => ⟨c.1, c.2.1, (S.ops c.1).map g c.2.2⟩
      map_id j := by
        ext ⟨i, φ, σ⟩ <;> first | rfl | exact heq_of_eq (Prod.ext rfl ((S.ops i).map_id_apply j σ))
      map_comp g g' := by
        ext ⟨i, φ, σ⟩ <;>
          first | rfl | exact heq_of_eq (Prod.ext rfl ((S.ops i).map_comp_apply g g' σ)) }
  map h := { app j := TypeCat.ofHom fun c => ⟨c.1, c.2.1 ≫ h, c.2.2⟩ }
  map_id X := by
    ext j ⟨i, φ, σ⟩ <;> rfl
  map_comp h h' := by
    ext j ⟨i, φ, σ⟩ <;> rfl

structure FlatEquation where
  src : GlobularSet n
  tgt : GlobularSet n
  isFinitelyPresentable_src : IsFinitelyPresentable.{0} src
  isFinitelyPresentable_tgt : IsFinitelyPresentable.{0} tgt
  lhs : src ⟶ S.polynomialFunctor.obj tgt
  rhs : src ⟶ S.polynomialFunctor.obj tgt

variable {S} in
def Algebra.str (A : S.Algebra) : S.polynomialFunctor.obj A.A ⟶ A.A where
  app j := TypeCat.ofHom fun c => (A.act c.1 c.2.1).app j c.2.2
  naturality j j' g := by
    ext ⟨i, φ, σ⟩
    exact NatTrans.naturality_apply (A.act i φ) g σ

variable {S} in
def Algebra.Satisfies (A : S.Algebra) (e : S.FlatEquation) : Prop :=
  ∀ φ : e.tgt ⟶ A.A, e.lhs ≫ S.polynomialFunctor.map φ ≫ A.str =
    e.rhs ≫ S.polynomialFunctor.map φ ≫ A.str

variable {S} {I : Type} (E : I → S.FlatEquation)

def equationSignature : Signature n where
  Arity := I
  arity i := (E i).tgt
  isFinitelyPresentable i := (E i).isFinitelyPresentable_tgt
  ops i := (E i).src

def equationMap (v : ∀ i, (E i).src ⟶ S.polynomialFunctor.obj (E i).tgt) :
    (equationSignature E).polynomialFunctor ⟶ S.polynomialFunctor where
  app X :=
    { app j := TypeCat.ofHom fun c => (S.polynomialFunctor.map c.2.1).app j ((v c.1).app j c.2.2)
      naturality j j' g := by
        ext ⟨i, φ, x⟩
        exact (congrArg (fun y => (S.polynomialFunctor.map φ).app j' y)
          (NatTrans.naturality_apply (v i) g x)).trans
          (NatTrans.naturality_apply (S.polynomialFunctor.map φ) g _) }
  naturality X Y h := by
    ext j ⟨i, φ, x⟩
    change (S.polynomialFunctor.map (φ ≫ h)).app j _ = _
    rw [Functor.map_comp, NatTrans.comp_app]
    rfl

def equationLhs : (equationSignature E).polynomialFunctor ⟶ S.polynomialFunctor :=
  equationMap E fun i => (E i).lhs

def equationRhs : (equationSignature E).polynomialFunctor ⟶ S.polynomialFunctor :=
  equationMap E fun i => (E i).rhs

def IsPresentedBy {T : GlobularSet n ⥤ GlobularSet n} (π : S.polynomialFunctor ⟶ T) : Prop :=
  ∃ w : equationLhs E ≫ π = equationRhs E ≫ π, Nonempty (IsColimit (Cofork.ofπ π w))

noncomputable abbrev presentedFunctor : GlobularSet n ⥤ GlobularSet n :=
  coequalizer (equationLhs E) (equationRhs E)

end Signature

end GlobularSet

end CategoryTheory
