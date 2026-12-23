/-
Strong transformations between the pseudofunctors induced by functors of ordinary categories.
-/
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Strong transformations between locally discrete bicategories

A functor `F : C ⥤ D` induces a pseudofunctor `F.toPseudofunctor` between the locally discrete
bicategories of `C` and `D`.  A strong transformation between two such pseudofunctors is the
same thing as a natural transformation of the functors:

* `CategoryTheory.NatTrans.toStrongTrans`, `CategoryTheory.Pseudofunctor.StrongTrans.toNatTrans`:
  the two passages, inverse to each other
  (`CategoryTheory.Pseudofunctor.StrongTrans.toNatTrans_bijective`);
* `CategoryTheory.nonempty_strongTrans_const_iff`: between the constant functors from a point to
  the ordered set `ℕ` at `m` and at `n` there is a strong transformation exactly if `m ≤ n`.
-/

namespace CategoryTheory

open Bicategory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}

/-- A natural transformation of functors, as a strong transformation of the pseudofunctors that
the functors induce between the locally discrete bicategories. -/
def NatTrans.toStrongTrans (α : F ⟶ G) :
    Pseudofunctor.StrongTrans F.toPseudofunctor G.toPseudofunctor where
  app a := (α.app a.as).toLoc
  naturality {a b} f := eqToIso (by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain ⟨f⟩ := f
    show (F.map f).toLoc ≫ (α.app b).toLoc = (α.app a).toLoc ≫ (G.map f).toLoc
    rw [← Quiver.Hom.comp_toLoc, ← Quiver.Hom.comp_toLoc, α.naturality])
  naturality_naturality η := Subsingleton.elim _ _
  naturality_id a := Subsingleton.elim _ _
  naturality_comp f g := Subsingleton.elim _ _

/-- A strong transformation between the pseudofunctors induced by two functors, as a natural
transformation of the functors. -/
def Pseudofunctor.StrongTrans.toNatTrans
    (σ : Pseudofunctor.StrongTrans F.toPseudofunctor G.toPseudofunctor) : F ⟶ G where
  app c := (σ.app ⟨c⟩).as
  naturality c d f := by
    have h : (F.map f).toLoc ≫ σ.app ⟨d⟩ = σ.app ⟨c⟩ ≫ (G.map f).toLoc :=
      LocallyDiscrete.eq_of_hom (σ.naturality f.toLoc).hom
    exact congrArg Discrete.as h

/-- The component at `a` of the strong transformation `NatTrans.toStrongTrans α` is the component
`α.app a.as`, as a 1-cell of the locally discrete bicategory. -/
@[simp]
theorem NatTrans.toStrongTrans_app (α : F ⟶ G) (a : LocallyDiscrete C) :
    (NatTrans.toStrongTrans α).app a = (α.app a.as).toLoc := rfl

/-- The component at `c` of the natural transformation `σ.toNatTrans` is the morphism that underlies
the component `σ.app ⟨c⟩`. -/
@[simp]
theorem Pseudofunctor.StrongTrans.toNatTrans_app
    (σ : Pseudofunctor.StrongTrans F.toPseudofunctor G.toPseudofunctor) (c : C) :
    σ.toNatTrans.app c = (σ.app ⟨c⟩).as := rfl

/-- A natural transformation is recovered from its strong transformation. -/
theorem NatTrans.toNatTrans_toStrongTrans (α : F ⟶ G) :
    (NatTrans.toStrongTrans α).toNatTrans = α := rfl

/-- A strong transformation between pseudofunctors into a locally discrete bicategory is
determined by its components. -/
theorem Pseudofunctor.StrongTrans.ext_of_app
    {σ τ : Pseudofunctor.StrongTrans F.toPseudofunctor G.toPseudofunctor}
    (h : ∀ a, σ.app a = τ.app a) : σ = τ := by
  obtain ⟨app, nat, h1, h2, h3⟩ := σ
  obtain ⟨app', nat', h1', h2', h3'⟩ := τ
  obtain rfl : app = app' := funext h
  have : @nat = @nat' := by
    funext a b f
    exact Iso.ext (Subsingleton.elim _ _)
  subst this
  rfl

/-- Strong transformations between the pseudofunctors induced by two functors correspond
bijectively to natural transformations of the functors. -/
theorem Pseudofunctor.StrongTrans.toNatTrans_bijective :
    Function.Bijective
      (Pseudofunctor.StrongTrans.toNatTrans (F := F) (G := G)) := by
  refine ⟨fun σ τ h => Pseudofunctor.StrongTrans.ext_of_app fun a => ?_,
    fun α => ⟨NatTrans.toStrongTrans α, rfl⟩⟩
  obtain ⟨a⟩ := a
  have := congrArg (fun α : F ⟶ G => α.app a) h
  exact Discrete.ext this

/-- Between the constant functors from a point to the ordered set `ℕ` at `m` and at `n` there is
a strong transformation of the induced pseudofunctors exactly if `m ≤ n`. -/
theorem nonempty_strongTrans_const_iff (m n : ℕ) :
    Nonempty (Pseudofunctor.StrongTrans
      ((Functor.const (Discrete PUnit.{1})).obj m).toPseudofunctor
      ((Functor.const (Discrete PUnit.{1})).obj n).toPseudofunctor) ↔ m ≤ n := by
  constructor
  · rintro ⟨σ⟩
    exact leOfHom (σ.toNatTrans.app ⟨PUnit.unit⟩)
  · intro h
    exact ⟨NatTrans.toStrongTrans { app := fun _ => homOfLE h }⟩

end CategoryTheory
