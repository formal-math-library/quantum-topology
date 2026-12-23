import Canon.AlgebraicTopology.Quasicategory.Cosmos.KanExtension
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

open CategoryTheory Bicategory

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Cosmos.KanExtension

/-- The homotopy 2-category of discrete ∞-categories (sets). -/
abbrev Dis := LocallyDiscrete (Type)

/-- The 1-cell of `Dis` given by a function. -/
def fc {X Y : Type} (f : X → Y) : (⟨X⟩ : Dis) ⟶ ⟨Y⟩ := Discrete.mk (TypeCat.ofHom f)

theorem comp_as_apply {a b c : Dis} (u : a ⟶ b) (v : b ⟶ c) (x : a.as) :
    (u ≫ v).as x = v.as (u.as x) := rfl

theorem ext_as {a b : Dis} {u v : a ⟶ b} (h : ∀ x, u.as x = v.as x) : u = v :=
  Discrete.ext (TypeCat.Hom.ext (by ext x; exact h x))

section Comma

variable {X Y Z : Type} (f : X → Z) (g : Y → Z)

/-- The pullback of `f` and `g`: the comma ∞-category of discrete ∞-categories. -/
def Pb : Type := {p : X × Y // f p.1 = g p.2}

/-- The first leg of the comma square. -/
def pr₁ : (⟨Pb f g⟩ : Dis) ⟶ ⟨X⟩ := fc fun p ↦ p.1.1

/-- The second leg of the comma square. -/
def pr₂ : (⟨Pb f g⟩ : Dis) ⟶ ⟨Y⟩ := fc fun p ↦ p.1.2

theorem pb_comm : pr₁ f g ≫ fc f = pr₂ f g ≫ fc g :=
  ext_as fun p ↦ p.2

/-- The comma square of `f` and `g` in `Dis`. -/
def pbSq : pr₁ f g ≫ fc f ⟶ pr₂ f g ≫ fc g := eqToHom (pb_comm f g)

/-- The pullback square of sets is a comma square in the homotopy 2-category of discrete
∞-categories. -/
theorem isWeakCommaSquare_pb : IsWeakCommaSquare (pbSq f g) where
  lift e s s' ψ := by
    have hψ := LocallyDiscrete.eq_of_hom ψ
    let u : e ⟶ ⟨Pb f g⟩ := Discrete.mk (TypeCat.ofHom fun x ↦ ⟨(s.as x, s'.as x),
      congrArg (fun w : e ⟶ ⟨Z⟩ ↦ w.as x) hψ⟩)
    exact ⟨u, eqToIso (ext_as fun _ ↦ rfl), eqToIso (ext_as fun _ ↦ rfl), Subsingleton.elim _ _⟩
  lift₂ e u u' τ τ' _ := by
    have h₁ := LocallyDiscrete.eq_of_hom τ
    have h₂ := LocallyDiscrete.eq_of_hom τ'
    refine ⟨eqToHom (ext_as fun x ↦ Subtype.ext (Prod.ext ?_ ?_)), Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩
    · exact congrArg (fun w : e ⟶ ⟨X⟩ ↦ w.as x) h₁
    · exact congrArg (fun w : e ⟶ ⟨Y⟩ ↦ w.as x) h₂
  conservative _ _ _ θ _ _ :=
    ⟨⟨eqToHom (LocallyDiscrete.eq_of_hom θ).symm, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- The comma square of the parity map `ℕ → ℕ` with itself (its apex is the set of pairs of
natural numbers of equal parity) is a weak comma square. -/
theorem isWeakCommaSquare_parity :
    IsWeakCommaSquare (pbSq (fun n : ℕ ↦ n % 2) (fun n : ℕ ↦ n % 2)) :=
  isWeakCommaSquare_pb _ _

end Comma

end HT.Witnesses.AlgebraicTopology.Quasicategory.Cosmos.KanExtension
