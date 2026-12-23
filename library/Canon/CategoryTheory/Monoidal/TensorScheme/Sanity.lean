import Canon.CategoryTheory.Monoidal.TensorScheme
import Canon.CategoryTheory.Monoidal.Graphical.Signature
import Mathlib.Data.Fintype.EquivFin

namespace CategoryTheory.TensorScheme.Tests

open FreeMonoidalCategory

universe u

/-- The object variables `A`, `B` of the worked example. -/
inductive ExObj
  | A
  | B

/-- The morphism variables `f`, `g`, `h` of the worked example. -/
inductive ExHom
  | f
  | g
  | h

/-- The worked example: object variables `A`, `B` and morphism variables `f : I → A ⊗ B`,
`g : A ⊗ B → I`, `h : I → I`. -/
def exampleScheme : TensorScheme.{0} where
  Obj := ExObj
  Hom := ExHom
  dom
    | .f => unit
    | .g => (of ExObj.A).tensor (of ExObj.B)
    | .h => unit
  cod
    | .f => (of ExObj.A).tensor (of ExObj.B)
    | .g => unit
    | .h => unit

/-- In the example, `f` goes from the unit to `A ⊗ B` and `g` back: the domain of `g` is the
codomain of `f`, and the two ends of `f` are different terms. -/
theorem exampleScheme_f_g :
    exampleScheme.dom ExHom.f = unit ∧
      exampleScheme.cod ExHom.f = (of ExObj.A).tensor (of ExObj.B) ∧
      exampleScheme.dom ExHom.g = exampleScheme.cod ExHom.f ∧
      exampleScheme.cod ExHom.g = exampleScheme.dom ExHom.f ∧
      exampleScheme.dom ExHom.f ≠ exampleScheme.cod ExHom.f :=
  ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩

/-- In the example, `h` has the unit as domain and as codomain. -/
theorem exampleScheme_h :
    exampleScheme.dom ExHom.h = unit ∧ exampleScheme.cod ExHom.h = unit :=
  ⟨rfl, rfl⟩

/-- No associativity law on object terms: `(A ⊗ B) ⊗ (I ⊗ A)` and `A ⊗ (B ⊗ (I ⊗ A))` are
different terms. -/
theorem tensor_bracketings_ne :
    ((of ExObj.A).tensor (of ExObj.B)).tensor ((unit : FreeMonoidalCategory ExObj).tensor
        (of ExObj.A)) ≠
      (of ExObj.A).tensor ((of ExObj.B).tensor ((unit : FreeMonoidalCategory ExObj).tensor
        (of ExObj.A))) := by
  intro h
  injection h with h1 h2
  cases h1

/-- No unit law on object terms: `I ⊗ A` is not `A`. -/
theorem unit_tensor_ne : (unit : FreeMonoidalCategory ExObj).tensor (of ExObj.A) ≠ of ExObj.A :=
  fun h => by cases h

/-- A morphism variable `h : I → I` needs no object variable: there is a tensor scheme with no
object variables and a morphism variable. A definition whose domains or codomains are single
object variables, not terms, has none. -/
theorem exists_scheme_without_objects :
    ∃ S : TensorScheme.{0}, IsEmpty S.Obj ∧ Nonempty S.Hom :=
  ⟨⟨PEmpty, PUnit, fun _ => unit, fun _ => unit⟩, inferInstanceAs (IsEmpty PEmpty), ⟨PUnit.unit⟩⟩

/-- The number of tensor signs in an object term. -/
def tensorCount {C : Type u} : FreeMonoidalCategory C → ℕ
  | .of _ => 0
  | .unit => 0
  | .tensor X Y => tensorCount X + tensorCount Y + 1

/-- The term `(⋯((I ⊗ I) ⊗ I)⋯) ⊗ I` with `n` tensor signs. -/
def unitPower (C : Type u) : ℕ → FreeMonoidalCategory C
  | 0 => unit
  | n + 1 => (unitPower C n).tensor unit

theorem tensorCount_unitPower (C : Type u) (n : ℕ) : tensorCount (unitPower C n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show tensorCount (unitPower C n) + 0 + 1 = n + 1
    rw [ih]

theorem unitPower_injective (C : Type u) : Function.Injective (unitPower C) := fun m n h => by
  rw [← tensorCount_unitPower C m, ← tensorCount_unitPower C n, h]

/-- Even with no object variable there are infinitely many object terms, `I`, `I ⊗ I`,
`(I ⊗ I) ⊗ I`, and so on: a tensor scheme with no object variables can have infinitely many
morphism variables with pairwise different domains. With domains read as words (the free monoid,
where `I` is the empty word and `⊗` is strictly associative) this fails. -/
theorem exists_scheme_injective_dom :
    ∃ S : TensorScheme.{0}, IsEmpty S.Obj ∧ Infinite S.Hom ∧ Function.Injective S.dom :=
  ⟨⟨PEmpty, ℕ, unitPower PEmpty, fun _ => unit⟩, inferInstanceAs (IsEmpty PEmpty),
    inferInstanceAs (Infinite ℕ), unitPower_injective PEmpty⟩

/-- There are infinitely many tensor schemes with no object variable and one morphism variable
`h : I^{⊗ n} → I`, one for each of the object terms `I`, `I ⊗ I`, `(I ⊗ I) ⊗ I`, and so on. With
domains read as words in the object variables (where `I` is the empty word and `⊗` is strictly
associative) there is exactly one. -/
theorem infinite_schemes_without_objects :
    Infinite {S : TensorScheme.{0} // S.Obj = PEmpty ∧ S.Hom = PUnit} := by
  refine Infinite.of_injective (fun n : ℕ => (⟨⟨PEmpty, PUnit, fun _ => unitPower PEmpty n,
    fun _ => unit⟩, rfl, rfl⟩ : {S : TensorScheme.{0} // S.Obj = PEmpty ∧ S.Hom = PUnit}))
    fun m n h => ?_
  have h1 := congrArg Subtype.val h
  simp only [TensorScheme.mk.injEq, heq_eq_eq, true_and, and_true] at h1
  exact unitPower_injective PEmpty (congrFun h1 PUnit.unit)

/-- A tensor scheme is exactly its four pieces of data, with no law. -/
def equivSigma : TensorScheme.{u} ≃
    Σ (O : Type u) (H : Type u), (H → FreeMonoidalCategory O) × (H → FreeMonoidalCategory O) where
  toFun S := ⟨S.Obj, S.Hom, S.dom, S.cod⟩
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The link with the library's `MonoidalSignature`: the same data. -/
def equivMonoidalSignature : TensorScheme.{u} ≃ MonoidalSignature.{u} where
  toFun S := ⟨S.Obj, S.Hom, S.dom, S.cod⟩
  invFun S := ⟨S.Obj, S.Hom, S.dom, S.cod⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Under the link, the worked example keeps its variables, domains and codomains. -/
theorem equivMonoidalSignature_exampleScheme :
    (equivMonoidalSignature exampleScheme).dom ExHom.g = (of ExObj.A).tensor (of ExObj.B) ∧
      (equivMonoidalSignature exampleScheme).cod ExHom.g = unit :=
  ⟨rfl, rfl⟩

end CategoryTheory.TensorScheme.Tests
