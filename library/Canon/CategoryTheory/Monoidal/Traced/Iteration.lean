import Canon.CategoryTheory.Monoidal.Basic
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Preadditive.OfBiproducts

namespace CategoryTheory

open Limits MonoidalCategory

universe v u

variable (C : Type u) [Category.{v} C]

/-- A *cartesian center* of a braided (in the source: symmetric) monoidal category: copy maps
`Δ_A : A ⟶ A ⊗ A` and erase maps `✸_A : A ⟶ 𝟙_` making every object a commutative comonoid,
compatible with `⊗` and `𝟙_`, and not required to be natural. The right counit law follows
from the left one and commutativity and is not a field.

See more: Selinger, A survey of graphical languages for monoidal categories, §6.6, unnumbered.
Catalogue: qt-def-cartesian-center. -/
structure CartesianCenter [MonoidalCategory C] [BraidedCategory C] where
  /-- The copy map `Δ_A`. -/
  copy : ∀ A : C, A ⟶ A ⊗ A
  /-- The erase map `✸_A`. -/
  erase : ∀ A : C, A ⟶ 𝟙_ C
  counit : ∀ A : C, copy A ≫ erase A ▷ A = (λ_ A).inv
  coassoc : ∀ A : C, copy A ≫ A ◁ copy A = copy A ≫ copy A ▷ A ≫ (α_ A A A).hom
  comm : ∀ A : C, copy A ≫ (β_ A A).hom = copy A
  copy_tensor : ∀ A B : C, copy (A ⊗ B) = (copy A ⊗ₘ copy B) ≫ tensorμ A A B B
  erase_tensor : ∀ A B : C, erase (A ⊗ B) = (erase A ⊗ₘ erase B) ≫ (λ_ (𝟙_ C)).hom
  copy_unit : copy (𝟙_ C) = (λ_ (𝟙_ C)).inv
  erase_unit : erase (𝟙_ C) = 𝟙 (𝟙_ C)

/-- A *co-cartesian center*: merge maps `∇_A : A ⊗ A ⟶ A` and initial maps `✷_A : 𝟙_ ⟶ A`
making every object a commutative monoid, compatibly with `⊗` and `𝟙_`, not necessarily
natural; i.e. a cartesian center of `Cᵒᵖ` (`∇_A` is `(R.copy (op A)).unop`).

See more: Selinger, A survey of graphical languages for monoidal categories, §6.6, unnumbered.
Catalogue: qt-def-co-cartesian-center. -/
abbrev CocartesianCenter [MonoidalCategory C] [BraidedCategory C] :=
  CartesianCenter Cᵒᵖ

/-- A *traced coproduct category* structure: a trace `Tr^U : (A ⨿ U ⟶ B ⨿ U) → (A ⟶ B)` for
the symmetric monoidal structure given by the chosen binary coproducts and initial object,
satisfying tightening, sliding, superposing, both vanishing laws and yanking.

See more: Selinger, A survey of graphical languages for monoidal categories, §6.4, unnumbered.
Catalogue: qt-def-traced-cartesian-co-cartesian-category. -/
structure CoproductTrace [HasFiniteCoproducts C] where
  /-- The trace `Tr^U_{A,B}`. -/
  trace : ∀ {A B U : C}, (A ⨿ U ⟶ B ⨿ U) → (A ⟶ B)
  naturality : ∀ {A A' B B' U : C} (f : A' ⟶ A) (g : A ⨿ U ⟶ B ⨿ U) (h : B ⟶ B'),
    trace (coprod.map f (𝟙 U) ≫ g ≫ coprod.map h (𝟙 U)) = f ≫ trace g ≫ h
  dinaturality : ∀ {A B U V : C} (f : A ⨿ U ⟶ B ⨿ V) (g : V ⟶ U),
    trace (f ≫ coprod.map (𝟙 B) g) = trace (coprod.map (𝟙 A) g ≫ f)
  superposing : ∀ {A B U : C} (D : C) (f : A ⨿ U ⟶ B ⨿ U),
    trace ((coprod.associator D A U).hom ≫ coprod.map (𝟙 D) f ≫ (coprod.associator D B U).inv) =
      coprod.map (𝟙 D) (trace f)
  vanishing_unit : ∀ {A B : C} (f : A ⨿ ⊥_ C ⟶ B ⨿ ⊥_ C),
    trace f = (coprod.rightUnitor A).inv ≫ f ≫ (coprod.rightUnitor B).hom
  vanishing_tensor : ∀ {A B U V : C} (f : A ⨿ (U ⨿ V) ⟶ B ⨿ (U ⨿ V)),
    trace f = trace (trace ((coprod.associator A U V).hom ≫ f ≫ (coprod.associator B U V).inv))
  yanking : ∀ U : C, trace (coprod.braiding U U).hom = 𝟙 U

/-- A *traced product category* structure: a trace `Tr^U : (A ⨯ U ⟶ B ⨯ U) → (A ⟶ B)` for the
symmetric monoidal structure given by the chosen binary products and terminal object.

See more: Selinger, A survey of graphical languages for monoidal categories, §6.4, unnumbered.
Catalogue: qt-def-traced-cartesian-co-cartesian-category. -/
structure ProductTrace [HasFiniteProducts C] where
  /-- The trace `Tr^U_{A,B}`. -/
  trace : ∀ {A B U : C}, (A ⨯ U ⟶ B ⨯ U) → (A ⟶ B)
  naturality : ∀ {A A' B B' U : C} (f : A' ⟶ A) (g : A ⨯ U ⟶ B ⨯ U) (h : B ⟶ B'),
    trace (prod.map f (𝟙 U) ≫ g ≫ prod.map h (𝟙 U)) = f ≫ trace g ≫ h
  dinaturality : ∀ {A B U V : C} (f : A ⨯ U ⟶ B ⨯ V) (g : V ⟶ U),
    trace (f ≫ prod.map (𝟙 B) g) = trace (prod.map (𝟙 A) g ≫ f)
  superposing : ∀ {A B U : C} (D : C) (f : A ⨯ U ⟶ B ⨯ U),
    trace ((prod.associator D A U).hom ≫ prod.map (𝟙 D) f ≫ (prod.associator D B U).inv) =
      prod.map (𝟙 D) (trace f)
  vanishing_unit : ∀ {A B : C} (f : A ⨯ ⊤_ C ⟶ B ⨯ ⊤_ C),
    trace f = (Limits.prod.rightUnitor A).inv ≫ f ≫ (Limits.prod.rightUnitor B).hom
  vanishing_tensor : ∀ {A B U V : C} (f : A ⨯ (U ⨯ V) ⟶ B ⨯ (U ⨯ V)),
    trace f = trace (trace ((prod.associator A U V).hom ≫ f ≫ (prod.associator B U V).inv))
  yanking : ∀ U : C, trace (prod.braiding U U).hom = 𝟙 U

/-- An *iteration operator* on a category with finite coproducts: `iter : (X ⟶ A ⨿ X) → (X ⟶ A)`,
natural in `A`, dinatural in `X`, with the iteration law `iter f = [id_A, iter f] ∘ f` and the
diagonal law `iter (iter f) = iter ((id_A + [id_X, id_X]) ∘ f)` for `f : X ⟶ (A ⨿ X) ⨿ X`.

See more: Selinger, A survey of graphical languages for monoidal categories, Proposition 6.8.
Catalogue: qt-def-iteration-operator. -/
structure IterationOperator [HasFiniteCoproducts C] where
  /-- The iterate `iter f` (a `while` loop running `f` until it exits into `A`). -/
  iter : ∀ {A X : C}, (X ⟶ A ⨿ X) → (X ⟶ A)
  naturality : ∀ {A A' X : C} (f : X ⟶ A ⨿ X) (h : A ⟶ A'),
    iter (f ≫ coprod.map h (𝟙 X)) = iter f ≫ h
  dinaturality : ∀ {A X Y : C} (f : X ⟶ A ⨿ Y) (g : Y ⟶ X),
    iter (f ≫ coprod.map (𝟙 A) g) = f ≫ coprod.desc (𝟙 A) (iter (g ≫ f))
  iteration : ∀ {A X : C} (f : X ⟶ A ⨿ X), iter f = f ≫ coprod.desc (𝟙 A) (iter f)
  diagonal : ∀ {A X : C} (f : X ⟶ (A ⨿ X) ⨿ X),
    iter (iter f) = iter (f ≫ (coprod.associator A X X).hom ≫ coprod.map (𝟙 A) (codiag X))

/-- A *fixed point operator* on a category with finite products, dual to an iteration operator:
`fix : (A ⨯ X ⟶ X) → (A ⟶ X)`, natural in `A`, dinatural in `X`, with `fix f = f ∘ ⟨id, fix f⟩`
and `fix (fix f) = fix (f ∘ (id_A × Δ_X))` for `f : (A ⨯ X) ⨯ X ⟶ X`.

See more: Selinger, A survey of graphical languages for monoidal categories, Proposition 6.8.
Catalogue: qt-def-fixed-point-operator. -/
structure FixedPointOperator [HasFiniteProducts C] where
  /-- The fixed point `fix f`. -/
  fix : ∀ {A X : C}, (A ⨯ X ⟶ X) → (A ⟶ X)
  naturality : ∀ {A A' X : C} (f : A ⨯ X ⟶ X) (h : A' ⟶ A),
    fix (prod.map h (𝟙 X) ≫ f) = h ≫ fix f
  dinaturality : ∀ {A X Y : C} (f : A ⨯ Y ⟶ X) (g : X ⟶ Y),
    fix (prod.map (𝟙 A) g ≫ f) = prod.lift (𝟙 A) (fix (f ≫ g)) ≫ f
  fixedPoint : ∀ {A X : C} (f : A ⨯ X ⟶ X), fix f = prod.lift (𝟙 A) (fix f) ≫ f
  diagonal : ∀ {A X : C} (f : (A ⨯ X) ⨯ X ⟶ X),
    fix (fix f) = fix (prod.map (𝟙 A) (diag X) ≫ (prod.associator A X X).inv ≫ f)

/-- An *iteration theory* in Ésik's sense, for a category with finite coproducts: an iteration
operator satisfying the commutative identity: for `f : X ⟶ A ⨿ nX` and maps
`ρ₀, …, ρₙ₋₁ : Fin n → Fin n`, `iter [(id + ρᵢ) ∘ f]ᵢ = iter ((id + ∇) ∘ f) ∘ ∇ : nX ⟶ A`.

See more: Selinger, A survey of graphical languages for monoidal categories, §6.5, unnumbered.
Catalogue: qt-def-iteration-theory. -/
structure IterationTheory [HasFiniteCoproducts C] extends IterationOperator C where
  commutative : ∀ {A X : C} (n : ℕ) (ρ : Fin n → Fin n → Fin n)
    (f : X ⟶ A ⨿ ∐ fun _ : Fin n => X),
    iter (Sigma.desc fun i =>
        f ≫ coprod.map (𝟙 A) (Sigma.desc fun j => Sigma.ι (fun _ : Fin n => X) (ρ i j))) =
      Sigma.desc (fun _ => 𝟙 X) ≫ iter (f ≫ coprod.map (𝟙 A) (Sigma.desc fun _ => 𝟙 X))

/-- A *repetition operation* (Kleene star) on a category with binary biproducts:
`star : (A ⟶ A) → (A ⟶ A)` with `f* = id + f f*`, `(f + g)* = (f* g)* f*` and
`(f g)* f = f (g f)*`, where `f + g = ∇ ∘ (f ⊕ g) ∘ Δ` is `SemiadditiveOfBinaryBiproducts.leftAdd`.

See more: Selinger, A survey of graphical languages for monoidal categories, Proposition 6.11.
Catalogue: qt-def-repetition-operator-kleene-star. -/
structure RepetitionOperator [HasZeroMorphisms C] [HasBinaryBiproducts C] where
  /-- The repetition `f*`. -/
  star : ∀ {A : C}, (A ⟶ A) → (A ⟶ A)
  star_unfold : ∀ {A : C} (f : A ⟶ A),
    star f = SemiadditiveOfBinaryBiproducts.leftAdd A A (𝟙 A) (star f ≫ f)
  star_add : ∀ {A : C} (f g : A ⟶ A),
    star (SemiadditiveOfBinaryBiproducts.leftAdd A A f g) = star f ≫ star (g ≫ star f)
  star_dinat : ∀ {A B : C} (f : B ⟶ A) (g : A ⟶ B), f ≫ star (g ≫ f) = star (f ≫ g) ≫ f

end CategoryTheory
