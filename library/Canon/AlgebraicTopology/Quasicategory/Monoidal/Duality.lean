import Canon.AlgebraicTopology.Quasicategory.Monoidal.ModuleCategory
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Mod

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {A M : SSet.{u}}

/-- The functor `- ⊗ m₀ : A ⟶ M`, `a ↦ act(a, m₀)`, of an action `act : A × M ⟶ M`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.6.1-3.6.2.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.6.1.
Catalogue: ht-def-internal-hom. -/
def actRight (act : A ⊗ M ⟶ M) (m₀ : M _⦋0⦌) : A ⟶ M :=
  lift (𝟙 A) (const m₀) ≫ act

/-- `h` with `ev : h ⊗ m₀ → m₁` *represents `a ↦ Maps_M(a ⊗ m₀, m₁)` on the test objects `P`*:
for every `K` and every diagram `E : K → A` of objects satisfying `P`, composing with `ev` is a
bijection `[E, Δ_K h] ≅ [E ⊗ m₀, Δ_K m₁]` in `h(A^K)`, `h(M^K)`. For `C ∈ DGCat^non-cocmpl`,
which is only a `Vect^{f.d.}`-module, GR's `Maps_{k,C}(c₀, c₁)` is this predicate with `A = Vect`
acting on `Ind(C)` (the ind-extension of the `Vect^{f.d.}`-action), `m₀, m₁` the images of
`c₀, c₁`, and `P = Vect^{f.d.}`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §10.3.7.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §10.3.7, unnumbered.
Catalogue: ht-def-enriched-hom-object. -/
def IsInnerHomOn (act : A ⊗ M ⟶ M) (P : A _⦋0⦌ → Prop) (m₀ m₁ : M _⦋0⦌) (h : A _⦋0⦌)
    (ev : Edge ((actRight act m₀).app _ h) m₁) : Prop :=
  ∀ K : SSet.{u},
    ∃ hK : (hoFunctor.map ((ihom K).map (actRight act m₀))).toFunctor.obj
        (hoObj ((curry (snd K A)).app _ h)) =
        hoObj ((curry (snd K M)).app _ ((actRight act m₀).app _ h)),
      ∀ E : ((ihom K).obj A) _⦋0⦌, (∀ k : K _⦋0⦌, P ((homOfVertex E).app _ k)) →
        Function.Bijective fun f : hoObj E ⟶ hoObj ((curry (snd K A)).app _ h) =>
          (hoFunctor.map ((ihom K).map (actRight act m₀))).toFunctor.map f ≫ eqToHom hK ≫
            Truncated.HomotopyCategory.homMk (ev.map (curry (snd K M))).toTruncated

/-- `(h, ev)` is the *relative inner Hom* `Hom_A(m₀, m₁)`: it represents `a ↦ Maps_M(a ⊗ m₀, m₁)`
on all of `A`. For `A` acting on itself it is the usual inner Hom `Hom_A(a₀, a₁)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.6.1-3.6.2.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.6.1.
Catalogue: ht-def-internal-hom. -/
def IsRelativeInnerHom (act : A ⊗ M ⟶ M) (m₀ m₁ : M _⦋0⦌) (h : A _⦋0⦌)
    (ev : Edge ((actRight act m₀).app _ h) m₁) : Prop :=
  IsInnerHomOn act (fun _ => True) m₀ m₁ h ev

/-- The inner Hom object `Hom_A(m₀, m₁) ∈ A` of an action, when it exists: the object, its
evaluation `Hom_A(m₀, m₁) ⊗ m₀ → m₁`, and universality. GR's `Funct_A(M, N)` is this object for
`1-Cat^{St,cocmpl}_cont` acting on `A-mod^{St,cocmpl}_cont`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §8.2.1, unnumbered.
Catalogue: ht-con-internal-hom-inner-hom-object. -/
structure RelativeInnerHom (act : A ⊗ M ⟶ M) (m₀ m₁ : M _⦋0⦌) where
  /-- `Hom_A(m₀, m₁) ∈ A`. -/
  obj : A _⦋0⦌
  /-- The evaluation `Hom_A(m₀, m₁) ⊗ m₀ → m₁`. -/
  ev : Edge ((actRight act m₀).app _ obj) m₁
  /-- Universality of `(obj, ev)`. -/
  isRelativeInnerHom : IsRelativeInnerHom act m₀ m₁ obj ev

end SSet

namespace CategoryTheory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- `a` is *right-dualizable* (GR): some `a^{∨,R}` has a unit `1 → a^{∨,R} ⊗ a` and a co-unit
`a ⊗ a^{∨,R} → 1` satisfying both zigzag identities, i.e. `ExactPairing a^{∨,R} a`; in Mathlib's
names, `a` has a *left* dual `ᘁa = a^{∨,R}`. For an ∞-category, read in `A^ordn`. Lurie names
the sides the other way: this is Lurie's *left* dualizable, and Lurie's right dualizable is
`IsLeftDualizable`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.1.1.
See more: Lurie, Higher Algebra, Definition 4.6.1.7 (Lurie's left dualizable).
Catalogue: ht-def-dualizable-object-2. -/
def IsRightDualizable (a : C) : Prop := Nonempty (HasLeftDual a)

/-- `a` is *left-dualizable* (GR): some `a^{∨,L}` with `ExactPairing a a^{∨,L}` (unit
`1 → a ⊗ a^{∨,L}`, co-unit `a^{∨,L} ⊗ a → 1`); in Mathlib's names, `a` has a right dual `aᘁ`.
This is Lurie's *right* dualizable (`c : 1 → X ⊗ X∨`, `e : X∨ ⊗ X → 1`), with `X∨ = Xᘁ`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.1.1.
See more: Lurie, Higher Algebra, Definition 4.6.1.7 (Lurie's right dualizable).
See more: Lurie, Higher Algebra, p. 450, prose (Chapter 4 introduction)
(Lurie's right dualizable; Lurie's right dual is Mathlib's Xᘁ).
Catalogue: ht-def-dualizable-object-2. -/
def IsLeftDualizable (a : C) : Prop := Nonempty (HasRightDual a)

/-- The *right `A`-action on the left dual* `a^{∨,L} = aᘁ` of a left `A`-module `a`:
`a^{∨,L} ⊗ A → a^{∨,L} ⊗ A ⊗ a ⊗ a^{∨,L} → a^{∨,L} ⊗ a ⊗ a^{∨,L} → a^{∨,L}`, by the unit, the
action `A ⊗ a → a`, and the co-unit (in `A^ordn` for an ∞-category).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.1.7, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.1.7.
Catalogue: ht-con-right-a-module-structure-on-the-left-dual-of-an-a-module. -/
def dualRightAct (a : C) [HasRightDual a] (A : C) [MonObj A] [ModObj A a] : aᘁ ⊗ A ⟶ aᘁ :=
  (ρ_ _).inv ≫ _ ◁ η_ a aᘁ ≫ (α_ _ _ _).inv ≫
    ((α_ aᘁ A a).hom ≫ aᘁ ◁ (ModObj.smul (M := A) (X := a) : A ⊗ a ⟶ a) ≫ ε_ a aᘁ) ▷ aᘁ ≫
      (λ_ aᘁ).hom

/-- The *right `A`-action on an inner Hom object* `F = Hom_A(a, a')` of a left `A`-module `a`:
given `ev : F ⊗ a → a'` universal (`g ↦ (g ⊗ a) ≫ ev` is a bijection `(Z ⟶ F) ≃ (Z ⊗ a ⟶ a')`
for every `Z`), the action `F ⊗ A → F` is the map corresponding to
`(F ⊗ A) ⊗ a ≅ F ⊗ (A ⊗ a) → F ⊗ a → a'`, by the action `A ⊗ a → a` and `ev` (in `A^ordn` for
an ∞-category).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.1.7, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.1.7.
Catalogue: ht-con-right-a-module-structure-on-the-left-dual-of-an-a-module. -/
def innerHomRightAct {a a' F : C} (A : C) [MonObj A] [ModObj A a] (ev : F ⊗ a ⟶ a')
    (hev : ∀ Z : C, Function.Bijective fun g : Z ⟶ F => g ▷ a ≫ ev) : F ⊗ A ⟶ F :=
  (Equiv.ofBijective _ (hev (F ⊗ A))).symm
    ((α_ F A a).hom ≫ F ◁ (ModObj.smul (M := A) (X := a) : A ⊗ a ⟶ a) ≫ ev)

end CategoryTheory

namespace SSet

/-- `A^{right-dualizable}`: the full sub-∞-category of `X` spanned by the objects right-dualizable
in `hX` (monoidal structure on `hX` given).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.1.4, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.1.4.
Catalogue: ht-def-subcategory-of-dualizable-objects-dual-of-a-morphism. -/
def rightDualizableObjects (X : SSet.{u}) [MonoidalCategory (hoFunctor.obj X)] : X.Subcomplex :=
  fullSubcomplex X fun x => IsRightDualizable (hoObj x)

/-- `A^{left-dualizable}`: the full sub-∞-category of `X` spanned by the objects left-dualizable
in `hX` (monoidal structure on `hX` given).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.1.4, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.1.4.
Catalogue: ht-def-subcategory-of-dualizable-objects-dual-of-a-morphism. -/
def leftDualizableObjects (X : SSet.{u}) [MonoidalCategory (hoFunctor.obj X)] : X.Subcomplex :=
  fullSubcomplex X fun x => IsLeftDualizable (hoObj x)

end SSet
