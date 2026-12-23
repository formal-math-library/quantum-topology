import Canon.LambdaLattice.Basic
import Canon.TensorCat.Unitary
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The λ-lattice of an object of a module category

Let `C` be a unitary fusion category, `M` a unitary module category over `C` and `X` an object
of `M`. In the Morita context of `C` and of the category of module endofunctors of `M`, the
object `X` has a dual `X̄` with a standard solution of the conjugate equations, and the
endomorphism algebras of the alternating products `X ⊗ X̄ ⊗ X ⊗ ⋯` form a λ-lattice.

The Morita context is used here in the form of module functors: its two objects are the module
categories `C` and `M`, its 1-morphisms are the module functors between them and its
2-morphisms are the morphisms of module functors. The object `X` is the functor `c ↦ c ⊙ₗ X`
from `C` to `M`, a dual is a module functor `conj` from `M` to `C`, to be read as
`m ↦ m ⊗ X̄`, and the alternating product `X^(j)` is the value at the unit object of the
composite of `j` of these functors, an object of `C` for even `j` and of `M` for odd `j`.

## Main definitions

* `TensorCat.IsStandardSolution C X conj rbar r d`: the module functor `conj` with the two
  families `rbar` and `r` is a dual of `X` with a standard solution of the conjugate equations,
  of dimension `d`.
* `TensorCat.altObj C X conj j`: the alternating product `X^(j)`.
* `TensorCat.altTailEnd C X conj i n`: the endomorphisms `1 ⊗ f` of `X^(i + n)`, for `f` an
  endomorphism of the product of the last `n` factors.
* `LambdaLattice.IsAssociated L X conj rbar r`: the λ-lattice `L` is the λ-lattice associated
  with `C`, `M` and `X`, formed with the dual `conj` and the solution `rbar`, `r`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

section Side

variable (C M : Type u)

/-- The category in which an alternating product lives: `C` for `false` (an even number of
factors) and `M` for `true` (an odd number). -/
abbrev Side : Bool → Type u
  | false => C
  | true => M

/-- The category structure of `Side C M b`: that of `C` or of `M`. -/
instance Side.category [Category.{v} C] [Category.{v} M] : (b : Bool) → Category.{v} (Side C M b)
  | false => ‹Category.{v} C›
  | true => ‹Category.{v} M›

/-- The addition of morphisms of `Side C M b`: that of `C` or of `M`. -/
instance Side.preadditive [Category.{v} C] [Category.{v} M] [Preadditive C] [Preadditive M] :
    (b : Bool) → Preadditive (Side C M b)
  | false => ‹Preadditive C›
  | true => ‹Preadditive M›

/-- The complex linear structure of `Side C M b`: that of `C` or of `M`. -/
instance Side.linear [Category.{v} C] [Category.{v} M] [Preadditive C] [Preadditive M]
    [Linear ℂ C] [Linear ℂ M] : (b : Bool) → Linear ℂ (Side C M b)
  | false => ‹Linear ℂ C›
  | true => ‹Linear ℂ M›

/-- The dagger of `Side C M b`: that of `C` or of `M`. -/
instance Side.daggerCategory [Category.{v} C] [Category.{v} M] [Preadditive C] [Preadditive M]
    [Linear ℂ C] [Linear ℂ M] [DaggerCategory C] [DaggerCategory M] :
    (b : Bool) → DaggerCategory (Side C M b)
  | false => ‹DaggerCategory C›
  | true => ‹DaggerCategory M›

/-- The action of `C` on `Side C M b`: the tensor product of `C` or the action on `M`. -/
instance Side.action [Category.{v} C] [Category.{v} M] [MonoidalCategory C]
    [MonoidalLeftAction C M] : (b : Bool) → MonoidalLeftAction C (Side C M b)
  | false => selfLeftAction C
  | true => ‹MonoidalLeftAction C M›

end Side

/-- The side of the alternating product of `j` factors: `false` for even `j` and `true` for
odd `j`. -/
@[reducible]
def altSide : ℕ → Bool
  | 0 => false
  | 1 => true
  | j + 2 => altSide j

section Tower

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] {M : Type u} [Category.{v} M]
  [MonoidalLeftAction C M] (X : M) (conj : M ⥤ C) [conj.LeftLinear C]

/-- The factor in position `n + 1` of the alternating product, as a functor: tensoring with `X`
for even `n` and with `X̄` for odd `n`. -/
def altFactor : (n : ℕ) → Side C M (altSide n) ⥤ Side C M (altSide (n + 1))
  | 0 => actionRight C X
  | 1 => conj
  | n + 2 => altFactor n

/-- The module structure `F (c ⊙ y) ⟶ c ⊙ F y` of the factor `F` in position `n + 1`: the
associator of the action for `X`, and the module structure of `conj` for `X̄`. -/
def altFactorDelta : (n : ℕ) → (c : C) → (y : Side C M (altSide n)) →
    ((altFactor C X conj n).obj (c ⊙ₗ y) ⟶ c ⊙ₗ (altFactor C X conj n).obj y)
  | 0, c, y => (αₗ c y X).hom
  | 1, c, y => δₗ conj c y
  | n + 2, c, y => altFactorDelta n c y

/-- The alternating product of the `n` factors in positions `i + 1, …, i + n`, as a functor. -/
noncomputable def altTail (i n : ℕ) : Side C M (altSide i) ⥤ Side C M (altSide (i + n)) :=
  Nat.rec (motive := fun n => Side C M (altSide i) ⥤ Side C M (altSide (i + n))) (𝟭 _)
    (fun n T => T ⋙ altFactor C X conj (i + n)) n

/-- The module structure `T (c ⊙ y) ⟶ c ⊙ T y` of the alternating product `T` of the factors
in positions `i + 1, …, i + n`: the composite of the module structures of the factors. -/
noncomputable def altTailDelta (i n : ℕ) (c : C) (y : Side C M (altSide i)) :
    (altTail C X conj i n).obj (c ⊙ₗ y) ⟶ c ⊙ₗ (altTail C X conj i n).obj y :=
  Nat.rec (motive := fun n => ((altTail C X conj i n).obj (c ⊙ₗ y) ⟶
      c ⊙ₗ (altTail C X conj i n).obj y)) (𝟙 _)
    (fun n δ => (altFactor C X conj (i + n)).map δ ≫
      altFactorDelta C X conj (i + n) c ((altTail C X conj i n).obj y)) n

/-- The alternating product `X^(j) = X ⊗ X̄ ⊗ X ⊗ ⋯` with `j` factors. -/
noncomputable def altObj (j : ℕ) : Side C M (altSide j) :=
  Nat.rec (motive := fun j => Side C M (altSide j)) (𝟙_ C)
    (fun j y => (altFactor C X conj j).obj y) j

/-- The alternating product of `i + n` factors is that of the first `i` followed by that of
the last `n`. -/
noncomputable def altTailIso (i n : ℕ) :
    (altTail C X conj i n).obj (altObj C X conj i) ≅ altObj C X conj (i + n) :=
  Nat.rec (motive := fun n => ((altTail C X conj i n).obj (altObj C X conj i) ≅
      altObj C X conj (i + n))) (Iso.refl _)
    (fun n e => (altFactor C X conj (i + n)).mapIso e) n

/-- The endomorphisms `1 ⊗ f` of `X^(i + n) = X^(i) ⊗ (the last n factors)`, for `f` an
endomorphism of the alternating product of the last `n` factors: a natural transformation `η`
of that product which commutes with its module structure, evaluated at `X^(i)`. -/
def altTailEnd (i n : ℕ) : Set (End (altObj C X conj (i + n))) :=
  {g | ∃ η : altTail C X conj i n ⟶ altTail C X conj i n,
    (∀ (c : C) (y : Side C M (altSide i)), altTailDelta C X conj i n c y ≫ c ⊴ₗ η.app y =
      η.app (c ⊙ₗ y) ≫ altTailDelta C X conj i n c y) ∧
    g = (altTailIso C X conj i n).inv ≫ η.app (altObj C X conj i) ≫
      (altTailIso C X conj i n).hom}

variable {C X conj}

/-- The solution of the conjugate equations for the factors in positions `n + 1` and `n + 2`:
`R̄` for even `n` and `R` for odd `n`. -/
def altCup (rbar : 𝟭 C ⟶ actionRight C X ⋙ conj) (r : 𝟭 M ⟶ conj ⋙ actionRight C X) :
    (n : ℕ) → (𝟭 (Side C M (altSide n)) ⟶ altFactor C X conj n ⋙ altFactor C X conj (n + 1))
  | 0 => rbar
  | 1 => r
  | n + 2 => altCup rbar r n

end Tower

section Dagger

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction C M] [DaggerCategory M] (X : M) (conj : M ⥤ C) [conj.LeftLinear C]
  (rbar : 𝟭 C ⟶ actionRight C X ⋙ conj) (r : 𝟭 M ⟶ conj ⋙ actionRight C X)

/-- The module functor `conj : M ⥤ C`, read as `m ↦ m ⊗ X̄`, with the families
`rbar c : c ⟶ (c ⊗ X) ⊗ X̄` and `r m : m ⟶ (m ⊗ X̄) ⊗ X`, is a dual of `X` with a standard
solution of the conjugate equations, of dimension `d`:

* `conj` commutes with the daggers and its module structure is unitary;
* `rbar` and `r` are morphisms of module functors;
* the conjugate equations `(R̄† ⊗ 1) ∘ (1 ⊗ R) = 1` on `X` and `(R† ⊗ 1) ∘ (1 ⊗ R̄) = 1` on
  `X̄` hold;
* `R̄† ∘ R̄ = d`;
* the solution is balanced: for every endomorphism `f` of `X` the scalars
  `R̄† ∘ (f ⊗ 1) ∘ R̄` and `R† ∘ (1 ⊗ f) ∘ R` agree. -/
def IsStandardSolution (d : ℝ) : Prop :=
  (∀ (m m' : M) (f : m ⟶ m'), conj.map (dagger f) = dagger (conj.map f)) ∧
  (∀ (c : C) (m : M), dagger (μₗ conj c m) = δₗ conj c m) ∧
  (∀ c c' : C, rbar.app (c ⊗ c') =
    c ◁ rbar.app c' ≫ μₗ conj c (c' ⊙ₗ X) ≫ conj.map (αₗ c c' X).inv) ∧
  (∀ (c : C) (m : M), r.app (c ⊙ₗ m) =
    c ⊴ₗ r.app m ≫ (αₗ c (conj.obj m) X).inv ≫ μₗ conj c m ⊵ₗ X) ∧
  (∀ c : C, r.app (c ⊙ₗ X) ≫ dagger (rbar.app c) ⊵ₗ X = 𝟙 (c ⊙ₗ X)) ∧
  (∀ m : M, rbar.app (conj.obj m) ≫ conj.map (dagger (r.app m)) = 𝟙 (conj.obj m)) ∧
  (∀ c : C, rbar.app c ≫ dagger (rbar.app c) = (d : ℂ) • 𝟙 c) ∧
  ∀ f : X ⟶ X, ∃ t : ℂ,
    (∀ c : C, rbar.app c ≫ conj.map (c ⊴ₗ f) ≫ dagger (rbar.app c) = t • 𝟙 c) ∧
      ∀ m : M, r.app m ≫ conj.obj m ⊴ₗ f ≫ dagger (r.app m) = t • 𝟙 m

variable {C X conj}

/-- The partial trace over the last factor of the alternating product `X^(j + 1)`. -/
noncomputable def altPartialTrace (j : ℕ) (f : End (altObj C X conj (j + 1))) :
    End (altObj C X conj j) :=
  (altCup rbar r j).app (altObj C X conj j) ≫ (altFactor C X conj (j + 1)).map f ≫
    dagger ((altCup rbar r j).app (altObj C X conj j))

/-- The categorical trace of an endomorphism of the alternating product `X^(j)`, as an
endomorphism of the unit object: the partial traces over the factors, one after the other. -/
noncomputable def altTrace (j : ℕ) : End (altObj C X conj j) → End (𝟙_ C) :=
  Nat.rec (motive := fun j => End (altObj C X conj j) → End (𝟙_ C)) (fun f => f)
    (fun j t f => t (altPartialTrace rbar r j f)) j

end Dagger

end TensorCat

namespace LambdaLattice

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

/-- The λ-lattice `L` is **the λ-lattice associated with `(C, M, X)`**, for an object `X` of a
module category `M` over `C`, formed with a dual `X̄` of `X` in the Morita context and a
standard solution `R̄ : 𝟙 ⟶ X ⊗ X̄`, `R : 𝟙 ⟶ X̄ ⊗ X` of the conjugate equations.

The dual is given as the module functor `conj : M ⥤ C`, `m ↦ m ⊗ X̄`, with the families
`rbar c : c ⟶ (c ⊗ X) ⊗ X̄` and `r m : m ⟶ (m ⊗ X̄) ⊗ X`; the dimension `d` of `X` is the
modulus of `L`. The alternating product `X^(j) = X ⊗ X̄ ⊗ X ⊗ ⋯` with `j` factors is
`altObj C X conj j`, an object of `C` for even `j` and of `M` for odd `j`. The lattice `L` is
associated with `(C, M, X)` when there are injective homomorphisms of algebras `φ j` from the
endomorphisms of `X^(j)` to the union of `L` that carry daggers to adjoints and such that

* `φ (j + 1) (f ⊗ 1) = φ j f`, where `1` is the identity of the last factor;
* `A i (i + n)` is the image under `φ (i + n)` of the endomorphisms `1 ⊗ f` of
  `X^(i + n) = X^(i) ⊗ (the last n factors)`, for `f` an endomorphism of the alternating
  product of the last `n` factors;
* the trace of `φ j f` is `d⁻ʲ` times the categorical trace of `f`;
* the Jones projection `e (j + 1)` is the image of `d⁻¹ • (R ∘ R†)` on the factors in
  positions `j + 1` and `j + 2`, with `R̄` in the place of `R` when `j` is even.

In the source `C` is a unitary fusion category, `M` an indecomposable unitary module category
and `X` is not zero; here `C` and `M` are any complex linear categories with daggers, `C`
monoidal and acting on `M`.

See more: standard textbooks
Convention: the Morita context is taken as module functors between C and M (one universe): X is c ↦ c ⊙ X; its dual conj and the solution rbar, r are arguments; L is matched by maps φ into its union; d is L.modulus; C, M are only linear with daggers: fusion, unitarity, indecomposability, X ≠ 0 are not assumed. -/
def IsAssociated {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄) {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] {M : Type u} [Category.{v} M] [Preadditive M]
    [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] (X : M) (conj : M ⥤ C)
    [conj.LeftLinear C] (rbar : 𝟭 C ⟶ actionRight C X ⋙ conj)
    (r : 𝟭 M ⟶ conj ⋙ actionRight C X) : Prop :=
  IsStandardSolution C X conj rbar r L.modulus ∧
    ∃ φ : ∀ j : ℕ, End (altObj C X conj j) →ₐ[ℂ] 𝔄,
      (∀ j, Function.Injective (φ j)) ∧
      (∀ j (f : altObj C X conj j ⟶ altObj C X conj j), φ j (dagger f) = star (φ j f)) ∧
      (∀ j (f : End (altObj C X conj j)),
        φ (j + 1) ((altFactor C X conj j).map f) = φ j f) ∧
      (∀ i n, (L.alg i (i + n) : Set 𝔄) = φ (i + n) '' altTailEnd C X conj i n) ∧
      (∀ j (f : End (altObj C X conj j)),
        altTrace rbar r j f = ((L.modulus : ℂ) ^ j * L.tr (φ j f)) • 𝟙 (𝟙_ C)) ∧
      ∀ j, L.e (j + 1) = φ (j + 2) ((L.modulus : ℂ)⁻¹ •
        (dagger ((altCup rbar r j).app (altObj C X conj j)) ≫
          (altCup rbar r j).app (altObj C X conj j)))

end LambdaLattice
