import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.RingTheory.FiniteType

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

/-- An interface for connective commutative DG algebras over a field `k`, with maps up to homotopy.
It consists of
* a category `Alg` with, for each `n`, a reflective subcategory `Coconn n` of `n`-coconnective
  algebras, the reflection being the truncation `τ^{≥-n}`;
* the functor `H^0` to commutative `k`-algebras, an equivalence on the `0`-coconnective algebras;
* the `H^0(A)`-modules `H^{-i}(A)`, functorial in `A`. For `i > 0` a class in `H^{-i}(A)` is a map
  to `A` from the free algebra on one generator of degree `-i`, whose own `H^{-i}` is the free
  module on that generator. Truncation keeps `H^{-i}` for `i ≤ n`, and `A` is `n`-coconnective iff
  the others vanish;
* the ground field, which is initial.

It has nothing on modules over such an algebra; for these see `DerivedGeometry.DGModule`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.1, unnumbered.
Catalogue: rt-def-affine-scheme-2. -/
structure ConnectiveCommAlgebraModel (k : Type u) [Field k] where
  /-- The connective commutative DG algebras over `k`. -/
  Alg : Type (u + 1)
  /-- Their maps, up to homotopy. -/
  [category : Category.{u} Alg]
  /-- The `n`-coconnective algebras. -/
  Coconn : ℕ → Type (u + 1)
  /-- Their maps. -/
  [categoryCoconn : ∀ n, Category.{u} (Coconn n)]
  /-- The inclusion of the `n`-coconnective algebras. -/
  ι (n : ℕ) : Coconn n ⥤ Alg
  /-- The inclusion is fully faithful. -/
  fullyFaithful (n : ℕ) : (ι n).FullyFaithful
  /-- The truncation `τ^{≥-n}`. -/
  τ (n : ℕ) : Alg ⥤ Coconn n
  /-- The truncation is left adjoint to the inclusion. -/
  adj (n : ℕ) : τ n ⊣ ι n
  /-- The map `τ^{≥-n-1} A → τ^{≥-n} A`. -/
  truncMap (n : ℕ) (A : Alg) : (ι (n + 1)).obj ((τ (n + 1)).obj A) ⟶ (ι n).obj ((τ n).obj A)
  /-- It is a map under `A`. -/
  unit_truncMap (n : ℕ) (A : Alg) : (adj (n + 1)).unit.app A ≫ truncMap n A = (adj n).unit.app A
  /-- The commutative `k`-algebra `H^0(A)`. -/
  H0 : Alg ⥤ Under (CommRingCat.of k)
  /-- On `0`-coconnective algebras `H^0` is an equivalence to commutative `k`-algebras. -/
  isEquivalence_H0_coconn_zero : (ι 0 ⋙ H0).IsEquivalence
  /-- The `H^0(A)`-module `H^{-i}(A)`. -/
  cohomology (A : Alg) (i : ℕ) : ModuleCat.{u} (H0.obj A).right
  /-- The map `H^{-i}(f) : H^{-i}(A) → H^{-i}(B)`. -/
  cohomologyMap {A B : Alg} (f : A ⟶ B) (i : ℕ) : cohomology A i →+ cohomology B i
  /-- It is semilinear along `H^0(f)`. -/
  cohomologyMap_smul {A B : Alg} (f : A ⟶ B) (i : ℕ) (r : (H0.obj A).right)
    (x : cohomology A i) : cohomologyMap f i (r • x) = (H0.map f).right.hom r • cohomologyMap f i x
  /-- `H^{-i}` of the identity is the identity. -/
  cohomologyMap_id (A : Alg) (i : ℕ) : cohomologyMap (𝟙 A) i = AddMonoidHom.id _
  /-- `H^{-i}` of a composite is the composite. -/
  cohomologyMap_comp {A B C : Alg} (f : A ⟶ B) (g : B ⟶ C) (i : ℕ) :
    cohomologyMap (f ≫ g) i = (cohomologyMap g i).comp (cohomologyMap f i)
  /-- In degree zero the module is `H^0(A)` itself. -/
  cohomologyZeroIso (A : Alg) : cohomology A 0 ≅ ModuleCat.of _ (H0.obj A).right
  /-- In degree zero the map is `H^0(f)`. -/
  cohomologyZeroIso_naturality {A B : Alg} (f : A ⟶ B) (x : cohomology A 0) :
    (cohomologyZeroIso B).hom (cohomologyMap f 0 x) =
      (H0.map f).right.hom ((cohomologyZeroIso A).hom x)
  /-- The free algebra on one generator of degree `-(i + 1)`. -/
  free (i : ℕ) : Alg
  /-- The maps from it to `A` are the classes in `H^{-(i+1)}(A)`. -/
  freeEquiv (A : Alg) (i : ℕ) : (free i ⟶ A) ≃ cohomology A (i + 1)
  /-- This is natural in `A`. -/
  freeEquiv_comp {A B : Alg} (i : ℕ) (a : free i ⟶ A) (f : A ⟶ B) :
    freeEquiv B i (a ≫ f) = cohomologyMap f (i + 1) (freeEquiv A i a)
  /-- The `H^{-(i+1)}` of the free algebra is the free module on its generator. -/
  bijective_smul_freeEquiv_id (i : ℕ) :
    Function.Bijective fun r : (H0.obj (free i)).right => r • freeEquiv (free i) i (𝟙 _)
  /-- `A` is `n`-coconnective iff `H^{-i}(A) = 0` for `i > n`. -/
  essImage_iff (n : ℕ) (A : Alg) : (ι n).essImage A ↔ ∀ i, n < i → Subsingleton (cohomology A i)
  /-- Truncation keeps `H^0`. -/
  isIso_H0_unit (n : ℕ) (A : Alg) : IsIso (H0.map ((adj n).unit.app A))
  /-- Truncation keeps `H^{-i}` for `i ≤ n`. -/
  bijective_cohomologyMap_unit (n : ℕ) (A : Alg) (i : ℕ) :
    i ≤ n → Function.Bijective (cohomologyMap ((adj n).unit.app A) i)
  /-- The ground field `k`. -/
  one : Alg
  /-- The ground field is initial. -/
  isInitial_one : Limits.IsInitial one
  /-- `H^0(k) = k`. -/
  isIso_H0_one : IsIso (H0.obj one).hom
  /-- `H^{-i}(k) = 0` for `i > 0`. -/
  one_cohomology (i : ℕ) : 0 < i → Subsingleton (cohomology one i)

namespace ConnectiveCommAlgebraModel

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

instance : Category.{u} M.Alg := M.category

instance (n : ℕ) : Category.{u} (M.Coconn n) := M.categoryCoconn n

/-- Affine derived schemes over `k`: the opposite of the category of connective commutative DG
algebras.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.1, unnumbered.
Catalogue: rt-def-affine-scheme-2. -/
abbrev AffineScheme : Type (u + 1) := M.Algᵒᵖ

/-- The affine scheme `Spec(A)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.1, unnumbered.
Catalogue: rt-def-affine-scheme-2. -/
abbrev spec (A : M.Alg) : M.AffineScheme := op A

/-- The algebra `A` of functions on `S = Spec(A)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.1, unnumbered.
Catalogue: rt-def-affine-scheme-2. -/
abbrev coordRing (S : M.AffineScheme) : M.Alg := S.unop

/-- `S = Spec(A)` is *`n`-coconnective* when `A` is: it comes from `Coconn n`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, 1.2.3.
Catalogue: rt-def-n-coconnective-scheme. -/
def IsCoconnective (n : ℕ) (S : M.AffineScheme) : Prop := (M.ι n).essImage (M.coordRing S)

/-- `S` is *eventually coconnective* when it is `n`-coconnective for some `n`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, 1.2.7.
Catalogue: rt-def-eventually-coconnective-scheme. -/
def IsEventuallyCoconnective (S : M.AffineScheme) : Prop := ∃ n, M.IsCoconnective n S

/-- `S = Spec(A)` is *of finite type*: it is eventually coconnective, `H^0(A)` is of finite type
over `k`, and every `H^{-i}(A)` is a finitely generated `H^0(A)`-module.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.5.1.
Catalogue: rt-def-scheme-finite-type. -/
def IsFiniteType (S : M.AffineScheme) : Prop :=
  M.IsEventuallyCoconnective S ∧ (M.H0.obj (M.coordRing S)).hom.hom.FiniteType ∧
    ∀ i, Module.Finite (M.H0.obj (M.coordRing S)).right (M.cohomology (M.coordRing S) i)

/-- `S` is *almost of finite type*: each truncation `Spec(τ^{≥-n} A)` is of finite type.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.7.1.
Catalogue: rt-def-almost-finite-type. -/
def IsAlmostFiniteType (S : M.AffineScheme) : Prop :=
  ∀ n, M.IsFiniteType (M.spec ((M.ι n).obj ((M.τ n).obj (M.coordRing S))))

/-- The limit of the sets `Y(τ^{≥-n} A)`, for a prestack `Y` with values in sets. The
source's prestacks have values in spaces, and there the limit is a homotopy limit.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.7.2.
Catalogue: rt-def-locally-almost-finite-type-3. -/
def TruncationLimit (Y : M.Alg ⥤ Type u) (A : M.Alg) : Type u :=
  {y : ∀ n, Y.obj ((M.ι n).obj ((M.τ n).obj A)) // ∀ n, Y.map (M.truncMap n A) (y (n + 1)) = y n}

/-- The map from `Y(A)` to the limit of the `Y(τ^{≥-n} A)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.7.2.
Catalogue: rt-def-locally-almost-finite-type-3. -/
def toTruncationLimit (Y : M.Alg ⥤ Type u) (A : M.Alg) (y : Y.obj A) : M.TruncationLimit Y A :=
  ⟨fun n => Y.map ((M.adj n).unit.app A) y, fun n => by
    rw [← Functor.map_comp_apply, M.unit_truncMap]⟩

/-- A prestack `Y` with values in sets is *convergent*: `Y(A)` is the limit of its values on
the truncations of `A`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.7.2.
Catalogue: rt-def-locally-almost-finite-type-3. -/
def IsConvergent (Y : M.Alg ⥤ Type u) : Prop :=
  ∀ A, Function.Bijective (M.toTruncationLimit Y A)

/-- The restriction of a prestack `Y` with values in sets to `n`-coconnective affine schemes
is the left Kan extension of its restriction to those of finite type.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.7.2.
Catalogue: rt-def-locally-almost-finite-type-3. -/
def IsLocallyFiniteTypeTruncation (n : ℕ) (Y : M.Alg ⥤ Type u) : Prop :=
  (M.ι n ⋙ Y).IsLeftKanExtension
    (𝟙 (ObjectProperty.ι (fun B => M.IsFiniteType (M.spec ((M.ι n).obj B))) ⋙ M.ι n ⋙ Y))

/-- A prestack `Y` with values in sets is *locally almost of finite type*: it is convergent, and on
`n`-coconnective affine schemes it is determined by those of finite type. For the source's
prestacks, which have values in spaces, see `DerivedGeometry.Prestack.IsLocallyAlmostOfFiniteType`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.7.2.
Catalogue: rt-def-locally-almost-finite-type-3. -/
def IsLocallyAlmostFiniteType (Y : M.Alg ⥤ Type u) : Prop :=
  M.IsConvergent Y ∧ ∀ n, M.IsLocallyFiniteTypeTruncation n Y

end ConnectiveCommAlgebraModel

end AlgebraicGeometry
