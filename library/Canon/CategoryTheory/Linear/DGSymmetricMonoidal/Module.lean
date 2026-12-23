import Canon.CategoryTheory.Linear.DGSymmetricMonoidal
import Canon.CategoryTheory.Linear.QuasiIsomorphism
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Modules on either side, and bimodules, over dg symmetric monoidal categories

For Costello, a module over a dg symmetric monoidal category is a lax symmetric monoidal dg
functor to complexes, subject to no condition at a unit. The dg category of complexes is not
constructed here. Instead, such a functor is given by three pieces of data: graded modules with a
differential (`ComplexFamily`), a bilinear action of the morphisms, and pairings
`μ : M X ⊗ M Y → M (X ⊗ Y)`.

Signs follow the Koszul rule: interchanging symbols of degrees `i` and `j` contributes
`(-1) ^ (i * j)`. In a covariant action the morphism `φ` is read first and the element `m` second;
in a contravariant action the order is reversed.

## Main definitions

* `DGSymmetricMonoidalCategory.LeftModule` and `DGSymmetricMonoidalCategory.RightModule`, both
  equipped with a category structure.
* `DGSymmetricMonoidalCategory.Bimodule`, of which the morphism complexes give the example
  `Bimodule.diagonal`.
* `DGSymmetricMonoidalNatTrans`: transformations from one monoidal dg functor to another.
-/

universe w v u v₁ v₂ u₁ u₂ v₃

namespace CategoryTheory

open ChainDGCategory
open DGSymmetricMonoidalCategory
open scoped TensorProduct

/-- A family of chain complexes of `R`-modules indexed by `J`. Each complex is graded internally:
it consists of one total module, its submodules of homogeneous elements, and an endomorphism
that lowers the degree by one and squares to zero. -/
structure ComplexFamily (R : Type w) [CommRing R]
    (J : Type u) where
  /-- The total module of the complex with a given index. -/
  obj : J → ModuleCat.{v} R
  /-- The submodule of homogeneous elements in each degree. -/
  deg (j : J) : ℤ → Submodule R (obj j)
  /-- The total module is the direct sum of its homogeneous parts. -/
  decomposition (j : J) : DirectSum.Decomposition (deg j)
  /-- The differential. -/
  d (a : J) : obj a →ₗ[R] obj a
  /-- The differential lowers degrees by one. -/
  d_mem {a : J} {n : ℤ} {c : obj a} :
    c ∈ deg a n → d a c ∈ deg a (n - 1)
  /-- The differential squares to zero. -/
  d_d {a : J} (c : obj a) : d a (d a c) = 0

namespace DGSymmetricMonoidalCategory

variable (R : Type w) [CommRing R]
variable (A : Type u₁) [Category.{v₁} A] [Preadditive A]
variable [Linear R A] [ChainDGCategory R A]
  [DGSymmetricMonoidalCategory R A]

/-- A **left `A`-module** is a monoidal functor to complexes defined on the dg symmetric monoidal
category `A`. Its effect on morphisms is the covariant action `act`, which is functorial and,
taken jointly in morphism and element, a chain map of degree `0`. Its monoidal structure is the
pairing `μ`, a chain map of degree `0` that is associative, symmetric, and natural up to the
Koszul sign. No condition involves a unit of `⊗`.

Convention: `R` is any commutative ring where the source has a field, and `A` may have non-identity associators, which then occur in `μ_assoc`.

See more: standard textbooks -/
structure LeftModule
    extends ComplexFamily.{w, v₃, u₁} R A where
  /-- The action: `act φ m` is the value at `m` of the map induced by `φ`. -/
  act {a a' : A} : (a ⟶ a') →ₗ[R] obj a →ₗ[R] obj a'
  /-- Degrees add up under the action. -/
  act_mem {a a' : A} {i j : ℤ} {φ : a ⟶ a'} {m : obj a} :
    φ ∈ homDeg a a' i → m ∈ deg a j → act φ m ∈ deg a' (j + i)
  /-- The differential is a derivation for the action, where `φ` is read before `m`. -/
  d_act {a a' : A} {i : ℤ} {φ : a ⟶ a'} (m : obj a) :
    φ ∈ homDeg a a' i →
      d a' (act φ m) = act (ChainDGCategory.d a a' φ) m + i.negOnePow • act φ (d a m)
  /-- Identities act trivially. -/
  act_id {X : A} (m : obj X) : act (𝟙 X) m = m
  /-- A composite acts by its first factor and then its second. -/
  act_comp {a a' a'' : A} (φ : a ⟶ a') (ψ : a' ⟶ a'') (m : obj a) :
    act (φ ≫ ψ) m = act ψ (act φ m)
  /-- The pairing that makes the functor monoidal. -/
  μ (X Y : A) : obj X ⊗[R] obj Y →ₗ[R] obj (tensorObj X Y)
  /-- Degrees add up under the pairing. -/
  μ_mem {a a' : A} {i j : ℤ} {m : obj a} {n : obj a'} :
    m ∈ deg a i → n ∈ deg a' j → μ a a' (m ⊗ₜ n) ∈ deg _ (i + j)
  /-- The differential is a derivation for the pairing. -/
  d_μ {a a' : A} {i : ℤ} {m : obj a} (n : obj a') :
    m ∈ deg a i →
      d _ (μ a a' (m ⊗ₜ n)) = μ a a' (d a m ⊗ₜ n) + i.negOnePow • μ a a' (m ⊗ₜ d a' n)
  /-- The pairing is natural, with the sign for interchanging `ψ` and `m`. -/
  μ_act {a b a' b' : A} {i j : ℤ} (φ : a ⟶ b) {ψ : a' ⟶ b'} {m : obj a} (n : obj a') :
    m ∈ deg a i → ψ ∈ homDeg a' b' j →
      μ b b' (act φ m ⊗ₜ act ψ n) = (i * j).negOnePow • act (tensorHom φ ψ) (μ a a' (m ⊗ₜ n))
  /-- The pairing is associative, the two sides being compared by the associator. -/
  μ_assoc {a a' a'' : A} (m : obj a) (n : obj a') (l : obj a'') :
    act (associator a a' a'').hom (μ _ a'' (μ a a' (m ⊗ₜ n) ⊗ₜ l)) = μ a _ (m ⊗ₜ μ a' a'' (n ⊗ₜ l))
  /-- The pairing is symmetric, with the sign for interchanging `m` and `n`. -/
  μ_braiding {a a' : A} {i j : ℤ} {m : obj a} {n : obj a'} :
    m ∈ deg a i → n ∈ deg a' j →
      act (braiding a a').hom (μ a a' (m ⊗ₜ n)) = (i * j).negOnePow • μ a' a (n ⊗ₜ m)

/-- A **right `A`-module** is a monoidal functor to complexes defined on the opposite of `A`. Its
effect on morphisms is the contravariant action `act`, whose signs are found by writing the
element first and the morphism after it. Its monoidal structure is the pairing `μ`, a chain map of
degree `0` that is associative, symmetric, and natural up to the Koszul sign. No condition involves
a unit of `⊗`.

Convention: `R` is any commutative ring where the source has a field, and `A` may have non-identity associators, which then occur in `μ_assoc`.

See more: standard textbooks -/
structure RightModule
    extends ComplexFamily.{w, v₃, u₁} R A where
  /-- The action: `act φ m` is the pullback of `m` by `φ`. -/
  act {a a' : A} : (a ⟶ a') →ₗ[R] obj a' →ₗ[R] obj a
  /-- Degrees add up under the action. -/
  act_mem {a a' : A} {i j : ℤ} {φ : a ⟶ a'} {m : obj a'} :
    φ ∈ homDeg a a' i → m ∈ deg a' j → act φ m ∈ deg a (i + j)
  /-- The differential is a derivation for the action, where `m` is read before `φ`. -/
  d_act {a a' : A} {j : ℤ} (φ : a ⟶ a') {m : obj a'} :
    m ∈ deg a' j →
      d a (act φ m) = act φ (d a' m) + j.negOnePow • act (ChainDGCategory.d a a' φ) m
  /-- Identities act trivially. -/
  act_id {X : A} (m : obj X) : act (𝟙 X) m = m
  /-- A composite acts by its second factor and then its first. -/
  act_comp {a a' a'' : A} (φ : a ⟶ a') (ψ : a' ⟶ a'') (m : obj a'') :
    act (φ ≫ ψ) m = act φ (act ψ m)
  /-- The pairing that makes the functor monoidal. -/
  μ (X Y : A) : obj X ⊗[R] obj Y →ₗ[R] obj (tensorObj X Y)
  /-- Degrees add up under the pairing. -/
  μ_mem {a a' : A} {i j : ℤ} {m : obj a} {n : obj a'} :
    m ∈ deg a i → n ∈ deg a' j → μ a a' (m ⊗ₜ n) ∈ deg _ (i + j)
  /-- The differential is a derivation for the pairing. -/
  d_μ {a a' : A} {i : ℤ} {m : obj a} (n : obj a') :
    m ∈ deg a i →
      d _ (μ a a' (m ⊗ₜ n)) = μ a a' (d a m ⊗ₜ n) + i.negOnePow • μ a a' (m ⊗ₜ d a' n)
  /-- The pairing is natural, with the sign for interchanging `φ` and `n`. -/
  μ_act {a b a' b' : A} {i j : ℤ} {φ : a ⟶ b} (ψ : a' ⟶ b') (m : obj b) {n : obj b'} :
    φ ∈ homDeg a b i → n ∈ deg b' j →
      μ a a' (act φ m ⊗ₜ act ψ n) = (i * j).negOnePow • act (tensorHom φ ψ) (μ b b' (m ⊗ₜ n))
  /-- The pairing is associative, the two sides being compared by pullback along the
  associator. -/
  μ_assoc {a a' a'' : A} (m : obj a) (n : obj a') (l : obj a'') :
    act (associator a a' a'').hom (μ a _ (m ⊗ₜ μ a' a'' (n ⊗ₜ l))) = μ _ a'' (μ a a' (m ⊗ₜ n) ⊗ₜ l)
  /-- The pairing is symmetric, with the sign for interchanging `m` and `n`. -/
  μ_braiding {a a' : A} {i j : ℤ} {m : obj a} {n : obj a'} :
    m ∈ deg a i → n ∈ deg a' j →
      act (braiding a a').hom (μ a' a (n ⊗ₜ m)) = (i * j).negOnePow • μ a a' (m ⊗ₜ n)

variable {R A}

/-- A morphism of left modules is a monoidal natural transformation between the corresponding
functors. It has a linear component at every object; the components are chain maps of degree `0`
and are compatible with the action of every morphism and with the pairings.

See more: costello-tcft-calabi-yau p.21
See more: costello-tcft-calabi-yau p.20 -/
@[ext]
structure LeftModule.Hom (K L : LeftModule R A) where
  /-- The component at `X`. -/
  app (X : A) : K.obj X →ₗ[R] L.obj X
  /-- Components preserve degrees. -/
  app_mem {a : A} {i : ℤ} {x : K.obj a} :
    x ∈ K.deg a i → app a x ∈ L.deg a i
  /-- Components commute with the differentials. -/
  d_app {a : A} (m : K.obj a) : app a (K.d a m) = L.d a (app a m)
  /-- Components commute with the action of any morphism, whatever its degree. -/
  app_act {a a' : A} (φ : a ⟶ a') (m : K.obj a) :
    app a' (K.act φ m) = L.act φ (app a m)
  /-- Components are compatible with the pairings. -/
  app_μ {a a' : A} (m : K.obj a) (n : K.obj a') :
    app _ (K.μ a a' (m ⊗ₜ n)) = L.μ a a' (app a m ⊗ₜ app a' n)

/-- The category of left modules. As the source points out, it is not an additive category. -/
instance :
    Category (LeftModule R A) where
  Hom := LeftModule.Hom
  id K :=
    { app := fun _ => LinearMap.id
      app_mem := fun hm => hm
      d_app := fun _ => by rfl
      app_act := fun _ _ => by rfl
      app_μ := fun _ _ => by rfl }
  comp {K L N} α β :=
    { app := fun X => (β.app X).comp (α.app X)
      app_mem := fun {X i m} hm =>
        show β.app X (α.app X m) ∈ N.deg X i from β.app_mem (α.app_mem hm)
      d_app := fun {X} m => calc
        β.app X (α.app X (K.d X m)) = β.app X (L.d X (α.app X m)) := by rw [α.d_app m]
        _ = N.d X (β.app X (α.app X m)) := β.d_app (α.app X m)
      app_act := fun {X Y} φ m => calc
        β.app Y (α.app Y (K.act φ m)) = β.app Y (L.act φ (α.app X m)) := by
          rw [α.app_act φ m]
        _ = N.act φ (β.app X (α.app X m)) := β.app_act φ (α.app X m)
      app_μ := fun {X Y} m n => calc
        β.app _ (α.app _ (K.μ X Y (m ⊗ₜ n))) =
            β.app _ (L.μ X Y (α.app X m ⊗ₜ α.app Y n)) := by
          rw [α.app_μ m n]
        _ = N.μ X Y (β.app X (α.app X m) ⊗ₜ β.app Y (α.app Y n)) :=
          β.app_μ (α.app X m) (α.app Y n) }

/-- A morphism of right modules has a linear component at every object; the components are chain
maps of degree `0` and are compatible with the contravariant action of every morphism and with the
pairings.

See more: costello-tcft-calabi-yau p.21
See more: costello-tcft-calabi-yau p.20 -/
@[ext]
structure RightModule.Hom (P L : RightModule R A) where
  /-- The component at `X`. -/
  app (X : A) : P.obj X →ₗ[R] L.obj X
  /-- Components preserve degrees. -/
  app_mem {a : A} {i : ℤ} {x : P.obj a} :
    x ∈ P.deg a i → app a x ∈ L.deg a i
  /-- Components commute with the differentials. -/
  d_app {a : A} (m : P.obj a) : app a (P.d a m) = L.d a (app a m)
  /-- Components commute with pullback along any morphism, whatever its degree. -/
  app_act {a a' : A} (φ : a ⟶ a') (m : P.obj a') :
    app a (P.act φ m) = L.act φ (app a' m)
  /-- Components are compatible with the pairings. -/
  app_μ {a a' : A} (m : P.obj a) (n : P.obj a') :
    app _ (P.μ a a' (m ⊗ₜ n)) = L.μ a a' (app a m ⊗ₜ app a' n)

/-- The category of right modules. As the source points out, it is not an additive category. -/
instance :
    Category (RightModule R A) where
  Hom := RightModule.Hom
  id K :=
    { app := fun _ => LinearMap.id
      app_mem := fun hm => hm
      d_app := fun _ => by rfl
      app_act := fun _ _ => by rfl
      app_μ := fun _ _ => by rfl }
  comp {K L N} α β :=
    { app := fun X => (β.app X).comp (α.app X)
      app_mem := fun {X i m} hm =>
        show β.app X (α.app X m) ∈ N.deg X i from β.app_mem (α.app_mem hm)
      d_app := fun {X} m => calc
        β.app X (α.app X (K.d X m)) = β.app X (L.d X (α.app X m)) := by rw [α.d_app m]
        _ = N.d X (β.app X (α.app X m)) := β.d_app (α.app X m)
      app_act := fun {X Y} φ m => calc
        β.app X (α.app X (K.act φ m)) = β.app X (L.act φ (α.app Y m)) := by
          rw [α.app_act φ m]
        _ = N.act φ (β.app Y (α.app Y m)) := β.app_act φ (α.app Y m)
      app_μ := fun {X Y} m n => calc
        β.app _ (α.app _ (K.μ X Y (m ⊗ₜ n))) =
            β.app _ (L.μ X Y (α.app X m ⊗ₜ α.app Y n)) := by
          rw [α.app_μ m n]
        _ = N.μ X Y (β.app X (α.app X m) ⊗ₜ β.app Y (α.app Y n)) :=
          β.app_μ (α.app X m) (α.app Y n) }

variable (R A)
variable (B : Type u₂) [Category.{v₂} B] [Preadditive B]
variable [Linear R B] [ChainDGCategory R B]
  [DGSymmetricMonoidalCategory R B]

/-- An **`A`-`B` bimodule** is a monoidal functor to complexes defined on `A ⊗ Bᵒᵖ`. It has a complex
for every object of `A` together with an object of `B`. These complexes carry a covariant action
of `A` and a contravariant action of `B`, which commute, and one pairing that is natural for both
actions.

Convention: `R` is any commutative ring where the source has a field.

See more: standard textbooks -/
structure Bimodule
    extends ComplexFamily.{w, v₃, max u₁ u₂} R (A × B) where
  /-- The covariant action of `A`. -/
  lact {X Y : A} {b : B} :
    (X ⟶ Y) →ₗ[R] obj (X, b) →ₗ[R] obj (Y, b)
  /-- The contravariant action of `B`. -/
  ract {a : A} {U V : B} :
    (U ⟶ V) →ₗ[R] obj (a, V) →ₗ[R] obj (a, U)
  /-- The covariant action adds the degree of the morphism to that of the element. -/
  lact_mem {X Y : A} {U : B} {i j : ℤ} {φ : X ⟶ Y} {m : obj (X, U)} :
    φ ∈ homDeg X Y i → m ∈ deg _ j → lact φ m ∈ deg _ (j + i)
  /-- The contravariant action adds the degree of the element to that of the morphism. -/
  ract_mem {X : A} {U V : B} {i j : ℤ} {ψ : U ⟶ V} {m : obj (X, V)} :
    ψ ∈ homDeg U V i → m ∈ deg _ j → ract ψ m ∈ deg _ (i + j)
  /-- The differential is a derivation for the action of `A`, where `φ` is read before `m`. -/
  d_lact {X Y : A} {U : B} {i : ℤ} {φ : X ⟶ Y} (m : obj (X, U)) :
    φ ∈ homDeg X Y i →
      d _ (lact φ m) = lact (ChainDGCategory.d X Y φ) m + i.negOnePow • lact φ (d _ m)
  /-- The differential is a derivation for the action of `B`, where `m` is read before `ψ`. -/
  d_ract {X : A} {U V : B} {j : ℤ} (ψ : U ⟶ V) {m : obj (X, V)} :
    m ∈ deg _ j →
      d _ (ract ψ m) = ract ψ (d _ m) + j.negOnePow • ract (ChainDGCategory.d U V ψ) m
  /-- Identities of `A` act trivially. -/
  lact_id {X : A} {U : B} (m : obj (X, U)) : lact (𝟙 X) m = m
  /-- Identities of `B` act trivially. -/
  ract_id {X : A} {U : B} (m : obj (X, U)) : ract (𝟙 U) m = m
  /-- The action of `A` is covariant in composites. -/
  lact_comp {X Y Z : A} {U : B} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (m : obj (X, U)) :
    lact (φ ≫ ψ) m = lact ψ (lact φ m)
  /-- The action of `B` is contravariant in composites. -/
  ract_comp {X : A} {U V W : B} (φ : U ⟶ V) (ψ : V ⟶ W) (m : obj (X, W)) :
    ract (φ ≫ ψ) m = ract φ (ract ψ m)
  /-- The actions of `A` and `B` commute, without a sign because `m` is read between `φ` and
  `ψ`. -/
  lact_ract {X Y : A} {U V : B} (φ : X ⟶ Y) (ψ : U ⟶ V) (m : obj (X, V)) :
    ract ψ (lact φ m) = lact φ (ract ψ m)
  /-- The monoidal structure of the functor, as a pairing. -/
  μ (X Y : A) (U V : B) :
    obj (X, U) ⊗[R] obj (Y, V) →ₗ[R]
      obj (tensorObj X Y, tensorObj U V)
  /-- The pairing has degree `0`. -/
  μ_mem {X Y : A} {U V : B} {i j : ℤ} {m : obj (X, U)} {n : obj (Y, V)} :
    m ∈ deg _ i → n ∈ deg _ j → μ X Y U V (m ⊗ₜ n) ∈ deg _ (i + j)
  /-- The differential is a derivation for the pairing. -/
  d_μ {X Y : A} {U V : B} {i : ℤ} {m : obj (X, U)} (n : obj (Y, V)) :
    m ∈ deg _ i →
      d _ (μ X Y U V (m ⊗ₜ n)) =
        μ X Y U V (d _ m ⊗ₜ n) + i.negOnePow • μ X Y U V (m ⊗ₜ d _ n)
  /-- Naturality of the pairing in `A`, with the sign for interchanging `ψ` and `m`. -/
  μ_lact {X X' Y Y' : A} {U V : B} {i j : ℤ} (φ : X ⟶ X') {ψ : Y ⟶ Y'}
      {m : obj (X, U)} (n : obj (Y, V)) :
    m ∈ deg _ i → ψ ∈ homDeg Y Y' j →
      μ X' Y' U V (lact φ m ⊗ₜ lact ψ n) =
        (i * j).negOnePow • lact (tensorHom φ ψ) (μ X Y U V (m ⊗ₜ n))
  /-- Naturality of the pairing in `B`, with the sign for interchanging `φ` and `n`. -/
  μ_ract {X Y : A} {U U' V V' : B} {i j : ℤ} {φ : U ⟶ U'} (ψ : V ⟶ V')
      (m : obj (X, U')) {n : obj (Y, V')} :
    φ ∈ homDeg U U' i → n ∈ deg _ j →
      μ X Y U V (ract φ m ⊗ₜ ract ψ n) =
        (i * j).negOnePow • ract (tensorHom φ ψ) (μ X Y U' V' (m ⊗ₜ n))
  /-- The pairing is associative, once the associators of `A` and `B` have acted. -/
  μ_assoc {X Y Z : A} {U V W : B} (m : obj (X, U)) (n : obj (Y, V)) (l : obj (Z, W)) :
    lact (associator X Y Z).hom (μ _ Z _ W (μ X Y U V (m ⊗ₜ n) ⊗ₜ l)) =
      ract (associator U V W).hom (μ X _ U _ (m ⊗ₜ μ Y Z V W (n ⊗ₜ l)))
  /-- The pairing is symmetric, with the sign for interchanging `m` and `n`. -/
  μ_braiding {X Y : A} {U V : B} {i j : ℤ} {m : obj (X, U)} {n : obj (Y, V)} :
    m ∈ deg _ i → n ∈ deg _ j →
      lact (braiding X Y).hom (μ X Y U V (m ⊗ₜ n)) =
        (i * j).negOnePow • ract (braiding U V).hom (μ Y X V U (n ⊗ₜ m))

/-- The morphism complexes of `A`, as a bimodule over `A` on both sides: the pair `(X, U)` is sent
to the complex of morphisms `U ⟶ X`. Morphisms act by composition at either end, and the pairing
tensors two morphisms together. -/
def Bimodule.diagonal :
    Bimodule R A A where
  obj P := ModuleCat.of R (P.2 ⟶ P.1)
  deg P := homDeg P.2 P.1
  decomposition P := ChainDGCategory.decomposition P.2 P.1
  d P := ChainDGCategory.d P.2 P.1
  d_mem := fun hc => ChainDGCategory.d_mem hc
  d_d := fun c => ChainDGCategory.d_d c
  lact {X Y U} := (Linear.comp (S := R) U X Y).flip
  ract {X U V} := Linear.comp (S := R) U V X
  -- covariant side: the acting morphism is composed after the element
  lact_mem := fun hφ hc => comp_mem hc hφ
  d_lact := fun c hφ => d_comp c hφ
  lact_id := fun c => Category.comp_id c
  lact_comp := fun φ ψ c => (Category.assoc c φ ψ).symm
  -- contravariant side: the acting morphism is composed before the element
  ract_mem := fun hψ hc => comp_mem hψ hc
  d_ract ψ := fun hc => d_comp ψ hc
  ract_id := fun c => Category.id_comp c
  ract_comp := fun φ ψ c => Category.assoc φ ψ c
  lact_ract := fun φ ψ c => (Category.assoc ψ c φ).symm
  -- the laws for the pairing are those of `tensorHom`
  μ := fun _ _ _ _ => TensorProduct.lift tensorHom
  μ_mem := fun hc he => tensorHom_mem hc he
  d_μ := fun e hc => by simpa using d_tensorHom e hc
  μ_lact φ := fun e hc hψ => by
    simp [smul_smul, tensorHom_comp φ e hc hψ]
  μ_ract ψ c := fun hφ he => by
    simp [smul_smul, tensorHom_comp c ψ hφ he]
  μ_assoc := fun c e k => by simpa using associator_naturality c e k
  μ_braiding := fun hc he => by simpa using braiding_naturality hc he

end DGSymmetricMonoidalCategory

section NatTrans

variable {R : Type w} [CommRing R]
variable {A : Type u₁} [Category.{v₁} A] [Preadditive A]
variable [Linear R A] [ChainDGCategory R A]
  [DGSymmetricMonoidalCategory R A]
variable {B : Type u₂} [Category.{v₂} B] [Preadditive B]
variable [Linear R B] [ChainDGCategory R B]
  [DGSymmetricMonoidalCategory R B]

/-- A monoidal natural transformation between monoidal dg functors `Φ` and `Ψ`. Its components are
closed morphisms of degree `0` in `B`. They are natural for all morphisms of `A`, not just those of
degree `0`, and respect the pairings of the two functors.

See more: costello-tcft-calabi-yau p.21
See more: costello-tcft-calabi-yau p.20 -/
structure DGSymmetricMonoidalNatTrans
    (Φ Ψ : DGSymmetricMonoidalFunctor R A B) where
  /-- The component at `X`. -/
  app (X : A) : Φ.obj X ⟶ Ψ.obj X
  /-- Components are cycles of degree `0`. -/
  app_mem (X : A) : closedDegZero B (app X)
  /-- Components are natural for morphisms of every degree. -/
  naturality {a a' : A} (φ : a ⟶ a') :
    Φ.map φ ≫ app a' = app a ≫ Ψ.map φ
  /-- Components are compatible with the pairings. -/
  app_μ (X Y : A) :
    Φ.μ X Y ≫ app (tensorObj X Y) = tensorHom (app X) (app Y) ≫ Ψ.μ X Y

end NatTrans

end CategoryTheory
