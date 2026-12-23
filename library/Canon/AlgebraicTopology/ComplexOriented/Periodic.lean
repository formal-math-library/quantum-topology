import Canon.AlgebraicTopology.GeneralizedCohomology.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.PicardGroup

noncomputable section

universe u v

open CategoryTheory Opposite TopPair TensorProduct
open scoped LinearAlgebra.Projectivization

set_option quotPrecheck false in
/-- The map `X → ∗`. -/
local notation "c[" X "]" => TopCat.ofHom (ContinuousMap.const X (PUnit.unit : PUnit.{_ + 1}))

/-- The *coefficient group* `Eⁿ(∗)` of a cohomology theory, `π₋ₙ` of the representing spectrum.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Example 5.1.6.
Catalogue: ht-def-projective-module-2. -/
abbrev CohomologyTheory.coeff (E : CohomologyTheory.{u}) (n : ℤ) : Type u :=
  (incl.op ⋙ E.A n).obj (op (TopCat.of PUnit))

namespace MultiplicativeCohomologyTheory

variable (T : MultiplicativeCohomologyTheory.{u})

/-- `π₀T = T⁰(∗)` is a commutative ring under the product of degree `0`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Example 5.1.6.
Catalogue: ht-def-projective-module-2. -/
instance coeffZeroCommRing : CommRing (T.coeff 0) where
  __ := (inferInstance : AddCommGroup (T.coeff 0))
  mul a b := T.mul _ (add_zero 0) a b
  one := T.one _
  mul_assoc a b c := T.mul_assoc _ (add_zero 0) (add_zero 0) (add_zero 0) (add_zero 0) a b c
  one_mul := T.one_mul _ (add_zero 0)
  mul_one := T.mul_one _ (add_zero 0)
  left_distrib a b c := map_add (T.mul _ (add_zero 0) a) b c
  right_distrib a b c := congrArg (fun f => f c) (map_add (T.mul _ (add_zero 0)) a b)
  zero_mul a := congrArg (fun f => f a) (map_zero (T.mul _ (add_zero 0)))
  mul_zero a := map_zero (T.mul _ (add_zero 0) a)
  mul_comm a b := by
    change T.mul _ _ a b = T.mul _ _ b a
    rw [T.mul_comm _ (add_zero 0) (add_zero 0), mul_zero, Int.negOnePow_zero, Units.val_one,
      one_smul]

/-- A *module* over `T` (an `A`-module spectrum, seen through its cohomology theory `M`): a
cohomology theory with a unital, associative action `Tⁿ(X) × Mᵐ(X) → Mⁿ⁺ᵐ(X)`, natural in `X`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Example 5.1.6.
Catalogue: ht-def-projective-module-2. -/
structure ModuleTheory extends CohomologyTheory.{u} where
  /-- The action `Tⁿ(X) × Mᵐ(X) → Mᵏ(X)`, `n + m = k`. -/
  smul (X : TopCat.{u}) {n m k : ℤ} (h : n + m = k) : (incl.op ⋙ T.A n).obj (op X) →+
    (incl.op ⋙ A m).obj (op X) →+ (incl.op ⋙ A k).obj (op X)
  /-- `1 · x = x`. -/
  one_smul (X : TopCat.{u}) {n : ℤ} (h : 0 + n = n) (x) : smul X h (T.one X) x = x
  /-- `(ab) · x = a · (b · x)`. -/
  mul_smul (X : TopCat.{u}) {n m l nm ml k : ℤ} (h₁ : n + m = nm) (h₂ : nm + l = k)
    (h₃ : m + l = ml) (h₄ : n + ml = k) (a b x) :
    smul X h₂ (T.mul X h₁ a b) x = smul X h₄ a (smul X h₃ b x)
  /-- `f*` commutes with the action. -/
  map_smul {X Y : TopCat.{u}} (f : X ⟶ Y) {n m k : ℤ} (h : n + m = k) (a x) :
    ((incl.op ⋙ A k).map f.op).hom (smul Y h a x) =
      smul X h (((incl.op ⋙ T.A n).map f.op).hom a) (((incl.op ⋙ A m).map f.op).hom x)

/-- `T` as a module over itself, acting by its product.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Example 5.1.6.
Catalogue: ht-def-projective-module-2. -/
def self : T.ModuleTheory where
  __ := T.toCohomologyTheory
  smul := T.mul
  one_smul := T.one_mul
  mul_smul := T.mul_assoc
  map_smul := T.map_mul

variable {T}

/-- `πₘM = M⁻ᵐ(∗)` is a `π₀T`-module: `a • x = a · x`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Example 5.1.6.
Catalogue: ht-def-projective-module-2. -/
instance ModuleTheory.coeffModule (M : T.ModuleTheory) (n : ℤ) :
    Module (T.coeff 0) (M.coeff n) where
  smul a x := M.smul _ (zero_add n) a x
  one_smul x := M.one_smul _ (zero_add n) x
  mul_smul a b x := M.mul_smul _ (add_zero 0) (zero_add n) (zero_add n) (zero_add n) a b x
  smul_zero a := map_zero (M.smul _ (zero_add n) a)
  smul_add a x y := map_add (M.smul _ (zero_add n) a) x y
  add_smul a b x := congrArg (fun f => f x) (map_add (M.smul _ (zero_add n)) a b)
  zero_smul x := congrArg (fun f => f x) (map_zero (M.smul _ (zero_add n)))

/-- A `T`-module `M` is *projective* if `π₀M` is a projective `π₀T`-module and, for every `n`, the
map `π₋ₙT ⊗_{π₀T} π₀M → π₋ₙM`, `a ⊗ x ↦ a · x`, is an isomorphism.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Example 5.1.6.
Catalogue: ht-def-projective-module-2. -/
def ModuleTheory.IsProjective (M : T.ModuleTheory) : Prop :=
  Module.Projective (T.coeff 0) (M.coeff 0) ∧
    ∀ n : ℤ, ∃ e : T.self.coeff n ⊗[T.coeff 0] M.coeff 0 ≃ₗ[T.coeff 0] M.coeff n,
      ∀ (a : T.self.coeff n) (x : M.coeff 0), e (a ⊗ₜ x) = M.smul _ (add_zero n) a x

variable (T)

/-- `T` is *weakly 2-periodic*: `L = π₂T = T⁻²(∗)` is a projective `π₀T`-module of rank `1`, and
`L ⊗_{π₀T} πₖT → πₖ₊₂T`, `a ⊗ b ↦ ab`, is an isomorphism for every `k` (here `n = -k`).
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 4.1.5.
See more: Lurie, A survey of elliptic cohomology, Remark 1.4.
Catalogue: ht-def-weakly-2-periodic-ring-spectrum. -/
def IsWeaklyTwoPeriodic : Prop :=
  Module.Invertible (T.coeff 0) (T.self.coeff (-2)) ∧
    ∀ n : ℤ, ∃ e : T.self.coeff (-2) ⊗[T.coeff 0] T.self.coeff n ≃ₗ[T.coeff 0]
      T.self.coeff (-2 + n), ∀ (a : T.self.coeff (-2)) (b : T.self.coeff n),
        e (a ⊗ₜ b) = T.mul _ rfl a b

end MultiplicativeCohomologyTheory

/-- The *Picard group* `Pic(C)` of a monoidal category: the isomorphism classes of invertible
objects, the units of the monoid `Skeleton C` under `⊗`, with unit the class of `𝟙_ C`.
See more: Schwede, Global homotopy theory, p. 433, prose.
Catalogue: ht-def-picard-group-2. -/
abbrev CategoryTheory.Pic (C : Type u) [Category.{v} C] [MonoidalCategory C] : Type u :=
  (Skeleton C)ˣ

/-- `ℓ² = ℓ²(ℕ, ℂ)`. -/
local notation "ℓ²" => lp (fun _ : ℕ => ℂ) 2

namespace TopCat

/-- `ℂP^∞ = ℙ(ℓ²)`, lines in `ℓ²` with the quotient topology of `ℓ² ∖ 0`.
See more: Behrens, Topological modular and automorphic forms, Definition 1.2.1.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 4.1.1.
See more: Rezk, Notes on the Hopkins–Miller theorem, §6.1, unnumbered.
Catalogue: ht-def-complex-orientation. -/
def infiniteComplexProjectiveSpace : TopCat.{u} :=
  TopCat.of (ULift.{u} (Quotient (projectivizationSetoid ℂ ℓ²)))

/-- `ℂP¹ ⊆ ℂP^∞`: the lines contained in `span {e₀, e₁}`, with the subspace topology.
See more: Behrens, Topological modular and automorphic forms, Definition 1.2.1.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 4.1.1.
See more: Rezk, Notes on the Hopkins–Miller theorem, §6.1, unnumbered.
Catalogue: ht-def-complex-orientation. -/
def complexProjectiveLine : TopCat.{u} :=
  TopCat.of {L : ULift.{u} (Quotient (projectivizationSetoid ℂ ℓ²)) //
    Projectivization.submodule (L.down : ℙ ℂ ℓ²) ≤
      Submodule.span ℂ {(lp.single 2 0 (1 : ℂ) : ℓ²), (lp.single 2 1 (1 : ℂ) : ℓ²)}}

/-- The inclusion `ι : ℂP¹ → ℂP^∞`.
See more: Behrens, Topological modular and automorphic forms, Definition 1.2.1.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 4.1.1.
See more: Rezk, Notes on the Hopkins–Miller theorem, §6.1, unnumbered.
Catalogue: ht-def-complex-orientation. -/
def complexProjectiveLineIncl : complexProjectiveLine.{u} ⟶ infiniteComplexProjectiveSpace.{u} :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The base point `∗ → ℂP¹`, at `[e₀]`.
See more: Behrens, Topological modular and automorphic forms, Definition 1.2.1.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 4.1.1.
See more: Rezk, Notes on the Hopkins–Miller theorem, §6.1, unnumbered.
Catalogue: ht-def-complex-orientation. -/
def complexProjectiveLineBase : TopCat.of PUnit.{u + 1} ⟶ complexProjectiveLine.{u} :=
  TopCat.ofHom (ContinuousMap.const _ ⟨ULift.up (Projectivization.mk ℂ (lp.single 2 0 (1 : ℂ))
    fun h => one_ne_zero (α := ℂ) (by
      simpa only [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] using
        congrArg (fun v : ℓ² => (v : ℕ → ℂ) 0) h)), by
    rw [Projectivization.submodule_mk]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))⟩)

end TopCat

namespace MultiplicativeCohomologyTheory

variable (E : MultiplicativeCohomologyTheory.{u})

open TopCat in
/-- A *complex orientation* of degree `n`: a reduced class `x ∈ Ẽⁿ(ℂP^∞)` whose restriction to
`ℂP¹` generates `Ẽ*(ℂP¹)` over `E*(∗)`: `a ↦ a · x|ℂP¹`, `Eᵏ(∗) → Ẽᵏ⁺ⁿ(ℂP¹)`, is bijective.
See more: Behrens, Topological modular and automorphic forms, Definition 1.2.1.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 4.1.1.
See more: Rezk, Notes on the Hopkins–Miller theorem, §6.1, unnumbered.
Catalogue: ht-def-complex-orientation. -/
structure ComplexOrientation (n : ℤ) where
  /-- The class `x ∈ Eⁿ(ℂP^∞)`. -/
  cls : (incl.op ⋙ E.A n).obj (op infiniteComplexProjectiveSpace)
  /-- `x` is reduced: it vanishes at the base point. -/
  reduced : ((incl.op ⋙ E.A n).map (complexProjectiveLineBase ≫ complexProjectiveLineIncl).op).hom
    cls = 0
  /-- `a ↦ a · x|ℂP¹` is injective. -/
  injective (k : ℤ) : Function.Injective fun a : E.coeff k =>
    E.mul _ rfl (((incl.op ⋙ E.A k).map c[complexProjectiveLine].op).hom a)
      (((incl.op ⋙ E.A n).map complexProjectiveLineIncl.op).hom cls)
  /-- Every reduced class of `Eᵏ⁺ⁿ(ℂP¹)` is `a · x|ℂP¹`. -/
  surjective (k : ℤ) (z : (incl.op ⋙ E.A (k + n)).obj (op complexProjectiveLine)) :
    ((incl.op ⋙ E.A (k + n)).map complexProjectiveLineBase.op).hom z = 0 → ∃ a : E.coeff k,
      E.mul _ rfl (((incl.op ⋙ E.A k).map c[complexProjectiveLine].op).hom a)
        (((incl.op ⋙ E.A n).map complexProjectiveLineIncl.op).hom cls) = z

/-- `E` is *complex orientable* if it admits a complex orientation (of some degree).
See more: Behrens, Topological modular and automorphic forms, Definition 1.2.1.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 4.1.1.
See more: Rezk, Notes on the Hopkins–Miller theorem, §6.1, unnumbered.
Catalogue: ht-def-complex-orientation. -/
def IsComplexOrientable : Prop := ∃ n : ℤ, Nonempty (E.ComplexOrientation n)

/-- `E` is *complex periodic* if it is weakly 2-periodic and complex orientable.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 4.1.8.
See more: Gepner–Meier, On equivariant topological modular forms, Definition 5.16.
Catalogue: ht-def-complex-periodic-e-ring. -/
def IsComplexPeriodic : Prop := E.IsWeaklyTwoPeriodic ∧ E.IsComplexOrientable

end MultiplicativeCohomologyTheory
