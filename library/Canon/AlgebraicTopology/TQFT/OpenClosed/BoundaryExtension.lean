import Canon.RingTheory.Frobenius.Super
import Canon.AlgebraicTopology.TQFT.OpenClosed.Algebraic
import Mathlib.CategoryTheory.Widesubcategory

open CategoryTheory DirectSum

universe u v w

variable {k : Type w} [Field k] {H : Type u} [Ring H] [Algebra k H] {O : Type v} [Ring O]
  [Algebra k O]

/-- A *boundary extension* of the bulk algebra `(H, C, η)`: a boundary algebra `(O, B, ρ)` with a
degree-zero unital algebra map `e : H → O` (conditions (1.1), (1.3)) whose image is graded-central,
`B(e(φ), ψ) = (-1)^{|φ||ψ|} B(ψ, e(φ))` (1.2), and the topological Cardy constraint
`η(f(ψ₁), f(ψ₂)) = tr[(-1)^F Φ(ψ₁, ψ₂)]`, `Φ(ψ₁, ψ₂)(ψ) = B(B(ψ₁, ψ), ψ₂)`, for the adjoint `f`,
`η(φ, f(ψ)) = ρ(e(φ), ψ)` (2).
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, Definition 5.3.
Catalogue: qt-def-boundary-extension-of-a-bulk-algebra. -/
structure BoundaryExtension (ℋ : ZMod 2 → Submodule k H) [GradedAlgebra ℋ] (n : ZMod 2)
    (η : LinearMap.BilinForm k H) (𝒪 : ZMod 2 → Submodule k O) [GradedAlgebra 𝒪]
    (ρ : LinearMap.BilinForm k O) where
  /-- `(H, C, η)` is a bulk algebra. -/
  bulk : GradedAlgebra.IsFrobeniusSuperalgebra ℋ n η
  /-- `(O, B, ρ)` is a boundary algebra. -/
  boundary : GradedAlgebra.IsSymmetricFrobeniusSuperalgebra 𝒪 ρ
  /-- The extension map `e`, unital and multiplicative. -/
  toAlgHom : H →ₐ[k] O
  map_mem (i : ZMod 2) (φ : H) : φ ∈ ℋ i → toAlgHom φ ∈ 𝒪 i
  supercentral (i j : ZMod 2) (φ : H) (ψ : O) : φ ∈ ℋ i → ψ ∈ 𝒪 j →
    toAlgHom φ * ψ = (-1 : k) ^ (i.val * j.val) • (ψ * toAlgHom φ)
  /-- The adjoint `f : O → H` of `e`. -/
  adjoint : O →ₗ[k] H
  adjoint_spec (φ : H) (ψ : O) : η φ (adjoint ψ) = ρ (toAlgHom φ) ψ
  cardy (ψ₁ ψ₂ : O) : η (adjoint ψ₁) (adjoint ψ₂) =
    LinearMap.trace k O (superParity 𝒪 ∘ₗ LinearMap.mulRight k ψ₂ ∘ₗ LinearMap.mulLeft k ψ₁)

variable {ℋ : ZMod 2 → Submodule k H} [GradedAlgebra ℋ] {n : ZMod 2}
  {η : LinearMap.BilinForm k H} {𝒪 : ZMod 2 → Submodule k O} [GradedAlgebra 𝒪]
  {ρ : LinearMap.BilinForm k O} (E : BoundaryExtension ℋ n η 𝒪 ρ)

namespace BoundaryExtension

/-- The *module product* (outer multiplication) `H × O → O`, `φψ := B(e(φ), ψ)`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, p. 32, prose.
Catalogue: qt-not-module-product-of-a-bulk-algebra-on-a-boundary-extension. -/
def moduleProduct : H →ₗ[k] O →ₗ[k] O := LinearMap.mul k O ∘ₗ E.toAlgHom.toLinearMap

/-- `φψ = e(φ) ψ`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, p. 32, prose.
Catalogue: qt-not-module-product-of-a-bulk-algebra-on-a-boundary-extension. -/
@[simp] lemma moduleProduct_apply (φ : H) (ψ : O) : E.moduleProduct φ ψ = E.toAlgHom φ * ψ := rfl

/-- A *reduction* `O = ⨁_{a,b ∈ Λ} H_ab` (`Λ` finite, each `H_ab ≠ 0`): (0) each `H_ab` contains
the homogeneous components of its elements; (1) `ρ` vanishes on `H_ab × H_cd` unless
`(c, d) = (b, a)`; (2) `B(H_ab × H_bc) ⊆ H_ac` and `B` vanishes on `H_ab × H_cd` for `b ≠ c`;
(3) `e(H) ⊆ ⨁_a H_aa`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, Definition 5.4.
Catalogue: qt-def-reduction-of-a-boundary-extension. -/
structure Reduction (Λ : Type*) [Fintype Λ] [DecidableEq Λ] where
  /-- The summand `H_ab`. -/
  sub : Λ → Λ → Submodule k O
  isInternal : DirectSum.IsInternal fun p : Λ × Λ => sub p.1 p.2
  ne_bot (a b : Λ) : sub a b ≠ ⊥
  decompose_mem (a b : Λ) (i : ZMod 2) (ψ : O) : ψ ∈ sub a b → (decompose 𝒪 ψ i : O) ∈ sub a b
  metric_eq_zero (a b c d : Λ) (ψ₁ ψ₂ : O) : ψ₁ ∈ sub a b → ψ₂ ∈ sub c d → (c, d) ≠ (b, a) →
    ρ ψ₁ ψ₂ = 0
  mul_mem (a b c : Λ) (ψ₁ ψ₂ : O) : ψ₁ ∈ sub a b → ψ₂ ∈ sub b c → ψ₁ * ψ₂ ∈ sub a c
  mul_eq_zero (a b c d : Λ) (ψ₁ ψ₂ : O) : ψ₁ ∈ sub a b → ψ₂ ∈ sub c d → b ≠ c → ψ₁ * ψ₂ = 0
  diagonal (φ : H) : E.toAlgHom φ ∈ ⨆ a, sub a a

/-- A reduction is *trivial* if its label set has exactly one element.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §5, unnumbered.
Catalogue: qt-def-reducible-irreducible-boundary-extension-trivial-reduction. -/
@[nolint unusedArguments]
def Reduction.IsTrivial {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (_R : E.Reduction Λ) : Prop :=
  Fintype.card Λ = 1

/-- `E` is *reducible*: it has a nontrivial reduction.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §5, unnumbered.
Catalogue: qt-def-reducible-irreducible-boundary-extension-trivial-reduction. -/
def IsReducible : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (R : E.Reduction Λ), ¬ R.IsTrivial

/-- `E` is *irreducible*: it is not reducible.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §5, unnumbered.
Catalogue: qt-def-reducible-irreducible-boundary-extension-trivial-reduction. -/
def IsIrreducible : Prop := ¬ E.IsReducible

end BoundaryExtension

/-- A *topological D-brane* of the bulk algebra `(H, C, η)`: an irreducible boundary extension
`(O, B, ρ, e)`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, Definition 5.5.
Catalogue: qt-def-topological-d-brane. -/
structure TopologicalDBrane (ℋ : ZMod 2 → Submodule k H) [GradedAlgebra ℋ] (n : ZMod 2)
    (η : LinearMap.BilinForm k H) where
  /-- The boundary state space `O`. -/
  carrier : Type v
  [ring : Ring carrier]
  [algebra : Algebra k carrier]
  /-- The `ZMod 2`-grading of `O`. -/
  grading : ZMod 2 → Submodule k carrier
  [gradedAlgebra : GradedAlgebra grading]
  /-- The boundary metric `ρ`. -/
  metric : LinearMap.BilinForm k carrier
  /-- The boundary extension `(O, B, ρ, e)` of the bulk algebra. -/
  toBoundaryExtension : BoundaryExtension ℋ n η grading metric
  isIrreducible : toBoundaryExtension.IsIrreducible

attribute [instance] TopologicalDBrane.ring TopologicalDBrane.algebra
  TopologicalDBrane.gradedAlgebra

namespace BoundaryExtension

/-- The boundary extension built from D-branes `D a` (`a ∈ Λ`): a reduction of `E` over `Λ` with
isomorphisms `H_aa ≅ D a` of graded algebras respecting the metrics, such that
`e = Σ_a e^(a)`, i.e. `(H_aa, B(aaa), ρ(aa), e(a)) = D a`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, p. 33–34, prose.
Catalogue: qt-con-boundary-extension-of-the-bulk-theory-built-from-a-chosen-se. -/
structure DBraneReduction {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (D : Λ → TopologicalDBrane.{u, v, w} ℋ n η) extends E.Reduction Λ where
  /-- `H_aa ≅ D a`. -/
  diagEquiv (a : Λ) : sub a a ≃ₗ[k] (D a).carrier
  map_mul (a : Λ) (x y : (D a).carrier) :
    ((diagEquiv a).symm (x * y) : O) = (diagEquiv a).symm x * (diagEquiv a).symm y
  mem_iff (a : Λ) (i : ZMod 2) (x : (D a).carrier) :
    ((diagEquiv a).symm x : O) ∈ 𝒪 i ↔ x ∈ (D a).grading i
  metric_eq (a : Λ) (x y : (D a).carrier) :
    ρ ((diagEquiv a).symm x) ((diagEquiv a).symm y) = (D a).metric x y
  map_ext (φ : H) :
    E.toAlgHom φ = ∑ a, ((diagEquiv a).symm ((D a).toBoundaryExtension.toAlgHom φ) : O)

namespace Reduction

variable {E} {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (R : E.Reduction Λ)

/-- The units `1_a ∈ H_aa`: the even parts of the `H_aa`-components of `1 = e(1)`; `Σ_a 1_a = 1`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §5.1, p. 34, prose.
Catalogue: qt-con-category-of-d-branes. -/
noncomputable def unit : {u : ∀ a, R.sub a a // (∀ a, (u a : O) ∈ 𝒪 0) ∧ ∑ a, (u a : O) = 1} :=
  have h : ∃ μ : ∀ a, R.sub a a, ∑ a, (μ a : O) = 1 := by
    have h1 := R.diagonal 1
    rw [map_one] at h1
    exact (Submodule.mem_iSup_finset_iff_exists_sum (s := Finset.univ) (fun a => R.sub a a) 1).1
      (by simpa using h1)
  ⟨fun a => ⟨decompose 𝒪 (h.choose a : O) 0, R.decompose_mem a a 0 _ (h.choose a).2⟩,
    fun _ => SetLike.coe_mem _, by
      have := congrArg (GradedRing.proj 𝒪 0) h.choose_spec
      simp only [map_sum, GradedRing.proj_apply] at this
      rwa [decompose_of_mem_same 𝒪 SetLike.GradedOne.one_mem] at this⟩

/-- The objects of the category of D-branes of `R`: the labels `a ∈ Λ`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §5.1, p. 34, prose.
Catalogue: qt-con-category-of-d-branes. -/
@[nolint unusedArguments]
def DBrane (_R : E.Reduction Λ) : Type _ := Λ

/-- The category of D-branes: `Hom(a, b) = H_ba`, composition `f ≫ g = B(cba)(g, f)`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §5.1, p. 34, prose.
Catalogue: qt-con-category-of-d-branes. -/
noncomputable instance : Category R.DBrane where
  Hom a b := R.sub b a
  id a := R.unit.1 a
  comp {a b c} f g := ⟨(g : O) * f, R.mul_mem c b a g f g.2 f.2⟩
  id_comp {a b} f := Subtype.ext <| by
    have key (a b : Λ) (f : R.sub b a) : (f : O) * R.unit.1 a = f := by
      conv_rhs => rw [← mul_one (f : O), ← R.unit.2.2, Finset.mul_sum]
      rw [Finset.sum_eq_single a (fun d _ hd => R.mul_eq_zero b a d d _ _ f.2 (R.unit.1 d).2
        (Ne.symm hd)) (by simp)]
    exact key a b f
  comp_id {a b} f := Subtype.ext <| by
    have key (a b : Λ) (f : R.sub b a) : (R.unit.1 b : O) * f = f := by
      conv_rhs => rw [← one_mul (f : O), ← R.unit.2.2, Finset.sum_mul]
      rw [Finset.sum_eq_single b (fun d _ hd => R.mul_eq_zero d d b a _ _ (R.unit.1 d).2 f.2 hd)
        (by simp)]
    exact key a b f
  assoc {a b c d : Λ} (f : R.sub b a) (g : R.sub c b) (h : R.sub d c) :=
    Subtype.ext (mul_assoc (h : O) g f).symm

/-- The category of D-branes is preadditive.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §5.1, p. 34, prose.
Catalogue: qt-con-category-of-d-branes. -/
noncomputable instance : Preadditive R.DBrane where
  homGroup a b := inferInstanceAs (AddCommGroup (R.sub b a))
  add_comp (a b c : Λ) (f f' : R.sub b a) (g : R.sub c b) := Subtype.ext (mul_add (g : O) f f')
  comp_add (a b c : Λ) (f : R.sub b a) (g g' : R.sub c b) := Subtype.ext (add_mul (g : O) g' f)

/-- The category of D-branes is `k`-linear.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §5.1, p. 34, prose.
Catalogue: qt-con-category-of-d-branes. -/
noncomputable instance : Linear k R.DBrane where
  homModule a b := inferInstanceAs (Module k (R.sub b a))
  smul_comp (a b c : Λ) r (f : R.sub b a) (g : R.sub c b) :=
    Subtype.ext (mul_smul_comm r (g : O) f)
  comp_smul (a b c : Λ) (f : R.sub b a) r (g : R.sub c b) :=
    Subtype.ext (smul_mul_assoc r (g : O) f)

/-- The even (degree-zero) morphisms `H_ba⁰ ⊆ Hom(a, b)`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, p. 34, prose.
Catalogue: qt-con-even-subcategory-of-the-category-of-d-branes. -/
def evenMorphisms : MorphismProperty R.DBrane := fun (a b : Λ) (f : R.sub b a) => (f : O) ∈ 𝒪 0

/-- Identities are even and composites of even morphisms are even.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, p. 34, prose.
Catalogue: qt-con-even-subcategory-of-the-category-of-d-branes. -/
instance : R.evenMorphisms.IsMultiplicative where
  id_mem a := R.unit.2.1 a
  comp_mem f g hf hg := by
    have := SetLike.GradedMul.mul_mem hg hf
    rwa [add_zero] at this

/-- The even subcategory: all D-branes, with the even morphisms.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, p. 34, prose.
Catalogue: qt-con-even-subcategory-of-the-category-of-d-branes. -/
abbrev EvenDBrane : Type _ := WideSubcategory R.evenMorphisms

end Reduction

end BoundaryExtension

namespace OpenSectorAlgebra

variable {K : Type w} [Field K] {B₀ : Type v}

/-- The linear category of boundary conditions of a 2d open-closed theory: the D-branes `β`, with
`Hom(β₀, β₁) = O_{β₀β₁}` (the interval, `β₀` at `0`), composing by the open product.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, §5.1, p. 32.
Catalogue: qt-def-open-closed-topological-field-theory-boundary-category. -/
@[nolint unusedArguments]
def BoundaryCategory (_A : OpenSectorAlgebra.{u} K B₀) : Type v := B₀

variable (A : OpenSectorAlgebra.{u} K B₀)

/-- Composition `O_ab × O_bc → O_ac`, `(ψ₁, ψ₂) ↦ ψ₁ ψ₂`; identities `1_a`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, §5.1, p. 32.
Catalogue: qt-def-open-closed-topological-field-theory-boundary-category. -/
instance : Category.{u} A.BoundaryCategory where
  Hom a b := A.O a b
  id a := A.one a
  comp {a b c} ψ₁ ψ₂ := A.mul a b c ψ₁ ψ₂
  id_comp f := A.one_mul _ _ f
  comp_id f := A.mul_one _ _ f
  assoc f g h := A.mul_assoc _ _ _ _ f g h

/-- The boundary category is preadditive.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, §5.1, p. 32.
Catalogue: qt-def-open-closed-topological-field-theory-boundary-category. -/
instance : Preadditive A.BoundaryCategory where
  homGroup a b := A.addCommGroup a b
  add_comp (P Q R : B₀) f f' g := LinearMap.map_add₂ (A.mul P Q R) f f' g
  comp_add (P Q R : B₀) f g g' := (A.mul P Q R f).map_add g g'

/-- The boundary category is `K`-linear.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, §5.1, p. 32.
Catalogue: qt-def-open-closed-topological-field-theory-boundary-category. -/
instance : Linear K A.BoundaryCategory where
  homModule a b := A.module a b
  smul_comp (P Q R : B₀) r f g := LinearMap.map_smul₂ (A.mul P Q R) r f g
  comp_smul (P Q R : B₀) f r g := (A.mul P Q R f).map_smul r g

end OpenSectorAlgebra
