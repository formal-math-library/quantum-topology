/-
Tests of completed tensor powers, the adjoint action, the clasp and ribbon elements, core
subalgebras, clasp forms and twist forms over a power series ring.
-/
import Canon.Hadic.Core
import Canon.Hadic.Basic.Sanity
import Canon.Hadic.Convergent.Sanity
import Canon.Hadic.Quasitriangular.Sanity
import Canon.Hadic.Core.Witnesses.Quad
import Canon.Hadic.Core.Witnesses.Shifted
import Canon.Hadic.Core.Witnesses.WeightedBasis
import Canon.Hadic.Core.Witnesses.WeightedCore
import Canon.Hadic.Core.Witnesses.WeightedForm
import Canon.Hopf.Clasp
import Canon.Lemmas.Hopf.Adjoint
import Canon.Lemmas.Hopf.AdjointModuleAlgebra
import Canon.Lemmas.Hopf.RibbonFormula
import Canon.Lemmas.Hopf.RibbonInverseFormula
import Canon.Lemmas.Hopf.NicholsTwoRibbon
import Canon.Lemmas.Hadic.NicholsTwo
import Canon.Lemmas.Hadic.ClaspFormExists
import Canon.Lemmas.Hadic.DrinfeldGroupLike
import Canon.Lemmas.Hadic.GroupDouble
import Canon.Lemmas.Hadic.GroupDoubleCore
import Canon.Lemmas.Hadic.GroupDoubleOfGroup
import Canon.Lemmas.Hadic.Linear
import Canon.Lemmas.Hadic.QuadFun
import Canon.Lemmas.Hadic.QuadRibbon
import Canon.Lemmas.Hadic.Slice
import Canon.Lemmas.Hadic.Sum
import Canon.Lemmas.Hadic.TensorBasis
import Canon.Lemmas.Hadic.TensorInjective
import Canon.Lemmas.Hopf.DoubleOfGroup.Braided
import Canon.Lemmas.Hadic.TensorPower
import Canon.Lemmas.Hadic.TensorPowerSucc
import Canon.Lemmas.Hadic.VanishingSteps
import Canon.Lemmas.Hadic.QuadBot
import Canon.Lemmas.Hadic.RibbonLaws
import Canon.Lemmas.QuantumGroup.UhKillingRibbon
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixRibbon
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.QuantumGroup.UhCartan.Sanity
import Canon.Lemmas.Hadic.UniversalInvariantCurl
import Canon.Lemmas.QuantumGroup.RMatrix.WordIndependence
import Canon.QuantumGroup.UhInvariant
import Canon.QuantumGroup.UhRibbonElement.Sanity

/-!
# Tests for `Canon.Hadic.Core`

* Completed tensor powers: completeness, convergence of Cauchy sequences of tensors, density of
  the pure tensors, the powers of orders `0`, `1` and `2` (the ground ring, the completion, the
  completed tensor product) and the power of order `n + 1` as the completed tensor product of
  the power of order `n` with the algebra; the polynomial ring, whose completed power of order
  `1` is larger than the tensor power.  The maps and the forms on pure tensors, their
  functoriality, the map `f ⊗̂ f` in order `2`, the form of a convergent sum of pure tensors.
  For an algebra with a topological basis: the tensors of members of the basis are a topological
  basis of each completed power, the coordinates are the tensors of the coordinate forms, the
  completed powers are topologically free, and an injection of topologically free algebras
  induces injections of the completed powers.
  In order `2`, the map induced by the antipode of a topological Hopf algebra fixes the
  universal R-matrix.
* The adjoint action, the clasp element, the ribbon element and its inverse: their values on
  pure tensors and on convergent sums, primitive and group-like elements, and the comparison
  with the algebraic notions `Hopf.adjoint`, `Hopf.claspElement` and `Hopf.IsRibbonElement` for
  a Hopf algebra over `k⟦X⟧`: the formula `∑ S(R₁) g R₂` gives the ribbon element back, the
  formula `∑ R₂ g R₁` its inverse.
  For such a Hopf algebra the adjoint action is an action, it respects products, and its
  invariant elements are the central ones.
* Nichols' Hopf algebra `E(2)`, which is not commutative and whose balanced element is not
  central: the two formulas give `1 - s xy` and `1 + s xy`, the first is a ribbon element in
  the sense of `Hopf.IsRibbonElement`, and the order of the factors matters.
* The ribbon element of `U_h(𝔤)`: the same along every longest word, the universal invariant of
  the arc with one curl, a ribbon element over a field, in type `A₁` the element
  `slTwoRibbonElement` with the value `e^{-3h/4}` on the vector representation.
* Clasp forms and twist forms: duality with the two families, uniqueness, the formulas
  `x = ∑ L(x, c'(i)) c''(i)` and `y = ∑ L(c''(i), y) c'(i)`, non-degeneracy of the
  clasp form in its first argument; the ribbon element and its inverse lie in the closure of a
  core subalgebra; the two families of a twist form present the clasp element; the twist forms
  `T₊` and `T₋` are the pairings with the ribbon element and its inverse, each is unique, and
  their values on the first family are the coefficients of the ribbon element and of its
  inverse (for a pure two-tensor `a ⊗̂ b` those of `S(a) g b` and of `b g a`; for a ribbon
  element in the sense of `Hopf.IsRibbonElement` those of that element and of its inverse).
* Independence of choices: in a topologically free algebra, two presentations of the clasp
  element give one clasp form and the same twist forms.  On the double of a finite group the
  twist forms are traces and are invariant under the adjoint action (Lemma 2.19 (b)).
* Topological ribbon Hopf algebras, with the source's axioms of a ribbon element `r` (central,
  invertible, `r² = u S(u)` for the Drinfeld element `u = ∑ S(R₂) R₁`) and the balanced element
  `g = u r⁻¹`: the formula `∑ S(R₁) g R₂` gives `r` and the formula `∑ R₂ g R₁` gives `r⁻¹`, so
  that the twist forms of a core subalgebra are `T₊(y) = ⟨r, y⟩` and `T₋(y) = ⟨r⁻¹, y⟩`.
  Conversely, from the laws of the balanced element alone the formula gives a central element
  fixed by the antipode whose square is `u S(u)`.  When the counit of the balanced element is
  `1`, the clasp form pairs the unit with the counit and both twist forms take the value `1` at
  the unit.
* Topological Hopf subalgebras, presentations and core subalgebras: what each clause gives (no
  `h`-torsion, the coproduct of the subalgebra seen through linear forms, uniqueness of the
  presented clasp element and its agreement with `Hopf.claspElement`, stability under
  conjugation by group-like units and under commutators with primitive elements).
  What the source draws from the clauses: the presented clasp element lies in the closure of
  `B ⊗ B`; the closure of a core subalgebra is stable under the adjoint action and under the
  antipode, so that it contains `S(g)`; the two-tensor `(S ⊗̂ id)(R)` lies in the closure of
  `B ⊗ B`.
  The presented clasp element also lies in the images of `B ⊗̂ A` and of `A ⊗̂ B`.
* The functions on `ℤ/2 × ℤ/2`: the whole algebra as a core subalgebra with its clasp form,
  the only one, which pairs the unit with the counit on either side, and its twist forms, which
  coincide, and what fails: a subalgebra that is not stable under the coproduct, a mismatched
  pair of families, the trivial two-tensor in the place of the universal R-matrix.
  With a multiplication operator in the place of the antipode, the presentation of the clasp
  element shows that the antipode acts on its first factor.
* The double `D(G)` of a finite group: a core subalgebra of itself, with its clasp element, its
  clasp form `⟨x, y⟩ = ∑ x(a, b) y(b⁻¹, a⁻¹)`, its ribbon element `∑ δ_a a⁻¹` and the two twist
  forms `T₊(y) = ∑ y(a, a⁻¹)` and `T₋(y) = ∑ y(a, a)`, which differ as soon as some element of
  `G` is not its own inverse, as in the symmetric group on three letters.
  With a group element `g` of `G` in the place of the balanced element, the twist form `T₋` is
  `y ↦ ∑ y(a, a⁻¹ g a²)`, the pairing with `∑ x g δ_x`: the element `g` stands between the two
  factors of the universal R-matrix.
  With the family `-c''` in the place of `c''` there is no twist form: the two families of a
  twist form present the clasp element.
* The clauses on the antipode: for a bijective antipode they say that the antipode and its
  inverse map the subalgebra into itself; a proper topological Hopf subalgebra, the functions
  on a quotient group; maps in the place of the antipode for which each of the clauses fails.
* The operations of the example on `ℤ/2 × ℤ/2` are those of a quasitriangular topological Hopf
  algebra: the antipode and the universal R-matrix.  A coproduct for which the scalars are not
  stable under the adjoint action.
* The core subalgebra depends on the universal R-matrix: the adjoint action of the functions on
  `ℤ/2 × ℤ/2` is `a ▷ x = ε(a) x`; with the trivial two-tensor the scalars are a core
  subalgebra, a proper one, and with the R-matrix of the bicharacter they are not.
* Infinite families: a presentation of a clasp element by two infinite topological bases of a
  subalgebra that tend to `0` in the algebra; a topological basis that does not tend to `0` in
  the algebra, and a family that tends to `0` and is not a topological basis, present no clasp
  element.  The subalgebra of the presentation is a core subalgebra that is not closed: its
  balanced element lies in its closure and not in it, and its two-tensor lies in the closure of
  the span of its tensors and not in its completed tensor square.  For its inclusion, the map
  of completed tensor powers of order `2` on tensors of members of the basis, an element outside
  the range of this map, and the values of two forms of order `2` on that element.
* The clasp form and the twist forms of that core subalgebra: the values of the clasp form on
  the balanced element, which lies outside the subalgebra, and the members of the basis; the
  formulas `∑ S(R₁) g R₂` and `∑ R₂ g R₁` both give the balanced element; the values of the
  twist form of either sign on the members of the basis.
* The scalars in the functions on `ℤ/2 × ℤ/2`, for a two-tensor `R` with `R₂₁ R = 1`: they
  satisfy every clause of a core subalgebra but the two on `R` and on the balanced element,
  which fail for `R = s ⊗̂ s` and for `g = s`, where `s(a) = (-1)^(a₁ a₂)`.
* Existence: for a presentation of the clasp element the clasp form and the twist forms exist
  exactly when the coordinates in the second family are unique on the closure of the subalgebra.
  A core subalgebra of a topological ribbon Hopf algebra in which they are not, so that it has no
  twist form.
-/

namespace Hadic.CoreSanity

open PowerSeries TensorProduct

universe u v

variable (k : Type v) [CommRing k] {A : Type u} [Ring A] [Algebra k⟦X⟧ A]

/-! ### Completed tensor powers -/

section Power

variable {A' A'' : Type*} [Ring A'] [Algebra k⟦X⟧ A'] [Ring A''] [Algebra k⟦X⟧ A'']

/-- A completed tensor power is separated and complete. -/
theorem completedPower_isAdicComplete (n : ℕ) :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (completedPower k A n) :=
  inferInstance

/-- The images of the pure tensors `x₁ ⊗ ⋯ ⊗ xₙ` are dense in the completed tensor power: two
linear maps into a separated module that agree on them are equal. -/
theorem completedPower_linearMap_ext {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) N] {n : ℕ}
    {f g : completedPower k A n →ₗ[k⟦X⟧] N}
    (h : ∀ x : Fin n → A, f (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) =
      g (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x))) : f = g := by
  refine completion_linearMap_ext k fun s => ?_
  induction s using PiTensorProduct.induction_on with
  | smul_tprod r x => rw [map_smul, map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The completed tensor power of order `0` is the ground ring: each of its elements is a
scalar. -/
theorem completedPower_zero (z : completedPower k A 0) :
    ∃ c : k⟦X⟧, z = algebraMap k⟦X⟧ (completedPower k A 0) c := by
  have : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (⨂[k⟦X⟧] _ : Fin 0, A) :=
    isAdicComplete_of_linearEquiv X
      (PiTensorProduct.isEmptyEquiv (R := k⟦X⟧) (s := fun _ : Fin 0 => A) (Fin 0)).symm
  obtain ⟨s, rfl⟩ := toCompletion_surjective k (S := ⨂[k⟦X⟧] _ : Fin 0, A) z
  refine ⟨PiTensorProduct.isEmptyEquiv (Fin 0) s, ?_⟩
  rw [← AlgHom.commutes (toCompletion k (⨂[k⟦X⟧] _ : Fin 0, A))]
  congr 1
  apply (PiTensorProduct.isEmptyEquiv (R := k⟦X⟧) (s := fun _ : Fin 0 => A) (Fin 0)).injective
  rw [Algebra.algebraMap_eq_smul_one, map_smul, PiTensorProduct.one_def]
  simp

/-- The completed tensor power of order `1` is the completion of `A`: there is an isomorphism of
algebras between them that sends the image of the pure tensor `x` to the image of `x`. -/
theorem completedPower_one :
    ∃ e : completedPower k A 1 ≃ₐ[k⟦X⟧] completion k A, ∀ x : Fin 1 → A,
      e (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) = toCompletion k A (x 0) :=
  ⟨completionPiTensorOneEquiv k A, completionPiTensorOneEquiv_tprod k A⟩

/-- For an algebra `A` that is separated and complete, the completed tensor power of order `1`
is `A` itself: there is an isomorphism of algebras sending the image of the pure tensor `x` to
`x`. -/
theorem completedPower_one_of_isAdicComplete [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] :
    ∃ e : completedPower k A 1 ≃ₐ[k⟦X⟧] A, ∀ x : Fin 1 → A,
      e (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) = x 0 :=
  ⟨(completionPiTensorOneEquiv k A).trans (toCompletionEquiv k A).symm, fun x => by
    rw [AlgEquiv.trans_apply, completionPiTensorOneEquiv_tprod]
    exact (toCompletionEquiv k A).symm_apply_apply (x 0)⟩

/-- The completed tensor power of order `2` is the completed tensor product `A ⊗̂ A`: there is
an isomorphism of algebras between them that sends the image of `x₀ ⊗ x₁` to `x₀ ⊗̂ x₁`. -/
theorem completedPower_two :
    ∃ e : completedPower k A 2 ≃ₐ[k⟦X⟧] completedTensor k A A, ∀ x : Fin 2 → A,
      e (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) = tmul k (x 0) (x 1) :=
  ⟨completionPiTensorTwoEquiv k A, completionPiTensorTwoEquiv_tprod k A⟩

/-- The completed tensor power of order `n + 1` is the completed tensor product of the completed
tensor power of order `n` with `A`, so that the powers formed in one step are those formed one
factor at a time: there is an isomorphism of algebras between them that sends
`(x₁ ⊗ ⋯ ⊗ xₙ) ⊗̂ a` to the image of `x₁ ⊗ ⋯ ⊗ xₙ ⊗ a`. -/
theorem completedPower_succ (n : ℕ) :
    ∃ e : completedTensor k (completedPower k A n) A ≃ₐ[k⟦X⟧] completedPower k A (n + 1),
      ∀ (x : Fin n → A) (a : A),
        e (tmul k (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) a) =
          toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ (Fin.snoc x a : Fin (n + 1) → A)) :=
  ⟨completionPiTensorSuccEquiv k A n, completionPiTensorSuccEquiv_tmul k A n⟩

/-- The map of completed tensor powers induced by `f` sends the image of `x₁ ⊗ ⋯ ⊗ xₙ` to the
image of `f x₁ ⊗ ⋯ ⊗ f xₙ`. -/
theorem completedPowerMap_tprod (n : ℕ) (f : A →ₗ[k⟦X⟧] A') (x : Fin n → A) :
    completedPowerMap k n f (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => f (x i)) := by
  rw [completedPowerMap, completionLinearMap_toCompletion, PiTensorProduct.map_tprod]

/-- The map of completed tensor powers induced by the identity is the identity. -/
theorem completedPowerMap_id (n : ℕ) :
    completedPowerMap k n (LinearMap.id : A →ₗ[k⟦X⟧] A) = LinearMap.id :=
  completedPower_linearMap_ext k fun x => by rw [completedPowerMap_tprod]; rfl

/-- The map of completed tensor powers induced by a composite is the composite of the induced
maps. -/
theorem completedPowerMap_comp (n : ℕ) (g : A' →ₗ[k⟦X⟧] A'') (f : A →ₗ[k⟦X⟧] A') :
    completedPowerMap k n (g ∘ₗ f) = completedPowerMap k n g ∘ₗ completedPowerMap k n f :=
  completedPower_linearMap_ext k fun x => by
    rw [LinearMap.comp_apply, completedPowerMap_tprod, completedPowerMap_tprod,
      completedPowerMap_tprod]
    rfl

/-- The map of completed tensor powers induced by an algebra map is multiplicative: on the
images of pure tensors it is the map of completions induced by the algebra map `f ⊗ ⋯ ⊗ f`. -/
theorem completedPowerMap_mul_tprod (n : ℕ) (f : A →ₐ[k⟦X⟧] A') (x y : Fin n → A) :
    completedPowerMap k n f.toLinearMap
        (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x) *
          toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ y)) =
      completedPowerMap k n f.toLinearMap (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) *
        completedPowerMap k n f.toLinearMap (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ y)) := by
  rw [← map_mul, PiTensorProduct.tprod_mul_tprod, completedPowerMap_tprod, completedPowerMap_tprod,
    completedPowerMap_tprod, ← map_mul, PiTensorProduct.tprod_mul_tprod]
  congr 2
  funext i
  exact map_mul f (x i) (y i)

/-- The map of completed tensor powers induced by a linear map with a linear retraction, such
as the inclusion of a direct summand, is injective. -/
theorem completedPowerMap_injective_of_comp_eq_id (n : ℕ) (f : A →ₗ[k⟦X⟧] A')
    (g : A' →ₗ[k⟦X⟧] A) (h : g ∘ₗ f = LinearMap.id) :
    Function.Injective (completedPowerMap k n f) :=
  Function.LeftInverse.injective (g := completedPowerMap k n g) fun z => by
    rw [← LinearMap.comp_apply, ← completedPowerMap_comp, h, completedPowerMap_id,
      LinearMap.id_apply]

/-- In order `0` the induced map does not depend on the linear map: it fixes the scalars. -/
theorem completedPowerMap_zero_algebraMap (f : A →ₗ[k⟦X⟧] A') (c : k⟦X⟧) :
    completedPowerMap k 0 f (algebraMap k⟦X⟧ (completedPower k A 0) c) =
      algebraMap k⟦X⟧ (completedPower k A' 0) c := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
    ← map_one (toCompletion k (⨂[k⟦X⟧] _ : Fin 0, A)), PiTensorProduct.one_def,
    completedPowerMap_tprod, ← map_one (toCompletion k (⨂[k⟦X⟧] _ : Fin 0, A')),
    PiTensorProduct.one_def]
  congr 3
  funext i
  exact i.elim0

/-- In positive order the map induced by the zero map is zero. -/
theorem completedPowerMap_succ_zero (n : ℕ) :
    completedPowerMap k (n + 1) (0 : A →ₗ[k⟦X⟧] A') = 0 :=
  completedPower_linearMap_ext k fun x => by
    rw [completedPowerMap_tprod, LinearMap.zero_apply]
    have h : (PiTensorProduct.tprod k⟦X⟧ fun i : Fin (n + 1) => (0 : A →ₗ[k⟦X⟧] A') (x i)) = 0 :=
      (PiTensorProduct.tprod k⟦X⟧).map_coord_zero (0 : Fin (n + 1)) rfl
    rw [h, map_zero]

/-- In order `2` the map of completed tensor powers induced by an algebra map `f` is the map
`f ⊗̂ f` of completed tensor products: linear maps from the powers to the completed tensor
products that send the image of `x₀ ⊗ x₁` to `x₀ ⊗̂ x₁` intertwine the two. -/
theorem completedPowerMap_two (f : A →ₐ[k⟦X⟧] A')
    (e : completedPower k A 2 →ₗ[k⟦X⟧] completedTensor k A A)
    (e' : completedPower k A' 2 →ₗ[k⟦X⟧] completedTensor k A' A')
    (he : ∀ x : Fin 2 → A,
      e (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) = tmul k (x 0) (x 1))
    (he' : ∀ x : Fin 2 → A',
      e' (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) = tmul k (x 0) (x 1))
    (z : completedPower k A 2) :
    e' (completedPowerMap k 2 f.toLinearMap z) = completedTensorMap k f f (e z) := by
  have h : e' ∘ₗ completedPowerMap k 2 f.toLinearMap =
      (completedTensorMap k f f).toLinearMap ∘ₗ e :=
    completedPower_linearMap_ext k fun x => by
      rw [LinearMap.comp_apply, completedPowerMap_tprod, he', LinearMap.comp_apply, he]
      exact (completedTensorMap_tmul k f f (x 0) (x 1)).symm
  exact LinearMap.congr_fun h z

/-- The form `f₁ ⊗̂ ⋯ ⊗̂ fₙ` sends the image of `x₁ ⊗ ⋯ ⊗ xₙ` to the product of the `fᵢ xᵢ`. -/
theorem completedPowerForm_tprod {n : ℕ} (f : Fin n → A →ₗ[k⟦X⟧] k⟦X⟧) (x : Fin n → A) :
    completedPowerForm k f (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) = ∏ i, f i (x i) := by
  rw [completedPowerForm, completionLinearLift_toCompletion, PiTensorProduct.lift.tprod]
  simp

/-- In order `0` the form is the identity of the ground ring on scalars. -/
theorem completedPowerForm_zero_algebraMap (f : Fin 0 → A →ₗ[k⟦X⟧] k⟦X⟧) (c : k⟦X⟧) :
    completedPowerForm k f (algebraMap k⟦X⟧ (completedPower k A 0) c) = c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul,
    ← map_one (toCompletion k (⨂[k⟦X⟧] _ : Fin 0, A)), PiTensorProduct.one_def,
    completedPowerForm_tprod]
  simp

/-- In order `1` the form `f` sends the image of `x` to `f x`. -/
theorem completedPowerForm_one (f : A →ₗ[k⟦X⟧] k⟦X⟧) (x : A) :
    completedPowerForm k (fun _ : Fin 1 => f)
      (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => x)) = f x := by
  rw [completedPowerForm_tprod]
  simp

/-- In order `2` the form `f ⊗̂ g` sends the image of `x ⊗ y` to `f x * g y`: the slots are
taken in their order. -/
theorem completedPowerForm_two (f g : A →ₗ[k⟦X⟧] k⟦X⟧) (x y : A) :
    completedPowerForm k ![f, g] (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ ![x, y])) =
      f x * g y := by
  rw [completedPowerForm_tprod]
  simp

/-- The form `f₁ ⊗̂ ⋯ ⊗̂ fₙ` composed with the map of completed tensor powers induced by `g` is
the form `(f₁ ∘ g) ⊗̂ ⋯ ⊗̂ (fₙ ∘ g)`. -/
theorem completedPowerForm_comp_completedPowerMap {n : ℕ} (f : Fin n → A' →ₗ[k⟦X⟧] k⟦X⟧)
    (g : A →ₗ[k⟦X⟧] A') :
    completedPowerForm k f ∘ₗ completedPowerMap k n g =
      completedPowerForm k fun i => f i ∘ₗ g :=
  completedPower_linearMap_ext k fun x => by
    rw [LinearMap.comp_apply, completedPowerMap_tprod, completedPowerForm_tprod,
      completedPowerForm_tprod]
    rfl

/-- A form with a zero factor is zero. -/
theorem completedPowerForm_eq_zero {n : ℕ} (f : Fin n → A →ₗ[k⟦X⟧] k⟦X⟧) (i : Fin n)
    (hi : f i = 0) : completedPowerForm k f = 0 :=
  completedPower_linearMap_ext k fun x => by
    rw [completedPowerForm_tprod, LinearMap.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; rfl)

/-- The form `f₁ ⊗̂ ⋯ ⊗̂ fₙ` of a convergent sum of pure tensors is the sum of the products of the
values of the forms, as when the forms are applied to a universal invariant given by such a
sum. -/
theorem completedPowerForm_hasSum {n : ℕ} (f : Fin n → A →ₗ[k⟦X⟧] k⟦X⟧) {ι : Type*}
    {x : ι → Fin n → A} {z : completedPower k A n}
    (hz : HasSum k (fun i => toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ (x i))) z) :
    HasSum k (fun i => ∏ j, f j (x i j)) (completedPowerForm k f z) := by
  have h := hz.map k (completedPowerForm k f)
  have e : (fun i => completedPowerForm k f
      (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ (x i)))) = fun i => ∏ j, f j (x i j) :=
    funext fun i => completedPowerForm_tprod k f (x i)
  rwa [e] at h

/-- Cauchy sequences of tensors converge in the completed tensor power: if `s m' - s m` is
divisible by `hᵐ` whenever `m ≤ m'`, then some element of the completed power has, for every
`m`, the class of `s m` modulo `hᵐ`. -/
theorem exists_completedPower_of_compatible (n : ℕ) (s : ℕ → ⨂[k⟦X⟧] _ : Fin n, A)
    (hs : ∀ m m' : ℕ, m ≤ m' → ∃ y : ⨂[k⟦X⟧] _ : Fin n, A, s m' - s m = (X ^ m : k⟦X⟧) • y) :
    ∃ x : completedPower k A n,
      ∀ m : ℕ, x.1 m = Ideal.Quotient.mk (powIdeal k (⨂[k⟦X⟧] _ : Fin n, A) m) (s m) :=
  exists_completion_apply_eq_mk k _ s hs

/-- The completed tensor power is larger than the tensor power.  In the polynomial ring
`k⟦X⟧[T]` over a nonzero ring `k` the partial sums of `∑ hⁱ Tⁱ` converge in the completed power
of order `1`, and their limit is not the image of a tensor. -/
theorem exists_completedPower_polynomial_notMem_range [Nontrivial k] :
    ∃ x : completedPower k (Polynomial k⟦X⟧) 1,
      (∀ m : ℕ, x.1 m = Ideal.Quotient.mk (powIdeal k (⨂[k⟦X⟧] _ : Fin 1, Polynomial k⟦X⟧) m)
        (∑ i ∈ Finset.range m, (X ^ i : k⟦X⟧) •
          PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => (Polynomial.X : Polynomial k⟦X⟧) ^ i)) ∧
      x ∉ Set.range (toCompletion k (⨂[k⟦X⟧] _ : Fin 1, Polynomial k⟦X⟧)) := by
  obtain ⟨x, hx⟩ := exists_completedPower_of_compatible k 1
    (fun m => ∑ i ∈ Finset.range m, (X ^ i : k⟦X⟧) •
      PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => (Polynomial.X : Polynomial k⟦X⟧) ^ i)
    fun m m' hmm' => exists_partialSum_sub (X : k⟦X⟧) _ hmm'
  refine ⟨x, hx, ?_⟩
  rintro ⟨t, rfl⟩
  obtain ⟨m, hm⟩ := exists_not_exists_polynomial_sub_sum_eq_smul
    (piTensorOneEquiv k (Polynomial k⟦X⟧) t)
  refine hm ?_
  obtain ⟨y, hy⟩ := (mem_powIdeal k _).1 (Ideal.Quotient.eq.1 (hx m))
  refine ⟨piTensorOneEquiv k (Polynomial k⟦X⟧) y, ?_⟩
  have h2 := congrArg (piTensorOneEquiv k (Polynomial k⟦X⟧)) hy
  rw [map_smul, map_sub, map_sum] at h2
  rw [h2]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, piTensorOneEquiv_tprod]

/-- The tensors `e(p₁) ⊗ ⋯ ⊗ e(pₙ)` of the members of a topological basis `e` of `A` form a
topological basis of the completed tensor power `A^{⊗̂ n}`. -/
theorem completedPower_isTopologicalBasis {ι : Type*} {e : ι → A} (he : IsTopologicalBasis k e)
    (n : ℕ) :
    IsTopologicalBasis k fun p : Fin n → ι =>
      (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => e (p i)) : completedPower k A n) :=
  he.tprod n

/-- For a topological basis `e` of `A`, the completed tensor power `A^{⊗̂ n}` has a topological
basis indexed by the families `p` of `n` indices, whose member at `p` is the image of the tensor
`e(p₁) ⊗ ⋯ ⊗ e(pₙ)`. -/
theorem exists_completedPower_isTopologicalBasis {ι : Type*} {e : ι → A}
    (he : IsTopologicalBasis k e) (n : ℕ) :
    ∃ b : (Fin n → ι) → completedPower k A n,
      (∀ p, b p = toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => e (p i))) ∧
        IsTopologicalBasis k b :=
  ⟨_, fun _ => rfl, completedPower_isTopologicalBasis k he n⟩

/-- The coordinates in the basis of the tensors `e(p₁) ⊗ ⋯ ⊗ e(pₙ)` are the values of the forms
`e*(p₁) ⊗̂ ⋯ ⊗̂ e*(pₙ)`, where `e*(i)` is the `i`-th coordinate in the basis `e`. -/
theorem completedPowerForm_coord {ι : Type*} {e : ι → A} (he : IsTopologicalBasis k e) (n : ℕ)
    (z : completedPower k A n) (p : Fin n → ι) :
    completedPowerForm k (fun i => LinearMap.proj (p i) ∘ₗ he.coord) z =
      (completedPower_isTopologicalBasis k he n).coord z p :=
  (he.coord_tprod n z p).symm

/-- The forms `f₁ ⊗̂ ⋯ ⊗̂ fₙ` separate the elements of a completed tensor power of an algebra
with a topological basis. -/
theorem completedPower_eq_zero_of_completedPowerForm_eq_zero {ι : Type*} {e : ι → A}
    (he : IsTopologicalBasis k e) {n : ℕ} {z : completedPower k A n}
    (h : ∀ f : Fin n → A →ₗ[k⟦X⟧] k⟦X⟧, completedPowerForm k f z = 0) : z = 0 :=
  he.eq_zero_of_forall_powerForm_eq_zero fun _ => h _

/-- A completed tensor power of a topologically free algebra is topologically free. -/
theorem completedPower_isTopologicallyFree (hA : IsTopologicallyFree k A) (n : ℕ) :
    IsTopologicallyFree k (completedPower k A n) := by
  obtain ⟨s, hs⟩ := hA
  exact isTopologicallyFree_of_isTopologicalBasis k (hs.tprod n)

/-- The map of completed tensor powers induced by an injective linear map between topologically
free algebras is injective, as in Proposition 2.3 of the source for completed tensor
products. -/
theorem completedPowerMap_injective (hA : IsTopologicallyFree k A)
    (hA' : IsTopologicallyFree k A') (f : A →ₗ[k⟦X⟧] A') (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (completedPowerMap k n f) :=
  completionLinearMap_piTensorMap_injective k hA hA' f hf n

/-- For a subalgebra `B` of `A`, both topologically free, the completed tensor power `B^{⊗̂ n}`
embeds into `A^{⊗̂ n}`: the map induced by the inclusion is injective. -/
theorem completedPowerMap_val_injective (hA : IsTopologicallyFree k A) (B : Subalgebra k⟦X⟧ A)
    (hB : IsTopologicallyFree k B) (n : ℕ) :
    Function.Injective (completedPowerMap k n B.val.toLinearMap) :=
  completedPowerMap_injective k hB hA _ Subtype.val_injective n

end Power

/-! ### The adjoint action -/

section Adjoint

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- If `Δ x = a ⊗̂ b`, then `x ▷ y = a y S(b)`. -/
theorem adjoint_of_comul_eq_tmul (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (S : A →ₗ[k⟦X⟧] A)
    {x a b : A} (hx : Δ x = tmul k a b) (y : A) : adjoint k Δ S x y = a * y * S b := by
  rw [adjoint, hx, completionLinearLift_lift_tmul]
  rfl

/-- If `Δ x = ∑ aᵢ ⊗̂ bᵢ`, a sum that converges in the completed tensor square, then
`x ▷ y = ∑ aᵢ y S(bᵢ)`, the sum converging in the algebra. -/
theorem adjoint_hasSum (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (S : A →ₗ[k⟦X⟧] A) {ι : Type*}
    {x : A} {a b : ι → A} (hx : HasSum k (fun i => tmul k (a i) (b i)) (Δ x)) (y : A) :
    HasSum k (fun i => a i * y * S (b i)) (adjoint k Δ S x y) := by
  have h := hx.map k (completionLinearLift k
    (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ y) S)))
  have he : (fun i => a i * y * S (b i)) = fun i => completionLinearLift k
      (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ y) S))
        (tmul k (a i) (b i)) := by
    funext i
    rw [completionLinearLift_lift_tmul]
    rfl
  rw [he]
  exact h

/-- A primitive element, with `Δ x = x ⊗̂ 1 + 1 ⊗̂ x`, `S(x) = -x` and `S(1) = 1`, acts by the
commutator. -/
theorem adjoint_of_primitive (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (S : A →ₗ[k⟦X⟧] A)
    {x : A} (hx : Δ x = tmul k x 1 + tmul k 1 x) (hS : S x = -x) (hS1 : S 1 = 1) (y : A) :
    adjoint k Δ S x y = x * y - y * x := by
  rw [adjoint, hx, map_add, completionLinearLift_lift_tmul, completionLinearLift_lift_tmul]
  change x * y * S 1 + 1 * y * S x = x * y - y * x
  rw [hS, hS1, mul_one, one_mul, mul_neg, sub_eq_add_neg]

/-- A group-like element, with `Δ g = g ⊗̂ g`, acts by `y ↦ g y S(g)`: by conjugation when
`S(g)` is the inverse of `g`. -/
theorem adjoint_of_groupLike (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (S : A →ₗ[k⟦X⟧] A)
    {g : Aˣ} (hg : Δ g = tmul k (g : A) (g : A)) (hS : S g = ((g⁻¹ : Aˣ) : A)) (y : A) :
    adjoint k Δ S g y = g * y * ((g⁻¹ : Aˣ) : A) := by
  rw [adjoint_of_comul_eq_tmul k Δ S hg, hS]

/-- The unit acts trivially when `S(1) = 1`. -/
theorem adjoint_one (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (S : A →ₗ[k⟦X⟧] A) (hS1 : S 1 = 1)
    (y : A) : adjoint k Δ S 1 y = y := by
  rw [adjoint_of_comul_eq_tmul k Δ S (x := 1) (a := 1) (b := 1)
    (by rw [map_one, tmul_one_one]), hS1, one_mul, mul_one]

/-- The adjoint action is additive in the acting element and in the element acted on. -/
theorem adjoint_add (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (S : A →ₗ[k⟦X⟧] A) (x x' y y' : A) :
    adjoint k Δ S (x + x') y = adjoint k Δ S x y + adjoint k Δ S x' y ∧
      adjoint k Δ S x (y + y') = adjoint k Δ S x y + adjoint k Δ S x y' := by
  refine ⟨by simp only [adjoint, map_add], ?_⟩
  have h : LinearMap.mulRight k⟦X⟧ (y + y') =
      LinearMap.mulRight k⟦X⟧ y + LinearMap.mulRight k⟦X⟧ y' := by
    ext a
    simp [mul_add]
  have h2 : TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂
        (LinearMap.mulRight k⟦X⟧ y + LinearMap.mulRight k⟦X⟧ y') S) =
      TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ y) S) +
        TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ y') S) := by
    ext a b
    simp
  have h3 : ∀ f g : A ⊗[k⟦X⟧] A →ₗ[k⟦X⟧] A,
      completionLinearLift k (f + g) = completionLinearLift k f + completionLinearLift k g :=
    fun f g => (completionLinearLift_unique k _ _ fun s => by
      rw [LinearMap.add_apply, completionLinearLift_toCompletion,
        completionLinearLift_toCompletion, LinearMap.add_apply]).symm
  rw [adjoint, adjoint, adjoint, h, h2, h3, LinearMap.add_apply]

/-- The adjoint action is homogeneous in the element acted on. -/
theorem adjoint_smul (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (S : A →ₗ[k⟦X⟧] A) (c : k⟦X⟧)
    (x y : A) : adjoint k Δ S x (c • y) = c • adjoint k Δ S x y := by
  have h : LinearMap.mulRight k⟦X⟧ (c • y) = c • LinearMap.mulRight k⟦X⟧ y := by
    ext a
    simp
  have h2 : TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂
        (c • LinearMap.mulRight k⟦X⟧ y) S) =
      c • TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ y) S) := by
    ext a b
    simp
  have h3 : ∀ f : A ⊗[k⟦X⟧] A →ₗ[k⟦X⟧] A,
      completionLinearLift k (c • f) = c • completionLinearLift k f :=
    fun f => (completionLinearLift_unique k _ _ fun s => by
      rw [LinearMap.smul_apply, completionLinearLift_toCompletion, LinearMap.smul_apply]).symm
  rw [adjoint, adjoint, h, h2, h3, LinearMap.smul_apply]

/-- For a Hopf algebra over `k⟦X⟧` that is separated and complete, with the coproduct read in
the completed tensor square, the adjoint action is the algebraic one, `Hopf.adjoint`. -/
theorem adjoint_eq_hopf_adjoint {H : Type*} [Ring H] [HopfAlgebra k⟦X⟧ H]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) H] (x y : H) :
    adjoint k ((toCompletion k (H ⊗[k⟦X⟧] H)).comp (Bialgebra.comulAlgHom k⟦X⟧ H))
        (HopfAlgebra.antipode k⟦X⟧) x y = Hopf.adjoint k⟦X⟧ x y := by
  rw [adjoint, AlgHom.comp_apply, completionLinearLift_toCompletion]
  change _ = LinearMap.mul' k⟦X⟧ H (TensorProduct.map (LinearMap.mulRight k⟦X⟧ y)
    (HopfAlgebra.antipode k⟦X⟧) (Coalgebra.comul x))
  rw [Bialgebra.comulAlgHom_apply]
  induction Coalgebra.comul (R := k⟦X⟧) x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add u w hu hw => rw [map_add, map_add, map_add, hu, hw]

/-- For a Hopf algebra over `k⟦X⟧` that is separated and complete, the adjoint action is an
action: `(x x') ▷ y = x ▷ (x' ▷ y)` and `1 ▷ y = y`. -/
theorem adjoint_mul_of_hopfAlgebra {H : Type*} [Ring H] [HopfAlgebra k⟦X⟧ H]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) H] (x x' y : H) :
    adjoint k ((toCompletion k (H ⊗[k⟦X⟧] H)).comp (Bialgebra.comulAlgHom k⟦X⟧ H))
        (HopfAlgebra.antipode k⟦X⟧) (x * x') y =
      adjoint k ((toCompletion k (H ⊗[k⟦X⟧] H)).comp (Bialgebra.comulAlgHom k⟦X⟧ H))
        (HopfAlgebra.antipode k⟦X⟧) x
        (adjoint k ((toCompletion k (H ⊗[k⟦X⟧] H)).comp (Bialgebra.comulAlgHom k⟦X⟧ H))
          (HopfAlgebra.antipode k⟦X⟧) x' y) ∧
      adjoint k ((toCompletion k (H ⊗[k⟦X⟧] H)).comp (Bialgebra.comulAlgHom k⟦X⟧ H))
        (HopfAlgebra.antipode k⟦X⟧) 1 y = y := by
  simp only [adjoint_eq_hopf_adjoint]
  exact ⟨Hopf.adjoint_mul_left x x' y, Hopf.adjoint_one_left y⟩

open Coalgebra in
/-- For a Hopf algebra over `k⟦X⟧` that is separated and complete, the adjoint action respects
products: `x ▷ (y z) = ∑ (x₁ ▷ y) (x₂ ▷ z)`, for a representation `∑ x₁ ⊗ x₂` of the coproduct
of `x`. -/
theorem adjoint_mul_right_of_hopfAlgebra {H : Type*} [Ring H] [HopfAlgebra k⟦X⟧ H]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) H] {κ : Type*} (s : Finset κ) (a b : κ → H)
    (x y z : H) (hx : Coalgebra.comul (R := k⟦X⟧) x = ∑ i ∈ s, a i ⊗ₜ[k⟦X⟧] b i) :
    adjoint k ((toCompletion k (H ⊗[k⟦X⟧] H)).comp (Bialgebra.comulAlgHom k⟦X⟧ H))
        (HopfAlgebra.antipode k⟦X⟧) x (y * z) =
      ∑ i ∈ s,
        adjoint k ((toCompletion k (H ⊗[k⟦X⟧] H)).comp (Bialgebra.comulAlgHom k⟦X⟧ H))
            (HopfAlgebra.antipode k⟦X⟧) (a i) y *
          adjoint k ((toCompletion k (H ⊗[k⟦X⟧] H)).comp (Bialgebra.comulAlgHom k⟦X⟧ H))
            (HopfAlgebra.antipode k⟦X⟧) (b i) z := by
  simp only [adjoint_eq_hopf_adjoint]
  rw [Hopf.adjoint_mul_right x y z]
  have h1 : ∑ i ∈ (ℛ k⟦X⟧ x).index, Hopf.adjoint k⟦X⟧ ((ℛ k⟦X⟧ x).left i) y *
      Hopf.adjoint k⟦X⟧ ((ℛ k⟦X⟧ x).right i) z =
      (LinearMap.mul' k⟦X⟧ H ∘ₗ TensorProduct.map ((Hopf.adjoint k⟦X⟧).flip y)
        ((Hopf.adjoint k⟦X⟧).flip z)) (Coalgebra.comul x) := by
    rw [← (ℛ k⟦X⟧ x).eq, map_sum]
    rfl
  have h2 : ∑ i ∈ s, Hopf.adjoint k⟦X⟧ (a i) y * Hopf.adjoint k⟦X⟧ (b i) z =
      (LinearMap.mul' k⟦X⟧ H ∘ₗ TensorProduct.map ((Hopf.adjoint k⟦X⟧).flip y)
        ((Hopf.adjoint k⟦X⟧).flip z)) (Coalgebra.comul x) := by
    rw [hx, map_sum]
    rfl
  rw [h1, h2]

/-- For a Hopf algebra over `k⟦X⟧` that is separated and complete, an element `y` is invariant
under the adjoint action, `x ▷ y = ε(x) y` for every `x`, exactly when it is central. -/
theorem adjoint_eq_counit_smul_iff_central {H : Type*} [Ring H] [HopfAlgebra k⟦X⟧ H]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) H] (y : H) :
    (∀ x : H, adjoint k ((toCompletion k (H ⊗[k⟦X⟧] H)).comp (Bialgebra.comulAlgHom k⟦X⟧ H))
        (HopfAlgebra.antipode k⟦X⟧) x y = Coalgebra.counit (R := k⟦X⟧) x • y) ↔
      ∀ x : H, x * y = y * x := by
  simp only [adjoint_eq_hopf_adjoint]
  exact Hopf.adjoint_eq_counit_smul_iff_central y

end Adjoint

/-! ### The clasp element and the ribbon element -/

section Elements

/-- For `R = a ⊗̂ b` the clasp element is `S(b a) ⊗̂ a b`. -/
theorem claspElement_tmul (S : A →ₗ[k⟦X⟧] A) (a b : A) :
    claspElement k S (tmul k a b) = tmul k (S (b * a)) (a * b) := by
  rw [claspElement, completedTensorComm_tmul, tmul_mul_tmul, completionLinearMap_map_tmul]
  rfl

/-- When `S` reverses products, as an antipode does, the clasp element of `R = a ⊗̂ b` is
`S(a) S(b) ⊗̂ a b`. -/
theorem claspElement_tmul_of_map_mul (S : A →ₗ[k⟦X⟧] A) (hS : ∀ x y : A, S (x * y) = S y * S x)
    (a b : A) : claspElement k S (tmul k a b) = tmul k (S a * S b) (a * b) := by
  rw [claspElement_tmul, hS]

/-- For `R = 1` the clasp element is `S(1) ⊗̂ 1`. -/
theorem claspElement_one (S : A →ₗ[k⟦X⟧] A) :
    claspElement k S 1 = tmul k (S 1) 1 := by
  rw [← tmul_one_one, claspElement_tmul, mul_one]

/-- For `R = a ⊗̂ b + a' ⊗̂ b'` the clasp element is the sum of the four terms
`S(β α) ⊗̂ α' β'` over the pairs of summands. -/
theorem claspElement_tmul_add_tmul (S : A →ₗ[k⟦X⟧] A) (a b a' b' : A) :
    claspElement k S (tmul k a b + tmul k a' b') =
      tmul k (S (b * a)) (a * b) + tmul k (S (b * a')) (a * b') +
        (tmul k (S (b' * a)) (a' * b) + tmul k (S (b' * a')) (a' * b')) := by
  simp only [claspElement, map_add, completedTensorComm_tmul, add_mul, mul_add, tmul_mul_tmul,
    completionLinearMap_map_tmul, LinearMap.id_apply]
  abel

/-- For a Hopf algebra over `k⟦X⟧` and a two-tensor of the algebraic tensor square, the clasp
element is the image of the algebraic one, `Hopf.claspElement`. -/
theorem claspElement_toCompletion {H : Type*} [Ring H] [HopfAlgebra k⟦X⟧ H]
    (R : H ⊗[k⟦X⟧] H) :
    claspElement k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R) =
      toCompletion k (H ⊗[k⟦X⟧] H) (Hopf.claspElement k⟦X⟧ R) := by
  have h : completedTensorComm k H H (toCompletion k (H ⊗[k⟦X⟧] H) R) =
      toCompletion k (H ⊗[k⟦X⟧] H) (TensorProduct.comm k⟦X⟧ H H R) :=
    completionMap_toCompletion k _ R
  rw [claspElement, h, ← map_mul, completionLinearMap_toCompletion]
  rfl

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- For `R = a ⊗̂ b` the ribbon element is `S(a) g b`. -/
theorem ribbonElement_tmul (S : A →ₗ[k⟦X⟧] A) (a b g : A) :
    ribbonFormula k S (tmul k a b) g = S a * g * b := by
  rw [ribbonFormula, completionLinearLift_lift_tmul]
  rfl

/-- For `R = 1` the ribbon element is `S(1) g`. -/
theorem ribbonElement_one (S : A →ₗ[k⟦X⟧] A) (g : A) : ribbonFormula k S 1 g = S 1 * g := by
  rw [← tmul_one_one, ribbonElement_tmul, mul_one]

/-- If `R = ∑ αᵢ ⊗̂ βᵢ`, a sum that converges in the completed tensor square, then the ribbon
element is `∑ S(αᵢ) g βᵢ`, the sum converging in the algebra. -/
theorem ribbonElement_hasSum (S : A →ₗ[k⟦X⟧] A) {ι : Type*} {R : completedTensor k A A}
    {a b : ι → A} (hR : HasSum k (fun i => tmul k (a i) (b i)) R) (g : A) :
    HasSum k (fun i => S (a i) * g * b i) (ribbonFormula k S R g) := by
  have h := hR.map k (completionLinearLift k (TensorProduct.lift
    ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ g ∘ₗ S) LinearMap.id)))
  have he : (fun i => S (a i) * g * b i) = fun i => completionLinearLift k (TensorProduct.lift
      ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ g ∘ₗ S) LinearMap.id))
        (tmul k (a i) (b i)) := by
    funext i
    rw [completionLinearLift_lift_tmul]
    rfl
  rw [he]
  exact h

/-- The ribbon element is additive in `R`. -/
theorem ribbonElement_add (S : A →ₗ[k⟦X⟧] A) (R R' : completedTensor k A A) (g : A) :
    ribbonFormula k S (R + R') g = ribbonFormula k S R g + ribbonFormula k S R' g := by
  simp only [ribbonFormula, map_add]

/-- The formula against the axioms of a ribbon element.  Let `H` be a Hopf algebra over `k⟦X⟧`,
separated and complete, with a two-tensor `R` of the algebraic tensor square and a ribbon
element `v` for `R` (`Hopf.IsRibbonElement`).  The ribbon element `∑ S(R₁) g R₂` formed with
the balancing element `g = u v⁻¹` of `v` is `v` itself. -/
theorem ribbonElement_toCompletion_balancingElement {H : Type u} [Ring H] [HopfAlgebra k⟦X⟧ H]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) H] {R : H ⊗[k⟦X⟧] H} {v : H}
    (hv : Hopf.IsRibbonElement k⟦X⟧ R v) :
    ribbonFormula k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
      (Hopf.balancingElement k⟦X⟧ R v) = v := by
  rw [ribbonFormula, completionLinearLift_toCompletion]
  exact hv.lift_antipode_mul_balancingElement

/-- For `R = a ⊗̂ b` the inverse of the ribbon element is `b g a`. -/
theorem ribbonInverse_tmul (a b g : A) : ribbonInverse k (tmul k a b) g = b * g * a := by
  rw [ribbonInverse, completionLinearLift_lift_tmul]
  rfl

/-- If `R = ∑ αᵢ ⊗̂ βᵢ`, a sum that converges in the completed tensor square, then the inverse of
the ribbon element is `∑ βᵢ g αᵢ`, the sum converging in the algebra. -/
theorem ribbonInverse_hasSum {ι : Type*} {R : completedTensor k A A} {a b : ι → A}
    (hR : HasSum k (fun i => tmul k (a i) (b i)) R) (g : A) :
    HasSum k (fun i => b i * g * a i) (ribbonInverse k R g) := by
  have h := hR.map k (completionLinearLift k (TensorProduct.lift
    ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ LinearMap.id (LinearMap.mulRight k⟦X⟧ g))))
  have he : (fun i => b i * g * a i) = fun i => completionLinearLift k (TensorProduct.lift
      ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ LinearMap.id (LinearMap.mulRight k⟦X⟧ g)))
        (tmul k (a i) (b i)) := by
    funext i
    rw [completionLinearLift_lift_tmul]
    rfl
  rw [he]
  exact h

/-- The formula for the inverse against the axioms of a ribbon element.  Let `H` be a Hopf
algebra over `k⟦X⟧`, separated and complete, with a two-tensor `R` of the algebraic tensor
square and a ribbon element `v` for `R` (`Hopf.IsRibbonElement`).  The element `∑ R₂ g R₁`
formed with the balancing element `g = u v⁻¹` of `v` is the inverse of `v`. -/
theorem ribbonInverse_toCompletion_balancingElement {H : Type u} [Ring H] [HopfAlgebra k⟦X⟧ H]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) H] {R : H ⊗[k⟦X⟧] H} {v : H}
    (hv : Hopf.IsRibbonElement k⟦X⟧ R v) :
    ribbonInverse k (toCompletion k (H ⊗[k⟦X⟧] H) R) (Hopf.balancingElement k⟦X⟧ R v) =
      Ring.inverse v := by
  rw [ribbonInverse, completionLinearLift_toCompletion]
  exact hv.lift_flip_mul_balancingElement

/-- In the same setting the two formulas give elements inverse to each other:
`(∑ S(R₁) g R₂) (∑ R₂ g R₁) = 1 = (∑ R₂ g R₁) (∑ S(R₁) g R₂)`. -/
theorem ribbonElement_mul_ribbonInverse_of_isRibbonElement {H : Type u} [Ring H]
    [HopfAlgebra k⟦X⟧ H] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) H] {R : H ⊗[k⟦X⟧] H} {v : H}
    (hv : Hopf.IsRibbonElement k⟦X⟧ R v) :
    ribbonFormula k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
          (Hopf.balancingElement k⟦X⟧ R v) *
        ribbonInverse k (toCompletion k (H ⊗[k⟦X⟧] H) R) (Hopf.balancingElement k⟦X⟧ R v) = 1 ∧
      ribbonInverse k (toCompletion k (H ⊗[k⟦X⟧] H) R) (Hopf.balancingElement k⟦X⟧ R v) *
        ribbonFormula k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
          (Hopf.balancingElement k⟦X⟧ R v) = 1 := by
  rw [ribbonElement_toCompletion_balancingElement k hv,
    ribbonInverse_toCompletion_balancingElement k hv]
  exact ⟨Ring.mul_inverse_cancel v hv.isUnit_ribbon, Ring.inverse_mul_cancel v hv.isUnit_ribbon⟩

/-- In the same setting the element `r = ∑ S(R₁) g R₂` has the properties of the source's ribbon
element: it is central, `S(r) = r`, and `r² = u S(u)` for the Drinfeld element
`u = ∑ S(R₂) R₁`. -/
theorem ribbonElement_central_of_isRibbonElement {H : Type u} [Ring H] [HopfAlgebra k⟦X⟧ H]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) H] {R : H ⊗[k⟦X⟧] H} {v : H}
    (hv : Hopf.IsRibbonElement k⟦X⟧ R v) :
    (∀ x : H, ribbonFormula k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
        (Hopf.balancingElement k⟦X⟧ R v) * x =
      x * ribbonFormula k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
        (Hopf.balancingElement k⟦X⟧ R v)) ∧
    HopfAlgebra.antipode k⟦X⟧
        (ribbonFormula k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
          (Hopf.balancingElement k⟦X⟧ R v)) =
      ribbonFormula k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
        (Hopf.balancingElement k⟦X⟧ R v) ∧
    ribbonFormula k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
        (Hopf.balancingElement k⟦X⟧ R v) *
      ribbonFormula k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
        (Hopf.balancingElement k⟦X⟧ R v) =
      Hopf.drinfeldElement k⟦X⟧ R * HopfAlgebra.antipode k⟦X⟧ (Hopf.drinfeldElement k⟦X⟧ R) := by
  rw [ribbonElement_toCompletion_balancingElement k hv]
  exact ⟨hv.central, hv.antipode_eq, hv.sq⟩

end Elements

/-! ### Nichols' Hopf algebra `E(2)`: a ribbon Hopf algebra in which the order of the factors
matters -/

section Nichols

open Hopf Hopf.NicholsTwo

attribute [local instance] isAdicComplete_nicholsTwo

/-- The ribbon element of Nichols' Hopf algebra `E(2)` over `k⟦X⟧`.  This Hopf algebra of rank
eight is not commutative, its antipode is not an involution, and for its R-matrix `R_s`, with a
parameter `s` in `k⟦X⟧`, the balanced element is the group-like element `c`, which is not
central.  The formula `∑ S(R₁) c R₂` gives `1 - s xy`. -/
theorem ribbonElement_nicholsTwo {h : k⟦X⟧} (hh : 2 * h = 1) (s : k⟦X⟧) :
    ribbonFormula k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k _ (rMatrix h s))
      (c : NicholsTwo k⟦X⟧) = 1 - s • xy :=
  completionLinearLift_antipode_mul_c_mul_rMatrix hh s

/-- The inverse of the ribbon element of `E(2)` over `k⟦X⟧`: the formula `∑ R₂ c R₁` gives
`1 + s xy`. -/
theorem ribbonInverse_nicholsTwo {h : k⟦X⟧} (hh : 2 * h = 1) (s : k⟦X⟧) :
    ribbonInverse k (toCompletion k _ (rMatrix h s)) (c : NicholsTwo k⟦X⟧) = 1 + s • xy :=
  completionLinearLift_flip_mul_c_mul_rMatrix hh s

/-- In `E(2)` the two formulas give elements inverse to each other, on either side. -/
theorem ribbonElement_mul_ribbonInverse_nicholsTwo {h : k⟦X⟧} (hh : 2 * h = 1) (s : k⟦X⟧) :
    ribbonFormula k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k _ (rMatrix h s))
          (c : NicholsTwo k⟦X⟧) *
        ribbonInverse k (toCompletion k _ (rMatrix h s)) (c : NicholsTwo k⟦X⟧) = 1 ∧
      ribbonInverse k (toCompletion k _ (rMatrix h s)) (c : NicholsTwo k⟦X⟧) *
        ribbonFormula k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k _ (rMatrix h s))
          (c : NicholsTwo k⟦X⟧) = 1 := by
  rw [ribbonElement_nicholsTwo k hh, ribbonInverse_nicholsTwo k hh]
  exact ⟨by rw [one_sub_smul_xy_mul, one_add_smul_xy_mul_one_sub],
    one_add_smul_xy_mul_one_sub s⟩

/-- The element `∑ S(R₁) c R₂` of `E(2)` is the ribbon element of the ribbon Hopf algebra
`(E(2), R_s)` in the sense of `Hopf.IsRibbonElement`: it is central and invertible, fixed by the
antipode, with `r² = u S(u)`, `ε(r) = 1` and `Δ(r) (R₂₁ R) = r ⊗ r`; and the balanced element
`u r⁻¹` that it determines is the element `c` from which it was formed. -/
theorem isRibbonElement_ribbonElement_nicholsTwo {h : k⟦X⟧} (hh : 2 * h = 1) (s : k⟦X⟧) :
    Hopf.IsRibbonElement k⟦X⟧ (rMatrix h s)
        (ribbonFormula k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k _ (rMatrix h s))
          (c : NicholsTwo k⟦X⟧)) ∧
      Hopf.balancingElement k⟦X⟧ (rMatrix h s)
        (ribbonFormula k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k _ (rMatrix h s))
          (c : NicholsTwo k⟦X⟧)) = c := by
  rw [ribbonElement_nicholsTwo k hh]
  exact ⟨isRibbonElement_rMatrix hh s, balancingElement_rMatrix hh s⟩

/-- The order of the factors matters in `E(2)` over `ℚ⟦X⟧`, for the parameter `s = X`: the
ribbon element `1 - X xy` is not its own inverse, and the balanced element `c` does not commute
with the first factors of the R-matrix, `c x = -x c`. -/
theorem ribbonElement_nicholsTwo_ne_ribbonInverse :
    ribbonFormula ℚ (HopfAlgebra.antipode ℚ⟦X⟧)
        (toCompletion ℚ _ (rMatrix (C (2⁻¹ : ℚ)) (X : ℚ⟦X⟧))) (c : NicholsTwo ℚ⟦X⟧) ≠
      ribbonInverse ℚ (toCompletion ℚ _ (rMatrix (C (2⁻¹ : ℚ)) (X : ℚ⟦X⟧)))
        (c : NicholsTwo ℚ⟦X⟧) ∧
    (c : NicholsTwo ℚ⟦X⟧) * x = -(x * c) ∧ (c : NicholsTwo ℚ⟦X⟧) * x ≠ x * c := by
  rw [ribbonElement_nicholsTwo ℚ two_mul_C_half, ribbonInverse_nicholsTwo ℚ two_mul_C_half]
  refine ⟨one_sub_X_smul_xy_ne, by ext <;> simp, fun h => ?_⟩
  have h1 := congrArg NicholsTwo.coeffCX h
  simp at h1
  have h2 := congrArg (constantCoeff (R := ℚ)) h1
  rw [map_one, map_neg, map_one] at h2
  norm_num at h2

/-- The element `r ^ ε` of `E(2)` over `k⟦X⟧`: the ribbon element `1 - s xy` for the sign `1`
and its inverse `1 + s xy` for the sign `-1`. -/
theorem twistElement_nicholsTwo {h : k⟦X⟧} (hh : 2 * h = 1) (s : k⟦X⟧) :
    twistElement k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k _ (rMatrix h s))
        (c : NicholsTwo k⟦X⟧) 1 = 1 - s • xy ∧
      twistElement k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k _ (rMatrix h s))
        (c : NicholsTwo k⟦X⟧) (-1) = 1 + s • xy := by
  rw [twistElement, twistElement, if_pos rfl, if_neg (by decide), ribbonElement_nicholsTwo k hh,
    ribbonInverse_nicholsTwo k hh]
  exact ⟨rfl, rfl⟩

end Nichols

/-! ### Clasp forms and twist forms -/

section Forms

open ConvergentSanity

variable {ι : Type*}

/-- A clasp form is dual to the two families: `L(c''(i), c'(j))` is `1` for `i = j` and `0`
otherwise. -/
theorem IsClaspForm.apply_apply [DecidableEq ι] {B : Subalgebra k⟦X⟧ A} {c' c'' : ι → B}
    {L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧}
    (hL : IsClaspForm k B c' c'' L) (i j : ι) :
    L ⟨(c'' i : A), le_closure k _ (c'' i).2⟩ (c' j) = if i = j then 1 else 0 := by
  have hx : HasSum k (fun l => (Pi.single i 1 : ι → k⟦X⟧) l • (c'' l : A)) (c'' i : A) := by
    have h := hasSum_of_eq_zero k (x := fun l => (Pi.single i 1 : ι → k⟦X⟧) l • (c'' l : A)) {i}
      fun l hl => by
        have hne : l ≠ i := by simpa using hl
        simp [hne]
    simpa using h
  have hy : HasSum k (fun l => (Pi.single j 1 : ι → k⟦X⟧) l • c' l) (c' j) := by
    have h := hasSum_of_eq_zero k (x := fun l => (Pi.single j 1 : ι → k⟦X⟧) l • c' l) {j}
      fun l hl => by
        have hne : l ≠ j := by simpa using hl
        simp [hne]
    simpa using h
  have h1 := hL.hasSum_apply ⟨(c'' i : A), le_closure k _ (c'' i).2⟩ (Pi.single i 1) (c' j)
    (Pi.single j 1) hx (isZeroConvergent_of_eq_zero k {j} fun l hl => by
      have hne : l ≠ j := by simpa using hl
      simp [hne]) hy
  have h2 := hasSum_of_eq_zero k
    (x := fun l => (Pi.single i 1 : ι → k⟦X⟧) l * (Pi.single j 1 : ι → k⟦X⟧) l) {i}
    fun l hl => by
      have hne : l ≠ i := by simpa using hl
      simp [hne]
  rw [h1.unique k h2]
  by_cases hij : i = j <;> simp [hij]

/-- For two families of which the first is a topological basis of the subalgebra, there is at
most one clasp form. -/
theorem IsClaspForm.unique {B : Subalgebra k⟦X⟧ A} {c' c'' : ι → B}
    (hc' : IsTopologicalBasis k c')
    {L L' : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧}
    (hL : IsClaspForm k B c' c'' L) (hL' : IsClaspForm k B c' c'' L') : L = L' := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  obtain ⟨a, ha⟩ := hL.exists_hasSum x
  obtain ⟨b, ⟨hb0, hb⟩, -⟩ := hc'.existsUnique_coord y
  exact (hL.hasSum_apply x a y b ha hb0 hb).unique k (hL'.hasSum_apply x a y b ha hb0 hb)

/-- A clasp form sends `(x, c'(j))` to the coefficient `aⱼ` of `x = ∑ aᵢ c''(i)`. -/
theorem IsClaspForm.apply_basis [DecidableEq ι] {B : Subalgebra k⟦X⟧ A} {c' c'' : ι → B}
    {L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧}
    (hL : IsClaspForm k B c' c'' L) (x : closure k (Subalgebra.toSubmodule B)) {a : ι → k⟦X⟧}
    (ha : HasSum k (fun i => a i • (c'' i : A)) (x : A)) (j : ι) : L x (c' j) = a j := by
  have hy : HasSum k (fun l => (Pi.single j 1 : ι → k⟦X⟧) l • c' l) (c' j) := by
    have h := hasSum_of_eq_zero k (x := fun l => (Pi.single j 1 : ι → k⟦X⟧) l • c' l) {j}
      fun l hl => by
        have hne : l ≠ j := by simpa using hl
        simp [hne]
    simpa using h
  have h1 := hL.hasSum_apply x a (c' j) (Pi.single j 1) ha
    (isZeroConvergent_of_eq_zero k {j} fun l hl => by
      have hne : l ≠ j := by simpa using hl
      simp [hne]) hy
  have h2 := hasSum_of_eq_zero k (x := fun l => a l * (Pi.single j 1 : ι → k⟦X⟧) l) {j}
    fun l hl => by
      have hne : l ≠ j := by simpa using hl
      simp [hne]
  rw [h1.unique k h2]
  simp

/-- Formula (32) of the source, `(L ⊗̂ id)(x ⊗ c) = x` for the presented element
`c = ∑ c'(i) ⊗ c''(i)`, in coordinates: an element `x` of the closure of the subalgebra is the
sum `∑ L(x, c'(i)) c''(i)`, which converges in `A`. -/
theorem IsClaspForm.hasSum_apply_smul {B : Subalgebra k⟦X⟧ A} {c' c'' : ι → B}
    {L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧}
    (hL : IsClaspForm k B c' c'' L) (x : closure k (Subalgebra.toSubmodule B)) :
    HasSum k (fun i => L x (c' i) • (c'' i : A)) (x : A) := by
  classical
  obtain ⟨a, ha⟩ := hL.exists_hasSum x
  have e : (fun i => L x (c' i) • (c'' i : A)) = fun i => a i • (c'' i : A) :=
    funext fun i => by rw [IsClaspForm.apply_basis k hL x ha i]
  rwa [e]

/-- Formula (33) of the source, `(id ⊗̂ L)(c ⊗ y) = y`, in coordinates: when the family `c'` is
a topological basis, an element `y` of the subalgebra is the sum `∑ L(c''(i), y) c'(i)`. -/
theorem IsClaspForm.hasSum_apply_smul_basis {B : Subalgebra k⟦X⟧ A} {c' c'' : ι → B}
    (hc' : IsTopologicalBasis k c')
    {L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧}
    (hL : IsClaspForm k B c' c'' L) (y : B) :
    HasSum k (fun i => L ⟨(c'' i : A), le_closure k _ (c'' i).2⟩ y • c' i) y := by
  classical
  obtain ⟨b, ⟨hb0, hb⟩, -⟩ := hc'.existsUnique_coord y
  have key : ∀ i, L ⟨(c'' i : A), le_closure k _ (c'' i).2⟩ y = b i := fun i => by
    have hx : HasSum k (fun l => (Pi.single i 1 : ι → k⟦X⟧) l • (c'' l : A)) (c'' i : A) := by
      have h := hasSum_of_eq_zero k (x := fun l => (Pi.single i 1 : ι → k⟦X⟧) l • (c'' l : A))
        {i} fun l hl => by
          have hne : l ≠ i := by simpa using hl
          simp [hne]
      simpa using h
    have h1 := hL.hasSum_apply ⟨(c'' i : A), le_closure k _ (c'' i).2⟩ (Pi.single i 1) y b hx
      hb0 hb
    have h2 := hasSum_of_eq_zero k (x := fun l => (Pi.single i 1 : ι → k⟦X⟧) l * b l) {i}
      fun l hl => by
        have hne : l ≠ i := by simpa using hl
        simp [hne]
    rw [h1.unique k h2]
    simp
  have e : (fun i => L ⟨(c'' i : A), le_closure k _ (c'' i).2⟩ y • c' i) = fun i => b i • c' i :=
    funext fun i => by rw [key i]
  rwa [e]

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- A clasp form is non-degenerate in its first argument: an element `x` of the closure of the
subalgebra with `L(x, c'(j)) = 0` for every `j` is `0`, because `x` is a sum `∑ aᵢ c''(i)`
and `L(x, c'(j)) = aⱼ`. -/
theorem IsClaspForm.eq_zero_of_apply_basis_eq_zero [DecidableEq ι] {B : Subalgebra k⟦X⟧ A}
    {c' c'' : ι → B} {L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧}
    (hL : IsClaspForm k B c' c'' L) (x : closure k (Subalgebra.toSubmodule B))
    (h : ∀ j, L x (c' j) = 0) : x = 0 := by
  obtain ⟨a, ha⟩ := hL.exists_hasSum x
  have h0 := hasSum_of_eq_zero k (x := fun i => a i • (c'' i : A)) ∅ fun i _ => by
    rw [← IsClaspForm.apply_basis k hL x ha i, h i, zero_smul]
  exact Subtype.ext (ha.unique k h0)

/-- The ribbon element `∑ S(R₁) g R₂` lies in the closure of a core subalgebra: the fact, stated
by the source without proof, which makes the twist form `T₊` well defined. -/
theorem IsCoreSubalgebra.ribbonElement_mem_closure {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A}
    (hB : IsCoreSubalgebra k Δ S R g B) :
    ribbonFormula k S R g ∈ closure k (Subalgebra.toSubmodule B) := by
  have h := hB.twistElement_mem_closure k 1
  rwa [twistElement, if_pos rfl] at h

/-- The inverse `∑ R₂ g R₁` of the ribbon element lies in the closure of a core subalgebra: the
fact which makes the twist form `T₋` well defined. -/
theorem IsCoreSubalgebra.ribbonInverse_mem_closure {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A}
    (hB : IsCoreSubalgebra k Δ S R g B) :
    ribbonInverse k R g ∈ closure k (Subalgebra.toSubmodule B) := by
  have h := hB.twistElement_mem_closure k (-1)
  rwa [twistElement, if_neg (by decide)] at h

/-- The two families of a twist form present the clasp element: `c = ∑ c'(i) ⊗̂ c''(i)`, and
each of them is a topological basis of the subalgebra that tends to `0` in the algebra. -/
theorem IsTwistForm.isClaspPresentation {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A}
    {hB : IsCoreSubalgebra k Δ S R g B} {c' c'' : ι → B} {ε : ℤˣ} {T : B →ₗ[k⟦X⟧] k⟦X⟧}
    (hT : IsTwistForm k hB c' c'' ε T) : IsClaspPresentation k S R B c' c'' :=
  hT.1

/-- For a presentation of the clasp element by two families there is at most one twist form of
each sign. -/
theorem IsTwistForm.unique {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {S : A →ₗ[k⟦X⟧] A}
    {R : completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A}
    {hB : IsCoreSubalgebra k Δ S R g B} {c' c'' : ι → B}
    {ε : ℤˣ} {T T' : B →ₗ[k⟦X⟧] k⟦X⟧} (hT : IsTwistForm k hB c' c'' ε T)
    (hT' : IsTwistForm k hB c' c'' ε T') : T = T' := by
  obtain ⟨hc, -, L, hL, rfl⟩ := hT
  obtain ⟨-, -, L', hL', rfl⟩ := hT'
  rw [IsClaspForm.unique k hc.isTopologicalBasis_left hL hL']

/-- For a presentation of the clasp element of a core subalgebra by two families, and the
clasp form `L` for them, the twist form `T₊` is the pairing `y ↦ L(r, y)` with the ribbon
element `r = ∑ S(R₁) g R₂`, and nothing else. -/
theorem IsClaspForm.isTwistForm_one_iff {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A}
    (hB : IsCoreSubalgebra k Δ S R g B) {c' c'' : ι → B}
    (hc : IsClaspPresentation k S R B c' c'')
    {L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧}
    (hL : IsClaspForm k B c' c'' L) (T : B →ₗ[k⟦X⟧] k⟦X⟧) :
    IsTwistForm k hB c' c'' 1 T ↔
      ∀ y : B, T y =
        L ⟨ribbonFormula k S R g, IsCoreSubalgebra.ribbonElement_mem_closure k hB⟩ y := by
  have e : (⟨twistElement k S R g 1, hB.twistElement_mem_closure k 1⟩ :
      closure k (Subalgebra.toSubmodule B)) =
      ⟨ribbonFormula k S R g, IsCoreSubalgebra.ribbonElement_mem_closure k hB⟩ :=
    Subtype.ext (if_pos rfl : twistElement k S R g 1 = ribbonFormula k S R g)
  constructor
  · rintro ⟨-, -, L', hL', rfl⟩ y
    rw [IsClaspForm.unique k hc.isTopologicalBasis_left hL' hL, e]
  · intro h
    exact ⟨hc, hL.existsUnique_hasSum, L, hL, LinearMap.ext fun y => by rw [h y, e]⟩

/-- For a presentation of the clasp element of a core subalgebra by two families, and the
clasp form `L` for them, the twist form `T₋` is the pairing `y ↦ L(r⁻¹, y)` with the element
`r⁻¹ = ∑ R₂ g R₁`, and nothing else. -/
theorem IsClaspForm.isTwistForm_neg_one_iff {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A}
    (hB : IsCoreSubalgebra k Δ S R g B) {c' c'' : ι → B}
    (hc : IsClaspPresentation k S R B c' c'')
    {L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧}
    (hL : IsClaspForm k B c' c'' L) (T : B →ₗ[k⟦X⟧] k⟦X⟧) :
    IsTwistForm k hB c' c'' (-1) T ↔
      ∀ y : B, T y =
        L ⟨ribbonInverse k R g, IsCoreSubalgebra.ribbonInverse_mem_closure k hB⟩ y := by
  have e : (⟨twistElement k S R g (-1), hB.twistElement_mem_closure k (-1)⟩ :
      closure k (Subalgebra.toSubmodule B)) =
      ⟨ribbonInverse k R g, IsCoreSubalgebra.ribbonInverse_mem_closure k hB⟩ :=
    Subtype.ext
      (if_neg (by decide : ¬ ((-1 : ℤˣ) = 1)) : twistElement k S R g (-1) = ribbonInverse k R g)
  constructor
  · rintro ⟨-, -, L', hL', rfl⟩ y
    rw [IsClaspForm.unique k hc.isTopologicalBasis_left hL' hL, e]
  · intro h
    exact ⟨hc, hL.existsUnique_hasSum, L, hL, LinearMap.ext fun y => by rw [h y, e]⟩

/-- The twist form `T₊` sends `c'(j)` to the coefficient `aⱼ` of the ribbon element
`r = ∑ aᵢ c''(i)`. -/
theorem IsTwistForm.apply_basis [DecidableEq ι] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A}
    {hB : IsCoreSubalgebra k Δ S R g B} {c' c'' : ι → B} {T : B →ₗ[k⟦X⟧] k⟦X⟧}
    (hT : IsTwistForm k hB c' c'' 1 T) {a : ι → k⟦X⟧}
    (ha : HasSum k (fun i => a i • (c'' i : A)) (ribbonFormula k S R g)) (j : ι) :
    T (c' j) = a j := by
  obtain ⟨-, -, L, hL, rfl⟩ := hT
  exact IsClaspForm.apply_basis k hL ⟨_, hB.twistElement_mem_closure k 1⟩
    (show HasSum k _ (twistElement k S R g 1) by rwa [twistElement, if_pos rfl]) j

/-- The twist form `T₋` sends `c'(j)` to the coefficient `aⱼ` of the inverse
`r⁻¹ = ∑ R₂ g R₁ = ∑ aᵢ c''(i)` of the ribbon element. -/
theorem IsTwistForm.apply_basis_neg [DecidableEq ι] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A}
    {hB : IsCoreSubalgebra k Δ S R g B} {c' c'' : ι → B} {T : B →ₗ[k⟦X⟧] k⟦X⟧}
    (hT : IsTwistForm k hB c' c'' (-1) T) {a : ι → k⟦X⟧}
    (ha : HasSum k (fun i => a i • (c'' i : A)) (ribbonInverse k R g)) (j : ι) :
    T (c' j) = a j := by
  obtain ⟨-, -, L, hL, rfl⟩ := hT
  exact IsClaspForm.apply_basis k hL ⟨_, hB.twistElement_mem_closure k (-1)⟩
    (show HasSum k _ (twistElement k S R g (-1)) by
      rwa [twistElement, if_neg (by decide)]) j

/-- The twist form `T₊` gives the ribbon element back: `r = ∑ T₊(c'(i)) c''(i)`, the sum
converging in `A`. -/
theorem IsTwistForm.hasSum_apply_smul {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A}
    {hB : IsCoreSubalgebra k Δ S R g B} {c' c'' : ι → B} {T : B →ₗ[k⟦X⟧] k⟦X⟧}
    (hT : IsTwistForm k hB c' c'' 1 T) :
    HasSum k (fun i => T (c' i) • (c'' i : A)) (ribbonFormula k S R g) := by
  obtain ⟨-, -, L, hL, rfl⟩ := hT
  exact (congrArg (HasSum k _) (if_pos rfl : twistElement k S R g 1 = ribbonFormula k S R g)).mp
    (IsClaspForm.hasSum_apply_smul k hL ⟨_, hB.twistElement_mem_closure k 1⟩)

/-- The twist form `T₋` gives the inverse of the ribbon element back:
`∑ R₂ g R₁ = ∑ T₋(c'(i)) c''(i)`, the sum converging in `A`. -/
theorem IsTwistForm.hasSum_apply_smul_neg {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A}
    {hB : IsCoreSubalgebra k Δ S R g B} {c' c'' : ι → B} {T : B →ₗ[k⟦X⟧] k⟦X⟧}
    (hT : IsTwistForm k hB c' c'' (-1) T) :
    HasSum k (fun i => T (c' i) • (c'' i : A)) (ribbonInverse k R g) := by
  obtain ⟨-, -, L, hL, rfl⟩ := hT
  exact (congrArg (HasSum k _)
    (if_neg (by decide : ¬ ((-1 : ℤˣ) = 1)) : twistElement k S R g (-1) = ribbonInverse k R g)).mp
    (IsClaspForm.hasSum_apply_smul k hL ⟨_, hB.twistElement_mem_closure k (-1)⟩)

/-- The antipode acts on the first factor of the universal R-matrix in the ribbon element: for
`R = a ⊗̂ b` the ribbon element is `S(a) g b`, and the twist form `T₊` sends `c'(j)` to the
coefficient `xⱼ` of `S(a) g b = ∑ xᵢ c''(i)`. -/
theorem IsTwistForm.apply_basis_tmul [DecidableEq ι] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {S : A →ₗ[k⟦X⟧] A} {a b g : A} {B : Subalgebra k⟦X⟧ A}
    {hB : IsCoreSubalgebra k Δ S (tmul k a b) g B} {c' c'' : ι → B} {T : B →ₗ[k⟦X⟧] k⟦X⟧}
    (hT : IsTwistForm k hB c' c'' 1 T) {x : ι → k⟦X⟧}
    (hx : HasSum k (fun i => x i • (c'' i : A)) (S a * g * b)) (j : ι) : T (c' j) = x j := by
  rw [← ribbonElement_tmul k S a b g] at hx
  exact IsTwistForm.apply_basis k hT hx j

/-- The two factors of the universal R-matrix are exchanged in the inverse of the ribbon
element, and the antipode does not enter: for `R = a ⊗̂ b` the twist form `T₋` sends `c'(j)` to
the coefficient `xⱼ` of `b g a = ∑ xᵢ c''(i)`. -/
theorem IsTwistForm.apply_basis_neg_tmul [DecidableEq ι]
    {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {S : A →ₗ[k⟦X⟧] A} {a b g : A}
    {B : Subalgebra k⟦X⟧ A} {hB : IsCoreSubalgebra k Δ S (tmul k a b) g B} {c' c'' : ι → B}
    {T : B →ₗ[k⟦X⟧] k⟦X⟧} (hT : IsTwistForm k hB c' c'' (-1) T) {x : ι → k⟦X⟧}
    (hx : HasSum k (fun i => x i • (c'' i : A)) (b * g * a)) (j : ι) : T (c' j) = x j := by
  rw [← ribbonInverse_tmul k a b g] at hx
  exact IsTwistForm.apply_basis_neg k hT hx j

/-- The twist form `T₊` against the axioms of a ribbon element.  Let `H` be a Hopf algebra over
`k⟦X⟧`, separated and complete, with a two-tensor `R` of the algebraic tensor square and a
ribbon element `v` for `R` (`Hopf.IsRibbonElement`), and take for the balanced element the
balancing element `u v⁻¹` of `v`.  Then `T₊` sends `c'(j)` to the coefficient `xⱼ` of
`v = ∑ xᵢ c''(i)`. -/
theorem IsTwistForm.apply_basis_of_isRibbonElement [DecidableEq ι] {H : Type u} [Ring H]
    [HopfAlgebra k⟦X⟧ H] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) H] {R : H ⊗[k⟦X⟧] H} {v : H}
    (hv : Hopf.IsRibbonElement k⟦X⟧ R v) {Δ : H →ₐ[k⟦X⟧] completedTensor k H H}
    {B : Subalgebra k⟦X⟧ H}
    {hB : IsCoreSubalgebra k Δ (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
      (Hopf.balancingElement k⟦X⟧ R v) B} {c' c'' : ι → B} {T : B →ₗ[k⟦X⟧] k⟦X⟧}
    (hT : IsTwistForm k hB c' c'' 1 T) {x : ι → k⟦X⟧}
    (hx : HasSum k (fun i => x i • (c'' i : H)) v) (j : ι) : T (c' j) = x j := by
  rw [← ribbonElement_toCompletion_balancingElement k hv] at hx
  exact IsTwistForm.apply_basis k hT hx j

/-- The twist form `T₋` against the axioms of a ribbon element: in the same setting, `T₋` sends
`c'(j)` to the coefficient `xⱼ` of the inverse `v⁻¹ = ∑ xᵢ c''(i)` of the ribbon element. -/
theorem IsTwistForm.apply_basis_neg_of_isRibbonElement [DecidableEq ι] {H : Type u} [Ring H]
    [HopfAlgebra k⟦X⟧ H] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) H] {R : H ⊗[k⟦X⟧] H} {v : H}
    (hv : Hopf.IsRibbonElement k⟦X⟧ R v) {Δ : H →ₐ[k⟦X⟧] completedTensor k H H}
    {B : Subalgebra k⟦X⟧ H}
    {hB : IsCoreSubalgebra k Δ (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
      (Hopf.balancingElement k⟦X⟧ R v) B} {c' c'' : ι → B} {T : B →ₗ[k⟦X⟧] k⟦X⟧}
    (hT : IsTwistForm k hB c' c'' (-1) T) {w : H} (hw : w * v = 1) {x : ι → k⟦X⟧}
    (hx : HasSum k (fun i => x i • (c'' i : H)) w) (j : ι) : T (c' j) = x j := by
  have e : ribbonInverse k (toCompletion k (H ⊗[k⟦X⟧] H) R) (Hopf.balancingElement k⟦X⟧ R v) =
      w := by
    rw [ribbonInverse_toCompletion_balancingElement k hv]
    obtain ⟨u, rfl⟩ := hv.isUnit_ribbon
    rw [Ring.inverse_unit]
    exact (Units.eq_inv_of_mul_eq_one_right hw).symm
  rw [← e] at hx
  exact IsTwistForm.apply_basis_neg k hT hx j

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- A presentation of the clasp element converges already in `B ⊗̂ A`, because the family `c''`
tends to `0` in `A`. -/
theorem IsClaspPresentation.exists_hasSum_tmul {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A}
    {B : Subalgebra k⟦X⟧ A} {c' c'' : ι → B} (hc : IsClaspPresentation k S R B c' c'') :
    ∃ z : completedTensor k B A,
      completionLinearMap k (TensorProduct.map B.val.toLinearMap LinearMap.id) z =
          claspElement k S R ∧
        HasSum k (fun i => tmul k (c' i) (c'' i : A)) z := by
  have h0 : IsZeroConvergent k fun i => tmul k (c' i) (c'' i : A) :=
    (isZeroConvergent_iff k).2 fun n => by
      obtain ⟨F, hF⟩ := (isZeroConvergent_iff k).1 hc.isZeroConvergent_right n
      refine ⟨F, fun i hi => ?_⟩
      obtain ⟨y, hy⟩ := hF i hi
      exact ⟨tmul k (c' i) y, by rw [hy, tmul_smul]⟩
  obtain ⟨z, hz⟩ := h0.exists_hasSum k
  refine ⟨z, ?_, hz⟩
  let Φ : completedTensor k B A →ₗ[k⟦X⟧] completedTensor k A A :=
    completionLinearMap k (TensorProduct.map B.val.toLinearMap LinearMap.id)
  change Φ z = _
  have h1 := hz.map k Φ
  have e : (fun i => Φ (tmul k (c' i) (c'' i : A))) = fun i => tmul k (c' i : A) (c'' i : A) :=
    funext fun i => completionLinearMap_map_tmul k _ _ _ _
  rw [e] at h1
  exact h1.unique k hc.hasSum

/-- The clasp form does not depend on the presentation of the clasp element.  In an algebra `A`
that is topologically free, two presentations `∑ c'(i) ⊗̂ c''(i) = ∑ d'(j) ⊗̂ d''(j)` of one
element have one clasp form: the sums agree already in `B ⊗̂ A`, which embeds in `A ⊗̂ A`, and
the form `L(x, ·)` applied to the first factor recovers `x` from both. -/
theorem IsClaspForm.eq_of_isClaspPresentation (hA : IsTopologicallyFree k A)
    {κ : Type*} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {B : Subalgebra k⟦X⟧ A}
    (hB : IsTopologicallyFree k B) {c' c'' : ι → B} {d' d'' : κ → B}
    (hc : IsClaspPresentation k S R B c' c'') (hd : IsClaspPresentation k S R B d' d'')
    {L L' : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧}
    (hL : IsClaspForm k B c' c'' L) (hL' : IsClaspForm k B d' d'' L') : L = L' := by
  classical
  let Φ : completedTensor k B A →ₗ[k⟦X⟧] completedTensor k A A :=
    completionLinearMap k (TensorProduct.map B.val.toLinearMap LinearMap.id)
  have hΦ : Function.Injective Φ := completionLinearMap_map_injective k hB hA hA hA
    B.val.toLinearMap LinearMap.id Subtype.val_injective Function.injective_id
  obtain ⟨z, hzc, hz⟩ := IsClaspPresentation.exists_hasSum_tmul k hc
  obtain ⟨z', hzd, hz'⟩ := IsClaspPresentation.exists_hasSum_tmul k hd
  obtain rfl : z = z' := hΦ (hzc.trans hzd.symm)
  refine LinearMap.ext fun x => ?_
  have hx : HasSum k (fun j => L x (d' j) • (d'' j : A)) (x : A) := by
    have h1 := hz.map k (completedTensorSliceRight (B := A) (L x))
    have h2 := hz'.map k (completedTensorSliceRight (B := A) (L x))
    have e : ∀ (b : B) (a : A),
        completedTensorSliceRight (B := A) (L x) (tmul k b a) = L x b • a := fun b a =>
      completionLinearLift_lift_tmul k _ b a
    simp only [e] at h1 h2
    rwa [h1.unique k (IsClaspForm.hasSum_apply_smul k hL x)] at h2
  have key : ∀ j, L x (d' j) = L' x (d' j) := fun j =>
    (IsClaspForm.apply_basis k hL' x hx j).symm
  refine LinearMap.ext fun y => ?_
  obtain ⟨b, ⟨-, hb⟩, -⟩ := hd.isTopologicalBasis_left.existsUnique_coord y
  have h1 := hb.map k (L x)
  have h2 := hb.map k (L' x)
  simp only [map_smul, key] at h1 h2
  exact h1.unique k h2

/-- The twist forms `T₊` and `T₋` of a core subalgebra of a topologically free algebra do not
depend on the presentation of the clasp element that they are formed with. -/
theorem IsTwistForm.eq_of_isTwistForm (hA : IsTopologicallyFree k A)
    {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {S : A →ₗ[k⟦X⟧] A}
    {R : completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A}
    {hB : IsCoreSubalgebra k Δ S R g B} {κ : Type*} {c' c'' : ι → B} {d' d'' : κ → B}
    {ε : ℤˣ} {T T' : B →ₗ[k⟦X⟧] k⟦X⟧} (hT : IsTwistForm k hB c' c'' ε T)
    (hT' : IsTwistForm k hB d' d'' ε T') : T = T' := by
  obtain ⟨hc, -, L, hL, rfl⟩ := hT
  obtain ⟨hd, -, L', hL', rfl⟩ := hT'
  rw [IsClaspForm.eq_of_isClaspPresentation k hA hB.isTopologicallyFree hc hd hL hL']

end Forms

/-! ### The laws of the ribbon element in a topological ribbon Hopf algebra -/

section TopologicalRibbon

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}
  {R : completedTensor k A A} {g r : A}

/-- The Drinfeld element `u = ∑ S(R₂) R₁` of a two-tensor `R = ∑ R₁ ⊗ R₂`, in which the tests
below state the source's axioms of a ribbon element, is the sum `∑ S(R₁) g R₂` formed for the
flip `R₂₁` of `R` and `g = 1`. -/
theorem drinfeldElement_eq_ribbonElement_comm (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) :
    drinfeldElement k S R = ribbonFormula k S (completedTensorComm k A A R) 1 := by
  have h : completionLinearLift k
        (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ LinearMap.id S)) =
      (completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ 1 ∘ₗ S) LinearMap.id))) ∘ₗ
        (completedTensorComm k A A).toLinearMap :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply]
      erw [completedTensorComm_tmul]
      rw [completionLinearLift_lift_tmul, completionLinearLift_lift_tmul]
      simp
  exact LinearMap.congr_fun h R

/-- `(S ⊗̂ S)(R) = R` in the completed tensor power of order `2`, for the antipode `S` and a
universal R-matrix `R` of a topological Hopf algebra: under an identification `e` of the power
of order `2` with the completed tensor product that sends the image of `x₀ ⊗ x₁` to `x₀ ⊗̂ x₁`,
the map `S^{⊗̂ 2}` fixes the element that corresponds to `R`. -/
theorem completedPowerMap_two_antipode_rMatrix (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R)
    (e : completedPower k A 2 ≃ₗ[k⟦X⟧] completedTensor k A A)
    (he : ∀ x : Fin 2 → A,
      e (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) = tmul k (x 0) (x 1)) :
    completedPowerMap k 2 S (e.symm R) = e.symm R := by
  have key : e.toLinearMap ∘ₗ completedPowerMap k 2 S =
      completionLinearMap k (TensorProduct.map S S) ∘ₗ e.toLinearMap :=
    completedPower_linearMap_ext k fun x => by
      change e (completedPowerMap k 2 S (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x))) =
        completionLinearMap k (TensorProduct.map S S)
          (e (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)))
      rw [completedPowerMap_tprod, he, he, completionLinearMap_map_tmul]
  apply e.injective
  have h1 : e (completedPowerMap k 2 S (e.symm R)) =
      completionLinearMap k (TensorProduct.map S S) (e (e.symm R)) :=
    LinearMap.congr_fun key (e.symm R)
  rw [h1, e.apply_symm_apply, hR.completionLinearMap_map_antipode k h]

/-- The source's ribbon element.  In a topological ribbon Hopf algebra, with antipode `S`,
universal R-matrix `R`, Drinfeld element `u = ∑ S(R₂) R₁`, a central invertible element `r` with
`r² = u S(u)` and the balanced element `g = u r⁻¹`, the sum `∑ S(R₁) g R₂` is the ribbon element
`r` and the sum `∑ R₂ g R₁` is its inverse, on both sides. -/
theorem ribbonElement_eq_and_ribbonInverse_mul (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (hr : IsUnit r) (hc : ∀ x : A, r * x = x * r)
    (hrr : r * r = drinfeldElement k S R * S (drinfeldElement k S R))
    (hg : g * r = drinfeldElement k S R) :
    ribbonFormula k S R g = r ∧ ribbonInverse k R g * r = 1 ∧ r * ribbonInverse k R g = 1 :=
  ⟨hR.completionLinearLift_antipode_mul_mul_eq k h hr hc hrr hg,
    hR.completionLinearLift_mul_mul_mul_eq_one k h hr hc hg,
    hR.mul_completionLinearLift_mul_mul_eq_one k h hr hc hg⟩

/-- The twist element of a topological ribbon Hopf algebra is `r ^ ε`, the ribbon element `r`
for the sign `ε = 1` and its inverse for `ε = -1`. -/
theorem twistElement_eq_zpow (h : IsAntipode k Δ ε S) (hR : IsUniversalRMatrix k Δ R)
    (hr : IsUnit r) (hc : ∀ x : A, r * x = x * r)
    (hrr : r * r = drinfeldElement k S R * S (drinfeldElement k S R))
    (hg : g * r = drinfeldElement k S R) (σ : ℤˣ) :
    twistElement k S R g σ = ((hr.unit ^ (σ : ℤ) : Aˣ) : A) := by
  obtain ⟨h1, -, h3⟩ := ribbonElement_eq_and_ribbonInverse_mul k h hR hr hc hrr hg
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [twistElement, if_pos rfl, h1]
    simp
  · rw [twistElement, if_neg (by decide)]
    rw [Units.val_neg, Units.val_one, zpow_neg, zpow_one]
    exact Units.eq_inv_of_mul_eq_one_left (u := hr.unit) h3

/-- The laws of the ribbon element from the balanced element alone.  In a topological
quasitriangular Hopf algebra let `g` be an element with `g x = S²(x) g` for all `x`.  Then the sum
`∑ S(R₁) g R₂` is `S(u) g`, for the Drinfeld element `u = ∑ S(R₂) R₁`, and it is central. -/
theorem ribbonElement_central_of_balanced (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (hg : ∀ x : A, g * x = S (S x) * g) :
    ribbonFormula k S R g = S (drinfeldElement k S R) * g ∧
      ∀ x : A, ribbonFormula k S R g * x = x * ribbonFormula k S R g := by
  have e : ribbonFormula k S R g = S (drinfeldElement k S R) * g :=
    h.completionLinearLift_antipode_mul_mul k hg R
  exact ⟨e, fun x => by rw [e, hR.antipode_drinfeldElement_mul_central k h hg]⟩

/-- The general formula for the ribbon element in a quasitriangular Hopf algebra with an element
`g` that conjugates as the square of the antipode: `∑ S(R₁) g R₂ = (∑ R₁ S(R₂)) g`. -/
theorem ribbonFormula_eq_sum_mul (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (hg : ∀ x : A, g * x = S (S x) * g) :
    ribbonFormula k S R g = completionLinearLift k
      (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂ LinearMap.id S)) R * g := by
  rw [(ribbonElement_central_of_balanced k h hR hg).1]
  congr 1
  have key : S ∘ₗ completionLinearLift k
        (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ LinearMap.id S)) =
      completionLinearLift k
        (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂ LinearMap.id S)) ∘ₗ
        completionLinearMap k (TensorProduct.map S S) :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, completionLinearMap_map_tmul,
        completionLinearLift_lift_tmul, completionLinearLift_lift_tmul]
      simp [h.map_mul k]
  calc S (drinfeldElement k S R)
      = completionLinearLift k
          (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂ LinearMap.id S))
          (completionLinearMap k (TensorProduct.map S S) R) := LinearMap.congr_fun key R
    _ = _ := by rw [hR.completionLinearMap_map_antipode k h]

/-- If moreover `g² S(u) = u`, the square of `r = ∑ S(R₁) g R₂` is `u S(u)` and `g r = u`: the
element `r` satisfies the source's axiom `r² = u S(u)` and `g` is its balanced element. -/
theorem ribbonElement_mul_self_of_balanced (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (hg : ∀ x : A, g * x = S (S x) * g)
    (hgg : g * g * S (drinfeldElement k S R) = drinfeldElement k S R) :
    ribbonFormula k S R g * ribbonFormula k S R g =
        drinfeldElement k S R * S (drinfeldElement k S R) ∧
      g * ribbonFormula k S R g = drinfeldElement k S R := by
  rw [(ribbonElement_central_of_balanced k h hR hg).1]
  exact ⟨hR.antipode_drinfeldElement_mul_mul_self k h hg hgg,
    hR.mul_antipode_drinfeldElement_mul k h hg hgg⟩

/-- If moreover `S(g) g = 1`, the antipode fixes `r = ∑ S(R₁) g R₂`: the source's axiom
`S(r) = r`. -/
theorem antipode_ribbonElement_of_balanced (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (hg : ∀ x : A, g * x = S (S x) * g)
    (hgg : g * g * S (drinfeldElement k S R) = drinfeldElement k S R) (hS : S g * g = 1) :
    S (ribbonFormula k S R g) = ribbonFormula k S R g := by
  rw [(ribbonElement_central_of_balanced k h hR hg).1]
  exact hR.antipode_antipode_drinfeldElement_mul k h hg hgg hS

/-- The source's twist forms.  For a core subalgebra `B` of a topological ribbon Hopf algebra
with ribbon element `r`, the elements `r` and `r⁻¹` lie in the closure of `B`, and for two
families that present the clasp element the twist form of `B` for the sign `σ` is the pairing
`T(y) = ⟨r ^ σ, y⟩` with the clasp form for them: `T₊(y) = ⟨r, y⟩` and `T₋(y) = ⟨r⁻¹, y⟩`. -/
theorem isTwistForm_iff_apply_zpow (h : IsAntipode k Δ ε S) (hR : IsUniversalRMatrix k Δ R)
    (hr : IsUnit r) (hc : ∀ x : A, r * x = x * r)
    (hrr : r * r = drinfeldElement k S R * S (drinfeldElement k S R))
    (hg : g * r = drinfeldElement k S R) {B : Subalgebra k⟦X⟧ A}
    (hB : IsCoreSubalgebra k Δ S R g B) {ι : Type*} (c' c'' : ι → B) :
    ∃ hmem : ∀ σ : ℤˣ, ((hr.unit ^ (σ : ℤ) : Aˣ) : A) ∈ closure k (Subalgebra.toSubmodule B),
      ∀ (σ : ℤˣ) (T : B →ₗ[k⟦X⟧] k⟦X⟧), IsTwistForm k hB c' c'' σ T ↔
        IsClaspPresentation k S R B c' c'' ∧
          ∃ L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧,
            IsClaspForm k B c' c'' L ∧
              ∀ y : B, T y = L ⟨((hr.unit ^ (σ : ℤ) : Aˣ) : A), hmem σ⟩ y := by
  have e := twistElement_eq_zpow k h hR hr hc hrr hg
  refine ⟨fun σ => e σ ▸ hB.twistElement_mem_closure k σ, fun σ T => ?_⟩
  have e' : (⟨twistElement k S R g σ, hB.twistElement_mem_closure k σ⟩ :
      closure k (Subalgebra.toSubmodule B)) =
      ⟨((hr.unit ^ (σ : ℤ) : Aˣ) : A), e σ ▸ hB.twistElement_mem_closure k σ⟩ :=
    Subtype.ext (e σ)
  unfold IsTwistForm
  rw [e']
  exact and_congr_right fun _ =>
    ⟨fun ⟨_, L, hL, hT⟩ => ⟨L, hL, LinearMap.ext_iff.mp hT⟩,
      fun ⟨L, hL, hT⟩ => ⟨hL.existsUnique_hasSum, L, hL, LinearMap.ext hT⟩⟩

/-- `L(x, 1) = ε(x)` when the slice of the clasp element by a form `ε` on its second factor is `1`:
the coordinates of `1` are then the values `ε(c''(i))`. -/
theorem IsClaspForm.apply_one_of_slice_eq_one
    {B : Subalgebra k⟦X⟧ A} {ι : Type*} {c' c'' : ι → B} (hc : IsClaspPresentation k S R B c' c'')
    (hε : completedTensorSliceLeft ε.toLinearMap (claspElement k S R) = 1)
    {L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧}
    (hL : IsClaspForm k B c' c'' L) (x : closure k (Subalgebra.toSubmodule B)) :
    L x 1 = ε (x : A) := by
  have := hc.isTopologicalBasis_left.isAdicComplete
  have hb : IsZeroConvergent k fun j => ε (c'' j : A) :=
    hc.isZeroConvergent_right.map k ε.toLinearMap
  obtain ⟨y, hy⟩ := (hb.smul_right k c').exists_hasSum k
  have hy' := hy.map k B.val.toLinearMap
  have h1 := hc.hasSum.map k (completedTensorSliceLeft ε.toLinearMap)
  rw [hε] at h1
  simp only [completedTensorSliceLeft_tmul, AlgHom.toLinearMap_apply] at h1
  have e : y = 1 := Subtype.ext (by simpa using hy'.unique k h1)
  subst e
  obtain ⟨a, ha⟩ := hL.exists_hasSum x
  have h2 := hL.hasSum_apply x a 1 _ ha hb hy
  have h3 := ha.map k ε.toLinearMap
  simp only [AlgHom.toLinearMap_apply, map_smul, smul_eq_mul] at h3
  exact h2.unique k h3

/-- The value of the twist forms at the unit: in a topological Hopf algebra with a universal
R-matrix, for an element `g` with `ε(g) = 1`, such as a balanced group-like element, both twist
forms of a core subalgebra take the value `1` at `1`.  So neither is the zero form. -/
theorem IsTwistForm.apply_one (h : IsAntipode k Δ ε S) (hR : IsUniversalRMatrix k Δ R)
    (hg : ε g = 1) {B : Subalgebra k⟦X⟧ A} {hB : IsCoreSubalgebra k Δ S R g B} {ι : Type*}
    {c' c'' : ι → B} {σ : ℤˣ} {T : B →ₗ[k⟦X⟧] k⟦X⟧} (hT : IsTwistForm k hB c' c'' σ T) :
    T 1 = 1 := by
  let er : completedTensor k A A →ₐ[k⟦X⟧] A :=
    completedTensorLift k (AlgHom.id k⟦X⟧ A) ((Algebra.ofId k⟦X⟧ A).comp ε)
      fun a b => Algebra.commute_algebraMap_right (ε b) a
  have her : ∀ a b : A, er (tmul k a b) = ε b • a := fun a b =>
    (completedTensorLift_tmul k _ _ _ a b).trans
      ((Algebra.commutes (ε b) a).symm.trans (Algebra.smul_def (ε b) a).symm)
  have hslice : completedTensorSliceLeft ε.toLinearMap = er.toLinearMap :=
    completedTensor_linearMap_ext k fun a b => by
      rw [completedTensorSliceLeft_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, her]
  have hεS : ∀ x : A, ε (S x) = ε x := fun x => by
    have key : ε.toLinearMap ∘ₗ mulMap k S LinearMap.id =
        ε.toLinearMap ∘ₗ S ∘ₗ mulMap k LinearMap.id
          (Algebra.linearMap k⟦X⟧ A ∘ₗ ε.toLinearMap) :=
      completedTensor_linearMap_ext k fun a b => by
        simp only [LinearMap.comp_apply, mulMap_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply,
          Algebra.linearMap_apply]
        rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, map_smul, map_mul, smul_eq_mul,
          mul_comm]
    have e := LinearMap.congr_fun key (Δ x)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at e
    rw [h.mul_antipode_comul, h.isBialgebra.mulMap_comul_counit, AlgHom.commutes] at e
    exact e.symm.trans (Algebra.algebraMap_self_apply _)
  obtain ⟨M, hM⟩ : ∃ M : completedTensor k A k⟦X⟧ →ₐ[k⟦X⟧] A,
      ∀ (a : A) (r : k⟦X⟧), M (tmul k a r) = r • a :=
    ⟨completedTensorLift k (AlgHom.id k⟦X⟧ A) (Algebra.ofId k⟦X⟧ A)
      (fun a r => Algebra.commute_algebraMap_right r a),
      fun a r => (completedTensorLift_tmul k _ _ _ a r).trans
        ((Algebra.commutes r a).symm.trans (Algebra.smul_def r a).symm)⟩
  have hR1 : er R = 1 := by
    have h1 := completedTensorMap_id_counit_of_isUniversalRMatrix k hR ε
      h.isBialgebra.comul_counit
    have e : er.toLinearMap =
        M.toLinearMap ∘ₗ (completedTensorMap k (AlgHom.id k⟦X⟧ A) ε).toLinearMap :=
      completedTensor_linearMap_ext k fun a b => by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, completedTensorMap_tmul, hM,
          her, AlgHom.id_apply]
    exact (LinearMap.congr_fun e R).trans ((congrArg M h1).trans (map_one M))
  obtain ⟨M', hM'⟩ : ∃ M : completedTensor k k⟦X⟧ A →ₐ[k⟦X⟧] A,
      ∀ (r : k⟦X⟧) (a : A), M (tmul k r a) = r • a :=
    ⟨completedTensorLift k (Algebra.ofId k⟦X⟧ A) (AlgHom.id k⟦X⟧ A)
      (fun r a => Algebra.commute_algebraMap_left r a),
      fun r a => (completedTensorLift_tmul k _ _ _ r a).trans (Algebra.smul_def r a).symm⟩
  have hR2 : er (completedTensorComm k A A R) = 1 := by
    have h1 := completedTensorMap_counit_id_of_isUniversalRMatrix k hR ε
      h.isBialgebra.counit_comul
    have e : er.toLinearMap ∘ₗ (completedTensorComm k A A).toLinearMap =
        M'.toLinearMap ∘ₗ (completedTensorMap k ε (AlgHom.id k⟦X⟧ A)).toLinearMap :=
      completedTensor_linearMap_ext k fun a b => by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, completedTensorMap_tmul, hM',
          completedTensorComm_tmul, her, AlgHom.id_apply]
    exact (LinearMap.congr_fun e R).trans ((congrArg M' h1).trans (map_one M'))
  have hclasp : completedTensorSliceLeft ε.toLinearMap (claspElement k S R) = 1 := by
    have e : er.toLinearMap ∘ₗ completionLinearMap k (TensorProduct.map S LinearMap.id) =
        S ∘ₗ er.toLinearMap :=
      completedTensor_linearMap_ext k fun a b => by
        simp only [LinearMap.comp_apply, completionLinearMap_map_tmul, AlgHom.toLinearMap_apply,
          her, map_smul, LinearMap.id_apply]
    rw [hslice, claspElement]
    refine (LinearMap.congr_fun e _).trans ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hR1, hR2, one_mul, h.map_one k]
  have key : ∀ φ : A →ₗ[k⟦X⟧] A →ₗ[k⟦X⟧] A, (∀ a b, ε (φ a b) = ε a * ε b) →
      ε (completionLinearLift k (TensorProduct.lift φ) R) = 1 := fun φ hφ => by
    have e : ε.toLinearMap ∘ₗ completionLinearLift k (TensorProduct.lift φ) =
        ε.toLinearMap ∘ₗ er.toLinearMap :=
      completedTensor_linearMap_ext k fun a b => by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
        rw [completionLinearLift_lift_tmul, hφ, her, map_smul, smul_eq_mul, mul_comm]
    refine (LinearMap.congr_fun e R).trans ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hR1, map_one]
  obtain ⟨hc, -, L, hL, rfl⟩ := hT
  rw [IsClaspForm.apply_one_of_slice_eq_one k hc hclasp hL]
  change ε (twistElement k S R g σ) = 1
  unfold twistElement ribbonFormula ribbonInverse
  split_ifs <;> refine key _ fun a b => ?_
  · simp [hg, hεS]
  · simp [hg, mul_comm]

end TopologicalRibbon

/-! ### Consequences of the clauses for subalgebras -/

section Subalgebras

variable {ι : Type*}

/-- A topological Hopf subalgebra has no `h`-torsion: it is topologically free. -/
theorem IsTopologicalHopfSubalgebra.eq_zero_of_X_smul_eq_zero
    {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {S : A →ₗ[k⟦X⟧] A} {B : Subalgebra k⟦X⟧ A}
    (hB : IsTopologicalHopfSubalgebra k Δ S B) {x : A} (hx : x ∈ B)
    (h : (X : k⟦X⟧) • x = 0) : x = 0 := by
  obtain ⟨s, hs⟩ := hB.isTopologicallyFree
  have h1 : (X ^ 1 : k⟦X⟧) • (⟨x, hx⟩ : B) = 0 := Subtype.ext (by rw [pow_one]; exact h)
  exact congrArg Subtype.val (hs.eq_zero_of_X_pow_smul_eq_zero h1)

/-- The coproduct of an element of a topological Hopf subalgebra `B` lies in `B ⊗̂ B`: two
linear forms that agree on `B`, tensored with a third form, take the same value on it. -/
theorem IsTopologicalHopfSubalgebra.completedTensorForm_comul_congr
    {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {S : A →ₗ[k⟦X⟧] A} {B : Subalgebra k⟦X⟧ A}
    (hB : IsTopologicalHopfSubalgebra k Δ S B) (φ φ' ψ : A →ₗ[k⟦X⟧] k⟦X⟧)
    (hφ : ∀ y ∈ B, φ y = φ' y) {x : A} (hx : x ∈ B) :
    completedTensorForm k φ ψ (Δ x) = completedTensorForm k φ' ψ (Δ x) := by
  obtain ⟨z, hz⟩ := hB.comul_mem x hx
  have h0 : completedTensorForm k φ ψ ∘ₗ (completedTensorMap k B.val B.val).toLinearMap =
      completedTensorForm k φ' ψ ∘ₗ (completedTensorMap k B.val B.val).toLinearMap :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        completedTensorMap_tmul, completedTensorForm_tmul, completedTensorForm_tmul]
      exact congrArg (· * ψ b) (hφ a a.2)
  rw [← hz]
  exact LinearMap.congr_fun h0 z

/-- The two families of a presentation determine the clasp element that they present. -/
theorem IsClaspPresentation.presented_unique {B : Subalgebra k⟦X⟧ A} {S S' : A →ₗ[k⟦X⟧] A}
    {R R' : completedTensor k A A} {c' c'' : ι → B} (hc : IsClaspPresentation k S R B c' c'')
    (hd : IsClaspPresentation k S' R' B c' c'') : claspElement k S R = claspElement k S' R' :=
  hc.hasSum.unique k hd.hasSum

/-- The presented element against the algebraic notion.  For a Hopf algebra over `k⟦X⟧` and a
two-tensor `R` of the algebraic tensor square, two families that present the clasp element, for
the antipode and the image of `R`, sum to the image of the algebraic clasp element
`Hopf.claspElement`. -/
theorem IsClaspPresentation.hasSum_toCompletion {H : Type*} [Ring H] [HopfAlgebra k⟦X⟧ H]
    {R : H ⊗[k⟦X⟧] H} {B : Subalgebra k⟦X⟧ H} {c' c'' : ι → B}
    (hc : IsClaspPresentation k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R) B
      c' c'') :
    HasSum k (fun i => tmul k (c' i : H) (c'' i : H))
      (toCompletion k (H ⊗[k⟦X⟧] H) (Hopf.claspElement k⟦X⟧ R)) := by
  have h := hc.hasSum
  rwa [claspElement_toCompletion] at h

/-- The presented clasp element lies in the closure of `B ⊗ B` in `A ⊗̂ A`. -/
theorem IsClaspPresentation.claspElement_mem_closure {B : Subalgebra k⟦X⟧ A}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {c' c'' : ι → B}
    (hc : IsClaspPresentation k S R B c' c'') :
    claspElement k S R ∈
      closure k (Submodule.span k⟦X⟧ {z | ∃ x ∈ B, ∃ y ∈ B, tmul k x y = z}) := by
  intro n
  obtain ⟨F, hF⟩ := hc.hasSum n
  obtain ⟨y, hy⟩ := hF F (Finset.Subset.refl F)
  exact ⟨∑ i ∈ F, tmul k (c' i : A) (c'' i : A), Submodule.sum_mem _ fun i _ =>
    Submodule.subset_span ⟨_, (c' i).2, _, (c'' i).2, rfl⟩, y, hy⟩

/-- The presented clasp element lies in the image of `B ⊗̂ A` in `A ⊗̂ A`, and in the image of
`A ⊗̂ B`: the sum `∑ c'(i) ⊗̂ c''(i)` converges in `B ⊗̂ A` because the family `c''` tends to `0`
in `A`, and in `A ⊗̂ B` because the family `c'` does. -/
theorem IsClaspPresentation.claspElement_mem_range {B : Subalgebra k⟦X⟧ A}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {c' c'' : ι → B}
    (hc : IsClaspPresentation k S R B c' c'') :
    claspElement k S R ∈ (completedTensorMap k B.val (AlgHom.id k⟦X⟧ A)).range ∧
      claspElement k S R ∈ (completedTensorMap k (AlgHom.id k⟦X⟧ A) B.val).range := by
  constructor
  · have h0 : IsZeroConvergent k fun i => tmul k (c' i) (c'' i : A) :=
      (isZeroConvergent_iff k).2 fun n => by
        obtain ⟨F, hF⟩ := (isZeroConvergent_iff k).1 hc.isZeroConvergent_right n
        refine ⟨F, fun i hi => ?_⟩
        obtain ⟨y, hy⟩ := hF i hi
        exact ⟨tmul k (c' i) y, by rw [hy, tmul_smul]⟩
    obtain ⟨s, hs⟩ := h0.exists_hasSum k
    have h1 := hs.map k (completedTensorMap k B.val (AlgHom.id k⟦X⟧ A)).toLinearMap
    exact ⟨s, h1.unique k hc.hasSum⟩
  · have h0 : IsZeroConvergent k fun i => tmul k (c' i : A) (c'' i) :=
      (isZeroConvergent_iff k).2 fun n => by
        obtain ⟨F, hF⟩ := (isZeroConvergent_iff k).1 hc.isZeroConvergent_left n
        refine ⟨F, fun i hi => ?_⟩
        obtain ⟨y, hy⟩ := hF i hi
        exact ⟨tmul k y (c'' i), by rw [hy, smul_tmul]⟩
    obtain ⟨s, hs⟩ := h0.exists_hasSum k
    have h1 := hs.map k (completedTensorMap k (AlgHom.id k⟦X⟧ A) B.val).toLinearMap
    exact ⟨s, h1.unique k hc.hasSum⟩

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- A core subalgebra `B` is stable under the adjoint action: if `Δ a = b ⊗̂ c`, then
`b x S(c)` lies in `B` for every `x` in `B`. -/
theorem IsCoreSubalgebra.mul_mul_antipode_mem {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A}
    (hB : IsCoreSubalgebra k Δ S R g B) {a b c : A} (ha : Δ a = tmul k b c) {x : A}
    (hx : x ∈ B) : b * x * S c ∈ B := by
  have h := hB.adjoint_mem a x hx
  rwa [adjoint_of_comul_eq_tmul k Δ S ha] at h

/-- A core subalgebra is stable under conjugation by the group-like units whose antipode is
their inverse. -/
theorem IsCoreSubalgebra.conj_mem {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A}
    (hB : IsCoreSubalgebra k Δ S R g B) {u : Aˣ} (hu : Δ u = tmul k (u : A) (u : A))
    (hS : S u = ((u⁻¹ : Aˣ) : A)) {x : A} (hx : x ∈ B) :
    (u : A) * x * ((u⁻¹ : Aˣ) : A) ∈ B := by
  have h := IsCoreSubalgebra.mul_mul_antipode_mem k hB hu hx
  rwa [hS] at h

/-- A core subalgebra is stable under the commutators with the primitive elements. -/
theorem IsCoreSubalgebra.commutator_mem {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A}
    (hB : IsCoreSubalgebra k Δ S R g B) {a : A} (ha : Δ a = tmul k a 1 + tmul k 1 a)
    (hS : S a = -a) (hS1 : S 1 = 1) {x : A} (hx : x ∈ B) : a * x - x * a ∈ B := by
  have h := hB.adjoint_mem a x hx
  rwa [adjoint_of_primitive k Δ S ha hS hS1] at h

/-- The closure of a core subalgebra is stable under the adjoint action. -/
theorem IsCoreSubalgebra.adjoint_mem_closure {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A}
    (hB : IsCoreSubalgebra k Δ S R g B) (a : A) {x : A}
    (hx : x ∈ closure k (Subalgebra.toSubmodule B)) :
    adjoint k Δ S a x ∈ closure k (Subalgebra.toSubmodule B) := by
  intro n
  obtain ⟨w, hw, y, hy⟩ := hx n
  refine ⟨adjoint k Δ S a w, hB.adjoint_mem a w hw, adjoint k Δ S a y, ?_⟩
  have h1 : x = w + (X ^ n : k⟦X⟧) • y := by rw [← hy]; abel
  rw [h1, (adjoint_add k Δ S a a w _).2, adjoint_smul, add_sub_cancel_left]

/-- The antipode maps the closure of a core subalgebra into itself; in particular the image
`S(g)` of the balanced element, its inverse in a ribbon Hopf algebra, lies in the closure. -/
theorem IsCoreSubalgebra.antipode_mem_closure {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A}
    (hB : IsCoreSubalgebra k Δ S R g B) :
    (∀ x ∈ closure k (Subalgebra.toSubmodule B), S x ∈ closure k (Subalgebra.toSubmodule B)) ∧
      S g ∈ closure k (Subalgebra.toSubmodule B) := by
  have h : ∀ x ∈ closure k (Subalgebra.toSubmodule B),
      S x ∈ closure k (Subalgebra.toSubmodule B) := fun x hx n => by
    obtain ⟨w, hw, y, hy⟩ := hx n
    exact ⟨S w, hB.antipode_mem w hw, S y, by rw [← map_sub, hy, map_smul]⟩
  exact ⟨h, h g hB.balanced_mem⟩

/-- The two-tensor `(S ⊗̂ id)(R)`, the inverse of `R` for a universal R-matrix, lies in the
closure of `B ⊗ B` for a core subalgebra `B`. -/
theorem IsCoreSubalgebra.antipode_rMatrix_mem_closure {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A}
    (hB : IsCoreSubalgebra k Δ S R g B) :
    completionLinearMap k (TensorProduct.map S LinearMap.id) R ∈
      closure k (Submodule.span k⟦X⟧ {z | ∃ x ∈ B, ∃ y ∈ B, tmul k x y = z}) := by
  intro n
  obtain ⟨w, hw, y, hy⟩ := hB.rMatrix_mem n
  have hle : Submodule.span k⟦X⟧ {z | ∃ x ∈ B, ∃ y ∈ B, tmul k x y = z} ≤
      (Submodule.span k⟦X⟧ {z | ∃ x ∈ B, ∃ y ∈ B, tmul k x y = z}).comap
        (completionLinearMap k (TensorProduct.map S LinearMap.id)) := by
    refine Submodule.span_le.2 ?_
    rintro z ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, completionLinearMap_map_tmul]
    exact Submodule.subset_span ⟨S x, hB.antipode_mem x hx, y, hy, rfl⟩
  exact ⟨_, hle hw, completionLinearMap k (TensorProduct.map S LinearMap.id) y, by
    rw [← map_sub, hy, map_smul]⟩

end Subalgebras

/-! ### The functions on `ℤ/2 × ℤ/2`: a core subalgebra of rank four -/

section Quad

open Quad QuadFun ConvergentSanity

variable (k : Type) [CommRing k]

attribute [local instance] QuadFun.isAdicComplete

-- inhabitant: IsTopologicalHopfSubalgebra isTopologicalHopfSubalgebra_quadFun
/-- The whole algebra of functions on `ℤ/2 × ℤ/2` is a topological Hopf subalgebra of
itself. -/
theorem isTopologicalHopfSubalgebra_quadFun :
    IsTopologicalHopfSubalgebra k (QuadFun.comul k) LinearMap.id
      (⊤ : Subalgebra k⟦X⟧ (QuadFun k)) where
  isTopologicallyFree :=
    isTopologicallyFree_of_isTopologicalBasis k (isTopologicalBasis_quadDirac k)
  comul_mem := fun _ _ => completedTensorMap_top_val_surjective k _
  antipode_mem := fun _ _ => Algebra.mem_top
  exists_antipode_eq := fun x hx => ⟨x, hx, rfl⟩

/-- The clasp element of the algebra of functions on `ℤ/2 × ℤ/2`, with its universal R-matrix,
is `∑ δ_a ⊗̂ χ_a`. -/
theorem claspElement_quadFun :
    claspElement k LinearMap.id (QuadFun.rMatrix k) = ∑ a, tmul k (dirac k a) (chi k a) := by
  rw [claspElement, TensorProduct.map_id, completionLinearMap_id, LinearMap.id_apply,
    comm_rMatrix_mul_rMatrix]

/-- The functions on `ℤ/2 × ℤ/2` that factor through the product `(a₁, a₂) ↦ a₁ a₂`, which is
not a homomorphism of groups, are not a topological Hopf subalgebra, although they form a
topologically free subalgebra stable under the antipode: the evaluations at `(1, 0)` and at
`(0, 1)` agree on them, and the coproduct of the indicator function of `(1, 1)` takes the
values `1` at `((1, 0), (0, 1))` and `0` at `((0, 1), (0, 1))`. -/
theorem not_isTopologicalHopfSubalgebra_range_pullback_mul [Nontrivial k] :
    ¬ IsTopologicalHopfSubalgebra k (QuadFun.comul k) LinearMap.id
      (QuadFun.pullback k fun a => a.1 * a.2).range := by
  intro hB
  have h1 := IsTopologicalHopfSubalgebra.completedTensorForm_comul_congr k hB
    (LinearMap.proj (1, 0)) (LinearMap.proj (0, 1)) (LinearMap.proj (0, 1))
    (fun y hy => by
      obtain ⟨f, rfl⟩ := hy
      exact congrArg f (show ((1 : ZMod 2) * 0) = 0 * 1 by decide))
    (x := QuadFun.pullback k (fun a => a.1 * a.2) (Pi.single 1 1)) ⟨_, rfl⟩
  rw [completedTensorForm_proj_comul, completedTensorForm_proj_comul, pullback_apply,
    pullback_apply] at h1
  have e1 : (((1, 0) : Quad) + (0, 1)).1 * (((1, 0) : Quad) + (0, 1)).2 = 1 := by decide
  have e2 : (((0, 1) : Quad) + (0, 1)).1 * (((0, 1) : Quad) + (0, 1)).2 = 0 := by decide
  rw [e1, e2, Pi.single_eq_same, Pi.single_eq_of_ne (by decide)] at h1
  exact one_ne_zero h1

/-- A mismatched pair of families: the indicator functions, taken twice, do not present the
clasp element `∑ δ_a ⊗̂ χ_a` of the algebra of functions on `ℤ/2 × ℤ/2`. -/
theorem not_isClaspPresentation_quadDirac_quadDirac [Nontrivial k] :
    ¬ IsClaspPresentation k LinearMap.id (QuadFun.rMatrix k)
      (⊤ : Subalgebra k⟦X⟧ (QuadFun k)) (quadDirac k) (quadDirac k) := by
  intro h
  have h1 := h.hasSum.unique k (hasSum_sum k fun a => tmul k (dirac k a) (dirac k a))
  rw [claspElement_quadFun] at h1
  have h2 := congrArg (completedTensorForm k (LinearMap.proj 0) (LinearMap.proj (1, 0))) h1
  rw [map_sum, map_sum, Finset.sum_eq_single (0 : Quad), Finset.sum_eq_single (0 : Quad),
    completedTensorForm_tmul, completedTensorForm_tmul, LinearMap.proj_apply,
    LinearMap.proj_apply, LinearMap.proj_apply, dirac_apply, if_pos rfl, dirac_apply,
    if_neg (by decide), one_mul, mul_zero] at h2
  · have h3 : chi k 0 (1, 0) = 1 := by
      change ((chiSgn 0 (1, 0) : ℤ) : k⟦X⟧) = 1
      have h4 : chiSgn 0 (1, 0) = 1 := by decide
      rw [h4, Int.cast_one]
    rw [h3] at h2
    exact one_ne_zero h2
  · intro a _ ha
    rw [completedTensorForm_tmul, LinearMap.proj_apply, dirac_apply, if_neg (Ne.symm ha),
      zero_mul]
  · intro h0
    exact absurd (Finset.mem_univ _) h0
  · intro a _ ha
    rw [completedTensorForm_tmul, LinearMap.proj_apply, dirac_apply, if_neg (Ne.symm ha),
      zero_mul]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

/-- With the trivial two-tensor `R = 1 ⊗̂ 1` in the place of the universal R-matrix, the algebra
of functions on `ℤ/2 × ℤ/2` is not a core subalgebra of itself: the clasp element is then
`1 ⊗̂ 1`, and in a presentation `1 ⊗̂ 1 = ∑ c'(i) ⊗̂ c''(i)` with `c'` a topological basis every
`c''(i)` is a constant function, so that `c''` is not a topological basis. -/
theorem not_isCoreSubalgebra_quadFun_one [Nontrivial k] :
    ¬ IsCoreSubalgebra k (QuadFun.comul k) LinearMap.id 1 1
      (⊤ : Subalgebra k⟦X⟧ (QuadFun k)) := by
  classical
  intro hB
  obtain ⟨ι, c', c'', hp⟩ := hB.exists_presentation
  have hc : claspElement k LinearMap.id (1 : completedTensor k (QuadFun k) (QuadFun k)) =
      tmul k 1 1 := by
    rw [claspElement, TensorProduct.map_id, completionLinearMap_id, LinearMap.id_apply, map_one,
      mul_one, tmul_one_one]
  have key : ∀ j : ι, ∃ r : k⟦X⟧, ∀ e : Quad, (c'' j : QuadFun k) e = r := by
    intro j
    let lam : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧ := (LinearMap.proj j : (ι → k⟦X⟧) →ₗ[k⟦X⟧] k⟦X⟧) ∘ₗ
      hp.isTopologicalBasis_left.coord ∘ₗ
      (Subalgebra.topEquiv (R := k⟦X⟧) (A := QuadFun k)).symm.toLinearMap
    refine ⟨lam 1, fun e => ?_⟩
    have h1 := hp.hasSum.map k (completedTensorForm k lam (LinearMap.proj e))
    rw [hc, completedTensorForm_tmul, LinearMap.proj_apply, Pi.one_apply, mul_one] at h1
    have h2 : (fun i => completedTensorForm k lam (LinearMap.proj e)
        (tmul k (c' i : QuadFun k) (c'' i : QuadFun k))) =
        fun i => (Pi.single j 1 : ι → k⟦X⟧) i * (c'' i : QuadFun k) e := by
      funext i
      rw [completedTensorForm_tmul, LinearMap.proj_apply]
      congr 1
      change hp.isTopologicalBasis_left.coord (c' i) j = _
      rw [hp.isTopologicalBasis_left.coord_basis, Pi.single_apply, Pi.single_apply]
      simp [eq_comm]
    rw [h2] at h1
    have h3 := hasSum_of_eq_zero k (x := fun i => (Pi.single j 1 : ι → k⟦X⟧) i *
      (c'' i : QuadFun k) e) {j} fun i hi => by
        rw [Pi.single_eq_of_ne (by simpa using hi), zero_mul]
    rw [Finset.sum_singleton, Pi.single_eq_same, one_mul] at h3
    exact h3.unique k h1
  obtain ⟨b, ⟨-, hb⟩, -⟩ := hp.isTopologicalBasis_right.existsUnique_coord (quadDirac k 0)
  have h0 := hb.map k ((LinearMap.proj 0 : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧) ∘ₗ
    (⊤ : Subalgebra k⟦X⟧ (QuadFun k)).val.toLinearMap)
  have h1 := hb.map k ((LinearMap.proj (1, 0) : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧) ∘ₗ
    (⊤ : Subalgebra k⟦X⟧ (QuadFun k)).val.toLinearMap)
  have hfun : (fun i => ((LinearMap.proj 0 : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧) ∘ₗ
      (⊤ : Subalgebra k⟦X⟧ (QuadFun k)).val.toLinearMap) (b i • c'' i)) =
      fun i => ((LinearMap.proj (1, 0) : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧) ∘ₗ
        (⊤ : Subalgebra k⟦X⟧ (QuadFun k)).val.toLinearMap) (b i • c'' i) := by
    funext i
    obtain ⟨r, hr⟩ := key i
    change (b i • (c'' i : QuadFun k)) 0 = (b i • (c'' i : QuadFun k)) (1, 0)
    rw [Pi.smul_apply, Pi.smul_apply, hr, hr]
  rw [hfun] at h0
  have h2 := h0.unique k h1
  change dirac k 0 0 = dirac k 0 (1, 0) at h2
  rw [dirac_apply, dirac_apply, if_pos rfl, if_neg (by decide)] at h2
  exact one_ne_zero h2

variable [Algebra ℚ k]

-- inhabitant: IsClaspPresentation isClaspPresentation_quadFun
/-- The indicator functions and the characters present the clasp element of the algebra of
functions on `ℤ/2 × ℤ/2`. -/
theorem isClaspPresentation_quadFun :
    IsClaspPresentation k LinearMap.id (QuadFun.rMatrix k) (⊤ : Subalgebra k⟦X⟧ (QuadFun k))
      (quadDirac k) (quadChi k) where
  hasSum := by
    rw [claspElement_quadFun]
    exact hasSum_sum k fun a => tmul k (dirac k a) (chi k a)
  isTopologicalBasis_left := isTopologicalBasis_quadDirac k
  isTopologicalBasis_right := isTopologicalBasis_quadChi k
  isZeroConvergent_left := isZeroConvergent_of_finite k _
  isZeroConvergent_right := isZeroConvergent_of_finite k _

/-- The antipode acts on the first factor of the clasp element.  With the multiplication by a
function `m` with invertible values in the place of the antipode, the clasp element of the
algebra of functions on `ℤ/2 × ℤ/2` is `∑ m δ_a ⊗̂ χ_a`, where `m δ_a = m(a) • δ_a`: it is
presented by the families `m(a) • δ_a` and `χ_a`. -/
theorem isClaspPresentation_quadFun_mulLeft (m : Quad → k⟦X⟧ˣ) :
    IsClaspPresentation k (LinearMap.mulLeft k⟦X⟧ (fun a => (m a : k⟦X⟧) : QuadFun k))
      (QuadFun.rMatrix k) (⊤ : Subalgebra k⟦X⟧ (QuadFun k))
      (fun a => (m a : k⟦X⟧) • quadDirac k a) (quadChi k) where
  hasSum := by
    have e : claspElement k (LinearMap.mulLeft k⟦X⟧ (fun a => (m a : k⟦X⟧) : QuadFun k))
        (QuadFun.rMatrix k) = ∑ a, tmul k ((m a : k⟦X⟧) • dirac k a) (chi k a) := by
      rw [claspElement, comm_rMatrix_mul_rMatrix, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [completionLinearMap_map_tmul]
      refine congrArg (fun z => tmul k z (chi k a)) (funext fun b => ?_)
      by_cases hb : b = a <;> simp [dirac_apply, hb]
    rw [e]
    exact hasSum_sum k fun a => tmul k ((m a : k⟦X⟧) • dirac k a) (chi k a)
  isTopologicalBasis_left := by
    have h := isTopologicalBasis_of_linearEquiv_pi k
      ((LinearEquiv.piCongrRight fun a : Quad =>
        (LinearEquiv.smulOfUnit (m a) : k⟦X⟧ ≃ₗ[k⟦X⟧] k⟦X⟧)).trans
        (Subalgebra.topEquiv (R := k⟦X⟧) (A := QuadFun k)).symm.toLinearEquiv)
    have e : (fun a : Quad => ((LinearEquiv.piCongrRight fun a : Quad =>
        (LinearEquiv.smulOfUnit (m a) : k⟦X⟧ ≃ₗ[k⟦X⟧] k⟦X⟧)).trans
        (Subalgebra.topEquiv (R := k⟦X⟧) (A := QuadFun k)).symm.toLinearEquiv)
        (Pi.single a 1)) = fun a => (m a : k⟦X⟧) • quadDirac k a :=
      funext fun a => Subtype.ext (funext fun b => by
        change (m b : k⟦X⟧) • (Pi.single a 1 : QuadFun k) b = (m a : k⟦X⟧) • dirac k a b
        by_cases hb : b = a <;> simp [dirac_apply, hb])
    rwa [e] at h
  isTopologicalBasis_right := isTopologicalBasis_quadChi k
  isZeroConvergent_left := isZeroConvergent_of_finite k _
  isZeroConvergent_right := isZeroConvergent_of_finite k _

-- inhabitant: IsCoreSubalgebra isCoreSubalgebra_quadFun
/-- The algebra of functions on `ℤ/2 × ℤ/2` over `k⟦X⟧`, with the coproduct of the group, the
identity as antipode, the universal R-matrix `∑ (-1)^(a₁ b₂) • δ_a ⊗̂ δ_b` and the balanced
element `1`, is a core subalgebra of itself. -/
theorem isCoreSubalgebra_quadFun :
    IsCoreSubalgebra k (QuadFun.comul k) LinearMap.id (QuadFun.rMatrix k) 1
      (⊤ : Subalgebra k⟦X⟧ (QuadFun k)) where
  toIsTopologicalHopfSubalgebra := isTopologicalHopfSubalgebra_quadFun k
  adjoint_mem := fun _ _ _ => Algebra.mem_top
  rMatrix_mem := le_closure k _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨dirac k a, Algebra.mem_top, dirac k b, Algebra.mem_top, rfl⟩))
  balanced_mem := le_closure k _
    (Algebra.mem_top : (1 : QuadFun k) ∈ (⊤ : Subalgebra k⟦X⟧ (QuadFun k)))
  exists_presentation := ⟨Quad, quadDirac k, quadChi k, isClaspPresentation_quadFun k⟩

-- inhabitant: IsClaspForm isClaspForm_quadFun
/-- The clasp form of the algebra of functions on `ℤ/2 × ℤ/2`, for the indicator functions and
the characters: `⟨χ_a, δ_b⟩` is `1` for `a = b` and `0` otherwise. -/
theorem isClaspForm_quadFun :
    IsClaspForm k (⊤ : Subalgebra k⟦X⟧ (QuadFun k)) (quadDirac k) (quadChi k)
      (quadClaspForm k) where
  hasSum_apply := fun x a y b hx hb0 hy => by
    have hxa : (fourierEquiv k).symm (x : QuadFun k) = a :=
      (LinearEquiv.symm_apply_eq _).2 (hx.unique k (hasSum_smul_quadChi k a))
    have := (isTopologicalBasis_quadDirac k).isAdicComplete
    have hyb : (y : QuadFun k) = b := by
      have h1 := hy.unique k (hasSum_sum k fun i => b i • quadDirac k i)
      have h2 := congrArg (⊤ : Subalgebra k⟦X⟧ (QuadFun k)).val h1
      rw [map_sum] at h2
      rw [← sum_smul_dirac k b]
      exact h2
    have h3 := hasSum_sum k fun i => a i * b i
    have h4 : quadClaspForm k x y = ∑ i, a i * b i := by
      change quadPairing k (x : QuadFun k) (y : QuadFun k) = _
      rw [quadPairing_apply, hxa, hyb]
    rwa [← h4] at h3
  exists_hasSum := fun x => ⟨(fourierEquiv k).symm x, by
    have h := hasSum_smul_quadChi k ((fourierEquiv k).symm x)
    rwa [LinearEquiv.apply_symm_apply] at h⟩

/-- On the functions on `ℤ/2 × ℤ/2`, a form is a clasp form for the indicator functions and the
characters exactly when it is the form `⟨x, y⟩ = (1/4) ∑ χ_b(a) x(b) y(a)`. -/
theorem isClaspForm_quadFun_iff
    (L : closure k (Subalgebra.toSubmodule (⊤ : Subalgebra k⟦X⟧ (QuadFun k))) →ₗ[k⟦X⟧]
      (⊤ : Subalgebra k⟦X⟧ (QuadFun k)) →ₗ[k⟦X⟧] k⟦X⟧) :
    IsClaspForm k (⊤ : Subalgebra k⟦X⟧ (QuadFun k)) (quadDirac k) (quadChi k) L ↔
      L = quadClaspForm k :=
  ⟨fun hL => IsClaspForm.unique k (isTopologicalBasis_quadDirac k) hL (isClaspForm_quadFun k),
    fun h => h ▸ isClaspForm_quadFun k⟩

/-- The clasp form of the functions on `ℤ/2 × ℤ/2` pairs the unit with the counit, the
evaluation at `0`, on either side: `L(1, y) = y(0)` and `L(x, 1) = x(0)`. -/
theorem IsClaspForm.quadFun_one
    {L : closure k (Subalgebra.toSubmodule (⊤ : Subalgebra k⟦X⟧ (QuadFun k))) →ₗ[k⟦X⟧]
      (⊤ : Subalgebra k⟦X⟧ (QuadFun k)) →ₗ[k⟦X⟧] k⟦X⟧}
    (hL : IsClaspForm k (⊤ : Subalgebra k⟦X⟧ (QuadFun k)) (quadDirac k) (quadChi k) L) :
    (∀ y : (⊤ : Subalgebra k⟦X⟧ (QuadFun k)),
        L ⟨1, le_closure k _ (one_mem (⊤ : Subalgebra k⟦X⟧ (QuadFun k)))⟩ y =
          (y : QuadFun k) 0) ∧
      ∀ x : closure k (Subalgebra.toSubmodule (⊤ : Subalgebra k⟦X⟧ (QuadFun k))),
        L x 1 = (x : QuadFun k) 0 := by
  rw [(isClaspForm_quadFun_iff k L).1 hL]
  have hchi : ∀ a : Quad, (chiSgn a 0 : k⟦X⟧) = 1 := fun a => by
    have h : ∀ a : Quad, chiSgn a 0 = 1 := by decide
    rw [h a, Int.cast_one]
  have h1 : (fourierEquiv k).symm (1 : QuadFun k) = dirac k 0 := by
    rw [LinearEquiv.symm_apply_eq, fourierEquiv_dirac]
    funext b
    have h : ∀ b : Quad, chiSgn 0 b = 1 := by decide
    change (1 : k⟦X⟧) = ((chiSgn 0 b : ℤ) : k⟦X⟧)
    rw [h b, Int.cast_one]
  refine ⟨fun y => ?_, fun x => ?_⟩
  · change quadPairing k (1 : QuadFun k) (y : QuadFun k) = _
    rw [quadPairing_apply, h1]
    simp [dirac_apply]
  · change quadPairing k (x : QuadFun k) (1 : QuadFun k) = _
    rw [quadPairing_apply]
    have h2 := fourier_apply k ((fourierEquiv k).symm (x : QuadFun k)) 0
    have h3 : fourier k ((fourierEquiv k).symm (x : QuadFun k)) = (x : QuadFun k) :=
      (fourierEquiv k).apply_symm_apply _
    rw [h3] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hchi a, Pi.one_apply]

omit [Algebra ℚ k] in
/-- The ribbon element `∑ S(R₁) g R₂` of the algebra of functions on `ℤ/2 × ℤ/2` is the function
`a ↦ (-1)^(a₁ a₂)`. -/
theorem ribbonElement_quadFun :
    ribbonFormula k LinearMap.id (QuadFun.rMatrix k) 1 = ribbon k := by
  simp only [QuadFun.rMatrix, ribbonFormula, map_sum, map_smul, completionLinearLift_lift_tmul]
  have h : ∀ a b : Quad, (((LinearMap.mul k⟦X⟧ (QuadFun k)).compl₁₂
      (LinearMap.mulRight k⟦X⟧ (1 : QuadFun k) ∘ₗ LinearMap.id) LinearMap.id) (dirac k a))
        (dirac k b) = if a = b then dirac k a else 0 := fun a b => by
    change dirac k a * 1 * dirac k b = _
    rw [mul_one, dirac_mul_dirac]
  simp_rw [h, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact sum_smul_dirac k (ribbon k)

omit [Algebra ℚ k] in
/-- The inverse `∑ R₂ g R₁` of the ribbon element of the algebra of functions on `ℤ/2 × ℤ/2` is
the same function `a ↦ (-1)^(a₁ a₂)`: this ribbon element is its own inverse. -/
theorem ribbonInverse_quadFun :
    ribbonInverse k (QuadFun.rMatrix k) 1 = ribbon k := by
  simp only [QuadFun.rMatrix, ribbonInverse, map_sum, map_smul, completionLinearLift_lift_tmul]
  have h : ∀ a b : Quad, (((LinearMap.mul k⟦X⟧ (QuadFun k)).flip.compl₁₂ LinearMap.id
      (LinearMap.mulRight k⟦X⟧ (1 : QuadFun k))) (dirac k a)) (dirac k b) =
        if a = b then dirac k a else 0 := fun a b => by
    change dirac k b * 1 * dirac k a = _
    rw [mul_one, mul_comm, dirac_mul_dirac]
  simp_rw [h, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact sum_smul_dirac k (ribbon k)

omit [Algebra ℚ k] in
/-- The two formulas give elements of the algebra of functions on `ℤ/2 × ℤ/2` that are inverse
to each other. -/
theorem ribbonElement_mul_ribbonInverse_quadFun :
    ribbonFormula k LinearMap.id (QuadFun.rMatrix k) 1 *
      ribbonInverse k (QuadFun.rMatrix k) 1 = 1 := by
  rw [ribbonElement_quadFun, ribbonInverse_quadFun, ribbon_mul_ribbon]

omit [Algebra ℚ k] in
/-- The Drinfeld element `∑ S(R₂) R₁` of the algebra of functions on `ℤ/2 × ℤ/2` is the function
`a ↦ (-1)^(a₁ a₂)`. -/
theorem drinfeldElement_quadFun :
    drinfeldElement k LinearMap.id (QuadFun.rMatrix k) = ribbon k := by
  simp only [QuadFun.rMatrix, drinfeldElement, map_sum, map_smul, completionLinearLift_lift_tmul]
  have h : ∀ a b : Quad, (((LinearMap.mul k⟦X⟧ (QuadFun k)).flip.compl₁₂ LinearMap.id
      LinearMap.id) (dirac k a)) (dirac k b) = if a = b then dirac k a else 0 := fun a b => by
    change dirac k b * dirac k a = _
    rw [mul_comm, dirac_mul_dirac]
  simp_rw [h, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact sum_smul_dirac k (ribbon k)

omit [Algebra ℚ k] in
/-- The hypotheses of the tests of the laws of the ribbon element hold together: the functions on
`ℤ/2 × ℤ/2` are a topological ribbon Hopf algebra, with the identity as antipode, the universal
R-matrix of the bicharacter, the element `r = ∑ S(R₁) g R₂` as ribbon element, which is
invertible and central with `r² = u S(u)` for the Drinfeld element `u = ∑ S(R₂) R₁`, and the
balanced element `g = 1`, for which `g r = u`. -/
theorem ribbonElement_quadFun_laws :
    IsAntipode k (QuadFun.comul k) (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0) LinearMap.id ∧
      IsUniversalRMatrix k (QuadFun.comul k) (QuadFun.rMatrix k) ∧
      IsUnit (ribbonFormula k LinearMap.id (QuadFun.rMatrix k) 1) ∧
      (∀ x : QuadFun k, ribbonFormula k LinearMap.id (QuadFun.rMatrix k) 1 * x =
        x * ribbonFormula k LinearMap.id (QuadFun.rMatrix k) 1) ∧
      ribbonFormula k LinearMap.id (QuadFun.rMatrix k) 1 *
          ribbonFormula k LinearMap.id (QuadFun.rMatrix k) 1 =
        drinfeldElement k LinearMap.id (QuadFun.rMatrix k) *
          (LinearMap.id : QuadFun k →ₗ[k⟦X⟧] QuadFun k)
            (drinfeldElement k LinearMap.id (QuadFun.rMatrix k)) ∧
      1 * ribbonFormula k LinearMap.id (QuadFun.rMatrix k) 1 =
        drinfeldElement k LinearMap.id (QuadFun.rMatrix k) := by
  rw [ribbonElement_quadFun, drinfeldElement_quadFun]
  exact ⟨QuadFun.isAntipode k, QuadFun.isUniversalRMatrix k,
    IsUnit.of_mul_eq_one _ (ribbon_mul_ribbon k), fun x => mul_comm _ _, rfl, one_mul _⟩

-- inhabitant: IsTwistForm isTwistForm_quadFun
/-- The twist form `T₊` of the algebra of functions on `ℤ/2 × ℤ/2` is
`y ↦ (1/2) ∑ (-1)^(a₁ a₂) y(a)`. -/
theorem isTwistForm_quadFun :
    ∃ hB : IsCoreSubalgebra k (QuadFun.comul k) LinearMap.id (QuadFun.rMatrix k) 1
        (⊤ : Subalgebra k⟦X⟧ (QuadFun k)),
      IsTwistForm k hB (quadDirac k) (quadChi k) 1 (quadTwist k) :=
  ⟨isCoreSubalgebra_quadFun k, (IsClaspForm.isTwistForm_one_iff k (isCoreSubalgebra_quadFun k)
    (isClaspPresentation_quadFun k) (isClaspForm_quadFun k) (quadTwist k)).2 fun y => by
      rw [quadTwist_apply]
      change _ = quadPairing k (ribbonFormula k LinearMap.id (QuadFun.rMatrix k) 1)
        (y : QuadFun k)
      rw [quadPairing_apply, ribbonElement_quadFun, fourierEquiv_symm_ribbon]
      rfl⟩

/-- The twist form `T₋` of the algebra of functions on `ℤ/2 × ℤ/2` is the same form, the ribbon
element being its own inverse. -/
theorem isTwistForm_neg_quadFun :
    ∃ hB : IsCoreSubalgebra k (QuadFun.comul k) LinearMap.id (QuadFun.rMatrix k) 1
        (⊤ : Subalgebra k⟦X⟧ (QuadFun k)),
      IsTwistForm k hB (quadDirac k) (quadChi k) (-1) (quadTwist k) :=
  ⟨isCoreSubalgebra_quadFun k, (IsClaspForm.isTwistForm_neg_one_iff k
    (isCoreSubalgebra_quadFun k) (isClaspPresentation_quadFun k) (isClaspForm_quadFun k)
    (quadTwist k)).2 fun y => by
      rw [quadTwist_apply]
      change _ = quadPairing k (ribbonInverse k (QuadFun.rMatrix k) 1) (y : QuadFun k)
      rw [quadPairing_apply, ribbonInverse_quadFun, fourierEquiv_symm_ribbon]
      rfl⟩

/-- The twist form takes the value `(1/2) (-1)^(a₁ a₂)` on the indicator function `δ_a`. -/
theorem quadTwist_quadDirac (a : Quad) :
    quadTwist k (quadDirac k a) = (C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) * ribbon k a := by
  rw [quadTwist_apply]
  simp [quadDirac, Pi.single_apply]

/-- The twist form takes the value `1` on the unit. -/
theorem quadTwist_one : quadTwist k 1 = 1 := by
  rw [quadTwist_apply]
  simp only [OneMemClass.coe_one, Pi.one_apply, mul_one]
  rw [← Finset.mul_sum]
  have h := congrArg (Int.cast : ℤ → k⟦X⟧) sum_sgn_self
  push_cast at h
  change _ * ∑ a : Quad, (sgn a a : k⟦X⟧) = 1
  rw [h, half_mul_two]

/-- The value of the form `T₊` of order `1` on the unit of the completed tensor power is `1`:
this is the invariant computed from the trivial bottom tangle with one component framed by a
sign, a presentation of the 3-sphere. -/
theorem completedPowerForm_quadTwist_one :
    completedPowerForm k (fun _ : Fin 1 => quadTwist k) 1 = 1 := by
  rw [← map_one (toCompletion k _), PiTensorProduct.one_def, completedPowerForm_tprod]
  simp [quadTwist_one]

end Quad

/-! ### The double of a finite group: a ribbon Hopf algebra whose two twist forms differ -/

section Double

open HopfAlgebra ConvergentSanity

variable (k : Type) [CommRing k] (G : Type) [Group G] [Fintype G] [DecidableEq G]

attribute [local instance] GroupDouble.isAdicComplete

/-- The data of the double `D(G)` of a finite group over `k⟦X⟧`, with basis the elements
`δ_a b`: the coproduct is that of the Hopf algebra `D(G)`, read in the completed tensor square;
the universal R-matrix is `∑ δ_g ⊗̂ g`; the clasp element `(S ⊗̂ id)(R₂₁ R)` is the sum of the
tensors `c'(a, b) ⊗̂ c''(a, b)` of the two families `c'(a, b) = δ_{b⁻¹} a⁻¹` and
`c''(a, b) = δ_a b`. -/
theorem claspElement_groupDouble :
    (∀ x : HopfAlgebra.GroupDouble k⟦X⟧ G,
      GroupDouble.comul k G x = toCompletion k _ (Coalgebra.comul (R := k⟦X⟧) x)) ∧
    GroupDouble.rMatrix k G = ∑ g : G, tmul k (HopfAlgebra.GroupDouble.single k⟦X⟧ g 1)
      (HopfAlgebra.GroupDouble.ofGroup k⟦X⟧ g) ∧
    (∀ a b : G, (GroupDouble.claspLeft k G (a, b) : HopfAlgebra.GroupDouble k⟦X⟧ G) =
      HopfAlgebra.GroupDouble.single k⟦X⟧ b⁻¹ a⁻¹) ∧
    (∀ a b : G, (GroupDouble.claspRight k G (a, b) : HopfAlgebra.GroupDouble k⟦X⟧ G) =
      HopfAlgebra.GroupDouble.single k⟦X⟧ a b) ∧
    claspElement k (antipode k⟦X⟧) (GroupDouble.rMatrix k G) =
      ∑ p : G × G, tmul k (HopfAlgebra.GroupDouble.single k⟦X⟧ p.2⁻¹ p.1⁻¹)
        (HopfAlgebra.GroupDouble.single k⟦X⟧ p.1 p.2) := by
  refine ⟨fun x => rfl, ?_, fun a b => rfl, fun a b => rfl, ?_⟩
  · rw [GroupDouble.rMatrix, HopfAlgebra.GroupDouble.rMatrix, map_sum]
    rfl
  · exact (GroupDouble.hasSum_clasp k G).unique k (hasSum_sum k _)

/-- The clasp element of the double `D(G)` is presented by the two families
`c'(a, b) = δ_{b⁻¹} a⁻¹` and `c''(a, b) = δ_a b`. -/
theorem isClaspPresentation_groupDouble :
    IsClaspPresentation k (antipode k⟦X⟧) (GroupDouble.rMatrix k G)
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) (GroupDouble.claspLeft k G)
      (GroupDouble.claspRight k G) where
  hasSum := GroupDouble.hasSum_clasp k G
  isTopologicalBasis_left := GroupDouble.isTopologicalBasis_claspLeft k G
  isTopologicalBasis_right := GroupDouble.isTopologicalBasis_claspRight k G
  isZeroConvergent_left := isZeroConvergent_of_finite k _
  isZeroConvergent_right := isZeroConvergent_of_finite k _

/-- The double `D(G)` of a finite group over `k⟦X⟧` is a core subalgebra of itself, for its
coproduct, its antipode, its universal R-matrix `∑ δ_g ⊗̂ g` and the balanced element `1`.
This ribbon Hopf algebra is neither commutative nor cocommutative when `G` is not
commutative. -/
theorem isCoreSubalgebra_groupDouble :
    IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) where
  isTopologicallyFree := GroupDouble.isTopologicallyFree_top k G
  comul_mem := fun _ _ => completedTensorMap_top_val_surjective k _
  antipode_mem := fun _ _ => Algebra.mem_top
  exists_antipode_eq := fun x _ =>
    ⟨antipode k⟦X⟧ x, Algebra.mem_top, HopfAlgebra.GroupDouble.antipode_antipode x⟩
  adjoint_mem := fun _ _ _ => Algebra.mem_top
  rMatrix_mem := GroupDouble.rMatrix_mem_closure k G
  balanced_mem := le_closure k _ (Algebra.mem_top :
    (1 : HopfAlgebra.GroupDouble k⟦X⟧ G) ∈
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)))
  exists_presentation := ⟨G × G, GroupDouble.claspLeft k G, GroupDouble.claspRight k G,
    isClaspPresentation_groupDouble k G⟩

/-- The clasp form of `D(G)`: a form is the clasp form for the two families exactly when it is
`⟨x, y⟩ = ∑ x(a, b) y(b⁻¹, a⁻¹)`. -/
theorem isClaspForm_groupDouble_iff
    (L : closure k (Subalgebra.toSubmodule
        (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))) →ₗ[k⟦X⟧]
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) →ₗ[k⟦X⟧] k⟦X⟧) :
    IsClaspForm k (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))
        (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G) L ↔
      ∀ x y, L x y = ∑ p : G × G, (x : HopfAlgebra.GroupDouble k⟦X⟧ G) p *
        (y : HopfAlgebra.GroupDouble k⟦X⟧ G) (p.2⁻¹, p.1⁻¹) := by
  have h0 : IsClaspForm k (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))
      (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G) (GroupDouble.claspForm k G) :=
    ⟨fun x a y b hx _ hy => GroupDouble.hasSum_claspForm k G x a y b hx hy,
      GroupDouble.exists_hasSum_claspRight k G⟩
  constructor
  · intro hL x y
    rw [IsClaspForm.unique k (GroupDouble.isTopologicalBasis_claspLeft k G) hL h0,
      GroupDouble.claspForm_apply]
  · intro h
    have e : L = GroupDouble.claspForm k G :=
      LinearMap.ext fun x => LinearMap.ext fun y => by rw [h, GroupDouble.claspForm_apply]
    rw [e]
    exact h0

/-- The ribbon element `∑ S(R₁) g R₂` of `D(G)` is `∑ δ_a a⁻¹`, and the formula `∑ R₂ g R₁`
of its inverse gives `∑ δ_a a`. -/
theorem ribbonElement_groupDouble :
    ribbonFormula k (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1 =
        ∑ a : G, HopfAlgebra.GroupDouble.single k⟦X⟧ a a⁻¹ ∧
      ribbonInverse k (GroupDouble.rMatrix k G) 1 =
        ∑ a : G, HopfAlgebra.GroupDouble.single k⟦X⟧ a a := by
  constructor
  · rw [ribbonFormula, GroupDouble.rMatrix, completionLinearLift_toCompletion,
      GroupDouble.lift_antipode_mul_rMatrix]
    rfl
  · rw [ribbonInverse, GroupDouble.rMatrix, completionLinearLift_toCompletion,
      GroupDouble.lift_flip_mul_rMatrix]
    rfl

/-- In `D(G)` the element `∑ S(R₁) g R₂` is central and fixed by the antipode, and the element
`∑ R₂ g R₁` is its inverse. -/
theorem ribbonElement_groupDouble_central :
    (∀ x : HopfAlgebra.GroupDouble k⟦X⟧ G,
      ribbonFormula k (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1 * x =
        x * ribbonFormula k (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1) ∧
    antipode k⟦X⟧ (ribbonFormula k (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1) =
      ribbonFormula k (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1 ∧
    ribbonFormula k (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1 *
      ribbonInverse k (GroupDouble.rMatrix k G) 1 = 1 ∧
    ribbonInverse k (GroupDouble.rMatrix k G) 1 *
      ribbonFormula k (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1 = 1 := by
  rw [(ribbonElement_groupDouble k G).1, (ribbonElement_groupDouble k G).2]
  exact ⟨fun x => HopfAlgebra.GroupDouble.commute_ribbonElement x,
    HopfAlgebra.GroupDouble.antipode_ribbonElement,
    HopfAlgebra.GroupDouble.ribbonElement_mul_ribbonElementInv,
    HopfAlgebra.GroupDouble.ribbonElementInv_mul_ribbonElement⟩

/-- The twist form `T₊` of `D(G)`: a form is the twist form `T₊` for the two families exactly
when it is `y ↦ ∑ y(a, a⁻¹)`, the sum of the coefficients of the elements `δ_a a⁻¹`. -/
theorem isTwistForm_groupDouble :
    ∃ hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1
        (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)),
      ∀ T : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) →ₗ[k⟦X⟧] k⟦X⟧,
        IsTwistForm k hB (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G) 1 T ↔
          ∀ y : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)),
            T y = ∑ a : G, (y : HopfAlgebra.GroupDouble k⟦X⟧ G) (a, a⁻¹) := by
  refine ⟨isCoreSubalgebra_groupDouble k G, fun T => ?_⟩
  rw [IsClaspForm.isTwistForm_one_iff k (isCoreSubalgebra_groupDouble k G)
    (isClaspPresentation_groupDouble k G)
    ((isClaspForm_groupDouble_iff k G _).2 fun x y => GroupDouble.claspForm_apply k G x y) T]
  have e : ∀ h, GroupDouble.claspForm k G
      ⟨ribbonFormula k (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1, h⟩ =
        GroupDouble.twistPos k G := by
    rw [(ribbonElement_groupDouble k G).1]
    exact GroupDouble.claspForm_ribbonElement k G
  refine forall_congr' fun y => ?_
  rw [e, GroupDouble.twistPos_apply]

/-- The twist form `T₋` of `D(G)`: a form is the twist form `T₋` for the two families exactly
when it is `y ↦ ∑ y(a, a)`, the sum of the coefficients of the elements `δ_a a`. -/
theorem isTwistForm_neg_groupDouble :
    ∃ hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1
        (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)),
      ∀ T : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) →ₗ[k⟦X⟧] k⟦X⟧,
        IsTwistForm k hB (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G) (-1) T ↔
          ∀ y : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)),
            T y = ∑ a : G, (y : HopfAlgebra.GroupDouble k⟦X⟧ G) (a, a) := by
  refine ⟨isCoreSubalgebra_groupDouble k G, fun T => ?_⟩
  rw [IsClaspForm.isTwistForm_neg_one_iff k (isCoreSubalgebra_groupDouble k G)
    (isClaspPresentation_groupDouble k G)
    ((isClaspForm_groupDouble_iff k G _).2 fun x y => GroupDouble.claspForm_apply k G x y) T]
  have e : ∀ h, GroupDouble.claspForm k G
      ⟨ribbonInverse k (GroupDouble.rMatrix k G) 1, h⟩ = GroupDouble.twistNeg k G := by
    rw [(ribbonElement_groupDouble k G).2]
    exact GroupDouble.claspForm_ribbonElementInv k G
  refine forall_congr' fun y => ?_
  rw [e, GroupDouble.twistNeg_apply]

/-- The place of the element `g` in the formula `∑ R₂ g R₁`, which the twist form `T₋` pairs.
Take the data of `D(G)` with a group element `g` of `G` as the element `g`: it is central in
`D(G)` only when it is central in `G`.  The whole algebra is a core subalgebra for these data,
and a form is the twist form `T₋` for the two families exactly when it is
`y ↦ ∑ y(a, a⁻¹ g a²)`, the pairing with `∑ x g δ_x = ∑ δ_{x g x g⁻¹ x⁻¹} (x g)`.  For `g = 1`
this is the form `y ↦ ∑ y(a, a)`. -/
theorem isTwistForm_neg_groupDouble_ofGroup (g : G) :
    ∃ hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G)
        (HopfAlgebra.GroupDouble.ofGroup k⟦X⟧ g)
        (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)),
      ∀ T : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) →ₗ[k⟦X⟧] k⟦X⟧,
        IsTwistForm k hB (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G) (-1) T ↔
          ∀ y : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)),
            T y = ∑ a : G, (y : HopfAlgebra.GroupDouble k⟦X⟧ G) (a, a⁻¹ * g * a * a) := by
  have hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G)
      (HopfAlgebra.GroupDouble.ofGroup k⟦X⟧ g)
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) :=
    { isTopologicallyFree := GroupDouble.isTopologicallyFree_top k G
      comul_mem := fun _ _ => completedTensorMap_top_val_surjective k _
      antipode_mem := fun _ _ => Algebra.mem_top
      exists_antipode_eq := fun x _ =>
        ⟨antipode k⟦X⟧ x, Algebra.mem_top, HopfAlgebra.GroupDouble.antipode_antipode x⟩
      adjoint_mem := fun _ _ _ => Algebra.mem_top
      rMatrix_mem := GroupDouble.rMatrix_mem_closure k G
      balanced_mem := le_closure k _ (Algebra.mem_top :
        HopfAlgebra.GroupDouble.ofGroup k⟦X⟧ g ∈
          (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)))
      exists_presentation := ⟨G × G, GroupDouble.claspLeft k G, GroupDouble.claspRight k G,
        isClaspPresentation_groupDouble k G⟩ }
  refine ⟨hB, fun T => ?_⟩
  rw [IsClaspForm.isTwistForm_neg_one_iff k hB (isClaspPresentation_groupDouble k G)
    ((isClaspForm_groupDouble_iff k G _).2 fun x y => GroupDouble.claspForm_apply k G x y) T]
  have e : ∀ h y, GroupDouble.claspForm k G
      ⟨ribbonInverse k (GroupDouble.rMatrix k G) (HopfAlgebra.GroupDouble.ofGroup k⟦X⟧ g), h⟩ y =
        ∑ a : G, (y : HopfAlgebra.GroupDouble k⟦X⟧ G) (a, a⁻¹ * g * a * a) := by
    rw [ribbonInverse, GroupDouble.rMatrix, completionLinearLift_toCompletion]
    exact fun h y => GroupDouble.claspForm_lift_flip_mul_ofGroup_rMatrix k G g h y
  refine forall_congr' fun y => ?_
  rw [e]

/-- The two families of a twist form present the clasp element.  In the double `D(G)` over a
ring in which `2` is not zero, take the family `-c''` in the place of `c''`: the sum of the
tensors `c'(i) ⊗̂ (-c''(i))` is the opposite of the clasp element.  A form pairs the coordinates
in the families `c'` and `-c''`, the opposite of the clasp form, and still no linear form on
`D(G)` is a twist form for these two families, of either sign. -/
theorem not_isTwistForm_groupDouble_neg (h2 : (2 : k) ≠ 0) :
    ∃ hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1
        (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)),
      (∃ L : closure k (Subalgebra.toSubmodule
            (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))) →ₗ[k⟦X⟧]
          (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) →ₗ[k⟦X⟧] k⟦X⟧,
        IsClaspForm k (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))
          (GroupDouble.claspLeft k G) (fun p => -GroupDouble.claspRight k G p) L) ∧
        ∀ (ε : ℤˣ) (T : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) →ₗ[k⟦X⟧] k⟦X⟧),
          ¬ IsTwistForm k hB (GroupDouble.claspLeft k G)
            (fun p => -GroupDouble.claspRight k G p) ε T :=
  ⟨isCoreSubalgebra_groupDouble k G, ⟨_, GroupDouble.isClaspForm_neg_claspForm k G⟩,
    fun _ _ hT => GroupDouble.not_isClaspPresentation_neg k G h2 hT.1⟩

/-- The two twist forms of `D(G)` take different values at `δ_g g` when the element `g` of `G`
is not its own inverse: `T₊(δ_g g) = 0` and `T₋(δ_g g) = 1`. -/
theorem isTwistForm_groupDouble_single_self :
    ∃ hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1
        (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)),
      ∀ T T' : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) →ₗ[k⟦X⟧] k⟦X⟧,
        IsTwistForm k hB (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G) 1 T →
        IsTwistForm k hB (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G) (-1) T' →
        ∀ g : G, g ≠ g⁻¹ →
          T ⟨HopfAlgebra.GroupDouble.single k⟦X⟧ g g, Algebra.mem_top⟩ = 0 ∧
            T' ⟨HopfAlgebra.GroupDouble.single k⟦X⟧ g g, Algebra.mem_top⟩ = 1 := by
  obtain ⟨hB, h⟩ := isTwistForm_groupDouble k G
  obtain ⟨_, h'⟩ := isTwistForm_neg_groupDouble k G
  refine ⟨hB, fun T T' hT hT' g hg => ?_⟩
  have e := (h T).1 hT
  have e' := (h' T').1 hT'
  rw [e, e']
  change ∑ a : G, (HopfAlgebra.GroupDouble.single k⟦X⟧ g g : HopfAlgebra.GroupDouble k⟦X⟧ G)
      (a, a⁻¹) = 0 ∧ ∑ a : G, (HopfAlgebra.GroupDouble.single k⟦X⟧ g g :
        HopfAlgebra.GroupDouble k⟦X⟧ G) (a, a) = 1
  constructor
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [HopfAlgebra.GroupDouble.single_apply, if_neg]
    intro h
    have h1 : a = g := congrArg Prod.fst h
    have h2 : a⁻¹ = g := congrArg Prod.snd h
    exact hg (by rw [← h1] at h2 ⊢; exact h2.symm)
  · rw [Finset.sum_eq_single g]
    · rw [HopfAlgebra.GroupDouble.single_apply, if_pos rfl]
    · intro a _ ha
      rw [HopfAlgebra.GroupDouble.single_apply, if_neg fun h => ha (congrArg Prod.fst h)]
    · intro h
      exact absurd (Finset.mem_univ g) h

/-- In the double of the symmetric group on three letters over `ℚ⟦X⟧`, a Hopf algebra that is
neither commutative nor cocommutative, no linear form is both the twist form `T₊` and the twist
form `T₋`. -/
theorem not_isTwistForm_groupDouble_perm :
    ∃ hB : IsCoreSubalgebra ℚ (GroupDouble.comul ℚ (Equiv.Perm (Fin 3))) (antipode ℚ⟦X⟧)
        (GroupDouble.rMatrix ℚ (Equiv.Perm (Fin 3))) 1
        (⊤ : Subalgebra ℚ⟦X⟧ (HopfAlgebra.GroupDouble ℚ⟦X⟧ (Equiv.Perm (Fin 3)))),
      ∀ T : (⊤ : Subalgebra ℚ⟦X⟧ (HopfAlgebra.GroupDouble ℚ⟦X⟧ (Equiv.Perm (Fin 3)))) →ₗ[ℚ⟦X⟧]
          ℚ⟦X⟧,
        ¬ (IsTwistForm ℚ hB (GroupDouble.claspLeft ℚ (Equiv.Perm (Fin 3)))
              (GroupDouble.claspRight ℚ (Equiv.Perm (Fin 3))) 1 T ∧
            IsTwistForm ℚ hB (GroupDouble.claspLeft ℚ (Equiv.Perm (Fin 3)))
              (GroupDouble.claspRight ℚ (Equiv.Perm (Fin 3))) (-1) T) := by
  obtain ⟨hB, h⟩ := isTwistForm_groupDouble_single_self ℚ (Equiv.Perm (Fin 3))
  refine ⟨hB, fun T hT => ?_⟩
  have h1 := h T T hT.1 hT.2 (finRotate 3) (by decide)
  exact zero_ne_one (h1.1.symm.trans h1.2)

/-- The twist forms of `D(G)` are traces, `T(x y) = T(y x)`, and so they are invariant under the
adjoint action, `T(a ▷ y) = ε(a) T(y)`, as Lemma 2.19 (b) of the source says. -/
theorem isTwistForm_groupDouble_adjoint :
    ∃ hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1
        (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)),
      ∀ (ε : ℤˣ) (T : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) →ₗ[k⟦X⟧] k⟦X⟧),
        IsTwistForm k hB (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G) ε T →
        (∀ x y : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)), T (x * y) = T (y * x)) ∧
        ∀ (a : HopfAlgebra.GroupDouble k⟦X⟧ G)
          (y : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))),
          T ⟨adjoint k (GroupDouble.comul k G) (antipode k⟦X⟧) a y, Algebra.mem_top⟩ =
            Coalgebra.counit (R := k⟦X⟧) a * T y := by
  obtain ⟨hB, hp⟩ := isTwistForm_groupDouble k G
  obtain ⟨_, hn⟩ := isTwistForm_neg_groupDouble k G
  refine ⟨hB, fun ε T hT => ?_⟩
  obtain ⟨f, hf, hval⟩ : ∃ f : G → G,
      (∀ a b : G, f (b⁻¹ * a * b) = b⁻¹ * f a * b ∧ f a * a = a * f a) ∧
        ∀ y : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)),
          T y = ∑ a : G, (y : HopfAlgebra.GroupDouble k⟦X⟧ G) (a, f a) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨fun a => a⁻¹, fun a b => ⟨by group, by group⟩, (hp T).1 hT⟩
    · exact ⟨fun a => a, fun a b => ⟨rfl, rfl⟩, (hn T).1 hT⟩
  -- the change of summation variables that exchanges the two factors of a product
  let φ : G × G → G × G := fun p => (p.2⁻¹ * p.1 * p.2, p.2⁻¹ * f p.1)
  have hφ : Function.Involutive φ := by
    rintro ⟨a, b⟩
    obtain ⟨h1, h2⟩ := hf a b
    simp only [φ, h1, Prod.mk.injEq]
    constructor
    · calc (b⁻¹ * f a)⁻¹ * (b⁻¹ * a * b) * (b⁻¹ * f a) = (f a)⁻¹ * (a * f a) := by group
        _ = a := by rw [← h2]; group
    · group
  have hcyc : ∀ x y : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)),
      T (x * y) = T (y * x) := by
    have hmul : ∀ x y : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)),
        T (x * y) = ∑ p : G × G, (x : HopfAlgebra.GroupDouble k⟦X⟧ G) p *
          (y : HopfAlgebra.GroupDouble k⟦X⟧ G) (φ p) := by
      intro x y
      rw [hval, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Subalgebra.coe_mul, HopfAlgebra.GroupDouble.mul_apply]
    intro x y
    rw [hmul, hmul]
    refine Fintype.sum_equiv hφ.toPerm _ _ fun p => ?_
    rw [Function.Involutive.coe_toPerm, hφ p, mul_comm]
  refine ⟨hcyc, ?_⟩
  have key : ∀ (a : HopfAlgebra.GroupDouble k⟦X⟧ G),
      LinearMap.mul' k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)
        (TensorProduct.map (antipode k⟦X⟧) LinearMap.id
          (TensorProduct.comm k⟦X⟧ _ _ (Coalgebra.comul (R := k⟦X⟧) a))) =
        Coalgebra.counit (R := k⟦X⟧) a • 1 := by
    have h : LinearMap.mul' k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G) ∘ₗ
        TensorProduct.map (antipode k⟦X⟧) LinearMap.id ∘ₗ
          (TensorProduct.comm k⟦X⟧ _ _).toLinearMap ∘ₗ Coalgebra.comul (R := k⟦X⟧) =
        (Coalgebra.counit (R := k⟦X⟧)).smulRight 1 := by
      refine HopfAlgebra.GroupDouble.linearMap_ext fun a b => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        HopfAlgebra.GroupDouble.comul_single, LinearMap.smulRight_apply,
        HopfAlgebra.GroupDouble.counit_single, map_sum, map_sum, map_sum]
      simp only [LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, LinearMap.mul'_apply, HopfAlgebra.GroupDouble.antipode_single,
        HopfAlgebra.GroupDouble.single_mul_single]
      split_ifs with ha
      · subst ha
        rw [one_smul, HopfAlgebra.GroupDouble.one_eq_sum,
          ← Fintype.sum_equiv (MulAut.conj b).toEquiv _ _ fun c => rfl]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [mul_assoc]
      · rw [zero_smul]
        refine Finset.sum_eq_zero fun c _ => if_neg fun e => ha ?_
        simpa [mul_assoc] using e
    exact fun a => LinearMap.congr_fun h a
  intro a y
  have hstep : ∀ t : HopfAlgebra.GroupDouble k⟦X⟧ G ⊗[k⟦X⟧] HopfAlgebra.GroupDouble k⟦X⟧ G,
      T ⟨LinearMap.mul' k⟦X⟧ _ (TensorProduct.map
          (LinearMap.mulRight k⟦X⟧ (y : HopfAlgebra.GroupDouble k⟦X⟧ G)) (antipode k⟦X⟧) t),
            Algebra.mem_top⟩ =
        T (y * ⟨LinearMap.mul' k⟦X⟧ _ (TensorProduct.map (antipode k⟦X⟧) LinearMap.id
          (TensorProduct.comm k⟦X⟧ _ _ t)), Algebra.mem_top⟩) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact congrArg T (Subtype.ext (mul_zero _).symm)
    | tmul u v =>
      refine Eq.trans ?_ ((hcyc ⟨u, Algebra.mem_top⟩
        (y * ⟨antipode k⟦X⟧ v, Algebra.mem_top⟩)).trans ?_)
      · exact congrArg T (Subtype.ext (mul_assoc _ _ _))
      · exact congrArg T (Subtype.ext (mul_assoc _ _ _))
    | add u v hu hv =>
      simp only [map_add]
      refine (map_add T ⟨_, Algebra.mem_top⟩ ⟨_, Algebra.mem_top⟩).trans ?_
      rw [hu, hv, ← map_add, ← mul_add]
      rfl
  have h1 : adjoint k (GroupDouble.comul k G) (antipode k⟦X⟧) a
      (y : HopfAlgebra.GroupDouble k⟦X⟧ G) =
      LinearMap.mul' k⟦X⟧ _ (TensorProduct.map
        (LinearMap.mulRight k⟦X⟧ (y : HopfAlgebra.GroupDouble k⟦X⟧ G)) (antipode k⟦X⟧)
          (Coalgebra.comul (R := k⟦X⟧) a)) :=
    adjoint_eq_hopf_adjoint k a (y : HopfAlgebra.GroupDouble k⟦X⟧ G)
  refine ((congrArg T (Subtype.ext h1)).trans (hstep _)).trans ?_
  refine Eq.trans (congrArg T ?_) ((map_smul T (Coalgebra.counit (R := k⟦X⟧) a) y).trans
    (smul_eq_mul _ _))
  refine Subtype.ext ?_
  rw [Subalgebra.coe_mul, Subalgebra.coe_smul, key, mul_smul_comm, mul_one]

/-- In the double `D(G)` the twist forms formed with any presentation of the clasp element are
those formed with the families `δ_{b⁻¹} a⁻¹` and `δ_a b`. -/
theorem isTwistForm_groupDouble_any_presentation [Nontrivial k] {κ : Type}
    (hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)))
    (d' d'' : κ → (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))) (ε : ℤˣ)
    (T T' : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) →ₗ[k⟦X⟧] k⟦X⟧)
    (hT : IsTwistForm k hB (GroupDouble.claspLeft k G) (GroupDouble.claspRight k G) ε T)
    (hT' : IsTwistForm k hB d' d'' ε T') : T' = T :=
  (IsTwistForm.eq_of_isTwistForm k
    (isTopologicallyFree_of_linearEquiv_pi k
      (HopfAlgebra.GroupDouble.basis k⟦X⟧ G).equivFun.symm) hT hT').symm

end Double

/-! ### Proper subalgebras, infinite families, and what each clause excludes -/

section Clauses

open Quad QuadFun ConvergentSanity

/-- For a bijective antipode `S`, a subalgebra `B` is a topological Hopf subalgebra exactly when
it is topologically free, the coproduct maps it into `B ⊗̂ B`, and `S` and the inverse of `S` map
it into itself, as the source says. -/
theorem isTopologicalHopfSubalgebra_linearEquiv_iff (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)
    (S : A ≃ₗ[k⟦X⟧] A) (B : Subalgebra k⟦X⟧ A) :
    IsTopologicalHopfSubalgebra k Δ S.toLinearMap B ↔
      IsTopologicallyFree k B ∧ (∀ x ∈ B, Δ x ∈ (completedTensorMap k B.val B.val).range) ∧
        (∀ x ∈ B, S x ∈ B) ∧ ∀ x ∈ B, S.symm x ∈ B :=
  ⟨fun hB => ⟨hB.isTopologicallyFree, hB.comul_mem, hB.antipode_mem, fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hB.exists_antipode_eq x hx
      exact (S.symm_apply_apply y).symm ▸ hy⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun x hx => ⟨S.symm x, h4 x hx, S.apply_symm_apply x⟩⟩⟩

/-- A proper topological Hopf subalgebra: the functions on `ℤ/2 × ℤ/2` that depend on the first
coordinate only, the functions on a quotient group, form a topological Hopf subalgebra of the
algebra of all functions, and the indicator function of `(0, 1)` does not lie in it.  The
coproduct is `Δ f = ∑ f(a + b) • δ_a ⊗̂ δ_b`, with the indicator functions `δ_a`. -/
theorem isTopologicalHopfSubalgebra_range_pullback_fst (k : Type) [CommRing k] [Nontrivial k] :
    (∀ f : QuadFun k, QuadFun.comul k f =
        ∑ a : Quad, ∑ b : Quad, f (a + b) • tmul k (Pi.single a 1) (Pi.single b 1)) ∧
      (∀ (f : ZMod 2 → k⟦X⟧) (x : Quad), QuadFun.pullback k Prod.fst f x = f x.1) ∧
        IsTopologicalHopfSubalgebra k (QuadFun.comul k) LinearMap.id
          (QuadFun.pullback k Prod.fst).range ∧
          (Pi.single (0, 1) 1 : QuadFun k) ∉ (QuadFun.pullback k Prod.fst).range :=
  ⟨comul_apply k, fun _ _ => rfl,
    ⟨isTopologicallyFree_range_pullback k fun u => ⟨(u, 0), rfl⟩,
      comul_mem_range_pullback k fun _ _ => rfl, fun _ hx => hx, fun x hx => ⟨x, hx, rfl⟩⟩,
    dirac_notMem_range_pullback_fst k⟩

/-- With the exchange of the two coordinates in the place of the antipode, the functions of the
first coordinate are not a topological Hopf subalgebra: the exchange maps them to the functions
of the second coordinate. -/
theorem not_isTopologicalHopfSubalgebra_funLeft_swap (k : Type) [CommRing k] [Nontrivial k] :
    ¬ IsTopologicalHopfSubalgebra k (QuadFun.comul k)
      (LinearMap.funLeft k⟦X⟧ k⟦X⟧ (Prod.swap : Quad → Quad))
      (QuadFun.pullback k Prod.fst).range :=
  fun hB => funLeft_swap_notMem_range_pullback_fst k (hB.antipode_mem _ ⟨_, rfl⟩)

/-- With multiplication by `h` in the place of the antipode, the algebra of all functions on
`ℤ/2 × ℤ/2` is not a topological Hopf subalgebra of itself: this map sends the algebra into
itself but not onto itself, so the clause on the inverse of the antipode fails. -/
theorem not_isTopologicalHopfSubalgebra_smul_X (k : Type) [CommRing k] [Nontrivial k] :
    ¬ IsTopologicalHopfSubalgebra k (QuadFun.comul k)
      ((X : k⟦X⟧) • (LinearMap.id : QuadFun k →ₗ[k⟦X⟧] QuadFun k))
      (⊤ : Subalgebra k⟦X⟧ (QuadFun k)) :=
  fun hB => (hB.exists_antipode_eq 1 Algebra.mem_top).elim fun y hy => X_smul_ne_one k y hy.2

attribute [local instance] QuadFun.isAdicComplete in
/-- The example is of the source's kind, a core subalgebra of a quasitriangular topological Hopf
algebra.  On the functions on `ℤ/2 × ℤ/2`, with the indicator functions `δ_a`, the coproduct is
`Δ f = ∑ f(a + b) • δ_a ⊗̂ δ_b` and the two-tensor is `R = ∑ (-1)^(a₁ b₂) • δ_a ⊗̂ δ_b`; the
identity is an antipode for this coproduct and the evaluation at `0` as counit, `R` is a
universal R-matrix, and with these operations and the balanced element `1` the whole algebra is
a core subalgebra. -/
theorem isAntipode_isUniversalRMatrix_isCoreSubalgebra_quadFun (k : Type) [CommRing k]
    [Algebra ℚ k] :
    (∀ f : QuadFun k, QuadFun.comul k f =
        ∑ a : Quad, ∑ b : Quad, f (a + b) • tmul k (Pi.single a 1) (Pi.single b 1)) ∧
      QuadFun.rMatrix k = ∑ a : Quad, ∑ b : Quad,
        ((-1) ^ (a.1.val * b.2.val) : k⟦X⟧) • tmul k (Pi.single a 1) (Pi.single b 1) ∧
      IsAntipode k (QuadFun.comul k) (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0)
        LinearMap.id ∧
      IsUniversalRMatrix k (QuadFun.comul k) (QuadFun.rMatrix k) ∧
      IsCoreSubalgebra k (QuadFun.comul k) LinearMap.id (QuadFun.rMatrix k) 1
        (⊤ : Subalgebra k⟦X⟧ (QuadFun k)) :=
  ⟨comul_apply k, by simp only [QuadFun.rMatrix, sgn, dirac]; push_cast; rfl,
    QuadFun.isAntipode k, QuadFun.isUniversalRMatrix k, isCoreSubalgebra_quadFun k⟩

attribute [local instance] QuadFun.isAdicComplete in
/-- Stability under the adjoint action can fail.  For the coproduct `a ↦ a ⊗̂ 1` on the
functions on `ℤ/2 × ℤ/2`, for which `a ▷ x = a x`, the scalars are not a core subalgebra,
whatever the other data: the indicator function `δ` of `0` sends the unit to `δ`, which is not a
scalar. -/
theorem not_isCoreSubalgebra_bot_inl (k : Type) [CommRing k] [Nontrivial k]
    (R : completedTensor k (QuadFun k) (QuadFun k)) (g : QuadFun k) :
    ¬ IsCoreSubalgebra k (inl k (QuadFun k) (QuadFun k)) LinearMap.id R g ⊥ :=
  fun hB => dirac_notMem_bot k 0 (by
    simpa using IsCoreSubalgebra.mul_mul_antipode_mem k hB (inl_apply k (dirac k 0)) (one_mem _))

attribute [local instance] QuadFun.isAdicComplete in
/-- The algebra of functions on `ℤ/2 × ℤ/2` is commutative, so its adjoint action is trivial:
`a ▷ x = ε(a) x`, where the counit `ε` is the evaluation at `0`. -/
theorem adjoint_quadFun (k : Type) [CommRing k] (a x : QuadFun k) :
    adjoint k (QuadFun.comul k) LinearMap.id a x = a 0 • x := by
  rw [adjoint, comul_apply]
  simp only [map_sum, map_smul, completionLinearLift_lift_tmul]
  have h : ∀ u v : Quad, (((LinearMap.mul k⟦X⟧ (QuadFun k)).compl₁₂
      (LinearMap.mulRight k⟦X⟧ x) LinearMap.id) (dirac k u)) (dirac k v) =
        if u = v then dirac k u * x else 0 := fun u v => by
    change dirac k u * x * dirac k v = _
    rw [mul_right_comm, dirac_mul_dirac]
    split_ifs <;> simp
  have h2 : ∀ u : Quad, u + u = 0 := by decide
  simp_rw [h, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, h2,
    ← Finset.smul_sum, ← Finset.sum_mul, sum_dirac, one_mul]

attribute [local instance] QuadFun.isAdicComplete in
/-- A proper core subalgebra.  With the trivial two-tensor `R = 1 ⊗̂ 1`, a universal R-matrix of
the cocommutative algebra of functions on `ℤ/2 × ℤ/2`, and the balanced element `1`, the
clasp element is `1 ⊗̂ 1` and the core subalgebra is the subalgebra of the scalars: the adjoint
action is `a ▷ x = ε(a) x`, and the unit, taken twice, presents the clasp element. -/
theorem isCoreSubalgebra_quadFun_one_bot (k : Type) [CommRing k] [Nontrivial k] :
    IsCoreSubalgebra k (QuadFun.comul k) LinearMap.id 1 1
      (⊥ : Subalgebra k⟦X⟧ (QuadFun k)) := by
  have hinj : Function.Injective (algebraMap k⟦X⟧ (QuadFun k)) := fun r s h => congrFun h 0
  have hb := isTopologicalBasis_of_linearEquiv k
    (Algebra.botEquivOfInjective hinj).symm.toLinearEquiv
  have e1 : (Algebra.botEquivOfInjective hinj).symm.toLinearEquiv 1 =
      (1 : (⊥ : Subalgebra k⟦X⟧ (QuadFun k))) := map_one (Algebra.botEquivOfInjective hinj).symm
  rw [e1] at hb
  refine ⟨⟨isTopologicallyFree_of_isTopologicalBasis k hb, ?_, fun _ hx => hx,
    fun x hx => ⟨x, hx, rfl⟩⟩, ?_, ?_, ?_, ⟨Unit, fun _ => 1, fun _ => 1, ?_, hb, hb,
      isZeroConvergent_of_finite k _, isZeroConvergent_of_finite k _⟩⟩
  · rintro x hx
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 hx
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  · intro a x hx
    rw [adjoint_quadFun]
    exact Subalgebra.smul_mem _ hx _
  · refine le_closure k _ (Submodule.subset_span ⟨1, one_mem _, 1, one_mem _, ?_⟩)
    exact tmul_one_one k
  · exact le_closure k _ (one_mem (⊥ : Subalgebra k⟦X⟧ (QuadFun k)))
  · have h := hasSum_sum k fun _ : Unit => tmul k (1 : QuadFun k) (1 : QuadFun k)
    have hc : claspElement k LinearMap.id (1 : completedTensor k (QuadFun k) (QuadFun k)) =
        ∑ _ : Unit, tmul k (1 : QuadFun k) (1 : QuadFun k) := by
      rw [claspElement, TensorProduct.map_id, completionLinearMap_id, LinearMap.id_apply,
        map_one, mul_one, Finset.univ_unique, Finset.sum_singleton, tmul_one_one]
    rw [hc]
    exact h

attribute [local instance] QuadFun.isAdicComplete in
/-- With the universal R-matrix `∑ (-1)^(a₁ b₂) • δ_a ⊗̂ δ_b`, the scalars are not a core
subalgebra of the algebra of functions on `ℤ/2 × ℤ/2` when `2 ≠ 0` in `k`, whatever the
balanced element: the R-matrix is not in the closure of the tensors of scalars, which take the
same value at `((1, 0), (0, 1))` and at `(0, 0)`, where the R-matrix takes the values `-1`
and `1`. -/
theorem not_isCoreSubalgebra_quadFun_bot (k : Type) [CommRing k] (h2 : (2 : k) ≠ 0)
    (g : QuadFun k) :
    ¬ IsCoreSubalgebra k (QuadFun.comul k) LinearMap.id (QuadFun.rMatrix k) g
      (⊥ : Subalgebra k⟦X⟧ (QuadFun k)) := by
  intro hB
  have hR := hB.rMatrix_mem
  set φ : completedTensor k (QuadFun k) (QuadFun k) →ₗ[k⟦X⟧] k⟦X⟧ :=
    completedTensorForm k (LinearMap.proj (1, 0)) (LinearMap.proj (0, 1)) -
      completedTensorForm k (LinearMap.proj 0) (LinearMap.proj 0) with hφ
  have hspan : Submodule.span k⟦X⟧ {z : completedTensor k (QuadFun k) (QuadFun k) |
      ∃ x ∈ (⊥ : Subalgebra k⟦X⟧ (QuadFun k)), ∃ y ∈ (⊥ : Subalgebra k⟦X⟧ (QuadFun k)),
        tmul k x y = z} ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro z ⟨x, hx, y, hy, rfl⟩
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 hx
    obtain ⟨s, rfl⟩ := Algebra.mem_bot.1 hy
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, LinearMap.sub_apply, completedTensorForm_tmul,
      completedTensorForm_tmul]
    exact sub_self _
  have key : ∀ c d : Quad, completedTensorForm k (LinearMap.proj c) (LinearMap.proj d)
      (QuadFun.rMatrix k) = (sgn c d : k⟦X⟧) := fun c d => by
    rw [QuadFun.rMatrix, map_sum, Finset.sum_eq_single c]
    · rw [map_sum, Finset.sum_eq_single d]
      · rw [map_smul, completedTensorForm_tmul, LinearMap.proj_apply, LinearMap.proj_apply,
          dirac_apply, dirac_apply, if_pos rfl, if_pos rfl, mul_one, smul_eq_mul, mul_one]
      · intro b _ hb
        rw [map_smul, completedTensorForm_tmul, LinearMap.proj_apply, LinearMap.proj_apply,
          dirac_apply k b d, if_neg (Ne.symm hb), mul_zero, smul_zero]
      · intro h
        exact absurd (Finset.mem_univ d) h
    · intro a _ ha
      rw [map_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [map_smul, completedTensorForm_tmul, LinearMap.proj_apply, LinearMap.proj_apply,
        dirac_apply k a c, if_neg (Ne.symm ha), zero_mul, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ c) h
  have h0 : φ (QuadFun.rMatrix k) = 0 := by
    refine eq_zero_of_forall_exists_eq_X_pow_smul fun n => ?_
    obtain ⟨w, hw, y, hy⟩ := hR n
    refine ⟨φ y, ?_⟩
    have hw0 : φ w = 0 := hspan hw
    rw [← map_smul, ← hy, map_sub, hw0, sub_zero]
  rw [hφ, LinearMap.sub_apply, key, key] at h0
  have e1 : sgn (1, 0) (0, 1) = -1 := by decide
  have e2 : sgn 0 0 = 1 := by decide
  rw [e1, e2] at h0
  apply h2
  have h3 : (C (2 : k) : k⟦X⟧) = 0 := by
    have h4 : (2 : k⟦X⟧) = 0 := by
      have := congrArg Neg.neg h0
      push_cast at this
      linear_combination this
    rw [map_ofNat]
    exact h4
  exact (PowerSeries.C_injective (R := k)) (by rw [h3, map_zero])

/-- A presentation of a clasp element by infinite families.  In the algebra of the families of
power series indexed by `Option (ℕ × Bool)`, let `B` be the subalgebra spanned topologically by
the unit and the families `h^(m+1) δ_(m, b)`.  These elements form a topological basis `e` of
`B` and tend to `0` in the algebra.  For the identity as antipode and the two-tensor
`R = 1 + ∑ h^(2m+2) • δ_(m, false) ⊗̂ δ_(m, true)`, the clasp element is
`R₂₁ R = ∑ e(i) ⊗̂ e(τ i)`, where `τ` exchanges `(m, false)` and `(m, true)`: it is presented by
`e` and by `e` reindexed by `τ`. -/
theorem isClaspPresentation_weightedBasis :
    IsClaspPresentation k LinearMap.id (pairRMatrix k)
      (weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1) (weightedBasis k _)
      (fun i => weightedBasis k _ (Option.map pairSwap i)) :=
  ⟨hasSum_tmul_weightedBasis_pair k, isTopologicalBasis_weightedBasis k _,
    isTopologicalBasis_weightedBasis_comp k _ pairSwap_involutive,
    isZeroConvergent_weightedBasis k finite_pair_succ_lt,
    (isZeroConvergent_weightedBasis k finite_pair_succ_lt).comp_injective k
      (Option.map_injective pairSwap_involutive.injective)⟩

/-- A topological basis that does not tend to `0` in the algebra presents no clasp element,
whatever the antipode and the two-tensor.  In the algebra of the families of power series
indexed by `Option ℕ`, the unit and the families `δ_m` form a topological basis of the
subalgebra that they span topologically, but the `δ_m` are not multiples of `h`. -/
theorem not_isClaspPresentation_weightedBasis_zero [Nontrivial k]
    (S : (Option ℕ → k⟦X⟧) →ₗ[k⟦X⟧] (Option ℕ → k⟦X⟧))
    (R : completedTensor k (Option ℕ → k⟦X⟧) (Option ℕ → k⟦X⟧)) :
    IsTopologicalBasis k (weightedBasis k (0 : ℕ → ℕ)) ∧
      ¬ IsClaspPresentation k S R (weightedSubalgebra k 0) (weightedBasis k 0)
        (weightedBasis k 0) :=
  ⟨isTopologicalBasis_weightedBasis k 0,
    fun h => not_isZeroConvergent_weightedBasis_zero k h.isZeroConvergent_left⟩

/-- A family that tends to `0` in the algebra but is not a topological basis presents no clasp
element, whatever the antipode and the two-tensor: the families `h^(m+1) δ_m` without the
unit. -/
theorem not_isClaspPresentation_weightedBasis_some [Nontrivial k]
    (S : (Option ℕ → k⟦X⟧) →ₗ[k⟦X⟧] (Option ℕ → k⟦X⟧))
    (R : completedTensor k (Option ℕ → k⟦X⟧) (Option ℕ → k⟦X⟧)) :
    ¬ IsClaspPresentation k S R (weightedSubalgebra k fun m : ℕ => m + 1)
      (fun m => weightedBasis k _ (some m)) (fun m => weightedBasis k _ (some m)) :=
  fun h => not_isTopologicalBasis_weightedBasis_some k _ h.isTopologicalBasis_left

/-- A topological Hopf subalgebra need not be closed.  In the algebra of the families of power
series indexed by `Option (ℕ × Bool)`, with the algebra map `a ↦ a(none) • 1 ⊗̂ 1` in the place of
the coproduct and the identity as antipode, the subalgebra `B` spanned topologically by the unit
and the families `h^(m+1) δ_(m, b)` is a topological Hopf subalgebra.  The family
`1 + ∑ h^(m+1) δ_(m, false)` lies in the closure of `B` for the `h`-adic topology of the algebra,
and not in `B`: its coordinates in the topological basis of `B` do not tend to `0`. -/
theorem isTopologicalHopfSubalgebra_weightedSubalgebra (k : Type) [CommRing k] [Nontrivial k] :
    IsTopologicalHopfSubalgebra k (pairComul k) LinearMap.id
        (weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1) ∧
      pairBalanced k ∈ closure k (Subalgebra.toSubmodule
        (weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1)) ∧
      pairBalanced k ∉ weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1 := by
  refine ⟨⟨isTopologicallyFree_of_isTopologicalBasis k (isTopologicalBasis_weightedBasis k _),
    fun x _ => ?_, fun _ hx => hx, fun x hx => ⟨x, hx, rfl⟩⟩, pairBalanced_mem_closure k,
    pairBalanced_notMem k⟩
  change algebraMap k⟦X⟧ _ (x none) ∈ _
  exact Subalgebra.algebraMap_mem _ _

attribute [local instance] isAdicComplete_optionPair in
/-- A core subalgebra that is not closed, with its balanced element outside it.  In the algebra
of the families of power series indexed by `Option (ℕ × Bool)`, take the algebra map
`a ↦ a(none) • 1 ⊗̂ 1` in the place of the coproduct, for which `a ▷ x = a(none) x`, the identity
as antipode, the two-tensor `R = 1 + ∑ h^(2m+2) • δ_(m, false) ⊗̂ δ_(m, true)` and the element
`g = 1 + ∑ h^(m+1) δ_(m, false)`.  The subalgebra `B` spanned topologically by the unit and the
families `h^(m+1) δ_(m, b)` is a core subalgebra for these data: `R` is a convergent sum of
tensors of elements of `B`, the clasp element is presented by the topological basis of `B` and
its reindexing, and `g` lies in the closure of `B`.  But `g` does not lie in `B`. -/
theorem isCoreSubalgebra_weightedSubalgebra (k : Type) [CommRing k] [Nontrivial k] :
    IsCoreSubalgebra k (pairComul k) LinearMap.id (pairRMatrix k) (pairBalanced k)
        (weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1) ∧
      pairBalanced k ∉ weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1 := by
  refine ⟨⟨(isTopologicalHopfSubalgebra_weightedSubalgebra k).1, fun a x hx => ?_,
    pairRMatrix_mem_closure k, pairBalanced_mem_closure k,
    ⟨_, _, _, isClaspPresentation_weightedBasis k⟩⟩, pairBalanced_notMem k⟩
  have h : adjoint k (pairComul k) LinearMap.id a x = a none • x := by
    rw [adjoint, pairComul_apply, completionLinearLift_lift_tmul]
    change a none • (1 : Option (ℕ × Bool) → k⟦X⟧) * x * 1 = a none • x
    rw [mul_one, smul_mul_assoc, one_mul]
  rw [h]
  exact Subalgebra.smul_mem _ hx _

attribute [local instance] isAdicComplete_optionPair in
/-- The closure in the clause on the balanced element cannot be dropped: the balanced element of
a core subalgebra need not lie in the subalgebra.  The families of power series of
`isCoreSubalgebra_weightedSubalgebra` give a core subalgebra whose balanced element lies in
its closure only. -/
theorem not_forall_isCoreSubalgebra_balanced_mem (k : Type) [CommRing k] [Nontrivial k] :
    ¬ ∀ {A : Type} [Ring A] [Algebra k⟦X⟧ A] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
      (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A)
      (g : A) (B : Subalgebra k⟦X⟧ A), IsCoreSubalgebra k Δ S R g B → g ∈ B :=
  fun h => (isCoreSubalgebra_weightedSubalgebra k).2
    (h _ _ _ _ _ (isCoreSubalgebra_weightedSubalgebra k).1)

attribute [local instance] isAdicComplete_optionPair in
/-- The closure in the clause on the two-tensor cannot be replaced by the completed tensor
square of the subalgebra: the universal R-matrix of a core subalgebra `B` need not lie in
`B ⊗̂ B`, seen in `A ⊗̂ A`.  For the families of power series of
`isCoreSubalgebra_weightedSubalgebra`, the two-tensor
`R = 1 + ∑ h^(2m+2) • δ_(m, false) ⊗̂ δ_(m, true)` is a sum of tensors of elements of `B` that
converges in `A ⊗̂ A`, and not in `B ⊗̂ B`: in the topological basis of `B` formed by the unit and
the `h^(m+1) δ_(m, b)`, its coordinates would all be `1`. -/
theorem not_forall_isCoreSubalgebra_rMatrix_mem_range (k : Type) [CommRing k] [Nontrivial k] :
    ¬ ∀ {A : Type} [Ring A] [Algebra k⟦X⟧ A] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
      (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A)
      (g : A) (B : Subalgebra k⟦X⟧ A), IsCoreSubalgebra k Δ S R g B →
        R ∈ (completedTensorMap k B.val B.val).range :=
  fun h => pairRMatrix_notMem_range k (h _ _ _ _ _ (isCoreSubalgebra_weightedSubalgebra k).1)

/-- A concrete inclusion.  Let `B` be the subalgebra of the algebra `A` of the families of power
series indexed by `Option (ℕ × Bool)` that is spanned topologically by the unit and the families
`h^(m+1) δ_(m, b)`.  The map `B^{⊗̂ 2} → A^{⊗̂ 2}` induced by the inclusion sends the tensor of
`h^(m+1) δ_(m, false)` and `h^(m+1) δ_(m, true)` to `h^(2m+2) • δ_(m, false) ⊗ δ_(m, true)`, and
it is not surjective: an element of `A^{⊗̂ 2}` that corresponds to the two-tensor
`R = 1 + ∑ h^(2m+2) • δ_(m, false) ⊗̂ δ_(m, true)` of `A ⊗̂ A`, the sum of the unit and of these
images, is not in its range. -/
theorem completedPowerMap_two_val_weightedSubalgebra (k : Type) [CommRing k] [Nontrivial k] :
    (∀ m : ℕ, completedPowerMap k 2
        (weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1).val.toLinearMap
        (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧
          ![weightedBasis k _ (some (m, false)), weightedBasis k _ (some (m, true))])) =
      (X ^ (2 * (m + 1)) : k⟦X⟧) • toCompletion k _ (PiTensorProduct.tprod k⟦X⟧
        ![(Pi.single (some (m, false)) 1 : Option (ℕ × Bool) → k⟦X⟧),
          Pi.single (some (m, true)) 1])) ∧
      ∀ e : completedPower k (Option (ℕ × Bool) → k⟦X⟧) 2 →ₗ[k⟦X⟧]
          completedTensor k (Option (ℕ × Bool) → k⟦X⟧) (Option (ℕ × Bool) → k⟦X⟧),
        (∀ x : Fin 2 → Option (ℕ × Bool) → k⟦X⟧,
          e (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) = tmul k (x 0) (x 1)) →
        ∀ z, e z = pairRMatrix k → z ∉ LinearMap.range (completedPowerMap k 2
          (weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1).val.toLinearMap) := by
  refine ⟨fun m => ?_, fun e he z hz hmem => ?_⟩
  · rw [completedPowerMap_tprod]
    have h : (fun i => (weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1).val.toLinearMap
        ((![weightedBasis k _ (some (m, false)), weightedBasis k _ (some (m, true))] :
          Fin 2 → weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1) i)) =
        fun i => (![X ^ (m + 1), X ^ (m + 1)] : Fin 2 → k⟦X⟧) i •
          (![(Pi.single (some (m, false)) 1 : Option (ℕ × Bool) → k⟦X⟧),
            Pi.single (some (m, true)) 1] : Fin 2 → Option (ℕ × Bool) → k⟦X⟧) i := by
      funext i
      fin_cases i <;> rfl
    have e : (![X ^ (m + 1), X ^ (m + 1)] : Fin 2 → k⟦X⟧) 0 *
        (![X ^ (m + 1), X ^ (m + 1)] : Fin 2 → k⟦X⟧) 1 = X ^ (2 * (m + 1)) :=
      (pow_add (X : k⟦X⟧) (m + 1) (m + 1)).symm.trans (by rw [two_mul])
    rw [h, MultilinearMap.map_smul_univ, map_smul, Fin.prod_univ_two, e]
  · obtain ⟨ζ, rfl⟩ := hmem
    have h := completedPowerMap_two k (weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1).val
      (completionPiTensorTwoEquiv k _).toLinearMap e (completionPiTensorTwoEquiv_tprod k _) he ζ
    rw [hz] at h
    exact pairRMatrix_notMem_range k ⟨_, h.symm⟩

/-- Values of a form of order `2` on an element that is not a finite sum of pure tensors.  On an
element of `A^{⊗̂ 2}` that corresponds to the two-tensor
`R = 1 + ∑ h^(2m+2) • δ_(m, false) ⊗̂ δ_(m, true)` of the families of power series indexed by
`Option (ℕ × Bool)`, the form `f ⊗̂ g`, for the forms `f(a) = a(m, false) - a(none)` and
`g(a) = a(m, true) - a(none)`, takes the value `h^(2m+2)`, the coefficient of
`δ_(m, false) ⊗̂ δ_(m, true)`, and the form `g ⊗̂ f` takes the value `0`: the forms are applied
to the factors in their order. -/
theorem completedPowerForm_two_pairRMatrix (k : Type) [CommRing k]
    (e : completedPower k (Option (ℕ × Bool) → k⟦X⟧) 2 →ₗ[k⟦X⟧]
      completedTensor k (Option (ℕ × Bool) → k⟦X⟧) (Option (ℕ × Bool) → k⟦X⟧))
    (he : ∀ x : Fin 2 → Option (ℕ × Bool) → k⟦X⟧,
      e (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) = tmul k (x 0) (x 1))
    (z : completedPower k (Option (ℕ × Bool) → k⟦X⟧) 2) (hz : e z = pairRMatrix k) (m : ℕ)
    (f g : (Option (ℕ × Bool) → k⟦X⟧) →ₗ[k⟦X⟧] k⟦X⟧)
    (hf : ∀ a, f a = a (some (m, false)) - a none)
    (hg : ∀ a, g a = a (some (m, true)) - a none) :
    completedPowerForm k ![f, g] z = X ^ (2 * (m + 1)) ∧ completedPowerForm k ![g, f] z = 0 := by
  obtain rfl : f = pairEval k (m, false) := LinearMap.ext hf
  obtain rfl : g = pairEval k (m, true) := LinearMap.ext hg
  have h : ∀ x y : ℕ × Bool, completedPowerForm k ![pairEval k x, pairEval k y] =
      completedTensorForm k (pairEval k x) (pairEval k y) ∘ₗ e := fun x y =>
    completedPower_linearMap_ext k fun v => by
      rw [completedPowerForm_tprod, LinearMap.comp_apply, he, completedTensorForm_tmul,
        Fin.prod_univ_two]
      rfl
  have h1 : ((m, true) : ℕ × Bool) = pairSwap (m, false) := rfl
  have h2 : ((m, false) : ℕ × Bool) = pairSwap (m, true) := rfl
  constructor
  · rw [h, LinearMap.comp_apply, hz, completedTensorForm_pairEval_pairRMatrix, if_pos h1]
    rfl
  · rw [h, LinearMap.comp_apply, hz, completedTensorForm_pairEval_pairRMatrix, if_pos h2]
    rfl

end Clauses

/-! ### The scalars in the functions on `ℤ/2 × ℤ/2`: the clauses on the two-tensor and on the
balanced element -/

section EachClause

open Quad QuadFun ConvergentSanity

/-- Torsion is excluded.  The ring `k⟦X⟧ / (X)`, with `a ↦ a ⊗̂ 1` in the place of the coproduct
and the identity as antipode, is not a topological Hopf subalgebra of itself: it is killed by
`X`, so it is not topologically free. -/
theorem not_isTopologicalHopfSubalgebra_quotient (k : Type) [CommRing k] [Nontrivial k] :
    ¬ IsTopologicalHopfSubalgebra k
      (inl k (k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧)}) (k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧)})) LinearMap.id
      (⊤ : Subalgebra k⟦X⟧ (k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧)})) := fun hB => by
  have h1 := (hB.isTopologicallyFree.isAdicComplete_and_torsionFree k).2 1 (Subtype.ext (by
    change (X : k⟦X⟧) • Ideal.Quotient.mk (Ideal.span {(X : k⟦X⟧)}) 1 = 0
    rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      smul_eq_mul, mul_one]
    exact Ideal.subset_span rfl))
  have h2 := congrArg Subtype.val h1
  change Ideal.Quotient.mk (Ideal.span {(X : k⟦X⟧)}) 1 = 0 at h2
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_dvd_iff] at h2
  simp at h2

/-- Each of the two families of a presentation is a topological basis.  With the multiplication
by `h` in the place of the antipode, the clasp element of the algebra of functions on
`ℤ/2 × ℤ/2` is `∑ h δ_a ⊗̂ χ_a = ∑ δ_a ⊗̂ h χ_a`, and neither pair of families presents it:
the families `h δ_a` and `h χ_a` are no bases. -/
theorem not_isClaspPresentation_quadFun_smul_X (k : Type) [CommRing k] [Algebra ℚ k]
    [Nontrivial k] :
    ¬ IsClaspPresentation k ((X : k⟦X⟧) • LinearMap.id) (QuadFun.rMatrix k)
        (⊤ : Subalgebra k⟦X⟧ (QuadFun k)) (fun a => (X : k⟦X⟧) • quadDirac k a) (quadChi k) ∧
      ¬ IsClaspPresentation k ((X : k⟦X⟧) • LinearMap.id) (QuadFun.rMatrix k)
        (⊤ : Subalgebra k⟦X⟧ (QuadFun k)) (quadDirac k) (fun a => (X : k⟦X⟧) • quadChi k a) :=
  ⟨fun h => not_isTopologicalBasis_smul_X k (quadDirac k) h.isTopologicalBasis_left,
    fun h => not_isTopologicalBasis_smul_X k (quadChi k) h.isTopologicalBasis_right⟩

/-- The first family of a presentation tends to `0` in the algebra.  Let `e` be the topological
basis of the unit and the `h^(m+1) δ_m` of the subalgebra that they span topologically in an
algebra of families of power series, and `g` the basis with `g 0 = e 0` and `g m = e m + e 0`
for `m > 0`.  For a suitable linear map and two-tensor the clasp element is `∑ g(i) ⊗̂ e(i)`, but
`g` tends to `e 0` and not to `0`, so `g` and `e` present nothing. -/
theorem exists_not_isClaspPresentation_not_isZeroConvergent_left (k : Type) [CommRing k]
    [Nontrivial k] :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra k⟦X⟧ A) (S : A →ₗ[k⟦X⟧] A)
      (R : completedTensor k A A) (B : Subalgebra k⟦X⟧ A) (c' c'' : Option ℕ → B),
      HasSum k (fun i => tmul k (c' i : A) (c'' i : A)) (claspElement k S R) ∧
        IsTopologicalBasis k c' ∧ IsTopologicalBasis k c'' ∧
        IsZeroConvergent k (fun i => (c'' i : A)) ∧ ¬ IsClaspPresentation k S R B c' c'' :=
  (exists_hasSum_tmul_shiftedFamily_shiftedBasis k).elim fun R h =>
    ⟨_, _, _, shiftedDiagonal k, R, shiftedSubalgebra k, shiftedFamily k, shiftedBasis k, h,
      isTopologicalBasis_shiftedFamily k, isTopologicalBasis_shiftedBasis k,
      isZeroConvergent_shiftedBasis k,
      fun hp => not_isZeroConvergent_shiftedFamily k hp.isZeroConvergent_left⟩

/-- The second family of a presentation tends to `0` in the algebra: for the same two bases,
with another linear map and two-tensor the clasp element is `∑ e(i) ⊗̂ g(i)`. -/
theorem exists_not_isClaspPresentation_not_isZeroConvergent_right (k : Type) [CommRing k]
    [Nontrivial k] :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra k⟦X⟧ A) (S : A →ₗ[k⟦X⟧] A)
      (R : completedTensor k A A) (B : Subalgebra k⟦X⟧ A) (c' c'' : Option ℕ → B),
      HasSum k (fun i => tmul k (c' i : A) (c'' i : A)) (claspElement k S R) ∧
        IsTopologicalBasis k c' ∧ IsTopologicalBasis k c'' ∧
        IsZeroConvergent k (fun i => (c' i : A)) ∧ ¬ IsClaspPresentation k S R B c' c'' :=
  (exists_hasSum_tmul_shiftedBasis_shiftedFamily k).elim fun R h =>
    ⟨_, _, _, shiftedPullback k, R, shiftedSubalgebra k, shiftedBasis k, shiftedFamily k, h,
      isTopologicalBasis_shiftedBasis k, isTopologicalBasis_shiftedFamily k,
      isZeroConvergent_shiftedBasis k,
      fun hp => not_isZeroConvergent_shiftedFamily k hp.isZeroConvergent_right⟩

end EachClause

section Scalars

open Quad QuadFun ConvergentSanity

variable (k : Type) [CommRing k]

attribute [local instance] QuadFun.isAdicComplete

/-- When `R₂₁ R = 1` and the antipode is the identity, the clasp element is `1 ⊗̂ 1`, presented
by the families consisting of the one element `1` of the scalars. -/
theorem isClaspPresentation_bot_of_comm_mul_eq_one
    {R : completedTensor k (QuadFun k) (QuadFun k)}
    (hR : completedTensorComm k (QuadFun k) (QuadFun k) R * R = 1) :
    IsClaspPresentation k LinearMap.id R (⊥ : Subalgebra k⟦X⟧ (QuadFun k))
      (fun _ : Unit => 1) (fun _ : Unit => 1) where
  hasSum := by
    have e : claspElement k LinearMap.id R = 1 := by
      rw [claspElement, TensorProduct.map_id, completionLinearMap_id, LinearMap.id_apply, hR]
    have h := hasSum_sum k fun _ : Unit => tmul k (1 : QuadFun k) (1 : QuadFun k)
    rw [e]
    simpa [tmul_one_one] using h
  isTopologicalBasis_left := isTopologicalBasis_one_bot k
  isTopologicalBasis_right := isTopologicalBasis_one_bot k
  isZeroConvergent_left := isZeroConvergent_of_finite k _
  isZeroConvergent_right := isZeroConvergent_of_finite k _

/-- The scalars of the algebra of functions on `ℤ/2 × ℤ/2`, with the coproduct of the group and
the identity as antipode, satisfy every clause of a core subalgebra but the two on the
two-tensor and on the balanced element, for every two-tensor `R` with `R₂₁ R = 1`: they are a
core subalgebra if and only if `R` lies in the closure of the span of the tensors of two scalars
and `g` lies in the closure of the scalars. -/
theorem isCoreSubalgebra_bot_iff [Nontrivial k] {R : completedTensor k (QuadFun k) (QuadFun k)}
    (hR : completedTensorComm k (QuadFun k) (QuadFun k) R * R = 1) (g : QuadFun k) :
    IsCoreSubalgebra k (QuadFun.comul k) LinearMap.id R g (⊥ : Subalgebra k⟦X⟧ (QuadFun k)) ↔
      R ∈ closure k (Submodule.span k⟦X⟧ {z | ∃ x ∈ (⊥ : Subalgebra k⟦X⟧ (QuadFun k)),
        ∃ y ∈ (⊥ : Subalgebra k⟦X⟧ (QuadFun k)), tmul k x y = z}) ∧
      g ∈ closure k (Subalgebra.toSubmodule (⊥ : Subalgebra k⟦X⟧ (QuadFun k))) :=
  ⟨fun h => ⟨h.rMatrix_mem, h.balanced_mem⟩, fun h =>
    { isTopologicallyFree := isTopologicallyFree_bot k
      comul_mem := comul_mem_range_bot k
      antipode_mem := fun _ hx => hx
      exists_antipode_eq := fun x hx => ⟨x, hx, rfl⟩
      adjoint_mem := fun a x hx => by
        rw [adjoint, lift_mul_mulRight_comul]
        exact Subalgebra.smul_mem _ hx _
      rMatrix_mem := h.1
      balanced_mem := h.2
      exists_presentation :=
        ⟨Unit, fun _ => 1, fun _ => 1, isClaspPresentation_bot_of_comm_mul_eq_one k hR⟩ }⟩

variable [Algebra ℚ k]

/-- The clause on the two-tensor.  For the function `s(a) = (-1)^(a₁ a₂)`, the two-tensor
`R = s ⊗̂ s` has `R₂₁ R = 1`, so that the clasp element is presented in the scalars, but `R` is
not in the closure of the span of the tensors of two scalars: the scalars are not a core
subalgebra. -/
theorem not_isCoreSubalgebra_bot_tmul_ribbon [Nontrivial k] :
    IsClaspPresentation k LinearMap.id (tmul k (ribbon k) (ribbon k))
        (⊥ : Subalgebra k⟦X⟧ (QuadFun k)) (fun _ : Unit => 1) (fun _ : Unit => 1) ∧
      ¬ IsCoreSubalgebra k (QuadFun.comul k) LinearMap.id (tmul k (ribbon k) (ribbon k)) 1
        (⊥ : Subalgebra k⟦X⟧ (QuadFun k)) :=
  ⟨isClaspPresentation_bot_of_comm_mul_eq_one k (by
      rw [completedTensorComm_tmul, tmul_mul_tmul, ribbon_mul_ribbon, tmul_one_one]),
    fun h => tmul_ribbon_notMem_closure_span_bot k h.rMatrix_mem⟩

/-- The clause on the balanced element.  For the two-tensor `1`, the scalars are not a core
subalgebra when the balanced element is the function `s(a) = (-1)^(a₁ a₂)`, which is not in
their closure. -/
theorem not_isCoreSubalgebra_bot_ribbon [Nontrivial k] :
    ¬ IsCoreSubalgebra k (QuadFun.comul k) LinearMap.id 1 (ribbon k)
      (⊥ : Subalgebra k⟦X⟧ (QuadFun k)) :=
  fun h => ribbon_notMem_closure_bot k h.balanced_mem

end Scalars

/-! ### The clasp form and the twist forms of a core subalgebra that is not closed -/

section Weighted

attribute [local instance] isAdicComplete_optionPair in
/-- For the families of power series of `isCoreSubalgebra_weightedSubalgebra`, with the identity
as antipode, the two-tensor `R = 1 + ∑ h^(2m+2) • δ_(m, false) ⊗̂ δ_(m, true)` and the balanced
element `g = 1 + ∑ h^(m+1) δ_(m, false)`, both `∑ S(R₁) g R₂` and `∑ R₂ g R₁` are `g`. -/
theorem twistElement_pairRMatrix (k : Type) [CommRing k] (ε : ℤˣ) :
    twistElement k LinearMap.id (pairRMatrix k) (pairBalanced k) ε = pairBalanced k := by
  classical
  have hR : HasSum k (fun i : Option (ℕ × Bool) => tmul k
      (i.elim 1 fun x => pairCoeff k x • (Pi.single (some x) 1 : Option (ℕ × Bool) → k⟦X⟧))
      (i.elim 1 fun x => (Pi.single (some (pairSwap x)) 1 : Option (ℕ × Bool) → k⟦X⟧)))
      (pairRMatrix k) := by
    have h := HasSum.option k (x := fun i : Option (ℕ × Bool) => tmul k
      (i.elim 1 fun x => pairCoeff k x • (Pi.single (some x) 1 : Option (ℕ × Bool) → k⟦X⟧))
      (i.elim 1 fun x => (Pi.single (some (pairSwap x)) 1 : Option (ℕ × Bool) → k⟦X⟧)))
      (s := tsum k fun x : ℕ × Bool =>
        pairCoeff k x • tmul k (Pi.single (some x) 1) (Pi.single (some (pairSwap x)) 1)) (by
        have e : (fun x : ℕ × Bool => tmul k
            (pairCoeff k x • (Pi.single (some x) 1 : Option (ℕ × Bool) → k⟦X⟧))
            (Pi.single (some (pairSwap x)) 1 : Option (ℕ × Bool) → k⟦X⟧)) =
            fun x => pairCoeff k x • unitTensor k (some x) (some (pairSwap x)) :=
          funext fun x => smul_tmul k _ _ _
        exact e ▸ hasSum_pairCoeff_smul k)
    have e1 : tmul k (1 : Option (ℕ × Bool) → k⟦X⟧) (1 : Option (ℕ × Bool) → k⟦X⟧) = 1 :=
      tmul_one_one k
    change HasSum k _ (tmul k (1 : Option (ℕ × Bool) → k⟦X⟧) 1 + _) at h
    rwa [e1] at h
  have hzero : ∀ x : ℕ × Bool, (Pi.single (some x) 1 : Option (ℕ × Bool) → k⟦X⟧) *
      Pi.single (some (pairSwap x)) 1 = 0 := fun x => by
    funext l
    rw [Pi.mul_apply, Pi.single_apply, Pi.single_apply, Pi.zero_apply]
    split_ifs with h1 h2
    · have h3 : x = pairSwap x := Option.some_injective _ (h1.symm.trans h2)
      have h4 := congrArg Prod.snd h3
      simp [pairSwap] at h4
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  unfold twistElement
  split_ifs
  · have h := ribbonElement_hasSum k LinearMap.id hR (pairBalanced k)
    have h2 := hasSum_of_eq_zero k (x := fun i : Option (ℕ × Bool) =>
      (LinearMap.id : (Option (ℕ × Bool) → k⟦X⟧) →ₗ[k⟦X⟧] _)
        (i.elim 1 fun x => pairCoeff k x • (Pi.single (some x) 1 : Option (ℕ × Bool) → k⟦X⟧)) *
        pairBalanced k *
        (i.elim 1 fun x => (Pi.single (some (pairSwap x)) 1 : Option (ℕ × Bool) → k⟦X⟧)))
      {none} fun i hi => by
        cases i with
        | none => exact absurd (Finset.mem_singleton_self _) hi
        | some x =>
          change pairCoeff k x • (Pi.single (some x) 1 : Option (ℕ × Bool) → k⟦X⟧) *
            pairBalanced k * Pi.single (some (pairSwap x)) 1 = 0
          rw [mul_right_comm, smul_mul_assoc, hzero, smul_zero, zero_mul]
    rw [h.unique k h2, Finset.sum_singleton]
    change (1 : Option (ℕ × Bool) → k⟦X⟧) * pairBalanced k * 1 = _
    rw [one_mul, mul_one]
  · have h := ribbonInverse_hasSum k hR (pairBalanced k)
    have h2 := hasSum_of_eq_zero k (x := fun i : Option (ℕ × Bool) =>
        (i.elim 1 fun x => (Pi.single (some (pairSwap x)) 1 : Option (ℕ × Bool) → k⟦X⟧)) *
        pairBalanced k *
        (i.elim 1 fun x => pairCoeff k x • (Pi.single (some x) 1 : Option (ℕ × Bool) → k⟦X⟧)))
      {none} fun i hi => by
        cases i with
        | none => exact absurd (Finset.mem_singleton_self _) hi
        | some x =>
          change (Pi.single (some (pairSwap x)) 1 : Option (ℕ × Bool) → k⟦X⟧) *
            pairBalanced k * (pairCoeff k x • Pi.single (some x) 1) = 0
          rw [mul_smul_comm, mul_right_comm, mul_comm (Pi.single (some (pairSwap x)) 1),
            hzero, zero_mul, smul_zero]
    rw [h.unique k h2, Finset.sum_singleton]
    change (1 : Option (ℕ × Bool) → k⟦X⟧) * pairBalanced k * 1 = _
    rw [one_mul, mul_one]

/-- In the algebra of the families of power series indexed by `Option (ℕ × Bool)`, let `B` be
the subalgebra spanned topologically by the unit and the families `h^(m+1) δ_(m, b)`, with its
topological basis `e`, and let `τ` exchange `(m, false)` and `(m, true)`.  There is a clasp form
`L` of `B` for the families `e` and `e ∘ τ`; the element `g = 1 + ∑ h^(m+1) δ_(m, false)` of the
closure of `B` is not in `B`, and `L(g, 1) = 1`, `L(g, e(m, true)) = 1` and
`L(g, e(m, false)) = 0` for every `m`. -/
theorem isClaspForm_weightedSubalgebra (k : Type) [CommRing k] [Nontrivial k] :
    ∃ L, IsClaspForm k (weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1) (weightedBasis k _)
        (fun i => weightedBasis k _ (Option.map pairSwap i)) L ∧
      pairBalanced k ∉ weightedSubalgebra k (fun x : ℕ × Bool => x.1 + 1) ∧
      L ⟨pairBalanced k, pairBalanced_mem_closure k⟩ (weightedBasis k _ none) = 1 ∧
      ∀ m : ℕ,
        L ⟨pairBalanced k, pairBalanced_mem_closure k⟩ (weightedBasis k _ (some (m, true))) = 1 ∧
        L ⟨pairBalanced k, pairBalanced_mem_closure k⟩ (weightedBasis k _ (some (m, false))) =
          0 := by
  have hL := isClaspForm_weightedForm k (w := fun x : ℕ × Bool => x.1 + 1) pairSwap_involutive
    finite_pair_succ_lt
  have key := fun j => IsClaspForm.apply_basis k hL ⟨pairBalanced k, pairBalanced_mem_closure k⟩
    (hasSum_pairBalanced k) j
  exact ⟨_, hL, pairBalanced_notMem k, key none, fun m => ⟨key (some (m, true)),
    key (some (m, false))⟩⟩

attribute [local instance] isAdicComplete_optionPair in
/-- For the core subalgebra `B` of `isCoreSubalgebra_weightedSubalgebra` and the presentation of
its clasp element by the topological basis `e` of `B` and the family `e ∘ τ`, where `τ`
exchanges `(m, false)` and `(m, true)`, the twist form of either sign exists; it sends the unit
to `1`, every `e(m, true)` to `1` and every `e(m, false)` to `0`. -/
theorem isTwistForm_weightedSubalgebra (k : Type) [CommRing k] [Nontrivial k] (ε : ℤˣ) :
    ∃ T, IsTwistForm k (isCoreSubalgebra_weightedSubalgebra k).1 (weightedBasis k _)
        (fun i => weightedBasis k _ (Option.map pairSwap i)) ε T ∧
      T (weightedBasis k _ none) = 1 ∧
      ∀ m : ℕ, T (weightedBasis k _ (some (m, true))) = 1 ∧
        T (weightedBasis k _ (some (m, false))) = 0 := by
  have hL := isClaspForm_weightedForm k (w := fun x : ℕ × Bool => x.1 + 1) pairSwap_involutive
    finite_pair_succ_lt
  have key := fun j => IsClaspForm.apply_basis k hL
    ⟨twistElement k LinearMap.id (pairRMatrix k) (pairBalanced k) ε,
      (isCoreSubalgebra_weightedSubalgebra k).1.twistElement_mem_closure k ε⟩
    (a := fun i : Option (ℕ × Bool) => (i.elim 1 fun x => if x.2 then 1 else 0 : k⟦X⟧))
    (by
      change HasSum k _ (twistElement k LinearMap.id (pairRMatrix k) (pairBalanced k) ε)
      rw [twistElement_pairRMatrix]
      exact hasSum_pairBalanced k) j
  exact ⟨_, ⟨isClaspPresentation_weightedBasis k, hL.existsUnique_hasSum, _, hL, rfl⟩, key none,
    fun m => ⟨key (some (m, true)), key (some (m, false))⟩⟩

end Weighted

section QuantizedEnvelopingAlgebra

open PowerSeries QuantumGroup QuantumGroup.UhB Diagram.Sliced BottomWord

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The ribbon element of `U_h(𝔤)` is the same along every longest reduced word. -/
theorem ribbonElement_eq_of_isLongestWord (k : Type*) [CommRing k] [Algebra ℚ k]
    (C : CartanDatum I) (hC : C.IsFiniteType) (w w' : {w : List I // C.IsLongestWord w}) :
    Hadic.ribbonElement k C hC w = Hadic.ribbonElement k C hC w' := by
  have h : universalRMatrix k C hC w = universalRMatrix k C hC w' :=
    rMatrixOp_C_eq_of_isLongestWord k C hC
      ((IsUnit.mk0 (1 / 2 : ℚ) (by norm_num)).map (algebraMap ℚ k)) w.2 w'.2
  simp only [Hadic.ribbonElement, h]

/-- `r = J_T` for the arc `T` with one curl: the ribbon element of `U_h(𝔤)` is the universal
invariant of this bottom tangle. -/
theorem universalInvariant_curl_eq_ribbonElement (k : Type*) [CommRing k] [Algebra ℚ k]
    (C : CartanDatum I) (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w}) :
    universalInvariant k C hC w curl 1 = Hadic.toCompletion k _
      (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => Hadic.ribbonElement k C hC w) :=
  Hadic.universalInvariant_curl_eq k _ _ _

/-- Over a field, for Chevalley generators of a Lie algebra with Cartan matrix `C`, the ribbon
element is central and satisfies the laws of a ribbon element for the coproduct, the counit, the
antipode and the universal R-matrix of `U_h(𝔤)`. -/
theorem isRibbonElement_ribbonElement {K : Type*} [Field K] [Algebra ℚ K] {𝔤 : Type*}
    [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] {𝔥 : LieSubalgebra K 𝔤}
    (b : LieAlgebra.Basis I 𝔥) (C : CartanDatum I) (hb : ∀ i j, b.A i j = C.cartan j i)
    (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w}) :
    Hadic.IsRibbonElement K (comul K C (halfParameter K)) (counit K C (halfParameter K))
      (antipode K C (halfParameter K)) (universalRMatrix K C hC w)
      (Hadic.ribbonElement K C hC w) := by
  have : CharZero K := algebraRat.charZero K
  exact KillingRibbon.isRibbonElement_ribbonElement_rMatrixOp b C hb hC w.2
    (c := algebraMap ℚ K (1 / 2)) (by simp)

/-- In type `A₁` the ribbon element is `∑ S(α) K⁻¹ β`, the element `slTwoRibbonElement`. -/
theorem ribbonElement_typeA_one (k : Type*) [CommRing k] [Algebra ℚ k]
    (hC : (CartanDatum.typeA 1).IsFiniteType)
    (w : {w : List (Fin 1) // (CartanDatum.typeA 1).IsLongestWord w}) :
    Hadic.ribbonElement k (CartanDatum.typeA 1) hC w = slTwoRibbonElement k := by
  rw [ribbonElement_eq_of_isLongestWord k _ hC w ⟨[0], CartanDatum.isLongestWord_typeA_one⟩]
  have h : -(CartanDatum.typeA 1).twoRho = Finsupp.single (0 : Fin 1) (-1 : ℤ) := by
    refine Finsupp.ext fun i => ?_
    fin_cases i
    simp [QuantumInvariant.twoRho_typeA_one]
  rw [Hadic.ribbonElement, h, QuantumGroup.UhCartanSanity.rootK_single_zsmul, zpow_neg_one]
  rfl

/-- The ribbon element of `U_h(𝔰𝔩₂)` acts on the vector representation by `e^{-3h/4}`. -/
theorem map_ribbonElement_vector (k : Type*) [CommRing k] [Algebra ℚ k]
    (hC : (CartanDatum.typeA 1).IsFiniteType)
    (w : {w : List (Fin 1) // (CartanDatum.typeA 1).IsLongestWord w})
    (ρ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hE : ρ (E k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 1; 0, 0])
    (hF : ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 0; 1, 0])
    (hH : ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0) = !![1, 0; 0, -1]) :
    ρ (Hadic.ribbonElement k (CartanDatum.typeA 1) hC w) =
      (((q k (PowerSeries.C (algebraMap ℚ k (3 / 4))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • 1 := by
  rw [ribbonElement_typeA_one, RibbonElementSanity.map_slTwoRibbonElement_vector k ρ hE hF hH]

/-- Over `ℚ` the ribbon element of `U_h(𝔰𝔩₂)` acts on the vector representation by
`e^{-3h/4}`. -/
theorem map_ribbonElement_vector_rat (hC : (CartanDatum.typeA 1).IsFiniteType)
    (w : {w : List (Fin 1) // (CartanDatum.typeA 1).IsLongestWord w})
    (ρ : UhB ℚ (CartanDatum.typeA 1) (halfParameter ℚ) →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (hE : ρ (E ℚ (CartanDatum.typeA 1) (halfParameter ℚ) 0) = !![0, 1; 0, 0])
    (hF : ρ (F ℚ (CartanDatum.typeA 1) (halfParameter ℚ) 0) = !![0, 0; 1, 0])
    (hH : ρ (H ℚ (CartanDatum.typeA 1) (halfParameter ℚ) 0) = !![1, 0; 0, -1]) :
    ρ (Hadic.ribbonElement ℚ (CartanDatum.typeA 1) hC w) =
      (((q ℚ (PowerSeries.C (3 / 4)))⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) • 1 :=
  map_ribbonElement_vector ℚ hC w ρ hE hF hH

/-- In `U_h(𝔰𝔩₂)` over a field the ribbon element satisfies the laws of a ribbon element, -/
theorem isRibbonElement_ribbonElement_typeA_one (k : Type*) [Field k] [Algebra ℚ k]
    (hC : (CartanDatum.typeA 1).IsFiniteType)
    (w : {w : List (Fin 1) // (CartanDatum.typeA 1).IsLongestWord w}) :
    Hadic.IsRibbonElement k (comul k (CartanDatum.typeA 1) (halfParameter k))
      (counit k (CartanDatum.typeA 1) (halfParameter k))
      (antipode k (CartanDatum.typeA 1) (halfParameter k))
      (universalRMatrix k (CartanDatum.typeA 1) hC w)
      (Hadic.ribbonElement k (CartanDatum.typeA 1) hC w) := by
  let w₀ : {w : List (Fin 1) // (CartanDatum.typeA 1).IsLongestWord w} :=
    ⟨[0], CartanDatum.isLongestWord_typeA_one⟩
  have hR : universalRMatrix k (CartanDatum.typeA 1) hC w =
      universalRMatrix k (CartanDatum.typeA 1) hC w₀ :=
    rMatrixOp_C_eq_of_isLongestWord k _ hC
      ((IsUnit.mk0 (1 / 2 : ℚ) (by norm_num)).map (algebraMap ℚ k)) w.2 w₀.2
  have h : -(CartanDatum.typeA 1).twoRho = Finsupp.single (0 : Fin 1) (-1 : ℤ) := by
    refine Finsupp.ext fun i => ?_
    fin_cases i
    simp [QuantumInvariant.twoRho_typeA_one]
  rw [ribbonElement_eq_of_isLongestWord k _ hC w w₀, hR, Hadic.ribbonElement, h,
    QuantumGroup.UhCartanSanity.rootK_single_zsmul, zpow_neg_one]
  exact QuantumGroup.UhComp.ofSeries.isRibbonElement_ribbonElement_halfParameter k hC

/-- The vector representation of `U_h(𝔰𝔩₂)` exists, and the ribbon element acts on it by
`e^{-3h/4}`. -/
theorem exists_map_ribbonElement_vector (k : Type) [CommRing k] [Algebra ℚ k] :
    ∃ (hC : (CartanDatum.typeA 1).IsFiniteType)
      (w : {w : List (Fin 1) // (CartanDatum.typeA 1).IsLongestWord w})
      (ρ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧),
      ρ (E k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 1; 0, 0] ∧
        ρ (Hadic.ribbonElement k (CartanDatum.typeA 1) hC w) =
          (((q k (PowerSeries.C (algebraMap ℚ k (3 / 4))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • 1 :=
  ⟨CartanDatum.isFiniteType_typeA 1, ⟨[0], CartanDatum.isLongestWord_typeA_one⟩,
    rankOneRep k (CartanDatum.typeA 1) (halfParameter k), rankOneRep_E k _ _ 0,
    map_ribbonElement_vector k _ _ _ (rankOneRep_E k _ _ 0) (rankOneRep_F k _ _ 0)
      (rankOneRep_H k _ _ 0)⟩
end QuantizedEnvelopingAlgebra

section FormsExist

/-- For a presentation of the clasp element of a core subalgebra, a twist form of either sign exists
exactly when the second family is a formal basis of the closure of the subalgebra. -/
theorem IsTwistForm.exists_iff {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k⟦X⟧ A]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A} {ι : Type*}
    {c' c'' : ι → B} (hB : IsCoreSubalgebra k Δ S R g B) (hc : IsClaspPresentation k S R B c' c'')
    (ε : ℤˣ) : (∃ T : B →ₗ[k⟦X⟧] k⟦X⟧, IsTwistForm k hB c' c'' ε T) ↔
      ∀ x : closure k (Subalgebra.toSubmodule B), ∃! a : ι → k⟦X⟧,
        HasSum k (fun i => a i • (c'' i : A)) (x : A) := by
  refine ⟨fun ⟨_, h⟩ => h.2.1, fun hu => ?_⟩
  obtain ⟨L, hL⟩ := hc.exists_isClaspForm hu
  exact ⟨_, hc, hu, L, hL, rfl⟩

/-- A core subalgebra without twist forms: the coordinates of its elements are not unique, whatever
the presentation of the clasp element.  The algebra is `U(𝔤)[[h]]` for the abelian Lie algebra `𝔤`
on the polynomial ring, a topological ribbon Hopf algebra with the ribbon element `∑ S(R₂) R₁`. -/
theorem exists_isCoreSubalgebra_forall_not_isTwistForm :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℚ⟦X⟧ A)
      (_ : IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) A) (Δ : A →ₐ[ℚ⟦X⟧] completedTensor ℚ A A)
      (η : A →ₐ[ℚ⟦X⟧] ℚ⟦X⟧) (S : A →ₗ[ℚ⟦X⟧] A) (R : completedTensor ℚ A A)
      (B : Subalgebra ℚ⟦X⟧ A) (hB : IsCoreSubalgebra ℚ Δ S R 1 B),
      IsRibbonElement ℚ Δ η S R (drinfeldElement ℚ S R) ∧
        ∀ (ι : Type) (c' c'' : ι → B) (ε : ℤˣ) (T : B →ₗ[ℚ⟦X⟧] ℚ⟦X⟧),
          ¬ IsTwistForm ℚ hB c' c'' ε T := by
  obtain ⟨A, i₁, i₂, i₃, Δ, η, S, R, B, hB, hR, h⟩ :=
    Hadic.exists_isCoreSubalgebra_forall_not_isTwistForm
  exact ⟨A, i₁, i₂, i₃, Δ, η, S, R, B, hB, hR, fun ι c' c'' => (h ι c' c'').2⟩

end FormsExist

section FormsOverField

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k⟦X⟧ A] {B : Subalgebra k⟦X⟧ A}
  {ι : Type*} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {c' c'' : ι → B}

/-- The spanning clause of a clasp form is not an assumption over a field: a presentation of the
clasp element gives it. -/
theorem IsClaspPresentation.exists_hasSum_closure (hc : IsClaspPresentation k S R B c' c'')
    (x : closure k (Subalgebra.toSubmodule B)) :
    ∃ a : ι → k⟦X⟧, HasSum k (fun i => a i • (c'' i : A)) (x : A) :=
  hc.exists_hasSum_of_mem_closure x.2

/-- Existence of the clasp form over a field: a presentation of the clasp element has one exactly
when coefficients in its second family are unique. -/
theorem IsClaspForm.exists_iff (hc : IsClaspPresentation k S R B c' c'') :
    (∃ L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧,
        IsClaspForm k B c' c'' L) ↔
      ∀ a : ι → k⟦X⟧, HasSum k (fun i => a i • (c'' i : A)) 0 → a = 0 :=
  hc.exists_isClaspForm_iff

/-- Existence of both twist forms over a field, for a presentation whose second family has unique
coefficients. -/
theorem IsTwistForm.exists_of_unique_coefficients [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {g : A} (hB : IsCoreSubalgebra k Δ S R g B)
    (hc : IsClaspPresentation k S R B c' c'')
    (hu : ∀ a : ι → k⟦X⟧, HasSum k (fun i => a i • (c'' i : A)) 0 → a = 0) (ε : ℤˣ) :
    ∃ T : B →ₗ[k⟦X⟧] k⟦X⟧, IsTwistForm k hB c' c'' ε T :=
  hc.exists_isTwistForm hB hu ε

end FormsOverField

end Hadic.CoreSanity
