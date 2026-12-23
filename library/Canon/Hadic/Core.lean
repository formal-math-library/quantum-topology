/-
Core subalgebras of topological ribbon Hopf algebras over a power series ring, their clasp forms
and twist forms.
-/
import Canon.Hadic.Convergent
import Canon.Hadic.Quasitriangular
import Canon.Lemmas.Hadic.ClosureLift
import Canon.Lemmas.Hadic.Linear
import Canon.QuantumGroup.UhCartan
import Canon.QuantumGroup.UhHopf
import Canon.QuantumGroup.UhUniversalRMatrix
import Canon.QuantumInvariant.WeightForm
import Mathlib.RingTheory.PiTensorProduct

/-!
# Core subalgebras, clasp forms and twist forms

Let `k` be a commutative ring, `h = X` the variable of the power series ring `k⟦X⟧`, and `A` a
`k⟦X⟧`-algebra, separated and complete for the `h`-adic topology, with the operations of a
topological Hopf algebra given as plain data: a coproduct `Δ : A → A ⊗̂ A` into the completed
tensor square and an antipode `S : A → A`.  For a two-tensor `R` of `A ⊗̂ A` and an element `g` of
`A`, in the sources the universal R-matrix and the balanced element of a topological ribbon Hopf
algebra, this file states what a core subalgebra of `A` is, and gives the clasp form and the
twist forms attached to it.  The clasp element `c = (S ⊗̂ id)(R₂₁ R)`, the ribbon element
`r = ∑ S(R₁) g R₂` and its inverse `r⁻¹ = ∑ R₂ g R₁` of the sources enter through
`Hadic.claspElement`, `Hadic.ribbonFormula` and `Hadic.ribbonInverse`, which give the three
formulas for any such data.

## Main definitions

* `Hadic.completedPower k A n`: the completed tensor power `A^{⊗̂ n}`.
* `Hadic.completedPowerMap k n f`: the map `f^{⊗̂ n}` of completed tensor powers.
* `Hadic.completedPowerForm k f`: the form `f₁ ⊗̂ ⋯ ⊗̂ fₙ` on a completed tensor power.
* `Hadic.adjoint k Δ S`: the left adjoint action `x ▷ y = ∑ x₁ y S(x₂)`.
* `Hadic.ribbonFormula k S R g`: the ribbon element `∑ S(R₁) g R₂` of a ribbon Hopf algebra
  with R-matrix `R` and balanced group-like element `g`.
* `Hadic.ribbonElement k C hC w`: the ribbon element `r = ∑ S(R₁) K_{-2ρ} R₂` of `U_h(𝔤)`, the
  value of `Hadic.ribbonFormula` for the operations of this algebra.
* `Hadic.IsTopologicalHopfSubalgebra k Δ S B`: the subalgebra `B` is a topological Hopf
  subalgebra.
* `Hadic.IsClaspPresentation k S R B c' c''`: the families `c'`, `c''` present the clasp
  element.
* `Hadic.IsCoreSubalgebra k Δ S R g B`: the subalgebra `B` is a core subalgebra.
* `Hadic.IsClaspForm k B c' c'' L`: the bilinear form `L` is the clasp form of `B` for the
  families `c'`, `c''`.
* `Hadic.IsTwistForm k hB c' c'' ε T`: for a core subalgebra `B` and a presentation of the clasp
  element by the families `c'`, `c''`, the linear form `T` on `B` is the twist form `T₊` (for
  `ε = 1`) or `T₋` (for `ε = -1`), the pairing with the ribbon element or with its inverse.

The ribbon element and its inverse lie in the closure of a core subalgebra
(`Hadic.IsCoreSubalgebra.twistElement_mem_closure`), which is why the twist forms can be formed.
They also need unique coordinates in the family `c''` on the closure; these are asked for, since a
core subalgebra need not have them.
-/

open PowerSeries TensorProduct

namespace Hadic

universe u v

variable (k : Type v) [CommRing k]

section Power

variable (A : Type u) [Ring A] [Algebra k⟦X⟧ A]

/-- The completed tensor power `A^{⊗̂ n}` of a `k⟦X⟧`-algebra `A`: the `h`-adic completion of the
`n`-fold tensor power of `A` over `k⟦X⟧`, which is a `k⟦X⟧`-algebra.  For a separated and
complete `A` it is the power formed by iterating the completed tensor product of two factors
(`Hadic.exists_iterated_completedPower`).  For `n = 2` it is the completed tensor product
`A ⊗̂ A`, for `n = 1` the completion of `A` and for `n = 0` the ring `k⟦X⟧`.

See more: habiro-le-unified-simple-lie p.14
Convention: the power is formed in one step, as the completion of the tensor power indexed by `Fin n`, rather than by iterating the completed tensor product of two factors. -/
noncomputable abbrev completedPower (n : ℕ) :
    Subalgebra k⟦X⟧ (∀ m : ℕ, (⨂[k⟦X⟧] _ : Fin n, A) ⧸ powIdeal k (⨂[k⟦X⟧] _ : Fin n, A) m) :=
  completion k (⨂[k⟦X⟧] _ : Fin n, A)

variable {A} {A' : Type*} [Ring A'] [Algebra k⟦X⟧ A']

/-- The map `f^{⊗̂ n} : A^{⊗̂ n} → A'^{⊗̂ n}` of completed tensor powers induced by a
`k⟦X⟧`-linear map `f : A → A'`: the map of completions induced by `f ⊗ ⋯ ⊗ f`.  It is the only
`k⟦X⟧`-linear map that sends the image of `x₁ ⊗ ⋯ ⊗ xₙ` to the image of `f x₁ ⊗ ⋯ ⊗ f xₙ`
(`Hadic.eq_completedPowerMap_iff`).  For the inclusion of a subalgebra `B` of `A` its range is the
image of `B^{⊗̂ n}` in `A^{⊗̂ n}`.

See more: habiro-le-unified-simple-lie p.14
See more: habiro-le-unified-simple-lie p.26 -/
noncomputable def completedPowerMap (n : ℕ) (f : A →ₗ[k⟦X⟧] A') :
    completion k (⨂[k⟦X⟧] _ : Fin n, A) →ₗ[k⟦X⟧] completion k (⨂[k⟦X⟧] _ : Fin n, A') :=
  completionLinearMap k (PiTensorProduct.map fun _ : Fin n => f)

/-- The linear form `f₁ ⊗̂ ⋯ ⊗̂ fₙ` on the completed tensor power `A^{⊗̂ n}`, for `k⟦X⟧`-linear
forms `f₁, …, fₙ` on `A`: the extension to the completion of the form on the tensor power that
sends `x₁ ⊗ ⋯ ⊗ xₙ` to the product of the power series `fᵢ xᵢ`. It is the only `k⟦X⟧`-linear form
with these values (`Hadic.eq_completedPowerForm_iff`).

See more: habiro-le-unified-simple-lie p.20
See more: habiro-le-unified-simple-lie p.26 -/
noncomputable def completedPowerForm {n : ℕ} (f : Fin n → A →ₗ[k⟦X⟧] k⟦X⟧) :
    completion k (⨂[k⟦X⟧] _ : Fin n, A) →ₗ[k⟦X⟧] k⟦X⟧ :=
  completionLinearLift k
    (PiTensorProduct.lift ((MultilinearMap.mkPiRing k⟦X⟧ (Fin n) (1 : k⟦X⟧)).compLinearMap f))

end Power

variable {A : Type u} [Ring A] [Algebra k⟦X⟧ A]

/-- The left adjoint action `x ▷ y = ∑ x₁ y S(x₂)` of a topological Hopf algebra on itself,
where `Δ x = ∑ x₁ ⊗ x₂` is the coproduct, with values in the completed tensor square, and `S`
is the antipode: the image of `Δ x` under the extension to `A ⊗̂ A` of the linear map
`a ⊗ b ↦ a y S(b)`.  The algebra `A` is separated and complete. For a complete Hopf algebra it is
the algebraic adjoint action (`Published2.Links.Hopf.hadicAdjoint_eq`).  For a topological Hopf
algebra it is an action (`Checks.HadicAdjoint.adjoint_mul`) whose invariant elements are the central
ones (`Checks.HadicAdjoint.forall_adjoint_eq_iff`).

See more: habiro-le-unified-simple-lie p.18
Convention: `Δ` and `S` are plain data; the axioms of a topological Hopf algebra are not part of the definition. -/
noncomputable def adjoint [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (S : A →ₗ[k⟦X⟧] A) (x y : A) : A :=
  completionLinearLift k
    (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ y) S)) (Δ x)

/-- The formula `(S ⊗̂ id)(R₂₁ R)` of the clasp element, in the completed tensor square `A ⊗̂ A`,
for a linear map `S` and a two-tensor `R`; `R₂₁` is the flip of `R`.  For
`R = ∑ α ⊗ β = ∑ α' ⊗ β'` it is `∑ S(β' α) ⊗ α' β`, which is `∑ S(α) S(β') ⊗ α' β` when `S`
reverses products.  For the antipode and the universal R-matrix of a topological ribbon Hopf
algebra it is the clasp element, the universal invariant of the clasp bottom tangle. -/
noncomputable def claspElement (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) :
    completedTensor k A A :=
  completionLinearMap k (TensorProduct.map S LinearMap.id) (completedTensorComm k A A R * R)

/-- The ribbon element `r = ∑ S(R₁) g R₂` of a ribbon Hopf algebra given by its universal R-matrix
`R = ∑ R₁ ⊗ R₂` and its balanced group-like element `g`: for every topological ribbon Hopf algebra
it is the ribbon element, with inverse `∑ R₂ g R₁` (`Hadic.IsRibbonElement.ribbonFormula_eq`).  In
any algebra `A` that is separated and complete it is the image of `R` under the extension to
`A ⊗̂ A` of the linear map `a ⊗ b ↦ S(a) g b`, for a linear map `S`. When `S` is the antipode, `R` a
universal R-matrix and `g x = S²(x) g` for all `x`, it is the product `(∑ R₁ S(R₂)) g`
(`Hadic.IsUniversalRMatrix.ribbonFormula_eq_mul`). For the quantized enveloping algebra it gives
`Hadic.ribbonElement`.  For a universal R-matrix `R` the ribbon elements are exactly these sums for
the balanced elements `g` (`Hadic.IsUniversalRMatrix.isRibbonElement_iff_exists_ribbonFormula_eq`).

See more: lyubashenko-invariants-mcg p.14
See more: lyubashenko-invariants-mcg p.13
Convention: `S`, `R`, `g` are plain data of any (topological) ribbon Hopf algebra, a generalisation of the formula `∑ S(R₁) K_{-2ρ} R₂` for `U_h(𝔤)`, which is its value `Hadic.ribbonElement`; in general `r = ν⁻¹ = R′ γ(R″) κ` with `g = κ`, as `(γ ⊗ γ)R = R` and `κ` conjugates as `γ²`. -/
noncomputable def ribbonFormula [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A) : A :=
  completionLinearLift k
    (TensorProduct.lift
      ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ g ∘ₗ S) LinearMap.id)) R

/-- A subalgebra `B` of a topological Hopf algebra `A` over `k⟦X⟧`, with coproduct
`Δ : A → A ⊗̂ A` and antipode `S`, is a topological Hopf subalgebra when `B` is topologically
free as a `k⟦X⟧`-module, `Δ` maps `B` into `B ⊗̂ B`, and `S` and its inverse map `B` into `B`.
Here `B ⊗̂ B` is seen inside `A ⊗̂ A` as the range of the map induced by the inclusion of `B`.  A
subalgebra of a topologically free topological Hopf algebra is one exactly when it is topologically
free and is a topological Hopf algebra whose counit, coproduct and antipode are those of `A` on its
elements (`Hadic.isTopologicalHopfSubalgebra_iff`).

See more: habiro-le-unified-simple-lie p.28
Convention: the condition on the inverse of the antipode is stated as: every element of `B` is the antipode of an element of `B`; for a bijective antipode this says that the inverse maps `B` into `B`.  The maps `Δ` and `S` are plain data: the axioms of a topological Hopf algebra are not part of the predicate. -/
structure IsTopologicalHopfSubalgebra (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)
    (S : A →ₗ[k⟦X⟧] A) (B : Subalgebra k⟦X⟧ A) : Prop where
  /-- `B` is topologically free as a `k⟦X⟧`-module. -/
  isTopologicallyFree : IsTopologicallyFree k B
  /-- `Δ(B) ⊆ B ⊗̂ B`. -/
  comul_mem : ∀ x ∈ B, Δ x ∈ (completedTensorMap k B.val B.val).range
  /-- `S(B) ⊆ B`. -/
  antipode_mem : ∀ x ∈ B, S x ∈ B
  /-- `S⁻¹(B) ⊆ B`. -/
  exists_antipode_eq : ∀ x ∈ B, ∃ y ∈ B, S y = x

/-- The families `c'` and `c''` of elements of a subalgebra `B` of `A` present the clasp element
`c = (S ⊗̂ id)(R₂₁ R)` of `A ⊗̂ A`, formed with the antipode `S` and the universal R-matrix `R`
of `A`: each of the two families tends to `0` in the `h`-adic topology of `A`, each of them is a
topological basis of the `k⟦X⟧`-module `B`, and `c = ∑ c'(i) ⊗ c''(i)`, the sum converging in the
`h`-adic topology of `A ⊗̂ A`. For `U_√h` and its subalgebra `X_h` the families of the source are
one (`Bridge.UhFormal.isClaspPresentation`).

See more: habiro-le-unified-simple-lie p.28
See more: habiro-le-unified-simple-lie p.21
Convention: `S` and `R` are plain data; the axioms of an antipode and of a universal R-matrix are not part of the predicate. -/
structure IsClaspPresentation (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A)
    (B : Subalgebra k⟦X⟧ A) {ι : Type*} (c' c'' : ι → B) : Prop where
  /-- `c = ∑ c'(i) ⊗ c''(i)` in `A ⊗̂ A`. -/
  hasSum : HasSum k (fun i => tmul k (c' i : A) (c'' i : A)) (claspElement k S R)
  /-- The family `c'` is a topological basis of `B`. -/
  isTopologicalBasis_left : IsTopologicalBasis k c'
  /-- The family `c''` is a topological basis of `B`. -/
  isTopologicalBasis_right : IsTopologicalBasis k c''
  /-- The family `c'` tends to `0` in `A`. -/
  isZeroConvergent_left : IsZeroConvergent k (fun i => (c' i : A))
  /-- The family `c''` tends to `0` in `A`. -/
  isZeroConvergent_right : IsZeroConvergent k (fun i => (c'' i : A))

/-- A subalgebra `B` of a topological ribbon Hopf algebra `A` over `k⟦X⟧`, with coproduct `Δ`,
antipode `S`, universal R-matrix `R` and balanced element `g`, is a core subalgebra when it is
a topological Hopf subalgebra and

* `B` is stable under the adjoint action of `A`;
* `R` lies in the closure of `B ⊗ B` in `A ⊗̂ A`, and `g` lies in the closure of `B` in `A`, both
  for the `h`-adic topology;
* the clasp element has a presentation `c = ∑ c'(i) ⊗ c''(i)` in which each of the families
  `c'` and `c''` tends to `0` in `A` and is a topological basis of `B`.

Here `B ⊗ B` is the span in `A ⊗̂ A` of the tensors `x ⊗̂ y` with `x`, `y` in `B`.  The source's
example, the subalgebra `X_h` of `U_√h`, is a core subalgebra (`Bridge.UhFormal.isCoreSubalgebra`).

See more: habiro-le-unified-simple-lie p.28
Convention: the operations `Δ`, `S`, `R`, `g` are plain data; the axioms of a topological ribbon Hopf algebra are not part of the predicate.  The closures are those that the source writes with an overline. -/
structure IsCoreSubalgebra [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A)
    (g : A) (B : Subalgebra k⟦X⟧ A) : Prop extends IsTopologicalHopfSubalgebra k Δ S B where
  /-- `B` is stable under the adjoint action. -/
  adjoint_mem : ∀ a : A, ∀ x ∈ B, adjoint k Δ S a x ∈ B
  /-- `R` lies in the closure of `B ⊗ B`. -/
  rMatrix_mem : R ∈ closure k (Submodule.span k⟦X⟧ {z | ∃ x ∈ B, ∃ y ∈ B, tmul k x y = z})
  /-- `g` lies in the closure of `B`. -/
  balanced_mem : g ∈ closure k (Subalgebra.toSubmodule B)
  /-- The clasp element is presented by two topological bases of `B` that tend to `0` in `A`. -/
  exists_presentation : ∃ (ι : Type u) (c' c'' : ι → B), IsClaspPresentation k S R B c' c''

/-- The bilinear form `L`, defined on pairs `(x, y)` with `x` in the closure of a subalgebra `B`
of `A` for the `h`-adic topology of `A` and `y` in `B`, is the clasp form of `B` for the families
`c'` and `c''` of elements of `B`, in the sources a presentation `c = ∑ c'(i) ⊗ c''(i)` of the
clasp element of a topological ribbon Hopf algebra of which `B` is a core subalgebra.  Every `x`
in the closure of `B` is a sum `∑ aᵢ c''(i)`, convergent in `A`, with coefficients `aᵢ` in
`k⟦X⟧`, and `L(x, y) = ∑ aᵢ bᵢ` whenever `x = ∑ aᵢ c''(i)` in `A` and `y = ∑ bᵢ c'(i)` in `B`, the
family `b` tending to `0`.  So `L(c''(i), c'(j))` is `1` for `i = j` and `0` otherwise: the form
is dual to `c`.  With it every `x` is the sum `∑ L(x, c'(i)) c''(i)`
(`Hadic.IsClaspForm.hasSum_apply_smul`).  For a presentation of the clasp element whose family `c''`
is a formal basis of the closure of `B`, as in the source, there is exactly one such form
(`Hadic.IsClaspPresentation.existsUnique_isClaspForm`).  The form does not depend on the
presentation (`Hadic.CoreSanity.IsClaspForm.eq_of_isClaspPresentation`).

See more: habiro-le-unified-simple-lie p.29
Convention: a relation between the two families and `L`; that every element of the closure has coordinates in the family `c''` is asked for, as the source states it for core subalgebras. -/
structure IsClaspForm (B : Subalgebra k⟦X⟧ A) {ι : Type*} (c' c'' : ι → B)
    (L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧) : Prop where
  /-- `L(∑ aᵢ c''(i), ∑ bᵢ c'(i)) = ∑ aᵢ bᵢ`. -/
  hasSum_apply : ∀ (x : closure k (Subalgebra.toSubmodule B)) (a : ι → k⟦X⟧) (y : B)
    (b : ι → k⟦X⟧), HasSum k (fun i => a i • (c'' i : A)) (x : A) → IsZeroConvergent k b →
      HasSum k (fun i => b i • c' i) y → HasSum k (fun i => a i * b i) (L x y)
  /-- Every element of the closure of `B` is a sum `∑ aᵢ c''(i)` that converges in `A`. -/
  exists_hasSum : ∀ x : closure k (Subalgebra.toSubmodule B), ∃ a : ι → k⟦X⟧,
    HasSum k (fun i => a i • (c'' i : A)) (x : A)

/-- The formula `∑ R₂ g R₁` of the inverse of the ribbon element, for a two-tensor
`R = ∑ R₁ ⊗ R₂` of `A ⊗̂ A` and an element `g` of an algebra `A` that is separated and complete:
the image of `R` under the extension to `A ⊗̂ A` of the linear map `a ⊗ b ↦ b g a`.  For the
universal R-matrix and the balanced element of a topological ribbon Hopf algebra it is the
inverse of the ribbon element `∑ S(R₁) g R₂`. -/
noncomputable def ribbonInverse [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (R : completedTensor k A A) (g : A) : A :=
  completionLinearLift k
    (TensorProduct.lift
      ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ LinearMap.id (LinearMap.mulRight k⟦X⟧ g))) R

/-- The element `r ^ ε` for a sign `ε`: the ribbon element `r = ∑ S(R₁) g R₂` for `ε = 1`, and
the element `∑ R₂ g R₁` for `ε = -1`, which is the inverse of `r` in a topological ribbon Hopf
algebra. -/
noncomputable def twistElement [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A) (ε : ℤˣ) : A :=
  if ε = 1 then ribbonFormula k S R g else ribbonInverse k R g

/-- The ribbon element `∑ S(R₁) g R₂` and its inverse `∑ R₂ g R₁` lie in the closure of a core
subalgebra `B`: the universal R-matrix lies in the closure of `B ⊗ B`, the balanced element in
the closure of `B`, the antipode maps `B` into `B`, and the closure of `B` contains the products
`x g y` with `x`, `y` in `B`. -/
theorem IsCoreSubalgebra.twistElement_mem_closure [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A}
    {g : A} {B : Subalgebra k⟦X⟧ A} (hB : IsCoreSubalgebra k Δ S R g B) (ε : ℤˣ) :
    twistElement k S R g ε ∈ closure k (Subalgebra.toSubmodule B) := by
  unfold twistElement
  split_ifs
  · exact completionLinearLift_lift_mem_closure k _
      (fun x hx y hy => mul_mul_mem_closure k (hB.antipode_mem x hx) hy hB.balanced_mem)
      (by simpa using hB.rMatrix_mem)
  · exact completionLinearLift_lift_mem_closure k _
      (fun x hx y hy => mul_mul_mem_closure k hy hx hB.balanced_mem)
      (by simpa using hB.rMatrix_mem)

/-- Let `B` be a core subalgebra of `A` for the coproduct `Δ`, the antipode `S`, the universal
R-matrix `R` and the balanced element `g`, and let `c'` and `c''` be two families of elements of
`B`.  The linear form `T` on `B` is the twist form `T₊` (for the sign `ε = 1`) or `T₋` (for
`ε = -1`) of `B` when

* the two families present the clasp element, `c = ∑ c'(i) ⊗ c''(i)`, with each family a
  topological basis of `B` that tends to `0` in `A`;
* the family `c''` is a formal basis of the closure of `B` for the `h`-adic topology of `A`: every
  element of the closure is a sum `∑ aᵢ c''(i)`, convergent in `A`, for exactly one family `a`;
* `T(y) = L(r ^ ε, y)` for the clasp form `L` of `B` for this presentation.

The form does not depend on the presentation (`Hadic.IsTwistForm.unique`) and is ad-invariant
(`Checks.HadicClaspForm.twistForm_adjoint`).  Here `r = ∑ S(R₁) g R₂` is the ribbon element, and
`r⁻¹ = ∑ R₂ g R₁`; both lie in the closure of `B`.  In a ribbon Hopf algebra these are the forms
`y ↦ ⟨r^±1, y⟩` of the source (`Hadic.isTwistForm_iff_apply_zpow`).

Convention: `T±` are the forms (36), `y ↦ ⟨r^±1, y⟩`, of a core subalgebra, an instance of the arbitrary twist systems of Definition 2; `Δ`, `S`, `R`, `g` are plain data; `r^±1` are `∑ S(R₁) g R₂`, `∑ R₂ g R₁`; that `c''` is a formal basis of the closure is asked: as we read the source it always holds, but as we formalise it here it can fail. 

The second condition does not follow from the first: there is a core subalgebra of a topological
ribbon Hopf algebra where it fails for every presentation, so that the forms do not exist
(`Hadic.exists_isCoreSubalgebra_forall_not_isTwistForm`).  Over a field both forms exist as soon as
the coordinates in the family `c''` are unique (`Hadic.IsClaspPresentation.exists_isTwistForm`).

See more: habiro-le-unified-simple-lie p.30
See more: habiro-le-unified-simple-lie p.43 -/
def IsTwistForm [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A}
    {g : A} {B : Subalgebra k⟦X⟧ A} (hB : IsCoreSubalgebra k Δ S R g B) {ι : Type*}
    (c' c'' : ι → B) (ε : ℤˣ) (T : B →ₗ[k⟦X⟧] k⟦X⟧) : Prop :=
  IsClaspPresentation k S R B c' c'' ∧
    (∀ x : closure k (Subalgebra.toSubmodule B), ∃! a : ι → k⟦X⟧,
      HasSum k (fun i => a i • (c'' i : A)) (x : A)) ∧
    ∃ L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧,
      IsClaspForm k B c' c'' L ∧
        T = L ⟨twistElement k S R g ε, hB.twistElement_mem_closure k ε⟩

end Hadic

namespace Hadic

open PowerSeries QuantumGroup QuantumGroup.UhB

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]

/-- The ribbon element `r = ∑ S(R₁) K_{-2ρ} R₂` of the quantized enveloping algebra `U_h(𝔤)` of a
Cartan datum `C` of finite type: the algebra `UhB k C (halfParameter k)` at `v = e^{h/2}`, with

* the antipode `S`;
* the universal R-matrix `R = D Θ⁻¹ = ∑ R₁ ⊗ R₂` along the longest reduced word `w`;
* the balanced element `g = K_{-2ρ}`, where `2ρ` is the sum of the positive roots.

See more: habiro-unified-wrt p.11
See more: habiro-unified-wrt p.12
See more: habiro-le-unified-simple-lie p.43
Convention: `C` is any Cartan datum of finite type and `k` any commutative `ℚ`-algebra, where the sources have `𝔰𝔩₂` or a simple Lie algebra over `ℂ`; for `𝔰𝔩₂` it is `slTwoRibbonElement`, with `g = K⁻¹`; `w` is a longest reduced word and `r` is the same along every such word. -/
noncomputable def ribbonElement (C : CartanDatum I) (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) : UhB k C (halfParameter k) :=
  ribbonFormula k (antipode k C (halfParameter k)) (universalRMatrix k C hC w)
    (rootK k C (halfParameter k) (-C.twoRho))

end Hadic
