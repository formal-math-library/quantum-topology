/-
Products of states on two parts of a boundary manifold and on disjoint unions.
-/
import Canon.FieldTheory.BVBFV.GradedLinearMap
import Canon.FieldTheoryResults.BVBFV.StateSpace
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Products of spaces of states

Composite fields restrict along an open inclusion of boundary manifolds, and a functional of the
restricted fields pulls back.  States on two manifolds give by the graded product a state on their
disjoint union.  On one manifold cut into two unions of components the states that see only the
fields on either part make the space of all states their completed tensor product.

## Main definitions

* `FieldTheoryResults.BVBFV.restrictionMap`: restriction of composite fields along a smooth map.
* `FieldTheoryResults.BVBFV.tensorState`: the product of two states on a disjoint union.
* `FieldTheoryResults.BVBFV.supportedStates`: the states that see only the fields on a part.
* `FieldTheoryResults.BVBFV.IsDenseTensorProduct`: a bilinear map embeds a tensor product densely.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {N' : Type} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N']
  [IsManifold (𝓡 n) ∞ N']
  {ι ρ ρ' : Type} {aPart : Set N} {aPart' : Set N'} {deg : ρ → ℕ} {deg' : ρ' → ℕ}

/-- The pull-back of the forms on a part along a smooth map, as a linear map. -/
def sidePullback (j : N' → N) (hj : ContMDiff (𝓡 n) (𝓡 n) ∞ j) {s : Set N} {s' : Set N'}
    (hs : s' = j ⁻¹' s) (q : ℕ) : sideForms n N s q →ₗ[ℝ] sideForms n N' s' q where
  toFun α := ⟨Manifold.pullback (𝓡 n) (𝓡 n) j α.1, α.2.1.pullback hj, fun y hy => by
    subst hs
    ext v
    simp [Manifold.pullback, α.2.2 (j y) hy]⟩
  map_add' α β := Subtype.ext (Manifold.pullback_add j α.1 β.1)
  map_smul' c α := Subtype.ext (Manifold.pullback_smul j c α.1)

omit [TopologicalSpace N] [TopologicalSpace N'] in
/-- The part of a kind of field pulls back to the part of that kind. -/
theorem preimage_side {j : N' → N} (ha : aPart' = j ⁻¹' aPart) (inA : Bool) :
    (bif inA then aPart' else aPart'ᶜ) = j ⁻¹' (bif inA then aPart else aPartᶜ) := by
  subst ha
  cases inA <;> rfl

/-- **The restriction of fields** along a smooth map `j` of boundary manifolds, in applications the
inclusion of a union of components: a composite field is pulled back, and the residual coordinates
are sent by the partial map `res`, those outside its domain to nothing. A formal function of the
restricted fields takes on a list of fields its value on the list of their restrictions
(`FieldTheoryResults.BVBFV.comap_restrictionMap_apply`), and restriction is functorial
(`FieldTheoryResults.BVBFV.comap_restrictionMap_id`, `FieldTheoryResults.BVBFV.comap_restrictionMap_comp`).

See more: standard textbooks
Convention: `j` carries the `A`-part to the `A`-part and `res` keeps degrees; a residual coordinate line goes to its partner by the identity. -/
def restrictionMap (j : N' → N) (hj : ContMDiff (𝓡 n) (𝓡 n) ∞ j) (ha : aPart' = j ⁻¹' aPart)
    (res : ρ → Option ρ') (hres : ∀ r r', res r = some r' → deg' r' = deg r) :
    GradedLinearMap (compositeSpace n N ι ρ aPart deg) (compositeSpace n N' ι ρ' aPart' deg') 0 where
  toFun
    | Sum.inl (inA, i, r) =>
      match h : res r with
      | none => 0
      | some r' => toDegreePart (Sum.inl (inA, i, r'))
          (by simp only [compositeSpace, add_zero, hres r r' h]) (LinearMap.id (R := ℝ) (M := ℝ))
    | Sum.inr (inA, I, q) =>
      toDegreePart (Sum.inr (inA, I, q)) (add_zero _).symm
        (sidePullback j hj (preimage_side ha inA) q)

variable {N₁ N₂ : Type} [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁]
  [IsManifold (𝓡 n) ∞ N₁] [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₂]
  [IsManifold (𝓡 n) ∞ N₂] {ρ₁ ρ₂ : Type} {a₁ : Set N₁} {a₂ : Set N₂} {deg₁ : ρ₁ → ℕ}
  {deg₂ : ρ₂ → ℕ}

/-- **The tensor product of two states** as a state on the disjoint union: the graded product of
the functionals composed with the restrictions `R₁`, `R₂` of fields to the two pieces. On a disjoint
union of two closed oriented manifolds it makes the space of all states the completed tensor product
of the spaces of states of the two (`QuantisationTheory.BVBFV.isDenseTensorProduct_tensorState_parts`,
on finitely many points `QuantisationTheory.BVBFV.isDenseTensorProduct_tensorState`).

See more: cmr-perturbative-quantum-gauge p.6
See more: cmr-perturbative-quantum-gauge p.22
See more: standard textbooks
Convention: the coefficient of the first factor stands first, parameters to the left with the Koszul sign. -/
def tensorState
    (R₁ : GradedLinearMap (compositeSpace n N ι ρ aPart deg) (compositeSpace n N₁ ι ρ₁ a₁ deg₁) 0)
    (R₂ : GradedLinearMap (compositeSpace n N ι ρ aPart deg) (compositeSpace n N₂ ι ρ₂ a₂ deg₂) 0)
    (F₁ : List (compositeSpace n N₁ ι ρ₁ a₁ deg₁).Point → LaurentSeries ℂ)
    (F₂ : List (compositeSpace n N₂ ι ρ₂ a₂ deg₂).Point → LaurentSeries ℂ) :
    List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ :=
  mul (R₁.comap F₁) (R₂.comap F₂)

/-- The functionals that vanish as soon as one of the fields vanishes on `s`. -/
def supportedFunctionals (s : Set N) :
    Submodule (LaurentSeries ℂ)
      (List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) where
  carrier := {F | ∀ (pre post : List (compositeSpace n N ι ρ aPart deg).Point) (inA : Bool)
    (I : {I : List ι // I ≠ []}) (q : ℕ)
    (α : sideForms n N (bif inA then aPart else aPartᶜ) q), (∀ y ∈ s, α.1 y = 0) →
      F (pre ++ ⟨Sum.inr (inA, I, q), α⟩ :: post) = 0}
  add_mem' := fun hF hG pre post inA I q α hα => by
    simp [hF pre post inA I q α hα, hG pre post inA I q α hα]
  zero_mem' := fun _ _ _ _ _ _ _ => rfl
  smul_mem' := fun a _ hF pre post inA I q α hα => by simp [hF pre post inA I q α hα]

variable [T2Space N] [CompactSpace N]

variable (ι ρ aPart deg) in
/-- **The states on a part** `s` of the polarised manifold `N`, a union of components: the states
that depend only on the fields on `s`. Restriction of fields identifies the states of a closed
oriented manifold with the states on its image under an inclusion into `N` as a union of components:
`QuantisationTheory.BVBFV.bijOn_comap_restrictionMap`. The states on `N` are the completed tensor
product of those on a part and on its complement:
`QuantisationTheory.BVBFV.Union.isDenseTensorProduct_supportedStates`.

See more: cmr-perturbative-quantum-gauge p.6
See more: cmr-perturbative-quantum-gauge p.22
See more: standard textbooks
Convention: they are kept as functionals of the fields on all of `N`, so that the spaces of two parts multiply without an identification with a disjoint union; residual coordinates are not divided, so for two parts the spaces are meant without them. -/
def supportedStates (oN : Manifold.Orientation (𝓡 n) N) (s : Set N) :
    Submodule (LaurentSeries ℂ)
      (List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) :=
  stateSpace ι aPart ρ deg oN ⊓ supportedFunctionals s

/-- The map `μ` **embeds the tensor product of `H₁` and `H₂` densely** in the space `H` of
functions with formal Laurent series as values: on them it is bilinear with values in `H`, the map
it gives on the algebraic tensor product over the Laurent series is injective, and the image is
dense for convergence, at each point, of each coefficient of each Laurent-series multiple.
Equivalently, the products extend to an injective linear map from the algebraic tensor product with
dense image: `Checks.isDenseTensorProduct_iff`.

See more: standard textbooks
Convention: which completion it is, is read from `H`, for states the regular functionals, and `H` is not asked complete; convergence is weak for the residue pairing, so spans are closed and it is exact on finitely many points; injectivity: independent `f i` with `∑ μ (f i) (g i) = 0` have all `g i` zero. -/
def IsDenseTensorProduct {X₁ X₂ X : Type}
    (H₁ : Submodule (LaurentSeries ℂ) (X₁ → LaurentSeries ℂ))
    (H₂ : Submodule (LaurentSeries ℂ) (X₂ → LaurentSeries ℂ))
    (H : Submodule (LaurentSeries ℂ) (X → LaurentSeries ℂ))
    (μ : (X₁ → LaurentSeries ℂ) → (X₂ → LaurentSeries ℂ) → X → LaurentSeries ℂ) : Prop :=
  (∀ f ∈ H₁, ∀ g ∈ H₂, μ f g ∈ H ∧
    (∀ f' ∈ H₁, ∀ a : LaurentSeries ℂ, μ (a • f + f') g = a • μ f g + μ f' g) ∧
    ∀ g' ∈ H₂, ∀ a : LaurentSeries ℂ, μ f (a • g + g') = a • μ f g + μ f g') ∧
  (∀ (k : ℕ) (f : Fin k → X₁ → LaurentSeries ℂ) (g : Fin k → X₂ → LaurentSeries ℂ),
    (∀ i, f i ∈ H₁) → (∀ i, g i ∈ H₂) → LinearIndependent (LaurentSeries ℂ) f →
      (∑ i, μ (f i) (g i)) = 0 → ∀ i, g i = 0) ∧
  ∀ F ∈ H, ∀ (S : Finset (X × LaurentSeries ℂ)) (ε : ℝ), 0 < ε →
    ∃ (k : ℕ) (f : Fin k → X₁ → LaurentSeries ℂ) (g : Fin k → X₂ → LaurentSeries ℂ),
      (∀ i, f i ∈ H₁) ∧ (∀ i, g i ∈ H₂) ∧
        ∀ p ∈ S, ‖(p.2 * F p.1).coeff 0 - (p.2 * (∑ i, μ (f i) (g i)) p.1).coeff 0‖ < ε

end FieldTheoryResults.BVBFV
