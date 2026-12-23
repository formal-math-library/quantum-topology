/-
The action of the shift, and of finite combinations of its powers, on cochains.
-/
import Canon.Lemmas.Duality.MilnorShift.Complexes

/-!
# The shift on cochains

On a space with a shift (`AlgebraicTopology.MilnorShift.ShiftData`) the powers of the shift act
on singular cochains; the `i`-th power moves supports up by `i`.  Finite combinations of these
powers, that is, Laurent polynomials in the shift, act as well.  The powers of the shift commute
with the coboundary, and all these operators preserve the cochains with support bounded below
and those with support bounded above.

## Main definitions and statements

* `ShiftData.shiftPow i n`: the `i`-th power of the shift on `n`-cochains,
  `(t ^ i • φ) σ = φ (τ ^ (-i) ∘ σ)`.
* `ShiftData.act q n`: the operator `∑ i, q i • t ^ i` for a finitely supported `q : ℤ →₀ R`.
* `ShiftData.supportedIn_shiftPow_upper`: the `i`-th power of the shift moves supports up by
  `i`.
* `ShiftData.reverse`: the inverse shift with the opposite height, which exchanges the cochains
  with support bounded below and those with support bounded above.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology.MilnorShift

namespace ShiftData

variable {X : Type u} [TopologicalSpace X] (D : ShiftData X)
  (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

/-- The action of the `i`-th power of the shift on cochains: the pull-back along the power
`τ ^ (-i)` of the homeomorphism, `(t ^ i • φ) σ = φ (τ ^ (-i) ∘ σ)`. -/
noncomputable def shiftPow (i : ℤ) (n : ℕ) : singularCochain X A n →ₗ[R] singularCochain X A n :=
  singularCochainMap R A n ⟨(D.τ ^ (-i) : X ≃ₜ X), (D.τ ^ (-i)).continuous⟩

/-- The zeroth power of the shift acts as the identity. -/
theorem shiftPow_zero (n : ℕ) : D.shiftPow R A 0 n = LinearMap.id := by
  have h : (⟨(D.τ ^ (-(0 : ℤ)) : X ≃ₜ X), (D.τ ^ (-(0 : ℤ))).continuous⟩ : C(X, X)) =
      ContinuousMap.id X := by
    ext x
    simp
  rw [shiftPow, h, singularCochainMap_id]

/-- The action of a sum of exponents is the composite of the actions. -/
theorem shiftPow_add (i j : ℤ) (n : ℕ) :
    D.shiftPow R A (i + j) n = (D.shiftPow R A i n).comp (D.shiftPow R A j n) := by
  have h : (⟨(D.τ ^ (-(i + j)) : X ≃ₜ X), (D.τ ^ (-(i + j))).continuous⟩ : C(X, X)) =
      (⟨(D.τ ^ (-j) : X ≃ₜ X), (D.τ ^ (-j)).continuous⟩ : C(X, X)).comp
        ⟨(D.τ ^ (-i) : X ≃ₜ X), (D.τ ^ (-i)).continuous⟩ := by
    ext x
    change (D.τ ^ (-(i + j))) x = (D.τ ^ (-j)) ((D.τ ^ (-i)) x)
    rw [← Homeomorph.mul_apply, ← zpow_add]
    congr 2
    ring
  rw [shiftPow, h, singularCochainMap_comp]
  rfl

/-- The action of a sum of exponents, on a cochain. -/
theorem shiftPow_add_apply (i j : ℤ) (n : ℕ) (φ : singularCochain X A n) :
    D.shiftPow R A (i + j) n φ = D.shiftPow R A i n (D.shiftPow R A j n φ) := by
  rw [shiftPow_add]
  rfl

/-- The actions of opposite exponents are inverse to each other. -/
theorem shiftPow_neg_shiftPow (i : ℤ) (n : ℕ) (φ : singularCochain X A n) :
    D.shiftPow R A (-i) n (D.shiftPow R A i n φ) = φ := by
  rw [← shiftPow_add_apply, neg_add_cancel, shiftPow_zero]
  rfl

/-- The powers of the shift commute with the coboundary. -/
theorem shiftPow_coboundary (i : ℤ) (n : ℕ) (φ : singularCochain X A n) :
    D.shiftPow R A i (n + 1) (singularCoboundary R X A n φ) =
      singularCoboundary R X A n (D.shiftPow R A i n φ) :=
  singularCochainMap_singularCoboundary R A n _ φ

variable {R A}

/-- The `i`-th power of the shift moves a support of a cochain by the `i`-th power of the
homeomorphism. -/
theorem supportedIn_shiftPow (i : ℤ) {n : ℕ} {φ : singularCochain X A n} {T : Set X}
    (h : SupportedIn φ T) :
    SupportedIn (D.shiftPow R A i n φ) ((D.τ ^ (-i) : X ≃ₜ X) ⁻¹' T) :=
  h.map R ⟨(D.τ ^ (-i) : X ≃ₜ X), (D.τ ^ (-i)).continuous⟩

/-- The `i`-th power of the shift preserves the supports of the family. -/
theorem supportedIn_shiftPow_of_mem (i : ℤ) {n : ℕ} {φ : singularCochain X A n} {S : Set X}
    (hS : S ∈ D.supports) (h : SupportedIn φ S) : SupportedIn (D.shiftPow R A i n φ) S := by
  refine (D.supportedIn_shiftPow i h).mono fun x hx => ?_
  exact (D.zpow_mem_iff hS (-i) x).1 hx

/-- The `i`-th power of the shift moves supports up by `i`. -/
theorem supportedIn_shiftPow_upper (i : ℤ) {n : ℕ} {φ : singularCochain X A n} {S : Set X}
    (hS : S ∈ D.supports) {m : ℝ} (h : SupportedIn φ (D.upper S m)) :
    SupportedIn (D.shiftPow R A i n φ) (D.upper S (m + i)) := by
  refine (D.supportedIn_shiftPow i h).mono fun x hx => ?_
  have h1 : (D.τ ^ (-i)) x ∈ S := hx.1
  have h2 : m ≤ D.height ((D.τ ^ (-i)) x) := hx.2
  rw [D.height_zpow] at h2
  refine ⟨(D.zpow_mem_iff hS (-i) x).1 h1, ?_⟩
  change m + i ≤ D.height x
  push_cast at h2
  linarith

/-- The `i`-th power of the shift moves supports up by `i`. -/
theorem supportedIn_shiftPow_lower (i : ℤ) {n : ℕ} {φ : singularCochain X A n} {S : Set X}
    (hS : S ∈ D.supports) {m : ℝ} (h : SupportedIn φ (D.lower S m)) :
    SupportedIn (D.shiftPow R A i n φ) (D.lower S (m + i)) := by
  refine (D.supportedIn_shiftPow i h).mono fun x hx => ?_
  have h1 : (D.τ ^ (-i)) x ∈ S := hx.1
  have h2 : D.height ((D.τ ^ (-i)) x) ≤ m := hx.2
  rw [D.height_zpow] at h2
  refine ⟨(D.zpow_mem_iff hS (-i) x).1 h1, ?_⟩
  change D.height x ≤ m + i
  push_cast at h2
  linarith

/-- A power of the shift preserves the cochains supported in a member of the family. -/
theorem shiftPow_mem_proper (i : ℤ) {n : ℕ} {φ : singularCochain X A n}
    (h : φ ∈ D.proper R A n) : D.shiftPow R A i n φ ∈ D.proper R A n := by
  obtain ⟨S, hS, hφ⟩ := h
  exact ⟨S, hS, D.supportedIn_shiftPow_of_mem i hS hφ⟩

/-- A power of the shift preserves the cochains with support bounded below. -/
theorem shiftPow_mem_above (i : ℤ) {n : ℕ} {φ : singularCochain X A n}
    (h : φ ∈ D.above R A n) : D.shiftPow R A i n φ ∈ D.above R A n := by
  obtain ⟨S, hS, m, hφ⟩ := h
  exact ⟨S, hS, m + i, D.supportedIn_shiftPow_upper i hS hφ⟩

/-- A power of the shift preserves the cochains with support bounded above. -/
theorem shiftPow_mem_below (i : ℤ) {n : ℕ} {φ : singularCochain X A n}
    (h : φ ∈ D.below R A n) : D.shiftPow R A i n φ ∈ D.below R A n := by
  obtain ⟨S, hS, m, hφ⟩ := h
  exact ⟨S, hS, m + i, D.supportedIn_shiftPow_lower i hS hφ⟩

variable (R A)

/-! ### Finite combinations of powers of the shift -/

/-- The action on cochains of a finite combination of powers of the shift: the operator
`∑ i, q i • t ^ i` for a finitely supported function `q` on the integers, a Laurent polynomial
in the shift. -/
noncomputable def act (q : ℤ →₀ R) (n : ℕ) : singularCochain X A n →ₗ[R] singularCochain X A n :=
  q.sum fun i c => c • D.shiftPow R A i n

/-- The value of the operator `∑ i, q i • t ^ i` on a cochain. -/
theorem act_apply (q : ℤ →₀ R) (n : ℕ) (φ : singularCochain X A n) :
    D.act R A q n φ = q.sum fun i c => c • D.shiftPow R A i n φ := by
  rw [act, Finsupp.sum, Finsupp.sum, LinearMap.sum_apply]
  rfl

/-- The operator of a single power of the shift. -/
theorem act_single (i : ℤ) (c : R) (n : ℕ) (φ : singularCochain X A n) :
    D.act R A (Finsupp.single i c) n φ = c • D.shiftPow R A i n φ := by
  rw [act_apply, Finsupp.sum_single_index]
  rw [zero_smul]

variable {R A}

/-- A finite combination of powers of the shift preserves the cochains with support bounded
below. -/
theorem act_mem_above (q : ℤ →₀ R) {n : ℕ} {φ : singularCochain X A n}
    (h : φ ∈ D.above R A n) : D.act R A q n φ ∈ D.above R A n := by
  rw [act_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (D.shiftPow_mem_above i h)

/-- A finite combination of powers of the shift preserves the cochains with support bounded
above. -/
theorem act_mem_below (q : ℤ →₀ R) {n : ℕ} {φ : singularCochain X A n}
    (h : φ ∈ D.below R A n) : D.act R A q n φ ∈ D.below R A n := by
  rw [act_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (D.shiftPow_mem_below i h)

/-! ### Reversal -/

/-- The same space with the inverse shift and the opposite height function. -/
def reverse : ShiftData X where
  τ := D.τ⁻¹
  height x := -D.height x
  continuous_height := D.continuous_height.neg
  height_τ x := by
    have h := D.height_zpow (-1) x
    rw [zpow_neg_one] at h
    rw [h]
    push_cast
    ring
  supports := D.supports
  nonempty_supports := D.nonempty_supports
  directed := D.directed
  isClosed_of_mem := D.isClosed_of_mem
  τ_mem_iff S hS x := by
    have h := D.zpow_mem_iff hS (-1) x
    rw [zpow_neg_one] at h
    exact h

/-- The part above `m` for the reversed data is the part below `-m`. -/
theorem reverse_upper (S : Set X) (m : ℝ) : D.reverse.upper S m = D.lower S (-m) := by
  ext x
  change x ∈ S ∧ m ≤ -D.height x ↔ x ∈ S ∧ D.height x ≤ -m
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, by linarith⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, by linarith⟩

variable (R A)

/-- Reversal exchanges the cochains with support bounded below and those with support bounded
above. -/
theorem reverse_above (n : ℕ) : D.reverse.above R A n = D.below R A n := by
  ext φ
  constructor
  · rintro ⟨S, hS, m, h⟩
    exact ⟨S, hS, -m, by rwa [reverse_upper] at h⟩
  · rintro ⟨S, hS, m, h⟩
    exact ⟨S, hS, -m, by rwa [reverse_upper, neg_neg]⟩

/-- The power `i` of the reversed shift is the power `-i` of the shift. -/
theorem reverse_shiftPow (i : ℤ) (n : ℕ) : D.reverse.shiftPow R A i n = D.shiftPow R A (-i) n := by
  have h : (D.reverse.τ ^ (-i) : X ≃ₜ X) = D.τ ^ (-(-i)) := by
    change (D.τ⁻¹) ^ (-i) = D.τ ^ (-(-i))
    rw [inv_zpow, ← zpow_neg]
  unfold shiftPow
  congr 1
  ext x
  exact congrArg (fun g : X ≃ₜ X => g x) h

/-- The operator `∑ i, q i • t ^ i` of the reversed shift is the operator of the shift for the
combination `i ↦ q (-i)`. -/
theorem reverse_act (q : ℤ →₀ R) (n : ℕ) (φ : singularCochain X A n) :
    D.reverse.act R A q n φ =
      D.act R A (q.mapDomain fun i => -i) n φ := by
  rw [act_apply, act_apply, Finsupp.sum_mapDomain_index_inj neg_injective]
  refine Finset.sum_congr rfl fun i _ => ?_
  beta_reduce
  rw [reverse_shiftPow]

end ShiftData

end AlgebraicTopology.MilnorShift
