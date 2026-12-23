/-
The strata that meet a fibre of the convolution map, in coset language.
-/
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Fibres of convolution and semi-infinite strata

In a group `L` with a subgroup `K`, a homomorphism `τ` from an additive group `Y` and a subgroup
`N` normalised by its image, the orbits are `K τ μ K` and the strata `N τ ν K`.  A point `x` of
the fibre over `τ σ` of the product `K τ μ₁ K × K τ μ₂ K → L / K` that lies in the stratum of `ν`
forces the stratum of `σ - ν` to meet the orbit of `μ₂`.  Given a lower bound for the strata that
meet an orbit, this bounds the strata that meet the fibre, and bounds the products.

## Main results

* `ConvolutionStrata.exists_mem_orbit_inter_stratum`: the second stratum.
* `ConvolutionStrata.le_of_mem_fibre`: the bound on the first.
* `ConvolutionStrata.eq_of_mem_fibre_of_eq`: a fibre with one point.
-/

variable {L : Type*} [Group L] (K N : Subgroup L) {Y : Type*} [AddCommGroup Y]
  (τ : Multiplicative Y →* L)

namespace ConvolutionStrata

open scoped Pointwise

/-- The orbit of `τ μ` under `K`, in `L / K`. -/
def orbit (μ : Y) : Set (L ⧸ K) :=
  {x | ∃ a ∈ K, x = ↑(a * τ (Multiplicative.ofAdd μ))}

/-- The stratum `N τ ν K`, in `L / K`. -/
def stratum (ν : Y) : Set (L ⧸ K) :=
  {x | ∃ n ∈ N, x = ↑(n * τ (Multiplicative.ofAdd ν))}

/-- The first factors of the factorisations of `z` through the orbits of `μ₁` and `μ₂`. -/
def fibre (μ₁ μ₂ : Y) (z : L) : Set (L ⧸ K) :=
  {x | x ∈ orbit K τ μ₁ ∧ ∃ g : L, x = ↑g ∧ ((g⁻¹ * z : L) : L ⧸ K) ∈ orbit K τ μ₂}

variable {K N τ}

/-- An orbit is stable under `K`. -/
theorem mul_mem_orbit {μ : Y} {g a : L} (ha : a ∈ K) (hg : (g : L ⧸ K) ∈ orbit K τ μ) :
    ((a * g : L) : L ⧸ K) ∈ orbit K τ μ := by
  obtain ⟨b, hb, e⟩ := hg
  refine ⟨a * b, mul_mem ha hb, ?_⟩
  rw [QuotientGroup.eq] at e ⊢
  simpa [mul_assoc] using e

/-- Membership of the fibre does not depend on the representative. -/
theorem mem_fibre_iff {μ₁ μ₂ : Y} {z g : L} :
    (g : L ⧸ K) ∈ fibre K τ μ₁ μ₂ z ↔
      (g : L ⧸ K) ∈ orbit K τ μ₁ ∧ ((g⁻¹ * z : L) : L ⧸ K) ∈ orbit K τ μ₂ := by
  refine ⟨fun ⟨h₁, g', e, h₂⟩ => ⟨h₁, ?_⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, g, rfl, h₂⟩⟩
  rw [QuotientGroup.eq] at e
  have := mul_mem_orbit e h₂
  rwa [← mul_assoc, mul_assoc g⁻¹, mul_inv_cancel, mul_one] at this

/-- Translating the target by an element of `K` translates the fibre. -/
theorem smul_mem_fibre_iff {μ₁ μ₂ : Y} {z a : L} (ha : a ∈ K) {x : L ⧸ K} :
    a • x ∈ fibre K τ μ₁ μ₂ (a * z) ↔ x ∈ fibre K τ μ₁ μ₂ z := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mem_fibre_iff, mem_fibre_iff,
      show (a * g)⁻¹ * (a * z) = g⁻¹ * z by group]
    refine and_congr_left fun _ => ⟨fun h => ?_, mul_mem_orbit ha⟩
    simpa using mul_mem_orbit (K.inv_mem ha) h

variable (hτ : ∀ ν : Y, ∀ n ∈ N,
  τ (Multiplicative.ofAdd ν) * n * (τ (Multiplicative.ofAdd ν))⁻¹ ∈ N)

include hτ in
/-- A point of the fibre over `τ σ` in the stratum of `ν` gives a point of the orbit of `μ₂` in
the stratum of `σ - ν`. -/
theorem exists_mem_orbit_inter_stratum {μ₁ μ₂ σ ν : Y} {x : L ⧸ K}
    (hx : x ∈ fibre K τ μ₁ μ₂ (τ (Multiplicative.ofAdd σ))) (hν : x ∈ stratum K N τ ν) :
    (orbit K τ μ₂ ∩ stratum K N τ (σ - ν)).Nonempty := by
  obtain ⟨n, hn, rfl⟩ := hν
  refine ⟨_, (mem_fibre_iff.1 hx).2,
    τ (Multiplicative.ofAdd (-ν)) * n⁻¹ * (τ (Multiplicative.ofAdd (-ν)))⁻¹,
    hτ _ _ (N.inv_mem hn), ?_⟩
  congr 1
  rw [sub_eq_add_neg, add_comm, ofAdd_add, map_mul, ofAdd_neg, map_inv]
  group

include hτ in
/-- Let `h` be additive and at least `-m` on every stratum that meets the orbit of `μ₂`.  Then
every stratum that meets the fibre over `τ σ` has `h ν ≤ h σ + m`. -/
theorem le_of_mem_fibre {Z : Type*} [AddCommGroup Z] [PartialOrder Z] [IsOrderedAddMonoid Z]
    (h : Y →+ Z) {m : Z} {μ₁ μ₂ σ ν : Y}
    (hlow : ∀ η, (orbit K τ μ₂ ∩ stratum K N τ η).Nonempty → -m ≤ h η) {x : L ⧸ K}
    (hx : x ∈ fibre K τ μ₁ μ₂ (τ (Multiplicative.ofAdd σ))) (hν : x ∈ stratum K N τ ν) :
    h ν ≤ h σ + m := by
  have := hlow _ (exists_mem_orbit_inter_stratum hτ hx hν)
  rw [map_sub, neg_le, neg_sub] at this
  exact sub_le_iff_le_add'.1 this

include hτ in
/-- The fibre over `τ σ` lies in the strata of the `ν` with `h ν ≤ h σ + m` that meet the orbit
of `μ₁`. -/
theorem fibre_subset {Z : Type*} [AddCommGroup Z] [PartialOrder Z] [IsOrderedAddMonoid Z]
    (h : Y →+ Z) {m : Z} {μ₁ μ₂ σ : Y} (hex : ∀ x : L ⧸ K, ∃ ν, x ∈ stratum K N τ ν)
    (hlow : ∀ η, (orbit K τ μ₂ ∩ stratum K N τ η).Nonempty → -m ≤ h η) :
    fibre K τ μ₁ μ₂ (τ (Multiplicative.ofAdd σ)) ⊆
      ⋃ ν ∈ {ν | h ν ≤ h σ + m}, orbit K τ μ₁ ∩ stratum K N τ ν := by
  intro x hx
  obtain ⟨ν, hν⟩ := hex x
  exact Set.mem_biUnion (le_of_mem_fibre hτ h hlow hx hν) ⟨hx.1, hν⟩

include hτ in
/-- If every stratum meeting the orbit of `μᵢ` is at least `σᵢ` in a partial order, and the
stratum of `σ₁` meets the first orbit in one point, then the fibre over `τ (σ₁ + σ₂)` is that
point. -/
theorem eq_of_mem_fibre_of_eq {μ₁ μ₂ σ₁ σ₂ : Y} (C : AddSubmonoid Y)
    (hC : ∀ c ∈ C, -c ∈ C → c = 0) (hex : ∀ x : L ⧸ K, ∃ ν, x ∈ stratum K N τ ν)
    (hlow₁ : ∀ η, (orbit K τ μ₁ ∩ stratum K N τ η).Nonempty → η - σ₁ ∈ C)
    (hlow₂ : ∀ η, (orbit K τ μ₂ ∩ stratum K N τ η).Nonempty → η - σ₂ ∈ C)
    (hone : (orbit K τ μ₁ ∩ stratum K N τ σ₁).Subsingleton) {x x' : L ⧸ K}
    (hx : x ∈ fibre K τ μ₁ μ₂ (τ (Multiplicative.ofAdd (σ₁ + σ₂))))
    (hx' : x' ∈ fibre K τ μ₁ μ₂ (τ (Multiplicative.ofAdd (σ₁ + σ₂)))) : x = x' := by
  have key : ∀ y ∈ fibre K τ μ₁ μ₂ (τ (Multiplicative.ofAdd (σ₁ + σ₂))),
      y ∈ orbit K τ μ₁ ∩ stratum K N τ σ₁ := fun y hy => by
    obtain ⟨ν, hν⟩ := hex y
    have h₁ : ν - σ₁ ∈ C := hlow₁ ν ⟨y, hy.1, hν⟩
    have h₂ := hlow₂ _ (exists_mem_orbit_inter_stratum hτ hy hν)
    rw [show σ₁ + σ₂ - ν - σ₂ = -(ν - σ₁) by abel] at h₂
    rw [sub_eq_zero.1 (hC _ h₁ h₂)] at hν
    exact ⟨hy.1, hν⟩
  exact hone (key x hx) (key x' hx')

include hτ in
/-- The orbit reached by the product of two orbits is bounded: if the stratum of `σ` consists
of lower bounds, `σ - (σ₁ + σ₂)` lies in `C` whenever the fibre over `τ σ` is not empty. -/
theorem sub_mem_of_mem_fibre {μ₁ μ₂ σ₁ σ₂ σ : Y} (C : AddSubmonoid Y)
    (hex : ∀ x : L ⧸ K, ∃ ν, x ∈ stratum K N τ ν)
    (hlow₁ : ∀ η, (orbit K τ μ₁ ∩ stratum K N τ η).Nonempty → η - σ₁ ∈ C)
    (hlow₂ : ∀ η, (orbit K τ μ₂ ∩ stratum K N τ η).Nonempty → η - σ₂ ∈ C) {x : L ⧸ K}
    (hx : x ∈ fibre K τ μ₁ μ₂ (τ (Multiplicative.ofAdd σ))) : σ - (σ₁ + σ₂) ∈ C := by
  obtain ⟨ν, hν⟩ := hex x
  have h := C.add_mem (hlow₁ ν ⟨x, hx.1, hν⟩)
    (hlow₂ _ (exists_mem_orbit_inter_stratum hτ hx hν))
  rwa [show ν - σ₁ + (σ - ν - σ₂) = σ - (σ₁ + σ₂) by abel] at h

end ConvolutionStrata
