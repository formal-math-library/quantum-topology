/-
Finite bases of the group of nowhere vanishing continuous functions modulo exponentials.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Homeomorph.Defs

/-!
# Bases of nowhere vanishing functions modulo exponentials

For a topological space `X`, the nowhere vanishing continuous functions `X → ℂ` form a group
under pointwise multiplication, and those of the form `exp ∘ φ` with `φ` continuous form a
subgroup.  A finite family `V` of such functions is a *logarithmic basis* when every nowhere
vanishing continuous function is, up to an exponential, a unique product of integer powers of
the members of `V`.  The number of members of such a family only depends on `X`, and is carried
along homeomorphisms.
-/

open scoped BigOperators

namespace ContinuousLog

section Algebra

variable {G : Type*} [CommGroup G]

/-- A product of integer powers of one element is the power by the sum of the exponents. -/
theorem prod_zpow_eq_zpow_sum {κ : Type*} (s : Finset κ) (x : G) (e : κ → ℤ) :
    ∏ j ∈ s, x ^ e j = x ^ ∑ j ∈ s, e j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add, ih]

/-- Substituting a family of power products into a power product multiplies the exponent
matrices. -/
theorem prod_prod_zpow_zpow {ι κ : Type*} [Fintype ι] [Fintype κ] (v : ι → G) (a : κ → ι → ℤ)
    (e : κ → ℤ) :
    ∏ j, (∏ k, v k ^ a j k) ^ e j = ∏ k, v k ^ ∑ j, e j * a j k := by
  have h1 : ∀ j, (∏ k, v k ^ a j k) ^ e j = ∏ k, v k ^ (e j * a j k) := by
    intro j
    rw [← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← zpow_mul, mul_comm]
  rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_comm]
  exact Finset.prod_congr rfl fun k _ => prod_zpow_eq_zpow_sum _ _ _

/-- If the family `w` is expressed through `v` by the exponent matrix `a` and `v` through `w`
by `b`, both modulo the subgroup `E`, and `v` is independent modulo `E`, then `b * a = 1`. -/
theorem matrix_mul_eq_one_of_mem (E : Subgroup G) {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (v : ι → G) (w : κ → G)
    (hv : ∀ n : ι → ℤ, ∏ i, v i ^ n i ∈ E → n = 0)
    (a : κ → ι → ℤ) (ha : ∀ j, w j / ∏ i, v i ^ a j i ∈ E)
    (b : ι → κ → ℤ) (hb : ∀ i, v i / ∏ j, w j ^ b i j ∈ E) :
    (Matrix.of b : Matrix ι κ ℤ) * (Matrix.of a : Matrix κ ι ℤ) = 1 := by
  ext i k
  -- `v i` agrees modulo `E` with the power product of the `v k` with exponents `(b * a) i k`
  have h1 : (∏ j, w j ^ b i j) / ∏ j, (∏ k, v k ^ a j k) ^ b i j ∈ E := by
    rw [← Finset.prod_div_distrib]
    refine Subgroup.prod_mem E fun j _ => ?_
    rw [← div_zpow]
    exact Subgroup.zpow_mem E (ha j) _
  have h2 : v i / ∏ k, v k ^ ∑ j, b i j * a j k ∈ E := by
    rw [← prod_prod_zpow_zpow v a (b i)]
    have := Subgroup.mul_mem E (hb i) h1
    rwa [div_mul_div_cancel] at this
  have h3 : ∏ k, v k ^ ((∑ j, b i j * a j k) - if k = i then 1 else 0) ∈ E := by
    have e1 : ∏ k, v k ^ ((∑ j, b i j * a j k) - if k = i then 1 else 0) =
        (∏ k, v k ^ ∑ j, b i j * a j k) / v i := by
      have : ∀ k, v k ^ ((∑ j, b i j * a j k) - if k = i then 1 else 0) =
          v k ^ (∑ j, b i j * a j k) / if k = i then v k else 1 := by
        intro k
        rw [zpow_sub, div_eq_mul_inv]
        congr 2
        split_ifs <;> simp
      rw [Finset.prod_congr rfl fun k _ => this k, Finset.prod_div_distrib,
        Finset.prod_ite_eq' Finset.univ i v, if_pos (Finset.mem_univ i)]
    rw [e1, ← inv_div]
    exact Subgroup.inv_mem E h2
  have h4 := congr_fun (hv _ h3) k
  simp only [Pi.zero_apply] at h4
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply]
  have h5 : (if i = k then (1 : ℤ) else 0) = if k = i then 1 else 0 := by
    by_cases h : i = k
    · simp [h]
    · simp [h, Ne.symm h]
  rw [h5]
  linarith

/-- Two finite families, each generating a commutative group modulo a subgroup `E` and each
independent modulo `E`, have the same number of members. -/
theorem card_eq_of_mem (E : Subgroup G) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → G) (w : κ → G)
    (hv : ∀ g : G, ∃ n : ι → ℤ, g / ∏ i, v i ^ n i ∈ E)
    (hv' : ∀ n : ι → ℤ, ∏ i, v i ^ n i ∈ E → n = 0)
    (hw : ∀ g : G, ∃ n : κ → ℤ, g / ∏ j, w j ^ n j ∈ E)
    (hw' : ∀ n : κ → ℤ, ∏ j, w j ^ n j ∈ E → n = 0) :
    Fintype.card ι = Fintype.card κ := by
  classical
  choose a ha using fun j => hv (w j)
  choose b hb using fun i => hw (v i)
  exact Matrix.square_of_invertible (Matrix.of b) (Matrix.of a)
    (matrix_mul_eq_one_of_mem E v w hv' a ha b hb)
    (matrix_mul_eq_one_of_mem E w v hw' b hb a ha)

end Algebra

section Functions

variable {X : Type*} [TopologicalSpace X] {ι κ : Type*}

/-- The group of nowhere vanishing continuous complex functions on `X`, as a subgroup of the
group of all functions from `X` to the units of `ℂ`. -/
def unitFunctions (X : Type*) [TopologicalSpace X] : Subgroup (X → ℂˣ) where
  carrier := {f | Continuous fun x => (f x : ℂ)}
  mul_mem' := by
    intro f g hf hg
    have h : Continuous fun x => (f x : ℂ) * (g x : ℂ) := Continuous.mul hf hg
    simpa using h
  one_mem' := by
    have h : Continuous fun _ : X => (1 : ℂ) := continuous_const
    simpa using h
  inv_mem' := by
    intro f hf
    have h : Continuous fun x => ((f x : ℂ))⁻¹ := Continuous.inv₀ hf fun x => Units.ne_zero _
    simpa using h

/-- The subgroup of exponentials `exp ∘ φ`, `φ` continuous, among the nowhere vanishing
continuous functions. -/
def expFunctions (X : Type*) [TopologicalSpace X] : Subgroup (unitFunctions X) where
  carrier := {f | ∃ φ : X → ℂ, Continuous φ ∧ ∀ x, ((f : X → ℂˣ) x : ℂ) = Complex.exp (φ x)}
  mul_mem' := by
    rintro f g ⟨φ, hφ, hf⟩ ⟨ψ, hψ, hg⟩
    exact ⟨fun x => φ x + ψ x, hφ.add hψ, fun x => by simp [hf x, hg x, Complex.exp_add]⟩
  one_mem' := ⟨fun _ => 0, continuous_const, fun x => by simp⟩
  inv_mem' := by
    rintro f ⟨φ, hφ, hf⟩
    exact ⟨fun x => -φ x, hφ.neg, fun x => by simp [hf x, Complex.exp_neg]⟩

/-- A finite family `V` of complex functions on `X` is a *logarithmic basis* if its members are
continuous and nowhere zero, every continuous nowhere vanishing function is a product of
integer powers of the members times the exponential of a continuous function, and such a power
product is itself an exponential of a continuous function only when all exponents vanish. -/
def IsLogBasis [Fintype ι] (V : ι → X → ℂ) : Prop :=
  (∀ i, Continuous (V i)) ∧ (∀ i x, V i x ≠ 0) ∧
  (∀ f : X → ℂ, Continuous f → (∀ x, f x ≠ 0) →
    ∃ (n : ι → ℤ) (φ : X → ℂ), Continuous φ ∧
      ∀ x, f x = (∏ i, V i x ^ n i) * Complex.exp (φ x)) ∧
  (∀ n : ι → ℤ, (∃ φ : X → ℂ, Continuous φ ∧ ∀ x, ∏ i, V i x ^ n i = Complex.exp (φ x)) →
    n = 0)

/-- A continuous nowhere vanishing function as an element of the group `unitFunctions X`. -/
noncomputable def toUnitFunctions (f : X → ℂ) (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) : unitFunctions X :=
  ⟨fun x => Units.mk0 (f x) (h0 x), hf⟩

/-- The value of a power product of elements of `unitFunctions X`. -/
theorem coe_prod_zpow_toUnitFunctions [Fintype ι] (V : ι → X → ℂ) (hV : ∀ i, Continuous (V i))
    (h0 : ∀ i x, V i x ≠ 0) (n : ι → ℤ) (x : X) :
    (((∏ i, toUnitFunctions (V i) (hV i) (h0 i) ^ n i : unitFunctions X) : X → ℂˣ) x : ℂ) =
      ∏ i, V i x ^ n i := by
  simp [toUnitFunctions]

/-- The members of a logarithmic basis generate the nowhere vanishing continuous functions
modulo exponentials. -/
theorem IsLogBasis.exists_div_mem [Fintype ι] {V : ι → X → ℂ} (hV : IsLogBasis V)
    (g : unitFunctions X) :
    ∃ n : ι → ℤ, g / ∏ i, toUnitFunctions (V i) (hV.1 i) (hV.2.1 i) ^ n i ∈ expFunctions X := by
  obtain ⟨n, φ, hφ, h⟩ := hV.2.2.1 (fun x => ((g : X → ℂˣ) x : ℂ)) g.2
    fun x => Units.ne_zero _
  refine ⟨n, φ, hφ, fun x => ?_⟩
  have h1 := coe_prod_zpow_toUnitFunctions V hV.1 hV.2.1 n x
  have h2 : (((g / ∏ i, toUnitFunctions (V i) (hV.1 i) (hV.2.1 i) ^ n i :
      unitFunctions X) : X → ℂˣ) x : ℂ) = ((g : X → ℂˣ) x : ℂ) / ∏ i, V i x ^ n i := by
    rw [← h1]
    simp
  rw [h2, h x]
  have h3 : ∏ i, V i x ^ n i ≠ 0 := by
    rw [← h1]
    exact Units.ne_zero _
  field_simp

/-- The members of a logarithmic basis are independent modulo exponentials. -/
theorem IsLogBasis.eq_zero_of_mem [Fintype ι] {V : ι → X → ℂ} (hV : IsLogBasis V)
    (n : ι → ℤ)
    (hn : ∏ i, toUnitFunctions (V i) (hV.1 i) (hV.2.1 i) ^ n i ∈ expFunctions X) : n = 0 := by
  obtain ⟨φ, hφ, h⟩ := hn
  refine hV.2.2.2 n ⟨φ, hφ, fun x => ?_⟩
  rw [← coe_prod_zpow_toUnitFunctions V hV.1 hV.2.1 n x]
  exact h x

/-- Two logarithmic bases of the same space have the same number of members. -/
theorem IsLogBasis.card_eq [Fintype ι] [Fintype κ] {V : ι → X → ℂ} {W : κ → X → ℂ}
    (hV : IsLogBasis V) (hW : IsLogBasis W) : Fintype.card ι = Fintype.card κ :=
  card_eq_of_mem (expFunctions X) _ _ hV.exists_div_mem hV.eq_zero_of_mem hW.exists_div_mem
    hW.eq_zero_of_mem

/-- A logarithmic basis pulls back along a homeomorphism to a logarithmic basis. -/
theorem IsLogBasis.comp_homeomorph [Fintype ι] {Y : Type*} [TopologicalSpace Y]
    {V : ι → X → ℂ} (e : Y ≃ₜ X) (hV : IsLogBasis V) : IsLogBasis fun i y => V i (e y) := by
  refine ⟨fun i => (hV.1 i).comp e.continuous, fun i y => hV.2.1 i (e y), fun f hf h0 => ?_,
    fun n hn => ?_⟩
  · obtain ⟨n, φ, hφ, h⟩ := hV.2.2.1 (fun x => f (e.symm x)) (hf.comp e.symm.continuous)
      fun x => h0 _
    refine ⟨n, fun y => φ (e y), hφ.comp e.continuous, fun y => ?_⟩
    have := h (e y)
    simpa using this
  · obtain ⟨φ, hφ, h⟩ := hn
    refine hV.2.2.2 n ⟨fun x => φ (e.symm x), hφ.comp e.symm.continuous, fun x => ?_⟩
    have := h (e.symm x)
    simpa using this

/-- Homeomorphic spaces with logarithmic bases: the bases have the same number of members. -/
theorem IsLogBasis.card_eq_of_homeomorph [Fintype ι] [Fintype κ] {Y : Type*}
    [TopologicalSpace Y] {V : ι → X → ℂ} {W : κ → Y → ℂ} (e : Y ≃ₜ X) (hV : IsLogBasis V)
    (hW : IsLogBasis W) : Fintype.card ι = Fintype.card κ :=
  (hV.comp_homeomorph e).card_eq hW

end Functions

end ContinuousLog
