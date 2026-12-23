import Canon.ChordDiagram.MultiplicativeWeight
import Canon.Lemmas.ChordDiagram.OrderFunctionalValue
import Canon.Lemmas.ChordDiagram.WeightBialgebraStructure
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# Tests for multiplicative weight systems

A framed weight system is multiplicative when it takes the value `1` on the diagram without
chords and sends the product of two chord diagrams to the product of their values. The tests
check the notion against the page of Chmutov, Duzhin and Mostovoy.

* Examples: for each `c` the weight system with the value `c ^ n` on the diagrams with `n`
  chords, and the unit `I₀` of the bialgebra of framed weight systems.
* Failures: the zero functional, which satisfies the product rule, and the weight system `I₀ + I₁`,
  which takes the value `1` on the diagram without chords.
* A multiplicative weight system is the same as a homomorphism of algebras from the algebra of
  chord diagrams to the ground ring; over a field the value `1` on the diagram without chords
  may be replaced by the condition that the weight system is not zero.
* The second description of the source: in the bialgebra `W^fr` of framed weight systems the
  multiplicative elements are the group-like elements, and the unit `I₀` is the only one. The
  weight system `c ^ n` with `c ≠ 0` is not in `W^fr`: it lies in the completion.
* No one-term relation is asked: the value on the diagram with one chord is arbitrary, and the
  value on two parallel chords is its square.
-/

namespace ChordDiagram
namespace MultiplicativeWeightSanity

open FramedWeightSystem
open scoped TensorProduct

/-! ### Examples -/

/-- Example. For each `c` there is a multiplicative weight system whose value on every chord
diagram with `n` chords is `c ^ n`. -/
theorem exists_isMultiplicative_apply_of_eq_pow (R : Type*) [CommRing R] (c : R) :
    ∃ w : Module.Dual R (Space R 1), IsMultiplicative w ∧
      ∀ D : OnCircles 1, w (Space.of R D) = c ^ D.order :=
  ⟨Space.orderFunctional R fun n => c ^ n,
    ⟨by rw [← Space.one_eq_of, Space.orderFunctional_one, pow_zero], fun D₁ D₂ => by
      rw [Space.orderFunctional_of_mul_of, Space.orderFunctional_of, Space.orderFunctional_of,
        pow_add]⟩,
    fun D => Space.orderFunctional_of R _ D⟩

/-- Example. Over the real numbers there is a multiplicative weight system with the value `2 ^ n`
on every chord diagram with `n` chords. -/
theorem exists_isMultiplicative_real_two_pow :
    ∃ w : Module.Dual ℝ (Space ℝ 1), IsMultiplicative w ∧
      ∀ D : OnCircles 1, w (Space.of ℝ D) = 2 ^ D.order :=
  exists_isMultiplicative_apply_of_eq_pow ℝ 2

/-- Example. The unit `I₀` of the bialgebra of framed weight systems, with the value `1` on the
diagram without chords and `0` on every other diagram, is multiplicative. -/
theorem isMultiplicative_weightUnit (K : Type*) [Field K] :
    IsMultiplicative (weightUnit K).1 :=
  ⟨(Space.one_eq_of (R := K)) ▸ Space.unitCounit_snd_one K,
    fun _ _ => Space.unitCounit_snd_mul K _ _⟩

/-! ### Failures -/

/-- Failure. The zero functional satisfies the product rule, but it is not multiplicative: its
value on the diagram without chords is not `1`. -/
theorem not_isMultiplicative_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsMultiplicative (0 : Module.Dual R (Space R 1)) := fun h =>
  zero_ne_one (α := R) (by simpa using h.1)

/-- Failure. Over the real numbers the zero functional is not multiplicative. -/
theorem not_isMultiplicative_zero_real :
    ¬ IsMultiplicative (0 : Module.Dual ℝ (Space ℝ 1)) :=
  not_isMultiplicative_zero ℝ

/-- Failure. The weight system `I₀ + I₁`, with the value `1` on the diagrams with at most one
chord and `0` on the others, takes the value `1` on the diagram without chords, but it is not
multiplicative: the product of the diagram with one chord with itself has two chords. -/
theorem not_isMultiplicative_of_apply_of_eq_ite (R : Type*) [CommRing R] [Nontrivial R]
    (w : Module.Dual R (Space R 1))
    (hw : ∀ D : OnCircles 1, w (Space.of R D) = if D.order ≤ 1 then 1 else 0) :
    ¬ IsMultiplicative w := fun h => by
  have h1 : (OnCircles.mk ![[0, 0]] (by decide) : OnCircles 1).order = 1 := by decide
  obtain ⟨F, hF, hord⟩ := Space.exists_of_mul_of R (OnCircles.mk ![[0, 0]] (by decide))
    (OnCircles.mk ![[0, 0]] (by decide))
  have h2 := h.2 (OnCircles.mk ![[0, 0]] (by decide)) (OnCircles.mk ![[0, 0]] (by decide))
  rw [hF, hw, hw, hord, h1] at h2
  norm_num at h2

/-! ### Homomorphisms of algebras -/

/-- Property. A multiplicative weight system sends the product of any two elements of the
algebra of chord diagrams, not only of two diagrams, to the product of the values. -/
theorem apply_mul {R : Type*} [CommRing R] {w : Module.Dual R (Space R 1)}
    (h : IsMultiplicative w) (a b : Space R 1) : w (a * b) = w a * w b := by
  have key : (LinearMap.mul R (Space R 1)).compr₂ w = (LinearMap.mul R R).compl₁₂ w w :=
    Space.hom_ext₂ fun D E => h.2 D E
  exact LinearMap.congr_fun₂ key a b

/-- Property. A multiplicative weight system sends a power to the power of the value. -/
theorem apply_pow {R : Type*} [CommRing R] {w : Module.Dual R (Space R 1)}
    (h : IsMultiplicative w) (a : Space R 1) (n : ℕ) : w (a ^ n) = w a ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Space.one_eq_of]
    exact h.1
  | succ n ih => rw [pow_succ, pow_succ, apply_mul h, ih]

/-- Property. The multiplicative weight systems are the homomorphisms of algebras from the
algebra of chord diagrams to the ground ring. -/
theorem isMultiplicative_iff_exists_algHom {R : Type*} [CommRing R]
    (w : Module.Dual R (Space R 1)) :
    IsMultiplicative w ↔ ∃ f : Space R 1 →ₐ[R] R, f.toLinearMap = w := by
  constructor
  · intro h
    exact ⟨AlgHom.ofLinearMap w ((Space.one_eq_of (R := R)) ▸ h.1) (apply_mul h), rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨(Space.one_eq_of (R := R)) ▸ map_one f, fun D₁ D₂ => map_mul f _ _⟩

/-- Property. The departure from the source: over a field, a weight system that satisfies the
product rule takes the value `1` on the diagram without chords exactly when it is not zero. -/
theorem isMultiplicative_iff_ne_zero {K : Type*} [Field K] (w : Module.Dual K (Space K 1)) :
    IsMultiplicative w ↔ w ≠ 0 ∧ ∀ D₁ D₂ : OnCircles 1,
      w (Space.of K D₁ * Space.of K D₂) = w (Space.of K D₁) * w (Space.of K D₂) := by
  constructor
  · intro h
    refine ⟨fun h0 => zero_ne_one (α := K) ?_, h.2⟩
    rw [← h.1, h0, LinearMap.zero_apply]
  · rintro ⟨h0, h⟩
    refine ⟨?_, h⟩
    by_contra h1
    refine h0 (Space.hom_ext fun D => ?_)
    have h2 := h (OnCircles.mk (fun _ => []) isCode_empty) D
    rw [← Space.one_eq_of, one_mul] at h2
    rw [LinearMap.zero_apply]
    by_contra h3
    refine h1 ?_
    rw [Space.one_eq_of] at h2
    exact mul_right_cancel₀ h3 (h2.symm.trans (one_mul _).symm)

/-! ### Group-like elements -/

/-- Property. The second description of the source: an element `w` of the bialgebra `W^fr` of
framed weight systems is multiplicative exactly when its coproduct is `w ⊗ w` and its counit is
`1`. -/
theorem isMultiplicative_iff_weightCoproduct {K : Type*} [Field K] (w : gradedWeightSystems K) :
    IsMultiplicative w.1 ↔ weightCoproduct K w = w ⊗ₜ[K] w ∧ weightCounit K w = 1 := by
  constructor
  · intro h
    refine ⟨weightCoproduct_eq fun x y => ?_, ?_⟩
    · rw [weightTensor_tmul]
      exact (apply_mul h x y).symm
    · rw [weightCounit_apply, Space.one_eq_of]
      exact h.1
  · rintro ⟨h2, h1⟩
    refine ⟨?_, fun D₁ D₂ => ?_⟩
    · rw [← Space.one_eq_of]
      exact h1
    · have h3 := weightTensor_weightCoproduct w (Space.of K D₁) (Space.of K D₂)
      rw [h2, weightTensor_tmul] at h3
      exact h3.symm

/-- Property. The same in the terms of Mathlib: the multiplicative elements of the bialgebra
`W^fr` of framed weight systems are its group-like elements. -/
theorem isMultiplicative_iff_isGroupLikeElem {K : Type*} [Field K] (w : gradedWeightSystems K) :
    IsMultiplicative w.1 ↔ IsGroupLikeElem K w :=
  (isMultiplicative_iff_weightCoproduct w).trans
    ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.comul_eq_tmul_self, h.counit_eq_one⟩⟩

/-- Property. The unit `I₀` is the only multiplicative element of the bialgebra `W^fr` of framed
weight systems: a multiplicative weight system that vanishes on the diagrams with many chords
vanishes on every diagram with a chord. -/
theorem isMultiplicative_iff_eq_weightUnit {K : Type*} [Field K] (w : gradedWeightSystems K) :
    IsMultiplicative w.1 ↔ w = weightUnit K := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := mem_gradedWeightSystems_iff.mp w.2
    have h1 : w.1 1 = 1 := (Space.one_eq_of (R := K)) ▸ h.1
    refine Subtype.ext (Space.eq_unitCounit_snd K h1 fun D hD => ?_)
    have hmem : Space.of K D ^ (N + 1) ∈ Space.degree K 1 ((N + 1) • D.order) :=
      SetLike.pow_mem_graded (N + 1) (Space.of_mem_degree K D)
    have hle : N ≤ (N + 1) • D.order := by
      rw [smul_eq_mul]
      exact le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hD))
    have h0 := hN _ hle _ hmem
    rw [apply_pow h] at h0
    exact (pow_eq_zero_iff (Nat.succ_ne_zero N)).mp h0
  · rintro rfl
    exact isMultiplicative_weightUnit K

/-- Property. Over a field there are multiplicative weight systems outside the space `W^fr` of
framed weight systems, the graded dual: the weight system with the value `c ^ n` on the diagrams
with `n` chords is multiplicative for each `c`, and it lies in `W^fr` only for `c = 0`. For the
other `c` it is an element of the completion. -/
theorem exists_isMultiplicative_apply_of_eq_pow_mem_iff {K : Type*} [Field K] (c : K) :
    ∃ w : Module.Dual K (Space K 1), IsMultiplicative w ∧
      (∀ D : OnCircles 1, w (Space.of K D) = c ^ D.order) ∧
      (w ∈ gradedWeightSystems K ↔ c = 0) := by
  obtain ⟨w, hw, hval⟩ := exists_isMultiplicative_apply_of_eq_pow K c
  refine ⟨w, hw, hval, ?_, ?_⟩
  · intro h
    obtain ⟨N, hN⟩ := mem_gradedWeightSystems_iff.mp h
    obtain ⟨D, hD⟩ := OnCircles.exists_order_eq N
    have h0 := hN N le_rfl (Space.of K D) (hD ▸ Space.of_mem_degree K D)
    rw [hval] at h0
    by_contra hc
    exact pow_ne_zero _ hc h0
  · rintro rfl
    exact mem_gradedWeightSystems_iff.mpr ⟨1, fun n hn x hx =>
      Space.eq_zero_of_mem_degree (fun D hD => by rw [hval, hD, zero_pow (by omega)]) hx⟩

/-! ### No one-term relation -/

/-- Property. No one-term relation is asked of a multiplicative weight system: its value on the
diagram with one chord may be any element of the ground ring. -/
theorem exists_isMultiplicative_apply_theta (R : Type*) [CommRing R] (c : R) :
    ∃ w : Module.Dual R (Space R 1), IsMultiplicative w ∧
      w (Space.of R (OnCircles.mk ![[0, 0]] (by decide))) = c := by
  obtain ⟨w, hw, hval⟩ := exists_isMultiplicative_apply_of_eq_pow R c
  have h1 : (OnCircles.mk ![[0, 0]] (by decide) : OnCircles 1).order = 1 := by decide
  exact ⟨w, hw, by rw [hval, h1, pow_one]⟩

/-- Value. The value of a multiplicative weight system on the diagram with two parallel chords,
the product of the diagram with one chord with itself, is the square of its value on the diagram
with one chord. -/
theorem apply_parallel_chords {R : Type*} [CommRing R] {w : Module.Dual R (Space R 1)}
    (h : IsMultiplicative w) :
    w (Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide))) =
      w (Space.of R (OnCircles.mk ![[0, 0]] (by decide))) ^ 2 := by
  have h1 : Space.of R (OnCircles.mk ![[0, 0]] (by decide)) *
      Space.of R (OnCircles.mk ![[0, 0]] (by decide)) =
        Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) := by
    rw [Space.mul_eq_connectedSum, Space.connectedSum_of_mk_eq_of]
    exact congrArg (Space.of R) (by decide)
  rw [← h1, h.2, sq]

end MultiplicativeWeightSanity
end ChordDiagram
