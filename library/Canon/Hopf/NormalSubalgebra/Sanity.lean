import Canon.Hopf.NormalSubalgebra
import Canon.Lemmas.Hopf.Adjoint
import Canon.Lemmas.Hopf.Sweedler
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for normal subalgebras

* The whole algebra and the scalars are normal; in a commutative Hopf algebra every subalgebra is.
* In a group algebra the algebra of a subgroup is normal exactly when the subgroup is normal; so
  the algebra of a transposition in the algebra of `S₃` is not.
* A group element acts from the right by `h ↦ g⁻¹ h g`.
* In Sweedler's algebra, which is not cocommutative, the span of `1`, `x`, `g x` is normal; over
  `ℤ/9` there are a subalgebra stable under the left action alone and one stable under the right
  action alone, neither of them normal.
-/

namespace Hopf.NormalSubalgebraSanity

open HopfAlgebra

section General

variable {R A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]

/-- Every element acts on `1` from the right through the counit. -/
theorem adjointRight_one (x : A) :
    adjointRight R x 1 = algebraMap R A (Coalgebra.counit x) := by
  rw [← mul_antipode_rTensor_comul_apply]
  simp [adjointRight, LinearMap.rTensor]

/-- The whole algebra and the scalars are normal. -/
theorem isNormalSubalgebra_top_bot :
    IsNormalSubalgebra (⊤ : Subalgebra R A) ∧ IsNormalSubalgebra (⊥ : Subalgebra R A) := by
  refine ⟨fun x y _ => ⟨Algebra.mem_top, Algebra.mem_top⟩, fun x y hy => ?_⟩
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hy
  rw [Algebra.algebraMap_eq_smul_one]
  refine ⟨?_, ?_⟩
  · rw [map_smul, adjoint_one_right]
    exact Subalgebra.smul_mem _ (Subalgebra.algebraMap_mem _ _) c
  · have h : adjointRight R x (c • (1 : A)) = c • adjointRight R x 1 := by
      have hm : LinearMap.mulRight R (c • (1 : A)) = c • LinearMap.mulRight R 1 := by
        ext a; simp
      simp only [adjointRight, hm, LinearMap.smul_comp, TensorProduct.map_smul_left,
        LinearMap.smul_apply, map_smul]
    rw [h, adjointRight_one]
    exact Subalgebra.smul_mem _ (Subalgebra.algebraMap_mem _ _) c

end General

section GroupAlgebra

variable {G : Type*} [Group G]

/-- A group element acts from the left by `h ↦ g h g⁻¹` and from the right by `h ↦ g⁻¹ h g`. -/
theorem adjointRight_single (g : G) (y : MonoidAlgebra ℚ G) :
    adjointRight ℚ (MonoidAlgebra.single g (1 : ℚ)) y =
      MonoidAlgebra.single g⁻¹ (1 : ℚ) * y * MonoidAlgebra.single g (1 : ℚ) := by
  simp [adjointRight]

/-- The algebra of a subgroup inside the group algebra. -/
noncomputable abbrev subgroupAlgebra (N : Subgroup G) : Subalgebra ℚ (MonoidAlgebra ℚ G) :=
  Algebra.adjoin ℚ (MonoidAlgebra.of ℚ G '' (N : Set G))

/-- A group element lies in the algebra of a subgroup exactly when it is in the subgroup. -/
theorem of_mem_subgroupAlgebra_iff (N : Subgroup G) (g : G) :
    MonoidAlgebra.of ℚ G g ∈ subgroupAlgebra N ↔ g ∈ N := by
  refine ⟨fun h => ?_, fun h => Algebra.subset_adjoin ⟨g, h, rfl⟩⟩
  have hle : Subalgebra.toSubmodule (subgroupAlgebra N) ≤
      Submodule.span ℚ (MonoidAlgebra.of ℚ G '' (N : Set G)) := by
    rw [Algebra.adjoin_eq_span]
    refine Submodule.span_mono ?_
    intro z hz
    induction hz using Submonoid.closure_induction with
    | mem z hz => exact hz
    | one => exact ⟨1, N.one_mem, map_one _⟩
    | mul a b _ _ ha hb =>
      obtain ⟨a, ha, rfl⟩ := ha
      obtain ⟨b, hb, rfl⟩ := hb
      exact ⟨a * b, N.mul_mem ha hb, map_mul _ _ _⟩
  by_contra hg
  exact (MonoidAlgebra.basis G ℚ).linearIndependent.notMem_span_image hg (by
    have hb : ⇑(MonoidAlgebra.of ℚ G) = ⇑(MonoidAlgebra.basis G ℚ) := funext fun a => by
      rw [MonoidAlgebra.basis_apply]; rfl
    rw [← hb]
    exact hle h)

/-- The algebra of a subgroup is normal exactly when the subgroup is normal. -/
theorem isNormalSubalgebra_subgroupAlgebra_iff (N : Subgroup G) :
    IsNormalSubalgebra (subgroupAlgebra N) ↔ N.Normal := by
  refine ⟨fun h => ⟨fun n hn g => ?_⟩, fun hN x y hy => ?_⟩
  · have h1 := (h (MonoidAlgebra.of ℚ G g) _ ((of_mem_subgroupAlgebra_iff N n).mpr hn)).1
    rw [adjoint_of_of] at h1
    exact (of_mem_subgroupAlgebra_iff N _).mp h1
  · have key : ∀ g : G, ∀ y ∈ subgroupAlgebra N,
        MonoidAlgebra.of ℚ G g * y * MonoidAlgebra.of ℚ G g⁻¹ ∈ subgroupAlgebra N := by
      intro g y hy
      induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨n, hn, rfl⟩ := hy
        rw [← map_mul, ← map_mul]
        exact (of_mem_subgroupAlgebra_iff N _).mpr (hN.conj_mem n hn g)
      | algebraMap c =>
        rw [← Algebra.commutes, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
        exact Subalgebra.algebraMap_mem _ c
      | add a b _ _ ha hb =>
        rw [mul_add, add_mul]
        exact add_mem ha hb
      | mul a b _ _ ha hb =>
        have : MonoidAlgebra.of ℚ G g * (a * b) * MonoidAlgebra.of ℚ G g⁻¹ =
            (MonoidAlgebra.of ℚ G g * a * MonoidAlgebra.of ℚ G g⁻¹) *
              (MonoidAlgebra.of ℚ G g * b * MonoidAlgebra.of ℚ G g⁻¹) := by
          simp only [mul_assoc]
          rw [← mul_assoc (MonoidAlgebra.of ℚ G g⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]
        rw [this]
        exact mul_mem ha hb
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      refine ⟨?_, ?_⟩
      · have h1 := key g y hy
        rw [adjoint_of_isGroupLikeElem (MonoidAlgebra.isGroupLikeElem_of g)]
        simpa using h1
      · rw [MonoidAlgebra.of_apply, adjointRight_single]
        simpa using key g⁻¹ y hy
    | add a b ha hb =>
      refine ⟨?_, ?_⟩
      · rw [map_add, LinearMap.add_apply]
        exact add_mem ha.1 hb.1
      · simp only [adjointRight, map_add]
        exact add_mem ha.2 hb.2
    | smul c a ha =>
      refine ⟨?_, ?_⟩
      · rw [map_smul, LinearMap.smul_apply]
        exact Subalgebra.smul_mem _ ha.1 c
      · simp only [adjointRight, map_smul]
        exact Subalgebra.smul_mem _ ha.2 c

/-- The algebra of a transposition is not normal in the algebra of `S₃`. -/
theorem not_isNormalSubalgebra_transposition :
    ¬IsNormalSubalgebra (subgroupAlgebra
      (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))) := by
  rw [isNormalSubalgebra_subgroupAlgebra_iff]
  intro h
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
    (h.conj_mem _ (Subgroup.mem_zpowers _) (Equiv.swap (1 : Fin 3) 2))
  rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩
  all_goals
    simp [zpow_add, zpow_mul, zpow_ofNat, pow_two, Equiv.swap_mul_self] at hm
    exact absurd hm (by decide)

end GroupAlgebra

/-- In `ℚ[ℤ/3]` a group element acts on `1` from the right as the identity. -/
theorem adjointRight_zmod3 :
    adjointRight ℚ (MonoidAlgebra.of ℚ (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1)) 1 =
      1 := by
  rw [MonoidAlgebra.of_apply, adjointRight_single]
  simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]

/-- In `ℚ[S₃]` a three-cycle `g` sends a transposition `h` from the right to `g⁻¹ h g`. -/
theorem adjointRight_perm :
    adjointRight ℚ (MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) (Equiv.swap 0 1 * Equiv.swap 1 2))
        (MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)) =
      MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) (Equiv.swap 0 2) := by
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, adjointRight_single,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.of_apply,
    one_mul, one_mul]
  congr 1
  decide

/-- All of `ℚ[S₃]` is normal, although it is not commutative. -/
theorem isNormalSubalgebra_top_perm :
    IsNormalSubalgebra (⊤ : Subalgebra ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) :=
  isNormalSubalgebra_top_bot.1

section Sweedler

open Sweedler

variable {R : Type*} [CommRing R]

/-- The left adjoint action of Sweedler's algebra, in coordinates. -/
theorem adjoint_sweedler (a y : Sweedler R) :
    adjoint R a y = a.coeffOne • y + a.coeffG • (g * y * g) +
      a.coeffX • (x * y * g + y * gx) + a.coeffGX • (gx * y - g * y * x) := by
  rw [adjoint_apply, comul_apply]
  simp [antipode_apply, Sweedler.ext_iff]
  ring_nf

/-- The right adjoint action of Sweedler's algebra, in coordinates. -/
theorem adjointRight_sweedler (a y : Sweedler R) :
    adjointRight R a y = a.coeffOne • y + a.coeffG • (g * y * g) +
      a.coeffX • (gx * y * g + y * x) + a.coeffGX • (g * y * gx - x * y) := by
  rw [adjointRight, comul_apply]
  simp [antipode_apply, Sweedler.ext_iff]
  ring_nf

/-- The span of `1`, `x` and `g x`, a normal subalgebra of Sweedler's algebra. -/
def gFree : Subalgebra ℚ (Sweedler ℚ) where
  carrier := {y | y.coeffG = 0}
  mul_mem' {y z} hy hz := by simp_all
  one_mem' := by simp
  add_mem' {y z} hy hz := by simp_all
  zero_mem' := by simp
  algebraMap_mem' c := by simp [Algebra.algebraMap_eq_smul_one]

/-- The span of `1`, `x` and `g x` is normal in Sweedler's algebra. -/
theorem isNormalSubalgebra_gFree : IsNormalSubalgebra gFree := fun a y hy => by
  have hy : y.coeffG = 0 := hy
  refine ⟨?_, ?_⟩
  · show (adjoint ℚ a y).coeffG = 0
    simp [adjoint_sweedler, hy]
  · show (adjointRight ℚ a y).coeffG = 0
    simp [adjointRight_sweedler, hy]

/-- The span of `1`, `3 g` and `3 x` in Sweedler's algebra over `ℤ/9`. -/
def leftSpan : Subalgebra (ZMod 9) (Sweedler (ZMod 9)) where
  carrier := {y | 3 * y.coeffG = 0 ∧ 3 * y.coeffX = 0 ∧ y.coeffGX = 0}
  mul_mem' {y z} hy hz := by
    obtain ⟨y₁, y₂, y₃, y₄⟩ := y
    obtain ⟨z₁, z₂, z₃, z₄⟩ := z
    obtain ⟨hy₂, hy₃, rfl⟩ := hy
    obtain ⟨hz₂, hz₃, rfl⟩ := hz
    simp only [Set.mem_ofPred_eq] at *
    refine ⟨?_, ?_, ?_⟩
    · simp only [mul_coeffG]; linear_combination y₁ * hz₂ + z₁ * hy₂
    · simp only [mul_coeffX]; linear_combination y₁ * hz₃ + z₁ * hy₃
    · have key : ∀ p q r t : ZMod 9,
          3 * p = 0 → 3 * q = 0 → 3 * r = 0 → 3 * t = 0 → p * t - q * r = 0 := by decide
      simpa using key y₂ y₃ z₂ z₃ hy₂ hy₃ hz₂ hz₃
  one_mem' := by simp
  add_mem' {y z} hy hz := by
    refine ⟨?_, ?_, ?_⟩ <;> simp_all [mul_add]
  zero_mem' := by simp
  algebraMap_mem' c := by simp [Algebra.algebraMap_eq_smul_one]

/-- The span of `1`, `3 g` and `3 (g x)` in Sweedler's algebra over `ℤ/9`. -/
def rightSpan : Subalgebra (ZMod 9) (Sweedler (ZMod 9)) where
  carrier := {y | 3 * y.coeffG = 0 ∧ 3 * y.coeffGX = 0 ∧ y.coeffX = 0}
  mul_mem' {y z} hy hz := by
    obtain ⟨y₁, y₂, y₃, y₄⟩ := y
    obtain ⟨z₁, z₂, z₃, z₄⟩ := z
    obtain ⟨hy₂, hy₄, rfl⟩ := hy
    obtain ⟨hz₂, hz₄, rfl⟩ := hz
    simp only [Set.mem_ofPred_eq] at *
    refine ⟨?_, ?_, ?_⟩
    · simp only [mul_coeffG]; linear_combination y₁ * hz₂ + z₁ * hy₂
    · simp only [mul_coeffGX]; linear_combination y₁ * hz₄ + z₁ * hy₄
    · have key : ∀ p q r t : ZMod 9,
          3 * p = 0 → 3 * q = 0 → 3 * r = 0 → 3 * t = 0 → p * t - q * r = 0 := by decide
      simpa using key y₂ y₄ z₂ z₄ hy₂ hy₄ hz₂ hz₄
  one_mem' := by simp
  add_mem' {y z} hy hz := by
    refine ⟨?_, ?_, ?_⟩ <;> simp_all [mul_add]
  zero_mem' := by simp
  algebraMap_mem' c := by simp [Algebra.algebraMap_eq_smul_one]

/-- Stability under the left action does not give normality: `3 g` goes to `6 (g x)`. -/
theorem exists_leftStable_not_normal :
    ∃ K : Subalgebra (ZMod 9) (Sweedler (ZMod 9)),
      (∀ a, ∀ y ∈ K, adjoint (ZMod 9) a y ∈ K) ∧ ¬IsNormalSubalgebra K := by
  refine ⟨leftSpan, fun a y hy => ?_, fun h => ?_⟩
  · obtain ⟨h₂, h₃, h₄⟩ := hy
    refine ⟨?_, ?_, ?_⟩ <;> simp [adjoint_sweedler, h₄]
    · linear_combination (a.coeffOne + a.coeffG) * h₂
    · linear_combination (a.coeffOne - a.coeffG) * h₃ + (2 * a.coeffX - 2 * a.coeffGX) * h₂
  · obtain ⟨-, -, h₄⟩ := (h x ⟨0, 3, 0, 0⟩ ⟨by decide, by decide, rfl⟩).2
    simp [adjointRight_sweedler] at h₄
    exact absurd h₄ (by decide)

/-- Stability under the right action does not give normality: `3 g` goes to `6 x`. -/
theorem exists_rightStable_not_normal :
    ∃ K : Subalgebra (ZMod 9) (Sweedler (ZMod 9)),
      (∀ a, ∀ y ∈ K, adjointRight (ZMod 9) a y ∈ K) ∧ ¬IsNormalSubalgebra K := by
  refine ⟨rightSpan, fun a y hy => ?_, fun h => ?_⟩
  · obtain ⟨h₂, h₄, h₃⟩ := hy
    refine ⟨?_, ?_, ?_⟩ <;> simp [adjointRight_sweedler, h₃]
    · linear_combination (a.coeffOne + a.coeffG) * h₂
    · linear_combination (a.coeffOne - a.coeffG) * h₄ + (2 * a.coeffX + 2 * a.coeffGX) * h₂
  · obtain ⟨-, -, h₃⟩ := (h x ⟨0, 3, 0, 0⟩ ⟨by decide, by decide, rfl⟩).1
    simp [adjoint_sweedler] at h₃
    exact absurd h₃ (by decide)

end Sweedler

end Hopf.NormalSubalgebraSanity
