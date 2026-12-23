/-
Bordered operators of a symmetric family at a zero with a phase symmetry.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.LocallyConvex.Basic

/-!
# Bordered operators

For an operator `A` from a domain `D` into a Hilbert space `H`, included by `j`, a vector `v`
(the direction of the symmetry), a vector `b` (the derivative in the parameter) and a real
number `l`, the bordered operator sends `(w, c, s)` to
`(A w + c v + s b, ⟪v, j w⟫, ⟪b, j w⟫ + l s)`.  It is symmetric when `A` is.  At a regular point
at most one `l` makes it singular, and a sign which is locally constant in `l` and changes at
that value orients the kernel of the first two rows.

## Main definitions and results

* `SymmetricFamilyCount.bordered j A v b l`: the bordered operator.
* `SymmetricFamilyCount.exists_bordered_bijective`: some `l` gives a bijection.
* `SymmetricFamilyCount.orientation_pos_iff`: the orientation does not depend on `l`.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace SymmetricFamilyCount

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

private theorem mul_pos_congr {p a a' s : ℝ} (h : 0 < a' / a) :
    0 < p * (a * s) ↔ 0 < p * (a' * s) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp at h
  · rw [show p * (a' * s) = a' / a * (p * (a * s)) by field_simp,
      mul_pos_iff_of_pos_left h]

/-- The bordered operator `(w, c, s) ↦ (A w + c v + s b, ⟪v, j w⟫, ⟪b, j w⟫ + l s)`. -/
noncomputable def bordered (j A : D →L[ℝ] H) (v b : H) (l : ℝ) :
    D × ℝ × ℝ →L[ℝ] H × ℝ × ℝ :=
  (A ∘L .fst ℝ D (ℝ × ℝ) + ContinuousLinearMap.smulRight
      (.fst ℝ ℝ ℝ ∘L .snd ℝ D (ℝ × ℝ)) v
    + ContinuousLinearMap.smulRight (.snd ℝ ℝ ℝ ∘L .snd ℝ D (ℝ × ℝ)) b).prod
  (((innerSL ℝ v ∘L j) ∘L .fst ℝ D (ℝ × ℝ)).prod
    ((innerSL ℝ b ∘L j) ∘L .fst ℝ D (ℝ × ℝ) + l • (.snd ℝ ℝ ℝ ∘L .snd ℝ D (ℝ × ℝ))))

variable {j A : D →L[ℝ] H} {v b : H}

@[simp]
theorem bordered_apply (l : ℝ) (p : D × ℝ × ℝ) :
    bordered j A v b l p =
      (A p.1 + p.2.1 • v + p.2.2 • b, ⟪v, j p.1⟫, ⟪b, j p.1⟫ + l * p.2.2) := by
  simp [bordered]

/-- Regularity: the first two rows of the bordered operator are onto. -/
def IsRegular (j A : D →L[ℝ] H) (v b : H) : Prop :=
  ∀ y : H, ∀ r : ℝ, ∃ p : D × ℝ × ℝ, A p.1 + p.2.1 • v + p.2.2 • b = y ∧ ⟪v, j p.1⟫ = r

section

variable (hj : Function.Injective j) (hA : ∀ a a', ⟪A a, j a'⟫ = ⟪j a, A a'⟫)
  (hreg : IsRegular j A v b)

include hA in
/-- A vector killed by the first two rows, paired with one killed by the same rows and without
component along `b`, gives the product of the two border entries. -/
theorem mul_inner_eq_zero {w w₀ : D} {c c₀ s : ℝ} (h₁ : A w + c • v + s • b = 0)
    (h₂ : ⟪v, j w⟫ = 0) (h₀ : A w₀ + c₀ • v = 0) (h₀' : ⟪v, j w₀⟫ = 0) :
    s * ⟪b, j w₀⟫ = 0 := by
  have e1 := congrArg (fun y => ⟪y, j w₀⟫) h₁
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left, h₀', mul_zero, add_zero] at e1
  have e2 := congrArg (fun y => ⟪j w, y⟫) h₀
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at e2
  rw [← hA, real_inner_comm v (j w), h₂, mul_zero, add_zero] at e2
  rw [e2, zero_add] at e1
  exact e1

include hj hA hreg in
/-- At a regular point a vector killed by the first two rows and without component along `b` is
seen by `b`. -/
theorem inner_ne_zero {w₀ : D} {c₀ : ℝ} (h₀ : A w₀ + c₀ • v = 0) (h₀' : ⟪v, j w₀⟫ = 0)
    (hne : (w₀, c₀) ≠ 0) : ⟪b, j w₀⟫ ≠ 0 := by
  intro hb
  obtain ⟨⟨w, c, s⟩, h1, h2⟩ := hreg (j w₀) c₀
  simp only at h1 h2
  have e2 : ⟪A w, j w₀⟫ + c₀ * c₀ = 0 := by
    have h := congrArg (fun y => ⟪j w, y⟫) h₀
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at h
    rw [← hA, real_inner_comm v (j w), h2] at h
    exact h
  have e1 : ⟪j w₀, j w₀⟫ + c₀ * c₀ = 0 := by
    have h := congrArg (fun y => ⟪y, j w₀⟫) h1
    simp only [inner_add_left, real_inner_smul_left, h₀', hb, mul_zero, add_zero] at h
    linarith
  have hc : c₀ = 0 := by nlinarith [real_inner_self_nonneg (x := j w₀)]
  have hw : j w₀ = 0 := by
    rw [hc, mul_zero, add_zero] at e1
    exact inner_self_eq_zero.1 e1
  exact hne (Prod.ext (hj (hw.trans (map_zero j).symm)) hc)

include hj hA hreg in
/-- A regular bordered operator is singular for one value of the corner at most, and then it has
a null vector with non-zero component along `b`. -/
theorem eq_of_not_injective {l l' : ℝ} (hl : ¬ Function.Injective (bordered j A v b l))
    (hl' : ¬ Function.Injective (bordered j A v b l')) : l = l' := by
  have key : ∀ l, ¬ Function.Injective (bordered j A v b l) → ∃ (w : D) (c s : ℝ),
      A w + c • v + s • b = 0 ∧ ⟪v, j w⟫ = 0 ∧ ⟪b, j w⟫ + l * s = 0 ∧ s ≠ 0 := by
    intro l hl
    rw [injective_iff_map_eq_zero] at hl
    push Not at hl
    obtain ⟨⟨w, c, s⟩, hp, hne⟩ := hl
    simp only [bordered_apply, Prod.mk_eq_zero] at hp
    refine ⟨w, c, s, hp.1, hp.2.1, hp.2.2, fun hs => ?_⟩
    subst hs
    simp only [zero_smul, add_zero, mul_zero] at hp
    exact inner_ne_zero hj hA hreg hp.1 hp.2.1 (fun h => hne (by simp_all)) hp.2.2
  obtain ⟨w, c, s, h1, h2, h3, hs⟩ := key l hl
  obtain ⟨w', c', s', h1', h2', h3', hs'⟩ := key l' hl'
  -- the combination without component along `b` vanishes
  set W := s' • w - s • w'
  have e0 : A W + (s' * c - s * c') • v = 0 := by
    have := congrArg₂ (fun y y' => s' • y - s • y') h1 h1'
    simp only [smul_zero, sub_zero, smul_add, smul_smul] at this
    rw [← this]
    simp only [W, map_sub, map_smul, sub_smul, mul_comm s' s]
    abel
  have e0' : ⟪v, j W⟫ = 0 := by
    simp [W, inner_sub_right, real_inner_smul_right, h2, h2']
  by_cases hW : (W, s' * c - s * c') = 0
  · have h : ⟪b, j W⟫ = 0 := by simp [(Prod.mk_eq_zero.1 hW).1]
    simp only [W, map_sub, map_smul, inner_sub_right, real_inner_smul_right] at h
    have : (l - l') * (s * s') = 0 := by linear_combination (-1 : ℝ) * h + s' * h3 - s * h3'
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact absurd h' (mul_ne_zero hs hs')
  · exact absurd (mul_inner_eq_zero hA h1 h2 e0 e0')
      (mul_ne_zero hs (inner_ne_zero hj hA hreg e0 e0' hW))

include hj hA hreg in
/-- At a regular point some corner value gives a bijective bordered operator, if injective
bordered operators are bijective. -/
theorem exists_bordered_bijective (hfred : ∀ l, Function.Injective (bordered j A v b l) →
    Function.Bijective (bordered j A v b l)) : ∃ l, Function.Bijective (bordered j A v b l) := by
  by_contra h
  push Not at h
  exact zero_ne_one (eq_of_not_injective hj hA hreg (fun hi => h 0 (hfred 0 hi))
    (fun hi => h 1 (hfred 1 hi)))

/-- For a bijective bordered operator the last row is non-zero on the null vectors of the first
two. -/
theorem ne_zero_of_bijective {l : ℝ} (hl : Function.Bijective (bordered j A v b l)) {w : D}
    {c s : ℝ} (h₁ : A w + c • v + s • b = 0) (h₂ : ⟪v, j w⟫ = 0) (hne : (w, c, s) ≠ 0) :
    ⟪b, j w⟫ + l * s ≠ 0 := fun h =>
  hne (hl.1 (by rw [map_zero, bordered_apply]; simp [h₁, h₂, h]))

variable {P : ℝ → ℤ}
  (hfred : ∀ l, Function.Injective (bordered j A v b l) → Function.Bijective (bordered j A v b l))
  (hP : ∀ l, Function.Bijective (bordered j A v b l) → P l = 1 ∨ P l = -1)
  (hloc : ∀ l, Function.Bijective (bordered j A v b l) → ∀ᶠ l' in 𝓝 l, P l' = P l)
  (hflip : ∀ l l₀ l', l < l₀ → l₀ < l' → ¬ Function.Bijective (bordered j A v b l₀) →
    Function.Bijective (bordered j A v b l) → Function.Bijective (bordered j A v b l') →
    P l = -P l')

include hloc in
/-- On an interval of bijective corner values the sign is constant. -/
theorem sign_eq_of_forall_bijective {I : Set ℝ} (hI : IsPreconnected I)
    (hb : ∀ x ∈ I, Function.Bijective (bordered j A v b x)) {x y : ℝ} (hx : x ∈ I)
    (hy : y ∈ I) : P x = P y := by
  refine hI.constant (fun z hz => ?_) hx hy
  refine ContinuousAt.continuousWithinAt ?_
  exact (continuousAt_const (y := P z)).congr ((hloc z (hb z hz)).mono fun w hw => hw.symm)

include hj hA hreg hfred hloc in
/-- If `l₀` is singular the sign is constant on each side of it. -/
theorem sign_eq_of_singular {l₀ x y : ℝ} (h₀ : ¬ Function.Bijective (bordered j A v b l₀))
    (hxy : (x < l₀ ∧ y < l₀) ∨ (l₀ < x ∧ l₀ < y)) : P x = P y := by
  have hbij : ∀ z, z ≠ l₀ → Function.Bijective (bordered j A v b z) := fun z hz =>
    hfred z (by_contra fun hi => hz
      (eq_of_not_injective hj hA hreg hi fun hi' => h₀ (hfred l₀ hi')))
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact sign_eq_of_forall_bijective hloc isPreconnected_Iio (fun z hz => hbij z hz.ne) hx hy
  · exact sign_eq_of_forall_bijective hloc isPreconnected_Ioi (fun z hz => hbij z hz.ne') hx hy

include hj hA hreg hfred hloc hflip in
/-- **The orientation does not depend on the corner.**  For a vector killed by the first two
rows, the sign times the last row is positive for one bijective corner value if it is for
another. -/
theorem orientation_pos_iff {l l' : ℝ} (hl : Function.Bijective (bordered j A v b l))
    (hl' : Function.Bijective (bordered j A v b l')) {w : D} {c s : ℝ}
    (h₁ : A w + c • v + s • b = 0) (h₂ : ⟪v, j w⟫ = 0) :
    0 < (P l : ℝ) * (⟪b, j w⟫ + l * s) ↔ 0 < (P l' : ℝ) * (⟪b, j w⟫ + l' * s) := by
  by_cases hne : (w, c, s) = 0
  · simp only [Prod.mk_eq_zero] at hne
    simp [hne.1, hne.2.2]
  rcases eq_or_ne s 0 with rfl | hs
  · have hinj : ∀ x, Function.Bijective (bordered j A v b x) := fun x => by
      refine hfred x (by_contra fun hi => ?_)
      rw [injective_iff_map_eq_zero] at hi
      push Not at hi
      obtain ⟨⟨w', c', s'⟩, hp, hne'⟩ := hi
      simp only [bordered_apply, Prod.mk_eq_zero] at hp
      simp only [zero_smul, add_zero] at h₁
      rcases mul_eq_zero.1 (mul_inner_eq_zero hA hp.1 hp.2.1 h₁ h₂) with h | h
      · subst h
        simp only [zero_smul, add_zero, mul_zero] at hp
        exact inner_ne_zero hj hA hreg hp.1 hp.2.1 (fun h => hne' (by simp_all)) hp.2.2
      · exact inner_ne_zero hj hA hreg h₁ h₂ (fun h' => hne (by simp_all)) h
    rw [sign_eq_of_forall_bijective hloc isPreconnected_univ (fun x _ => hinj x) (mem_univ l)
      (mem_univ l')]
    simp
  · set l₀ := -⟪b, j w⟫ / s with hl₀
    have h₀ : ¬ Function.Bijective (bordered j A v b l₀) := fun hb =>
      ne_zero_of_bijective hb h₁ h₂ hne (by rw [hl₀]; field_simp; ring)
    have hm : ∀ x, ⟪b, j w⟫ + x * s = (x - l₀) * s := fun x => by
      rw [hl₀]; field_simp; ring
    have hne₀ : ∀ x, Function.Bijective (bordered j A v b x) → x ≠ l₀ := fun x hx h => h₀ (h ▸ hx)
    rw [hm, hm]
    rcases lt_or_gt_of_ne (hne₀ l hl) with h | h <;>
      rcases lt_or_gt_of_ne (hne₀ l' hl') with h' | h'
    · rw [sign_eq_of_singular hj hA hreg hfred hloc h₀ (Or.inl ⟨h, h'⟩)]
      exact mul_pos_congr (div_pos_of_neg_of_neg (by linarith) (by linarith))
    · rw [hflip l l₀ l' h h' h₀ hl hl', Int.cast_neg, neg_mul_comm, ← neg_mul]
      exact mul_pos_congr (div_pos (by linarith) (by linarith))
    · rw [hflip l' l₀ l h' h h₀ hl' hl, Int.cast_neg, neg_mul_comm (P l : ℝ), ← neg_mul]
      exact mul_pos_congr (div_pos (by linarith) (by linarith))
    · rw [sign_eq_of_singular hj hA hreg hfred hloc h₀ (Or.inr ⟨h, h'⟩)]
      exact mul_pos_congr (div_pos (by linarith) (by linarith))

end

end SymmetricFamilyCount
