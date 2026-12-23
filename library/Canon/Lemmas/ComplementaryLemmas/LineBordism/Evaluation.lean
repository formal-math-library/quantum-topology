/-
Evaluations of directed lines.
-/
import Canon.Lemmas.ComplementaryLemmas.CylinderHeight
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Cylinder
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Growth

/-!
# Cylinders over directed lines with both ends incoming

This file considers the cylinder over an object of the bordism category of directed lines, with
both ends incoming.
-/

open Set Function Topology Manifold Module Bordism
open scoped ContDiff HnManifold Bundle

noncomputable section

namespace ComplementaryLemmas.LineBordism

variable {G : Type} [Group G] [TopologicalSpace G] [Subsingleton G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ}

section Lift

attribute [local instance] HnObject.t2Space HnObject.nonempty finite_time

variable {Y : HnObject.{0} ρ} {W : HnManifold.{0} (𝓡∂ 1) ρ} {q : W.carrier → Y.time ⁻¹' {0}}
  {τ : W.carrier → ℝ}

/-- Along a cylinder over the points of an object the height grows in the chosen direction exactly
over the positive points, if this is so at the bottom. -/
theorem sign_eq_one_iff_growth [CompactSpace W.carrier] (hq : Continuous q)
    (hτ : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ τ) (hd : ∀ x, mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) τ x ≠ 0)
    (hi : Injective fun x ↦ (q x, τ x)) (hr : range (fun x ↦ (q x, τ x)) = univ ×ˢ Icc 0 1)
    (h0 : ∀ x, τ x = 0 → (sign Y (q x) = 1 ↔ 0 < WithLp.ofLp (direction W x) 0)) (x : W.carrier) :
    sign Y (q x) = 1 ↔ 0 < growth W τ x := by
  have he : IsClosedEmbedding fun x ↦ (q x, τ x) :=
    (hq.prodMk hτ.continuous).isClosedEmbedding hi
  obtain ⟨x₀, hx₀⟩ := hr.ge (show (q x, (0 : ℝ)) ∈ _ from ⟨trivial, left_mem_Icc.2 zero_le_one⟩)
  obtain ⟨h1, h2⟩ := Prod.mk.inj hx₀
  have hA : IsPreconnected {z | q z = q x} := by
    rw [← he.isInducing.isPreconnected_image]
    convert (isPreconnected_singleton (x := q x)).prod (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
      using 1
    ext ⟨y, t⟩
    constructor
    · rintro ⟨z, hz, h⟩
      have := hr.le ⟨z, h⟩
      exact ⟨(Prod.mk.inj h).1.symm.trans hz, this.2⟩
    · rintro ⟨hy, ht⟩
      obtain ⟨z, hz⟩ := hr.ge (show (y, t) ∈ _ from ⟨trivial, ht⟩)
      exact ⟨z, (Prod.mk.inj hz).1.trans hy, hz⟩
  rw [← growth_pos_iff W hτ hd hA h1 (rfl : q x = q x), ← h1, h0 x₀ h2]
  refine (growth_pos_iff_of_forall_le hτ (fun y ↦ ?_) (hd _)).symm
  rw [h2]
  exact (hr.le ⟨y, rfl⟩).2.1

/-- The cylinder over the points of an object projects to every directed line in which time passes
in the sense that their signs prescribe. -/
theorem isCylinderLift_of_sign (hq : Continuous q) (hτ : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ τ)
    (hd : ∀ x, mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) τ x ≠ 0) (hs : ∀ x, sign Y (q x) = 1 ↔ 0 < growth W τ x)
    {Z : HnManifold.{0} (𝓡 1) ρ} {t : Z.carrier → ℝ} (ht : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ t)
    {g : Y.time ⁻¹' {0} → Z.carrier} {ε : Y.time ⁻¹' {0} → ℝ}
    (h0 : ∀ y, ε y * growth Z t (g y) ≠ 0)
    (h : ∀ y, sign Y y = 1 ↔ 0 < ε y * growth Z t (g y)) :
    W.IsCylinderLift Z t (fun x ↦ ε (q x) * τ x) (fun x ↦ g (q x))
      fun p ↦ lift Z (g (q (W.hnStructure.bundle.proj p))) := by
  have hc : ∀ x, ∀ᶠ z in 𝓝 x, q z = q x := fun x ↦
    hq.continuousAt.eventually ((isOpen_discrete {q x}).mem_nhds rfl)
  have he : ∀ x, (fun z ↦ ε (q z) * τ z) =ᶠ[𝓝 x] fun z ↦ ε (q x) * τ z := fun x ↦
    (hc x).mono fun z hz ↦ congrArg (ε · * τ z) hz
  refine isCylinderLift ht (fun x ↦ ?_) (fun x ↦ ?_) fun x ↦ ?_
  · exact (contMDiffAt_const.mul (hτ x)).congr_of_eventuallyEq (he x)
  · exact contMDiffAt_const.congr_of_eventuallyEq ((hc x).mono fun z hz ↦ congrArg g hz)
  · have h1 : growth W (fun z ↦ ε (q z) * τ z) x = ε (q x) * growth W τ x := by
      have h2 := (((hτ x).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul (ε (q x))).mfderiv
      exact congrArg (fun D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦ D (direction W x))
        ((he x).mfderiv_eq.trans h2)
    rw [h1, mul_assoc, mul_left_comm]
    rcases (growth_ne_zero W (hd x)).lt_or_gt with h2 | h2
    · have h3 := fun h4 ↦ h2.not_gt ((hs x).1 ((h (q x)).2 h4))
      exact mul_pos_of_neg_of_neg h2 (lt_of_le_of_ne (not_lt.1 h3) (h0 _))
    · exact mul_pos h2 ((h _).1 ((hs x).2 h2))

/-- The signs of the dual of an object are the opposite ones. -/
theorem sign_dual_eq_one_iff (Y : HnObject.{0} ρ) (y : Y.time ⁻¹' {0}) :
    sign Y.dual y = 1 ↔ sign Y y ≠ 1 :=
  (sign_eq_one_iff (Y := Y.dual) (y := y)).trans
    ((pointsForward_dual_iff Y y (direction Y.germ y)).trans (not_congr sign_eq_one_iff.symm))

/-- A point is positive when time passes along the chosen vector in the sense of the arrow. -/
theorem sign_eq_one_iff_positive (Y : HnObject.{0} ρ) (y : Y.time ⁻¹' {0}) :
    sign Y y = 1 ↔ 0 < Y.arrow.positive y * growth Y.germ Y.time y := by
  rw [sign_eq_one_iff]
  change (Y.arrow.orientation y = ArrowsOfTime.standard ↔ 0 < growth Y.germ Y.time y) ↔ _
  rw [← positive_eq_one_iff]
  have h := timeRate_direction_ne_zero Y y
  rcases mul_self_eq_one_iff.1 (positive_mul_self Y.arrow y) with h1 | h1 <;> rw [h1]
  · simp
  · have h2 : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [h2, false_iff, neg_one_mul, neg_pos, not_lt]
    exact ⟨fun h3 ↦ lt_of_le_of_ne h3 h, le_of_lt⟩

theorem positive_mul_growth_ne_zero (Y : HnObject.{0} ρ) (y : Y.time ⁻¹' {0}) :
    Y.arrow.positive y * growth Y.germ Y.time y ≠ 0 :=
  mul_ne_zero (left_ne_zero_of_mul_eq_one (positive_mul_self Y.arrow y))
    (timeRate_direction_ne_zero Y y)

end Lift

section Evaluation

attribute [local instance] HnObject.t2Space HnObject.nonempty finite_time

/-- The points of `Y.dual` and of `Y` are the upper and the lower ends of the cylinder over `Y`. -/
def evaluationEnds (Y : HnObject.{0} ρ) :
    (points ![Y.dual, Y]).carrier ⊕ (points (Fin.elim0 : Fin 0 → HnObject.{0} ρ)).carrier ≃
      Y.time ⁻¹' {0} ⊕ Y.time ⁻¹' {0} where
  toFun := Sum.elim (fun y ↦ match y with
    | ⟨0, y⟩ => .inr y
    | ⟨1, y⟩ => .inl y) fun y ↦ y.1.elim0
  invFun := Sum.elim (fun y ↦ .inl ⟨1, y⟩) fun y ↦ .inl ⟨0, y⟩
  left_inv := by
    rintro (⟨a, y⟩ | y)
    · fin_cases a <;> rfl
    · exact y.1.elim0
  right_inv := by rintro (y | y) <;> rfl

end Evaluation

end ComplementaryLemmas.LineBordism
