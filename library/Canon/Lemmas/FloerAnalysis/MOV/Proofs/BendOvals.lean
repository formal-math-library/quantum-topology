/-
The two ovals on the level of a bend are the boundaries of its two discs and cross once.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendModelLevel
import Canon.Bridge.Proofs.Heegaard.Stable.Joined
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The ovals of a bend

The two ovals removed from the level of a bend are the boundary circles of the discs
`BirthModel.ovalDisc 1 1` and `BirthModel.ovalDisc (-1) 2`, which lie in the two closed sides.
They meet only in the origin and leave it in the directions of two different coordinates.

## Main results

* `FloerAnalysis.BendLevel.ovals_eq`, `FloerAnalysis.BendLevel.inter_ovalLoop`;
* `FloerAnalysis.BendLevel.exists_hasDerivAt_ovalLoop`: the directions at the origin.
-/

noncomputable section

open Real Set Filter Canon Canon.BirthModel
open scoped ContDiff Topology Manifold

namespace FloerAnalysis.BendLevel

attribute [local instance] finrank_real_complex_fact'

/-- The boundary circle of the disc of an oval. -/
def ovalLoop (σ : ℝ) (i : Fin 3) (u : Circle) : Space := ovalDisc σ i u

variable {σ : ℝ} {i : Fin 3}

/-- On the closed disc the squashing does nothing. -/
theorem squash_eq_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) : squash z = z :=
  squash_eq_self (by nlinarith [norm_nonneg z])

/-- The disc of the sign `σ` lies on the side of that sign, with its boundary on the level. -/
theorem mul_height_ovalDisc_nonpos (h : i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    σ * height 1 (-1) 0 (ovalDisc σ i z) ≤ 0 ∧
      (‖z‖ = 1 → height 1 (-1) 0 (ovalDisc σ i z) = 0) := by
  have hσ : σ ^ 2 = 1 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hW : 0 < ovalWidth z.re :=
    ovalWidth_pos (by have := Complex.abs_re_le_norm z; linarith)
  rw [height_ovalDisc hσ (h.imp (fun ⟨a, b⟩ => ⟨a, b.symm⟩) fun ⟨a, b⟩ => ⟨a, b.symm⟩),
    squash_eq_of_norm_le hz, ← mul_assoc, ← mul_assoc, ← pow_two, hσ, one_mul]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos hW.le (by nlinarith [norm_nonneg z]),
    fun h1 => by simp [h1]⟩

/-- The loops are smooth. -/
theorem contMDiff_ovalLoop (σ : ℝ) (i : Fin 3) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (ovalLoop σ i) :=
  (contDiff_ovalDisc σ i).contMDiff.comp contMDiff_coe_sphere

/-- The loops are injective. -/
theorem injective_ovalLoop (hσ : σ ^ 2 = 1) (hi : i ≠ 0) : Function.Injective (ovalLoop σ i) :=
  fun u v h => Subtype.ext (injOn_ovalDisc hσ hi
    (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le)
    (mem_closedBall_zero_iff.2 (Circle.norm_coe v).le) h)

/-- A point of the level in the plane of an oval, with the first coordinate between its ends,
is on that oval. -/
theorem mem_range_ovalLoop (h : i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) {p : Space}
    (hp : height 1 (-1) 0 p = 0) (hj : ∀ j, j ≠ 0 → j ≠ i → p j = 0)
    (hu : σ * p 0 ∈ Icc 0 √3) : p ∈ range (ovalLoop σ i) := by
  have hσ : σ ^ 2 = 1 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hi : i ≠ 0 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hr : 0 < √3 := by positivity
  obtain ⟨hc, he⟩ : cutoff p = 1 ∧ p i ^ 2 = σ * p 0 - (σ * p 0) ^ 3 / 3 := by
    have hc := cutoff_mem_Icc p
    rw [height, coeff] at hp
    obtain ⟨hp', hn⟩ : p i ^ 2 = -(σ * ((p 0 ^ 3 / 3) + (1 - 2 * cutoff p) * p 0)) ∧
        ‖p‖ ^ 2 = p 0 ^ 2 + p i ^ 2 := by
      rw [norm_sq_eq, planeSq]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hj 2 (by decide) (by decide)] at hp ⊢
        constructor <;> linarith
      · rw [hj 1 (by decide) (by decide)] at hp ⊢
        constructor <;> linarith
    have hu2 : σ * p 0 ≤ 2 := hu.2.trans (by nlinarith)
    have hb : p i ^ 2 ≤ 2 := by
      rw [hp', mul_add, ← mul_assoc σ, mul_comm σ (1 - 2 * cutoff p), mul_assoc]
      have h1 := mul_le_mul_of_nonneg_right hc.2 hu.1
      rcases sq_eq_one_iff.1 hσ with rfl | rfl <;>
        nlinarith [hu.1, pow_nonneg hu.1 3, h1, hu2]
    have hsq : p 0 ^ 2 ≤ 4 := by
      rw [show p 0 ^ 2 = (σ * p 0) ^ 2 by rw [mul_pow, hσ, one_mul]]
      nlinarith [hu.1]
    have h1 : cutoff p = 1 := cutoff_eq_one (by linarith)
    refine ⟨h1, ?_⟩
    rw [hp', h1]
    rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> ring
  set x := 2 * (σ * p 0) / √3 - 1 with hx
  have hxu : σ * p 0 = √3 / 2 * (1 + x) := by rw [hx]; field_simp; ring
  have hx1 : |x| ≤ 1 := by
    rw [hxu] at hu
    obtain ⟨a, b⟩ := hu
    rw [abs_le]
    constructor <;> nlinarith
  have hW : 0 < ovalWidth x := ovalWidth_pos (hx1.trans one_le_two)
  have hy : p i ^ 2 = ovalWidth x * (1 - x ^ 2) := by
    rw [he, hxu, ovalWidth]
    linear_combination (-(1 + x) ^ 3 / 24 * √3) * h3
  set z : ℂ := ⟨x, p i / √(ovalWidth x)⟩
  have hz : ‖z‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, ← pow_two, div_pow, sq_sqrt hW.le, hy]
    field_simp
    ring
  refine ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, ?_⟩
  refine PiLp.ext fun j => ?_
  show ovalDisc σ i z j = p j
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [ovalDisc_apply_zero hi, squash_eq_of_norm_le hz.le]
    linear_combination (-σ) * hxu + p 0 * hσ
  rcases eq_or_ne j i with rfl | hji
  · rw [ovalDisc_apply_self hi, squash_eq_of_norm_le hz.le]
    exact div_mul_cancel₀ _ (sqrt_pos.2 hW).ne'
  · rw [ovalDisc_apply_of_ne hj0 hji, hj j hj0 hji]

/-- The first coordinate of a loop runs between the ends of its oval. -/
theorem ovalLoop_spec (h : i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) (u : Circle) :
    height 1 (-1) 0 (ovalLoop σ i u) = 0 ∧ σ * ovalLoop σ i u 0 ∈ Icc 0 √3 ∧
      ∀ j, j ≠ 0 → j ≠ i → ovalLoop σ i u j = 0 := by
  have hσ : σ ^ 2 = 1 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hi : i ≠ 0 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hn : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
  refine ⟨(mul_height_ovalDisc_nonpos h hn.le).2 hn, ?_,
    fun j h0 hji => ovalDisc_apply_of_ne h0 hji⟩
  have hre := abs_le.1 ((Complex.abs_re_le_norm (u : ℂ)).trans hn.le)
  rw [ovalLoop, ovalDisc_apply_zero hi, squash_eq_of_norm_le hn.le, ← mul_assoc, ← mul_assoc,
    ← pow_two, hσ, one_mul]
  constructor <;> nlinarith [sqrt_nonneg 3]

/-- The ovals are the two loops. -/
theorem ovals_eq : range (ovalLoop 1 1) ∪ range (ovalLoop (-1) 2) = ovals := by
  refine Subset.antisymm (union_subset ?_ ?_) ?_
  · rintro _ ⟨u, rfl⟩
    obtain ⟨h, hu, hj⟩ := ovalLoop_spec (Or.inl ⟨rfl, rfl⟩) u
    exact ⟨h, .inl ⟨hj 2 (by decide) (by decide), by simpa using hu.1, by simpa using hu.2⟩⟩
  · rintro _ ⟨u, rfl⟩
    obtain ⟨h, hu, hj⟩ := ovalLoop_spec (Or.inr ⟨rfl, rfl⟩) u
    exact ⟨h, .inr ⟨hj 1 (by decide) (by decide), by linarith [hu.2], by linarith [hu.1]⟩⟩
  · rintro p ⟨hp, ⟨h2, h0, h1⟩ | ⟨h1', h0, h1⟩⟩
    · refine .inl (mem_range_ovalLoop (.inl ⟨rfl, rfl⟩) hp (fun j => ?_) ⟨by simpa, by simpa⟩)
      fin_cases j <;> simp [h2]
    · refine .inr (mem_range_ovalLoop (.inr ⟨rfl, rfl⟩) hp (fun j => ?_)
        ⟨by linarith, by linarith⟩)
      fin_cases j <;> simp [h1']

/-- Both loops pass through the origin at `-1`. -/
theorem ovalLoop_neg_one (σ : ℝ) (i : Fin 3) : ovalLoop σ i (-1) = 0 := by
  have h : squash (-1 : ℂ) = -1 := squash_eq_of_norm_le (by simp)
  simp [ovalLoop, ovalDisc, h]

/-- The loops meet only in the origin. -/
theorem inter_ovalLoop : range (ovalLoop 1 1) ∩ range (ovalLoop (-1) 2) = {0} := by
  refine Subset.antisymm ?_
    (singleton_subset_iff.2 ⟨⟨-1, ovalLoop_neg_one _ _⟩, -1, ovalLoop_neg_one _ _⟩)
  rintro p ⟨⟨u, rfl⟩, v, hv⟩
  obtain ⟨-, hu, hju⟩ := ovalLoop_spec (Or.inl ⟨rfl, rfl⟩) u
  obtain ⟨-, hv', hjv⟩ := ovalLoop_spec (Or.inr ⟨rfl, rfl⟩) v
  rw [hv] at hv' hjv
  refine PiLp.ext fun j => ?_
  show ovalLoop 1 1 u j = 0
  fin_cases j
  · show ovalLoop 1 1 u 0 = 0
    linarith [hu.1, hv'.1]
  · exact hjv 1 (by decide) (by decide)
  · exact hju 2 (by decide) (by decide)

/-- At the origin a loop moves in the direction of its coordinate `i` alone. -/
theorem exists_hasDerivAt_ovalLoop (h : i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) :
    ∃ D : Space, HasDerivAt (fun θ => ovalLoop σ i (-1 * Circle.exp θ)) D 0 ∧ D i ≠ 0 ∧
      ∀ j, j ≠ i → D j = 0 := by
  have hσ : σ ^ 2 = 1 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hi : i ≠ 0 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hc : HasDerivAt (fun θ : ℝ => -Complex.exp (θ * Complex.I)) (-Complex.I) 0 :=
    (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp.neg).congr_deriv (by simp)
  have hpt : ∀ θ : ℝ, ((-1 * Circle.exp θ : Circle) : ℂ) = -Complex.exp (θ * Complex.I) :=
    fun θ => by simp
  set L := fderiv ℝ (ovalDisc σ i) (-1)
  have hL : HasFDerivAt (ovalDisc σ i) L (-Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
    simpa using ((contDiff_ovalDisc σ i).differentiable (by simp) (-1 : ℂ)).hasFDerivAt
  have hD : HasDerivAt (fun θ => ovalLoop σ i (-1 * Circle.exp θ)) (L (-Complex.I)) 0 :=
    (hL.comp_hasDerivAt 0 hc).congr_of_eventuallyEq
      (Eventually.of_forall fun θ => by simp only [ovalLoop, Function.comp_apply, hpt])
  have hco : ∀ j, HasDerivAt (fun θ => ovalLoop σ i (-1 * Circle.exp θ) j)
      (L (-Complex.I) j) 0 := fun j =>
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hD
  have hne : L (-Complex.I) ≠ 0 := fun h0 => by
    have := fderiv_ovalDisc_injective hσ hi (by simp : ‖(-1 : ℂ)‖ ≤ 1)
      (h0.trans (map_zero L).symm)
    simp at this
  have h0 : L (-Complex.I) 0 = 0 := by
    refine (hco 0).unique ?_
    have e : (fun θ => ovalLoop σ i (-1 * Circle.exp θ) 0) =
        fun θ => σ * (√3 / 2) * (1 - cos θ) := funext fun θ => by
      rw [ovalLoop, ovalDisc_apply_zero hi, hpt, squash_eq_of_norm_le (by simp)]
      simp [sub_eq_add_neg, Complex.exp_ofReal_mul_I_re]
    rw [e]
    exact (((hasDerivAt_cos 0).const_sub 1).const_mul _).congr_deriv (by simp)
  have hj : ∀ j, j ≠ i → L (-Complex.I) j = 0 := fun j hji => by
    rcases eq_or_ne j 0 with rfl | hj0
    · exact h0
    refine (hco j).unique ?_
    simp only [ovalLoop, ovalDisc_apply_of_ne hj0 hji]
    exact hasDerivAt_const _ _
  refine ⟨_, hD, fun hii => hne (PiLp.ext fun j => ?_), hj⟩
  rcases eq_or_ne j i with rfl | hji
  exacts [hii, hj j hji]

end FloerAnalysis.BendLevel

end
