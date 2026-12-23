/-
Smooth rays in a round disc of the plane and the sectors between them.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stars of rays in the plane

A star of rays with apex `c` is given by finitely many continuous angles `θ j ρ`, pairwise distinct
modulo `2π` for `0 ≤ ρ ≤ R`: its `j`-th ray is `ρ ↦ c + ρ (cos (θ j ρ), sin (θ j ρ))`. The
complement of the rays in the disc of radius `R` is cut into sectors; each sector is connected,
its frontier consists of rays and of one connected piece of the circle, and that piece is disjoint
from the rays. No ordering of the rays by their angles is needed: the sector of a point lies
between the nearest lifts of the angles below and above its own.

## Main results

* `DefectTQFT.Net.exists_gap`: the gap of a point off the rays.
* `DefectTQFT.Net.exists_sectorArc`: the circle piece of the sector of a point.
-/

open Set Metric Real Topology Filter

namespace DefectTQFT.Net

noncomputable section

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The unit vector of angle `t`. -/
def dir (t : ℝ) : Plane := !₂[cos t, sin t]

/-- The point of polar coordinates `ρ`, `t` around `c`. -/
def polar (c : Plane) (ρ t : ℝ) : Plane := c + ρ • dir t

@[simp] theorem dir_zero_apply (t : ℝ) : dir t 0 = cos t := rfl

@[simp] theorem dir_one_apply (t : ℝ) : dir t 1 = sin t := rfl

/-- The unit vector of an angle is a unit vector. -/
@[simp] theorem norm_dir (t : ℝ) : ‖dir t‖ = 1 := by
  simp [dir, EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- The unit vector depends continuously on the angle. -/
@[fun_prop]
theorem continuous_dir : Continuous dir := by
  unfold dir
  fun_prop

/-- The polar map is continuous. -/
@[fun_prop]
theorem continuous_polar {α : Type*} [TopologicalSpace α] {f g : α → ℝ} (c : Plane)
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => polar c (f a) (g a) := by
  unfold polar
  fun_prop

/-- The distance of a polar point from the centre. -/
theorem dist_polar (c : Plane) (ρ t : ℝ) : dist (polar c ρ t) c = |ρ| := by
  simp [polar, dist_eq_norm, norm_smul]

/-- At radius zero the polar map is the centre. -/
@[simp] theorem polar_zero (c : Plane) (t : ℝ) : polar c 0 t = c := by simp [polar]

/-- Two angles have one unit vector exactly when they differ by a multiple of `2π`. -/
theorem dir_eq_dir_iff {s t : ℝ} : dir s = dir t ↔ ∃ k : ℤ, t = s + k * (2 * π) := by
  constructor
  · intro h
    have hc : cos s = cos t := congrArg (fun v : Plane => v 0) h
    have hs : sin s = sin t := congrArg (fun v : Plane => v 1) h
    obtain ⟨k, hk⟩ := (cos_eq_one_iff (t - s)).1 (by
      rw [cos_sub, ← hc, ← hs]
      nlinarith [sin_sq_add_cos_sq s])
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    ext i
    fin_cases i <;> simp [dir, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- Every point is polar around `c`, with the distance as radius. -/
theorem exists_polar_eq (c y : Plane) : ∃ t, polar c (dist y c) t = y := by
  rcases eq_or_ne y c with rfl | hy
  · exact ⟨0, by simp⟩
  set z : ℂ := ⟨(y - c) 0, (y - c) 1⟩ with hz
  have hnorm : ‖z‖ = dist y c := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [hz]
  have hz0 : z ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]
    exact dist_ne_zero.2 hy
  have hre : dist y c * cos z.arg = (y - c) 0 := by
    rw [Complex.cos_arg hz0, hnorm, mul_div_cancel₀ _ (dist_ne_zero.2 hy)]
  have him : dist y c * sin z.arg = (y - c) 1 := by
    rw [Complex.sin_arg, hnorm, mul_div_cancel₀ _ (dist_ne_zero.2 hy)]
  simp only [PiLp.sub_apply] at hre him
  refine ⟨z.arg, ?_⟩
  ext i
  fin_cases i
  · simp [polar]
    linarith
  · simp [polar]
    linarith

/-- Near a point other than the centre the angle can be chosen continuously. -/
theorem exists_angle_near {c : Plane} {ρ t : ℝ} (hρ : 0 < ρ) :
    ∃ α : Plane → ℝ, ContinuousAt α (polar c ρ t) ∧ α (polar c ρ t) = t ∧
      ∀ᶠ y in 𝓝 (polar c ρ t), polar c (dist y c) (α y) = y := by
  -- the coordinates of `y - c` in the frame of `dir t`
  set u : Plane → ℂ := fun y =>
    ⟨(y - c) 0 * cos t + (y - c) 1 * sin t, (y - c) 1 * cos t - (y - c) 0 * sin t⟩ with hu
  have hucont : Continuous u := by
    have h : u = fun y => (((y - c) 0 * cos t + (y - c) 1 * sin t : ℝ) : ℂ) +
        (((y - c) 1 * cos t - (y - c) 0 * sin t : ℝ) : ℂ) * Complex.I := by
      funext y
      apply Complex.ext <;> simp [hu, -Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [h]
    fun_prop
  have hu0 : u (polar c ρ t) = (ρ : ℂ) := by
    apply Complex.ext
    · simp [hu, polar]
      linear_combination ρ * sin_sq_add_cos_sq t
    · simp [hu, polar]
      ring
  have hslit : u (polar c ρ t) ∈ Complex.slitPlane := by
    rw [hu0]
    exact Or.inl (by simpa using hρ)
  refine ⟨fun y => t + (u y).arg, continuousAt_const.add
    (ContinuousAt.comp (Complex.continuousAt_arg hslit) hucont.continuousAt), ?_, ?_⟩
  · simp [hu0, Complex.arg_ofReal_of_nonneg hρ.le]
  · have hne : ∀ᶠ y in 𝓝 (polar c ρ t), y ≠ c := by
      refine isOpen_ne.mem_nhds fun h => ?_
      have := dist_polar c ρ t
      rw [h, dist_self, abs_of_pos hρ] at this
      linarith
    filter_upwards [hne] with y hy
    have hnorm : ‖u y‖ = dist y c := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      congr 1
      simp [hu]
      linear_combination ((y 0 - c 0) ^ 2 + (y 1 - c 1) ^ 2) * sin_sq_add_cos_sq t
    have hd : dist y c ≠ 0 := dist_ne_zero.2 hy
    have hz0 : u y ≠ 0 := by rwa [← norm_ne_zero_iff, hnorm]
    have hre : dist y c * cos (u y).arg = (y - c) 0 * cos t + (y - c) 1 * sin t := by
      rw [Complex.cos_arg hz0, hnorm, mul_div_cancel₀ _ hd]
    have him : dist y c * sin (u y).arg = (y - c) 1 * cos t - (y - c) 0 * sin t := by
      rw [Complex.sin_arg, hnorm, mul_div_cancel₀ _ hd]
    simp only [PiLp.sub_apply] at hre him
    ext i
    fin_cases i
    · simp [polar, cos_add]
      linear_combination cos t * hre - sin t * him + (y 0 - c 0) * sin_sq_add_cos_sq t
    · simp [polar, sin_add]
      linear_combination sin t * hre + cos t * him + (y 1 - c 1) * sin_sq_add_cos_sq t

variable {n : ℕ} {θ : Fin n → ℝ → ℝ} {c : Plane} {R : ℝ}

/-- The closed rays of length `R`, with their apex. -/
def rays (c : Plane) (θ : Fin n → ℝ → ℝ) (R : ℝ) : Set Plane :=
  insert c (⋃ j, (fun ρ => polar c ρ (θ j ρ)) '' Icc 0 R)

/-- The angles are distinct modulo `2π` up to the radius `R`. -/
def Separated (θ : Fin n → ℝ → ℝ) (R : ℝ) : Prop :=
  ∀ ρ ∈ Icc 0 R, Function.Injective fun j => dir (θ j ρ)

/-- A smaller radius keeps the angles distinct. -/
theorem Separated.mono (h : Separated θ R) {R' : ℝ} (hR : R' ≤ R) : Separated θ R' :=
  fun ρ hρ => h ρ ⟨hρ.1, hρ.2.trans hR⟩

/-- Distinct rays have angles which never differ by a multiple of `2π`. -/
theorem Separated.lift_ne (h : Separated θ R) {ρ : ℝ} (hρ : ρ ∈ Icc 0 R) {j j' : Fin n}
    {k k' : ℤ} (hne : (j, k) ≠ (j', k')) :
    θ j ρ + k * (2 * π) ≠ θ j' ρ + k' * (2 * π) := by
  intro he
  have hj : j = j' := h ρ hρ (dir_eq_dir_iff.2 ⟨k - k', by push_cast; linarith⟩)
  subst hj
  refine hne (Prod.ext rfl ?_)
  have hpi : (2 * π) ≠ 0 := by positivity
  exact_mod_cast mul_right_cancel₀ hpi (by linarith : (k : ℝ) * (2 * π) = k' * (2 * π))

/-- A point of polar radius `ρ > 0` is on the rays exactly when its angle is a lift of one of
their angles. -/
theorem polar_mem_rays_iff {ρ t : ℝ} (hρ : 0 < ρ) :
    polar c ρ t ∈ rays c θ R ↔ ρ ≤ R ∧ ∃ j, ∃ k : ℤ, t = θ j ρ + k * (2 * π) := by
  simp only [rays, mem_insert_iff, mem_iUnion, mem_image]
  constructor
  · rintro (h | ⟨j, σ, hσ, h⟩)
    · have := dist_polar c ρ t
      rw [h, dist_self, abs_of_pos hρ] at this
      linarith
    · have hd := dist_polar c ρ t
      rw [← h, dist_polar, abs_of_nonneg hσ.1, abs_of_pos hρ] at hd
      subst hd
      have hv : dir (θ j σ) = dir t :=
        smul_right_injective Plane hρ.ne' (add_left_cancel h)
      exact ⟨hσ.2, j, dir_eq_dir_iff.1 hv⟩
  · rintro ⟨hR, j, k, rfl⟩
    refine Or.inr ⟨j, ρ, ⟨hρ.le, hR⟩, ?_⟩
    rw [polar, polar, dir_eq_dir_iff.2 ⟨k, rfl⟩]

/-- The rays are closed. -/
theorem isClosed_rays (hθ : ∀ j, Continuous (θ j)) : IsClosed (rays c θ R) := by
  refine IsClosed.union (isClosed_singleton (x := c)) (isClosed_iUnion_of_finite fun j => ?_)
  exact (isCompact_Icc.image (continuous_polar c continuous_id (hθ j))).isClosed

/-- The rays and the apex form a connected set. -/
theorem isConnected_rays (hθ : ∀ j, Continuous (θ j)) (hR : 0 ≤ R) :
    IsConnected (rays c θ R) := by
  refine ⟨⟨c, mem_insert _ _⟩, isPreconnected_of_forall c fun y hy => ?_⟩
  rcases mem_insert_iff.1 hy with rfl | hy
  · exact ⟨{y}, by simp [rays], rfl, rfl, isPreconnected_singleton⟩
  obtain ⟨j, hy⟩ := mem_iUnion.1 hy
  exact ⟨_, (subset_iUnion (fun j => (fun ρ => polar c ρ (θ j ρ)) '' Icc 0 R) j).trans
      (subset_insert _ _), ⟨0, left_mem_Icc.2 hR, polar_zero c _⟩, hy,
    isPreconnected_Icc.image _ (continuous_polar c continuous_id (hθ j)).continuousOn⟩

/-- **The gap of an angle.** Between the nearest lifts below and above an angle `t` which is no
lift at the radius `ρ₀`, there is no lift at any radius. -/
theorem exists_gap (hθ : ∀ j, Continuous (θ j)) (hsep : Separated θ R) (hn : 0 < n)
    {ρ₀ t : ℝ} (hρ₀ : ρ₀ ∈ Icc 0 R) (hoff : ∀ j, ∀ k : ℤ, t ≠ θ j ρ₀ + k * (2 * π)) :
    ∃ a b : ℝ → ℝ, Continuous a ∧ Continuous b ∧
      (∃ j, ∃ k : ℤ, a = fun ρ => θ j ρ + k * (2 * π)) ∧
      (∃ j, ∃ k : ℤ, b = fun ρ => θ j ρ + k * (2 * π)) ∧
      t ∈ Ioo (a ρ₀) (b ρ₀) ∧
      ∀ ρ ∈ Icc 0 R, a ρ < b ρ ∧
        ∀ j, ∀ k : ℤ, θ j ρ + k * (2 * π) ∉ Ioo (a ρ) (b ρ) := by
  classical
  have hpi : 0 < 2 * π := by positivity
  let K : Fin n → ℤ := fun j => ⌊(t - θ j ρ₀) / (2 * π)⌋
  have hK : ∀ j, θ j ρ₀ + K j * (2 * π) < t ∧ t < θ j ρ₀ + (K j + 1 : ℤ) * (2 * π) := by
    intro j
    have h₁ := Int.floor_le ((t - θ j ρ₀) / (2 * π))
    have h₂ := Int.lt_floor_add_one ((t - θ j ρ₀) / (2 * π))
    rw [le_div_iff₀ hpi] at h₁
    rw [div_lt_iff₀ hpi] at h₂
    refine ⟨lt_of_le_of_ne (by linarith) (hoff j (K j)).symm, ?_⟩
    push_cast
    linarith
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨ja, -, hja⟩ := Finset.exists_max_image Finset.univ
    (fun j => θ j ρ₀ + K j * (2 * π)) hne
  obtain ⟨jb, -, hjb⟩ := Finset.exists_min_image Finset.univ
    (fun j => θ j ρ₀ + (K j + 1 : ℤ) * (2 * π)) hne
  refine ⟨fun ρ => θ ja ρ + K ja * (2 * π), fun ρ => θ jb ρ + (K jb + 1 : ℤ) * (2 * π),
    by fun_prop, by fun_prop, ⟨ja, K ja, rfl⟩, ⟨jb, K jb + 1, rfl⟩,
    ⟨(hK ja).1, (hK jb).2⟩, fun ρ hρ => ?_⟩
  -- two different lifts keep their order
  have key : ∀ (p q : Fin n × ℤ), θ p.1 ρ₀ + p.2 * (2 * π) < θ q.1 ρ₀ + q.2 * (2 * π) →
      θ p.1 ρ + p.2 * (2 * π) < θ q.1 ρ + q.2 * (2 * π) := by
    intro p q hpq
    by_contra hle
    push Not at hle
    obtain ⟨σ, hσ, he⟩ := isPreconnected_Icc.intermediate_value₂ hρ₀ hρ
      (by fun_prop : ContinuousOn (fun σ => θ p.1 σ + p.2 * (2 * π)) (Icc 0 R))
      (by fun_prop : ContinuousOn (fun σ => θ q.1 σ + q.2 * (2 * π)) (Icc 0 R)) hpq.le hle
    refine hsep.lift_ne hσ (fun h => ?_) he
    obtain ⟨h₁, h₂⟩ := Prod.mk.injEq .. ▸ h
    rw [h₁, h₂] at hpq
    exact lt_irrefl _ hpq
  refine ⟨key (ja, K ja) (jb, K jb + 1) ((hK ja).1.trans (hK jb).2), fun j k hk => ?_⟩
  -- a lift strictly inside would have been strictly inside at `ρ₀`
  rcases lt_trichotomy (θ j ρ₀ + k * (2 * π)) t with h | h | h
  · have hkK : k ≤ K j := Int.le_floor.2 (by rw [le_div_iff₀ hpi]; linarith)
    have hle : θ j ρ₀ + k * (2 * π) ≤ θ ja ρ₀ + K ja * (2 * π) := by
      have := hja j (Finset.mem_univ _)
      have : (k : ℝ) * (2 * π) ≤ K j * (2 * π) := by gcongr
      linarith
    rcases hle.lt_or_eq with h' | h'
    · exact (key (j, k) (ja, K ja) h').not_gt hk.1
    · by_cases hp : (j, k) = (ja, K ja)
      · obtain ⟨h₁, h₂⟩ := Prod.mk.injEq .. ▸ hp
        rw [h₁, h₂] at hk
        exact lt_irrefl _ hk.1
      · exact hsep.lift_ne hρ₀ hp h'
  · exact hoff j k h.symm
  · have hkK : K j + 1 ≤ k := by
      by_contra hlt
      push Not at hlt
      have : (k : ℝ) * (2 * π) ≤ K j * (2 * π) := by
        gcongr
        exact_mod_cast Int.lt_add_one_iff.1 hlt
      linarith [(hK j).1]
    have hle : θ jb ρ₀ + (K jb + 1 : ℤ) * (2 * π) ≤ θ j ρ₀ + k * (2 * π) := by
      have := hjb j (Finset.mem_univ _)
      have : ((K j + 1 : ℤ) : ℝ) * (2 * π) ≤ k * (2 * π) := by gcongr
      linarith
    rcases hle.lt_or_eq with h' | h'
    · exact (key (jb, K jb + 1) (j, k) h').not_gt hk.2
    · by_cases hp : (jb, K jb + 1) = (j, k)
      · obtain ⟨h₁, h₂⟩ := Prod.mk.injEq .. ▸ hp
        rw [← h₁, ← h₂] at hk
        exact lt_irrefl _ hk.2
      · exact hsep.lift_ne hρ₀ hp h'

/-- **The sector of a point.** The connected component `S` of a point off the rays in the open
disc has a connected piece `k` of the circle, off the rays and adherent to `S`, such that the
frontier of `S` lies in the rays and `k`; the apex is adherent to `S`. -/
theorem exists_sectorArc (hθ : ∀ j, Continuous (θ j)) (hsep : Separated θ R) (hn : 0 < n)
    {y : Plane} (hy : y ∈ ball c R \ rays c θ R) :
    ∃ k : Set Plane, IsConnected k ∧ k ⊆ sphere c R \ rays c θ R ∧
      k ⊆ closure (connectedComponentIn (ball c R \ rays c θ R) y) ∧
      c ∈ closure (connectedComponentIn (ball c R \ rays c θ R) y) ∧
      frontier (connectedComponentIn (ball c R \ rays c θ R) y) ⊆ rays c θ R ∪ k := by
  set U := ball c R \ rays c θ R with hU
  obtain ⟨t, hyt⟩ := exists_polar_eq c y
  set ρ₀ := dist y c with hρ₀def
  have hρ₀ : 0 < ρ₀ := dist_pos.2 fun h => hy.2 (by rw [h]; exact mem_insert _ _)
  have hρR : ρ₀ < R := hy.1
  have hR : 0 < R := hρ₀.trans hρR
  have hoff : ∀ j, ∀ k : ℤ, t ≠ θ j ρ₀ + k * (2 * π) := fun j k h =>
    hy.2 (hyt ▸ (polar_mem_rays_iff hρ₀).2 ⟨hρR.le, j, k, h⟩)
  obtain ⟨a, b, ha, hb, ⟨ja, ka, hja⟩, ⟨jb, kb, hjb⟩, hta, hab⟩ :=
    exists_gap hθ hsep hn ⟨hρ₀.le, hρR.le⟩ hoff
  set Φ : ℝ × ℝ → Plane := fun p => polar c p.1 ((1 - p.2) * a p.1 + p.2 * b p.1) with hΦ
  have hΦc : Continuous Φ := by
    rw [hΦ]
    fun_prop
  -- the open rectangle avoids the rays
  have hΦoff : ∀ ρ ∈ Ioc 0 R, ∀ s ∈ Ioo (0 : ℝ) 1, Φ (ρ, s) ∉ rays c θ R := by
    intro ρ hρ s hs hmem
    obtain ⟨-, j, k, hk⟩ := (polar_mem_rays_iff hρ.1).1 hmem
    have h := hab ρ ⟨hρ.1.le, hρ.2⟩
    refine h.2 j k ?_
    rw [← hk]
    constructor <;> nlinarith [h.1, hs.1, hs.2]
  set S₀ := Φ '' (Ioo 0 R ×ˢ Ioo 0 1) with hS₀
  have hS₀U : S₀ ⊆ U := by
    rintro _ ⟨⟨ρ, s⟩, ⟨hρ, hs⟩, rfl⟩
    refine ⟨?_, hΦoff ρ ⟨hρ.1, hρ.2.le⟩ s hs⟩
    rw [mem_ball, hΦ, dist_polar, abs_of_pos hρ.1]
    exact hρ.2
  have hyS₀ : y ∈ S₀ := by
    have hlt := (hab ρ₀ ⟨hρ₀.le, hρR.le⟩).1
    have hd : b ρ₀ - a ρ₀ ≠ 0 := by linarith
    refine ⟨(ρ₀, (t - a ρ₀) / (b ρ₀ - a ρ₀)), ⟨⟨hρ₀, hρR⟩, ?_⟩, ?_⟩
    · exact ⟨div_pos (by linarith [hta.1]) (by linarith),
        (div_lt_one (by linarith)).2 (by linarith [hta.2])⟩
    · have : (1 - (t - a ρ₀) / (b ρ₀ - a ρ₀)) * a ρ₀ + (t - a ρ₀) / (b ρ₀ - a ρ₀) * b ρ₀ = t := by
        field_simp
        ring
      simp only [hΦ, this, hyt]
  have hclS₀ : closure S₀ ⊆ Φ '' (Icc 0 R ×ˢ Icc 0 1) :=
    closure_minimal (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      ((isCompact_Icc.prod isCompact_Icc).image hΦc).isClosed
  -- the closed rectangle adds only rays and the outer arc
  have hrect : ∀ ρ ∈ Icc 0 R, ∀ s ∈ Icc (0 : ℝ) 1, Φ (ρ, s) ∉ rays c θ R →
      0 < ρ ∧ s ∈ Ioo (0 : ℝ) 1 := by
    intro ρ hρ s hs hnot
    have hρ0 : 0 < ρ := by
      rcases hρ.1.lt_or_eq with h | h
      · exact h
      · exact absurd (by simp [hΦ, ← h, rays]) hnot
    refine ⟨hρ0, lt_of_le_of_ne hs.1 fun h => hnot ?_, lt_of_le_of_ne hs.2 fun h => hnot ?_⟩
    · exact (polar_mem_rays_iff hρ0).2 ⟨hρ.2, ja, ka, by simp [← h, hja]⟩
    · exact (polar_mem_rays_iff hρ0).2 ⟨hρ.2, jb, kb, by simp [h, hjb]⟩
  -- the open rectangle is open in the plane
  have hS₀open : IsOpen S₀ := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨⟨ρ, s⟩, ⟨hρ, hs⟩, rfl⟩
    have hlt := (hab ρ ⟨hρ.1.le, hρ.2.le⟩).1
    obtain ⟨α, hαc, hα0, hαev⟩ :=
      exists_angle_near (c := c) (t := (1 - s) * a ρ + s * b ρ) hρ.1
    have hdc : ContinuousAt (fun z : Plane => dist z c) (Φ (ρ, s)) := by fun_prop
    have hd0 : dist (Φ (ρ, s)) c = ρ := by rw [hΦ, dist_polar, abs_of_pos hρ.1]
    have h₁ : ∀ᶠ z in 𝓝 (Φ (ρ, s)), dist z c ∈ Ioo 0 R :=
      hdc.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [hd0]; exact hρ))
    have h₂ : ∀ᶠ z in 𝓝 (Φ (ρ, s)), a (dist z c) < α z := by
      refine (ha.continuousAt.comp hdc).eventually_lt hαc ?_
      simp only [hΦ, Function.comp_apply, dist_polar, abs_of_pos hρ.1, hα0]
      nlinarith [hs.1]
    have h₃ : ∀ᶠ z in 𝓝 (Φ (ρ, s)), α z < b (dist z c) := by
      refine hαc.eventually_lt (hb.continuousAt.comp hdc) ?_
      simp only [dist_polar, abs_of_pos hρ.1, hα0]
      nlinarith [hs.2]
    filter_upwards [h₁, h₂, h₃, hαev] with z hz₁ hz₂ hz₃ hz₄
    have hd : b (dist z c) - a (dist z c) ≠ 0 := by linarith
    refine ⟨(dist z c, (α z - a (dist z c)) / (b (dist z c) - a (dist z c))), ⟨hz₁, ?_⟩, ?_⟩
    · exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    · have : (1 - (α z - a (dist z c)) / (b (dist z c) - a (dist z c))) * a (dist z c) +
          (α z - a (dist z c)) / (b (dist z c) - a (dist z c)) * b (dist z c) = α z := by
        field_simp
        ring
      simp only [hΦ, this, hz₄]
  have hS : connectedComponentIn U y = S₀ := by
    refine (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hS₀open
      ⟨y, mem_connectedComponentIn (hS₀U hyS₀), hyS₀⟩ ?_).antisymm
      ((isPreconnected_Ioo.prod isPreconnected_Ioo |>.image Φ hΦc.continuousOn).subset_connectedComponentIn
        hyS₀ hS₀U)
    rintro z ⟨hz, hzU⟩
    have hzU := connectedComponentIn_subset _ _ hzU
    obtain ⟨⟨ρ, s⟩, ⟨hρ, hs⟩, rfl⟩ := hclS₀ hz
    obtain ⟨hρ0, hs'⟩ := hrect ρ hρ s hs hzU.2
    have hlt : ρ < R := by
      have := hzU.1
      rwa [mem_ball, hΦ, dist_polar, abs_of_pos hρ0] at this
    exact ⟨(ρ, s), ⟨⟨hρ0, hlt⟩, hs'⟩, rfl⟩
  have hcl : Φ '' (Icc 0 R ×ˢ Ioo 0 1) ⊆ closure S₀ := by
    refine (image_mono (show Icc 0 R ×ˢ Ioo (0 : ℝ) 1 ⊆ closure (Ioo 0 R ×ˢ Ioo 0 1) from ?_)).trans
      (image_closure_subset_closure_image hΦc)
    rw [closure_prod_eq, closure_Ioo hR.ne]
    exact prod_mono subset_rfl subset_closure
  rw [hS]
  refine ⟨(fun s => Φ (R, s)) '' Ioo 0 1, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isConnected_Ioo zero_lt_one).image _ (by fun_prop)
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨?_, hΦoff R ⟨hR, le_rfl⟩ s hs⟩
    rw [mem_sphere, hΦ, dist_polar, abs_of_pos hR]
  · rintro _ ⟨s, hs, rfl⟩
    exact hcl ⟨(R, s), ⟨right_mem_Icc.2 hR.le, hs⟩, rfl⟩
  · exact hcl ⟨(0, 1 / 2), ⟨left_mem_Icc.2 hR.le, by norm_num⟩, by simp [hΦ]⟩
  · intro z hz
    rw [hS₀open.frontier_eq] at hz
    obtain ⟨⟨ρ, s⟩, ⟨hρ, hs⟩, rfl⟩ := hclS₀ hz.1
    by_cases hr : Φ (ρ, s) ∈ rays c θ R
    · exact Or.inl hr
    obtain ⟨hρ0, hs'⟩ := hrect ρ hρ s hs hr
    rcases hρ.2.lt_or_eq with h | h
    · exact absurd ⟨(ρ, s), ⟨⟨hρ0, h⟩, hs'⟩, rfl⟩ hz.2
    · exact Or.inr ⟨s, hs', show Φ (R, s) = Φ (ρ, s) by rw [show ρ = R from h]⟩

end

end DefectTQFT.Net
