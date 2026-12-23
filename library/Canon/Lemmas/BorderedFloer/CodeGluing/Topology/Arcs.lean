/-
Pushed arcs on a sewn surface.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Topology.Joined
import Canon.Lemmas.BorderedFloer.CodeGluing.Topology.PushedArcs

/-!
# Arcs of a sewn surface

A pushed arc of one surface that ends off the centre is carried to the sewn surface.  Two that
end at the two centres, along rays that meet across the band, are cut near their ends and joined
by a strip in the band, which gives a pushed arc of the sewn surface.

## Main definitions

* `BorderedFloer.CodeGluing.endDir`: the direction of an end.
* `BorderedFloer.CodeGluing.IsCarried`: a chart carried to the sewn surface.

## Main results

* `BorderedFloer.CodeGluing.IsSeam.exists_isPushedArc_left`: an arc of one side.
* `BorderedFloer.CodeGluing.IsSeam.exists_isPushedArc_cross`: an arc across the band.
-/

noncomputable section

open Set Metric Filter Topology ComplexConjugate HeegaardFloer

namespace BorderedFloer.CodeGluing

/-- The direction of the end `k`. -/
def endDir (k : ZMod 4) : Circle :=
  ⟨Complex.I ^ k.val, mem_sphere_zero_iff_norm.2 (by simp)⟩

/-- The value of the direction of an end. -/
theorem coe_endDir (k : ZMod 4) : (endDir k : ℂ) = Complex.I ^ k.val := rfl

/-- The value of the direction of a point of the line. -/
theorem coe_lineDir (x : ℝ) : (lineDir x : ℂ) = (1 + x * Complex.I) / (√(1 + x ^ 2) : ℝ) := by
  rw [← norm_one_add_mul_I]
  rfl

/-- The direction of the point `1`. -/
theorem lineDir_zero : lineDir 0 = 1 := Circle.ext (by simp [coe_lineDir])

/-- A point with positive real part is its norm in a direction of the line. -/
theorem norm_mul_lineDir {w : ℂ} (hw : 0 < w.re) :
    (‖w‖ : ℂ) * (lineDir (w.im / w.re) : ℂ) = w := by
  have hr : (w.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
  have he : (1 + ((w.im / w.re : ℝ) : ℂ) * Complex.I) = w / w.re := by
    rw [eq_div_iff hr]
    apply Complex.ext <;> simp [hw.ne']
  have hn : ‖(1 + ((w.im / w.re : ℝ) : ℂ) * Complex.I)‖ = ‖w‖ / w.re := by
    rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg hw.le]
  have hw0 : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (norm_ne_zero_iff.2 fun h => by simp [h] at hw)
  rw [coe_lineDir, ← norm_one_add_mul_I, hn, he]
  push_cast
  field_simp

/-- A point turned back from an end and forth again. -/
theorem mul_neg_I_pow_mul_endDir (z : ℂ) (k : ZMod 4) :
    z * (-Complex.I) ^ k.val * (endDir k : ℂ) = z := by
  rw [mul_assoc, coe_endDir, ← mul_pow]
  simp

/-- The directions beside an end are those beside the end across the band. -/
theorem turnSide_endDir_mul_lineDir (j : ZMod 4) (v : ℝ) :
    turnSide (endDir j * lineDir v) = endDir (1 - j) * lineDir (-v) := by
  apply Circle.ext
  show Complex.I * conj ((endDir j : ℂ) * (lineDir v : ℂ)) = (endDir (1 - j) : ℂ) * lineDir (-v)
  simp only [coe_endDir, coe_lineDir, map_mul, map_div₀, map_add, map_one, map_pow, Complex.conj_I,
    Complex.conj_ofReal, neg_sq, Complex.ofReal_neg]
  rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
  · rw [show ((1 : ZMod 4) - 0).val = 1 from rfl, show (0 : ZMod 4).val = 0 from rfl]
    ring
  · rw [show ((1 : ZMod 4) - 1).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl]
    linear_combination (-(1 + -(v : ℂ) * Complex.I) / (√(1 + v ^ 2) : ℂ)) * Complex.I_mul_I
  · rw [show ((1 : ZMod 4) - 2).val = 3 from rfl, show (2 : ZMod 4).val = 2 from rfl]
    ring
  · rw [show ((1 : ZMod 4) - 3).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl]
    linear_combination
      (-(Complex.I ^ 2) * (1 + -(v : ℂ) * Complex.I) / (√(1 + v ^ 2) : ℂ)) * Complex.I_mul_I

/-- Beside an end there is no other one. -/
theorem eq_zero_of_endDir_mul_lineDir {j k : ZMod 4} {v : ℝ}
    (h : endDir j * lineDir v = endDir k) : v = 0 := by
  have e : ((endDir j : ℂ)) * (lineDir v : ℂ) = (endDir k : ℂ) := congrArg Subtype.val h
  rw [coe_endDir, coe_lineDir, coe_endDir] at e
  have hn : √(1 + v * v) ≠ 0 := (Real.sqrt_pos.2 (by nlinarith)).ne'
  have hre := congrArg Complex.re e
  have him := congrArg Complex.im e
  rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
    rcases Manifold3.quarter_cases k with rfl | rfl | rfl | rfl <;>
    simp [show (1 : ZMod 4).val = 1 from rfl,
      show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl, pow_succ,
      hn] at hre him <;>
    first
    | exact hre
    | exact him

variable {M₁ M₂ Y : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace Y]

/-- The chart `cc` is the chart `c` shrunk by `ε`, which misses `x₀`, and carried over by `σ`. -/
def IsCarried {S₁ : Set M₁} {S : Set Y} (σ : M₁ → Y) (x₀ : M₁)
    (c : OpenPartialHomeomorph S₁ ℂ) (ε : ℝ) (cc : OpenPartialHomeomorph S ℂ) : Prop :=
  ε ∈ Ioc (0 : ℝ) 1 ∧ ∀ z ∈ ball (0 : ℂ) 1,
    ((c.symm ((ε : ℂ) * z) : S₁) : M₁) ∈ S₁ \ {x₀} ∧
      ((cc.symm z : S) : Y) = σ ((c.symm ((ε : ℂ) * z) : S₁) : M₁)

namespace IsCarried

variable {S₁ : Set M₁} {S : Set Y} {σ : M₁ → Y} {x₀ : M₁} {c : OpenPartialHomeomorph S₁ ℂ}
  {ε : ℝ} {cc : OpenPartialHomeomorph S ℂ}

/-- The centre goes to the centre. -/
theorem centre_eq (h : IsCarried σ x₀ c ε cc) : centre cc = σ (centre c) ∧ centre c ≠ x₀ := by
  obtain ⟨h1, h2⟩ := h.2 0 (mem_ball_self one_pos)
  rw [mul_zero] at h1 h2
  exact ⟨h2, h1.2⟩

/-- A small point of a corner goes into the corner. -/
theorem mem_cornerSet (h : IsCarried σ x₀ c ε cc) {i : ZMod 4} {z : ℂ} (hz : z ∈ sector i)
    (hzε : ‖z‖ < ε) : σ ((c.symm z : S₁) : M₁) ∈ cornerSet cc i := by
  have hε : 0 < ε := h.1.1
  have hm : z / ε ∈ sector i := by
    obtain ⟨-, h2, h3⟩ := hz
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le, div_lt_one hε]
      exact hzε
    all_goals rw [div_mul_eq_mul_div]
    · rw [Complex.div_ofReal_re]
      exact div_pos h2 hε
    · rw [Complex.div_ofReal_im]
      exact div_pos h3 hε
  refine ⟨_, hm, ?_⟩
  show ((cc.symm (z / ε) : S) : Y) = _
  rw [(h.2 _ (Manifold3.sector_subset_ball i hm)).2,
    mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 hε.ne')]

/-- A small point of a ray goes to one. -/
theorem exists_ray (h : IsCarried σ x₀ c ε cc) {k : ZMod 4} {r : ℝ} (hr : 0 < r) (hrε : r < ε) :
    ∃ r' ∈ Ioo (0 : ℝ) 1, σ ((c.symm (r * Complex.I ^ k.val) : S₁) : M₁) =
      ((cc.symm (r' * Complex.I ^ k.val) : S) : Y) := by
  have hε : 0 < ε := h.1.1
  have hr' : r / ε ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hr hε, (div_lt_one hε).2 hrε⟩
  refine ⟨r / ε, hr', ?_⟩
  rw [(h.2 _ (by simpa [abs_of_pos hr, abs_of_pos hε] using hr'.2)).2, ← mul_assoc,
    ← Complex.ofReal_mul, mul_div_cancel₀ r hε.ne']

end IsCarried

namespace IsSeam

variable {S₁ : Set M₁} {c₁ : OpenPartialHomeomorph S₁ ℂ} {S₂ : Set M₂}
  {c₂ : OpenPartialHomeomorph S₂ ℂ} {σ₁ : M₁ → Y} {σ₂ : M₂ → Y} {N : Circle × ℝ → Y}
  (h : IsSeam S₁ c₁ S₂ c₂ σ₁ σ₂ N) {K : Set M₁} {Pts : Set M₁} {K' Pts' : Set Y}

include h

/-- **An arc of one side is carried to the sewn surface.** -/
theorem exists_isPushedArc_left (hKS : K ⊆ S₁) (hK₀ : centre c₁ ∈ K) (hP₀ : centre c₁ ∈ Pts)
    (hK : ∀ x ∈ S₁ \ {centre c₁}, σ₁ x ∈ K' ↔ x ∈ K)
    (hP : ∀ x ∈ S₁ \ {centre c₁}, σ₁ x ∈ Pts' → x ∈ Pts)
    {c c' : OpenPartialHomeomorph S₁ ℂ} (hc : c.target = ball 0 1) (hc' : c'.target = ball 0 1)
    {ε ε' : ℝ} {cc cc' : OpenPartialHomeomorph (sewn c₁ c₂ σ₁ σ₂ N) ℂ}
    (hcc : IsCarried σ₁ (centre c₁) c ε cc) (hcc' : IsCarried σ₁ (centre c₁) c' ε' cc')
    {k k' : ZMod 4} {f : ℝ → ℝ → M₁} (H : IsPushedArc K Pts c k c' k' f) :
    ∃ g, IsPushedArc K' Pts' cc k cc' k' g := by
  obtain ⟨δ, hδ, hs, hr⟩ := H.endsAt.exists_small hc' hKS hcc'.1.1
  obtain ⟨δ', hδ', hs', hr'⟩ := H.endsAt_reverse.exists_small hc hKS hcc.1.1
  obtain ⟨hf, h0, h1, hin, -, -, hpush⟩ := H
  set η := min δ δ'
  have hη : 0 < η := lt_min hδ.1 hδ'.1
  have hηs : ∀ s ∈ Icc (0 : ℝ) 1, η * s ∈ Icc (0 : ℝ) 1 := fun s hs' =>
    ⟨mul_nonneg hη.le hs'.1,
      (mul_le_of_le_one_right hη.le hs'.2).trans ((min_le_left _ _).trans hδ.2)⟩
  -- the square misses the centre
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, f t s ∈ S₁ \ {centre c₁} := by
    intro t ht s hs'
    rcases hs'.1.eq_or_lt with hs0 | hs0
    · obtain rfl : s = 0 := hs0.symm
      rcases ht.1.eq_or_lt with ht0 | ht0
      · obtain rfl : t = 0 := ht0.symm
        rw [h0]
        exact ⟨(c.symm 0).2, hcc.centre_eq.2⟩
      rcases ht.2.eq_or_lt with ht1 | ht1
      · obtain rfl : t = 1 := ht1
        rw [h1]
        exact ⟨(c'.symm 0).2, hcc'.centre_eq.2⟩
      exact ⟨hKS (hin t ⟨ht0, ht1⟩).1, fun e => (hin t ⟨ht0, ht1⟩).2 (e ▸ hP₀)⟩
    · obtain ⟨hS, hK'⟩ := (hpush s ⟨hs0, hs'.2⟩).2.2 t ht
      exact ⟨hS, fun e => hK' (e ▸ hK₀)⟩
  refine ⟨fun t s => σ₁ (f t (η * s)), ?_, ?_, ?_, fun t ht => ?_, ?_, ?_, fun s hs1 => ?_⟩
  · exact h.continuousOn_left.comp (hf.comp (f := fun p : ℝ × ℝ => (p.1, η * p.2)) (by fun_prop)
      fun p hp => ⟨hp.1, hηs p.2 hp.2⟩) fun p hp => hmem p.1 hp.1 _ (hηs p.2 hp.2)
  · show σ₁ (f 0 (η * 0)) = _
    rw [mul_zero, h0, hcc.centre_eq.1]
  · show σ₁ (f 1 (η * 0)) = _
    rw [mul_zero, h1, hcc'.centre_eq.1]
  · show σ₁ (f t (η * 0)) ∈ K' ∧ σ₁ (f t (η * 0)) ∉ Pts'
    rw [mul_zero]
    have hm := hmem t (Ioo_subset_Icc_self ht) 0 (left_mem_Icc.2 zero_le_one)
    exact ⟨(hK _ hm).2 (hin t ht).1, fun e => (hin t ht).2 (hP _ hm e)⟩
  · refine ⟨δ', hδ'.1, fun t ht => ?_⟩
    obtain ⟨r, hr0, hrε, he⟩ := hr' (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [sub_sub_cancel] at he
    obtain ⟨r', hr'', he'⟩ := hcc.exists_ray (k := k) hr0.1 hrε
    exact ⟨r', hr'', by show σ₁ (f t (η * 0)) = _; rw [mul_zero, he, he']⟩
  · refine ⟨δ, hδ.1, fun t ht => ?_⟩
    obtain ⟨r, hr0, hrε, he⟩ := hr t ht
    obtain ⟨r', hr'', he'⟩ := hcc'.exists_ray (k := k') hr0.1 hrε
    exact ⟨r', hr'', by show σ₁ (f t (η * 0)) = _; rw [mul_zero, he, he']⟩
  · have hsη : η * s ≤ η := mul_le_of_le_one_right hη.le hs1.2
    obtain ⟨z, hz, hzε, he⟩ := hs' _ ⟨mul_pos hη hs1.1, hsη.trans (min_le_right _ _)⟩
    obtain ⟨z', hz', hzε', he'⟩ := hs _ ⟨mul_pos hη hs1.1, hsη.trans (min_le_left _ _)⟩
    rw [sub_self] at he
    refine ⟨mem_of_eq_of_mem (congrArg σ₁ he) (hcc.mem_cornerSet hz hzε),
      mem_of_eq_of_mem (congrArg σ₁ he') (hcc'.mem_cornerSet hz' hzε'), fun t ht => ?_⟩
    have hm := hmem t ht _ (hηs s ⟨hs1.1.le, hs1.2⟩)
    exact ⟨.inl (.inl (mem_image_of_mem _ hm)), fun e => ((hpush _ ⟨mul_pos hη hs1.1,
      (hηs s ⟨hs1.1.le, hs1.2⟩).2⟩).2.2 t ht).2 ((hK _ hm).1 e)⟩

/-- **An arc across the band.** -/
theorem exists_isPushedArc_cross (hKS : K ⊆ S₁) (hK₀ : centre c₁ ∈ K) (hP₀ : centre c₁ ∈ Pts)
    (hK : ∀ x ∈ S₁ \ {centre c₁}, σ₁ x ∈ K' ↔ x ∈ K)
    (hP : ∀ x ∈ S₁ \ {centre c₁}, σ₁ x ∈ Pts' → x ∈ Pts)
    (haxes : ∀ z ∈ ball (0 : ℂ) 1, z.im = 0 ∨ z.re = 0 → ((c₁.symm z : S₁) : M₁) ∈ K)
    {L Q : Set M₂} (hLS : L ⊆ S₂) (hL₀ : centre c₂ ∈ L) (hQ₀ : centre c₂ ∈ Q)
    (hL : ∀ x ∈ S₂ \ {centre c₂}, σ₂ x ∈ K' ↔ x ∈ L)
    (hQ : ∀ x ∈ S₂ \ {centre c₂}, σ₂ x ∈ Pts' → x ∈ Q)
    (haxes₂ : ∀ z ∈ ball (0 : ℂ) 1, z.im = 0 ∨ z.re = 0 → ((c₂.symm z : S₂) : M₂) ∈ L)
    (hband : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 1,
      (N (u, t) ∈ K' ↔ ∃ k, u = endDir k) ∧ N (u, t) ∉ Pts')
    {c : OpenPartialHomeomorph S₁ ℂ} (hc : c.target = ball 0 1)
    {c' : OpenPartialHomeomorph S₂ ℂ} (hc' : c'.target = ball 0 1)
    {ε ε' : ℝ} {cc cc' : OpenPartialHomeomorph (sewn c₁ c₂ σ₁ σ₂ N) ℂ}
    (hcc : IsCarried σ₁ (centre c₁) c ε cc) (hcc' : IsCarried σ₂ (centre c₂) c' ε' cc')
    {k k' j : ZMod 4} {f : ℝ → ℝ → M₁} (H : IsPushedArc K Pts c k c₁ j f)
    {f' : ℝ → ℝ → M₂} (H' : IsPushedArc L Q c₂ (1 - j) c' k' f') :
    ∃ g, IsPushedArc K' Pts' cc k cc' k' g := by
  classical
  obtain ⟨δ, hδ, hs, hr⟩ := H'.endsAt.exists_small hc' hLS hcc'.1.1
  obtain ⟨δ', hδ', hs', hr'⟩ := H.endsAt_reverse.exists_small hc hKS hcc.1.1
  obtain ⟨t₁, ht₁, δ₁, hδ₁, z₁, hz₁c, hz₁, ⟨r₁, hr₁, hz₁0⟩, hz₁s⟩ :=
    exists_cut h.target_left hKS haxes H.endsAt (ρ := 1 / 4) (by norm_num)
  obtain ⟨t₂, ht₂, δ₂, hδ₂, z₂, hz₂c, hz₂, ⟨r₂, hr₂, hz₂0⟩, hz₂s⟩ :=
    exists_cut h.target_right hLS haxes₂ H'.endsAt_reverse (ρ := 1 / 4) (by norm_num)
  obtain ⟨hf, h0, -, hin, -, -, hpush⟩ := H
  obtain ⟨hf', -, h1, hin', -, -, hpush'⟩ := H'
  set η := min (min δ δ') (min δ₁ δ₂)
  have hη : 0 < η := lt_min (lt_min hδ.1 hδ'.1) (lt_min hδ₁.1 hδ₂.1)
  have hη1 : η ≤ δ₁ ∧ η ≤ δ₂ := ⟨(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩
  have hηs : ∀ s ∈ Icc (0 : ℝ) 1, η * s ∈ Icc (0 : ℝ) δ₁ ∧ η * s ∈ Icc (0 : ℝ) δ₂ ∧
      η * s ∈ Icc (0 : ℝ) 1 := fun s hs' => by
    have h2 := mul_le_of_le_one_right hη.le hs'.2
    have h3 := mul_nonneg hη.le hs'.1
    exact ⟨⟨h3, h2.trans hη1.1⟩, ⟨h3, h2.trans hη1.2⟩, h3, (h2.trans hη1.1).trans hδ₁.2⟩
  -- the turned coordinates at the two cuts
  set w₁ : ℝ → ℂ := fun s => z₁ s * (-Complex.I) ^ j.val
  set w₂ : ℝ → ℂ := fun s => z₂ s * (-Complex.I) ^ (1 - j).val
  have hw₁0 : w₁ 0 = r₁ := by simp [w₁, hz₁0, mul_assoc, ← mul_pow]
  have hw₂0 : w₂ 0 = r₂ := by simp [w₂, hz₂0, mul_assoc, ← mul_pow]
  have hw₁ : ∀ s ∈ Icc (0 : ℝ) δ₁, 0 < (w₁ s).re ∧ (0 < s → (w₁ s).im < 0) := fun s hs' => by
    rcases hs'.1.eq_or_lt with e | e
    · obtain rfl : s = 0 := e.symm
      exact ⟨by simp [hw₁0, hr₁.1], fun hlt => absurd hlt (lt_irrefl 0)⟩
    · have := turned_mem_quadrant.1 (hz₁s s ⟨e, hs'.2⟩)
      exact ⟨this.1, fun _ => this.2⟩
  have hw₂ : ∀ s ∈ Icc (0 : ℝ) δ₂, 0 < (w₂ s).re ∧ (0 < s → 0 < (w₂ s).im) := fun s hs' => by
    rcases hs'.1.eq_or_lt with e | e
    · obtain rfl : s = 0 := e.symm
      exact ⟨by simp [hw₂0, hr₂.1], fun hlt => absurd hlt (lt_irrefl 0)⟩
    · have := turned_mem_quadrant.2 (hz₂s s ⟨e, hs'.2⟩)
      exact ⟨this.1, fun _ => this.2⟩
  -- the slopes and the strip between them
  set x₁ : ℝ → ℝ := fun s => (w₁ s).im / (w₁ s).re
  set x₂ : ℝ → ℝ := fun s => (w₂ s).im / (w₂ s).re
  set slope : ℝ → ℝ → ℝ := fun τ s => (1 - τ) * x₁ s + τ * -x₂ s
  set height : ℝ → ℝ → ℝ := fun τ s => (1 - τ) * (-2 * ‖z₁ s‖) + τ * (2 * ‖z₂ s‖)
  have hheight : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      height τ (η * s) ∈ Ioo (-1 : ℝ) 1 := fun τ hτ s hs' => by
    obtain ⟨h2, h3, -⟩ := hηs s hs'
    have e1 := mem_ball_zero_iff.1 (hz₁ _ h2).1.1
    have e2 := mem_ball_zero_iff.1 (hz₂ _ h3).1.1
    constructor <;> nlinarith [norm_nonneg (z₁ (η * s)), norm_nonneg (z₂ (η * s)), hτ.1, hτ.2]
  let A : ℝ × ℝ → Y := fun p => σ₁ (f (3 * p.1 * t₁) (η * p.2))
  let B : ℝ × ℝ → Y := fun p => N (endDir j * lineDir (slope (3 * p.1 - 1) (η * p.2)),
    height (3 * p.1 - 1) (η * p.2))
  let D : ℝ × ℝ → Y := fun p => σ₂ (f' (1 - t₂ + (3 * p.1 - 2) * t₂) (η * p.2))
  let g : ℝ × ℝ → Y := fun p => if p.1 ≤ 1 / 3 then A p else if p.1 ≤ 2 / 3 then B p else D p
  have hA₀ : ∀ t ∈ Icc (0 : ℝ) (1 / 3), ∀ s ∈ Icc (0 : ℝ) 1,
      f (3 * t * t₁) (η * s) ∈ S₁ \ {centre c₁} := fun t ht s hs' => by
    have htt : 3 * t * t₁ ≤ t₁ := mul_le_of_le_one_left ht₁.1.le (by linarith [ht.2])
    have ht0 : 0 ≤ 3 * t * t₁ := mul_nonneg (by linarith [ht.1]) ht₁.1.le
    rcases hs'.1.eq_or_lt with hs0 | hs0
    · obtain rfl : s = 0 := hs0.symm
      rw [mul_zero]
      rcases ht0.eq_or_lt with e | e
      · rw [← e, h0]
        exact ⟨(c.symm 0).2, hcc.centre_eq.2⟩
      · have hi := hin _ ⟨e, htt.trans_lt ht₁.2⟩
        exact ⟨hKS hi.1, fun e' => hi.2 (e' ▸ hP₀)⟩
    · obtain ⟨hS, hK'⟩ := (hpush _ ⟨mul_pos hη hs0, (hηs s hs').2.2.2⟩).2.2 (3 * t * t₁)
        ⟨ht0, htt.trans ht₁.2.le⟩
      exact ⟨hS, fun e => hK' (e ▸ hK₀)⟩
  have hD₀ : ∀ t ∈ Icc (2 / 3 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      f' (1 - t₂ + (3 * t - 2) * t₂) (η * s) ∈ S₂ \ {centre c₂} := fun t ht s hs' => by
    have htt : 0 < 1 - t₂ + (3 * t - 2) * t₂ := by nlinarith [ht₂.1, ht₂.2, ht.1]
    have ht1 : 1 - t₂ + (3 * t - 2) * t₂ ≤ 1 := by nlinarith [ht₂.1, ht₂.2, ht.2]
    rcases hs'.1.eq_or_lt with hs0 | hs0
    · obtain rfl : s = 0 := hs0.symm
      rw [mul_zero]
      rcases ht1.eq_or_lt with e | e
      · rw [e, h1]
        exact ⟨(c'.symm 0).2, hcc'.centre_eq.2⟩
      · have hi := hin' _ ⟨htt, e⟩
        exact ⟨hLS hi.1, fun e' => hi.2 (e' ▸ hQ₀)⟩
    · obtain ⟨hS, hK'⟩ := (hpush' _ ⟨mul_pos hη hs0, (hηs s hs').2.2.2⟩).2.2
        (1 - t₂ + (3 * t - 2) * t₂) ⟨htt.le, ht1⟩
      exact ⟨hS, fun e => hK' (e ▸ hL₀)⟩
  -- the pieces agree where they meet
  have hAB : ∀ s ∈ Icc (0 : ℝ) 1, A (1 / 3, s) = B (1 / 3, s) := fun s hs' => by
    obtain ⟨⟨hb, hb1⟩, he⟩ := hz₁ _ (hηs s hs').1
    have hw := (hw₁ _ (hηs s hs').1).1
    have hz : z₁ (η * s) =
        (‖z₁ (η * s)‖ : ℂ) * ((endDir j * lineDir (x₁ (η * s)) : Circle) : ℂ) := by
      have hn : ‖w₁ (η * s)‖ = ‖z₁ (η * s)‖ := by simp [w₁]
      rw [Circle.coe_mul, ← hn, mul_left_comm, norm_mul_lineDir hw]
      exact (mul_neg_I_pow_mul_endDir _ j).symm.trans (mul_comm _ _)
    have hne : z₁ (η * s) ≠ 0 := fun e => by simp [w₁, e] at hw
    have ht : -2 * ‖z₁ (η * s)‖ ∈ Ico (-1 : ℝ) 0 := ⟨by linarith [mem_ball_zero_iff.1 hb],
      by linarith [norm_pos_iff.2 hne]⟩
    simp only [A, B, slope, height]
    rw [show (3 : ℝ) * (1 / 3) * t₁ = t₁ by ring, show (3 : ℝ) * (1 / 3) - 1 = 0 by norm_num, he]
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    rw [h.neck_neg _ _ ht]
    show σ₁ _ = σ₁ ((c₁.symm _ : S₁) : M₁)
    congr 3
    conv_lhs => rw [hz]
    push_cast
    ring
  have hBD : ∀ s ∈ Icc (0 : ℝ) 1, B (2 / 3, s) = D (2 / 3, s) := fun s hs' => by
    obtain ⟨⟨hb, hb1⟩, he⟩ := hz₂ _ (hηs s hs').2.1
    have hw := (hw₂ _ (hηs s hs').2.1).1
    have hz : z₂ (η * s) =
        (‖z₂ (η * s)‖ : ℂ) * ((endDir (1 - j) * lineDir (x₂ (η * s)) : Circle) : ℂ) := by
      have hn : ‖w₂ (η * s)‖ = ‖z₂ (η * s)‖ := by simp [w₂]
      rw [Circle.coe_mul, ← hn, mul_left_comm, norm_mul_lineDir hw]
      exact (mul_neg_I_pow_mul_endDir _ (1 - j)).symm.trans (mul_comm _ _)
    have hne : z₂ (η * s) ≠ 0 := fun e => by simp [w₂, e] at hw
    have ht : 2 * ‖z₂ (η * s)‖ ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [norm_pos_iff.2 hne],
      by linarith [mem_ball_zero_iff.1 hb]⟩
    simp only [B, D, slope, height]
    rw [show (3 : ℝ) * (2 / 3) - 1 = 1 by norm_num, show (3 : ℝ) * (2 / 3) - 2 = 0 by norm_num]
    simp only [sub_self, zero_mul, zero_add, one_mul, add_zero]
    rw [he, h.neck_pos _ _ ht, turnSide_endDir_mul_lineDir, neg_neg]
    show σ₂ ((c₂.symm _ : S₂) : M₂) = σ₂ _
    congr 3
    conv_rhs => rw [hz]
    push_cast
    ring
  have hg₁ : ∀ p ∈ Icc (0 : ℝ) (1 / 3) ×ˢ Icc (0 : ℝ) 1, g p = A p := fun p hp => if_pos hp.1.2
  have hg₂ : ∀ p ∈ Icc (1 / 3 : ℝ) (2 / 3) ×ˢ Icc (0 : ℝ) 1, g p = B p := fun p hp => by
    rcases hp.1.1.eq_or_lt with e | e
    · obtain ⟨t, s⟩ := p
      obtain rfl : t = 1 / 3 := e.symm
      exact (if_pos le_rfl).trans (hAB s hp.2)
    · simp only [g, if_neg (not_le.2 e), if_pos hp.1.2]
  have hg₃ : ∀ p ∈ Icc (2 / 3 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g p = D p := fun p hp => by
    rcases hp.1.1.eq_or_lt with e | e
    · obtain ⟨t, s⟩ := p
      obtain rfl : t = 2 / 3 := e.symm
      rw [show g (2 / 3, s) = B (2 / 3, s) from hg₂ _ ⟨⟨by norm_num, le_rfl⟩, hp.2⟩]
      exact hBD s hp.2
    · simp only [g, if_neg (not_le.2 e), if_neg (not_le.2 (show 1 / 3 < p.1 by linarith))]
  have hcont : ContinuousOn g (Icc 0 1 ×ˢ Icc 0 1) := by
    have hc1 : ∀ {z : ℝ → ℂ} {d : ℝ} {S : Set (ℝ × ℝ)}, ContinuousOn z (Icc 0 d) →
        (∀ p ∈ S, η * p.2 ∈ Icc (0 : ℝ) d) → ContinuousOn (fun p => z (η * p.2)) S :=
      fun hz hm => hz.comp (by fun_prop) hm
    have hA : ContinuousOn A (Icc (0 : ℝ) (1 / 3) ×ˢ Icc (0 : ℝ) 1) :=
      h.continuousOn_left.comp (hf.comp (f := fun p : ℝ × ℝ => (3 * p.1 * t₁, η * p.2))
        (by fun_prop) fun p hp => ⟨⟨mul_nonneg (by linarith [hp.1.1]) ht₁.1.le,
          (mul_le_of_le_one_left ht₁.1.le (by linarith [hp.1.2])).trans ht₁.2.le⟩,
          (hηs p.2 hp.2).2.2⟩) fun p hp => hA₀ p.1 hp.1 p.2 hp.2
    have hD : ContinuousOn D (Icc (2 / 3 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      h.continuousOn_right.comp (hf'.comp
        (f := fun p : ℝ × ℝ => (1 - t₂ + (3 * p.1 - 2) * t₂, η * p.2)) (by fun_prop)
        fun p hp => ⟨⟨by nlinarith [ht₂.1, ht₂.2, hp.1.1], by nlinarith [ht₂.1, hp.1.2]⟩,
          (hηs p.2 hp.2).2.2⟩) fun p hp => hD₀ p.1 hp.1 p.2 hp.2
    have hB : ContinuousOn B (Icc (1 / 3 : ℝ) (2 / 3) ×ˢ Icc (0 : ℝ) 1) := by
      have h₁ := hc1 (S := Icc (1 / 3 : ℝ) (2 / 3) ×ˢ Icc (0 : ℝ) 1) hz₁c
        fun p hp => (hηs p.2 hp.2).1
      have h₂ := hc1 (S := Icc (1 / 3 : ℝ) (2 / 3) ×ˢ Icc (0 : ℝ) 1) hz₂c
        fun p hp => (hηs p.2 hp.2).2.1
      have hlin : ∀ u v : ℝ × ℝ → ℝ, ContinuousOn u (Icc (1 / 3 : ℝ) (2 / 3) ×ˢ Icc (0 : ℝ) 1) →
          ContinuousOn v (Icc (1 / 3 : ℝ) (2 / 3) ×ˢ Icc (0 : ℝ) 1) →
          ContinuousOn (fun p => (1 - (3 * p.1 - 1)) * u p + (3 * p.1 - 1) * v p)
            (Icc (1 / 3 : ℝ) (2 / 3) ×ˢ Icc (0 : ℝ) 1) := fun u v hu hv =>
        (ContinuousOn.mul (by fun_prop) hu).add (ContinuousOn.mul (by fun_prop) hv)
      refine h.continuousOn_neck.comp
        ((continuousOn_const.mul (continuous_lineDir.comp_continuousOn (hlin _ _ ?_ ?_))).prodMk
          (hlin _ _ (continuousOn_const.mul h₁.norm) (continuousOn_const.mul h₂.norm)))
        fun p hp => ⟨mem_univ _, Ioo_subset_Icc_self (hheight (3 * p.1 - 1)
          ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ p.2 hp.2)⟩
      · exact (Complex.continuous_im.comp_continuousOn (h₁.mul continuousOn_const)).div
          (Complex.continuous_re.comp_continuousOn (h₁.mul continuousOn_const))
          fun p hp => (hw₁ _ (hηs p.2 hp.2).1).1.ne'
      · exact ((Complex.continuous_im.comp_continuousOn (h₂.mul continuousOn_const)).div
          (Complex.continuous_re.comp_continuousOn (h₂.mul continuousOn_const))
          fun p hp => (hw₂ _ (hηs p.2 hp.2).2.1).1.ne').neg
    refine (((hA.congr hg₁).union_of_isClosed (hB.congr hg₂) (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)).union_of_isClosed (hD.congr hg₃)
      ((isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc))
      (isClosed_Icc.prod isClosed_Icc)).mono fun p hp => ?_
    rcases le_total p.1 (1 / 3) with e | e
    · exact .inl (.inl ⟨⟨hp.1.1, e⟩, hp.2⟩)
    rcases le_total p.1 (2 / 3) with e' | e'
    exacts [.inl (.inr ⟨⟨e, e'⟩, hp.2⟩), .inr ⟨⟨e', hp.1.2⟩, hp.2⟩]
  have hx₁ : ∀ {s : ℝ}, s = 0 → x₁ s = 0 := fun e => by simp [x₁, e, hw₁0]
  have hx₂ : ∀ {s : ℝ}, s = 0 → x₂ s = 0 := fun e => by simp [x₂, e, hw₂0]
  refine ⟨fun t s => g (t, s), hcont, ?_, ?_, fun t ht => ?_, ?_, ?_, fun s hs1 => ?_⟩
  · show g ((0 : ℝ), (0 : ℝ)) = _
    rw [hg₁ _ ⟨⟨le_rfl, by norm_num⟩, left_mem_Icc.2 zero_le_one⟩, hcc.centre_eq.1, ← h0]
    simp [A]
  · show g ((1 : ℝ), (0 : ℝ)) = _
    rw [hg₃ _ ⟨⟨by norm_num, le_rfl⟩, left_mem_Icc.2 zero_le_one⟩, hcc'.centre_eq.1, ← h1]
    show σ₂ (f' _ _) = _
    norm_num
  · have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    show g (t, 0) ∈ K' ∧ g (t, 0) ∉ Pts'
    rcases le_total t (1 / 3) with e | e
    · rw [hg₁ _ ⟨⟨ht.1.le, e⟩, h00⟩]
      have hm := hA₀ t ⟨ht.1.le, e⟩ 0 h00
      have hi := hin (3 * t * t₁) ⟨mul_pos (by linarith [ht.1]) ht₁.1,
        (mul_le_of_le_one_left ht₁.1.le (by linarith)).trans_lt ht₁.2⟩
      simp only [A, mul_zero] at hm ⊢
      exact ⟨(hK _ hm).2 hi.1, fun q => hi.2 (hP _ hm q)⟩
    rcases le_total t (2 / 3) with e' | e'
    · rw [hg₂ _ ⟨⟨e, e'⟩, h00⟩]
      have hh := hheight (3 * t - 1) ⟨by linarith, by linarith⟩ 0 h00
      simp only [B]
      refine ⟨(hband _ _ hh).1.2 ⟨j, ?_⟩, (hband _ _ hh).2⟩
      simp [slope, hx₁, hx₂, lineDir_zero]
    · rw [hg₃ _ ⟨⟨e', ht.2.le⟩, h00⟩]
      have hm := hD₀ t ⟨e', ht.2.le⟩ 0 h00
      have hi := hin' (1 - t₂ + (3 * t - 2) * t₂) ⟨by nlinarith [ht₂.1, ht₂.2],
        by nlinarith [ht₂.1, ht.2]⟩
      simp only [D, mul_zero] at hm ⊢
      exact ⟨(hL _ hm).2 hi.1, fun q => hi.2 (hQ _ hm q)⟩
  · refine ⟨min (1 / 3) (δ' / 3), lt_min (by norm_num) (by linarith [hδ'.1]), fun t ht => ?_⟩
    have e1 : t < 1 / 3 := ht.2.trans_le (min_le_left _ _)
    have e2 : t < δ' / 3 := ht.2.trans_le (min_le_right _ _)
    have e3 : 3 * t * t₁ < δ' := by nlinarith [ht₁.2, ht.1]
    obtain ⟨r, hr0, hrε, he⟩ := hr' (1 - 3 * t * t₁)
      ⟨by linarith, by linarith [mul_pos (show 0 < 3 * t by linarith [ht.1]) ht₁.1]⟩
    rw [sub_sub_cancel] at he
    obtain ⟨r', hr'', he'⟩ := hcc.exists_ray (k := k) hr0.1 hrε
    refine ⟨r', hr'', ?_⟩
    show g (t, 0) = _
    rw [hg₁ _ ⟨⟨ht.1.le, e1.le⟩, left_mem_Icc.2 zero_le_one⟩]
    show σ₁ (f _ (η * 0)) = _
    rw [mul_zero, he, he']
  · refine ⟨min (1 / 3) (δ / 3), lt_min (by norm_num) (by linarith [hδ.1]), fun t ht => ?_⟩
    have e1 : 2 / 3 ≤ t := by linarith [ht.1, min_le_left (1 / 3 : ℝ) (δ / 3)]
    have e2 : 3 * (1 - t) < δ := by linarith [ht.1, min_le_right (1 / 3 : ℝ) (δ / 3)]
    obtain ⟨r, hr0, hrε, he⟩ := hr (1 - t₂ + (3 * t - 2) * t₂)
      ⟨by nlinarith [ht₂.2, ht.2], by nlinarith [ht₂.1, ht.2]⟩
    obtain ⟨r', hr'', he'⟩ := hcc'.exists_ray (k := k') hr0.1 hrε
    refine ⟨r', hr'', ?_⟩
    show g (t, 0) = _
    rw [hg₃ _ ⟨⟨e1, ht.2.le⟩, left_mem_Icc.2 zero_le_one⟩]
    show σ₂ (f' _ (η * 0)) = _
    rw [mul_zero, he, he']
  · have hsI : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs1
    have hpos : 0 < η * s := mul_pos hη hs1.1
    have hsη : η * s ≤ η := mul_le_of_le_one_right hη.le hs1.2
    obtain ⟨z, hz, hzε, he⟩ := hs' _ ⟨hpos,
      hsη.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
    obtain ⟨z', hz', hzε', he'⟩ := hs _ ⟨hpos,
      hsη.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    rw [sub_self] at he
    refine ⟨?_, ?_, fun t ht => ?_⟩
    · show g (0, s) ∈ _
      rw [hg₁ _ ⟨⟨le_rfl, by norm_num⟩, hsI⟩]
      exact mem_of_eq_of_mem (show σ₁ (f (3 * 0 * t₁) _) = _ by rw [mul_zero, zero_mul, he])
        (hcc.mem_cornerSet hz hzε)
    · show g (1, s) ∈ _
      rw [hg₃ _ ⟨⟨by norm_num, le_rfl⟩, hsI⟩]
      exact mem_of_eq_of_mem (show σ₂ (f' (1 - t₂ + (3 * 1 - 2) * t₂) _) = _ by
        rw [show 1 - t₂ + (3 * 1 - 2) * t₂ = 1 by ring, he']) (hcc'.mem_cornerSet hz' hzε')
    · show g (t, s) ∈ _
      rcases le_total t (1 / 3) with e | e
      · rw [hg₁ _ ⟨⟨ht.1, e⟩, hsI⟩]
        have hm := hA₀ t ⟨ht.1, e⟩ s hsI
        refine ⟨.inl (.inl (mem_image_of_mem _ hm)), fun q =>
          ((hpush _ ⟨hpos, (hηs s hsI).2.2.2⟩).2.2 _ ⟨mul_nonneg (by linarith [ht.1]) ht₁.1.le,
            (mul_le_of_le_one_left ht₁.1.le (by linarith)).trans ht₁.2.le⟩).2 ((hK _ hm).1 q)⟩
      rcases le_total t (2 / 3) with e' | e'
      · rw [hg₂ _ ⟨⟨e, e'⟩, hsI⟩]
        have hh := hheight (3 * t - 1) ⟨by linarith, by linarith⟩ s hsI
        refine ⟨h.neck_mem_sewn (Ioo_subset_Icc_self hh), fun q => ?_⟩
        obtain ⟨i, hi⟩ := (hband _ _ hh).1.1 q
        have hz0 := eq_zero_of_endDir_mul_lineDir hi
        have h₁ := div_neg_of_neg_of_pos ((hw₁ _ (hηs s hsI).1).2 hpos) (hw₁ _ (hηs s hsI).1).1
        have h₂ := div_pos ((hw₂ _ (hηs s hsI).2.1).2 hpos) (hw₂ _ (hηs s hsI).2.1).1
        simp only [slope, x₁, x₂] at hz0
        have hτ0 : 0 ≤ 3 * t - 1 := by linarith
        rcases hτ0.eq_or_lt with hτ | hτ
        · rw [← hτ] at hz0
          linarith
        · nlinarith [mul_pos hτ h₂]
      · rw [hg₃ _ ⟨⟨e', ht.2⟩, hsI⟩]
        have hm := hD₀ t ⟨e', ht.2⟩ s hsI
        refine ⟨.inl (.inr (mem_image_of_mem _ hm)), fun q =>
          ((hpush' _ ⟨hpos, (hηs s hsI).2.2.2⟩).2.2 _
            ⟨by nlinarith [ht₂.1, ht₂.2], by nlinarith [ht₂.1, ht.2]⟩).2 ((hL _ hm).1 q)⟩

end IsSeam

end BorderedFloer.CodeGluing
