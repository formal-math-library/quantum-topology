/-
The regions of small triangles with their vertices permuted.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegion
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandTriangle
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationIndex

/-!
# Rotated regions

After the automorphism of the disc that permutes the vertices cyclically, a triangular region of
three curves is one of the same curves in the rotated order.  The shifts of the arguments of the
sides at the vertices `x`, `y`, `v` become the supplement of that at `v`, that at `x` and the
supplement of that at `y`: straight sides give the sides of a small translate, and these rotated
once more give straight sides again.

## Main definitions

* `FloerAnalysis.HS.HasTurns`: continuous arguments of the sides with given shifts.

## Main results

* `FloerAnalysis.IsTriangleRegion.rotate`: the rotated region.
* `FloerAnalysis.HS.HasTurns.rotate`: the rotated arguments.
* `FloerAnalysis.HS.IsTranslateRegion.of_edgeTurns_rotated`: a triangle with straight sides,
  rotated, is the region of a small translate.
-/

noncomputable section

open Set Metric Function Complex HeegaardFloer HeegaardFloer.ClassMaslov
open scoped Manifold ContDiff Real

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {K A B : Set S} {Φ : S → ℂ}
  {Ψ : ℂ → S}

/-- **The rotated region**: the sides may be asked of any sets that meet the region in the rotated
arcs. -/
theorem IsTriangleRegion.rotate (h : IsTriangleRegion K A B Φ Ψ) {A' B' : Set S}
    (hA : ∀ p ∈ K, p ∈ A' → ‖Φ p‖ = 1 ∧ (Φ p).re ≤ 0 ∧ 0 ≤ (Φ p).im)
    (hB : ∀ p ∈ K, p ∈ B' → ‖Φ p‖ = 1 ∧ (0 ≤ (Φ p).re ∨ (Φ p).im ≤ 0)) :
    IsTriangleRegion K A' B' (vertexShiftFun ∘ vertexShiftFun ∘ Φ) (Ψ ∘ vertexShiftFun) where
  continuousOn := continuousOn_vertexShiftFun.comp
    (continuousOn_vertexShiftFun.comp h.continuousOn h.mapsTo)
    (mapsTo_vertexShiftFun.comp h.mapsTo)
  mapsTo := (mapsTo_vertexShiftFun.comp mapsTo_vertexShiftFun).comp h.mapsTo
  left_inv p hp := by
    simp only [comp_apply]
    rw [vertexShiftFun_iterate_three (mem_closedBall_zero_iff.1 (h.mapsTo hp)), h.left_inv p hp]
  inv_continuousOn := h.inv_continuousOn.comp continuousOn_vertexShiftFun
    mapsTo_vertexShiftFun
  inv_mapsTo := h.inv_mapsTo.comp mapsTo_vertexShiftFun
  right_inv z hz := by
    simp only [comp_apply]
    rw [h.right_inv _ (mapsTo_vertexShiftFun hz),
      vertexShiftFun_iterate_three (mem_closedBall_zero_iff.1 hz)]
  mdifferentiable p hp := by
    have h1 := mem_closedBall_zero_iff.1 (h.mapsTo (interior_subset hp))
    refine ((hasDerivAt_vertexShiftFun (norm_vertexShiftFun_le h1)).differentiableAt
      |>.mdifferentiableAt).comp p ?_
    exact ((hasDerivAt_vertexShiftFun h1).differentiableAt.mdifferentiableAt).comp p
      (h.mdifferentiable p hp)
  inv_mdifferentiable z hz := (h.inv_mdifferentiable _ (mem_ball_zero_iff.2
      (norm_vertexShiftFun_lt (mem_ball_zero_iff.1 hz)))).comp z
    (hasDerivAt_vertexShiftFun (mem_ball_zero_iff.1 hz).le).differentiableAt.mdifferentiableAt
  side_right p hp hpA := by
    obtain ⟨hn, hre, him⟩ := hA p hp hpA
    obtain ⟨hn1, -⟩ := vertexShiftFun_circle hn
    obtain ⟨hre1, him1⟩ := (vertexShiftFun_arcs hn).2.2 hre him
    exact ⟨(vertexShiftFun_circle hn1).1, (vertexShiftFun_arcs hn1).2.1 hre1 him1⟩
  side_left p hp hpB := by
    obtain ⟨hn, hcase⟩ := hB p hp hpB
    obtain ⟨hn1, -⟩ := vertexShiftFun_circle hn
    refine ⟨(vertexShiftFun_circle hn1).1, ?_⟩
    rcases hcase with hre | him
    · obtain ⟨h1, h2⟩ := (vertexShiftFun_arcs hn).1 hre
      exact ((vertexShiftFun_arcs hn1).2.2 h1 h2).1
    · rcases le_total 0 (Φ p).re with hre | hre
      · obtain ⟨h1, h2⟩ := (vertexShiftFun_arcs hn).1 hre
        exact ((vertexShiftFun_arcs hn1).2.2 h1 h2).1
      · exact ((vertexShiftFun_arcs hn1).1 ((vertexShiftFun_arcs hn).2.1 hre him)).1

end FloerAnalysis

namespace FloerAnalysis.HS

/-- The angle of a point of the left half is at least a quarter turn. -/
theorem pi_div_two_le_arccos {x : ℝ} (hx : x ≤ 0) : π / 2 ≤ Real.arccos x :=
  not_lt.1 fun h => (Real.arccos_lt_pi_div_two.1 h).not_ge hx

/-- A point of the left upper arc by its angle. -/
theorem exp_arccos_of_im_nonneg {z : ℂ} (hz : ‖z‖ = 1) (him : 0 ≤ z.im) :
    exp ((Real.arccos z.re : ℝ) * I) = z := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
  have h2 := abs_le.1 ((abs_re_le_norm z).trans hz.le)
  refine Complex.ext ?_ ?_
  · rw [exp_ofReal_mul_I_re, Real.cos_arccos h2.1 h2.2]
  · rw [exp_ofReal_mul_I_im, Real.sin_arccos,
      show 1 - z.re ^ 2 = z.im ^ 2 by linarith [sq z.re, sq z.im], Real.sqrt_sq him]

/-- A point of the left lower arc by its angle. -/
theorem exp_two_pi_sub_arccos_of_im_nonpos {z : ℂ} (hz : ‖z‖ = 1) (him : z.im ≤ 0) :
    exp ((2 * π - Real.arccos z.re : ℝ) * I) = z := by
  have h := exp_arccos_of_im_nonneg (z := (starRingEnd ℂ) z) (by simpa using hz)
    (by simpa using him)
  have h' := congrArg (starRingEnd ℂ) h
  rw [← exp_conj, map_mul, conj_ofReal, conj_I, conj_conj, conj_re] at h'
  rw [show ((2 * π - Real.arccos z.re : ℝ) : ℂ) * I =
      (Real.arccos z.re : ℂ) * -I + 2 * π * I by push_cast; ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one, h']

variable {S : Type} [TopologicalSpace S]

/-- *Continuous arguments of the sides* of a triangle of the curves `α`, `β`, `γ`, whose
differences at the vertices `x`, `y`, `v`, moved by `kx`, `ky`, `kv`, are between zero and a half
turn. -/
def HasTurns (φ : OpenPartialHomeomorph S ℂ) (Ψ : ℂ → S) (α β γ : Circle → S) (kx ky kv : ℝ) :
    Prop :=
  ∃ (σa σb σc : ℝ → Circle) (La Lb Lc : ℝ → ℝ),
    (∀ t ∈ Icc (-(π / 2)) (π / 2), α (σa t) = Ψ (exp (t * I))) ∧
    (∀ t ∈ Icc (π / 2) π, γ (σc t) = Ψ (exp (t * I))) ∧
    (∀ t ∈ Icc π (3 * π / 2), β (σb t) = Ψ (exp (t * I))) ∧
    ContinuousOn La (Icc (-(π / 2)) (π / 2)) ∧ ContinuousOn Lc (Icc (π / 2) π) ∧
    ContinuousOn Lb (Icc π (3 * π / 2)) ∧
    (∀ t ∈ Icc (-(π / 2)) (π / 2),
      turn (chartVelocity φ α (σa t)) = exp ((2 * La t : ℝ) * I)) ∧
    (∀ t ∈ Icc (π / 2) π, turn (chartVelocity φ γ (σc t)) = exp ((2 * Lc t : ℝ) * I)) ∧
    (∀ t ∈ Icc π (3 * π / 2), turn (chartVelocity φ β (σb t)) = exp ((2 * Lb t : ℝ) * I)) ∧
    Lb (3 * π / 2) - La (-(π / 2)) + kx ∈ Ioo 0 π ∧ Lc π - Lb π + ky ∈ Ioo 0 π ∧
    Lc (π / 2) - La (π / 2) + kv ∈ Ioo 0 π

variable {φ : OpenPartialHomeomorph S ℂ} {Ψ : ℂ → S} {α β γ : Circle → S}

/-- Straight sides have the shifts zero. -/
theorem hasTurns_of_edgeTurns {σa σb σc : ℝ → Circle} {La Lb Lc : ℝ → ℝ}
    (he : Isotopy.IsEdgeTurns φ Ψ α β γ σa σb σc La Lb Lc) : HasTurns φ Ψ α β γ 0 0 0 :=
  ⟨σa, σb, σc, La, Lb, Lc, he.param_a, he.param_c, he.param_b, he.cont_a, he.cont_c, he.cont_b,
    he.turn_a, he.turn_c, he.turn_b, by simpa using he.vertex_x, by simpa using he.vertex_y,
    by simpa using he.vertex_v⟩

/-- The sides of a small translate have the shifts of a half turn, zero and a half turn. -/
theorem IsTranslateRegion.hasTurns [ChartedSpace ℂ S] [RiemannSurface S] {A K E : Set S} {Φ : S → ℂ}
    (h : IsTranslateRegion A α β γ K E Φ Ψ φ) : HasTurns φ Ψ α β γ π 0 π := by
  obtain ⟨σa, σb, σc, La, Lb, Lc, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ :=
    h.directions
  exact ⟨σa, σb, σc, La, Lb, Lc, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, by rwa [add_zero], e12⟩

/-- **The rotated arguments.** -/
theorem HasTurns.rotate {kx ky kv : ℝ} (h : HasTurns φ Ψ α β γ kx ky kv) :
    HasTurns φ (Ψ ∘ vertexShiftFun) γ α β (π - kv) kx (π - ky) := by
  obtain ⟨σa, σb, σc, La, Lb, Lc, e1, e2, e3, e4, e5, e6, e7, e8, e9, hx, hy, hv⟩ := h
  obtain ⟨⟨u, hu, hum, hu0, hu1, hue⟩, ⟨v, hv', hvm, hv0, hv1, hve⟩,
    ⟨w, hw, hwm, hw0, hw1, hwe⟩⟩ := exists_rotate_arc
  refine ⟨σc ∘ u, σa ∘ w, σb ∘ v, Lc ∘ u, La ∘ w, Lb ∘ v,
    fun t ht => (e2 _ (hum ht)).trans (congrArg Ψ (hue t ht).symm),
    fun t ht => (e3 _ (hvm ht)).trans (congrArg Ψ (hve t ht).symm),
    fun t ht => (e1 _ (hwm ht)).trans (congrArg Ψ (hwe t ht).symm),
    e5.comp hu hum, e6.comp hv' hvm, e4.comp hw hwm,
    fun t ht => e8 _ (hum ht), fun t ht => e9 _ (hvm ht), fun t ht => e7 _ (hwm ht), ?_, ?_, ?_⟩
  all_goals simp only [comp_apply, hu0, hu1, hv0, hv1, hw0, hw1]
  · constructor <;> linarith [hv.1, hv.2]
  · exact hx
  · constructor <;> linarith [hy.1, hy.2]

/-- **A triangle with straight sides, rotated, is the region of a small translate** for any set
that meets it in the third curve only, if the third curve meets the second on it only at their
vertex. -/
theorem IsTranslateRegion.of_edgeTurns_rotated [ChartedSpace ℂ S] [RiemannSurface S] {A K : Set S}
    {Φ : S → ℂ} {σa σb σc : ℝ → Circle} {La Lb Lc : ℝ → ℝ}
    (hK : IsTriangleRegion K (range α) (range β ∪ range γ) Φ Ψ)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hsrc : K ⊆ φ.source) (hγ : Continuous γ)
    (hA : A ∩ K ⊆ range γ) (he : Isotopy.IsEdgeTurns φ Ψ α β γ σa σb σc La Lb Lc)
    (hβγ : ∀ p ∈ K, p ∈ range β → p ∈ range γ → p = Ψ (-1)) :
    IsTranslateRegion A γ α β K (range γ ∩ K) (vertexShiftFun ∘ vertexShiftFun ∘ Φ)
      (Ψ ∘ vertexShiftFun) φ where
  region := hK.rotate
    (fun p hp hpE => by
      obtain ⟨hn, hre⟩ := hK.side_left p hp (Or.inr hpE.1)
      refine ⟨hn, hre, ?_⟩
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨t, ht, het⟩ : ∃ t ∈ Icc π (3 * π / 2), exp ((t : ℝ) * I) = Φ p := by
        refine ⟨_, ⟨?_, ?_⟩, exp_two_pi_sub_arccos_of_im_nonpos hn hlt.le⟩ <;>
          linarith [pi_div_two_le_arccos hre, Real.arccos_le_pi (Φ p).re]
      have h1 : p ∈ range β := ⟨σb t, by rw [he.param_b t ht, het, hK.left_inv p hp]⟩
      have h2 := congrArg Φ (hβγ p hp h1 hpE.1)
      rw [hK.right_inv _ (by simp)] at h2
      rw [h2] at hlt
      simp at hlt)
    (fun p hp hpB => by
      rcases hpB with hpα | hpβ
      · exact ⟨(hK.side_right p hp hpα).1, Or.inl (hK.side_right p hp hpα).2⟩
      obtain ⟨hn, hre⟩ := hK.side_left p hp (Or.inl hpβ)
      refine ⟨hn, Or.inr ?_⟩
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨t, ht, het⟩ : ∃ t ∈ Icc (π / 2) π, exp ((t : ℝ) * I) = Φ p :=
        ⟨_, ⟨pi_div_two_le_arccos hre, Real.arccos_le_pi _⟩,
          exp_arccos_of_im_nonneg hn hlt.le⟩
      have h1 : p ∈ range γ := ⟨σc t, by rw [he.param_c t ht, het, hK.left_inv p hp]⟩
      have h2 := congrArg Φ (hβγ p hp hpβ h1)
      rw [hK.right_inv _ (by simp)] at h2
      rw [h2] at hlt
      simp at hlt)
  isCompact_side := (isCompact_range hγ).inter_right (hK.image_eq ▸
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hK.inv_continuousOn).isClosed)
  side_subset := Subset.rfl
  vertex_mem := by
    refine ⟨⟨σc (π / 2), ?_⟩, ?_⟩
    · rw [he.param_c _ ⟨le_rfl, by linarith [Real.pi_pos]⟩, comp_apply,
        vertexShiftFun_vertices.2.2]
      congr 1
      push_cast
      exact exp_pi_div_two_mul_I
    · exact (hK.inv_mapsTo.comp mapsTo_vertexShiftFun) (by simp)
  isClosed_rest := by
    convert isClosed_empty (X := S) using 1
    exact sdiff_eq_empty.2 fun p hp => ⟨hA hp, hp.2⟩
  mem_maximalAtlas := hφ
  subset_source := hsrc
  directions := by
    have h := (hasTurns_of_edgeTurns he).rotate
    simpa only [HasTurns, sub_zero, add_zero] using h

end FloerAnalysis.HS

end
