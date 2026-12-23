import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Basic
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.AllTangles

/-!
# Sketches of tangles in the standard box

A sketch of a tangle in the standard box consists of rays near the vertices and of smooth curves
elsewhere. A diffeomorphism of the box carries it onto a drawing of a list of slices. The strings of
a tangle with round discs are closed up to a sketch.

## Main definitions

* `Checks.BoxTangle.IsBoxSketch`: a sketch in the standard box.

## Main results

* `Checks.BoxTangle.IsBoxSketch.exists_isBoxDrawing`: every sketch is carried onto a drawing.
* `Checks.BoxTangle.exists_isBoxSketch`: the strings of a tangle are closed up to a sketch.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

/-- The similarities `z ↦ b + l z` are orientation-preserving diffeomorphisms. -/
theorem exists_similarity (b : ℂ) {l : ℝ} (hl : 0 < l) :
    ∃ τ : ℂ ≃ₜ ℂ, IsOrientedDiffeo τ ∧ ∀ z, τ z = b + l * z :=
  ⟨_, isOrientedDiffeo_iff.2 (PlaneDiffeo.isOrientedDiffeo_affineHomeomorph 0 b hl), fun z => by
    rw [PlaneDiffeo.affineHomeomorph_apply, sub_zero, Complex.real_smul]⟩

variable {ι : Type} {X : ι → ShadedPlanar.Colour} {k : ℕ} {v : ι → ℂ} {ρ : ι → ℝ} {S : Set ℂ}

/-- The set `S` with vertices `v` is a sketch of a tangle in the standard `k`-box. Its strings are
vertical near the edges of the box and outside, they are rays in the discs of radius `2 ρ i` about
the vertices, and near all other points they are smooth curves. -/
structure IsBoxSketch (X : ι → ShadedPlanar.Colour) (k : ℕ) (v : ι → ℂ) (ρ : ι → ℝ) (S : Set ℂ) :
    Prop where
  isClosed : IsClosed S
  re_mem : ∀ z ∈ S, z.re ∈ Ioo (0 : ℝ) (k + 1)
  vertical : ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ z : ℂ, z.im ≤ δ ∨ 1 - δ ≤ z.im →
    (z ∈ S ↔ ∃ j < k, z.re = (j : ℝ) + 1)
  pos : ∀ i, 0 < ρ i
  subset : ∀ i, closedBall (v i) (2 * ρ i) ⊆ interior (standardBox k)
  disjoint : Pairwise fun i j => Disjoint (closedBall (v i) (2 * ρ i)) (closedBall (v j) (2 * ρ j))
  mem_iff : ∀ i, ∀ z ∈ closedBall (v i) (2 * ρ i), z ∈ S ↔ z - v i ∈ cone (2 * (X i).2)
  curve : ∀ z ∈ S, (∃ i, v i = z) ∨ IsCurveAt S z

/-- The discs of the vertices may be shrunk by a diffeomorphism that keeps the strings. -/
theorem exists_shrink [Finite ι] {n : ι → ℕ} (hρ : ∀ i, 0 < ρ i)
    (hk : ∀ i, closedBall (v i) (2 * ρ i) ⊆ interior (standardBox k))
    (hd : Pairwise fun i j => Disjoint (closedBall (v i) (2 * ρ i)) (closedBall (v j) (2 * ρ j)))
    (hS : ∀ i, ∀ z ∈ closedBall (v i) (2 * ρ i), z ∈ S ↔ z - v i ∈ cone (n i)) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (hrρ : ∀ i, r i < 2 * ρ i) :
    ∃ F : ℂ ≃ₜ ℂ, IsOrientedDiffeo F ∧ IsInside k F ∧ (∀ z, F z ∈ S ↔ z ∈ S) ∧
      ∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 → F (v i + ρ i * z) = v i + r i * z := by
  choose g hg hg1 hg2 _ hgm using fun i =>
    PlaneDiffeo.exists_isOrientedDiffeo_dilation_real 0 (div_pos (hr i) (hρ i)) one_pos
      one_lt_two (by rw [mul_one, div_lt_iff₀ (hρ i)]; exact hrρ i)
  simp only [Complex.ofReal_zero, sub_zero, zero_add] at hg1 hg2 hgm
  choose τ hτ hτe using fun i => exists_similarity (v i) (hρ i)
  have hball : ∀ i w, τ i w ∈ closedBall (v i) (2 * ρ i) ↔ ‖w‖ ≤ 2 := fun i w => by
    rw [hτe, mem_closedBall, dist_self_add_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hρ i).le, mul_comm, mul_le_mul_iff_left₀ (hρ i)]
  have himage : ∀ i, τ i '' closedBall 0 2 = closedBall (v i) (2 * ρ i) := fun i => by
    ext z
    obtain ⟨w, rfl⟩ := (τ i).surjective z
    rw [(τ i).injective.mem_set_image, hball, mem_closedBall_zero_iff]
  obtain ⟨F, hF, hFi, hFo⟩ := exists_inCharts (r := 2) hτ
    (fun i j hij => by simpa only [himage] using hd hij)
    (fun i => isOrientedDiffeo_iff.2 (hg i)) fun i z hz => hg2 i z hz.le
  simp only [himage] at hFo
  refine ⟨F, hF, ⟨⋃ i, closedBall (v i) (2 * ρ i), iUnion_subset hk,
    isCompact_iUnion fun i => isCompact_closedBall _ _, fun z hz =>
      hFo z fun i hi => hz (mem_iUnion.2 ⟨i, hi⟩)⟩, fun z => ?_, fun i z hz => ?_⟩
  · by_cases hz : ∀ i, z ∉ closedBall (v i) (2 * ρ i)
    · rw [hFo z hz]
    · push Not at hz
      obtain ⟨i, hi⟩ := hz
      obtain ⟨w, rfl⟩ := (τ i).surjective z
      have hw := (hball i w).1 hi
      have hgw : ‖g i w‖ ≤ 2 := by
        by_contra! hlt
        exact hlt.not_ge (by rwa [(g i).injective (hg2 i _ hlt.le)])
      obtain ⟨m, hm, hgm⟩ := hgm i w
      rw [hFi i w hw, hS i _ hi, hS i _ ((hball i _).2 hgw), hτe, hτe,
        add_sub_cancel_left, add_sub_cancel_left, mul_mem_cone_iff (hρ i),
        mul_mem_cone_iff (hρ i), hgm, Complex.real_smul, mul_mem_cone_iff hm]
  · rw [← hτe, hFi i z (hz.trans one_le_two), hg1 i z hz, hτe, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, mul_div_cancel₀ _ (hρ i).ne']

namespace IsBoxSketch

/-- A diffeomorphism of the open box carries a sketch onto a drawing, and discs about the vertices
onto such discs. Vertical lines stay where they are. -/
theorem exists_isBoxDrawing [Finite ι] (h : IsBoxSketch X k v ρ S) :
    ∃ (u : List (ShadedPlanar.Slice ι)) (v' : ι → ℂ) (ρ' : ι → ℝ) (φ : ℂ ≃ₜ ℂ), IsOrientedDiffeo φ ∧
      IsInside k φ ∧ IsBoxDrawing X k u v' ρ' (φ '' S) ∧ (ShadedPlanar.discs u).Nodup ∧
        (∀ i, i ∈ ShadedPlanar.discs u) ∧
          (∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 → φ (v i + ρ i * z) = v' i + ρ' i * z) ∧
            ∀ x : ℝ, (∀ y : ℝ, (⟨x, y⟩ : ℂ) ∈ S) → ∀ y : ℝ, (⟨x, y⟩ : ℂ) ∈ φ '' S := by
  obtain ⟨δ, hδ, hδS⟩ := h.vertical
  set a : ℝ := ((k : ℝ) + 1) / 2 with ha
  obtain ⟨τ, hτd, hτ⟩ := exists_similarity (-a) one_pos
  simp only [Complex.ofReal_one, one_mul, neg_add_eq_sub] at hτ
  have hmem : ∀ z, z ∈ τ '' S ↔ z + a ∈ S := fun z => by
    obtain ⟨z, rfl⟩ := τ.surjective z
    rw [τ.injective.mem_set_image, hτ, sub_add_cancel]
  have hplace : ∀ z : ℂ, (∃ j < k, (z + a).re = (j : ℝ) + 1) ↔ z.re ∈ places k := fun z =>
    exists_congr fun j => and_congr_right fun _ => by
      rw [Complex.add_re, Complex.ofReal_re, eq_sub_iff_add_eq]
  obtain ⟨u, φ, hφ, hφv, hD, hu⟩ := exists_isDrawing_image (X := X) (S := τ '' S) (s := δ)
    (t := 1 - δ) (r := a) (A := places k) (B := places k) (v := fun i => v i - a)
    (τ.isClosed_image.2 h.isClosed) (fun z hz => by
      have h1 := h.re_mem _ ((hmem z).1 hz)
      rw [Complex.add_re, Complex.ofReal_re, ha, mem_Ioo] at h1
      rw [abs_lt]
      constructor <;> linarith)
    (fun z hz => by rw [hmem, hδS _ (.inl (by simpa using hz)), hplace])
    (fun z hz => by rw [hmem, hδS _ (.inr (by simpa using hz)), hplace])
    (fun i j hij => by
      by_contra hne
      have h1 := mem_closedBall_self (x := v i) (by linarith [h.pos i] : 0 ≤ 2 * ρ i)
      have h2 := mem_closedBall_self (x := v j) (by linarith [h.pos j] : 0 ≤ 2 * ρ j)
      exact disjoint_left.1 (h.disjoint hne) h1 (sub_left_injective hij ▸ h2))
    (fun i => by
      have h1 : Tendsto (fun w : ℂ => w + a) (𝓝 (v i - a)) (𝓝 (v i)) := by
        simpa using (tendsto_id (x := 𝓝 (v i - a))).add_const (a : ℂ)
      filter_upwards [h1.eventually_mem (closedBall_mem_nhds (v i) (by linarith [h.pos i] :
        0 < 2 * ρ i))] with w hw
      rw [hmem, h.mem_iff i _ hw, sub_sub_eq_add_sub])
    (fun z hz => by
      obtain ⟨z, hz, rfl⟩ := hz
      refine (h.curve z hz).imp (fun ⟨i, hi⟩ => ⟨i, by rw [hi, hτ]⟩) fun h1 => h1.image hτd)
  have hsymm : ∀ z, τ.symm z = z + a := fun z =>
    τ.symm_apply_eq.2 (by rw [hτ, add_sub_cancel_right])
  choose ε hε hεφ using fun i => Metric.eventually_nhds_iff_ball.1 (hφv i)
  have hr : ∀ i, ∃ r, 0 < r ∧ 2 * r < ε i ∧ r < ρ i := fun i => by
    obtain ⟨r, hr, hr'⟩ := exists_between (lt_min (half_pos (hε i)) (h.pos i))
    exact ⟨r, hr, by linarith [(lt_min_iff.1 hr').1], (lt_min_iff.1 hr').2⟩
  choose r hr hrε hrρ using hr
  obtain ⟨F, hF, hFk, hFS, hFv⟩ := exists_shrink h.pos h.subset h.disjoint h.mem_iff hr fun i => by
    linarith [hrρ i, h.pos i]
  have hψ : IsInside k ((τ.trans φ).trans τ.symm) := by
    obtain ⟨C, hC, hCs, hCφ⟩ := hφ.exists_isCompact
    refine ⟨τ.symm '' C, ?_, hC.image τ.symm.continuous, fun z hz => ?_⟩
    · rintro - ⟨z, hz, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hCs hz
      rw [abs_lt] at h1
      rw [mem_interior_standardBox, hsymm, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, add_zero]
      exact ⟨⟨by linarith, by linarith⟩, by linarith [hδ.1], by linarith [hδ.1]⟩
    · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hCφ, τ.symm_apply_apply]
      exact fun h1 => hz ⟨_, h1, τ.symm_apply_apply z⟩
  set ψ := (τ.trans φ).trans τ.symm with hψd
  have hψe : ∀ z, ψ z = φ (z - a) + a := fun z => by
    rw [hψd, Homeomorph.trans_apply, Homeomorph.trans_apply, hsymm, hτ]
  have hψv : ∀ i, ∀ z ∈ closedBall (ψ (v i)) (2 * r i),
      z - ψ (v i) + v i ∈ closedBall (v i) (2 * ρ i) ∧ ψ (z - ψ (v i) + v i) = z := fun i z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    constructor
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      linarith [hrρ i]
    · rw [hψe, hεφ, hψe]
      · ring
      · rw [mem_ball, dist_eq_norm, show z - ψ (v i) + v i - a - (v i - a) = z - ψ (v i) by ring]
        exact hz.trans_lt (hrε i)
  have hFS' : F '' S = S := by
    ext z
    obtain ⟨z, rfl⟩ := F.surjective z
    rw [F.injective.mem_set_image, hFS]
  have himage : (F.trans ψ) '' S = ψ '' S := by
    rw [show ⇑(F.trans ψ) = ψ ∘ F from rfl, image_comp, hFS']
  refine ⟨u, fun i => ψ (v i), r, F.trans ψ, isOrientedDiffeo_iff.2
    ((isOrientedDiffeo_iff.1 hF).trans (((isOrientedDiffeo_iff.1 hτd).trans
      (isOrientedDiffeo_iff.1 hφ.isOrientedDiffeo)).trans (isOrientedDiffeo_iff.1 hτd).symm)),
    hFk.trans hψ, himage ▸ ⟨⟨δ, hδ, ?_⟩, hr, fun i z hz => ?_, fun i j hij => ?_, fun i z hz => ?_⟩,
    hu.1, hu.2, fun i z hz => ?_, fun x hx y => ?_⟩
  · rw [← ha, show (fun z => z - (a : ℂ)) '' (ψ '' S) = φ '' (τ '' S) by
      simp only [← image_comp, Function.comp_def, hψe, hτ, add_sub_cancel_right]]
    simpa only [hψe, add_sub_cancel_right] using hD
  · obtain ⟨h1, h2⟩ := hψv i z hz
    rw [← h2, hψ.mem_interior_iff]
    exact h.subset i h1
  · refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨h1, h2⟩ := hψv i z hz
    obtain ⟨h3, h4⟩ := hψv j z hz'
    rw [← ψ.injective (h2.trans h4.symm)] at h3
    exact disjoint_left.1 (h.disjoint hij) h1 h3
  · obtain ⟨h1, h2⟩ := hψv i z hz
    rw [← h2, ψ.injective.mem_set_image, h.mem_iff i _ h1, h2, add_sub_cancel_right]
  · have h1 : ψ (v i) + r i * z ∈ closedBall (ψ (v i)) (2 * r i) := by
      rw [mem_closedBall, dist_self_add_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hr i).le]
      nlinarith [hr i]
    rw [Homeomorph.trans_apply, hFv i z hz, ← (hψv i _ h1).2, add_sub_cancel_left, add_comm (v i)]
  · obtain ⟨z, hz⟩ := ψ.surjective ⟨x, y⟩
    obtain rfl : z.re = x := by
      have h1 := congrArg Complex.re ((hψe z).symm.trans hz)
      rwa [Complex.add_re, hφ.re_apply, ← Complex.add_re, sub_add_cancel] at h1
    rw [himage]
    exact ⟨z, hx z.im, hz⟩

end IsBoxSketch

/-- A compact part of the open box keeps away from its upper and lower edge. -/
theorem exists_margin {C : Set ℂ} (hC : IsCompact C) (hCk : C ⊆ interior (standardBox k)) :
    ∃ ε ∈ Ioo (0 : ℝ) (1 / 2), ∀ z ∈ C, ε < z.im ∧ z.im < 1 - ε := by
  obtain ⟨ε, hε, hεC⟩ := hC.exists_cthickening_subset_open isOpen_interior hCk
  refine ⟨min ε (1 / 4), ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩, fun z hz => ?_⟩
  have h2 : ∀ t : ℝ, |t| ≤ ε → z + t * Complex.I ∈ interior (standardBox k) := fun t ht =>
    hεC (mem_cthickening_of_dist_le _ z _ _ hz (by
      rwa [dist_self_add_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]))
  have h3 := (mem_interior_standardBox.1 (h2 ε (abs_of_pos hε).le)).2.2
  have h4 := (mem_interior_standardBox.1 (h2 (-ε) (by rw [abs_neg, abs_of_pos hε]))).2.1
  simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im] at h3 h4
  constructor <;> linarith [min_le_left ε (1 / 4)]

/-- **The strings of a tangle are closed up to a sketch**, by rays in the discs and by vertical
lines outside the box. -/
theorem exists_isBoxSketch [Finite ι] {A : Set ℂ} (hA : IsClosed (A ∩ standardBox k))
    (hre : ∀ z ∈ A ∩ standardBox k, z.re ∈ Ioo (0 : ℝ) (k + 1))
    (hv : ∃ δ > 0, ∀ z ∈ standardBox k, z.im ≤ δ ∨ 1 - δ ≤ z.im →
      (z ∈ A ↔ ∃ j < k, z.re = (j : ℝ) + 1))
    (hρ : ∀ i, 0 < ρ i) (hsub : ∀ i, closedBall (v i) (2 * ρ i) ⊆ interior (standardBox k))
    (hd : Pairwise fun i j => Disjoint (closedBall (v i) (2 * ρ i)) (closedBall (v j) (2 * ρ j)))
    (hin : ∀ i, ∀ z ∈ closedBall (v i) (2 * ρ i) \ ball (v i) (ρ i),
      (z ∈ A ↔ z - v i ∈ cone (2 * (X i).2)))
    (hcurve : ∀ z ∈ A ∩ interior (standardBox k), (∀ i, z ∉ closedBall (v i) (ρ i)) →
      IsCurveAt A z) :
    ∃ S, IsBoxSketch X k v ρ S ∧ ∀ z ∈ standardBox k, (∀ i, z ∉ ball (v i) (ρ i)) →
      (z ∈ A ↔ z ∈ S) := by
  obtain ⟨δ, hδ, hδA⟩ := hv
  set S : Set ℂ := {z | (∃ i, z ∈ closedBall (v i) (ρ i) ∧ z - v i ∈ cone (2 * (X i).2)) ∨
    ((∀ i, z ∉ ball (v i) (ρ i)) ∧ z ∈ A ∩ standardBox k) ∨
    (z ∉ interior (standardBox k) ∧ ∃ j < k, z.re = (j : ℝ) + 1)} with hS
  have h2 : ∀ i, ball (v i) (ρ i) ⊆ closedBall (v i) (2 * ρ i) := fun i =>
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hρ i]))
  have h2' : ∀ i, closedBall (v i) (ρ i) ⊆ closedBall (v i) (2 * ρ i) := fun i =>
    closedBall_subset_closedBall (by linarith [hρ i])
  have hedge : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) (k + 1) → z ∉ interior (standardBox k) →
      z.im ≤ δ ∨ 1 - δ ≤ z.im := fun z hz hz' => by
    rw [mem_interior_standardBox] at hz'
    by_contra! h
    exact hz' ⟨hz, by linarith, by linarith⟩
  have hline : ∀ z : ℂ, (∃ j < k, z.re = (j : ℝ) + 1) → z.re ∈ Ioo (0 : ℝ) (k + 1) := by
    rintro z ⟨j, hj, hz⟩
    have h3 : (j : ℝ) < k := by exact_mod_cast hj
    rw [hz]
    exact ⟨by positivity, by linarith⟩
  have hout : ∀ z ∉ interior (standardBox k), (z ∈ S ↔ ∃ j < k, z.re = (j : ℝ) + 1) := by
    intro z hz
    refine ⟨?_, fun h => .inr (.inr ⟨hz, h⟩)⟩
    rintro (⟨i, hi, -⟩ | ⟨-, h⟩ | h)
    · exact absurd (hsub i (h2' i hi)) hz
    · exact (hδA z h.2 (hedge z (hre z h) hz)).1 h.1
    · exact h.2
  have hbox : ∀ z ∈ standardBox k, (∀ i, z ∉ ball (v i) (ρ i)) → (z ∈ A ↔ z ∈ S) := by
    intro z hz hz'
    refine ⟨fun h => .inr (.inl ⟨hz', h, hz⟩), ?_⟩
    rintro (⟨i, hi, h⟩ | ⟨-, h⟩ | ⟨h, h'⟩)
    · exact (hin i z ⟨h2' i hi, hz' i⟩).2 h
    · exact h.1
    · exact (hδA z hz (hedge z (hline z h') h)).2 h'
  have hdisc : ∀ i, ∀ z ∈ closedBall (v i) (2 * ρ i), (z ∈ S ↔ z - v i ∈ cone (2 * (X i).2)) := by
    intro i z hz
    have hij : ∀ j, z ∈ closedBall (v j) (2 * ρ j) → j = i := fun j hj =>
      by_contra fun h => disjoint_left.1 (hd h) hj hz
    by_cases hz' : z ∈ ball (v i) (ρ i)
    · refine ⟨?_, fun h => .inl ⟨i, ball_subset_closedBall hz', h⟩⟩
      rintro (⟨j, hj, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · exact hij j (h2' j hj) ▸ h
      · exact absurd hz' (h i)
      · exact absurd (hsub i hz) h
    · rw [← hbox z (interior_subset (hsub i hz)) fun j hj => hz' (hij j (h2 j hj) ▸ hj),
        hin i z ⟨hz, hz'⟩]
  have hfin : {x : ℝ | ∃ j < k, x = (j : ℝ) + 1}.Finite :=
    ((finite_lt_nat k).image fun j : ℕ => (j : ℝ) + 1).subset fun _ ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩
  obtain ⟨ε₀, hε₀, him₀⟩ := exists_margin
    (isCompact_iUnion fun i => isCompact_closedBall (v i) (ρ i))
    (iUnion_subset fun i => (h2' i).trans (hsub i))
  obtain ⟨ε, hε, hεε⟩ := exists_between (lt_min hδ hε₀.1)
  have hεδ : ε < δ := hεε.trans_le (min_le_left _ _)
  have hε2 : ε < 1 / 2 := (hεε.trans_le (min_le_right _ _)).trans hε₀.2
  have him : ∀ i, ∀ z ∈ closedBall (v i) (ρ i), ε < z.im ∧ z.im < 1 - ε := fun i z hz => by
    have h3 := him₀ z (mem_iUnion.2 ⟨i, hz⟩)
    constructor <;> linarith [hεε.trans_le (min_le_right _ _)]
  have hvert : ∀ z : ℂ, z.im ≤ ε ∨ 1 - ε ≤ z.im → (z ∈ S ↔ ∃ j < k, z.re = (j : ℝ) + 1) := by
    intro z hz
    by_cases hz' : z ∈ interior (standardBox k)
    · rw [← hbox z (interior_subset hz') fun i hi => ?_, hδA z (interior_subset hz')
        (hz.imp (fun h => by linarith) fun h => by linarith)]
      have h3 := him i z (ball_subset_closedBall hi)
      rcases hz with h | h <;> linarith
    · exact hout z hz'
  have hreS : ∀ z ∈ S, z.re ∈ Ioo (0 : ℝ) (k + 1) := by
    rintro z (⟨i, hi, -⟩ | ⟨-, h⟩ | ⟨-, h⟩)
    · exact (mem_interior_standardBox.1 (hsub i (h2' i hi))).1
    · exact hre z h
    · exact hline z h
  refine ⟨S, ⟨?_, hreS, ⟨ε, ⟨hε, hε2⟩, hvert⟩, hρ, hsub, hd, hdisc, fun z hz => ?_⟩, hbox⟩
  · have h3 : S = (⋃ i, closedBall (v i) (ρ i) ∩ {z | z - v i ∈ cone (2 * (X i).2)}) ∪
        ((⋂ i, (ball (v i) (ρ i))ᶜ) ∩ (A ∩ standardBox k) ∪
          (interior (standardBox k))ᶜ ∩ Complex.re ⁻¹' {x | ∃ j < k, x = (j : ℝ) + 1}) := by
      ext z
      simp [hS]
    rw [h3]
    exact (isClosed_iUnion_of_finite fun i => isClosed_closedBall.inter
      ((isClosed_cone _).preimage (continuous_sub_right (v i)))).union
      (((isClosed_iInter fun i => isOpen_ball.isClosed_compl).inter hA).union
        (isOpen_interior.isClosed_compl.inter (hfin.isClosed.preimage Complex.continuous_re)))
  · rw [or_iff_not_imp_left]
    intro hzv
    push Not at hzv
    by_cases h3 : ∃ i, z ∈ closedBall (v i) (ρ i)
    · obtain ⟨i, hi⟩ := h3
      exact isCurveAt_of_cone (eventually_of_mem (closedBall_mem_nhds_of_mem
        (closedBall_subset_ball (by linarith [hρ i]) hi)) fun a ha => hdisc i a ha) hz (hzv i)
    push Not at h3
    by_cases h4 : z.im < ε ∨ 1 - ε < z.im
    · refine isCurveAt_of_re_mem hfin ?_ hz
      filter_upwards [((isOpen_lt Complex.continuous_im continuous_const).union
        (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds h4] with a ha
      exact hvert a (ha.imp le_of_lt le_of_lt)
    · push Not at h4
      have h5 : z ∈ interior (standardBox k) :=
        mem_interior_standardBox.2 ⟨hreS z hz, hε.trans_le h4.1, by linarith [h4.2, hε]⟩
      have h6 : ∀ᶠ a in 𝓝 z, (a ∈ S ↔ a ∈ A) := by
        filter_upwards [isOpen_interior.mem_nhds h5,
          eventually_all.2 fun i => isClosed_closedBall.isOpen_compl.mem_nhds (h3 i)] with a ha ha'
        exact (hbox a (interior_subset ha) fun i hi => ha' i (ball_subset_closedBall hi)).symm
      exact (hcurve z ⟨h6.self_of_nhds.1 hz, h5⟩ h3).congr h6

end Checks.BoxTangle
