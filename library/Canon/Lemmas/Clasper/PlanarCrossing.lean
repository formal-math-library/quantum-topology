/-
Maps of the edge between two disk-leaves that keep the real part and move the imaginary part within
the plane of height `0`.
-/
import Canon.Lemmas.Clasper.HalfTwistedEdge

/-!
# Moving a disk-leaf within its plane

The two disk-leaves of the edge lie in the plane of height `0` around the points `0` and `26/5`, in
which the periodic lines cross them.  A map that sends the point `x + i y` of a disk-leaf to
`x + i g(y)`, for a function `g` which vanishes at `0` and takes all values near `0`, need not be
injective, but its image crosses the periodic lines transversely in one point.

## Main results

* `ComplementaryLemmas.Clasper.exists_cubic_eq`: the odd cubics that are not zero are such functions.
* `ComplementaryLemmas.Clasper.exists_crossing_of_forall_eq`: the crossing of the image.
-/

open _root_.Clasper _root_.Clasper.TreeClasper Set
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.Clasper

/-- The centre of a disk-leaf of the edge, the point in which a line crosses it: `0` for the first
disk-leaf and `26/5` for the second. -/
def edgeCentre (d : Fin 2) : ℝ := 26 / 5 * (d : ℕ)

/-- The disk-leaves of the edge have the height `0`. -/
theorem fst_of_mem_diskLeaf {d : Fin 2} {p : ℝ × ℂ} (hp : p ∈ periodicEdge.diskLeaf d) :
    p.1 = 0 := by
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · have hD : periodicEdge.diskLeaf (0 : Fin 2) = stdDisc := Set.image_id _
    exact (hD ▸ hp : p ∈ stdDisc).1
  · have hD : periodicEdge.diskLeaf (1 : Fin 2) = stdFlip false '' stdDisc := rfl
    obtain ⟨q, hq, rfl⟩ := hD ▸ hp
    rw [stdFlip_false]
    exact hq.1

/-- The points of height `0` near its centre lie on a disk-leaf of the edge. -/
theorem mem_diskLeaf_of_norm_le (d : Fin 2) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ((0 : ℝ), (edgeCentre d : ℂ) + z) ∈ periodicEdge.diskLeaf d := by
  have key : ∀ z : ℂ, ‖z‖ ≤ 2 → ((0 : ℝ), z) ∈ stdDisc := fun z hz => by
    refine ⟨rfl, by linarith, fun k => (Complex.re_le_norm _).trans ?_⟩
    have hk : ‖slotDir k‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, RCLike.norm_conj, hk, one_mul]
    exact hz
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · have hD : periodicEdge.diskLeaf (0 : Fin 2) = stdDisc := Set.image_id _
    rw [hD]
    simpa [edgeCentre] using key z hz
  · have hD : periodicEdge.diskLeaf (1 : Fin 2) = stdFlip false '' stdDisc := rfl
    rw [hD]
    refine ⟨(0, -z), key (-z) (by rwa [norm_neg]), ?_⟩
    rw [stdFlip_false]
    simp [edgeCentre]

/-- A point of a disk-leaf of the edge whose real part is a multiple of `26/5` has the real part of
the centre. -/
theorem re_eq_of_mem_diskLeaf {d : Fin 2} {p : ℝ × ℂ} (hp : p ∈ periodicEdge.diskLeaf d) {n : ℤ}
    (hn : p.2.re = 26 / 5 * n) : p.2.re = edgeCentre d := by
  have habs : |p.2.re - edgeCentre d| ≤ 29 / 10 := by
    obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    · have hD : periodicEdge.diskLeaf (0 : Fin 2) = stdDisc := Set.image_id _
      simpa [edgeCentre] using (Complex.abs_re_le_norm p.2).trans (hD ▸ hp : p ∈ stdDisc).2.1
    · have hD : periodicEdge.diskLeaf (1 : Fin 2) = stdFlip false '' stdDisc := rfl
      obtain ⟨q, hq, rfl⟩ := hD ▸ hp
      have h3 := (Complex.abs_re_le_norm q.2).trans hq.2.1
      rw [stdFlip_false]
      have h4 : ((26 / 5 : ℂ) - q.2).re - edgeCentre (1 : Fin 2) = -q.2.re := by
        norm_num [Complex.sub_re, edgeCentre]
      show |((26 / 5 : ℂ) - q.2).re - edgeCentre (1 : Fin 2)| ≤ 29 / 10
      rwa [h4, abs_neg]
  unfold edgeCentre at habs ⊢
  rw [hn] at habs ⊢
  obtain ⟨h1, h2⟩ := abs_le.1 habs
  have h3 : ((n - (d : ℕ) : ℤ) : ℝ) < 1 := by
    push_cast
    linarith
  have h4 : (-1 : ℝ) < ((n - (d : ℕ) : ℤ) : ℝ) := by
    push_cast
    linarith
  have h5 : n - (d : ℕ) < 1 := by exact_mod_cast h3
  have h6 : -1 < n - (d : ℕ) := by exact_mod_cast h4
  have h7 : n = (d : ℕ) := by omega
  rw [h7]
  push_cast
  rfl

/-- An odd cubic `b ↦ α b + β b ^ 3` that is not zero takes all values near `0` on `[-1, 1]`. -/
theorem exists_cubic_eq {α β : ℝ} (h : α ≠ 0 ∨ β ≠ 0) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    ∀ c : ℝ, |c| ≤ ε → ∃ b : ℝ, |b| ≤ 1 ∧ α * b + β * b ^ 3 = c := by
  set g : ℝ → ℝ := fun b => α * b + β * b ^ 3 with hg
  obtain ⟨b₀, hb0, hb1, hne⟩ : ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ g b ≠ 0 := by
    by_contra! hcon
    have h1 : g 1 = 0 := hcon 1 zero_le_one le_rfl
    have h2 : g (1 / 2) = 0 := hcon (1 / 2) (by norm_num) (by norm_num)
    simp only [hg] at h1 h2
    rcases h with h | h <;> exact h (by linarith)
  refine ⟨min |g b₀| 1, lt_min (abs_pos.2 hne) one_pos, min_le_right _ _, fun c hc => ?_⟩
  have hodd : g (-b₀) = -g b₀ := by
    simp only [hg]
    ring
  have hcont : Continuous g := by
    simp only [hg]
    fun_prop
  have hmem : c ∈ uIcc (g (-b₀)) (g b₀) := by
    have h1 := abs_le.1 (hc.trans (min_le_left _ _))
    rw [hodd]
    rcases abs_cases (g b₀) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h2] at h1
    · exact Icc_subset_uIcc ⟨h1.1, h1.2⟩
    · exact Icc_subset_uIcc' ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨b, hb, hbc⟩ := intermediate_value_uIcc hcont.continuousOn hmem
  refine ⟨b, ?_, hbc⟩
  rw [uIcc_of_le (by linarith)] at hb
  exact abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Let the map `F` send the point `x + i y` of height `0` of a disk-leaf of the edge to the point
`x + i g(y)` of height `0`, where `g` vanishes at `0` and takes all values near `0` on `[-1, 1]`.
Then the image of the disk-leaf meets the periodic lines in one point, the image of a point around
which the disk-leaf is homeomorphic to an open subset of the plane, and around this point there are
coordinates in which the image of the disk-leaf is the plane of height `0` and the lines are the
vertical axis. -/
theorem exists_crossing_of_forall_eq {F : ℝ × ℂ → ℝ × ℂ} {g : ℝ → ℝ} {d : Fin 2}
    (hF : ∀ p ∈ periodicEdge.diskLeaf d, F p = (0, ⟨p.2.re, g p.2.im⟩)) (hg0 : g 0 = 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hεb : ∀ c : ℝ, |c| ≤ ε → ∃ b : ℝ, |b| ≤ 1 ∧ g b = c) :
    ∃ x, (∃ hx : x ∈ periodicEdge.diskLeaf d,
        ∃ e : OpenPartialHomeomorph (periodicEdge.diskLeaf d) ℂ,
          (⟨x, hx⟩ : periodicEdge.diskLeaf d) ∈ e.source) ∧
      F '' periodicEdge.diskLeaf d ∩ periodicLines = {F x} ∧
      ∃ κ : ℝ × ℂ → ℝ × ℂ, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ κ (Metric.ball 0 1) ∧
        InjOn κ (Metric.ball 0 1) ∧
        (∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1,
          Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) κ q)) ∧
        κ 0 = F x ∧
        ∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1,
          (κ q ∈ F '' periodicEdge.diskLeaf d ↔ q.1 = 0) ∧ (κ q ∈ periodicLines ↔ q.2 = 0) := by
  have hx : ((0 : ℝ), (edgeCentre d : ℂ)) ∈ periodicEdge.diskLeaf d := by
    simpa using mem_diskLeaf_of_norm_le d (z := 0) (by norm_num)
  have hxγ : ((0 : ℝ), (edgeCentre d : ℂ)) ∈ periodicLines := ⟨(d : ℕ), by simp [edgeCentre]⟩
  have hFx : F ((0 : ℝ), (edgeCentre d : ℂ)) = (0, (edgeCentre d : ℂ)) := by
    rw [hF _ hx]
    refine Prod.ext rfl (Complex.ext rfl ?_)
    simp [hg0]
  refine ⟨_, ⟨hx, periodicEdge.toGraphClasper.exists_openPartialHomeomorph_of_mem_inter
    d ⟨hx, hxγ⟩⟩, ?_, fun q => (q.1, (edgeCentre d : ℂ) + ε • q.2), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hFx]
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨_, hx, hFx⟩, hxγ⟩)
    rintro _ ⟨⟨z, hz, rfl⟩, n, hn⟩
    rw [hF z hz] at hn ⊢
    have h1 : z.2.re = 26 / 5 * n := by
      have := congrArg Complex.re hn
      norm_num [Complex.mul_re] at this
      exact this
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    · rw [Complex.ofReal_re]
      exact re_eq_of_mem_diskLeaf (p := z) hz h1
    · rw [congrArg Complex.im hn, Complex.ofReal_im]
      norm_num [Complex.mul_im]
  · have h : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1, (edgeCentre d : ℂ) + ε • q.2) :=
      contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.const_smul ε))
    exact h.contMDiff.contMDiffOn
  · intro q _ q' _ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h3 : (edgeCentre d : ℂ) + ε • q.2 = edgeCentre d + ε • q'.2 := h2
    exact Prod.ext h1 (smul_right_injective ℂ hε.ne' (add_left_cancel h3))
  · intro q _
    have hd : HasFDerivAt (fun q : ℝ × ℂ => (q.1, (edgeCentre d : ℂ) + ε • q.2))
        (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
          (ContinuousLinearEquiv.smulLeft (Units.mk0 ε hε.ne')) : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ) :
            (ℝ × ℂ) →L[ℝ] ℝ × ℂ) q := by
      refine (hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_smul ε).const_add _)).congr_fderiv ?_
      ext <;> simp
    rw [mfderiv_eq_fderiv, hd.fderiv]
    exact ContinuousLinearEquiv.bijective _
  · rw [hFx]
    simp
  · intro q hq
    have hq2 : ‖q.2‖ < 1 := (norm_snd_le q).trans_lt (mem_ball_zero_iff.1 hq)
    have hre : |ε * q.2.re| < 1 := by
      rw [abs_mul, abs_of_pos hε]
      exact (mul_le_of_le_one_left (abs_nonneg _) hε1).trans_lt
        ((Complex.abs_re_le_norm _).trans_lt hq2)
    constructor
    · constructor
      · rintro ⟨z, hz, hzq⟩
        rw [hF z hz] at hzq
        exact (congrArg Prod.fst hzq).symm
      · intro hq1
        obtain ⟨b, hb, hbc⟩ := hεb (ε * q.2.im) (by
          rw [abs_mul, abs_of_pos hε]
          exact mul_le_of_le_one_right hε.le ((Complex.abs_im_le_norm _).trans hq2.le))
        have hz : ((0 : ℝ), (edgeCentre d : ℂ) + (⟨ε * q.2.re, b⟩ : ℂ)) ∈
            periodicEdge.diskLeaf d := by
          refine mem_diskLeaf_of_norm_le d ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
          show |ε * q.2.re| + |b| ≤ 2
          linarith
        refine ⟨_, hz, ?_⟩
        rw [hF _ hz]
        refine Prod.ext hq1.symm (Complex.ext ?_ ?_)
        · simp
        · show g ((edgeCentre d : ℂ) + (⟨ε * q.2.re, b⟩ : ℂ)).im = _
          rw [Complex.add_im, Complex.ofReal_im, zero_add, hbc]
          simp
    · constructor
      · rintro ⟨n, hn⟩
        have hn' : (edgeCentre d : ℂ) + ε • q.2 = 26 / 5 * n := hn
        have h1 : edgeCentre d + ε * q.2.re = 26 / 5 * n := by
          have := congrArg Complex.re hn'
          norm_num [Complex.mul_re] at this
          exact this
        have h3 : n = (d : ℕ) := by
          obtain ⟨h4, h5⟩ := abs_lt.1 hre
          unfold edgeCentre at h1
          have h6 : ((n - (d : ℕ) : ℤ) : ℝ) < 1 := by
            push_cast
            linarith
          have h7 : (-1 : ℝ) < ((n - (d : ℕ) : ℤ) : ℝ) := by
            push_cast
            linarith
          have h8 : n - (d : ℕ) < 1 := by exact_mod_cast h6
          have h9 : -1 < n - (d : ℕ) := by exact_mod_cast h7
          omega
        have h4 : ε • q.2 = 0 := by
          have h5 : (edgeCentre d : ℂ) + ε • q.2 = edgeCentre d + 0 := by
            rw [hn', h3, edgeCentre]
            push_cast
            ring
          exact add_left_cancel h5
        exact (smul_eq_zero.1 h4).resolve_left hε.ne'
      · intro hq0
        exact ⟨(d : ℕ), by simp [hq0, edgeCentre]⟩

end ComplementaryLemmas.Clasper

end
