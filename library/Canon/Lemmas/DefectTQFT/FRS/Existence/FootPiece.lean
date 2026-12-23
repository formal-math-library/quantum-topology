/-
Pieces at the feet of a trivalent decomposition on the boundary.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.BoundaryStar
import Canon.Lemmas.DefectTQFT.FRS.Existence.Piece

/-!
# Pieces at feet

In the coordinates of a collar a star with three rays at a boundary point has two rays along the
boundary and one which leaves it at a positive angle.  A small square, tilted so that this ray and
the forward one cross its top and the backward one its bottom, is the coupon of a boundary vertex.

## Main results

* `DefectTQFT.Net.IsStar.exists_foot_rays`: the rays of a foot.
* `DefectTQFT.FRS.exists_piece_foot`: the pieces.
-/

open CategoryTheory MonoidalCategory Set Metric Filter
open RibbonGraphB (level outward unitSquare)
open scoped ContDiff Manifold Topology Real

noncomputable section

namespace DefectTQFT.Net

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {G : Set X}
  {D : Disc X}

/-- **The rays of a foot**: two along the boundary, and one inwards. -/
theorem IsStar.exists_foot_rays {θ : Fin 3 → ℝ → ℝ} (h : IsStar G D θ)
    (hG : (𝓡∂ 2).boundary X ⊆ G) (h0 : D.centre 0 = 0) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ jF jB jA : Fin 3, jF ≠ jB ∧ jA ≠ jF ∧ jA ≠ jB ∧
      (∀ ρ ∈ Icc 0 D.radius, dir (θ jF ρ) = !₂[0, s]) ∧
      (∀ ρ ∈ Icc 0 D.radius, dir (θ jB ρ) = !₂[0, -s]) ∧
      ∀ ρ ∈ Icc 0 D.radius, 0 < dir (θ jA ρ) 0 := by
  obtain ⟨jF, hF⟩ := h.exists_boundary_ray hG h0 hs
  obtain ⟨jB, hB⟩ := h.exists_boundary_ray hG h0 (w := -s) (hs.symm.imp (by rintro rfl; norm_num) (by rintro rfl; norm_num))
  have hne : jF ≠ jB := by
    rintro rfl
    have := congrArg (fun z : Plane => z 1)
      ((hF 0 (left_mem_Icc.2 D.radius_pos.le)).symm.trans (hB 0 (left_mem_Icc.2 D.radius_pos.le)))
    rcases hs with rfl | rfl <;> norm_num at this
  obtain ⟨jA, hA⟩ : ∃ j : Fin 3, j ≠ jF ∧ j ≠ jB :=
    (show ∀ a b : Fin 3, ∃ j : Fin 3, j ≠ a ∧ j ≠ b by decide) jF jB
  refine ⟨jF, jB, jA, hne, hA.1, hA.2, hF, hB, ?_⟩
  have hne0 : ∀ ρ ∈ Icc 0 D.radius, dir (θ jA ρ) 0 ≠ 0 := fun ρ hρ e => by
    have h1 : dir (θ jA ρ) 1 * dir (θ jA ρ) 1 = s * s := by
      have h2 : Real.cos (θ jA ρ) = 0 := e
      have h3 := Real.sin_sq_add_cos_sq (θ jA ρ)
      rw [h2] at h3
      show Real.sin _ * Real.sin _ = _
      rcases hs with rfl | rfl <;> nlinarith
    rcases mul_self_eq_mul_self_iff.1 h1 with h2 | h2
    · refine hA.1 (h.separated ρ hρ (Eq.trans ?_ (hF ρ hρ).symm))
      ext l
      fin_cases l
      exacts [e, h2]
    · refine hA.2 (h.separated ρ hρ (Eq.trans ?_ (hB ρ hρ).symm))
      ext l
      fin_cases l
      exacts [e, h2]
  have hnn : Icc 0 D.radius ⊆ {ρ | 0 ≤ dir (θ jA ρ) 0} := by
    refine (closure_Ioc D.radius_pos.ne).ge.trans (closure_minimal (fun ρ hρ => ?_)
      (isClosed_le continuous_const
        ((PiLp.continuous_apply 2 _ (0 : Fin 2)).comp (continuous_dir.comp (h.continuous jA)))))
    have hu := h.rays_subset_upper (mem_insert_of_mem _
      (mem_iUnion.2 ⟨jA, ρ, Ioc_subset_Icc_self hρ, rfl⟩))
    have hu' : (0 : ℝ) ≤ polar D.centre ρ (θ jA ρ) 0 := hu
    simp only [polar, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, zero_add] at hu'
    exact nonneg_of_mul_nonneg_right hu' hρ.1
  exact fun ρ hρ => (hnn hρ).lt_of_ne (hne0 ρ hρ).symm

end DefectTQFT.Net

universe w v u

namespace DefectTQFT.FRS

open Net (Plane dir polar)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

omit [RightRigidCategory C] in
/-- **Pieces at feet.** -/
theorem exists_piece_foot (c : BoundaryCollar X.carrier) {G : Set X.carrier} (hG : Net.IsNet G)
    {W₀ : Net.Disc X.carrier} {θ₀ : Fin 3 → ℝ → ℝ} (hstar : Net.IsStar G W₀ θ₀)
    (hq : W₀.centrePt ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt)
    {Nb : Set X.carrier} (hNb : Nb ∈ 𝓝 W₀.centrePt) :
    ∃ (W : Net.Disc X.carrier) (θ : Fin 3 → ℝ → ℝ)
      (P : Piece c G W.openPart ∅ W₀.centrePt W θ),
      W.centrePt = W₀.centrePt ∧ W.carrier ⊆ Nb ∧ Net.IsStar G W θ ∧
      ∀ j, W.rayCurve θ j (P.a j) ∉ (𝓡∂ 2).boundary X.carrier → P.out j = true := by
  classical
  set q := W₀.centrePt with hqdef
  obtain ⟨F, hF⟩ := exists_boundaryFrame c X.orientation hq.1
    (inter_mem hNb ((finite_range X.bdryPt).isClosed.isOpen_compl.mem_nhds hq.2))
  obtain ⟨θ, r₀, hr₀, hr₀R, hθ⟩ := hstar.exists_star_in F.disc F.centrePt_eq
  have hS₀ := hθ r₀ hr₀ hr₀R le_rfl
  obtain ⟨jF, jB, jA, hFB, hAF, hAB, hdF, hdB, hdA⟩ :=
    hS₀.exists_foot_rays hG.boundary_subset F.centre_zero F.sign_eq
  -- the slope of the ray inside
  obtain ⟨ρ₀, hρ₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0 : ℝ) r₀).Nonempty from nonempty_Icc.2 hr₀.le)
    ((PiLp.continuous_apply 2 _ (0 : Fin 2)).comp
      (Net.continuous_dir.comp (hS₀.continuous jA))).continuousOn
  set m := dir (θ jA ρ₀) 0 with hm
  have hm0 : 0 < m := hdA ρ₀ hρ₀
  set K := 2 / m with hK
  have hK0 : 0 < K := div_pos two_pos hm0
  set P : Fin 3 → ℝ → Plane := fun j => F.pushedRay (θ j) with hP
  have hP0 : ∀ j ρ, P j ρ 0 = 1 + ρ * dir (θ j ρ) 0 := fun j => F.pushedRay_zero (θ j)
  have hP1 : ∀ j ρ, P j ρ 1 = F.disc.centre 1 + ρ * dir (θ j ρ) 1 := fun j => F.pushedRay_one (θ j)
  set f : ℝ → ℝ := fun ρ => F.height K (P jA ρ) with hf
  have hfval : ∀ ρ, f ρ = ρ * (F.sign * dir (θ jA ρ) 1 + K * dir (θ jA ρ) 0) := fun ρ => by
    simp only [hf, BoundaryFrame.height, hP0, hP1]
    ring
  have hfge : ∀ ρ ∈ Icc 0 r₀, ρ ≤ f ρ := fun ρ hρ => by
    rw [hfval]
    refine le_mul_of_one_le_right hρ.1 ?_
    have h1 : m ≤ dir (θ jA ρ) 0 := hmin hρ
    have h2 := (mul_le_mul_of_nonneg_left h1 hK0.le)
    rw [hK, div_mul_cancel₀ _ hm0.ne'] at h2
    have h3 : |F.sign * dir (θ jA ρ) 1| ≤ 1 := by
      rw [abs_mul, F.abs_sign, one_mul]
      exact abs_dir_le _ _
    linarith [(abs_le.1 h3).1]
  have hPs : ∀ j, ContDiffOn ℝ ∞ (P j) (Icc 0 r₀) := fun j =>
    (Net.contDiffOn_polar (hS₀.smooth j) _).add contDiffOn_const
  have hfs : ContDiffOn ℝ ∞ f (Icc 0 r₀) := by
    have h1 := (contDiffOn_piLp 2).1 (hPs jA)
    exact (contDiffOn_const.mul ((h1 1).sub contDiffOn_const)).add
      (contDiffOn_const.mul ((h1 0).sub contDiffOn_const))
  have hdf0 : 1 ≤ derivWithin f (Icc 0 r₀) 0 := by
    have h0I : (0 : ℝ) ∈ Icc 0 r₀ := left_mem_Icc.2 hr₀.le
    have hd := hasDerivWithinAt_iff_tendsto_slope.1
      ((hfs.differentiableOn (by simp) 0 h0I).hasDerivWithinAt)
    have hne : (𝓝[Icc 0 r₀ \ {0}] (0 : ℝ)).NeBot := by
      rw [Icc_sdiff_left]
      exact left_nhdsWithin_Ioc_neBot hr₀
    refine ge_of_tendsto hd (eventually_nhdsWithin_of_forall fun ρ hρ => ?_)
    rw [slope_def_field, show f 0 = 0 by rw [hfval, zero_mul], sub_zero, sub_zero,
      one_le_div ((hρ.1.1).lt_of_ne fun e => hρ.2 e.symm)]
    exact hfge ρ hρ.1
  obtain ⟨r, hr, hrr₀, hmono⟩ : ∃ r, 0 < r ∧ r ≤ r₀ ∧
      ∀ ρ ∈ Icc 0 r, 0 < derivWithin f (Icc 0 r₀) ρ := by
    have hc := (hfs.continuousOn_derivWithin (uniqueDiffOn_Icc hr₀) (by simp))
      0 (left_mem_Icc.2 hr₀.le)
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.1
      (hc.preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds (zero_lt_one.trans_le hdf0)))
    refine ⟨min (ε / 2) r₀, lt_min (half_pos hε) hr₀, min_le_right _ _, fun ρ hρ => hεsub
      ⟨?_, hρ.1, hρ.2.trans (min_le_right _ _)⟩⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hρ.1]
    linarith [hρ.2.trans (min_le_left (ε / 2) r₀)]
  have hrI : Icc 0 r ⊆ Icc 0 r₀ := Icc_subset_Icc_right hrr₀
  have hrR : r ≤ F.disc.radius := hrr₀.trans hr₀R
  have hfm : StrictMonoOn f (Icc 0 r) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 r)
    (hfs.continuousOn.mono hrI)
    (fun ρ hρ => ((hfs.differentiableOn (by simp) ρ
      (hrI (interior_subset hρ))).hasDerivWithinAt).mono (interior_subset.trans hrI))
    fun ρ hρ => hmono ρ (interior_subset hρ)
  set W := F.disc.shrink r hr hrR with hW
  have hS : Net.IsStar G W θ := hθ r hr hrR hrr₀
  set L := r / (8 + 4 * K) with hL
  have hL0 : 0 < L := by positivity
  have hLr : (3 + 2 * K) * L < r := by
    rw [hL, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have hLr' : L < r := lt_of_le_of_lt (le_mul_of_one_le_left hL0.le (by linarith)) hLr
  obtain ⟨aA, haA, hfaA⟩ : ∃ a ∈ Ioo 0 r, f a = L :=
    intermediate_value_Ioo hr.le (hfs.continuousOn.mono hrI)
      ⟨by rw [hfval, zero_mul]; exact hL0, hLr'.trans_le (hfge r (hrI (right_mem_Icc.2 hr.le)))⟩
  have haAL : aA ≤ L := hfaA ▸ hfge aA (hrI (Ioo_subset_Icc_self haA))
  set a : Fin 3 → ℝ := fun j => if j = jA then aA else L with ha
  have ha_mem : ∀ j, a j ∈ Ioo 0 r := fun j => by
    simp only [ha]
    split_ifs
    exacts [haA, ⟨hL0, hLr'⟩]
  have hthree : ∀ j, j = jF ∨ j = jB ∨ j = jA :=
    (show ∀ a b c : Fin 3, a ≠ b → c ≠ a → c ≠ b → ∀ j, j = a ∨ j = b ∨ j = c by decide)
      jF jB jA hFB hAF hAB
  -- the rays in the coordinates
  have hPF : ∀ ρ ∈ Icc 0 r₀, P jF ρ = !₂[1, F.disc.centre 1 + ρ * F.sign] := fun ρ hρ => by
    exact F.pushedRay_of_line (hdF ρ hρ)
  have hPB : ∀ ρ ∈ Icc 0 r₀, P jB ρ = !₂[1, F.disc.centre 1 - ρ * F.sign] := fun ρ hρ => by
    rw [sub_eq_add_neg, ← mul_neg]
    exact F.pushedRay_of_line (hdB ρ hρ)
  have hheight : ∀ ρ ∈ Icc 0 r₀, F.height K (P jF ρ) = ρ ∧ F.height K (P jB ρ) = -ρ :=
    fun ρ hρ => by
      simp only [hPF ρ hρ, hPB ρ hρ, BoundaryFrame.height, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_self, mul_zero, add_zero]
      constructor
      · linear_combination ρ * F.sign_mul_self
      · linear_combination -ρ * F.sign_mul_self
  have hinside : ∀ j, ∀ ρ ∈ Icc 0 (a j), P j ρ ∈ F.square K L '' unitSquare ∧
      (ρ < a j → |P j ρ 0 - 1| < 2 * L ∧ |F.height K (P j ρ)| < L) := by
    intro j ρ hρ
    have hρr : ρ ∈ Icc 0 r := ⟨hρ.1, hρ.2.trans (ha_mem j).2.le⟩
    have hρL : ρ ≤ L := hρ.2.trans (by simp only [ha]; split_ifs; exacts [haAL, le_rfl])
    have h0 : |P j ρ 0 - 1| ≤ ρ := by
      rw [hP0, add_sub_cancel_left, abs_mul, abs_of_nonneg hρ.1]
      exact mul_le_of_le_one_right hρ.1 (abs_dir_le _ _)
    have h1 : |F.height K (P j ρ)| ≤ L ∧ (ρ < a j → |F.height K (P j ρ)| < L) := by
      rcases hthree j with rfl | rfl | rfl
      · rw [(hheight ρ (hrI hρr)).1, abs_of_nonneg hρ.1]
        exact ⟨hρL, fun h => by simpa [ha, hAF.symm] using h⟩
      · rw [(hheight ρ (hrI hρr)).2, abs_neg, abs_of_nonneg hρ.1]
        exact ⟨hρL, fun h => by simpa [ha, hAB.symm] using h⟩
      · have haj : a j = aA := if_pos rfl
        have hnn : 0 ≤ f ρ := hρ.1.trans (hfge ρ (hrI hρr))
        show |f ρ| ≤ L ∧ (ρ < a j → |f ρ| < L)
        rw [abs_of_nonneg hnn, ← hfaA]
        exact ⟨hfm.monotoneOn hρr (Ioo_subset_Icc_self haA) (haj ▸ hρ.2),
          fun h => hfm hρr (Ioo_subset_Icc_self haA) (haj ▸ h)⟩
    exact ⟨(F.mem_square_iff hL0).2 ⟨h0.trans (by linarith), h1.1⟩,
      fun h => ⟨h0.trans_lt (by linarith), h1.2 h⟩⟩
  have hout : ∀ j, ∀ ρ ∈ Icc 0 r, |F.height K (P j ρ)| ≤ L → ρ ≤ a j := by
    intro j ρ hρ h
    rcases hthree j with rfl | rfl | rfl
    · rw [(hheight ρ (hrI hρ)).1, abs_of_nonneg hρ.1] at h
      simpa [ha, hAF.symm] using h
    · rw [(hheight ρ (hrI hρ)).2, abs_neg, abs_of_nonneg hρ.1] at h
      simpa [ha, hAB.symm] using h
    · rw [show a j = aA from if_pos rfl, ← hfm.le_iff_le hρ (Ioo_subset_Icc_self haA), hfaA]
      exact (le_abs_self _).trans h
  set Φ := F.disc.coord.symm with hΦ
  have hray : ∀ j, ∀ ρ ∈ Icc 0 r, c.push (W.rayCurve θ j ρ) = Φ (P j ρ) := fun j ρ hρ =>
    F.push_rayCurve hS j hρ
  -- the velocities
  set vz : Fin 3 → Plane := fun j => derivWithin (P j) (Icc 0 r) (a j) with hvz
  have hconst : ∀ j (d : ℝ), (∀ ρ ∈ Icc 0 r, P j ρ = !₂[1, F.disc.centre 1 + ρ * d]) →
      vz j = !₂[0, d] := by
    intro j d he
    rw [hvz]
    refine (derivWithin_congr he (he _ (Ioo_subset_Icc_self (ha_mem j)))).trans ?_
    have hd : HasDerivWithinAt (fun ρ => !₂[(1 : ℝ), F.disc.centre 1 + ρ * d]) !₂[0, d]
        (Icc 0 r) (a j) := by
      rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
      intro i
      fin_cases i
      · refine ((hasDerivWithinAt_const (a j) (Icc 0 r) (1 : ℝ)).hasFDerivWithinAt.congr_fderiv ?_)
        ext
        simp
      · refine ((((hasDerivWithinAt_id (a j) (Icc 0 r)).mul_const d).const_add
          (F.disc.centre 1)).hasFDerivWithinAt.congr_fderiv ?_)
        ext
        simp
    exact hd.derivWithin (uniqueDiffOn_Icc hr _ (Ioo_subset_Icc_self (ha_mem j)))
  have hvF : vz jF = !₂[0, F.sign] := hconst jF _ fun ρ hρ => hPF ρ (hrI hρ)
  have hvB : vz jB = !₂[0, -F.sign] := hconst jB _ fun ρ hρ => by
    rw [hPB ρ (hrI hρ), mul_neg, ← sub_eq_add_neg]
  have hvA : 0 < F.sign * vz jA 1 + K * vz jA 0 := by
    have hI := Ioo_subset_Icc_self (ha_mem jA)
    have hPd := ((hPs jA).mono hrI).differentiableOn (by simp) _ hI |>.hasDerivWithinAt
    have h2 := fun i => (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt
      (a jA) hPd
    have h1 : HasDerivWithinAt f (F.sign * vz jA 1 + K * vz jA 0) (Icc 0 r) (a jA) :=
      (((h2 1).sub_const (F.disc.centre 1)).const_mul F.sign).add
        (((h2 0).sub_const 1).const_mul K)
    have hu := uniqueDiffOn_Icc hr (a jA) hI
    rw [hu.eq_deriv (Icc 0 r) h1
      (((hfs.differentiableOn (by simp) _ (hrI hI)).hasDerivWithinAt).mono hrI)]
    exact hmono _ hI
  -- the part
  set M := (X.segmentLabel ⟨q, hq⟩).X with hM
  set kd : CouponKind X := .boundaryVertex ⟨q, hq⟩ with hkd
  set out : Fin 3 → Bool := fun j => decide (j ≠ jB) with houtdef
  set col : Fin 3 → C := fun j => if j = jA then A else M with hcol
  have hstrip : ∀ j, ∀ ρ ∈ Icc 0 (a j), P j ρ ∈ strip F.disc := fun j ρ hρ => by
    obtain ⟨p, hp, he⟩ := (hinside j ρ hρ).1
    exact he ▸ F.square_mem_strip hK0.le hL0 hLr hrR hp
  have hplace : ∀ j, ∀ top : Bool, F.height K (P j (a j)) = L * outward top →
      P j (a j) = affineSquare (F.corner K L) (F.base K L) (F.rise L)
        ((1 - (P j (a j) 0 - 1) / (2 * L)) / 2, level top) := fun j top hh => by
    have hl : level top = (1 + F.height K (P j (a j)) / L) / 2 := by
      rw [hh, mul_div_cancel_left₀ _ hL0.ne']
      cases top <;> simp [level, outward]
    rw [hl]
    exact (F.square_places hL0 _).symm
  have hxF : (1 - (P jF (a jF) 0 - 1) / (2 * L)) / 2 = 1 / 2 := by
    rw [hPF _ (hrI (Ioo_subset_Icc_self (ha_mem jF)))]
    simp
  have hxB : (1 - (P jB (a jB) 0 - 1) / (2 * L)) / 2 = 1 / 2 := by
    rw [hPB _ (hrI (Ioo_subset_Icc_self (ha_mem jB)))]
    simp
  have haF : a jF = L := if_neg hAF.symm
  have haB : a jB = L := if_neg hAB.symm
  have haA' : a jA = aA := if_pos rfl
  have hxA : (1 - (P jA (a jA) 0 - 1) / (2 * L)) / 2 ∈ Ioo (0 : ℝ) (1 / 2) := by
    rw [haA', hP0, add_sub_cancel_left]
    have h1 := hdA aA (hrI (Ioo_subset_Icc_self haA))
    have h3 : aA * dir (θ jA aA) 0 / (2 * L) < 1 := by
      rw [div_lt_one (by positivity)]
      have := mul_le_of_le_one_right haA.1.le (abs_le.1 (abs_dir_le (θ jA aA) 0)).2
      linarith
    have h4 : 0 < aA * dir (θ jA aA) 0 / (2 * L) := by
      have := haA.1
      positivity
    constructor <;> linarith
  set Lp : PlanePart X (strip F.disc) (-F.sign) 3 (fun j => P j (a j)) vz out col :=
    { Coupon := Unit
      Inner := Empty
      colour := Empty.elim
      kind := fun _ => kd
      corner := fun _ => F.corner K L
      base := fun _ => F.base K L
      height := fun _ => F.rise L
      core := Empty.elim
      legs := fun _ t => if t then [.inr jA, .inr jF] else [.inr jB]
      morph := fun _ => kd.morphism
      morph_left := fun _ => by
        simp [hkd, hM, hcol, hAB.symm, CouponKind.morphism, RibbonGraphB.tensorList]
      morph_right := fun _ => by
        simp [hkd, hM, hcol, hAF.symm, CouponKind.morphism, RibbonGraphB.tensorList]
      positive := fun _ => F.area_pos hL0
      square_mem := fun _ => F.square_mem_strip hK0.le hL0 hLr hrR
      square_disjoint := fun d d' hne => absurd (Subsingleton.elim d d') hne
      core_smooth := fun e => e.elim
      core_mem := fun e => e.elim
      core_regular := fun e => e.elim
      core_injective := fun e => e.elim
      core_square := fun e => e.elim
      pt_mem := fun j => hstrip j (a j) ⟨(ha_mem j).1.le, le_rfl⟩
      core_pt := fun e => e.elim
      legs_nodup := fun _ t => by cases t <;> simp [hAF]
      legs_unique := fun d d' _ _ _ _ => Subsingleton.elim d d'
      legs_out := fun _ t j hj => by
        cases t <;> simp at hj
        · simp [houtdef, hj]
        · rcases hj with rfl | rfl <;> simp [houtdef, hAB, hFB]
      slot_leg := fun j => ⟨(), by
        rcases hthree j with rfl | rfl | rfl <;> simp [houtdef, hAB, hFB]⟩
      legs_attached := fun _ t => by
        cases t
        · refine ⟨[1 / 2], by simp [List.sortedLT_iff_pairwise], by norm_num, ?_⟩
          refine List.Forall₂.cons ⟨?_, F.leavesSide hL0 ?_⟩ List.Forall₂.nil
          · rw [← hxB]
            exact hplace jB false (by
              rw [haB, (hheight L (hrI ⟨hL0.le, hLr'.le⟩)).2]
              simp [outward])
          · simp [hvB, outward, F.sign_mul_self]
        · refine ⟨[(1 - (P jA (a jA) 0 - 1) / (2 * L)) / 2, 1 / 2],
            by simp [List.sortedLT_iff_pairwise]; linarith [hxA.2],
            by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl)
               exacts [⟨hxA.1, by linarith [hxA.2]⟩, ⟨by norm_num, by norm_num⟩], ?_⟩
          refine List.Forall₂.cons ⟨?_, F.leavesSide hL0 ?_⟩
            (List.Forall₂.cons ⟨?_, F.leavesSide hL0 ?_⟩ List.Forall₂.nil)
          · exact hplace jA true (by rw [haA']; simp only [outward]; simpa using hfaA)
          · simpa [outward] using hvA
          · rw [← hxF]
            exact hplace jF true (by
              rw [haF, (hheight L (hrI ⟨hL0.le, hLr'.le⟩)).1]
              simp [outward])
          · simp [hvF, outward, F.sign_mul_self] } with hLp
  set part := Lp.toLocalPart F.drawing (fun z hz p p' h => (F.positive z hz p p').2 h)
    (fun _ p hp => F.square_interior hK0.le hL0 hLr hrR hp) with hpart
  have hplaque : ∀ d : part.Coupon, part.plaque d = Φ ∘ F.square K L := fun _ => rfl
  have himage : part.image = (Φ ∘ F.square K L) '' unitSquare := by
    have : IsEmpty part.Inner := inferInstanceAs (IsEmpty Empty)
    have : Nonempty part.Coupon := ⟨()⟩
    rw [LocalPart.image, iUnion_of_empty (fun e : part.Inner => part.core e '' Icc (0 : ℝ) 1),
      union_empty, iUnion_congr fun d => congrArg (· '' unitSquare) (hplaque d), iUnion_const]
  have hWq : W.centrePt = q := F.centrePt_eq
  have hWNb : W.carrier ⊆ Nb ∩ (range X.bdryPt)ᶜ :=
    (F.disc.carrier_shrink_subset _ _).trans hF
  have hbd : ∀ j, ∀ ρ ∈ Icc 0 r,
      W.rayCurve θ j ρ ∈ (𝓡∂ 2).boundary X.carrier ↔ ρ = 0 ∨ j ≠ jA := fun j ρ hρ => by
    rw [F.rayCurve_mem_boundary_iff hS j hρ]
    rcases hthree j with rfl | rfl | rfl
    · simp [hdF ρ (hrI hρ), hAF.symm]
    · simp [hdB ρ (hrI hρ), hAB.symm]
    · have := (hdA ρ (hrI hρ)).ne'
      simp [-Net.dir_zero_apply, this]
  have hbd' : ∀ j, W.rayCurve θ j (a j) ∈ (𝓡∂ 2).boundary X.carrier ↔ j ≠ jA := fun j => by
    rw [hbd j _ (Ioo_subset_Icc_self (ha_mem j))]
    simp [(ha_mem j).1.ne']
  have hlabel : ∀ j, j ≠ jA → ∀ y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt),
      y.1 = W.rayCurve θ j (a j) → X.segmentLabel y = X.segmentLabel ⟨q, hq⟩ := by
    intro j hj y hy
    have hmem : ∀ ρ ∈ Icc 0 r,
        W.rayCurve θ j ρ ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt := fun ρ hρ =>
      ⟨(hbd j ρ hρ).2 (Or.inr hj), (hWNb (hS.rayCurve_mem hρ).2).2⟩
    set g : Icc (0 : ℝ) r → ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt) := fun ρ =>
      ⟨W.rayCurve θ j ρ, hmem ρ ρ.2⟩
    have hgc : Continuous g :=
      ((hS.continuousOn_rayCurve j).domRestrict).subtype_mk _
    have : PreconnectedSpace (Icc (0 : ℝ) r) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    have h0 : g ⟨0, left_mem_Icc.2 hr.le⟩ = ⟨q, hq⟩ := Subtype.ext <| by
      show W.rayCurve θ j 0 = q
      rw [← hWq]
      simp [Net.Disc.rayCurve, Net.Disc.centrePt, polar]
    rw [← h0, show y = g ⟨a j, Ioo_subset_Icc_self (ha_mem j)⟩ from Subtype.ext hy]
    exact (X.isLocallyConstant_segmentLabel.comp_continuous hgc).apply_eq_of_preconnectedSpace _ _
  refine ⟨W, θ, {
    a := a
    pt := fun j => Φ (P j (a j))
    vec := fun j => drawDeriv Φ (strip F.disc) (P j (a j)) (vz j)
    out := out
    col := col
    part := part
    a_mem := ha_mem
    pt_eq := fun j => (hray j _ (Ioo_subset_Icc_self (ha_mem j))).symm
    vec_eq := fun j => ⟨1, one_pos, ?_⟩
    col_interior := fun j hj => if_pos (by_contra fun h => hj ((hbd' j).2 h))
    col_boundary := ?_
    out_boundary := ?_
    image_subset := himage ▸ F.image_square_subset hK0.le hL0 hLr hrR
    meet := ?_
    covered := fun j ρ hρ => Or.inl ⟨(), by
      obtain ⟨p, hp, he⟩ := (hinside j ρ hρ).1
      exact ⟨p, hp, (congrArg Φ he).trans
        (hray j ρ ⟨hρ.1, hρ.2.trans (ha_mem j).2.le⟩).symm⟩⟩
    shapes := fun d => ⟨?_, ?_, rfl⟩
    top_slot := ?_
    top_inner := fun d i e => e.elim
    bottom_slot := ?_
    line_bottom := fun d _ => ⟨jB, rfl, (hbd' jB).2 hAB.symm⟩
    free := fun e => e.elim
    inner := fun e => e.elim
    crosses := fun d _ => ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      (F.crosses hK0.le hL0 hLr hrR).1, fun y hy => ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
    deeper := fun d hd => absurd (Or.inl ⟨_, rfl⟩) hd
    collar := fun b hb => absurd ⟨b, hb⟩ hq.2
    bulk_at := fun b d h => by rcases h with h | h <;> exact absurd h (by simp [hkd, part, Lp,
      PlanePart.toLocalPart])
    bulkField := fun b hb => hb.elim
    pair := fun b hb => hb.elim
    boundaryField_at := fun b d h => absurd h (by simp [hkd, part, Lp, PlanePart.toLocalPart])
    boundaryField := fun b hb => absurd ⟨b, hb⟩ hq.2
    fills := fun d => ?_ }, hWq, hWNb.trans inter_subset_left, hS, fun j hj => ?_⟩
  · rw [one_smul]
    exact F.velocity_rayCurve hS j (ha_mem j) (hstrip j _ ⟨(ha_mem j).1.le, le_rfl⟩) (by
      rw [hP0]
      have : 0 ≤ dir (θ j (a j)) 0 := by
        rcases hthree j with rfl | rfl | rfl
        · simp [hdF _ (hrI (Ioo_subset_Icc_self (ha_mem _)))]
        · simp [hdB _ (hrI (Ioo_subset_Icc_self (ha_mem _)))]
        · exact (hdA _ (hrI (Ioo_subset_Icc_self (ha_mem _)))).le
      have := (ha_mem j).1
      positivity)
  · intro j y hy
    have hj : j ≠ jA := (hbd' j).1 (hy ▸ y.2.1)
    simp only [hcol]
    rw [if_neg hj, hlabel j hj y hy]
  · intro j hj v hv
    have hj' := (hbd' j).1 hj
    have hz := hstrip j (a j) ⟨(ha_mem j).1.le, le_rfl⟩
    rcases hthree j with rfl | rfl | rfl
    · exact F.forward hz (by simp [hvF]) (by simp [hvF, houtdef, hFB, F.sign_mul_self]) v hv
    · exact F.forward hz (by simp [hvB]) (by simp [hvB, houtdef, F.sign_mul_self]) v hv
    · exact absurd rfl hj'
  · intro y hy hyi
    rw [himage] at hyi
    exact (F.meet_square hS hK0.le hL0 hLr hy hyi).imp id fun ⟨j, ρ, hρ, he, hh⟩ =>
      ⟨j, ρ, ⟨hρ.1, hout j ρ (Ioc_subset_Icc_self hρ) hh⟩, he⟩
  · simp [hkd, hM, hcol, hAB.symm, part, Lp, PlanePart.toLocalPart, CouponKind.bottom]
  · simp [hkd, hM, hcol, hAF.symm, part, Lp, PlanePart.toLocalPart, CouponKind.top]
  · intro d i j hi
    change ([Sum.inr jA, Sum.inr jF] : List (Empty ⊕ Fin 3))[i]? = some (Sum.inr j) at hi
    rcases i with _ | _ | i <;> simp at hi
    · subst hi
      exact ⟨⟨fun _ h => (hbd' jA).1 h rfl, fun _ => trivial⟩, by simp [hkd, part, Lp,
        PlanePart.toLocalPart]⟩
    · subst hi
      refine ⟨⟨fun h => absurd h ?_, fun h => absurd ((hbd' jF).2 hAF.symm) h⟩, ?_⟩ <;>
        simp [hkd, part, Lp, PlanePart.toLocalPart, CouponKind.RunsToEdge]
  · intro j hj
    obtain rfl : j = jB := by simpa [houtdef] using hj
    exact ⟨(), fun _ => ⟨Or.inl ⟨_, rfl⟩, rfl⟩, fun h => absurd ((hbd' j).2 hAB.symm) h⟩
  · obtain rfl : y = ⟨q, hq⟩ := by simpa [hkd, part, Lp, PlanePart.toLocalPart, eq_comm] using hy
    exact (F.crosses hK0.le hL0 hLr hrR).2
  · rw [hplaque]
    exact F.fills_star hS hK0.le hL0 hLr hG.boundary_subset a fun j ρ hρ hh hne =>
      (hout j ρ (Ioc_subset_Icc_self hρ) hh).eq_of_not_lt fun hlt =>
        hne ((hinside j ρ ⟨hρ.1.le, hlt.le⟩).2 hlt)
  · have : j = jA := by_contra fun h => hj ((hbd' j).2 h)
    simp [houtdef, this, hAB]

end DefectTQFT.FRS

end
