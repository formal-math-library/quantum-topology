/-
The signs that occur next to the rim of a sheet.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FingerPush
import Canon.Bridge.Proofs.Sutured.Hierarchy.ReachingRim

/-!
# Signs next to the rim

Next to a circle of the rim with a crossing both signs occur on both sides, in the components of
the edge off the rim.  A reaching rim puts the opposite sign on the pushing side of some circle
without crossings, as long as there is one.

## Main results

* `Canon.Sutured.Piece.IsCrossingSign.eventually_exists_sign`
* `Canon.Sutured.Piece.HasReachingRim.exists_pushable`
-/

noncomputable section

open Set Filter Function Topology Metric Module
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- Where a function has a derivative other than zero at a zero it takes both signs. -/
private theorem eventually_signs {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0) (h0 : g 0 = 0)
    (hne : g' ≠ 0) {b : ℝ} (hb : b ≠ 0) : ∃ᶠ t in 𝓝 0, b * g t < 0 := by
  have hsame : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < slope g 0 t * g' := by
    refine ((hasDerivAt_iff_tendsto_slope.1 hg).mul_const g').eventually
      (lt_mem_nhds (mul_self_pos.2 hne))
  have hval : ∀ t, slope g 0 t * t = g t := fun t => by
    rcases eq_or_ne t 0 with rfl | ht
    · simp [h0]
    · rw [slope_def_field, h0, sub_zero, sub_zero, div_mul_cancel₀ _ ht]
  rcases lt_or_gt_of_ne (mul_ne_zero hb hne) with hbg | hbg
  · refine ((hsame.filter_mono (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi 0) => ne_of_gt ht)).and
      self_mem_nhdsWithin).frequently.filter_mono nhdsWithin_le_nhds |>.mono fun t ht => ?_
    have h1 : 0 < g t * g' := by
      rw [← hval t, mul_right_comm]; exact mul_pos ht.1 ht.2
    by_contra hcon
    have hg0 : g t ≠ 0 := fun h => by simp [h] at h1
    nlinarith [mul_nonneg (not_lt.1 hcon) h1.le, mul_neg_of_neg_of_pos hbg (mul_self_pos.2 hg0)]
  · refine ((hsame.filter_mono (nhdsWithin_mono 0 fun t (ht : t ∈ Iio 0) => ne_of_lt ht)).and
      self_mem_nhdsWithin).frequently.filter_mono nhdsWithin_le_nhds |>.mono fun t ht => ?_
    have h1 : g t * g' < 0 := by
      rw [← hval t, mul_right_comm]; exact mul_neg_of_pos_of_neg ht.1 ht.2
    by_contra hcon
    have hg0 : g t ≠ 0 := fun h => by simp [h] at h1
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hcon) h1.le,
      mul_pos hbg (mul_self_pos.2 hg0)]

omit [IsManifold (𝓡 3) ∞ N] in
/-- Read in a chart, a sign whose differential reaches one on a vector takes both signs along the
line through it. -/
private theorem frequently_signs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : OpenPartialHomeomorph N E} (he : ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ e.symm e.target) {x : N}
    (hx : x ∈ e.source) {s : N → ℝ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (h0 : s x = 0) {u : E}
    (hu : fderiv ℝ (s ∘ e.symm) (e x) u ≠ 0) {b : ℝ} (hb : b ≠ 0) :
    ∃ᶠ t in 𝓝 (0 : ℝ), b * s (e.symm (e x + t • u)) < 0 := by
  have hd : HasFDerivAt (s ∘ e.symm) (fderiv ℝ (s ∘ e.symm) (e x)) (e x) :=
    (((hs.comp_contMDiffOn he).contDiffOn.contDiffAt
      (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => e x + t • u) u 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add (e x)
  exact eventually_signs (hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))
    (by simp [e.left_inv hx, h0]) hu hb

variable [T2Space N]

omit [T2Space N] in
/-- At a suture off the rim both signs occur in the component. -/
theorem IsCrossingSign.exists_sign_of_eq_zero (hφ : P.IsSheet φ) {s : N → ℝ}
    (hs : P.IsCrossingSign φ s) {z : N} (hz : z ∈ P.edge \ P.rim φ) (h0 : s z = 0) {b : ℝ}
    (hb : b ≠ 0) : ∃ w ∈ connectedComponentIn (P.edge \ P.rim φ) z, b * s w < 0 := by
  obtain ⟨e, R, hR, hzs, hball, hdisj, hfst, he, he', hcomp⟩ :=
    exists_edgeBall hφ.contMDiff.continuous hz
  have hmd : e.MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) :=
    ⟨he.mdifferentiableOn (by simp), he'.mdifferentiableOn (by simp)⟩
  have hpair : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, s y)) z :=
    ((P.isCompactSide.contMDiff.prodMk_space hs.contMDiff) z).mdifferentiableAt (by simp)
  obtain ⟨v, hv⟩ := hs.transverse z hz.1 h0 ((0 : ℝ), (1 : ℝ))
  obtain ⟨u, hu⟩ : ∃ u : ℝ × EuclideanSpace ℝ (Fin 2),
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) e.symm (e z) u = v :=
    hmd.symm.mfderiv_surjective (e.map_source hzs) v
  have hd2 : fderiv ℝ ((fun y => (P.height y, s y)) ∘ e.symm) (e z) u = ((0 : ℝ), (1 : ℝ)) :=
    (fderiv_comp_symm he' hzs hpair u).trans
      ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, s y)) z) hu).trans hv)
  have hsd : DifferentiableAt ℝ (s ∘ e.symm) (e z) :=
    (((hs.contMDiff.comp_contMDiffOn he').contDiffOn).contDiffAt
      (e.open_target.mem_nhds (e.map_source hzs))).differentiableAt (by simp)
  have heq : (fun y => (P.height y, s y)) ∘ e.symm =ᶠ[𝓝 (e z)]
      fun w => (w.1, (s ∘ e.symm) w) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hzs)] with w hw
    simp only [comp_apply, Prod.mk.injEq, and_true]
    rw [← hfst _ (e.map_target hw), e.right_inv hw]
  rw [heq.fderiv_eq, (hasFDerivAt_fst.prodMk hsd.hasFDerivAt).fderiv] at hd2
  obtain ⟨hu1, hu2⟩ := Prod.ext_iff.1 hd2
  have hu1' : u.1 = 0 := hu1
  have hu2' : fderiv ℝ (s ∘ e.symm) (e z) u = 1 := hu2
  have hc : ContinuousAt (fun t : ℝ => e z + t • u) 0 := by fun_prop
  have hb0 : e z + (0 : ℝ) • u ∈ ball (e z) R := by simpa using hR
  obtain ⟨t, hts, htb⟩ := ((frequently_signs he' hzs hs.contMDiff h0 (by rw [hu2']; norm_num)
    hb).and_eventually (hc.eventually_mem (isOpen_ball.mem_nhds hb0))).exists
  set w := e.symm (e z + t • u)
  have hws : w ∈ e.source := e.map_target (hball htb)
  have hew : e w = e z + t • u := e.right_inv (hball htb)
  have hwe : w ∈ P.edge := by
    show P.height w = 0
    rw [← hfst w hws, hew]
    simp [hu1', hfst z hzs, show P.height z = 0 from hz.1]
  refine ⟨w, ?_, hts⟩
  rw [hcomp z ⟨hzs, hz.1⟩ (mem_ball_self hR) w ⟨hws, hwe⟩ (hew ▸ htb)]
  exact mem_connectedComponentIn ⟨hwe, fun h => disjoint_left.1 hdisj hws h⟩

omit [T2Space N] in
/-- Next to a circle of the rim with a crossing every component of the edge off the rim has both
signs. -/
theorem IsCrossingSign.eventually_exists_sign (hφ : P.IsSheet φ) {s : N → ℝ}
    (hs : P.IsCrossingSign φ s) {r z : N} (hzr : z ∈ connectedComponentIn (P.rim φ) r)
    (h0 : s z = 0) {b : ℝ} (hb : b ≠ 0) :
    ∀ᶠ y in 𝓝[P.edge \ P.rim φ] r,
      ∃ w ∈ connectedComponentIn (P.edge \ P.rim φ) y, b * s w < 0 := by
  set F := P.edge \ P.rim φ
  let Q : N → Prop := fun p => ∀ᶠ y in 𝓝[F] p, ∃ w ∈ connectedComponentIn F y, b * s w < 0
  have hzrim : z ∈ P.rim φ := connectedComponentIn_subset _ _ hzr
  have hz : Q z := by
    obtain ⟨e, c, R, C, hzs, hez, -⟩ := hφ.exists_rimChart hzrim one_ne_zero univ_mem
    have hmd : e.MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) :=
      ⟨C.contMDiffOn.mdifferentiableOn (by simp), C.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
    set T : N → ℝ × ℝ × ℝ := fun y => (P.height y, s y, (φ y).im)
    have hT : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) T z :=
      ((P.isCompactSide.contMDiff.prodMk_space (hs.contMDiff.prodMk_space hφ.contMDiff_im)) z
        ).mdifferentiableAt (by simp)
    obtain ⟨v, hv⟩ := hs.crossing z hzrim h0 ((0 : ℝ), (1 : ℝ), (0 : ℝ))
    obtain ⟨u, hu⟩ : ∃ u : ℝ × ℝ × ℝ,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) e.symm (e z) u = v :=
      hmd.symm.mfderiv_surjective (e.map_source hzs) v
    have hd2 : fderiv ℝ (T ∘ e.symm) (e z) u = ((0 : ℝ), (1 : ℝ), (0 : ℝ)) :=
      (fderiv_comp_symm C.contMDiffOn_symm hzs hT u).trans
        ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) T z) hu).trans hv)
    have hsd : DifferentiableAt ℝ (s ∘ e.symm) (e z) :=
      (((hs.contMDiff.comp_contMDiffOn C.contMDiffOn_symm).contDiffOn).contDiffAt
        (e.open_target.mem_nhds (e.map_source hzs))).differentiableAt (by simp)
    have heq : T ∘ e.symm =ᶠ[𝓝 (e z)] fun w => (w.1, (s ∘ e.symm) w, w.2.1) := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hzs)] with w hw
      have h1 := C.fst_eq _ (e.map_target hw)
      have h2 := C.snd_eq _ (e.map_target hw)
      rw [e.right_inv hw] at h1 h2
      simp [T, h1, h2]
    have hsnd : HasFDerivAt (fun w : ℝ × ℝ × ℝ => w.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))) (e z) :=
      hasFDerivAt_fst.comp (e z) hasFDerivAt_snd
    rw [heq.fderiv_eq, (hasFDerivAt_fst.prodMk (hsd.hasFDerivAt.prodMk hsnd)).fderiv] at hd2
    obtain ⟨hu1, hu23⟩ := Prod.ext_iff.1 hd2
    obtain ⟨hu2, hu3⟩ := Prod.ext_iff.1 hu23
    have hu1' : u.1 = 0 := hu1
    have hu3' : u.2.1 = 0 := hu3
    have hu2' : fderiv ℝ (s ∘ e.symm) (e z) u = 1 := hu2
    have hline : ∀ t : ℝ, e z + t • u = ((0 : ℝ), (0 : ℝ), c + t * u.2.2) := fun t =>
      Prod.ext (by simp [hez, hu1']) (Prod.ext (by simp [hez, hu3']) (by simp [hez]))
    have hnear : ∀ b' : ℝ, b' ≠ 0 →
        ∃ η, |η - c| < R ∧ b' * s (e.symm ((0 : ℝ), (0 : ℝ), η)) < 0 := fun b' hb' => by
      have hc : ContinuousAt (fun t : ℝ => |t * u.2.2|) 0 := by fun_prop
      obtain ⟨t, hts, htR⟩ := ((frequently_signs C.contMDiffOn_symm hzs hs.contMDiff h0
        (by rw [hu2']; norm_num) hb').and_eventually
          (hc.eventually (gt_mem_nhds (by simpa using C.pos)))).exists
      exact ⟨c + t * u.2.2, by simpa using htR, hline t ▸ hts⟩
    obtain ⟨η₁, hη₁, hg₁⟩ := hnear 1 one_ne_zero
    obtain ⟨η₂, hη₂, hg₂⟩ := hnear (-1) (by norm_num)
    have hO : e.source ∩ e ⁻¹' ball ((0 : ℝ), (0 : ℝ), c) R ∈ 𝓝 z :=
      (e.isOpen_inter_preimage isOpen_ball).mem_nhds
        ⟨hzs, by rw [mem_preimage, hez]; exact mem_ball_self C.pos⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hO, self_mem_nhdsWithin] with y hy hyF
    exact C.exists_sign_beside hs.contMDiff.continuous hη₁ hη₂ hg₁ (by linarith) hb hy.1 hy.2 hyF
  have key : ∀ p ∈ connectedComponentIn (P.rim φ) r, ∀ q ∈ connectedComponentIn (P.rim φ) r,
      Q p → Q q := fun p hp q hq => isPreconnected_connectedComponentIn.induction₂'
    (fun p q => Q p → Q q)
    (fun r₀ hr₀ => by
      obtain ⟨O, hO, hrO, -, hiff, -, hside⟩ :=
        hφ.exists_rimBox (connectedComponentIn_subset _ _ hr₀) (U := univ) univ_mem
      have hmove : ∀ p ∈ O ∩ P.rim φ, ∀ q ∈ O ∩ P.rim φ, Q p → Q q := by
        intro p hp q hq hQ
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hq.1), self_mem_nhdsWithin]
          with y hy hyF
        set σ := (φ y).im
        have hσ : σ ≠ 0 := fun h => hyF.2 ((hiff y hy hyF.1).2 h)
        obtain ⟨hjoin, hclos⟩ := hside σ hσ
        have hmem : y ∈ O ∩ {y ∈ P.edge | 0 < σ * (φ y).im} :=
          ⟨hy, hyF.1, mul_self_pos.2 hσ⟩
        have hsub : O ∩ {y ∈ P.edge | 0 < σ * (φ y).im} ⊆ F := fun w hw =>
          ⟨hw.2.1, fun h => by simpa [(hiff w hw.1 hw.2.1).1 h] using hw.2.2⟩
        obtain ⟨y', ⟨hy'Q, hy'⟩⟩ := ((mem_closure_iff_frequently.1 (hclos hp)).and_eventually
          (eventually_nhdsWithin_iff.1 hQ)).exists
        obtain ⟨γ, hγ⟩ := hjoin y hmem y' hy'Q
        rw [connectedComponentIn_eq ((isPreconnected_range γ.continuous).subset_connectedComponentIn
          (show y ∈ range γ from ⟨0, γ.source⟩) (range_subset_iff.2 fun t => hsub (hγ t))
          ⟨1, γ.target⟩)]
        exact hy' (hsub hy'Q)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hrO), self_mem_nhdsWithin]
        with q hq hqr
      exact ⟨hmove r₀ ⟨hrO, connectedComponentIn_subset _ _ hr₀⟩ q
          ⟨hq, connectedComponentIn_subset _ _ hqr⟩,
        hmove q ⟨hq, connectedComponentIn_subset _ _ hqr⟩ r₀
          ⟨hrO, connectedComponentIn_subset _ _ hr₀⟩⟩)
    (fun _ _ _ _ _ _ h1 h2 h3 => h2 (h1 h3)) hp hq
  exact key z hzr r (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, hzr⟩)) hz

/-- **Where to push.** If some circles of a reaching rim have no crossing of `s`, which keeps the
signs of `P.sign` and equals it on those circles, then some such circle has on its pushing side
only components with the opposite sign. -/
theorem HasReachingRim.exists_pushable (hreach : P.HasReachingRim φ) (hφ : P.IsSheet φ)
    {s : N → ℝ} {U : Set N} (hm : P.IsFingerMove φ U P.sign s) (h0 : P.IsCrossingSign φ P.sign)
    (hkeep : ∀ x ∈ P.rim φ, (∀ y ∈ connectedComponentIn (P.rim φ) x, s y ≠ 0) →
      ∀ y ∈ connectedComponentIn (P.rim φ) x, s y = P.sign y)
    (hbad : ∃ x ∈ P.rim φ, ∀ y ∈ connectedComponentIn (P.rim φ) x, s y ≠ 0) :
    ∃ (x : N) (a : ℝ), (a = 1 ∨ a = -1) ∧ x ∈ P.rim φ ∧
      (∀ y ∈ connectedComponentIn (P.rim φ) x, 0 < a * s y) ∧
      ∀ᶠ y in 𝓝[{y ∈ P.edge | a * (φ y).im < 0}] x,
        ∃ w ∈ connectedComponentIn (P.edge \ P.rim φ) y, a * s w < 0 := by
  have hs := hm.isCrossingSign
  have hconst : ∀ x, ∀ (a : ℝ), (∀ y ∈ connectedComponentIn (P.rim φ) x, s y ≠ 0) →
      ∀ u ∈ connectedComponentIn (P.rim φ) x, 0 < a * s u →
        ∀ y ∈ connectedComponentIn (P.rim φ) x, 0 < a * s y := fun x a h u hu hau y hy => by
    by_contra hle
    obtain ⟨w, hw, hw0⟩ := isPreconnected_connectedComponentIn.intermediate_value hy hu
      ((continuous_const.mul hs.contMDiff.continuous).continuousOn (s := _))
      ⟨not_lt.1 hle, hau.le⟩
    exact h w hw ((mul_eq_zero.1 hw0).resolve_left fun ha => by simp [ha] at hau)
  obtain ⟨x₀, hx₀, hx₀'⟩ := hbad
  obtain ⟨a, ha, hax₀⟩ : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ 0 < a * s x₀ := by
    rcases lt_or_gt_of_ne (hx₀' x₀ (mem_connectedComponentIn hx₀)) with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  set W : Set N := {x ∈ P.rim φ | ∀ y ∈ connectedComponentIn (P.rim φ) x, 0 < a * s y}
  have hbox : ∀ x ∈ P.rim φ, ∃ O, IsOpen O ∧ x ∈ O ∧
      ∀ y ∈ O ∩ P.rim φ, (y ∈ W ↔ x ∈ W) := by
    intro x hx
    obtain ⟨O, hO, hxO, -, -, hpre, -⟩ := hφ.exists_rimBox hx (U := univ) univ_mem
    refine ⟨O, hO, hxO, fun y hy => ?_⟩
    have he : connectedComponentIn (P.rim φ) y = connectedComponentIn (P.rim φ) x :=
      (connectedComponentIn_eq
        (hpre.subset_connectedComponentIn ⟨hxO, hx⟩ inter_subset_right hy)).symm
    simp only [W, Set.mem_ofPred_eq, he, hy.2, hx, true_and]
  have hrimC : IsClosed (P.rim φ) := hφ.isCompact_rim.isClosed
  have hclosed : ∀ S ⊆ P.rim φ, (∀ x ∈ P.rim φ, x ∉ S → ∃ O, IsOpen O ∧ x ∈ O ∧
      Disjoint O S) → IsClosed S := fun S hS h => isClosed_of_closure_subset fun x hx => by
    by_contra hxS
    obtain ⟨O, hO, hxO, hd⟩ := h x (hrimC.closure_subset_iff.2 hS hx) hxS
    obtain ⟨y, hyO, hyS⟩ := mem_closure_iff.1 hx O hO hxO
    exact disjoint_left.1 hd hyO hyS
  have hWpart : P.IsRimPart φ W := by
    refine ⟨fun x hx => hx.1, hclosed W (fun x hx => hx.1) fun x hx hxW => ?_,
      hclosed _ Set.sdiff_subset fun x hx hxW => ?_⟩
    · obtain ⟨O, hO, hxO, hOW⟩ := hbox x hx
      exact ⟨O, hO, hxO, disjoint_left.2 fun y hy hyW => hxW ((hOW y ⟨hy, hyW.1⟩).1 hyW)⟩
    · obtain ⟨O, hO, hxO, hOW⟩ := hbox x hx
      exact ⟨O, hO, hxO, disjoint_left.2 fun y hy hy' =>
        hy'.2 ((hOW y ⟨hy, hy'.1⟩).2 (not_not.1 fun h => hxW ⟨hx, h⟩))⟩
  have hWsign : ∀ x ∈ W, 0 < a * P.sign x := fun x hx => by
    have h := hx.2 x (mem_connectedComponentIn hx.1)
    rwa [← hkeep x hx.1 (fun y hy h0 => by simpa [h0] using hx.2 y hy) x
      (mem_connectedComponentIn hx.1)]
  obtain ⟨x, hxW, hx⟩ := hreach a ha W hWpart
    ⟨x₀, hx₀, hconst x₀ a hx₀' x₀ (mem_connectedComponentIn hx₀) hax₀⟩ hWsign
  refine ⟨x, a, ha, hxW.1, hxW.2, ?_⟩
  filter_upwards [hx, self_mem_nhdsWithin] with y ⟨z, hz, γ, hγ⟩ hy
  have hyF : y ∈ P.edge \ P.rim φ := ⟨hy.1, fun h => by simpa [h.2] using hy.2⟩
  set g : ℝ → N := fun t => γ.extend t
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ {y ∈ P.edge | 0 ≤ a * P.sign y} \ W := fun t ht => by
    rw [show g t = γ ⟨t, ht⟩ from γ.extend_apply ht]; exact hγ _
  set S : Set ℝ := Icc (0 : ℝ) 1 ∩ g ⁻¹' P.rim φ
  have hsame : ∀ t ∈ Icc (0 : ℝ) 1, (∀ u ∈ Icc 0 t, g u ∉ P.rim φ) →
      connectedComponentIn (P.edge \ P.rim φ) (g t) =
        connectedComponentIn (P.edge \ P.rim φ) y := fun t ht h =>
    (connectedComponentIn_eq ((isPreconnected_Icc.image g (γ.continuous_extend.continuousOn : ContinuousOn g _)
      ).subset_connectedComponentIn (show y ∈ g '' Icc 0 t from ⟨0, left_mem_Icc.2 ht.1, by
        simp [g]⟩) (by
          rintro _ ⟨u, hu, rfl⟩
          exact ⟨(hg u ⟨hu.1, hu.2.trans ht.2⟩).1.1, h u hu⟩)
      ⟨t, right_mem_Icc.2 ht.1, rfl⟩)).symm
  by_cases hS : S.Nonempty
  · obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc.inter_right
      (hrimC.preimage γ.continuous_extend)).exists_isLeast hS
    have ht0pos : 0 < t₀ := lt_of_le_of_ne ht₀.1.1 fun h => hyF.2 (by
      have := ht₀.2; rw [mem_preimage, ← h] at this; simpa [g] using this)
    set r := g t₀
    have hr : r ∈ P.rim φ := ht₀.2
    obtain ⟨zr, hzr, hzr0⟩ : ∃ zr ∈ connectedComponentIn (P.rim φ) r, s zr = 0 := by
      by_contra h
      push Not at h
      refine (hg t₀ ht₀.1).2 ⟨hr, hconst r a h r (mem_connectedComponentIn hr) ?_⟩
      refine lt_of_le_of_ne ?_ (mul_ne_zero ha0 (h r (mem_connectedComponentIn hr))).symm
      rw [hkeep r hr h r (mem_connectedComponentIn hr)]
      exact (hg t₀ ht₀.1).1.2
    have hlim : Tendsto g (𝓝[<] t₀) (𝓝[P.edge \ P.rim φ] r) := tendsto_nhdsWithin_iff.2
      ⟨(γ.continuous_extend.tendsto t₀).mono_left nhdsWithin_le_nhds, by
        filter_upwards [Ioo_mem_nhdsLT ht0pos] with t ht
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans ht₀.1.2⟩
        exact ⟨(hg t htI).1.1, fun h => ht.2.not_ge (hmin ⟨htI, h⟩)⟩⟩
    obtain ⟨t, hts, ht⟩ :=
      ((hlim.eventually (hs.eventually_exists_sign hφ hzr hzr0 ha0)).and
        (Ioo_mem_nhdsLT ht0pos)).exists
    obtain ⟨w, hw, hwa⟩ := hts
    refine ⟨w, ?_, hwa⟩
    rwa [← hsame t ⟨ht.1.le, ht.2.le.trans ht₀.1.2⟩ fun u hu hur =>
      (hu.2.trans_lt ht.2).not_ge (hmin ⟨⟨hu.1, hu.2.trans (ht.2.le.trans ht₀.1.2)⟩, hur⟩)]
  · have h1 : ∀ u ∈ Icc (0 : ℝ) 1, g u ∉ P.rim φ := fun u hu h => hS ⟨u, hu, h⟩
    have hzF : z ∈ P.edge \ P.rim φ := ⟨hz.1, by simpa [g] using h1 1 (right_mem_Icc.2 zero_le_one)⟩
    obtain ⟨w, hw, hwa⟩ := hm.exists_sign z a (h0.exists_sign_of_eq_zero hφ hzF hz.2 ha0)
    refine ⟨w, ?_, hwa⟩
    have h := hsame 1 (right_mem_Icc.2 zero_le_one) h1
    rw [show g 1 = z by simp [g]] at h
    rwa [← h]

end Canon.Sutured.Piece
