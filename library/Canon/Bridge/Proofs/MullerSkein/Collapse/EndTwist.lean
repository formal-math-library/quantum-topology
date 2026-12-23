/-
Twists about a boundary point which fix the boundary.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.MullerSkein.EndGerm
import Canon.Lemmas.Analysis.HalfPolarPush
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Twists about a boundary point which fix the boundary

In a box at a boundary point the twist towards the slope `0`, cut off within a width of the
boundary which may tend to `0` at the point, extends by the identity to a family of homeomorphisms
of the surface. They fix the boundary and are smooth and orientation-preserving off the
point. On a curve whose slope keeps twice the width away from `±1` they are the pushes of its
germ, so the last one makes the curve transverse to the boundary.

## Main definitions and results

* `Canon.MarkedSurface.BoundaryBox.endTwist`: the twists;
* `continuous_endTwist`, `contMDiffOn_endTwist`, `bijective_endTwist`, `preservesAt_endTwist`:
  they are such homeomorphisms;
* `Canon.MarkedSurface.BoundaryBox.EndGerm.endTwist_eq_push`: on the curve they are its pushes.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface.BoundaryBox

variable {S : MarkedSurface} {p : S.carrier} (B : BoundaryBox S p) {w : ℝ → ℝ} {ρ : ℝ}

open EndGerm (amount)

open scoped Classical in
/-- The twist about the point towards the slope `0` inside the radius `ρ`, cut off within the
width `w`, at the time `u`. -/
def endTwist (w : ℝ → ℝ) (ρ u : ℝ) (x : S.carrier) : S.carrier :=
  if x ∈ B.nbhd then B.point (HalfPolar.push (fun r => amount ρ (u, r)) w (B.coord x)) else x

/-- Outside the box nothing moves. -/
lemma endTwist_of_notMem (w : ℝ → ℝ) (ρ u : ℝ) {x : S.carrier} (hx : x ∉ B.nbhd) :
    B.endTwist w ρ u x = x :=
  if_neg hx

lemma coord_eq_zero_iff {x : S.carrier} (hx : x ∈ B.nbhd) : B.coord x = 0 ↔ x = p :=
  ⟨fun h => by rw [← B.point_coord x hx, h, B.point_zero], fun h => h ▸ B.coord_self⟩

lemma coord_mem_halfDomain {x : S.carrier} (hx : x ∈ B.nbhd) (hne : x ≠ p) :
    B.coord x ∈ HalfPolar.domain :=
  HalfPolar.mem_domain (B.coord_nonneg x hx) fun h => hne ((B.coord_eq_zero_iff hx).1 h)

lemma amount_mem_Ico (ρ : ℝ) (x : ℝ × ℝ) : amount ρ x ∈ Ico (0 : ℝ) 1 :=
  ⟨(EndGerm.amount_mem ρ x).1, (EndGerm.amount_mem ρ x).2.trans_lt (by norm_num)⟩

variable (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
include hρ hρ1

lemma push_mem_image (w : ℝ → ℝ) (u : ℝ) {x : S.carrier} (hx : x ∈ B.nbhd) :
    HalfPolar.push (fun r => amount ρ (u, r)) w (B.coord x) ∈ B.coord '' B.nbhd := by
  rcases eq_or_ne x p with rfl | hne
  · rw [B.coord_self, HalfPolar.push_zero]
    exact ⟨x, hx, B.coord_self⟩
  by_cases hr : ρ ≤ ‖B.coord x‖
  · rw [HalfPolar.push_of_eq_zero (B.coord_mem_halfDomain hx hne)
      (EndGerm.amount_of_le hρ u hr)]
    exact mem_image_of_mem _ hx
  · refine B.mem_image _ (HalfPolar.push_apply_zero_nonneg
      (Ico_subset_Icc_self (amount_mem_Ico ρ _)) (B.coord_nonneg x hx)) fun i => ?_
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans (by rw [HalfPolar.norm_push]; linarith [not_le.1 hr])

/-- In the box the twist is given by its coordinates. -/
lemma coord_endTwist (w : ℝ → ℝ) (u : ℝ) {x : S.carrier} (hx : x ∈ B.nbhd) :
    B.endTwist w ρ u x ∈ B.nbhd ∧ B.coord (B.endTwist w ρ u x) =
      HalfPolar.push (fun r => amount ρ (u, r)) w (B.coord x) := by
  rw [endTwist, if_pos hx]
  exact B.point_mem (B.push_mem_image hρ hρ1 w u hx)

/-- The point stays. -/
lemma endTwist_self (w : ℝ → ℝ) (u : ℝ) : B.endTwist w ρ u p = p := by
  obtain ⟨h, h'⟩ := B.coord_endTwist hρ hρ1 w u B.mem_nbhd
  rw [B.coord_self, HalfPolar.push_zero] at h'
  exact (B.coord_eq_zero_iff h).1 h'

omit hρ1 in
/-- At the radius and beyond nothing moves. -/
lemma endTwist_of_le (w : ℝ → ℝ) (u : ℝ) {x : S.carrier}
    (h : x ∈ B.nbhd → ρ ≤ ‖B.coord x‖) : B.endTwist w ρ u x = x := by
  by_cases hx : x ∈ B.nbhd
  · have hne : x ≠ p := fun e => by
      have := h hx
      rw [e, B.coord_self, norm_zero] at this
      linarith
    rw [endTwist, if_pos hx, HalfPolar.push_of_eq_zero (B.coord_mem_halfDomain hx hne)
      (EndGerm.amount_of_le hρ u (h hx)), B.point_coord x hx]
  · exact B.endTwist_of_notMem w ρ u hx

/-- At time `0` nothing moves. -/
lemma endTwist_time_zero (w : ℝ → ℝ) (x : S.carrier) : B.endTwist w ρ 0 x = x := by
  rcases eq_or_ne x p with rfl | hne
  · exact B.endTwist_self hρ hρ1 w 0
  by_cases hx : x ∈ B.nbhd
  · rw [endTwist, if_pos hx, HalfPolar.push_of_eq_zero (B.coord_mem_halfDomain hx hne)
      (by simp [amount]), B.point_coord x hx]
  · exact B.endTwist_of_notMem w ρ 0 hx

omit hρ in
/-- The support is compact. -/
lemma isCompact_support : IsCompact {x | x ∈ B.nbhd ∧ ‖B.coord x‖ ≤ ρ} := by
  set K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ ∩ {v | 0 ≤ v 0} with hK
  have hKi : K ⊆ B.coord '' B.nbhd := fun v hv => B.mem_image v hv.2 fun i => by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans
      ((mem_closedBall_zero_iff.1 hv.1).trans (by linarith))
  have e : {x | x ∈ B.nbhd ∧ ‖B.coord x‖ ≤ ρ} = B.point '' K := by
    ext x
    constructor
    · rintro ⟨hx, hr⟩
      exact ⟨B.coord x, ⟨mem_closedBall_zero_iff.2 hr, B.coord_nonneg x hx⟩, B.point_coord x hx⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨h, h'⟩ := B.point_mem (hKi hv)
      exact ⟨h, by rw [h']; exact mem_closedBall_zero_iff.1 hv.1⟩
  rw [e]
  exact ((isCompact_closedBall 0 ρ).inter_right (isClosed_le continuous_const
    (PiLp.continuous_apply 2 _ 0))).image_of_continuousOn
        (B.contMDiffOn_point.continuousOn.mono hKi)

/-- Near a point off the support nothing moves. -/
lemma eventually_endTwist_eq (w : ℝ → ℝ) {x : S.carrier}
    (hx : ¬(x ∈ B.nbhd ∧ ‖B.coord x‖ ≤ ρ)) : ∀ᶠ y in 𝓝 x, ∀ u, B.endTwist w ρ u y = y := by
  filter_upwards [(B.isCompact_support hρ1).isClosed.isOpen_compl.mem_nhds hx] with y hy u
  exact B.endTwist_of_le hρ w u fun h => le_of_lt (not_le.1 fun h' => hy ⟨h, h'⟩)

variable (hw : ContDiffOn ℝ ∞ w (Ioi 0)) (hw0 : ∀ r, 0 < r → 0 < w r)
include hw hw0

omit hw in
/-- The boundary stays. -/
lemma endTwist_of_mem_boundary (u : ℝ) {x : S.carrier} (hx : x ∈ S.boundary) :
    B.endTwist w ρ u x = x := by
  rcases eq_or_ne x p with rfl | hne
  · exact B.endTwist_self hρ hρ1 w u
  by_cases hn : x ∈ B.nbhd
  · rw [endTwist, if_pos hn, HalfPolar.push_of_apply_zero_eq_zero
      (hw0 _ (norm_pos_iff.2 (HalfPolar.ne_zero (B.coord_mem_halfDomain hn hne))))
      ((B.coord_zero_iff x hn).2 hx), B.point_coord x hn]
  · exact B.endTwist_of_notMem w ρ u hn

omit hw in
/-- The twist is a bijection. -/
lemma bijective_endTwist (u : ℝ) : Function.Bijective (B.endTwist w ρ u) := by
  have hmem : ∀ x, B.endTwist w ρ u x ∈ B.nbhd → x ∈ B.nbhd := fun x hx => by
    by_contra hn
    rw [B.endTwist_of_notMem w ρ u hn] at hx
    exact hn hx
  refine ⟨fun x y e => ?_, fun y => ?_⟩
  · by_cases hx : x ∈ B.nbhd
    · obtain ⟨hx', hcx⟩ := B.coord_endTwist hρ hρ1 w u hx
      have hy : y ∈ B.nbhd := hmem y (e ▸ hx')
      obtain ⟨-, hcy⟩ := B.coord_endTwist hρ hρ1 w u hy
      rw [← B.point_coord x hx, ← B.point_coord y hy,
        HalfPolar.injOn_push (fun r => amount_mem_Ico ρ (u, r)) hw0 (B.coord_nonneg x hx)
          (B.coord_nonneg y hy) (hcx.symm.trans ((congrArg B.coord e).trans hcy))]
    · have hy : y ∉ B.nbhd := fun hy => hx (hmem x (e ▸ (B.coord_endTwist hρ hρ1 w u hy).1))
      rwa [B.endTwist_of_notMem w ρ u hx, B.endTwist_of_notMem w ρ u hy] at e
  · by_cases hy : y ∈ B.nbhd ∧ ‖B.coord y‖ < ρ
    · obtain ⟨v, hv, e⟩ := HalfPolar.exists_push_eq (fun r => amount_mem_Ico ρ (u, r)) hw0
        (B.coord_nonneg y hy.1)
      have hvn : ‖v‖ = ‖B.coord y‖ := by rw [← e, HalfPolar.norm_push]
      have hvi : v ∈ B.coord '' B.nbhd := B.mem_image v hv fun i => by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le _ i).trans (by rw [hvn]; linarith [hy.2])
      obtain ⟨hn, hc⟩ := B.point_mem hvi
      refine ⟨B.point v, ?_⟩
      rw [endTwist, if_pos hn, hc, e, B.point_coord y hy.1]
    · exact ⟨y, B.endTwist_of_le hρ w u fun h => le_of_not_gt fun h' => hy ⟨h, h'⟩⟩

/-- The twists are jointly smooth off the point. -/
lemma contMDiffOn_endTwist :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.carrier => B.endTwist w ρ q.1 q.2)
      {q | q.2 ≠ p} := by
  rintro ⟨u, x⟩ hx
  by_cases hn : x ∈ B.nbhd
  · set U : Set (ℝ × S.carrier) := {q | q.2 ∈ B.nbhd ∧ q.2 ≠ p}
    have hU : IsOpen U := ((B.isOpen_nbhd.inter isOpen_compl_singleton).preimage continuous_snd)
    have hc : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞
        (fun q : ℝ × S.carrier => (q.1, B.coord q.2)) U :=
      contMDiffOn_fst.prodMk_space (B.contMDiffOn_coord.comp contMDiffOn_snd fun q hq => hq.1)
    have hP : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞
        (fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
          HalfPolar.push (fun r => amount ρ (z.1, r)) w z.2) (univ ×ˢ HalfPolar.domain) :=
      contMDiffOn_iff_contDiffOn.2
        (HalfPolar.contDiffOn_push (EndGerm.contDiff_amount ρ) hw hw0)
    have hsub : U ⊆ (fun q : ℝ × S.carrier => (q.1, B.coord q.2)) ⁻¹'
        (univ ×ˢ HalfPolar.domain) :=
      fun q hq => mk_mem_prod (mem_univ _) (B.coord_mem_halfDomain hq.1 hq.2)
    have hp := hP.comp hc hsub
    refine ((B.contMDiffOn_point.comp hp fun q hq => B.push_mem_image hρ hρ1 w q.1 hq.1).congr
      fun q hq => if_pos hq.1).contMDiffAt (hU.mem_nhds ⟨hn, hx⟩) |>.contMDiffWithinAt
  · refine (contMDiff_snd.contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [continuous_snd.continuousAt.eventually
      (B.eventually_endTwist_eq hρ hρ1 w (x := x) fun h => hn h.1)] with q hq
    exact hq q.1

/-- The twists are jointly continuous. -/
lemma continuous_endTwist : Continuous fun q : ℝ × S.carrier => B.endTwist w ρ q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨u, x⟩ => ?_
  rcases ne_or_eq x p with hx | rfl
  · exact ((B.contMDiffOn_endTwist hρ hρ1 hw hw0).contMDiffAt
      ((isOpen_compl_singleton.preimage continuous_snd).mem_nhds hx)).continuousAt
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B.coord '' B.nbhd := ⟨x, B.mem_nbhd, B.coord_self⟩
  have hn : ∀ᶠ q in 𝓝 (u, x), q.2 ∈ B.nbhd :=
    continuous_snd.continuousAt.eventually (B.isOpen_nbhd.mem_nhds B.mem_nbhd)
  have hlim : Tendsto (fun q : ℝ × S.carrier =>
      HalfPolar.push (fun r => amount ρ (q.1, r)) w (B.coord q.2)) (𝓝 (u, x))
      (𝓝[B.coord '' B.nbhd] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_zero_iff_norm_tendsto_zero.2 ?_,
      hn.mono fun q hq => B.push_mem_image hρ hρ1 w q.1 hq⟩
    simp only [HalfPolar.norm_push]
    have h1 : Tendsto B.coord (𝓝 x) (𝓝 0) := by
      have := B.contMDiffOn_coord.continuousOn.continuousAt (B.isOpen_nbhd.mem_nhds B.mem_nbhd)
      rwa [ContinuousAt, B.coord_self] at this
    exact tendsto_norm_zero.comp (h1.comp (continuous_snd.tendsto' (u, x) x rfl))
  have hp := ((B.contMDiffOn_point.continuousOn 0 h0).tendsto.comp hlim)
  rw [B.point_zero] at hp
  show Tendsto _ _ (𝓝 (B.endTwist w ρ u x))
  rw [B.endTwist_self hρ hρ1 w u]
  exact hp.congr' (hn.mono fun q hq => (if_pos hq).symm)

/-- Off the point a twist preserves the orientation. -/
lemma preservesAt_endTwist (u : ℝ) {x : S.carrier} (hx : x ≠ p) :
    (_root_.Manifold.Orientation.ofOther S.orientation).PreservesAt
      (_root_.Manifold.Orientation.ofOther S.orientation) (B.endTwist w ρ u) x := by
  by_cases hn : x ∈ B.nbhd
  swap
  · exact (_root_.Manifold.Orientation.preservesAt_id _ x).congr_of_eventuallyEq
      ((B.eventually_endTwist_eq hρ hρ1 w fun h => hn h.1).mono fun y hy => (hy u).symm)
  obtain ⟨hn', hc⟩ := B.coord_endTwist hρ hρ1 w u hn
  set f := B.endTwist w ρ u with hf
  set g := HalfPolar.push (fun r => amount ρ (u, r)) w with hg
  have hdom := B.coord_mem_halfDomain hn hx
  have hcd : ∀ y ∈ B.nbhd, MDifferentiableAt (𝓡∂ 2) (𝓡 2) B.coord y := fun y hy =>
    (B.contMDiffOn_coord.contMDiffAt (B.isOpen_nbhd.mem_nhds hy)).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f x := by
    have h1 : ContMDiffAt (𝓡∂ 2) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞ (fun y : S.carrier => (u, y)) x :=
      contMDiffAt_const.prodMk contMDiffAt_id
    exact (((B.contMDiffOn_endTwist hρ hρ1 hw hw0).contMDiffAt
      ((isOpen_compl_singleton.preimage continuous_snd).mem_nhds hx)).comp x h1
        ).mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt (𝓡 2) (𝓡 2) g (B.coord x) := by
    have := ((HalfPolar.contDiffOn_push (EndGerm.contDiff_amount ρ) hw hw0).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
        fun y (hy : y ∈ HalfPolar.domain) => ⟨mem_univ u, hy⟩).contDiffAt
      (HalfPolar.isOpen_domain.mem_nhds hdom)
    exact (this.differentiableAt (by simp)).mdifferentiableAt
  set L := fderiv ℝ g (B.coord x) with hL
  have hdet : 0 < L.det := HalfPolar.det_fderiv_push_pos (EndGerm.contDiff_amount ρ)
    (amount_mem_Ico ρ) (fun r => by simp [amount]) hw hw0 u hdom
  have hD : ∀ v, differential (𝓡∂ 2) (𝓡 2) B.coord (f x) (differential (𝓡∂ 2) (𝓡∂ 2) f x v) =
      L (differential (𝓡∂ 2) (𝓡 2) B.coord x v) := fun v => by
    have he : B.coord ∘ f =ᶠ[𝓝 x] g ∘ B.coord := by
      filter_upwards [B.isOpen_nbhd.mem_nhds hn] with y hy
      exact (B.coord_endTwist hρ hρ1 w u hy).2
    have h1 := mfderiv_comp x (hcd _ hn') hfd
    rw [he.mfderiv_eq, mfderiv_comp x hgd (hcd x hn)] at h1
    have h2 := DFunLike.congr_fun h1 v
    rw [mfderiv_eq_fderiv] at h2
    exact h2.symm
  refine (_root_.Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 ⟨rfl, fun v => ?_⟩
  set a := v (Fin.cast finrank_euclideanSpace_fin.symm 0)
  set b := v (Fin.cast finrank_euclideanSpace_fin.symm 1)
  have hv : v = fun i => ![a, b] (Fin.cast finrank_euclideanSpace_fin i) := funext fun i => by
    obtain ⟨j, rfl⟩ := (finCongr finrank_euclideanSpace_fin.symm).surjective i
    fin_cases j <;> rfl
  have hAv : Canon.frameMap (differential (𝓡∂ 2) (𝓡∂ 2) f x).toLinearMap rfl v =
      fun i => ![differential (𝓡∂ 2) (𝓡∂ 2) f x a, differential (𝓡∂ 2) (𝓡∂ 2) f x b]
        (Fin.cast finrank_euclideanSpace_fin i) := funext fun i => by
    obtain ⟨j, rfl⟩ := (finCongr finrank_euclideanSpace_fin.symm).surjective i
    fin_cases j <;> rfl
  rw [hAv]
  conv_lhs => rw [hv]
  refine (B.isPositiveFrame_iff x hn a b).trans
    (Iff.trans ?_ (B.isPositiveFrame_iff (f x) hn' _ _).symm)
  rw [hD, hD]
  set c := differential (𝓡∂ 2) (𝓡 2) B.coord x a
  set d := differential (𝓡∂ 2) (𝓡 2) B.coord x b
  have key : L c 0 * L d 1 - L d 0 * L c 1 = L.det * (c 0 * d 1 - d 0 * c 1) := by
    have e : ∀ z, L z = z 0 • L (EuclideanSpace.single 0 1) + z 1 • L (EuclideanSpace.single 1 1) :=
      fun z => by
        conv_lhs => rw [show z = z 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          z 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) by ext i; fin_cases i <;> simp]
        rw [map_add, map_smul, map_smul]
    have hdet' : L.det = L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 -
        L (EuclideanSpace.single 1 1) 0 * L (EuclideanSpace.single 0 1) 1 := by
      unfold ContinuousLinearMap.det
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply]
    rw [e c, e d, hdet']
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [key, mul_pos_iff_of_pos_left hdet]

namespace EndGerm

variable {B} {δ : ℝ → S.carrier} (g : B.EndGerm δ)

omit hw hρ1 in
include g in
/-- On a curve whose slope keeps twice the width away from `±1` the twist is the push. -/
lemma endTwist_eq_push (hG : ∀ r ∈ Ioc 0 ρ, 2 * w r ≤ 1 - g.G r ^ 2) (u : ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hout : g.width ≤ τ → δ τ ∈ B.nbhd → ρ ≤ ‖B.coord (δ τ)‖) :
    B.endTwist w ρ u (δ τ) = g.push 0 ρ u τ := by
  unfold push
  split_ifs with h
  · have hτ' : τ ∈ Icc 0 g.width := ⟨hτ.1, h.le⟩
    rw [endTwist, if_pos (g.mem τ hτ')]
    congr 1
    rcases hτ.1.eq_or_lt with rfl | h0
    · rw [g.coord_zero, HalfPolar.push_zero, twist_zero]
    have hdom := g.coord_mem_domain ⟨h0, h.le⟩
    have hr := g.norm_pos ⟨h0, h.le⟩
    by_cases hρr : ρ ≤ ‖B.coord (δ τ)‖
    · rw [HalfPolar.push_of_eq_zero hdom (amount_of_le hρ u hρr),
        HalfPolar.twist_of_eq_zero hdom (amount_of_le hρ u hρr)]
    · refine HalfPolar.push_eq_twist (hw0 _ hr) ?_
      rw [g.slope_eq τ ⟨h0, h.le⟩]
      exact hG _ ⟨hr, le_of_not_ge hρr⟩
  · exact B.endTwist_of_le hρ w u (hout (not_lt.1 h))

end EndGerm

end Canon.MarkedSurface.BoundaryBox
