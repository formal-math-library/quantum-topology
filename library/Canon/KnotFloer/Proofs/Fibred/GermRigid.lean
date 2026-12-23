/-
Rigidity over the germs in the cyclic cover of a piece without two odd parts.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Cut
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Fingers.Back
import Canon.KnotFloer.Proofs.Fibred.CoverRigidity
import Canon.KnotFloer.Proofs.Fibred.CoverShift
import Canon.KnotFloer.Proofs.Fibred.GermReach
import Canon.KnotFloer.Proofs.Fibred.MiddleTurn
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Rigidity over the germs of a piece without two odd parts

For a piece without two odd parts and a sheet with reaching rim whose children have isolated
flows, the flow over the slab of the sheet, for a sign at the end of fingers, has a unit as its
determinant weighted by the turns of the sheet.  The motion back along the fingers shifts the
cyclic cover, so in the cover of the piece itself every point is joined to each small germ along a
part of the edge and a cocycle modulo two trivial over one is trivial on the paths with ends over
it.

## Main results

* `FarFloer.FibredDetection.eventually_rigid_sideGerm`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured
open VanKampen (IsCocycleOn)
open scoped Manifold ContDiff unitInterval LaurentPolynomial

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N}
  {h s τ : N → ℝ} (F : SideFlow o h s) {φ : ℝ → N → N} {ψ : N → ℂ} {a b : Fin F.size → ℝ}
  {δ : Fin F.size → Fin F.size → ℤ}

/-- The reversed flow turns backwards. -/
theorem isTurn_reverse (hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s) (hturn : IsTurn F φ ψ a b δ) :
    IsTurn (F.reverse hsd) (fun t => φ (-t)) ψ b a fun i j => -δ j i := by
  intro i j p hp
  obtain ⟨θ, hθ, hmem, hb, ht⟩ := hturn j i p ((SideFlow.connection_reverse F hsd i j).le hp)
  refine ⟨fun u => θ (-u) + (-δ j i : ℤ), (hθ.comp continuous_neg).add continuous_const,
    fun u => add_int_mem_sideCover (hmem (-u)) _, ?_, ?_⟩
  · have := (ht.comp tendsto_neg_atBot_atTop).add_const ((-δ j i : ℤ) : ℝ)
    simpa using this
  · have := (hb.comp tendsto_neg_atTop_atBot).add_const ((-δ j i : ℤ) : ℝ)
    simpa using this

/-- The determinant of the reversed flow is a unit with that of the flow. -/
theorem isUnit_det_reverse (hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s)
    (hdet : IsUnit (connectionMatrix F δ).det) :
    IsUnit (connectionMatrix (F.reverse hsd) fun i j => -δ j i).det := by
  let f : (ZMod 2)[T;T⁻¹] →+* (ZMod 2)[T;T⁻¹] :=
    (LaurentPolynomial.invert (R := ZMod 2)).toRingEquiv.toRingHom
  have horb : ∀ i j, connectionOrbits (F.reverse hsd) i j = connectionOrbits F j i := fun i j => by
    simp only [connectionOrbits, SideFlow.connection_reverse F hsd i j]
  have hR : (connectionMatrix (F.reverse hsd) fun i j => -δ j i) =
      ((connectionMatrix F δ).map f).transpose := by
    refine Matrix.ext fun i j => ?_
    show ((connectionOrbits (F.reverse hsd) i j).ncard : (ZMod 2)[T;T⁻¹]) * _ = f (_ * _)
    rw [horb, map_mul, map_natCast]
    simp [f]
  have hu : IsUnit ((connectionMatrix F δ).map f).transpose.det := by
    rw [Matrix.det_transpose]
    exact RingHom.map_det f (connectionMatrix F δ) ▸ hdet.map f
  exact (congrArg IsUnit (congrArg Matrix.det hR)).mpr hu

variable [T2Space N] [CompactSpace N] (hh : Chartwise.IsCompactSide h)
  (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hφ : IsFlowOf φ F.field)
  (hψ : ContinuousOn ψ {x | 0 < h x}) (hn : ∀ x, 0 < h x → ‖ψ x‖ = 1)

include hh hs hφ hψ hn in
/-- **Rigidity carried by a motion.** If a motion of the side carries the entering part of the
edge of a flow with unit determinant to that of a second sign, the cover is rigid over a germ of
the second sign in which every point reaches the edge. -/
theorem rigid_of_motion (hdet : IsUnit (connectionMatrix F δ).det)
    (hturn : IsTurn F φ ψ a b δ) {e : ℝ → N → N} (hec : Continuous fun p : ℝ × N => e p.1 p.2)
    (he0 : ∀ x, e 0 x = x) (hpos : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, 0 < h (e r x) ↔ 0 < h x)
    (E : N ≃ₜ N) (hE : ∀ x, e 1 x = E x) (hzero : ∀ x, h (E x) = 0 ↔ h x = 0)
    (hsign : ∀ x, h x = 0 → (τ (E x) < 0 ↔ s x < 0)) (hτ : Continuous τ) {η : ℝ} (hη : 0 < η)
    (hreach : ∀ x ∈ sideGerm h τ η, ∃ y, h y = 0 ∧ τ y < 0 ∧
      y ∈ closure {x' | JoinedIn (sideGerm h τ η) x x'}) :
    (∀ q ∈ sideCover h ψ, ∃ q', q'.1 ∈ sideGerm h τ η ∧ JoinedIn (sideCover h ψ) q q') ∧
      ∀ Φ : ∀ c d : N × ℝ, Path c d → Multiplicative (ZMod 2), IsCocycleOn (sideCover h ψ) Φ →
        (∀ c d (p : Path c d), (∀ u, p u ∈ sideCover h ψ ∧ (p u).1 ∈ sideGerm h τ η) →
          Φ c d p = 1) →
        ∀ c d (p : Path c d), c.1 ∈ sideGerm h τ η → d.1 ∈ sideGerm h τ η →
          (∀ u, p u ∈ sideCover h ψ) → Φ c d p = 1 := by
  have hhc := hh.contMDiff.continuous
  set W : Set N := {x | h x < η ∧ τ x < η}
  have hU : IsOpen (E ⁻¹' W) := ((isOpen_lt hhc continuous_const).inter
    (isOpen_lt hτ continuous_const)).preimage E.continuous
  have hedge : ∀ y, h y = 0 → s y < 0 → y ∈ E ⁻¹' W := fun y hy hsy =>
    ⟨((hzero y).2 hy).trans_lt hη, ((hsign y hy).2 hsy).trans hη⟩
  have hEpos : ∀ x, 0 < h (E x) ↔ 0 < h x := fun x => hE x ▸ hpos 1 (right_mem_Icc.2 zero_le_one) x
  have hEpos' : ∀ x, 0 < h (E.symm x) ↔ 0 < h x := fun x => by
    simpa using (hEpos (E.symm x)).symm
  have hreach' : ∀ x ∈ E ⁻¹' W, 0 < h x → ∃ y ∈ E ⁻¹' W, h y = 0 ∧ s y < 0 ∧
      y ∈ closure {x' | JoinedIn (E ⁻¹' W ∩ {z | 0 < h z}) x x'} := by
    intro x hx hpx
    obtain ⟨y, hy, hsy, hcl⟩ := hreach (E x) ⟨(hEpos x).2 hpx, hx.1, hx.2⟩
    have hy0 : h (E.symm y) = 0 := (hzero _).1 (by rwa [E.apply_symm_apply])
    have hs0 : s (E.symm y) < 0 := (hsign _ hy0).1 (by rwa [E.apply_symm_apply])
    refine ⟨E.symm y, hedge _ hy0 hs0, hy0, hs0, closure_mono ?_
      (image_closure_subset_closure_image E.symm.continuous (mem_image_of_mem _ hcl))⟩
    rintro _ ⟨z, ⟨p, hp⟩, rfl⟩
    refine ⟨(p.map E.symm.continuous).cast (E.symm_apply_apply x).symm rfl, fun u => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hp u
    exact ⟨show E (E.symm (p u)) ∈ W by rw [E.apply_symm_apply]; exact ⟨h2, h3⟩,
      (hEpos' _).2 h1⟩
  obtain ⟨l, hl, hlift⟩ := exists_coverShift hψ hn hec he0 fun r hr x hx => (hpos r hr x).2 hx
  simp only [hE] at hlift
  let A : N × ℝ → N × ℝ := fun q => (E q.1, q.2 + l q.1)
  let B : N × ℝ → N × ℝ := fun q => (E.symm q.1, q.2 - l (E.symm q.1))
  have hA : MapsTo A (sideCover h ψ) (sideCover h ψ) := hlift
  have hAc : ContinuousOn A (sideCover h ψ) :=
    (E.continuous.comp continuous_fst).continuousOn.prodMk
    (continuous_snd.continuousOn.add (hl.comp continuous_fst.continuousOn fun q hq => hq.1))
  have hBc : ContinuousOn B (sideCover h ψ) :=
    (E.symm.continuous.comp continuous_fst).continuousOn.prodMk (continuous_snd.continuousOn.sub
      (hl.comp (E.symm.continuous.comp continuous_fst).continuousOn fun q hq =>
        (hEpos' _).2 hq.1))
  have hB : MapsTo B (sideCover h ψ) (sideCover h ψ) := by
    intro q hq
    obtain ⟨t, ht⟩ := exists_mem_sideCover hn ((hEpos' q.1).2 hq.1)
    obtain ⟨k, hk⟩ := exists_int_of_sideCover (x := q.1) (t := t + l (E.symm q.1)) (t' := q.2)
      (by simpa [A] using hA ht) hq
    show (E.symm q.1, q.2 - l (E.symm q.1)) ∈ sideCover h ψ
    rw [show q.2 - l (E.symm q.1) = t + k by linarith]
    exact add_int_mem_sideCover ht k
  have hAB : ∀ q, A (B q) = q := fun q => by simp [A, B]
  have hgerm : ∀ q ∈ sideCover h ψ, q.1 ∈ sideGerm h τ η → (B q).1 ∈ E ⁻¹' W := fun q _ hq => by
    show E (E.symm q.1) ∈ W
    rw [E.apply_symm_apply]
    exact hq.2
  refine ⟨fun q hq => ?_, fun Φ hΦ hΦW c d p hc hd hp => ?_⟩
  · obtain ⟨q', hq', hq'U, hj⟩ := joinedIn_entering F hh hs hφ hU hedge hψ hn (hB hq)
    obtain ⟨p, hp⟩ := hj
    refine ⟨A q', ⟨(hA hq').1, hq'U⟩, ⟨(p.map' (hAc.mono (range_subset_iff.2 hp))).cast
      (hAB q).symm rfl, fun u => hA (hp u)⟩⟩
  · obtain ⟨Ψ, hΨ, hval⟩ := exists_comap_of_continuousOn hΦ hAc hA
    let p' := p.map' (hBc.mono (range_subset_iff.2 hp))
    have hp' : ∀ u, p' u ∈ sideCover h ψ := fun u => hB (hp u)
    obtain ⟨q, hq, hΨq⟩ := hval _ _ p' hp'
    have h1 : Ψ _ _ p' = 1 := eq_one_of_isUnit_det F hh hs hφ hU hedge hψ hn hdet hturn
      (fun y hy hyU => exists_joinedIn_isEntryTime F hh hs hφ hU hψ hn hreach' hy hyU) hΨ
      (fun x y r hr => by
        obtain ⟨r', hr', hΨr⟩ := hval x y r fun u => (hr u).1
        rw [hΨr]
        refine hΦW _ _ r' fun u => ?_
        rw [hr' u]
        exact ⟨hA (hr u).1, (hA (hr u).1).1, (hr u).2⟩)
      (hgerm c (p.source ▸ hp 0) hc) (hgerm d (p.target ▸ hp 1) hd) p' hp'
    rw [← h1, hΨq]
    exact VanKampen.congr_of_forall_eq Φ p q fun u => by
      rw [hq u]
      exact (hAB (p u)).symm

variable [PreconnectedSpace N]

omit hh hs hφ hψ hn in
/-- **Rigidity over the germs.** For a piece without two odd parts and a sheet with reaching rim
whose children have isolated flows, the cyclic cover of the sheet is rigid over each small germ
along either part of the edge. -/
theorem eventually_rigid_sideGerm {P : Piece N} {ψ : N → ℂ} {ε : ℝ} (hψ : P.IsSheet ψ)
    (hm : P.MeetsEdge ψ) (hr : P.HasReachingRim ψ) (hε : P.IsAdmissibleWidth ψ ε)
    (H : ∀ P', P.IsChildOfWidth ψ ε P' → HasIsolatedFlow o P'.height P'.sign)
    (hno : ¬ HasTwoParts o P.height P.sign) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ τ ∈ ({P.sign, -P.sign} : Set (N → ℝ)),
      (∀ q ∈ sideCover P.height ψ, ∃ q', q'.1 ∈ sideGerm P.height τ η ∧
        JoinedIn (sideCover P.height ψ) q q') ∧
      ∀ Φ : ∀ c d : N × ℝ, Path c d → Multiplicative (ZMod 2),
        IsCocycleOn (sideCover P.height ψ) Φ →
        (∀ c d (p : Path c d),
          (∀ u, p u ∈ sideCover P.height ψ ∧ (p u).1 ∈ sideGerm P.height τ η) → Φ c d p = 1) →
        ∀ c d (p : Path c d), c.1 ∈ sideGerm P.height τ η → d.1 ∈ sideGerm P.height τ η →
          (∀ u, p u ∈ sideCover P.height ψ) → Φ c d p = 1 := by
  obtain ⟨F₁, x₁, hx₁⟩ := HasIsolatedFlow.cut hψ hε H
  obtain ⟨Q, S, w, G, F, F₀, lo, hi, c, f, U, hQh, hQψ, hS, hQw, -, hE, hR, hf, -, hU, hU0,
      hU1⟩ :=
    exists_slabTransfer_fingers hψ hm hr hε F₁
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S 1) :=
    hS.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hback : Transfers o Q.height (S 1) P.height P.sign := by
    have h := transfers_back (o := o) hU hU0
    rw [hU1] at h
    rwa [hQh]
  have hno' : ¬ HasTwoParts o Q.height (S 1) := fun h => hno (hback.hasTwoParts h)
  have hdet := isUnit_det_middleWeight hQψ hs (hQw.2 w ⟨hQw.1, le_rfl⟩).1
    (((Piece.contMDiff_cutGauge hQψ.contMDiff).mul hs).sub
      (Q.isCompactSide.contMDiff.mul hQψ.contMDiff_im)) hE hR hno' (hf.isIsolated hx₁)
  obtain ⟨θ, hθ⟩ := exists_isFlowOf F.contMDiff_field
  obtain ⟨a, b, hturn⟩ := exists_isTurn_middleWeight hQψ hE hR hθ
  obtain ⟨e, hec, -, he0, -, -, hside, hsigns⟩ :=
    hU.exists_back o (s := P.sign) (fun x _ => by rw [hU0]; exact ⟨Iff.rfl, Iff.rfl⟩)
      isClosed_empty (fun x hx => hx.elim)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hpos : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, 0 < Q.height (e r x) ↔ 0 < Q.height x :=
    fun r hr x => hQh.symm ▸ (hside r hr x).1
  have hzero : ∀ x, Q.height (e 1 x) = 0 ↔ Q.height x = 0 :=
    fun x => hQh.symm ▸ (hside 1 h1 x).2
  have hneg : ∀ {u v : ℝ}, (0 < u ↔ 0 < v) → (u = 0 ↔ v = 0) → (u < 0 ↔ v < 0) :=
    fun {u v} h h' => by
      rcases lt_trichotomy u 0 with hu | hu | hu <;> rcases lt_trichotomy v 0 with hv | hv | hv <;>
        simp_all [not_lt_of_gt, ne_of_lt, ne_of_gt]
  have hsign : ∀ x, Q.height x = 0 →
      (0 < P.sign (e 1 x) ↔ 0 < S 1 x) ∧ (P.sign (e 1 x) < 0 ↔ S 1 x < 0) := fun x hx => by
    have h := hsigns x (hQh ▸ hx)
    rw [hU1] at h
    exact ⟨h.1, hneg h.1 h.2⟩
  have hn : ∀ x, 0 < Q.height x → ‖ψ x‖ = 1 := fun x hx => hQψ.norm_eq_one x hx.le
  have hψc : ContinuousOn ψ {x | 0 < Q.height x} := hQψ.contMDiff.continuous.continuousOn
  filter_upwards [eventually_forall_reach_sideGerm hψ, eventually_forall_reach_sideGerm hψ.neg,
    self_mem_nhdsWithin] with η hη₁ hη₂ hη τ hτ
  rw [← hQh]
  rcases hτ with rfl | rfl
  · exact rigid_of_motion F Q.isCompactSide hs hθ hψc hn hdet hturn hec he0 hpos
      (e 1).toHomeomorph (fun x => rfl) hzero (fun x hx => (hsign x hx).2) P.continuous_sign hη
      (hQh.symm ▸ hη₁)
  · have hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) (S 1) := hs.mdifferentiable (by simp)
    exact rigid_of_motion (F.reverse hsd) (s := fun x => -S 1 x) Q.isCompactSide hs.neg hθ.reverse
      hψc hn (isUnit_det_reverse F hsd hdet) (isTurn_reverse F hsd hturn) hec he0 hpos
      (e 1).toHomeomorph (fun x => rfl) hzero
      (fun x hx => by simpa using (hsign x hx).1) P.continuous_sign.neg hη (hQh.symm ▸ hη₂)

end FarFloer.FibredDetection
