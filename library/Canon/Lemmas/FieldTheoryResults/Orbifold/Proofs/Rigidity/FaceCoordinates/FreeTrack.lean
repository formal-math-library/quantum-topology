/-
A smoothing track from a small displacement in a chart of a surface.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.EndSmoothing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.EndTracks
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.CircleExp

/-!
# Tracks from displacements

A small displacement of the plane, flat at the origin, is undone in a chart of a surface by a
smoothing track, when the origin is the only marked point in the range of the change.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_displacement_track`
-/

open Set Filter Metric Function
open DefectTQFT DGGPR BordismB
open scoped Topology ContDiff Manifold NNReal

noncomputable section

universe u

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

/-- A displacement with derivative at most a half, zero outside a ball, gives a bijection of the
plane that keeps the ball, at every share of it. -/
theorem bijective_add_displacement {b : ℝ × ℝ → ℝ × ℝ} (hb : ContDiff ℝ 1 b)
    (hbd : ∀ u, ‖fderiv ℝ b u‖ ≤ 1 / 2) {ρ : ℝ} (hbs : ∀ u, ρ < ‖u‖ → b u = 0) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) :
    Bijective (fun u => u + l • b u) ∧ ∀ u, ‖u‖ ≤ ρ → ‖u + l • b u‖ ≤ ρ := by
  have hd : ∀ u, ‖fderiv ℝ (fun u => l • b u) u‖₊ ≤ 1 / 2 := fun u => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_fun_const_smul (hb.differentiable one_ne_zero u),
      norm_smul, Real.norm_of_nonneg hl.1]
    push_cast
    nlinarith [hbd u, hl.2, norm_nonneg (fderiv ℝ b u)]
  obtain ⟨G, -, hleft, hright⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (n := 1)
    one_ne_zero (g := fun u => l • b u) (hb.const_smul l) (c := 1 / 2)
    (by rw [← NNReal.coe_lt_coe]; norm_num) hd
  refine ⟨⟨LeftInverse.injective hleft, RightInverse.surjective hright⟩, fun u hu => ?_⟩
  by_contra h
  have h' : ρ < ‖u + l • b u‖ := not_le.1 h
  have : u + l • b u + l • b (u + l • b u) = u + l • b u := by rw [hbs _ h', smul_zero, add_zero]
  rw [LeftInverse.injective hleft this] at h'
  exact hu.not_gt h'

variable {C : Type u} {S : DecoratedSurface C}

/-- **A track from a displacement.** -/
theorem exists_displacement_track {g : ℝ × ℝ → S.surface.carrier}
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ℝ × ℝ) S.surface.carrier ∞) (hΦ : EqOn g Φ Φ.source)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hR : closedBall 0 R ⊆ Φ.source)
    (hmarks : ∀ p ∈ S.marks, p.pt = g 0 ∨ p.pt ∉ g '' closedBall 0 ρ)
    {b : ℝ × ℝ → ℝ × ℝ} (hb : ContDiff ℝ 1 b) (hb0 : b 0 = 0) (hdb : fderiv ℝ b 0 = 0)
    (hbs : ∀ u, ρ < ‖u‖ → b u = 0) (hbd : ∀ u, ‖fderiv ℝ b u‖ ≤ 1 / 2) :
    ∃ q : ℝ → S.surface.carrier → S.surface.carrier, IsSmoothingTrack S q ∧
      (∀ u, ‖u‖ ≤ ρ → q 1 (g (u + b u)) = g u) ∧
      ∀ y ∉ g '' closedBall 0 ρ, q 1 y = y := by
  classical
  set lam : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1) with hlam
  have hlamI : ∀ t, lam t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hlamc : ContDiff ℝ ∞ lam :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  set k : ℝ → ℝ × ℝ → ℝ × ℝ := fun t u => u + lam t • b u
  have hk : ∀ t, Bijective (k t) ∧ ∀ u, ‖u‖ ≤ ρ → ‖k t u‖ ≤ ρ := fun t =>
    bijective_add_displacement hb hbd hbs (hlamI t)
  set L : Set S.surface.carrier := g '' closedBall 0 ρ
  have hsub : closedBall (0 : ℝ × ℝ) ρ ⊆ Φ.source := (closedBall_subset_closedBall hρR.le).trans hR
  have hgc : ContinuousOn g Φ.source := Φ.contMDiffOn.continuousOn.congr hΦ
  have hL : IsClosed L :=
    ((isCompact_closedBall 0 ρ).image_of_continuousOn (hgc.mono hsub)).isClosed
  set P : ℝ → S.surface.carrier → S.surface.carrier := fun t y =>
    if y ∈ L then g (k t (Φ.symm y)) else y
  have hinv : ∀ u ∈ closedBall (0 : ℝ × ℝ) ρ, Φ.symm (g u) = u := fun u hu => by
    rw [hΦ (hsub hu)]
    exact Φ.toPartialEquiv.left_inv (hsub hu)
  have hPg : ∀ t u, ‖u‖ ≤ ρ → P t (g u) = g (k t u) := fun t u hu => by
    rw [show P t (g u) = _ from if_pos ⟨u, mem_closedBall_zero_iff.2 hu, rfl⟩,
      hinv u (mem_closedBall_zero_iff.2 hu)]
  have hPout : ∀ t, ∀ y ∉ L, P t y = y := fun t y hy => if_neg hy
  -- on the larger ball
  set V : Set S.surface.carrier := Φ '' ball 0 R
  have hBR : ball (0 : ℝ × ℝ) R ⊆ Φ.source := ball_subset_closedBall.trans hR
  have hV : IsOpen V := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball hBR
  have hLV : L ⊆ V := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, closedBall_subset_ball hρR hu, (hΦ (hsub hu)).symm⟩
  have hPV : ∀ t, ∀ y ∈ V, P t y = g (k t (Φ.symm y)) := by
    rintro t _ ⟨u, hu, rfl⟩
    rw [show Φ.symm (Φ u) = u from Φ.toPartialEquiv.left_inv (hBR hu)]
    rcases le_or_gt ‖u‖ ρ with h | h
    · rw [← hΦ (hBR hu), hPg t u h]
    · have hn : Φ u ∉ L := fun ⟨u', hu', e⟩ => by
        rw [hΦ (hsub hu')] at e
        obtain rfl := Φ.toPartialEquiv.injOn (hsub hu') (hBR hu) e
        exact (mem_closedBall_zero_iff.1 hu').not_gt h
      rw [hPout t _ hn, show k t u = u by simp [k, hbs u h], hΦ (hBR hu)]
  have hkball : ∀ t, ∀ u ∈ ball (0 : ℝ × ℝ) R, k t u ∈ ball (0 : ℝ × ℝ) R := fun t u hu => by
    rcases le_or_gt ‖u‖ ρ with h | h
    · exact mem_ball_zero_iff.2 (((hk t).2 u h).trans_lt hρR)
    · rwa [show k t u = u by simp [k, hbs u h]]
  have hkc : Continuous fun z : ℝ × ℝ × ℝ => k z.1 z.2 :=
    continuous_snd.add ((hlamc.continuous.comp continuous_fst).smul
      (hb.continuous.comp continuous_snd))
  have hPc : Continuous fun z : ℝ × S.surface.carrier => P z.1 z.2 := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z.2 ∈ L
    · have hU : (univ : Set ℝ) ×ˢ V ∈ 𝓝 z :=
        prod_mem_nhds univ_mem (hV.mem_nhds (hLV hz))
      obtain ⟨u, hu, hzu⟩ := hLV hz
      have hs : ContinuousAt Φ.symm z.2 := Φ.toOpenPartialHomeomorph.continuousAt_symm
        (hzu ▸ Φ.toPartialEquiv.map_source (hBR hu))
      have hu' : Φ.symm z.2 ∈ ball (0 : ℝ × ℝ) R := by
        rw [← hzu, show Φ.symm (Φ u) = u from Φ.toPartialEquiv.left_inv (hBR hu)]
        exact hu
      have hc : ContinuousAt (fun w : ℝ × S.surface.carrier => g (k w.1 (Φ.symm w.2))) z :=
        (hgc.continuousAt (Φ.open_source.mem_nhds (hBR (hkball z.1 _ hu')))).comp_of_eq
          (hkc.continuousAt.comp (continuousAt_fst.prodMk (hs.comp_of_eq continuousAt_snd rfl))) rfl
      exact hc.congr (eventually_of_mem hU fun w hw => (hPV w.1 w.2 hw.2).symm)
    · exact continuousAt_snd.congr (eventually_of_mem
        (prod_mem_nhds univ_mem (hL.isOpen_compl.mem_nhds hz))
        fun w hw => (hPout w.1 w.2 hw.2).symm)
  have hmemL : ∀ t u, ‖u‖ ≤ ρ → g (k t u) ∈ L := fun t u hu =>
    ⟨_, mem_closedBall_zero_iff.2 ((hk t).2 u hu), rfl⟩
  have hPb : ∀ t, Bijective (P t) := fun t => by
    refine ⟨fun y y' e => ?_, fun y => ?_⟩
    · by_cases hy : y ∈ L <;> by_cases hy' : y' ∈ L
      · obtain ⟨u, hu, rfl⟩ := hy
        obtain ⟨u', hu', rfl⟩ := hy'
        rw [mem_closedBall_zero_iff] at hu hu'
        rw [hPg t u hu, hPg t u' hu', hΦ (hsub (mem_closedBall_zero_iff.2 ((hk t).2 u hu))),
          hΦ (hsub (mem_closedBall_zero_iff.2 ((hk t).2 u' hu')))] at e
        rw [(hk t).1.1 (Φ.toPartialEquiv.injOn (hsub (mem_closedBall_zero_iff.2 ((hk t).2 u hu)))
          (hsub (mem_closedBall_zero_iff.2 ((hk t).2 u' hu'))) e)]
      · obtain ⟨u, hu, rfl⟩ := hy
        rw [hPg t u (mem_closedBall_zero_iff.1 hu), hPout t y' hy'] at e
        exact absurd (e ▸ hmemL t u (mem_closedBall_zero_iff.1 hu)) hy'
      · obtain ⟨u, hu, rfl⟩ := hy'
        rw [hPg t u (mem_closedBall_zero_iff.1 hu), hPout t y hy] at e
        exact absurd (e.symm ▸ hmemL t u (mem_closedBall_zero_iff.1 hu)) hy
      · rwa [hPout t y hy, hPout t y' hy'] at e
    · by_cases hy : y ∈ L
      · obtain ⟨u, hu, rfl⟩ := hy
        obtain ⟨u', rfl⟩ := (hk t).1.2 u
        refine ⟨g u', hPg t u' (le_of_not_gt fun h => ?_)⟩
        rw [show k t u' = u' by simp [k, hbs u' h], mem_closedBall_zero_iff] at hu
        exact hu.not_gt h
      · exact ⟨y, hPout t y hy⟩
  have hP0 : ∀ t, P t (g 0) = g 0 := fun t => by
    rw [hPg t 0 (by simp [hρ.le]), show k t 0 = 0 by simp [k, hb0]]
  have h0R : (0 : ℝ × ℝ) ∈ ball 0 R := mem_ball_self (hρ.trans hρR)
  have h0s : (0 : ℝ × ℝ) ∈ Φ.source := hBR h0R
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g 0 :=
    isLocalDiffeomorphAt_of_le ⟨Φ, h0s, hΦ⟩
  have hlocs : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) 1 Φ.symm (g 0) :=
    isLocalDiffeomorphAt_of_le
      ⟨Φ.symm, hΦ h0s ▸ Φ.toPartialEquiv.map_source h0s, eqOn_refl _ _⟩
  -- the shear
  have hshear : ∀ t, IsLocalDiffeomorphAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 1
      (fun z : ℝ × (ℝ × ℝ) => (z.1, k z.1 z.2)) (t, 0) := by
    intro t
    suffices h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1
        (fun z : ℝ × (ℝ × ℝ) => (z.1, k z.1 z.2)) (t, 0) by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod (H := ℝ) (H' := ℝ × ℝ)]
      exact h
    have hsc : ContDiff ℝ 1 fun z : ℝ × (ℝ × ℝ) => (z.1, k z.1 z.2) :=
      contDiff_fst.prodMk (contDiff_snd.add
        (((hlamc.of_le (by simp)).comp contDiff_fst).smul (hb.comp contDiff_snd)))
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv one_ne_zero
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun z => hsc.contMDiff.contMDiffAt) ?_
    have hd : HasFDerivAt (fun z : ℝ × (ℝ × ℝ) => (z.1, k z.1 z.2))
        (ContinuousLinearMap.id ℝ (ℝ × (ℝ × ℝ))) (t, 0) := by
      have h1 : HasFDerivAt (fun z : ℝ × (ℝ × ℝ) => lam z.1 • b z.2)
          (0 : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (t, 0) := by
        have hz : HasFDerivAt (fun z : ℝ × (ℝ × ℝ) => b z.2)
            ((fderiv ℝ b 0).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (t, 0) :=
          ((hb.differentiable one_ne_zero (0 : ℝ × ℝ)).hasFDerivAt).comp (t, (0 : ℝ × ℝ))
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt
        have hlt : HasFDerivAt lam (fderiv ℝ lam t) t :=
          (hlamc.differentiable (by simp) t).hasFDerivAt
        have hl : HasFDerivAt (fun z : ℝ × (ℝ × ℝ) => lam z.1)
            ((fderiv ℝ lam t).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) (t, 0) :=
          HasFDerivAt.comp (g := lam) (t, (0 : ℝ × ℝ)) (f := fun z : ℝ × (ℝ × ℝ) => z.1) hlt
            hasFDerivAt_fst
        refine (hl.smul hz).congr_fderiv ?_
        ext <;> simp [hb0, hdb]
      exact (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add h1)).congr_fderiv (by ext <;> simp)
    rw [mfderiv_eq_fderiv, hd.fderiv]
    exact bijective_id
  have hreg : ∀ p ∈ S.marks, ∀ t, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) 1
      (fun z : ℝ × S.surface.carrier => (z.1, P z.1 z.2)) (t, p.pt) := by
    intro p hp t
    rcases hmarks p hp with e | e
    · rw [e]
      have hid : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) 1 (id : ℝ → ℝ) t :=
        (Diffeomorph.refl 𝓘(ℝ) ℝ 1).isLocalDiffeomorph t
      have hs : Prod.map id Φ.symm (t, g 0) = (t, (0 : ℝ × ℝ)) := by
        rw [Prod.map_apply, hinv 0 (mem_closedBall_self hρ.le), id]
      have h := IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
        (hid.prodMap hlocs) (hs ▸ hshear t))
        (g := Prod.map id g) (by
          rw [comp_apply, hs, show k t 0 = 0 by simp [k, hb0]]
          exact hid.prodMap hloc)
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [prod_mem_nhds univ_mem (hV.mem_nhds (hLV ⟨0, mem_closedBall_self hρ.le,
        rfl⟩))] with z hz
      show (z.1, P z.1 z.2) = _
      rw [hPV z.1 z.2 hz.2]
      rfl
    · refine ((Diffeomorph.refl (𝓘(ℝ).prod (𝓡 2)) (ℝ × S.surface.carrier) 1).isLocalDiffeomorph
        (t, p.pt)).congr_of_eventuallyEq ?_
      filter_upwards [prod_mem_nhds univ_mem (hL.isOpen_compl.mem_nhds e)] with z hz
      show (z.1, P z.1 z.2) = z
      rw [hPout z.1 z.2 hz.2]
  have htrack : IsSmoothingTrack S P :=
    { continuous := hPc
      bijective := hPb
      eq_id := fun t ht y => by
        have hl : lam t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        by_cases hy : y ∈ L
        · obtain ⟨u, hu, rfl⟩ := hy
          rw [hPg t u (mem_closedBall_zero_iff.1 hu), show k t u = u by simp [k, hl]]
        · exact hPout t y hy
      eq_one := fun t ht => funext fun y => by
        have hl : lam t = lam 1 := by
          rw [hlam]
          simp only
          rw [Real.smoothTransition.one_of_one_le (by linarith),
            Real.smoothTransition.one_of_one_le (by norm_num)]
        simp only [P, k, hl]
      apply_pt := fun p hp t => by
        rcases hmarks p hp with e | e
        · rw [e, hP0]
        · exact hPout t _ e
      mfderiv_eq := fun p hp t v => by
        rcases hmarks p hp with e | e
        · have hev : P t =ᶠ[𝓝 p.pt] fun y => g (k t (Φ.symm y)) := eventually_of_mem
            (hV.mem_nhds (hLV ⟨0, mem_closedBall_self hρ.le, e.symm⟩)) fun y hy => hPV t y hy
          have hkd : HasFDerivAt (k t) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
            refine ((hasFDerivAt_id (0 : ℝ × ℝ)).add
              ((hb.differentiable one_ne_zero 0).hasFDerivAt.const_smul (lam t))).congr_fderiv ?_
            simp [hdb]
          have e0 : Φ.symm p.pt = 0 := e ▸ hinv 0 (mem_closedBall_self hρ.le)
          have hs : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) Φ.symm p.pt :=
            e ▸ hlocs.mdifferentiableAt one_ne_zero
          have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (0 : ℝ × ℝ) :=
            hloc.mdifferentiableAt one_ne_zero
          have hgd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (k t (Φ.symm p.pt))
              (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0) := by
            rw [e0, show k t 0 = 0 by simp [k, hb0]]
            exact hg.hasMFDerivAt
          have hd := hgd.comp p.pt ((e0.symm ▸ hkd.hasMFDerivAt :
            HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (k t) (Φ.symm p.pt) _).comp p.pt hs.hasMFDerivAt)
          have hgs : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (Φ.symm p.pt)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0) := e0.symm ▸ hg.hasMFDerivAt
          have hone : g ∘ Φ.symm =ᶠ[𝓝 p.pt] id :=
            eventually_of_mem (hV.mem_nhds (hLV ⟨0, mem_closedBall_self hρ.le, e.symm⟩)) (by
              rintro _ ⟨u, hu, rfl⟩
              show g (Φ.symm (Φ u)) = Φ u
              rw [show Φ.symm (Φ u) = u from Φ.toPartialEquiv.left_inv (hBR hu), hΦ (hBR hu)])
          have hidd := (hgs.comp p.pt hs.hasMFDerivAt).mfderiv
          rw [hone.mfderiv_eq, mfderiv_id] at hidd
          rw [hev.mfderiv_eq]
          refine (congrArg (fun A => A v) hd.mfderiv).trans ?_
          exact (congrArg (fun A => A v) hidd).symm
        · have hev : P t =ᶠ[𝓝 p.pt] id :=
            eventually_of_mem (hL.isOpen_compl.mem_nhds e) (hPout t)
          rw [hev.mfderiv_eq, mfderiv_id]
          rfl
      regular := hreg }
  refine ⟨_, htrack.symm, fun u hu => ?_, fun y hy => ?_⟩
  · rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply, hPg 1 u hu]
    simp only [k, hlam]
    rw [Real.smoothTransition.one_of_one_le (by norm_num), one_smul]
  · rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply, hPout 1 y hy]

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
