/-
Every knot in the three-sphere has a finite tunnel number.
-/
import Canon.Bridge.Proofs.Heegaard.SmallModel
import Canon.Bridge.Proofs.Heegaard.Tunnel.TunnelArcs
import Canon.Bridge.Proofs.Heegaard.Tunnel.TunnelCut
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.TunnelNumber

/-!
# Tunnel systems exist

A knot with a tube in a connected closed oriented three-manifold has a system of tunnels with a
handlebody exterior: the saddles of a flow crossing the tube outwards give the charts, and a shift
of the tube separates their feet. In particular the tunnel number of a knot in the three-sphere is
finite.

## Main results

* `Bridge.exists_isTunnelNeighbourhood`: tunnel systems in closed oriented three-manifolds;
* `Bridge.exists_tunnelNumber_eq`: the tunnel number of a knot in the three-sphere is a natural
  number.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Bridge

open Manifold3

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Model

variable {M : Canon.ClosedOrientedManifold 3} {L : Knot.Link (𝓡 3) M.carrier 1}

/-- The two ends of the segment of the axis of a chart of a tunnel lie on the boundary torus. -/
theorem exists_apply_eq_of_abs_eq_one {T : Knot.Tube L} {φ : E3 → M.carrier}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hpre : φ ⁻¹' T.closedTube = {q | 1 ≤ |q 2|})
    {q : E3} (hq : |q 2| = 1) : ∃ (a : ℝ) (v : ℂ), ‖v‖ = 1 ∧ T 0 (a, v) = φ q := by
  have hmem : φ q ∈ T.closedTube := show q ∈ φ ⁻¹' T.closedTube from hpre.symm ▸ hq.ge
  obtain ⟨i, ⟨a, v⟩, ⟨-, hv⟩, he⟩ := mem_iUnion.1 hmem
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine ⟨a, v, (mem_closedBall_zero_iff.1 hv).antisymm (not_lt.1 fun hlt => ?_), he⟩
  have hopen : φ q ∈ T.openTube := he ▸ T.apply_mem_openTube_iff.2 hlt
  have htend : Tendsto (fun s : ℝ => s • q) (𝓝[<] 1) (𝓝 q) :=
    ((continuous_id.smul continuous_const).tendsto' 1 q (one_smul ℝ q)).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs1, hs0⟩ := ((htend.eventually
    (hφ.contMDiff.continuous.continuousAt.preimage_mem_nhds (T.isOpen_openTube.mem_nhds hopen))).and
      (eventually_mem_nhdsWithin.and
        ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds))).exists
  have h : s • q ∈ φ ⁻¹' T.closedTube := (T.closedTube_eq ▸ subset_union_left) hs
  rw [hpre, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, abs_mul, hq, mul_one, abs_of_pos hs0] at h
  linarith [mem_Iio.1 hs1]

/-- A knot with a tube in a connected closed oriented three-manifold has tunnels with a handlebody
exterior. -/
theorem exists_isTunnelNeighbourhood [ConnectedSpace M.carrier] (T : Knot.Tube L) :
    ∃ (t : ℕ) (τ : Fin t → ℝ → M.carrier) (N : Set M.carrier),
      L.IsTunnelNeighbourhood τ N ∧ IsSmoothHandlebody (t + 1) (closure Nᶜ) := by
  obtain ⟨t, φ, hφ, hdis, hpre, hH⟩ := exists_tunnelCharts T
  set P : ℝ → E3 := fun z => z • EuclideanSpace.single 2 1
  have hP : ∀ z, P z 0 = 0 ∧ P z 1 = 0 ∧ P z 2 = z := fun z => by simp [P]
  set x : Fin t × Bool → M.carrier := fun i => φ i.1 (P (if i.2 then 1 else -1))
  have hx : Injective x := fun ⟨i, b⟩ ⟨j, c⟩ h => by
    have h1 : i = j := by
      by_contra hne
      exact disjoint_left.1 (hdis hne) (mem_range_self _) ⟨_, h.symm⟩
    subst h1
    have h2 := congrArg (fun q : E3 => q 2) ((hφ i).2 h)
    simp only [(hP _).2.2] at h2
    cases b <;> cases c <;> first | rfl | norm_num at h2
  obtain ⟨T', hT', a, v, hav, hne⟩ := exists_tube_angles_ne T hx fun i =>
    exists_apply_eq_of_abs_eq_one (hφ i.1).1 (hpre i.1) (by cases i.2 <;> simp [(hP _).2.2])
  -- radial segments at different feet are disjoint, and meet the knot in their inner ends only
  set R : Fin t × Bool → ℝ → M.carrier := fun i r => T' 0 (a i, (r : ℂ) * v i)
  have hRR : ∀ i j r u, R i r = R j u → i = j ∧ r = u := fun i j r u h => by
    obtain ⟨-, hw, k, hk⟩ := T'.injective h
    obtain rfl := hne i j k hk
    have hv0 : v i ≠ 0 := norm_ne_zero_iff.1 (by rw [(hav i).1]; exact one_ne_zero)
    exact ⟨rfl, Complex.ofReal_injective (mul_right_cancel₀ hv0 hw)⟩
  have hRc : ∀ i, Continuous (R i) := fun i =>
    (T'.continuous 0).comp (continuous_const.prodMk
      (Complex.continuous_ofReal.mul continuous_const))
  have hR1 : ∀ i, R i 1 = x i := fun i => by simp [R, (hav i).2]
  have hRT : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, R i r ∈ T.closedTube := fun i r hr => by
    rw [← hT']
    exact T'.apply_mem_closedTube_iff.2 (by simp [(hav i).1, abs_of_nonneg hr.1, hr.2])
  have hRK : ∀ i r, R i r ∈ range (L 0) ↔ r = 0 := fun i r => by
    constructor
    · rintro ⟨s, hs⟩
      rw [← T'.core 0 s] at hs
      rcases mul_eq_zero.1 (T'.injective hs).2.1.symm with h | h
      · exact_mod_cast h
      · exact absurd h (norm_ne_zero_iff.1 (by rw [(hav i).1]; exact one_ne_zero))
    · rintro rfl
      exact ⟨a i, by simp [R, ← T'.core 0 (a i)]⟩
  -- the middle part of a tunnel meets a radial segment only at its own feet
  have hmid : ∀ i j z r, |z| ≤ 1 → r ∈ Icc (0 : ℝ) 1 → φ i (P z) = R j r →
      j.1 = i ∧ z = (if j.2 then 1 else -1) ∧ r = 1 := fun i j z r hz hr h => by
    have h1 : 1 ≤ |z| := by
      have : P z ∈ φ i ⁻¹' T.closedTube := show φ i (P z) ∈ _ from h ▸ hRT j r hr
      rw [hpre i, mem_ofPred_eq, (hP z).2.2] at this
      exact this
    obtain ⟨b, hb⟩ : ∃ b : Bool, z = if b then 1 else -1 := by
      rcases (abs_eq (zero_le_one' ℝ)).1 (hz.antisymm h1) with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    have hx' : R (i, b) 1 = R j r := by rw [hR1, ← h, hb]
    obtain ⟨rfl, rfl⟩ := hRR _ _ _ _ hx'
    exact ⟨rfl, hb, rfl⟩
  have hmidK : ∀ i z, |z| ≤ 1 → φ i (P z) ∉ range (L 0) := fun i z hz ⟨s, hs⟩ =>
    TunnelFilling.apply_mem_complement_of_abs_le T (hφ i).1.contMDiff.continuous (hpre i)
      (q := P z) (by rwa [(hP z).2.2]) (mem_iUnion.2 ⟨0, s, hs⟩)
  have hsegc : ∀ i, Continuous fun u : ℝ => φ i (P (2 * u - 1)) := fun i =>
    (hφ i).1.contMDiff.continuous.comp (by fun_prop)
  have habs : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → |2 * u - 1| ≤ 1 := fun {u} hu =>
    abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have htau : ∀ i, ∃ τ : ℝ → M.carrier, Continuous τ ∧ InjOn τ (Icc 0 1) ∧
      Icc (0 : ℝ) 1 ∩ τ ⁻¹' range (L 0) = {0, 1} ∧ τ '' Icc 0 1 =
        (fun u => φ i (P (2 * u - 1))) '' Icc 0 1 ∪
          (R (i, false) '' Icc 0 1 ∪ (fun r => R (i, true) (1 - r)) '' Icc 0 1) := fun i => by
    refine exists_arc_concat (hRc _) (hsegc i) ((hRc _).comp (by fun_prop)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun r _ => hRK _ r) (fun u hu => hmidK i _ (habs hu)) (fun r _ => ?_)
    · rw [hR1]; norm_num [x]
    · rw [sub_zero, hR1]; norm_num [x]
    · exact fun r _ u _ h => (hRR _ _ _ _ h).2
    · intro r _ u _ h
      have := congrArg (fun q : E3 => q 2) ((hφ i).2 h)
      simp only [(hP _).2.2] at this
      linarith
    · exact fun r _ u _ h => by linarith [(hRR _ _ _ _ h).2]
    · intro r hr u hu h
      obtain ⟨-, hz, hr1⟩ := hmid i (i, false) _ r (habs hu) hr h.symm
      simp at hz
      exact ⟨hr1, by linarith⟩
    · intro u hu r hr h
      obtain ⟨-, hz, hr1⟩ := hmid i (i, true) _ (1 - r) (habs hu)
        ⟨by linarith [hr.2], by linarith [hr.1]⟩ h
      simp at hz
      exact ⟨by linarith, by linarith⟩
    · intro r _ u _ h
      simpa using (hRR _ _ _ _ h).1
    · rw [hRK, sub_eq_zero, eq_comm]
  choose τ hτc hτi hτK hτim using htau
  have hflip : ∀ i, (fun r => R i (1 - r)) '' Icc 0 1 = R i '' Icc 0 1 := fun i => by
    rw [← image_image (R i) fun r => 1 - r, image_const_sub_Icc, sub_self, sub_zero]
  refine ⟨t, τ, T.closedTube ∪ ⋃ i, φ i '' tunnelModel,
    ⟨fun i => ⟨(hτc i).continuousOn, hτi i, hτK i⟩, fun i j hij => ?_, T', φ, hφ, hdis,
      fun i => by rw [hT', hpre], fun i => ⟨a (i, false), a (i, true), v (i, false), v (i, true),
        (hav _).1, (hav _).1, ?_⟩, by rw [hT']⟩, hH⟩
  · show Disjoint (τ i '' Icc 0 1) (τ j '' Icc 0 1)
    rw [hτim, hτim, hflip, hflip, disjoint_left]
    rintro p (⟨u, hu, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) (⟨w, hw, hp⟩ | ⟨w, hw, hp⟩ | ⟨w, hw, hp⟩)
    · exact disjoint_left.1 (hdis hij.symm) ⟨_, hp⟩ (mem_range_self _)
    · exact hij (hmid i (j, false) _ w (habs hu) hw hp.symm).1.symm
    · exact hij (hmid i (j, true) _ w (habs hu) hw hp.symm).1.symm
    · exact hij (hmid j (i, false) _ r (habs hw) hr hp).1
    · exact hij (congrArg Prod.fst (hRR _ _ _ _ hp).1).symm
    · exact hij (congrArg Prod.fst (hRR _ _ _ _ hp).1).symm
    · exact hij (hmid j (i, true) _ r (habs hw) hr hp).1
    · exact hij (congrArg Prod.fst (hRR _ _ _ _ hp).1).symm
    · exact hij (congrArg Prod.fst (hRR _ _ _ _ hp).1).symm
  · rw [hτim, hflip]
    congr 1
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨P (2 * u - 1), ⟨(hP _).1, (hP _).2.1, (hP _).2.2.symm ▸ habs hu⟩, rfl⟩
    · rintro _ ⟨q, ⟨h0, h1, h2⟩, rfl⟩
      refine ⟨(q 2 + 1) / 2, ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩, ?_⟩
      show φ i (P _) = φ i q
      congr 1
      ext l
      fin_cases l <;> simp [(hP _).1, (hP _).2.1, (hP _).2.2, h0, h1]
      ring

end Model

/-- **Tunnel systems exist**: the tunnel number of a knot in the three-sphere is a natural
number. -/
theorem exists_tunnelNumber_eq
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ t : ℕ, K.tunnelNumber = t := by
  obtain ⟨T⟩ := Knot.Tube.nonempty_sphere K
  obtain ⟨M, ⟨e⟩⟩ := exists_closedOrientedManifold_diffeomorph (Manifold.sphereOrientation 3)
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  have : ConnectedSpace M.carrier := e.toHomeomorph.symm.surjective.connectedSpace
    e.symm.continuous
  have hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) e.symm x) := fun x =>
    (e.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
  set L := K.map e.symm e.symm.contMDiff e.symm.injective hd
  obtain ⟨t, τ, N, ⟨harc, hpair, T', φ, hφ, hdis, hpre, himg, hN⟩, hH⟩ :=
    exists_isTunnelNeighbourhood (L := L) (T.map e.symm e.symm.contMDiff e.symm.injective hd)
  have hde : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) e x) := fun x =>
    (e.mfderivToContinuousLinearEquiv (by simp) x).injective
  set T'' := (T'.map e e.contMDiff e.injective hde).copy K fun i s => (e.apply_symm_apply _).symm
  have hT'' : T''.closedTube = e '' T'.closedTube := by
    exact (Knot.Tube.closedTube_copy ..).trans (Knot.Tube.closedTube_map ..)
  have hrange : range (K 0) = e '' range (L 0) := by
    rw [← range_comp]
    exact congrArg range (funext fun s => (e.apply_symm_apply _).symm)
  have hnbhd : K.IsTunnelNeighbourhood (fun i => e ∘ τ i) (e '' N) := by
    refine ⟨fun i => ⟨e.continuous.comp_continuousOn (harc i).1,
      e.injective.comp_injOn (harc i).2.1, ?_⟩, fun i j hij => ?_, T'', fun i => e ∘ φ i, fun i => ⟨fun q =>
        ((hφ i).1 q).comp _ _ (e.isLocalDiffeomorph _), e.injective.comp (hφ i).2⟩,
      fun i j hij => ?_, fun i => ?_, fun i => ?_, ?_⟩
    · rw [hrange, preimage_comp, preimage_image_eq (f := ⇑e) _ e.injective, (harc i).2.2]
    · show Disjoint ((e ∘ τ i) '' _) ((e ∘ τ j) '' _)
      rw [image_comp, image_comp]
      exact (disjoint_image_iff e.injective).2 (hpair hij)
    · show Disjoint (range (e ∘ φ i)) (range (e ∘ φ j))
      rw [range_comp, range_comp]
      exact (disjoint_image_iff e.injective).2 (hdis hij)
    · rw [hT'', preimage_comp, preimage_image_eq (f := ⇑e) _ e.injective, hpre]
    · obtain ⟨a, b, v, w, hv, hw, he⟩ := himg i
      refine ⟨a, b, v, w, hv, hw, ?_⟩
      show (⇑e ∘ τ i) '' _ = _
      simp only [image_comp, he, image_union, image_image]
      rfl
    · rw [hT'', hN, image_union, image_iUnion]
      simp only [Function.comp_def, image_image]
  have hle : K.tunnelNumber ≤ t := iInf₂_le t ⟨_, _, hnbhd, by
    have h := hH.image e
    rwa [show e '' closure Nᶜ = closure (e '' N)ᶜ from by
      rw [← image_compl_eq (f := ⇑e) e.bijective]; exact e.toHomeomorph.image_closure _] at h⟩
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top (WithTop.natCast_ne_top t) hle)
  exact ⟨k, hk.symm⟩

end Bridge

end
