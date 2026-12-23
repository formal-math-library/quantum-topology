/-
The pulled points of a normal network form a net.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.PulledNet
import Canon.Lemmas.DefectTQFT.FRS.Net.StarStraight

/-!
# The net of a normal network is straight away from the centres

Outside the small discs the pulled net is a regular curve or the boundary, in them a smooth star,
so it is a net, straight away from the centres and at the centres of edges; its faces are discs.

## Main definitions

* `DefectTQFT.FRS.Network.RayData.PulledDiscs`: a choice of small discs.

## Main results

* `DefectTQFT.FRS.Network.IsNormal.exists_straight`: straight away from the vertices.
* `DefectTQFT.FRS.Network.IsNormal.isNet`: it is a net.
* `DefectTQFT.FRS.Network.IsNormal.faces`: its faces are discs.
-/

open CategoryTheory MonoidalCategory Set Metric Filter Function
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {N : Network X} {P : Model D} {W : X.Bulk → Net.Disc X.carrier}
  {U : {c // N.IsOuterCoupon W c} → Net.Disc X.carrier} {r : X.Bulk → ℝ} {R : RayData N U}
  {size : N.Centre W → ℝ}

/-- A choice of small discs at the pulled centres, at an insertion the smaller disc itself. -/
structure RayData.PulledDiscs (R : RayData N U) (hS : R.IsSizing P size) where
  /-- The discs. -/
  disc : N.Centre W → Net.Disc X.carrier
  /-- The numbers of rays. -/
  count : N.Centre W → ℕ
  /-- The angles of the rays by the radius. -/
  angle : ∀ i, Fin (count i) → ℝ → ℝ
  pulled : ∀ i, R.IsPulledDisc P hS i (disc i) (angle i)
  bulk : ∀ b, disc (Sum.inr b) = hS.disc (Sum.inr b)

namespace IsNormal

variable (h : N.IsNormal P W U r) {hS : R.IsSizing P size}
include h

theorem nonempty_pulledDiscs : Nonempty (R.PulledDiscs hS) := by
  choose Z n θ hZ using fun c => h.exists_pulledDisc hS (Sum.inl c)
  refine ⟨⟨Sum.elim Z fun b => hS.disc (Sum.inr b),
    Sum.elim n fun b => R.count (Sum.inr b),
    fun i => match i with | .inl c => θ c | .inr b => R.angle (Sum.inr b), ?_, fun _ => rfl⟩⟩
  rintro (c | b)
  exacts [hZ c, h.isPulledDisc_bulk hS b]

variable (Z : R.PulledDiscs hS)

/-- The pulled centres are distinct. -/
theorem centrePt_injective : Injective fun i => (Z.disc i).centrePt := by
  intro i j he
  by_contra hij
  have he' := congrArg P.push (he : (Z.disc i).centrePt = (Z.disc j).centrePt)
  rw [(Z.pulled i).centre, (Z.pulled j).centre] at he'
  exact disjoint_left.1 (h.disjoint_centreDisc hij)
    ((centreDisc U i).openPart_subset_carrier (centreDisc U i).centrePt_mem_openPart)
    (he' ▸ (centreDisc U j).openPart_subset_carrier (centreDisc U j).centrePt_mem_openPart)

omit h in
/-- Outside the small discs a point is strictly outside the cores. -/
theorem core_lt_dist {p : X.carrier} (hp : ∀ i, p ∉ (Z.disc i).openPart) (i : N.Centre W)
    (hi : P.push p ∈ (centreDisc U i).carrier) :
    R.core i < dist ((centreDisc U i).coord (P.push p)) (centreDisc U i).centre := by
  refine (hS.core_lt i).trans_le (not_lt.1 fun hlt => hp i ?_)
  rw [(Z.pulled i).openPart]
  exact ⟨hi.1, hlt⟩

variable (hR : R.Fits r)
include hR

omit h hR in
theorem mem_starred_eventually [Finite (N.Centre W)]
    (hdisj : Pairwise fun i j => Disjoint (centreDisc U i).carrier (centreDisc U j).carrier)
    {p : X.carrier} (hp : ∀ i, p ∉ (Z.disc i).openPart) :
    ∀ᶠ x in 𝓝 p, x ∈ R.net P ↔ P.push x ∈ N.trace :=
  P.continuous_push.continuousAt.eventually
    (eventually_starred_iff R.hasRays hdisj (core_lt_dist Z hp))

/-- **The net is straight** away from the vertices. -/
theorem exists_straight {p : X.carrier} (hp : p ∈ R.net P)
    (hne : ∀ i, (Z.disc i).centrePt = p → ∃ c, i = Sum.inl c ∧ N.kind c.1 = .edge) :
    ∃ (F : Net.Disc X.carrier) (t : ℝ), F.centrePt = p ∧
      Net.IsStar (R.net P) F ![fun _ => t, fun _ => t + Real.pi] := by
  by_cases hin : ∃ i, p ∈ (Z.disc i).openPart
  · obtain ⟨i, hi⟩ := hin
    by_cases hc : (Z.disc i).coord p = (Z.disc i).centre
    · have hpc : (Z.disc i).centrePt = p := (Z.disc i).coord.injOn
        (by rw [(Z.disc i).coord_source]; exact (Z.disc i).centrePt_mem_source)
        (by rw [(Z.disc i).coord_source]; exact hi.1) ((Z.disc i).coord_centrePt.trans hc.symm)
      obtain ⟨c, rfl, he⟩ := hne i hpc
      obtain ⟨F, t, hF, hs⟩ := (Z.pulled _).straight c rfl he
      exact ⟨F, t, hF.trans hpc, hs⟩
    · exact (Z.pulled i).star.exists_straight h.boundary_subset_net ⟨hp, hi⟩ hc
  push Not at hin
  have hev := mem_starred_eventually Z h.disjoint_centreDisc hin
  have hout : R.Outside (P.push p) := fun i hi => (core_lt_dist Z hin i hi).le
  have hT : P.push p ∈ N.trace := hev.self_of_nhds.1 hp
  obtain ⟨i, s, hs, hsp, hpl, hs'⟩ := h.exists_strand hR hout hT
  have hd1 : 1 ≤ P.depth (P.push p) := P.one_le_depth_push p
  replace hs' : s ∈ Ioo (0 : ℝ) 1 := hs'.resolve_left fun e => by linarith
  have hnear : ∀ η > 0, ∃ O, IsOpen O ∧ P.push p ∈ O ∧
      N.trace ∩ O ⊆ (fun u => (N.strand i u).1) '' (Ioo (s - η) (s + η) ∩ Icc 0 1) := by
    intro η hη
    obtain ⟨O, hO, hpO, hsub⟩ := N.exists_isOpen_trace_subset hs hη
      (fun j u hu e => h.settled.slice j (h.isPlanar_of_outside hR hu
        (by rw [e, hsp]; exact hout)) u hu)
      (fun c q hq e => h.not_plaque_of_outside hout c ⟨q, hq, e.trans hsp⟩)
    exact ⟨O, hO, hsp ▸ hpO, hsub⟩
  rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p with hi | hb
  swap
  · -- on the boundary
    refine Net.exists_straight_of_boundary hb ?_
    have hm := h.starred.endsAsModule_of_depth h.settled h.legs R hs
      (by rw [hsp]; exact (P.push_boundary p hb).1)
    obtain ⟨O, hO, hpO, hsub⟩ := hnear 1 one_pos
    filter_upwards [hev, P.continuous_push.continuousAt.preimage_mem_nhds (hO.mem_nhds hpO)]
      with x hx hxO
    refine ⟨fun hG => ?_, fun hxb => h.boundary_subset_net hxb⟩
    obtain ⟨u, hu, hue⟩ := hsub ⟨hx.1 hG, hxO⟩
    refine P.depth_push_eq_one_iff.1 ?_
    rw [← hue]
    exact h.settled.shifted.2.1 i hm u hu.2
  -- inside: a regular curve
  have hd : 1 < P.depth (P.push p) := P.one_lt_depth_push hi
  have : Nonempty X.carrier := ⟨p⟩
  set γ := fun u => (N.strand i u).1 with hγ
  set c := fun u => invFun P.push (γ u) with hc
  have hcp : c s = p := by
    show invFun P.push (γ s) = p
    rw [show γ s = P.push p from hsp, leftInverse_invFun P.injective_push p]
  have hIcc : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs'.1 hs'.2
  have hγc : ContinuousAt γ s := (N.continuousOn_fst_strand i).continuousAt hIcc
  have hrange : ∀ y, 1 < P.depth y → y ∈ range P.push := fun y hy => by
    rw [P.range_push]; exact le_of_lt hy
  have hdev : ∀ᶠ u in 𝓝 s, 1 < P.depth (γ u) :=
    hγc.eventually ((isOpen_lt continuous_const P.continuous_depth).mem_nhds
      (show 1 < P.depth (γ s) by rw [show γ s = P.push p from hsp]; exact hd))
  have hpc : ∀ᶠ u in 𝓝 s, P.push (c u) = γ u :=
    hdev.mono fun u hu => invFun_eq (hrange _ hu)
  have hcs : ∀ᶠ u in 𝓝 s, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c u := by
    filter_upwards [hdev, Ioo_mem_nhds hs'.1 hs'.2] with u hu hu'
    refine ContMDiffAt.comp (g := invFun P.push) u ?_
      ((N.contMDiffOn_fst_strand i).contMDiffAt (Icc_mem_nhds hu'.1 hu'.2))
    exact (Net.contMDiffOn_invFun_range P.contMDiff_push P.injective_push
      P.injective_mfderiv_push).contMDiffAt (mem_of_superset
        ((isOpen_lt continuous_const P.continuous_depth).mem_nhds hu) fun y hy => hrange y hy)
  refine hcp ▸ Net.exists_straight_of_curve (c := c) (s₀ := s) (hcp.symm ▸ hi) hcs ?_ ?_ ?_
  · intro h0
    refine N.mfderivWithin_fst_strand_ne_zero i hs (h.settled.slice i hpl s hs) ?_ ?_
    · have : (𝓝[Icc (0 : ℝ) 1 \ {s}] s).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        exact closure_mono (fun u (hu : u ∈ Ioo s 1) => (⟨⟨hs.1.trans hu.1.le, hu.2.le⟩,
          hu.1.ne'⟩ : u ∈ Icc (0 : ℝ) 1 \ {s}))
          (by rw [closure_Ioo hs'.2.ne]; exact left_mem_Icc.2 hs'.2.le)
      exact (eventually_mem_nhdsWithin.mono fun u hu => h.settled.slice i hpl u hu.1).frequently
    · rw [mfderivWithin_of_mem_nhds hIcc,
        Filter.EventuallyEq.mfderiv_eq (show γ =ᶠ[𝓝 s] P.push ∘ c from hpc.mono fun u hu => hu.symm),
        mfderiv_comp s (P.contMDiff_push.mdifferentiableAt (by simp))
          ((hcs.self_of_nhds).mdifferentiableAt (by simp))]
      show (mfderiv (𝓡∂ 2) (𝓡∂ 2) P.push (c s)) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c s (1 : ℝ)) = 0
      rw [h0]
      exact map_zero _
  · have hcc : Tendsto c (𝓝 s) (𝓝 p) := hcp ▸ hcs.self_of_nhds.continuousAt
    filter_upwards [hcc.eventually hev, hpc, hIcc] with u hu hpu hu'
    exact hu.2 (hpu.symm ▸ Or.inr (mem_iUnion.2 ⟨i, u, hu', rfl⟩))
  · intro J hJ
    obtain ⟨η, hη, hηJ⟩ := Metric.mem_nhds_iff.1 hJ
    obtain ⟨O, hO, hpO, hsub⟩ := hnear η hη
    rw [hcp]
    filter_upwards [hev, P.continuous_push.continuousAt.preimage_mem_nhds (hO.mem_nhds hpO)]
      with x hx hxO hG
    obtain ⟨u, hu, hue⟩ := hsub ⟨hx.1 hG, hxO⟩
    refine ⟨u, hηJ (Real.ball_eq_Ioo s η ▸ hu.1), ?_⟩
    show invFun P.push (γ u) = x
    rw [show γ u = P.push x from hue, leftInverse_invFun P.injective_push x]

/-- **It is a net.** -/
theorem isNet : Net.IsNet (R.net P) := by
  refine ⟨isClosed_net, h.boundary_subset_net, fun p hp => ?_⟩
  obtain ⟨size, hS⟩ := h.exists_sizing (R := R)
  obtain ⟨Z⟩ := h.nonempty_pulledDiscs (hS := hS)
  by_cases hin : ∃ i, p ∈ (Z.disc i).openPart
  · obtain ⟨i, hi⟩ := hin
    exact (Z.pulled i).star.hasStar_of_mem_openPart ⟨hp, hi⟩
  · push Not at hin
    obtain ⟨F, t, hF, hs⟩ := h.exists_straight Z hR hp fun i e =>
      absurd (Z.disc i).centrePt_mem_openPart (e ▸ hin i)
    exact ⟨F, 2, _, hF, hs⟩

omit hR in
/-- **The faces are discs.** -/
theorem faces {x : X.carrier} (hx : x ∉ R.net P) :
    Nonempty (connectedComponentIn (R.net P)ᶜ x ≃ₜ ℝ × ℝ) := by
  have hd : 1 < P.depth (P.push x) := by
    refine lt_of_le_of_ne (P.one_le_depth_push x) fun e => hx ?_
    exact h.mem_starred_of_depth e.symm
  set S := N.starred (centreDisc U) R.angle
  have hy : P.push x ∈ Sᶜ := hx
  obtain ⟨e⟩ := R.hasDiscFaces h.settled h.insertion h.starred (P.push x) hx hd
  set K := connectedComponentIn Sᶜ (P.push x)
  have hK : K ⊆ range P.push := by
    have h1 : K ⊆ {y | 1 < P.depth y} := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
        (isOpen_lt continuous_const P.continuous_depth) (isOpen_lt P.continuous_depth
          continuous_const) (disjoint_left.2 fun y (h1 : 1 < P.depth y) (h2 : P.depth y < 1) =>
          lt_asymm h1 h2) (fun y hy' => ?_) ⟨_, mem_connectedComponentIn hy, hd⟩
      rcases lt_trichotomy (P.depth y) 1 with h1 | h1 | h1
      exacts [Or.inr h1, absurd (h.mem_starred_of_depth h1) (connectedComponentIn_subset _ _ hy'),
        Or.inl h1]
    exact h1.trans fun y (hy' : 1 < P.depth y) => by rw [P.range_push]; exact hy'.le
  have hemb := P.isClosedEmbedding_push.isEmbedding
  have himg : P.push '' (P.push ⁻¹' K) = K := image_preimage_eq_of_subset hK
  have hcomp : connectedComponentIn (R.net P)ᶜ x = P.push ⁻¹' K := by
    refine Subset.antisymm (image_subset_iff.1 ?_) ?_
    · refine (isPreconnected_connectedComponentIn.image _
        P.continuous_push.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hx)) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact show z ∈ (R.net P)ᶜ from connectedComponentIn_subset _ _ hz
    · refine IsPreconnected.subset_connectedComponentIn ?_ (mem_connectedComponentIn hy)
        fun z (hz : P.push z ∈ K) => connectedComponentIn_subset Sᶜ (P.push x) hz
      rw [← hemb.isInducing.isPreconnected_image, himg]
      exact isPreconnected_connectedComponentIn
  exact ⟨(Homeomorph.setCongr hcomp).trans ((hemb.homeomorphImage _).trans
    ((Homeomorph.setCongr himg).trans e))⟩

end IsNormal

end DefectTQFT.FRS.Network

end
