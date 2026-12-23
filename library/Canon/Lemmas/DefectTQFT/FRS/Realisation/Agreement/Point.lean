/-
Two drawn networks at a common point of their nets away from the discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Rim

/-!
# Drawn networks at the points off their discs

Off the discs of a drawing the network is the pushed net, near a point of it one ribbon.  Where
two nets agree and both drawings are off their discs, the ribbons of one run along those of the
other, in the same colour, everywhere nearby forwards or everywhere nearby backwards; along the
boundary always forwards.  So the direction is constant along connected parts of the nets, and
that of a part which meets the rim of a common disc is that at the rim.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.agreedPoints_of_isPreconnected`: agreed points spread along
  connected common parts of the nets.
* `DefectTQFT.FRS.IsDrawnAlong.agreedPoints_of_boundary`: at the boundary they always agree.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D}

namespace IsDrawnAlong

variable {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {K : Network X}
  (hK : IsDrawnAlong P G V E disc K) {x : X.carrier}
  (hx : ∀ q ∈ V ∪ E, x ∉ (disc q).openPart)
include hK hx

/-- A point of the net off the discs is passed by a ribbon at an inner time. -/
theorem exists_strand_of_off (hxG : x ∈ G) :
    ∃ r, ∃ s ∈ Ioo (0 : ℝ) 1, (K.strand r s).1 = P.push x := by
  rcases (hK.eventually_trace_iff hx).self_of_nhds.2 hxG with h | h
  · obtain ⟨c, hc⟩ := mem_iUnion.1 h
    exact absurd hc (hK.push_notMem_plaque_of_off hx c)
  obtain ⟨r, s, hs, e⟩ := mem_iUnion.1 h
  replace e : (K.strand r s).1 = P.push x := e
  have hend : ∀ b : Fin K.graph.ribbons × Bool,
      (K.strand b.1 (RibbonGraphB.level b.2)).1 ≠ P.push x := fun b h' => by
    by_cases hb : K.graph.IsFree b
    · rcases hK.free_end b hb with h'' | h'' <;> rw [h'] at h''
      · linarith [show P.depth (P.push x) < 1 / 2 from h'', P.one_le_depth_push x]
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (P.push_mem_zones_iff.1 h'')
        exact hK.notMem_zone_of_off hx i ((P.zone i).openPart_subset_carrier hi)
    · obtain ⟨i, p, hp, e'⟩ := K.exists_plaque_eq_of_not_isFree hb
      exact hK.push_notMem_plaque_of_off hx i
        ⟨p, hp, (congrArg Prod.fst e').symm.trans h'⟩
  refine ⟨r, s, ⟨lt_of_le_of_ne hs.1 fun h' => hend (r, false) ?_,
    lt_of_le_of_ne hs.2 fun h' => hend (r, true) ?_⟩, e⟩
  · rw [show RibbonGraphB.level false = 0 from rfl, h']; exact e
  · rw [show RibbonGraphB.level true = 1 from rfl, ← h']; exact e

end IsDrawnAlong

variable {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
  {K K' : Network X}

/-- **Forwards or backwards**: near a common point off the discs the points of the first network
are points of the second in the same colour and direction, or none of them is one in the same
direction. -/
theorem IsDrawnAlong.sameAt_cases (hK : IsDrawnAlong P G V E disc K)
    (hK' : IsDrawnAlong P G' V' E' disc' K') {x : X.carrier}
    (hx : ∀ q ∈ V ∪ E, x ∉ (disc q).openPart) (hx' : ∀ q ∈ V' ∪ E', x ∉ (disc' q).openPart)
    (hxG : x ∈ G) (hGG' : ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G') :
    K.agreedPoints K' ∈ 𝓝 (P.push x) ∨
    (x ∈ (𝓡∂ 2).interior X.carrier ∧
      ∀ᶠ y in 𝓝 (P.push x), ∀ r, ∀ v ∈ Icc (0 : ℝ) 1, (K.strand r v).1 = y →
        ∀ ρ, ∀ w ∈ Icc (0 : ℝ) 1,
          ¬ SameAt (K.strand r) (K.framing r) v (K'.strand ρ) (K'.framing ρ) w) := by
  obtain ⟨r, s, hs, he⟩ := hK.exists_strand_of_off hx hxG
  have hsI := Ioo_subset_Icc_self hs
  have hxG' : x ∈ G' := hGG'.self_of_nhds.1 hxG
  obtain ⟨r', u, hu, he'⟩ := hK'.exists_strand_of_off hx' hxG'
  have huI := Ioo_subset_Icc_self hu
  have hrr := (hK.eventually_mem_reach_of_off hx).self_of_nhds
  have hp : K.strand r s = K'.strand r' u := Prod.ext (he.trans he'.symm)
    ((hK.planar.slice r s hsI (by rw [he]; exact hrr)).trans
      (hK'.planar.slice r' u huI (by rw [he']; exact hrr)).symm)
  -- the points of the first are points of the second
  have hsub : ∀ᶠ y in 𝓝 (P.push x), ∀ ρ, ∀ v ∈ Icc (0 : ℝ) 1, (K.strand ρ v).1 = y →
      ∃ ρ' : Fin K'.graph.ribbons, ∃ w ∈ Icc (0 : ℝ) 1, K.strand ρ v = K'.strand ρ' w := by
    obtain ⟨T, hT, hTo⟩ := eventually_nhds_iff.1 ((hK'.eventually_trace_iff hx').and hGG')
    obtain ⟨T', hT', rfl⟩ := P.isClosedEmbedding_push.isInducing.isOpen_iff.1 hTo.1
    have hc : ∀ c, ∀ᶠ y in 𝓝 (P.push x), y ∉ K'.plaque c '' RibbonGraphB.unitSquare := fun c =>
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (K'.plaque_contMDiffOn c).continuousOn).isClosed.isOpen_compl.mem_nhds
          (hK'.push_notMem_plaque_of_off hx' c)
    filter_upwards [hT'.mem_nhds hTo.2, eventually_all.2 hc, hK.eventually_strand_subset hx,
      hK.eventually_mem_reach_of_off hx] with y hyT hyc hyG hyr ρ v hv e
    obtain ⟨z, rfl, hzG⟩ := hyG ρ v hv e
    rcases (hT z hyT).1.2 ((hT z hyT).2.1 hzG) with h | h
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      exact absurd hc (hyc c)
    · obtain ⟨ρ', w, hw, e'⟩ := mem_iUnion.1 h
      replace e' : (K'.strand ρ' w).1 = P.push z := e'
      exact ⟨ρ', w, hw, Prod.ext (e.trans e'.symm)
        ((hK.planar.slice ρ v hv (by rw [e]; exact hyr)).trans
          (hK'.planar.slice ρ' w hw (by rw [e']; exact hyr)).symm)⟩
  have hcont : ContinuousAt (fun v => (K.strand r v).1) s :=
    (continuous_fst.comp_continuousOn (K.strand_contMDiffOn r).continuousOn).continuousAt
      (Icc_mem_nhds hs.1 hs.2)
  have hcover : ∀ᶠ v in 𝓝 s, ∃ ρ, ∃ w ∈ Icc (0 : ℝ) 1, K.strand r v = K'.strand ρ w := by
    filter_upwards [hcont.preimage_mem_nhds (he.symm ▸ hsub), Icc_mem_nhds hs.1 hs.2]
      with v hv hvI using hv r v hvI rfl
  obtain ⟨η, ψ, hη, hI, hψs, hψc, hψ, hdir⟩ := Network.exists_germ hs hu hp hcover
  have hsη : s ∈ Ioo (s - η) (s + η) := ⟨by linarith, by linarith⟩
  have hev := (hK.eventually_eq_strand hx hsI he hη).and (hK.eventually_mem_reach_of_off hx)
  -- the colours are equal, and along the boundary the ribbons run forwards
  have hcol : K'.colouring.ribbon r' = K.colouring.ribbon r ∧
      (x ∉ (𝓡∂ 2).interior X.carrier → StrictMonoOn ψ (Icc (s - η) (s + η))) := by
    rcases eq_or_lt_of_le (P.one_le_depth_push x) with h1 | h1
    · have hb := P.depth_push_eq_one_iff.1 h1.symm
      have hnr : x ∉ range X.bdryPt := fun h => hK.notMem_markSet_of_off hx (Or.inr h)
      have hpr := (P.push_boundary x hb).2
      obtain ⟨hm, hcol⟩ := hK.planar.line r s hsI (by rw [he]; exact hrr)
        (by rw [he]; exact h1.symm)
      obtain ⟨hm', hcol'⟩ := hK'.planar.line r' u huI (by rw [he']; exact hrr)
        (by rw [he']; exact h1.symm)
      refine ⟨(hcol' ⟨x, hb, hnr⟩ (by rw [he']; exact hpr)).trans
        (hcol ⟨x, hb, hnr⟩ (by rw [he]; exact hpr)).symm,
        fun _ => hdir.resolve_right fun ha => ?_⟩
      obtain ⟨a, ha0, hav⟩ := Network.exists_velocity_eq_neg_smul hI hψc ha hsη hψ
      rw [hψs] at hav
      obtain ⟨n, hn⟩ := P.exists_mfderiv_depth_neg (x := (K.strand r s).1)
        (by rw [he]; exact h1.symm.le)
      have h' := hK'.module_forward r' hm' u huI
      rw [show (K'.strand r' u).1 = (K.strand r s).1 from congrArg Prod.fst hp.symm] at h'
      exact IsPositivePair.not_of_smul_neg ha0 (congrArg Prod.fst hav)
        (hK.module_forward r hm s hsI n hn) (h' n hn)
    · refine ⟨(hK'.planar.inner r' u huI (by rw [he']; exact hrr) (by rw [he']; exact h1)).trans
        (hK.planar.inner r s hsI (by rw [he]; exact hrr) (by rw [he]; exact h1)).symm,
        fun h => absurd (?_ : x ∈ (𝓡∂ 2).interior X.carrier) h⟩
      rw [← ModelWithCorners.compl_boundary]
      exact fun hb => h1.ne ((P.push_boundary x hb).1.symm)
  rcases hdir with hmono | ha
  · refine Or.inl (hev.mono fun y hy ρ v hv e => ?_)
    subst e
    obtain ⟨hstr, hyr⟩ := hy
    obtain ⟨rfl, hv'⟩ := hstr ρ v hv rfl
    obtain ⟨hw, hpos⟩ := hψ v (Ioo_subset_Icc_self hv')
    exact ⟨r', ψ v, Ioo_subset_Icc_self hw, ⟨hpos, by
      rw [hK.planar.framing ρ v hv hyr, hK'.planar.framing r' (ψ v) (Ioo_subset_Icc_self hw)
        (by rw [← hpos]; exact hyr)],
      Network.exists_velocity_eq_smul hI hψc hmono hv' hψ⟩, hcol.1⟩
  · refine Or.inr ⟨by_contra fun h => ?_, hev.mono fun y hy ρ v hv e ρ' w hw hsame => ?_⟩
    · have h1 : s - η ∈ Icc (s - η) (s + η) := ⟨le_rfl, by linarith⟩
      exact lt_asymm (ha h1 (Ioo_subset_Icc_self hsη) hsη.1)
        (hcol.2 h h1 (Ioo_subset_Icc_self hsη) hsη.1)
    · subst e
      obtain ⟨rfl, hv'⟩ := hy.1 ρ v hv rfl
      obtain ⟨hψI, hpos⟩ := hψ v (Ioo_subset_Icc_self hv')
      obtain ⟨e1, -, a, ha0, hva⟩ := hsame
      obtain ⟨rfl, rfl⟩ := K'.strand_injective ρ' r' w hw (ψ v) (Ioo_subset_Icc_self hψI)
        (e1.symm.trans hpos)
      obtain ⟨b, hb0, hvb⟩ := Network.exists_velocity_eq_neg_smul hI hψc ha hv' hψ
      have h0 : (a - b) • curveVelocity (K'.strand ρ') (ψ v) = 0 := by
        rw [sub_smul, ← hva, ← hvb, sub_self]
      exact (K'.isFramedCurve ρ').velocity_ne_zero hw
        ((smul_eq_zero.1 h0).resolve_left (by linarith))

/-- Agreement of the first with the second near a point off the discs is agreement of the second
with the first. -/
theorem IsDrawnAlong.push_mem_interior_agreedPoints_symm (hK : IsDrawnAlong P G V E disc K)
    (hK' : IsDrawnAlong P G' V' E' disc' K') {x : X.carrier}
    (hx : x ∉ ⋃ q ∈ V ∪ E, (disc q).openPart) (hx' : x ∉ ⋃ q ∈ V' ∪ E', (disc' q).openPart)
    (hxG : x ∈ G) (hGG' : ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G')
    (h : P.push x ∈ interior (K.agreedPoints K')) :
    P.push x ∈ interior (K'.agreedPoints K) := by
  simp only [mem_iUnion, not_exists] at hx hx'
  rcases hK'.sameAt_cases hK hx' hx (hGG'.self_of_nhds.1 hxG) (hGG'.mono fun _ h => h.symm)
    with h' | ⟨-, h'⟩
  · exact mem_interior_iff_mem_nhds.2 h'
  · obtain ⟨r, s, hs, he⟩ := hK.exists_strand_of_off hx hxG
    obtain ⟨ρ, w, hw, hsame, -⟩ := interior_subset h r s (Ioo_subset_Icc_self hs) he
    exact absurd hsame.symm
      (h'.self_of_nhds ρ w hw ((congrArg Prod.fst hsame.1).symm.trans he) r s
        (Ioo_subset_Icc_self hs))

/-- **Agreed points spread** along connected common parts of the nets off both families of
discs, in both directions at once. -/
theorem IsDrawnAlong.agreedPoints_of_isPreconnected (hK : IsDrawnAlong P G V E disc K)
    (hK' : IsDrawnAlong P G' V' E' disc' K') {S : Set X.carrier} (hS : IsPreconnected S)
    (hSG : S ⊆ G) (hout : ∀ x ∈ S, x ∉ ⋃ q ∈ V ∪ E, (disc q).openPart)
    (hout' : ∀ x ∈ S, x ∉ ⋃ q ∈ V' ∪ E', (disc' q).openPart)
    (hGG' : ∀ x ∈ S, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G') {x₀ : X.carrier} (hx₀ : x₀ ∈ S)
    (h₀ : P.push x₀ ∈ interior (K.agreedPoints K')) {x : X.carrier} (hx : x ∈ S) :
    P.push x ∈ interior (K.agreedPoints K') ∧ P.push x ∈ interior (K'.agreedPoints K) := by
  set T := {y | ∀ r, ∀ v ∈ Icc (0 : ℝ) 1, (K.strand r v).1 = y → ∀ ρ, ∀ w ∈ Icc (0 : ℝ) 1,
    ¬ SameAt (K.strand r) (K.framing r) v (K'.strand ρ) (K'.framing ρ) w} with hT
  have hoff : ∀ z ∈ S, ∀ q ∈ V ∪ E, z ∉ (disc q).openPart := fun z hz q hq h =>
    hout z hz (mem_iUnion₂.2 ⟨q, hq, h⟩)
  have hoff' : ∀ z ∈ S, ∀ q ∈ V' ∪ E', z ∉ (disc' q).openPart := fun z hz q hq h =>
    hout' z hz (mem_iUnion₂.2 ⟨q, hq, h⟩)
  have hcases : ∀ z ∈ S, P.push z ∈ interior (K.agreedPoints K') ∨ P.push z ∈ interior T :=
    fun z hz => (hK.sameAt_cases hK' (hoff z hz) (hoff' z hz) (hSG hz) (hGG' z hz)).imp
      mem_interior_iff_mem_nhds.2 fun h => mem_interior_iff_mem_nhds.2 h.2
  suffices h : P.push x ∈ interior (K.agreedPoints K') from
    ⟨h, hK.push_mem_interior_agreedPoints_symm hK' (hout x hx) (hout' x hx) (hSG hx) (hGG' x hx) h⟩
  by_contra hne
  obtain ⟨z, hz, h1, h2⟩ := hS _ _ (isOpen_interior.preimage P.continuous_push)
    (isOpen_interior.preimage P.continuous_push) (fun z hz => hcases z hz) ⟨x₀, hx₀, h₀⟩
    ⟨x, hx, (hcases x hx).resolve_left hne⟩
  obtain ⟨r, s, hs, he⟩ := hK.exists_strand_of_off (hoff z hz) (hSG hz)
  obtain ⟨ρ, w, hw, hsame, -⟩ := interior_subset h1 r s (Ioo_subset_Icc_self hs) he
  exact interior_subset h2 r s (Ioo_subset_Icc_self hs) he ρ w hw hsame

/-- **At boundary points off the discs two drawn networks agree**, as module ribbons run
positively. -/
theorem IsDrawnAlong.agreedPoints_of_boundary (hK : IsDrawnAlong P G V E disc K)
    (hK' : IsDrawnAlong P G' V' E' disc' K') {x : X.carrier}
    (hx : x ∈ (𝓡∂ 2).boundary X.carrier) (hout : x ∉ ⋃ q ∈ V ∪ E, (disc q).openPart)
    (hout' : x ∉ ⋃ q ∈ V' ∪ E', (disc' q).openPart) (hGG' : ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G') :
    P.push x ∈ interior (K.agreedPoints K') := by
  simp only [mem_iUnion, not_exists] at hout hout'
  by_cases hxG : x ∈ G
  · rcases hK.sameAt_cases hK' hout hout' hxG hGG' with h | ⟨hI, -⟩
    · exact mem_interior_iff_mem_nhds.2 h
    · rw [← ModelWithCorners.compl_boundary] at hI
      exact absurd hx hI
  · exact absurd ((hK.eventually_trace_iff hout).self_of_nhds.1
      (hK.covered _ (P.push_boundary x hx).1)) hxG

end DefectTQFT.FRS

end
