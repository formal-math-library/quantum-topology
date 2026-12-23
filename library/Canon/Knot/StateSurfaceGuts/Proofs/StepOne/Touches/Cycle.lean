/-
The words of the loops in a bundle component off the parabolic locus.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Word
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.Touches.Strips
import Canon.Lemmas.Combinatorics.InvolutionPotential
import Mathlib.Topology.Subpath

/-!
# The cycle of strips

When the chord of every strip of a bundle component off the parabolic locus has one partner at
most on either side, each strip is followed on either side by one strip.
So the strips form one cycle, a loop of the component follows it, and the words of the loops are
powers of the word once round it.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_word_mem_zpowers_of_intervalBundle`.
-/

open Set Topology Metric Manifold3 Filter Subgroup
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m} {C : Set X}
  {x : X}

/-- A component of a normal fibred submanifold holds what is over a strip up to the sides. -/
theorem IsNormalFibred.slab_mem_of_trace (hC : D.IsNormalFibred C) {i : Fin m}
    {z z' : closedBall (0 : ℂ) 1} (hz : D.slab i (z, 0) ∈ connectedComponentIn C x)
    (hz' : z' ∈ connectedComponentIn (D.middleTrace C i) z) {t : ℝ} (ht : |t| ≤ 1) :
    D.slab i (z', t) ∈ connectedComponentIn C x := by
  rw [connectedComponentIn_eq hz]
  refine ((isPreconnected_connectedComponentIn.prod isPreconnected_Icc).image _
    (D.isOpenEmbedding_slab i).continuous.continuousOn).subset_connectedComponentIn
      (s := D.slab i '' (connectedComponentIn (D.middleTrace C i) z ×ˢ Icc (-1) 1))
      ⟨(z, 0), ⟨mem_connectedComponentIn (connectedComponentIn_subset C x hz), by simp⟩, rfl⟩ ?_
      ⟨(z', t), ⟨hz', abs_le.1 ht⟩, rfl⟩
  rintro _ ⟨⟨v, s⟩, ⟨hv, hs⟩, rfl⟩
  exact (hC.slab_mem_iff i v s (abs_le.2 hs)).2 (connectedComponentIn_subset _ z hv)

/-- A point over a strip off its middle is joined to the side that it is on. -/
theorem IsNormalFibred.joinedIn_slab (hC : D.IsNormalFibred C) {i : Fin m} {b : Bool}
    {z : closedBall (0 : ℂ) 1} (hz : D.slab i (z, 0) ∈ connectedComponentIn C x) {t : ℝ}
    (ht : |t| ≤ 1) (hb : 0 < height b * t) :
    JoinedIn (connectedComponentIn C x ∩ D.middleᶜ) (D.slab i (z, t)) (D.side i b z) := by
  let γ : Path (D.slab i (z, t)) (D.side i b z) :=
    { toFun := fun s => D.slab i (z, (1 - (s : ℝ)) * t + s * height b)
      continuous_toFun := (D.isOpenEmbedding_slab i).continuous.comp (by fun_prop)
      source' := by simp
      target' := by simp [side] }
  refine ⟨γ, fun s => ⟨hC.slab_mem_of_trace hz
    (mem_connectedComponentIn (connectedComponentIn_subset C x hz)) ?_,
      slab_notMem_middle ?_⟩⟩
  · obtain ⟨ht₁, ht₂⟩ := abs_le.1 ht
    have h0 := s.2.1
    have h1 := s.2.2
    rw [abs_le]
    cases b <;> simp only [height, Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> nlinarith
  · have h0 := s.2.1
    have h1 := s.2.2
    intro h
    have key : height b * ((1 - (s : ℝ)) * t + s * height b) = (1 - s) * (height b * t) + s := by
      cases b <;> simp [height]; ring
    rw [h, mul_zero] at key
    rcases h1.lt_or_eq with h1 | h1
    · nlinarith [mul_pos (sub_pos.2 h1) hb]
    · rw [h1] at key
      simp at key

/-- A component of a fibred submanifold is path connected. -/
theorem joinedIn_component [LocallyPathConnectedSpace ↥C] {a b : X}
    (ha : a ∈ connectedComponentIn C x) (hb : b ∈ connectedComponentIn C x) :
    JoinedIn (connectedComponentIn C x) a b := by
  have h := joinedIn_of_isPreconnected (C := C) isOpen_univ isPreconnected_connectedComponentIn
    (fun y hy => ⟨connectedComponentIn_subset C x hy, mem_univ y⟩) ha hb
  refine ⟨h.somePath, fun t => ?_⟩
  rw [connectedComponentIn_eq ha]
  exact (isPreconnected_range h.somePath.continuous).subset_connectedComponentIn
    ⟨0, h.somePath.source⟩ (range_subset_iff.2 fun t => (h.somePath_mem t).1) (mem_range_self t)

/-- A strip chord may be read with its ends in their order. -/
theorem exists_lt_meetsBoth {c : D.Chord} {z : closedBall (0 : ℂ) 1} (h : D.MeetsBoth C c z) :
    ∃ d : D.Chord, d.fst < d.snd ∧ d.disc = c.disc ∧ D.MeetsBoth C d z := by
  rcases lt_or_gt_of_ne c.ne with hl | hl
  exacts [⟨c, hl, rfl, h⟩, ⟨c.swap, hl, rfl, h.1, h.2.2, h.2.1⟩]

/-- On one side a chord has one partner on each side of the others. -/
theorem eq_of_partner (hD : D.IsPrime) {c d e : D.Chord} {b b' b'' : Bool}
    (hd : Partner c b d b') (he : Partner c b e b'') (h : (d.disc, b') = (e.disc, b'')) :
    d = e ∧ b' = b'' := by
  obtain ⟨i, p, q, hne⟩ := d
  obtain ⟨i', p', q', hne'⟩ := e
  obtain ⟨rfl, rfl⟩ : i = i' ∧ b' = b'' := Prod.mk.inj h
  obtain rfl : p = p' := hD.edgeFace_injective i b' (hd.2.1.symm.trans he.2.1)
  obtain rfl : q = q' := hD.edgeFace_injective i b' (hd.2.2.symm.trans he.2.2)
  exact ⟨rfl, rfl⟩

variable [T2Space X]

/-- **A loop in a bundle component off the parabolic locus has for its word a power of one
element.** -/
theorem exists_word_mem_zpowers_of_intervalBundle (hX : IsPared P) (hD : D.IsPrime)
    (hC : D.IsNormalFibred C) (hW : IsIntervalBundlePiece P (connectedComponentIn C x))
    (hpar : Disjoint (connectedComponentIn C x) (parabolic P))
    (hone : ∀ c ∈ D.stripChords C x, ∀ b, (partners c b).Subsingleton) :
    ∃ g : FreeGroup (Fin m), ∀ γ : Path x x, (∀ t, γ t ∈ connectedComponentIn C x) →
      D.word γ ∈ zpowers g := by
  classical
  have := locallyPathConnectedSpace_of_isFibred hX.isManifold hC.isFibred
  by_cases hmid : ∀ y ∈ connectedComponentIn C x, y ∉ D.middle
  · exact ⟨1, fun γ hγ => by
      rw [D.word_eq_one_of_forall_notMem γ fun t => hmid _ (hγ t)]
      exact one_mem _⟩
  simp only [not_forall, not_not] at hmid
  obtain ⟨y₀, hy₀, hy₀m⟩ := hmid
  obtain ⟨i₀, ⟨z₀, _⟩, rfl, rfl⟩ := mem_iUnion.1 hy₀m
  obtain ⟨c₁, rfl, hc₁⟩ := exists_strip_chord hD hC hpar hy₀
  obtain ⟨c₀, hlt₀, hdisc₀, hc₀⟩ := exists_lt_meetsBoth hc₁
  rw [← hdisc₀] at hy₀
  -- the ends of the strips
  let H := {h : D.Chord × Bool // h.1 ∈ D.stripChords C x ∧ h.1.fst < h.1.snd}
  let R : H → H → Prop := fun h k =>
    Partner h.1.1 h.1.2 k.1.1 k.1.2 ∨ Partner h.1.1 h.1.2 k.1.1.swap k.1.2
  have hRsymm : ∀ {h k}, R h k → R k h := fun {h k} hk =>
    hk.imp (fun h' => h'.symm) fun h' => h'.symm.swap
  have hRuniq : ∀ h k k', R h k → R h k' → k = k' := by
    rintro ⟨⟨c, b⟩, hc, hcl⟩ ⟨⟨d, b'⟩, hd, hdl⟩ ⟨⟨e, b''⟩, he, hel⟩ h1 h2
    have hmem := fun {e} => mem_chords_of_mem_stripChords hX hD hC hW hpar (c := e)
    have key : ∀ {d' e' : D.Chord}, d' ∈ D.chords → e' ∈ D.chords → Partner c b d' b' →
        Partner c b e' b'' → d' = e' ∧ b' = b'' := fun {d' e'} hd' he' p q =>
      eq_of_partner hD p q (hone c hc b
        ⟨d', hd', p, rfl⟩ ⟨e', he', q, rfl⟩)
    rcases h1 with p | p <;> rcases h2 with q | q
    · obtain ⟨rfl, rfl⟩ := key (hmem hd) (hmem he) p q
      rfl
    · obtain ⟨rfl, rfl⟩ := key (hmem hd) (swap_mem_chords (hmem he)) p q
      exact absurd hdl hel.not_gt
    · obtain ⟨rfl, rfl⟩ := key (swap_mem_chords (hmem hd)) (hmem he) p q
      exact absurd hdl hel.not_gt
    · obtain ⟨e', rfl⟩ := key (swap_mem_chords (hmem hd)) (swap_mem_chords (hmem he)) p q
      obtain rfl : d = e := by simpa using congrArg Chord.swap e'
      rfl
  have hRex : ∀ h, ∃ k, R h k := by
    rintro ⟨⟨c, b⟩, hc, -⟩
    obtain ⟨d, hd, b', hp⟩ := isPartnerClosed_stripChords hX hD hC hW hpar c hc b
    rcases lt_or_gt_of_ne d.ne with hl | hl
    exacts [⟨⟨(d, b'), hd, hl⟩, Or.inl hp⟩,
      ⟨⟨(d.swap, b'), swap_mem_stripChords hd, hl⟩, Or.inr hp⟩]
  choose π hπ using hRex
  let τ : H → H := fun h => ⟨(h.1.1, !h.1.2), h.2⟩
  let L : H → FreeGroup (Fin m) := fun h => FreeGroup.mk [(h.1.1.disc, !h.1.2)]
  let h₀ : H := ⟨(c₀, true), ⟨z₀, hy₀, hc₀⟩, hlt₀⟩
  obtain ⟨ω, p, O, hO₀, hO, hp⟩ := Function.exists_potential_of_involutive π τ
    (fun h => hRuniq _ _ _ (hπ (π h)) (hRsymm (hπ h)))
    (fun h => Subtype.ext (Prod.ext rfl (Bool.not_not _)))
    (fun h e => by
      rcases e ▸ hπ h with h' | h' <;> exact h'.1 rfl)
    (fun h e => Bool.not_ne_self _ (congrArg (fun k : H => k.1.2) e)) L
    (fun h => by simp [L, τ, FreeGroup.inv_mk, FreeGroup.invRev]) h₀
  -- a value at a point off the middles
  let V := connectedComponentIn C x ∩ D.middleᶜ
  let Inv : X → FreeGroup (Fin m) → Prop := fun y q => ∃ h ∈ O, ∃ z,
    D.slab h.1.1.disc (z, 0) ∈ connectedComponentIn C x ∧ D.MeetsBoth C h.1.1 z ∧
      JoinedIn V (D.side h.1.1.disc h.1.2 z) y ∧ p h * q⁻¹ ∈ zpowers ω
  have hInvJ : ∀ {y y' q}, JoinedIn V y y' → (Inv y q ↔ Inv y' q) := fun {y y' q} hj =>
    ⟨fun ⟨h, ho, z, hz, hc, hh, hq⟩ => ⟨h, ho, z, hz, hc, hh.trans hj, hq⟩,
      fun ⟨h, ho, z, hz, hc, hh, hq⟩ => ⟨h, ho, z, hz, hc, hh.trans hj.symm, hq⟩⟩
  have hstep : ∀ (k : H) (z : closedBall (0 : ℂ) 1) (q : FreeGroup (Fin m)),
      D.slab k.1.1.disc (z, 0) ∈ connectedComponentIn C x → D.MeetsBoth C k.1.1 z →
      Inv (D.side k.1.1.disc k.1.2 z) q → k ∈ O ∧ p k * q⁻¹ ∈ zpowers ω := by
    rintro ⟨⟨d, b'⟩, hds, hdl⟩ z' q hz' hd ⟨⟨⟨c, b⟩, hcs, hcl⟩, ho, z, hz, hc, hj, hq⟩
    rcases eq_or_partner_of_joinedIn hX hD hC hW hz hc hz' hd hj with ⟨e, rfl | rfl⟩ | hk
    · obtain rfl : b = b' := (Prod.mk.inj e).2
      exact ⟨ho, hq⟩
    · exact absurd hdl hcl.not_gt
    · rw [← hRuniq _ _ ⟨(d, b'), hds, hdl⟩ (hπ ⟨(c, b), hcs, hcl⟩) hk]
      refine ⟨(hO _ ho).1, ?_⟩
      have := mul_mem (hp _ ho).1 hq
      rwa [← mul_assoc, inv_mul_cancel_right] at this
  have hflip : ∀ (i : Fin m) (b : Bool) (z : closedBall (0 : ℂ) 1) (q : FreeGroup (Fin m)),
      D.slab i (z, 0) ∈ connectedComponentIn C x → Inv (D.side i b z) q →
        Inv (D.side i (!b) z) (q * FreeGroup.mk [(i, !b)]) := by
    intro i b z q hz hq
    obtain ⟨d₁, rfl, hd₁⟩ := exists_strip_chord hD hC hpar hz
    obtain ⟨d, hdl, hdd, hd⟩ := exists_lt_meetsBoth hd₁
    rw [← hdd] at hz hq ⊢
    obtain ⟨ho, hk⟩ := hstep ⟨(d, b), ⟨z, hz, hd⟩, hdl⟩ z q hz hd hq
    have hs := hC.joinedIn_side x (!b) hz
      (mem_connectedComponentIn (connectedComponentIn_subset C x hz))
    refine ⟨_, (hO _ ho).2, z, hz, hd, hs, ?_⟩
    obtain ⟨j, hj⟩ := mem_zpowers_iff.1 hk
    obtain ⟨l, hl⟩ := mem_zpowers_iff.1 (hp _ ho).2
    refine mem_zpowers_iff.2 ⟨l + j, ?_⟩
    rw [zpow_add, hj, hl]
    simp only [L]
    group
  have hflip' : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (q : FreeGroup (Fin m)),
      D.slab i (z, 0) ∈ connectedComponentIn C x →
        (Inv (D.side i false z) (q * (FreeGroup.of i)⁻¹) ↔ Inv (D.side i true z) q) := by
    intro i z q hz
    constructor <;> intro h
    · have := hflip i false z _ hz h
      rwa [show FreeGroup.mk [(i, !false)] = FreeGroup.of i from rfl, inv_mul_cancel_right] at this
    · simpa [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl] using
        hflip i true z _ hz h
  -- the value along a path
  set x₁ := D.side c₀.disc true z₀
  have hx₁ : x₁ ∈ connectedComponentIn C x := hC.side_mem_component true hy₀
  suffices key : ∀ γ : Path x₁ x₁, (∀ t, γ t ∈ connectedComponentIn C x) →
      D.word γ ∈ zpowers ((p h₀)⁻¹ * ω * p h₀) by
    have hxx : x ∈ connectedComponentIn C x := mem_connectedComponentIn
      (connectedComponentIn_nonempty_iff.1 ⟨_, hx₁⟩)
    obtain ⟨a, ha⟩ := joinedIn_component hxx hx₁
    refine ⟨D.word a * ((p h₀)⁻¹ * ω * p h₀) * (D.word a)⁻¹, fun γ hγ => ?_⟩
    have hmem : ∀ t, (a.symm.trans γ).trans a t ∈ connectedComponentIn C x := by
      have h1 : range ((a.symm.trans γ).trans a) ⊆ connectedComponentIn C x := by
        simp only [Path.trans_range, Path.symm_range, union_subset_iff, range_subset_iff]
        exact ⟨⟨ha, hγ⟩, ha⟩
      exact fun t => h1 (mem_range_self t)
    obtain ⟨n, hn⟩ := mem_zpowers_iff.1 (key _ hmem)
    refine mem_zpowers_iff.2 ⟨n, ?_⟩
    rw [conj_zpow, hn, word_trans, word_trans, word_symm]
    group
  intro γ hγ
  let u : I → FreeGroup (Fin m) := fun t => p h₀ * (D.crossings.lift γ t).val
  let Good : I → Prop := fun t => (γ t ∉ D.middle → Inv (γ t) (u t)) ∧
    ∀ i z, γ t = D.slab i (z, 0) → Inv (D.side i true z) (u t)
  have hlc : IsLocallyConstant Good := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    by_cases ht : γ t ∈ D.middle
    · obtain ⟨i, ⟨z, _⟩, rfl, hzt⟩ := mem_iUnion.1 ht
      have hU : IsOpen (D.slab i '' (univ ×ˢ Ioo (-1 : ℝ) 1)) :=
        (D.isOpenEmbedding_slab i).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
      obtain ⟨a, b, htab, hnhds, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
        ((hU.preimage γ.continuous).mem_nhds
          (show γ t ∈ D.slab i '' _ from ⟨_, by simp, hzt⟩))
      have hev := eventually_lift_eq (D := D) γ (a := some i) (s := t)
        (show γ t ∈ range (D.slab i) from ⟨_, hzt⟩)
      filter_upwards [hnhds, hev] with t' ht' hlift
      obtain ⟨⟨z', s⟩, ⟨-, hs⟩, hzt'⟩ := hsub ht'
      have hzW : D.slab i (z, 0) ∈ connectedComponentIn C x := hzt ▸ hγ t
      have hpre : IsPreconnected (Prod.fst '' (D.slab i ⁻¹' (γ '' Icc a b))) := by
        refine IsPreconnected.image ?_ _ continuous_fst.continuousOn
        rw [← (D.isOpenEmbedding_slab i).isEmbedding.isInducing.isPreconnected_image,
          image_preimage_eq_of_subset]
        · exact isPreconnected_Icc.image _ γ.continuous.continuousOn
        · rintro _ ⟨v, hv, rfl⟩
          obtain ⟨w, -, hw⟩ := hsub hv
          exact ⟨w, hw⟩
      have hz' : z' ∈ connectedComponentIn (D.middleTrace C i) z := by
        refine hpre.subset_connectedComponentIn
          ⟨(z, 0), ⟨t, htab, hzt.symm⟩, rfl⟩ ?_ ⟨(z', s), ⟨t', ht', hzt'.symm⟩, rfl⟩
        rintro _ ⟨⟨w, r⟩, ⟨v, hv, hvw⟩, rfl⟩
        obtain ⟨⟨w', r'⟩, ⟨-, hr⟩, hw'⟩ := hsub hv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((D.isOpenEmbedding_slab i).injective (hw'.trans hvw))
        exact (hC.slab_mem_iff i w' r' (abs_le.2 ⟨hr.1.le, hr.2.le⟩)).1
          (hvw ▸ connectedComponentIn_subset C x (hγ v))
      have hz'W := hC.slab_mem_of_trace hzW hz' (t := 0) (by simp)
      have hi : ∀ j w, γ t' = D.slab j (w, 0) → j = i ∧ s = 0 ∧ w = z' := by
        intro j w e
        obtain rfl : j = i := by
          by_contra hne
          exact disjoint_left.1 (D.disjoint_range hne) ⟨_, e.symm⟩ ⟨_, hzt'⟩
        obtain ⟨rfl, rfl⟩ :=
          Prod.mk.inj ((D.isOpenEmbedding_slab j).injective (hzt'.trans e))
        exact ⟨rfl, rfl, rfl⟩
      have hu : u t' = u t * if 0 ≤ s then 1 else (FreeGroup.of i)⁻¹ := by
        simp only [u, hlift, ← hzt, ← hzt', crossings_g_slab, le_refl, if_true]
        split_ifs with h <;> simp [mul_assoc]
      refine propext (Iff.trans ?_ ((hInvJ (hC.joinedIn_side x true hzW hz')).symm.trans
        ⟨fun h => ⟨fun hn => absurd ht hn, fun j w e => ?_⟩, fun h => h.2 i z hzt.symm⟩))
      swap
      · obtain rfl : j = i := by
          by_contra hne
          exact disjoint_left.1 (D.disjoint_range hne) ⟨_, e.symm⟩ ⟨_, hzt⟩
        obtain ⟨rfl, -⟩ := Prod.mk.inj ((D.isOpenEmbedding_slab j).injective (hzt.trans e))
        exact h
      rcases lt_trichotomy s 0 with hs0 | rfl | hs0
      · rw [show Good t' ↔ Inv (γ t') (u t') from ⟨fun h => h.1 (hzt' ▸
            slab_notMem_middle hs0.ne), fun h => ⟨fun _ => h, fun j w e =>
              absurd (hi j w e).2.1 hs0.ne⟩⟩, ← hzt', hInvJ (hC.joinedIn_slab (b := false) hz'W
            (abs_le.2 ⟨hs.1.le, hs.2.le⟩) (by simpa [height] using hs0)), hu,
          if_neg hs0.not_ge]
        exact hflip' i z' _ hz'W
      · rw [if_pos le_rfl, mul_one] at hu
        exact ⟨fun h => hu ▸ h.2 i z' hzt'.symm, fun h => ⟨fun hn => absurd (hzt' ▸
          mem_iUnion.2 ⟨i, _, rfl, rfl⟩) hn, fun j w e => by
            obtain ⟨rfl, -, rfl⟩ := hi j w e
            exact hu ▸ h⟩⟩
      · rw [show Good t' ↔ Inv (γ t') (u t') from ⟨fun h => h.1 (hzt' ▸
            slab_notMem_middle hs0.ne'), fun h => ⟨fun _ => h, fun j w e =>
              absurd (hi j w e).2.1 hs0.ne'⟩⟩, ← hzt', hInvJ (hC.joinedIn_slab (b := true) hz'W
            (abs_le.2 ⟨hs.1.le, hs.2.le⟩) (by simpa [height] using hs0)), hu,
          if_pos hs0.le, mul_one]
    · obtain ⟨a, b, htab, hnhds, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
        ((D.isClosed_middle.isOpen_compl.preimage γ.continuous).mem_nhds ht)
      filter_upwards [hnhds] with t' ht'
      have hu : u t' = u t := by
        simp only [u]
        rw [lift_val_eq_of_forall_notMem γ (a := t') (b := t) fun v hv =>
          hsub (uIcc_subset_Icc ht' htab hv)]
      have hj : JoinedIn V (γ t') (γ t) := by
        refine ⟨γ.subpath t' t, fun v => ?_⟩
        obtain ⟨v', hv', e⟩ := (γ.range_subpath t' t).subset (mem_range_self v)
        exact e ▸ ⟨hγ v', hsub (uIcc_subset_Icc ht' htab hv')⟩
      have hg : ∀ v, v ∈ Icc a b → (Good v ↔ Inv (γ v) (u v)) := fun v hv =>
        ⟨fun h => h.1 (hsub hv), fun h => ⟨fun _ => h, fun i z e =>
          absurd (e ▸ mem_iUnion.2 ⟨i, _, rfl, rfl⟩) (hsub hv)⟩⟩
      exact propext (by rw [hg t' ht', hg t htab, hInvJ hj, hu])
  have hx₁m : x₁ ∉ D.middle := slab_notMem_middle (by simp [height])
  have h0 : Good 0 := by
    refine ⟨fun _ => ⟨h₀, hO₀, z₀, hy₀, hc₀, ?_, ?_⟩, fun i z e => absurd
      (γ.source ▸ e ▸ mem_iUnion.2 ⟨i, _, rfl, rfl⟩) hx₁m⟩
    · rw [γ.source]
      exact hC.joinedIn_side x true hy₀
        (mem_connectedComponentIn (connectedComponentIn_subset C x hy₀))
    · simp [u, D.crossings.lift_zero]
  have h1 := ((hlc.apply_eq_of_preconnectedSpace 0 1) ▸ h0 : Good 1).1 (by rwa [γ.target])
  rw [γ.target] at h1
  obtain ⟨n, hn⟩ := mem_zpowers_iff.1 (hstep h₀ z₀ _ hy₀ hc₀ h1).2
  refine mem_zpowers_iff.2 ⟨-n, ?_⟩
  have e : (D.crossings.lift γ 1).val = D.word γ := rfl
  simp only [u, e] at hn
  rw [zpow_neg, show (p h₀)⁻¹ * ω * p h₀ = (p h₀)⁻¹ * ω * ((p h₀)⁻¹)⁻¹ by rw [inv_inv],
    conj_zpow, hn]
  group

end SkeinStructure.Guts.DiscSystem

end
