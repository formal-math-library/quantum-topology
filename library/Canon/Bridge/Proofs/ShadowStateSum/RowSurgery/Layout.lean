import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Presents
import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Turn
import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Turned
import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.KeptLink
import Canon.Bridge.Proofs.ShadowStateSum.Picture.Tubes
import Canon.Bridge.Proofs.ShadowStateSum.Traced.FullWord

/-!
# The surgery link of the data of a row

The data of a row have a link: the components of the labels, with the blackboard framings changed
by the integers of the data, and the meridians of the pairs. Surgery on it gives every manifold
with pictures in the used parts of the blocks that fit together, up to one flat unknot for each
block but one.

## Main definitions

* `Canon.ShadowRow.RowData.turnAlong`: the turn along a used arc.

## Main results

* `Canon.ShadowRow.RowData.exists_surgeryLink`
-/

open Set Metric Function Topology Filter
open scoped Real ContDiff Manifold

noncomputable section

namespace Canon.ShadowRow

open ChainMail CraneYetter Link Link.IsOpenTubeFamily
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The push of a block preserves the orientation. -/
theorem isTopologicallyOrientationPreservingAt_push {σ : Type} [DecidableEq σ]
    {L L' : List (σ × Bool)} {n : ℕ} {sd : Fin 5 → σ × Bool} {G : E ≃ₜ E}
    (hG : IsBlockPush L L' n sd G) (z : E) :
    IsTopologicallyOrientationPreservingAt (standardOrientation 3) (standardOrientation 3) G z := by
  set c := blockShift n
  have hd : ∀ x : E, HasFDerivAt (fun y => c + y) (ContinuousLinearMap.id ℝ E) x := fun x =>
    (hasFDerivAt_id x).const_add c
  have ht : IsTopologicallyOrientationPreserving (standardOrientation 3) (standardOrientation 3)
      fun y : E => c + y := by
    refine isTopologicallyOrientationPreserving_of_mdifferentiable
      (fun x => (hd x).differentiableAt.mdifferentiableAt) fun x => ?_
    rw [show differential (𝓡 3) (𝓡 3) (fun y : E => c + y) x = _ from (hd x).hasMFDerivAt.mfderiv]
    exact (preservesOrientation_self_iff_det_pos _ _).2 (by simp)
  refine (isTopologicallyOrientationPreserving_of_at G.continuous G.injective
    (x := (0 : E)) ((ht.at 0).congr ?_)).at z
  have hlow : ∀ᶠ y : E in 𝓝 0, y 1 < 23 :=
    (EuclideanSpace.proj (1 : Fin 3) : E →L[ℝ] ℝ).continuous.continuousAt.eventually
      (gt_mem_nhds (by simp))
  filter_upwards [hlow] with y hy using (hG.apply_low y hy.le).symm

theorem starInner_subset_starOuter : starInner ⊆ starOuter := by
  rintro x (⟨⟨a, a'⟩, ⟨b, b'⟩, c⟩ | ⟨k, a, c, b, b'⟩)
  · exact .inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  · exact .inr ⟨k, by linarith, by linarith, b, by linarith⟩

/-- The middle of an arc and its ribbon are low. -/
theorem ribbonTube_apply_one_le (B : BlockArcs) (a : Fin 10) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {e : ℂ} (he : ‖e‖ ≤ 1) : ribbonTube (B.arc a) (s, e) 1 ≤ 23 := by
  linarith [(B.arc_mem a s hs).2.1.2, (abs_le.1 (abs_ribbonTube_sub_le (B.arc a) s he 1)).2]

namespace RowData

variable {ν σ τ : Type} [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ]
  (R : RowData ν σ τ)

/-- The turn along an arc for the angles of the turns of the labels: that of its label on the
turning arc, none elsewhere. -/
def turnAlong (θ : τ → ℝ → ℝ) (ξ : ν) (a : Fin 10) (s : ℝ) : Circle :=
  if R.turningArc (R.arcLabel ξ a) = (ξ, a) then Circle.exp (2 * π * θ (R.arcLabel ξ a) s) else 1

variable [Fintype τ]

/-- **The surgery link of the data.** It is the link of the used strands of the full row, numbered
by the labels and the pairs, with framings off the blackboard ones by those of the data, and a
manifold in blocks along it presents it up to flat unknots. -/
theorem exists_surgeryLink (hne : ∀ c, (R.slots c).Nonempty) :
    ∃ (M : Link) (hM : ∀ i t, deriv (M.shadow i) t ≠ 0)
      (φ₁ : Fin M.numComponents → ℝ → E) (h₁ : ∀ i, IsFraming (M.curve i) (φ₁ i))
      (ec : τ → Fin M.numComponents) (dc : σ → Fin M.numComponents) (θ : τ → ℝ → ℝ),
      (∀ Δ, Continuous (θ Δ) ∧ (∀ s ≤ 1 / 4, θ Δ s = 0) ∧
        ∀ s, 3 / 4 ≤ s → θ Δ s = R.framing Δ) ∧
      Bijective (Sum.elim ec dc) ∧
      R.isBlockRow_full.rowArcs.IsUsedLink R.keptSlots M ∧
      (∀ x, ∀ m ∈ sideUsed R.keptSlots x,
        rowStrand R.fullBlocks R.fullCaps x m 25 ∈
          range (M.curve (R.fullLabel ec (pairSlot x m)))) ∧
      (∀ c, M.curve (dc c) = fun s =>
        pairMeridian R.fullCaps (R.fullCaps.idxOf (.inl (c, false), true)) (-(2 * π * s))) ∧
      (∀ Δ, (⟨M, φ₁, h₁⟩ : SpatialFramedLink).framingNumber (ec Δ) -
        (M.blackboard hM).framingNumber (ec Δ) = R.framing Δ) ∧
      (∀ c, (⟨M, φ₁, h₁⟩ : SpatialFramedLink).framingNumber (dc c) =
        (M.blackboard hM).framingNumber (dc c)) ∧
      ∀ (Y : ClosedOrientedManifold 3) [ConnectedSpace Y.carrier] {region : ν → Set Y.carrier}
        {face : σ → Set Y.carrier} {H : σ → Y.carrier → ℂ × ℝ}
        {rim : ν → Fin 10 → Set Y.carrier} {angle : ν → Fin 10 → Y.carrier → Circle}
        {torus : τ → Circle × ℂ → Y.carrier}
        (P : ∀ ξ, UsedPicture (R.pattern ξ).arcs (R.fingers ξ) (R.usedArcs ξ) (region ξ)
          (fun k => face (R.side ξ k).1) (fun k => faceChart H (R.side ξ k)) (rim ξ) (angle ξ)),
        IsUsedSpace (fun ξ => (R.pattern ξ).arcs) (fun ξ => R.fingers ξ) (fun ξ => R.usedArcs ξ)
            R.side (fun ξ => (P ξ).picture) (R.turnAlong θ) region face rim angle torus R.arcLabel →
        ∀ {ξ₀ : ν} {y₀ : Y.carrier}, region ξ₀ ∈ 𝓝 y₀ → ∀ {z₀ : E},
          (P ξ₀).picture y₀ = toSphereThree z₀ → z₀ ∉ starOuter →
          IsTopologicallyOrientationPreservingAt Y.orientation orientedSphereThree.orientation
            (P ξ₀).picture y₀ →
          ∀ {Q₀ : SpatialFramedLink}, Q₀.IsSurgeryPresentation Y.orientation →
            ∃ Q : ℕ → SpatialFramedLink, Q 0 = Q₀ ∧
              (∀ i < Nat.card ν - 1,
                (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1))) ∧
              (⟨M, φ₁, h₁⟩ : SpatialFramedLink).IsKirbyEquivalent (Q (Nat.card ν - 1)) := by
  classical
  obtain ⟨K, tube, ring, comp, hK, hring, T, hKs, hfr⟩ := exists_picturedTubes R.isBlockRow_full
  choose g φ θ hφ hφp hg hθ hθ₀ hθ₁ hturn hoff using R.exists_turning T hK
  choose G hG using R.isBlockRow_full.exists_push
  have hp := R.isBlockRow_full.paired
  let L : SpatialFramedLink := K.blackboard hKs
  let A : ArchSystem L.toLink R.FullPair := T.archSystem hp
  let Φ := R.keptIndex T hK
  let e := Fintype.equivFin (τ ⊕ σ)
  have hΦ : ∀ x, Φ (e x) = Sum.elim (R.keptComp comp) (fun c => ring (.inl (c, false))) x :=
    fun x => by
      show Sum.elim _ _ ((Fintype.equivFin (τ ⊕ σ)).symm _) = _
      rw [Equiv.symm_apply_apply]
  have hnot : ∀ Δ, e (.inl Δ) ∉ range fun c => e (.inr c) := fun Δ ⟨c, hc⟩ => by
    simp at hc
  -- at a point of the turn along the turning arc
  have hlow : ∀ Δ b, g Δ b ≠ 1 → ∀ a : ℂ, ‖a‖ ≤ 1 → ∃ ξ j, ∃ s ∈ Icc (0 : ℝ) 1,
      j ∈ R.usedArcs ξ ∧ R.turningArc Δ = (ξ, j) ∧ s ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧
      sphereTube tube (R.keptComp comp Δ) (b, a) = toSphereThree
        (blockShift (fullPlaces.idxOf (ξ, false)) +
          ribbonTube ((R.pattern ξ).arcs.arc j) (s, a)) := fun Δ b h a ha => by
    obtain ⟨s, hs, hpt⟩ := hoff Δ b h
    exact ⟨_, _, s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, (R.turningArc_spec Δ).1, rfl, hs,
      hpt a ha⟩
  let S : SubArches A σ :=
    { numComponents := Fintype.card (τ ⊕ σ)
      index := Φ
      arch := ⟨fun c => .inl (c, false), fun c d h => by simpa using h⟩
      ring := fun c => e (.inr c)
      index_ring := fun c => hΦ (.inr c)
      mem_ring := fun j hj => by
        obtain ⟨x, rfl⟩ := e.surjective j
        obtain Δ | c := x
        · erw [hΦ] at hj
          exact absurd hj (T.comp_notMem _)
        · exact ⟨c, rfl⟩
      turn := fun j => Sum.elim g (fun _ _ => 1) (e.symm j)
      contDiff_turn := fun j => by
        obtain ⟨x, rfl⟩ := e.surjective j
        obtain Δ | c := x
        · simp only [Equiv.symm_apply_apply, Sum.elim_inl, hg, Circle.coe_exp]
          exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hφ Δ))).mul
            contDiff_const).cexp
        · simp only [Equiv.symm_apply_apply, Sum.elim_inr]
          exact contDiff_const
      turn_ring := fun c b => by simp
      turn_arch := fun c x hx j hj b a eq => by
        obtain ⟨x', rfl⟩ := e.surjective j
        obtain Δ | c' := x'
        swap
        · exact absurd ⟨c', rfl⟩ hj
        simp only [Equiv.symm_apply_apply, Sum.elim_inl]
        by_contra hne'
        obtain ⟨ξ, j, s, hs, -, -, -, hpt⟩ := hlow Δ b hne' a (Circle.norm_coe a).le
        erw [hΦ] at eq
        have hlow' := blockPoint_lt (R.pattern ξ).arcs j
          (show s ∈ Ioo (-1 : ℝ) 2 from ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          (Circle.norm_coe a).le (fullPlaces.idxOf (ξ, false))
        rw [← toSphereThree_injective (eq.symm.trans hpt)] at hlow'
        have hre := abs_le.1 ((Complex.abs_im_le_norm x.1).trans hx.1)
        have hu := abs_le.1 hx.2
        simp [A, IsPicturedTubes.archSystem, archCoord, joinHeight] at hlow'
        linarith [twentyFive_le_stepStart R.fullCaps.length] }
  have hA : L.toLink.IsOpenTubeFamily A.tube := T.isOpenTubeFamily
  -- the turn at the pushed point of a used arc
  have hkey : ∀ ξ, ∀ a ∈ R.usedArcs ξ, ∀ (s : ℝ) (v : ℂ), ‖v‖ ≤ 1 →
      ribbonTube ((R.pattern ξ).arcs.arc a) (s, v) 1 ≤ 24 - 1 / 16 → ∀ b : Circle,
      sphereTube tube (R.keptComp comp (R.arcLabel ξ a)) (b, v) =
          toSphereThree (G (ξ, false) (ribbonTube ((R.pattern ξ).arcs.arc a) (s, v))) →
        g (R.arcLabel ξ a) b = R.turnAlong θ ξ a s := by
    intro ξ a ha s v hv hy b hb
    set Δ := R.arcLabel ξ a
    by_cases hin : R.turningArc Δ = (ξ, a) ∧ s ∈ Icc (1 / 4 : ℝ) (3 / 4)
    · obtain ⟨h1, hs⟩ := hin
      obtain ⟨b', hg', hb'⟩ := hturn Δ s hs v hv
      rw [h1] at hb'
      have h23 := ribbonTube_apply_one_le (R.pattern ξ).arcs a
        (show s ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hs.1], by linarith [hs.2]⟩) hv
      rw [(hG (ξ, false)).apply_low _ h23] at hb
      obtain rfl : b = b' := congrArg Prod.fst (sphereTube_eq T.isOpenTubeFamily
        (hb.trans hb'.symm)).2
      rw [hg', turnAlong, if_pos h1]
    have hone : R.turnAlong θ ξ a s = 1 := by
      simp only [turnAlong]
      split_ifs with h1
      · rcases not_and_or.1 (not_and.1 hin h1) with h2 | h2
        · rw [hθ₀ Δ s (le_of_not_ge h2)]
          simp
        · rw [hθ₁ Δ s (le_of_not_ge h2), mul_comm (2 * π) (R.framing Δ : ℝ), ← zsmul_eq_mul,
            Circle.exp_zsmul, Circle.exp_two_pi, one_zpow]
      · rfl
    rw [hone]
    by_contra hne'
    obtain ⟨η, j, t, ht, hj, h1, ht', hpt⟩ := hlow Δ b hne' v hv
    have h23 := ribbonTube_apply_one_le (R.pattern η).arcs j ht hv
    rw [hb, ← (hG (η, false)).apply_low _ h23] at hpt
    have hpush := toSphereThree_injective hpt
    have inner : ∀ ζ i, i ∈ R.usedArcs ζ → ∀ r : ℝ,
        ribbonTube ((R.pattern ζ).arcs.arc i) (r, v) 1 ≤ 24 - 1 / 16 →
          ribbonTube ((R.pattern ζ).arcs.arc i) (r, v) ∈ starOuter := fun ζ i hi r hr => by
      have := R.isBlockRow_full.push_ribbonTube T (hG (ζ, false)) i (s := r) hv
        (by rw [R.arc_fullPattern hi]; exact hr)
      rw [R.arc_fullPattern hi] at this
      exact starInner_subset_starOuter this.2.2
    obtain rfl : ξ = η := by
      by_contra hξ
      exact disjoint_left.1 (R.isBlockRow_full.disjoint_push
        (show ((ξ, false) : ν × Bool) ≠ (η, false) by simpa using hξ) (hG _) (hG _))
        (mem_image_of_mem _ (inner ξ a ha s hy))
        (hpush ▸ mem_image_of_mem _ (inner η j hj t (h23.trans (by norm_num))))
    obtain ⟨rfl, hst⟩ := (R.pattern ξ).arcs.ribbonTube_inj a j (s, v) (t, v) (by linarith)
      (by linarith) ((G (ξ, false)).injective hpush)
    obtain rfl := congrArg Prod.fst hst
    exact hin ⟨h1, Ioo_subset_Icc_self ht'⟩
  let Λ : StarLayout S hA (fun ξ => (R.pattern ξ).arcs) (fun ξ => R.fingers ξ)
      (fun ξ => R.usedArcs ξ) :=
    { push := fun ξ => G (ξ, false)
      disjoint_push := fun ξ η h =>
        R.isBlockRow_full.disjoint_push (by simpa using h) (hG _) (hG _)
      finger := R.side
      bijOn_finger := ⟨fun _ _ => mem_univ _,
        fun p hp q hq h => (R.existsUnique_side _).unique ⟨hp, h⟩ ⟨hq, rfl⟩,
        fun x _ => by
          obtain ⟨p, ⟨hp, hx⟩, -⟩ := R.existsUnique_side x
          exact ⟨p, hp, hx⟩⟩
      push_fingerPoint := fun ξ k hk x hx => by
        rw [(hG (ξ, false)).apply_endMap k hx, R.fullSide_of_mem false hk]
        rfl
      strand := fun ξ a => e (.inl (R.arcLabel ξ a))
      strand_notMem := fun ξ a _ => hnot _
      turnAlong := R.turnAlong θ
      exists_pos := fun ξ a ha s v hv hy => by
        have := R.isBlockRow_full.push_ribbonTube T (hG (ξ, false)) a (s := s) hv
          (by rw [R.arc_fullPattern ha]; exact hy)
        rw [R.arc_fullPattern ha, R.comp_fullPattern T ha] at this
        obtain ⟨⟨b, hb⟩, hmid, hin⟩ := this
        refine ⟨⟨b, ?_, ?_⟩, hmid, hin⟩
        · show Sum.elim g _ (e.symm (e _)) b = _
          rw [Equiv.symm_apply_apply]
          exact hkey ξ a ha s v hv hy b hb
        · show sphereTube tube (Φ (e _)) (b, v) = _
          rw [hΦ]
          exact hb
      exists_ribbon := fun j hj b v hv hmid => by
        obtain ⟨x, rfl⟩ := e.surjective j
        obtain Δ | c := x
        swap
        · exact absurd ⟨c, rfl⟩ hj
        -- off the chosen middles a chosen tube is off all middles or in the middle of a chosen arch
        have hmid' : sphereTube tube (R.keptComp comp Δ) (b, v) ∉ (T.archSystem hp).middle := by
          intro hm
          obtain ⟨p, y, hy, hyq⟩ := mem_iUnion.1 hm
          obtain ⟨x', m, hxp, hc, -⟩ := T.exists_strand_of_archCoord hp
            (show y ∈ archWindow from ⟨hy.1, hy.2.le.trans one_le_two⟩) (T.comp_notMem _) hv
            hyq.symm
          obtain ⟨Δ', hΔ'⟩ : ∃ Δ', comp (x', m) = R.keptComp comp Δ' := ⟨Δ, hc⟩
          have hused := (R.mem_sideUsed_iff T hK (x', m)).2 ⟨Δ', hΔ'⟩
          obtain ⟨c, rfl⟩ : ∃ c, p = .inl (c, false) := by
            rw [mem_sideUsed, hxp] at hused
            obtain ⟨c, _ | _⟩ | q := p <;> simp [keptSlots] at hused
            exact ⟨c, rfl⟩
          exact hmid (mem_iUnion.2 ⟨c, y, hy, by
            show _ = sphereTube A.tube (Φ (e _)) (b, v)
            rw [hΦ]
            exact hyq⟩)
        obtain ⟨⟨η, d⟩, a, s, hy, hpt, hc⟩ :=
          R.isBlockRow_full.exists_ribbonTube_of_tube T hG (T.comp_notMem _) hv hmid'
        obtain ⟨⟨hd, ha⟩, hlab⟩ := R.isKeptArc_of_comp_eq T hK (ξ := (η, d)) (j := a) (d := false)
          (Δ := Δ) hc
        obtain rfl : d = false := hd
        rw [R.arc_fullPattern ha] at hy hpt
        refine ⟨η, a, ha, s, hy, ?_⟩
        show _ = sphereTube A.tube (Φ (e _)) (b, v)
        rw [hΦ]
        exact hpt }
  -- the framings
  have hframe : S.link.toLink.HasTubeFramings S.tube fun j =>
      L.framingNumber (S.index j) + Sum.elim R.framing (fun _ => 0) (e.symm j) := by
    refine S.hasTubeFramings_tube hfr (n := fun j => Sum.elim R.framing (fun _ => 0) (e.symm j))
      (fun j => ?_) (φ := fun j => Sum.elim φ (fun _ _ => 0) (e.symm j)) (fun j => ?_)
      (fun j u => ?_) fun j u => ?_ <;> obtain ⟨x, rfl⟩ := e.surjective j <;>
      obtain Δ | c := x <;> simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, S]
    · refine .inr fun t => ?_
      erw [hΦ]
      obtain ⟨hu, hl⟩ := R.turningArc_spec Δ
      refine HandleCalculus.ChainMail.frameDet_pos_of_ribbon (L := L.toLink) T.isOpenTubeFamily
        (R.pattern (R.turningArc Δ).1).arcs (R.turningArc Δ).2
        (blockShift (fullPlaces.idxOf ((R.turningArc Δ).1, false))) (fun s hs v hv => ?_) ?_ t
      · have := R.block_tube_kept T hu hs hv
        rw [hl] at this
        exact this
      · rw [← R.arc_fullPattern hu]
        exact hK.runsAlong_arc (((R.turningArc Δ).1, false), (R.turningArc Δ).2)
    · exact .inl trivial
    · exact (hφ Δ).continuous
    · exact continuous_const
    · exact hφp Δ u
    · simp
    · exact hg Δ u
    · simp
  have hnum : ∀ x, (HandleCalculus.ChainMail.tubeLink hframe.1).framingNumber (e x) -
      (L.selectComponents Φ).framingNumber (e x) = Sum.elim R.framing (fun _ => 0) x := fun x => by
    rw [HandleCalculus.ChainMail.framingNumber_tubeLink hframe]
    show L.framingNumber (Φ (e x)) + _ - L.framingNumber (Φ (e x)) = _
    rw [Equiv.symm_apply_apply]
    ring
  refine ⟨(L.selectComponents Φ).toLink, fun i => hKs (Φ i),
    (HandleCalculus.ChainMail.tubeLink hframe.1).framing,
    (HandleCalculus.ChainMail.tubeLink hframe.1).isFraming, fun Δ => e (.inl Δ),
    fun c => e (.inr c), θ, fun Δ => ⟨hθ Δ, hθ₀ Δ, hθ₁ Δ⟩, ?_, R.isUsedLink_kept T hK hKs hring hne,
    fun x m hm => ?_, fun c => ?_, fun Δ => hnum (.inl Δ),
    fun c => sub_eq_zero.1 (hnum (.inr c)), ?_⟩
  · refine (show (Sum.elim (fun Δ => e (.inl Δ)) fun c => e (.inr c)) = e from
      funext fun x => ?_) ▸ e.bijective
    cases x <;> rfl
  · obtain ⟨⟨c, _ | _⟩ | p, b⟩ := x
    · have hm' : (pairSlot (c, b) m).2 ∈ R.slots c := mem_sideUsed.1 hm
      show _ ∈ range (K.curve (Φ (e (.inl _))))
      rw [hΦ]
      have h25 := twentyFive_le_stepStart R.fullCaps.length
      have hr := (rowRadius_mem (L' := R.fullCaps) ((.inl (c, false), b) : R.FullPair × Bool) m).2
      have h : rowStrand R.fullBlocks R.fullCaps (.inl (c, false), b) m 25 ∈
          range (K.curve (comp ((.inl (c, false), b), m))) :=
        (R.pieces_subset T hK).1 _ m
          ⟨25, ⟨by norm_num, by simp only [archHeight]; linarith⟩, rfl⟩
      rw [R.comp_pairSlot T ((.inl (c, false) : R.FullPair), b) m] at h
      exact (congrArg (fun k => _ ∈ range (K.curve k))
        (R.slotComp_eq T (a := pairSlot (c, b) m) hm')).mp h
    all_goals simp [mem_sideUsed, keptSlots] at hm
  · show K.curve (Φ (e (.inr c))) = _
    rw [hΦ]
    exact hring _
  intro Y _ region face H rim angle torus P hS ξ₀ y₀ hy₀ z₀ hz₀ hz₀' hor Q₀ hQ₀
  exact Λ.exists_isKirbyEquivalent P hS (strand := fun Δ => e (.inl Δ))
    (e.injective.comp Sum.inl_injective)
    (Subset.antisymm (range_subset_iff.2 hnot) fun j hj => by
      obtain ⟨x, rfl⟩ := e.surjective j
      obtain Δ | c := x
      exacts [⟨Δ, rfl⟩, absurd ⟨c, rfl⟩ hj])
    (fun _ _ _ => rfl) hy₀ hz₀ hz₀' hor
    (isTopologicallyOrientationPreservingAt_push (hG (ξ₀, false)) z₀) hframe hQ₀

end RowData

end Canon.ShadowRow

end
