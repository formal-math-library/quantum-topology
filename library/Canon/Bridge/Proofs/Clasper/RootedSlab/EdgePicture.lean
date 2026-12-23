/-
The picture of a branch which is a single edge, towards Habiro's Theorem 5.12 on pure braid
commutators.
-/
import Canon.Bridge.Proofs.Clasper.RootedSlab.BranchPicture
import Canon.Bridge.Proofs.Clasper.RootedSlab.PictureExists
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Degree
import Canon.Lemmas.Clasper.RootedSlab.ExchangeTurn
import Canon.Lemmas.Clasper.RootedSlab.NodeSqueeze
import Canon.Lemmas.Clasper.RootedSlab.PlanarLift
import Canon.Lemmas.Clasper.RootedSlab.SideTree
import Canon.Lemmas.Clasper.TreeSurgery.Tame

/-!
# The picture of a branch of one edge

Beyond an edge with a free far end lies one end of the edge, seen from the root through the flip
of the band.  The squeeze of the node applies to it as well: it carries this end and the lines
through its disc into the band of the root.  The flipped clasp surgery map then leaves every line
over the band and outside the column in place.

## Main results

* `Clasper.TreeSurgery.PlaceSystem.hasBranchPicture_edge`: such a branch has a picture of
  degree one.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace RootedSlab

/-- The point of the plane of the root which the chart of the far end of an edge shows over
`ζ`. -/
def flipPlane (b : Bool) (ζ : ℂ) : ℂ := 26 / 5 - (turn b ((0 : ℝ), ζ)).2

/-- The flip reads through the map of the plane. -/
theorem stdFlip_snd_eq_flipPlane (b : Bool) (p : ℝ × ℂ) : (stdFlip b p).2 = flipPlane b p.2 := by
  cases b <;> simp [stdFlip, flipPlane, turn, turnOver]

/-- The map of the plane undoes itself. -/
theorem flipPlane_flipPlane (b : Bool) (ζ : ℂ) : flipPlane b (flipPlane b ζ) = ζ := by
  cases b
  · simp [flipPlane, turn]
  · simp [flipPlane, turn, turnOver, map_sub, map_div₀, Complex.conj_ofNat]

/-- The tubes of an edge with the twist `b` at its far end, squeezed into the column by `σ`. -/
def squeezedEdge (σ : ℂ → ℂ) (b : Bool) (z : Fin 1 × Bool) (p : ℝ × ℂ) : ℝ × ℂ :=
  if z.2 then Prod.map id σ (stdFlip false (stdTube (turn b p))) else stdTube p

/-- **The surgery on a squeezed edge** is realised within the column by a map which fixes every
line over a flipped point of the disc of the far end and every line outside the column. -/
theorem exists_squeezedEdge_exchange {σ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}
    (hdet : ∀ z, 0 < (fderiv ℝ σ z).det) (hid : ∀ z : ℂ, z.re ≤ 306 / 100 → σ z = z)
    (hband : MapsTo σ nodeContent band) (b : Bool) :
    ∃ (ν : Fin 1 × Bool → ℝ × ℂ → ℝ × ℂ) (f : ℝ × ℂ → ℝ × ℂ) (S : Set (ℝ × ℂ)),
      IsSupportedExchange stdOr (squeezedEdge σ b) ν f S ∧ S ⊆ column ∧
        ∀ ζ : ℂ, ζ ∈ (fun z => σ (flipPlane b z)) '' {z | ‖z‖ < 1 / 2} ∪ outer →
          ∀ h, f (h, ζ) = (h, ζ) := by
  set G : ℝ × ℂ → ℝ × ℂ := Prod.map id σ with hG
  have hσd : ContDiff ℝ ∞ σ := σ.contMDiff.contDiff
  have hGd : ContDiff ℝ ∞ G := contDiff_fst.prodMk (hσd.comp contDiff_snd)
  have hGinj : Injective G := injective_id.prodMap σ.injective
  have hGor : stdOr.Preserves stdOr G := fun p => by
    refine SmoothPosAt.preservesAt ⟨hGd.contDiffAt, ?_⟩
    have hd : HasFDerivAt G ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ σ p.2)) p :=
      (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMap p (hσd.differentiable (by simp) p.2).hasFDerivAt
    rw [hd.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap,
      LinearMap.det_prodMap, ContinuousLinearMap.coe_id, LinearMap.det_id, one_mul]
    exact hdet p.2
  obtain ⟨ν, h⟩ := TreeSurgery.exists_isSupportedExchange_edge_flip
  have h' := h.map hGd.contMDiff hGinj hGor
  -- the fixed tubes and cylinder
  have hcyl : ∀ q ∈ TreeSurgery.cylinder (9 / 10) (206 / 100), G q = q := fun q hq => by
    refine Prod.ext rfl (hid _ ?_)
    have h1 := (Complex.re_le_norm (q.2 - 1)).trans hq.2
    rw [Complex.sub_re, Complex.one_re] at h1
    linarith
  have htube : ∀ p ∈ TreeSurgery.tubeRegion,
      (G (stdFlip false p)).1 = p.1 ∧ (G (stdFlip false p)).2 ∈ band := fun p hp => by
    refine ⟨by simp [hG, stdFlip_false_apply], hband (Or.inl ?_)⟩
    rw [sub_sub_cancel, mem_closedBall, dist_eq_norm]
    exact (TreeSurgery.tubeRegion_bounds hp).2.2.trans (by norm_num)
  have hS : ∀ q ∈ G '' (stdFlip false '' TreeSurgery.edgeSupport),
      q ∈ TreeSurgery.cylinder (9 / 10) (206 / 100) ∨
        ∃ p ∈ TreeSurgery.tubeRegion, q = G (stdFlip false p) := by
    rintro _ ⟨_, ⟨p, hp | ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩
    · rw [stdFlip_false_involutive, hcyl p hp]
      exact Or.inl hp
  refine ⟨fun z p => (G ∘ ν z) (turn (z.2 && b) p), _,
    G '' (stdFlip false '' TreeSurgery.edgeSupport), ?_, ?_,
    fun ζ hζ s => h'.apply_of_notMem _ fun hm => ?_⟩
  · refine h'.turn_congr (fun z => z.2 && b) fun z t w hw => ?_
    obtain ⟨i, c⟩ := z
    cases c
    · refine Prod.ext rfl (hid _ ?_).symm
      have h2 := (Complex.re_le_norm _).trans (TreeSurgery.tubeRegion_bounds
        (TreeSurgery.stdTube_mem_tubeRegion t (hw.le.trans (by norm_num)))).2.2
      rw [Complex.sub_re, Complex.one_re] at h2
      show (stdTube (t, w)).2.re ≤ _
      linarith
    · rfl
  · intro q hq
    rcases hS q hq with ⟨h1, h2⟩ | ⟨p, hp, rfl⟩
    · exact ⟨h1.trans_lt (by norm_num), Or.inl (h2.trans (by norm_num))⟩
    · obtain ⟨e1, e2⟩ := htube p hp
      exact ⟨e1 ▸ (TreeSurgery.tubeRegion_bounds hp).1.trans_lt (by norm_num), Or.inr e2⟩
  · rcases hS _ hm with ⟨-, h2⟩ | ⟨p, hp, e⟩
    · rcases hζ with ⟨z, hz, rfl⟩ | ⟨hout, -⟩
      · have hre : (σ (flipPlane b z)).re ≤ 306 / 100 := by
          have h1 := (Complex.re_le_norm _).trans h2
          rw [Complex.sub_re, Complex.one_re] at h1
          linarith
        have h1 : (flipPlane b z).re ≤ 306 / 100 := by
          have e : σ (flipPlane b z) = flipPlane b z := σ.injective (hid _ hre)
          rwa [e] at hre
        have h3 := (Complex.re_le_norm (turn b ((0 : ℝ), z)).2)
        rw [norm_turn_snd] at h3
        simp [flipPlane] at h1
        have hz' : ‖z‖ < 1 / 2 := hz
        linarith
      · linarith [show ‖ζ - 1‖ ≤ 206 / 100 from h2]
    · have e2 : ζ = (G (stdFlip false p)).2 := congrArg Prod.snd e
      rcases hζ with ⟨z, hz, rfl⟩ | ⟨-, hb⟩
      · have h3 : (turn b ((0 : ℝ), z)).2 = p.2 := by
          simpa [hG, flipPlane, stdFlip_false_apply] using e2
        have h4 := (norm_sub_le (turn b ((0 : ℝ), z)).2 1)
        rw [norm_turn_snd, norm_one, h3] at h4
        have hz' : ‖z‖ < 1 / 2 := hz
        linarith [(TreeSurgery.tubeRegion_bounds hp).2.1]
      · exact hb (e2 ▸ (htube p hp).2)

end RootedSlab

namespace TreeSurgery.PlaceSystem

open RootedSlab

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ι V : Type*} (S : PlaceSystem o ι V)

/-- A branch whose edge has a free far end consists of the two places of the edge. -/
theorem branch_eq_pair {x : ι} (hx : S.IsFree univ (S.partner x)) :
    S.branch x = {x, S.partner x} := by
  refine Set.ext fun y => or_congr_right ?_
  rw [side_eq_of_isFree hx]
  exact ⟨fun h => hx.2 y (mem_univ y) h, fun h => congrArg S.con h⟩

/-- **The picture of a branch of one edge.** -/
theorem hasBranchPicture_edge [T2Space M] [CompleteSpace E] {L : Set M} {F : ι → Finset ℂ}
    (hF : ∀ y, ∀ z ∈ F y, ‖z‖ < 1 / 2)
    (hL : ∀ y, ∀ q ∈ diskLeafDomain, S.chart y q ∈ L ↔ q.2 ∈ F y) {x : ι}
    (hx : S.IsFree univ (S.partner x)) : S.HasBranchPicture L F x 1 := by
  classical
  obtain ⟨σ, hdet, hid, hband, hψ⟩ := exists_nodeSqueeze
  -- the places
  let g : Fin 1 × Bool → S.branch x := fun z =>
    ⟨if z.2 then S.partner x else x, by rw [S.branch_eq_pair hx]; cases z.2 <;> simp⟩
  have hg : Bijective g := by
    refine ⟨fun z z' e => ?_, fun ⟨y, hy⟩ => ?_⟩
    · obtain ⟨i, c⟩ := z
      obtain ⟨i', c'⟩ := z'
      have e' := congrArg Subtype.val e
      obtain rfl : i = i' := Subsingleton.elim _ _
      cases c <;> cases c'
      · rfl
      · exact absurd e'.symm (S.partner_ne x)
      · exact absurd e' (S.partner_ne x)
      · rfl
    · rw [S.branch_eq_pair hx] at hy
      rcases hy with rfl | rfl
      · exact ⟨(0, false), rfl⟩
      · exact ⟨(0, true), rfl⟩
  let e := Equiv.ofBijective g hg
  -- the lines through the disc of the far end
  set b := S.twist x
  set A : Set ℂ := flipPlane b '' (F (S.partner x) : Set ℂ) with hA
  have hv : ∀ ζ : ℂ, ‖ζ‖ < 1 / 2 →
      26 / 5 - flipPlane b ζ ∈ closedBall (1 : ℂ) (21 / 10) ∧
        47 / 10 < (flipPlane b ζ).re := fun ζ hζ => by
    have h3 := Complex.re_le_norm (turn b ((0 : ℝ), ζ)).2
    have h4 := norm_sub_le (turn b ((0 : ℝ), ζ)).2 1
    rw [norm_turn_snd] at h3 h4
    rw [norm_one] at h4
    constructor
    · rw [flipPlane, sub_sub_cancel, mem_closedBall, dist_eq_norm]
      linarith
    · simp [flipPlane]
      linarith
  have hA' : ∀ z ∈ A, 26 / 5 - z ∈ closedBall (1 : ℂ) (21 / 10) ∧ 47 / 10 < z.re :=
    forall_mem_image.2 fun ζ hζ => hv ζ (hF _ ζ hζ)
  -- the surgery in the column
  obtain ⟨ν, f, D, hex, hD, hfix⟩ := exists_squeezedEdge_exchange hdet hid hband b
  have hfixZ : ∀ ζ ∈ σ '' A ∪ outer, ∀ h, f (h, ζ) = (h, ζ) := by
    refine fun ζ hζ => hfix ζ (hζ.imp_left ?_)
    rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hF _ z hz, rfl⟩
  -- the isotopy
  set U : Set ℂ := {z | ((0 : ℝ), 26 / 5 - z) ∈ diskLeafDomain}
  set C : Set ℂ := (fun v => 26 / 5 - v) '' closedBall (1 : ℂ) (21 / 10)
  have hCmem : ∀ z, 26 / 5 - z ∈ closedBall (1 : ℂ) (21 / 10) → z ∈ C :=
    fun z hz => ⟨_, hz, sub_sub_cancel _ _⟩
  obtain ⟨ψ, hψs, hψid, hψC⟩ := hψ U
    (isOpen_diskLeafDomain.preimage (f := fun z : ℂ => ((0 : ℝ), 26 / 5 - z)) (by fun_prop))
    (fun z hz a ha ha1 => flip_add_smul_mem_diskLeafDomain hz ha ha1)
    (fun z h1 h2 h3 => flip_mem_diskLeafDomain_of_bounds h1 h2 h3) C
    ((isCompact_closedBall _ _).image (by fun_prop)) (by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨Or.inl (by rwa [sub_sub_cancel]), ?_⟩
      show ((0 : ℝ), _) ∈ diskLeafDomain
      rw [sub_sub_cancel]
      exact endCylinder_subset_diskLeafDomain ⟨by norm_num, by simpa [dist_eq_norm] using hv⟩)
  obtain ⟨Ψ₀, hΨ₀s, -, hΨ₀⟩ := exists_planarLift ψ
  have hsupp : Ψ₀.support ⊆ stdFlip false '' diskLeafDomain := by
    rw [hΨ₀s]
    rintro ⟨h, z⟩ ⟨hh, hz⟩
    rw [mem_flip_image, stdFlip_false_apply]
    have hh' : |h| < 1 := (abs_le.2 hh).trans_lt (by norm_num)
    exact (hψs hz).1.imp (fun h' => ⟨hh', h'.2⟩) (fun h' => ⟨hh', h'.2⟩)
  obtain ⟨hsm, hinj, hspec⟩ := S.edgeChart_spec x
  obtain ⟨Ψ, hΨs, hΨ, hΨinv⟩ := Ψ₀.exists_push (j := S.edgeChart x) isOpen_edgeDomain
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hsm hinj
    (fun q hq => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hspec q hq).1)
    (hsupp.trans subset_union_right)
  -- the ends in the coordinates of the root
  have hroot : ∀ t (w : ℂ), ‖w‖ ≤ 1 → stdTube (t, w) ∈ diskLeafDomain ∧
      |(stdTube (t, w)).1| ≤ 96 / 100 ∧ (stdTube (t, w)).2.re ≤ 306 / 100 := fun t w hw => by
    have hm := stdTube_mem_tubeRegion t (hw.trans (by norm_num : (1 : ℝ) ≤ 21 / 20))
    obtain ⟨h1, -, h3⟩ := tubeRegion_bounds hm
    refine ⟨endCylinder_subset_diskLeafDomain
      (innerCylinder_subset (tubeRegion_subset_innerCylinder hm)), h1.trans (by norm_num), ?_⟩
    have h2 := (Complex.re_le_norm _).trans h3
    rw [Complex.sub_re, Complex.one_re] at h2
    linarith
  have hball : ∀ t (w : ℂ), ‖w‖ ≤ 1 →
      (stdTube (t, w)).2 ∈ closedBall (1 : ℂ) (21 / 10) ∧
        1947 / 1000 ≤ ‖(stdTube (t, w)).2 - 1‖ := fun t w hw => by
    obtain ⟨-, h2, h3⟩ :=
      tubeRegion_bounds (stdTube_mem_tubeRegion t (hw.trans (by norm_num : (1 : ℝ) ≤ 21 / 20)))
    exact ⟨by rw [mem_closedBall, dist_eq_norm]; linarith, h2⟩
  have hsnd : ∀ z t (w : ℂ), (squeezedEdge σ b (z, true) (t, w)).2 =
      σ (26 / 5 - (stdTube (turn b (t, w))).2) := fun z t w => by
    simp [squeezedEdge, stdFlip_false_apply]
  have hbr : ∀ z t (w : ℂ), ‖w‖ ≤ 1 → (squeezedEdge σ b (z, true) (t, w)).2 ∈ band :=
    fun z t w hw => by
      rw [hsnd]
      refine hband (Or.inl ?_)
      rw [sub_sub_cancel]
      exact (hball (turn b (t, w)).1 _ ((norm_turn_snd _ _).trans_le hw)).1
  refine ⟨fun y => squeezedEdge σ b (e.symm y), σ '' A, f, Ψ,
    ⟨⟨_, D, hex.reindex e.symm, hD⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show squeezedEdge σ b (e.symm ⟨x, S.self_mem_branch x⟩) = stdTube
    rw [show e.symm ⟨x, S.self_mem_branch x⟩ = (0, false) from
      e.symm_apply_eq.2 (Subtype.ext rfl)]
    rfl
  · intro y hy t w hw
    obtain ⟨⟨i, c⟩, rfl⟩ := e.surjective y
    simp only [Equiv.symm_apply_apply]
    cases c
    · exact absurd (Subtype.ext rfl) hy
    · exact hbr i t w hw
  · exact ((Finset.finite_toSet _).image _).image _
  · exact image_subset_iff.2 fun z hz => hband (Or.inl (hA' z hz).1)
  · intro y t w hw
    obtain ⟨⟨i, c⟩, rfl⟩ := e.surjective y
    simp only [Equiv.symm_apply_apply]
    rintro ⟨z, hz, hzw⟩
    cases c
    · change σ z = (stdTube (t, w)).2 at hzw
      have h1 := (hroot t w hw).2.2
      rw [← hzw] at h1
      have e' : σ z = z := σ.injective (hid _ h1)
      rw [e'] at h1
      linarith [(hA' z hz).2]
    · rw [hsnd] at hzw
      obtain rfl := σ.injective hzw
      obtain ⟨ζ, hζ, hζ'⟩ := hz
      have h2 := (hball (turn b (t, w)).1 _ ((norm_turn_snd b (t, w)).trans_le hw)).2
      have h3 : (turn b ((0 : ℝ), ζ)).2 = (stdTube (turn b (t, w))).2 := by
        simpa [flipPlane] using hζ'
      have h4 := norm_sub_le (turn b ((0 : ℝ), ζ)).2 1
      rw [norm_turn_snd, norm_one, h3] at h4
      linarith [hF _ ζ hζ]
  · exact fun Θ n p X _ _ _ => Canon.SlabTangle.IsCongruent.succ_of_odd (a := 0)
      (Canon.SlabTangle.isCongruent_one _ _)
  · intro Θ n p X hr _ hX
    refine Canon.SlabTangle.isIsotopic_of_image_eq fun i =>
      (Θ.map_injective.image_injective ((hX.2 i).trans ?_)).symm
    simp only [image_image, Canon.SlabTangle.straight_toFun]
    refine image_congr fun t _ => ?_
    simp [ProductChart.map, hX.1, hfixZ _ (hr (mem_range_self i))]
  · rw [hΨs]
    rintro _ ⟨q, hq, rfl⟩
    rw [S.edgeChart_of_mem_flip x (hsupp hq)]
    refine mem_iUnion₂.2 ⟨S.partner x, ?_, _,
      stdFlip_mem_diskLeafDomain _ (hsupp hq), rfl⟩
    exact Relation.ReflTransGen.refl
  · intro y t w hw
    obtain ⟨⟨i, c⟩, rfl⟩ := e.surjective y
    simp only [Equiv.symm_apply_apply]
    cases c
    · show stdTube (t, w) ∈ diskLeafDomain ∧
        Ψ.toFun 1 (S.chart x (stdTube (t, w))) = S.chart x (stdTube (t, w))
      obtain ⟨h1, h2, h3⟩ := hroot t w hw
      refine ⟨h1, ?_⟩
      rw [← S.edgeChart_of_mem x h1, hΨ 1 _ (Or.inl h1), (hΨ₀ 1 _ _ h2).1, hψid _ h3]
    · show squeezedEdge σ b (i, true) (t, w) ∈ diskLeafDomain ∧
        Ψ.toFun 1 (S.chart (S.partner x) (stdTube (t, w))) =
          S.chart x (squeezedEdge σ b (i, true) (t, w))
      set q := stdTube (turn b (t, w)) with hq
      obtain ⟨h1, h2, -⟩ := hroot (turn b (t, w)).1 _ ((norm_turn_snd b (t, w)).trans_le hw)
      have hτ : squeezedEdge σ b (i, true) (t, w) = (q.1, σ (26 / 5 - q.2)) := by
        simp [squeezedEdge, stdFlip_false_apply, hq]
      have hmem : squeezedEdge σ b (i, true) (t, w) ∈ diskLeafDomain := by
        obtain ⟨b1, b2, b3⟩ := hbr i t w hw
        refine Or.inr ⟨?_, by linarith, b2, b3⟩
        rw [hτ]
        exact h2.trans_lt (by norm_num)
      refine ⟨hmem, ?_⟩
      have hc : S.edgeChart x (stdFlip false q) = S.chart (S.partner x) (stdTube (t, w)) := by
        rw [S.edgeChart_stdFlip x h1]
        show S.chart (S.partner x) (turn b (stdTube (turn b (t, w)))) = _
        rw [turn_stdTube, turn_turn]
      have hC : 26 / 5 - q.2 ∈ C :=
        hCmem _ (by
          rw [sub_sub_cancel]
          exact (hball (turn b (t, w)).1 _ ((norm_turn_snd b (t, w)).trans_le hw)).1)
      rw [← hc, hΨ 1 _ (Or.inr (mem_image_of_mem _ h1)), stdFlip_false_apply,
        (hΨ₀ 1 _ _ h2).1, hψC hC, ← hτ, S.edgeChart_of_mem x hmem]
  · intro q hq hh
    set z := ψ.invFun 1 q.2 with hz
    have hq' : (q.1, z) ∈ edgeDomain := by
      rw [← (hΨ₀ 1 q.1 q.2 hh.le).2]
      by_cases hs : (q.1, q.2) ∈ Ψ₀.support
      · exact Or.inr (hsupp (Ψ₀.mapsTo_support_inv 1 hs))
      · rw [Ψ₀.inv_fixed 1 hs]
        exact Or.inl hq
    rw [← S.edgeChart_of_mem x hq, hΨinv 1 q (Or.inl hq),
      show Ψ₀.invFun 1 q = (q.1, z) from (hΨ₀ 1 q.1 q.2 hh.le).2]
    have hAF : ψ.toFun 1 '' (A ∪ F x) = σ '' A ∪ (F x : Set ℂ) := by
      rw [image_union]
      refine congrArg₂ (· ∪ ·) (image_congr fun z hz => hψC (hCmem z (hA' z hz).1)) ?_
      refine (image_congr fun z hz => hψid z ?_).trans (image_id _)
      linarith [Complex.re_le_norm z, hF x z hz]
    rw [← hAF, show q.2 = ψ.toFun 1 z from (ψ.right_inv 1 q.2).symm,
      (LeftInverse.injective (ψ.left_inv 1)).mem_set_image]
    rcases hq' with hq' | hq'
    · rw [S.edgeChart_of_mem x hq', hL x _ hq']
      refine ⟨Or.inr, fun h => h.resolve_left fun hA0 => ?_⟩
      have hre : z.re < 7 / 2 := by
        rcases hq' with ⟨-, h'⟩ | ⟨-, -, h', -⟩
        · linarith [Complex.re_le_norm z, show ‖z‖ < 3 from h']
        · exact h'
      linarith [(hA' z hA0).2]
    · rw [S.edgeChart_of_mem_flip x hq', hL _ _ (stdFlip_mem_diskLeafDomain b hq'),
        stdFlip_snd_eq_flipPlane]
      refine ⟨fun h => Or.inl ⟨_, h, flipPlane_flipPlane b z⟩, ?_⟩
      rintro (⟨ζ, hζ, he⟩ | hzF)
      · rw [show (q.1, z).2 = flipPlane b ζ from he.symm, flipPlane_flipPlane]
        exact hζ
      · have h' := mem_flip_image.1 hq'
        rw [stdFlip_false_apply] at h'
        have hre : (26 / 5 - z).re < 7 / 2 := by
          rcases h' with ⟨-, h'⟩ | ⟨-, -, h', -⟩
          · linarith [Complex.re_le_norm (26 / 5 - z), show ‖26 / 5 - z‖ < 3 from h']
          · exact h'
        simp at hre
        linarith [Complex.re_le_norm z, hF x z hzF]

end TreeSurgery.PlaceSystem

end Clasper
