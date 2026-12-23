/-
The pieces of the split along a pushed tubed surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.TubeSplit
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.LeftHomotopyInverse

/-!
# The pieces of the split along a pushed tubed surface

Pushing the tube up to height one deforms the first piece onto the pushed one and fixes it, so
the inclusion is bijective on fundamental groups and carries the circle kernels to the circle
kernels.  The surface of the split and its two pieces are path connected.

## Main results

* `CyclicSurgery.Split.isPathConnected_tubeSplit_surface`, `isPathConnected_tubeSplit_pieceOne`,
  `isPathConnected_tubeSplit_pieceTwo`.
* `CyclicSurgery.Split.bijective_map_pushedIncl`: the inclusion of the first piece.
* `CyclicSurgery.Split.map_circleKernel_tubeSplit`: the circle kernels.
-/

open Set Metric Topology Real
open scoped NNReal unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type*} [TopologicalSpace M] (S : Split M)

/-- The pushed first piece in the first piece. -/
def pushedIncl (l : ℕ) : C(S.pushedOne l, S.pieceOne) :=
  ⟨inclusion sdiff_subset, continuous_inclusion _⟩

variable [T2Space M] {l : ℕ}

/-- **The deformation of the first piece onto the pushed one.** -/
theorem exists_pieceOne_deformation (hl : Odd l) :
    ∃ (R : C(S.pieceOne, S.pushedOne l)) (H : C(I × S.pieceOne, S.pieceOne)),
      (∀ x, R (S.pushedIncl l x) = x) ∧ (∀ x, H (0, x) = x) ∧
      (∀ x, H (1, x) = S.pushedIncl l (R x)) ∧
      ∀ s x, H (s, S.pushedIncl l x) = S.pushedIncl l x := by
  classical
  let φ : I → (Circle × Circle) × ℝ≥0 → ℝ≥0 := fun s q =>
    if q.1.2 ∈ S.band l then max q.2 (s : ℝ).toNNReal else q.2
  let move : I × M → M := fun p =>
    Function.extend S.collar (fun q => S.collar (q.1, φ p.1 q)) id p.2
  have hmove : ∀ s q, move (s, S.collar q) = S.collar (q.1, φ s q) := fun s q =>
    S.isOpenEmbedding_collar.injective.extend_apply _ _ q
  have hout : ∀ s x, x ∉ range S.collar → move (s, x) = x := fun s x hx =>
    Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hx ⟨q, hq⟩
  have hle : ∀ s : I, (s : ℝ).toNNReal ≤ 1 := fun s =>
    Real.toNNReal_le_iff_le_coe.2 (by simpa using s.2.2)
  have hone : ∀ s, ∀ x ∈ S.pushedOne l, move (s, x) = x := fun s x hx => by
    by_cases hr : x ∈ range S.collar
    · obtain ⟨q, rfl⟩ := hr
      rw [hmove]
      by_cases hq : q.1.2 ∈ S.band l
      · have h1 : 1 ≤ q.2 := not_lt.1 fun h =>
          ((S.collar_mem_pushedOne l q).1 hx).2 ⟨S.band_subset_window l hq, h⟩
        simp [φ, hq, max_eq_left ((hle s).trans h1)]
      · simp [φ, hq]
    · exact hout s x hr
  have hpiece : ∀ (s : I) (x : S.pieceOne), move (s, x) ∈ S.pieceOne := fun s x => by
    by_cases hr : (x : M) ∈ range S.collar
    · obtain ⟨q, hq⟩ := hr
      have h := (S.collar_mem_pieceOne q).1 (hq.symm ▸ x.2)
      rw [← hq, hmove]
      exact (S.collar_mem_pieceOne _).2 h
    · rw [hout _ _ hr]
      exact x.2
  have hend : ∀ x : S.pieceOne, move (1, x) ∈ S.pushedOne l := fun x => by
    by_cases hr : (x : M) ∈ range S.collar
    · obtain ⟨q, hq⟩ := hr
      have h := (S.collar_mem_pieceOne q).1 (hq.symm ▸ x.2)
      rw [← hq, hmove, collar_mem_pushedOne]
      refine ⟨h, fun hw => ?_⟩
      have hb := S.mem_band_of_mem_window hl hw.1 h
      simp [φ, hb] at hw
    · rw [hout _ _ hr]
      exact ⟨x.2, fun ⟨q, _, hq⟩ => hr ⟨q, hq⟩⟩
  -- continuity: the formula on the tube, the identity off the notch
  have hcontT : ContinuousOn move (univ ×ˢ S.tube l) := by
    let e := S.isOpenEmbedding_collar.toOpenPartialHomeomorph S.collar
    have hs : ContinuousOn (fun p : I × M => e.symm p.2) (univ ×ˢ range S.collar) :=
      e.continuousOn_symm.comp continuous_snd.continuousOn fun p hp => by simpa [e] using hp.2
    have hg : ContinuousOn (fun p : I × M => S.collar ((e.symm p.2).1,
        max (e.symm p.2).2 (p.1 : ℝ).toNNReal)) (univ ×ˢ range S.collar) :=
      S.isOpenEmbedding_collar.continuous.comp_continuousOn
        ((show Continuous fun z : I × (Circle × Circle) × ℝ≥0 =>
          (z.2.1, max z.2.2 (z.1 : ℝ).toNNReal) by fun_prop).comp_continuousOn
            (continuous_fst.continuousOn.prodMk hs))
    refine (hg.mono (prod_mono subset_rfl (image_subset_range _ _))).congr ?_
    rintro ⟨s, _⟩ ⟨-, q, ⟨hq, -⟩, rfl⟩
    have hsymm : e.symm (S.collar q) = q :=
      S.isOpenEmbedding_collar.toOpenPartialHomeomorph_left_inv _
    simp only [hmove, hsymm, φ, if_pos hq]
  have hcover : ∀ x : S.pieceOne, (x : M) ∈ S.tube l ∪ S.pushedOne l := fun x => by
    by_cases hn : (x : M) ∈ S.notch l
    · obtain ⟨q, ⟨hw, h1⟩, hq⟩ := hn
      exact .inl ⟨q, ⟨S.mem_band_of_mem_window hl hw
        ((S.collar_mem_pieceOne q).1 (hq.symm ▸ x.2)), h1.le⟩, hq⟩
    · exact .inr ⟨x.2, hn⟩
  have htube : IsClosed (S.tube l) := by
    refine (IsCompact.image ?_ S.isOpenEmbedding_collar.continuous).isClosed
    have : {p : (Circle × Circle) × ℝ≥0 | p.1.2 ∈ S.band l ∧ p.2 ≤ 1} =
        (univ ×ˢ S.band l) ×ˢ Icc 0 1 := by ext p; simp
    rw [this]
    exact (isCompact_univ.prod (S.isCompact_band l)).prod isCompact_Icc
  have hcont : Continuous fun p : I × S.pieceOne => move (p.1, p.2) := by
    refine ((hcontT.union_of_isClosed
      (continuous_snd.continuousOn.congr fun p hp => hone p.1 p.2 hp.2)
      (isClosed_univ.prod htube) (isClosed_univ.prod (S.isClosed_pushedOne l))).comp_continuous
        (by fun_prop) fun p => ?_)
    rw [← prod_union]
    exact ⟨trivial, hcover p.2⟩
  refine ⟨⟨fun x => ⟨move (1, x), hend x⟩, (hcont.comp (Continuous.prodMk_right 1)).subtype_mk _⟩,
    ⟨fun p => ⟨move (p.1, p.2), hpiece p.1 p.2⟩, hcont.subtype_mk _⟩,
    fun x => Subtype.ext (hone 1 x x.2), fun x => Subtype.ext ?_, fun x => rfl,
    fun s x => Subtype.ext (hone s x x.2)⟩
  show move (0, (x : M)) = x
  by_cases hr : (x : M) ∈ range S.collar
  · obtain ⟨q, hq⟩ := hr
    rw [← hq, hmove]
    simp [φ]
  · exact hout _ _ hr

/-- **The inclusion of the pushed first piece is bijective on fundamental groups.** -/
theorem bijective_map_pushedIncl (hl : Odd l) (x : S.pushedOne l) :
    Function.Bijective (FundamentalGroup.map (S.pushedIncl l) x) := by
  obtain ⟨R, H, hR, hH0, hH1, -⟩ := S.exists_pieceOne_deformation hl
  have hid : R.comp (S.pushedIncl l) = ContinuousMap.id _ := ContinuousMap.ext hR
  refine ⟨FundamentalGroup.map_injective_of_comp_eq_id _ R hid x, fun p => ?_⟩
  have hinj : Function.Injective (FundamentalGroup.map R (S.pushedIncl l x)) :=
    FundamentalGroup.map_injective_of_homotopic_id ⟨(({
      toContinuousMap := H
      map_zero_left := hH0
      map_one_left := hH1 } :
        (ContinuousMap.id _).Homotopy ((S.pushedIncl l).comp R))).symm⟩ _
  have key : ∀ k : C(S.pushedOne l, S.pushedOne l), k = ContinuousMap.id _ →
      Function.Surjective (FundamentalGroup.map k x) := by
    rintro k rfl q
    exact ⟨q, FundamentalGroup.map_id_apply x q⟩
  obtain ⟨q, hq⟩ := key _ hid (FundamentalGroup.map R (S.pushedIncl l x) p)
  exact ⟨q, hinj (by rw [← FundamentalGroup.map_comp_apply, hq])⟩

/-- **The circle kernels correspond.** -/
theorem map_circleKernel_tubeSplit (hl : Odd l) (hn : 2 ≤ S.num) (x : S.pushedOne l) {L : Set ℕ}
    (hL : L ⊆ Icc 1 (2 * (S.num - 1))) :
    ((S.tubeSplit hl hn).circleKernel x L).map (FundamentalGroup.map (S.pushedIncl l) x) =
      S.circleKernel (S.pushedIncl l x) ((fun k => k + l + 1) '' L) := by
  obtain ⟨R, H, hR, hH0, hH1, hfix⟩ := S.exists_pieceOne_deformation hl
  rw [circleKernel, Subgroup.map_normalClosure _ _ (S.bijective_map_pushedIncl hl x).surjective,
    circleKernel]
  refine congrArg Subgroup.normalClosure (Set.ext fun g => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨k, hk, f, hf, y, c, p, rfl⟩, rfl⟩
    refine ⟨k + l + 1, ⟨k, hk, rfl⟩, (S.pushedIncl l).comp f, fun u => ?_, y,
      c.map (S.pushedIncl l).continuous, p, ?_⟩
    · exact (hf u).trans (congrArg (· u) (S.tubeSplit_circle hl hn (hL hk).1 (hL hk).2))
    · show FundamentalGroup.fromPath
        (qmk (((c.trans (p.map f.continuous)).trans c.symm).map (S.pushedIncl l).continuous)) = _
      rw [Path.map_trans, Path.map_trans]
      rfl
  · rintro ⟨_, ⟨k, hk, rfl⟩, f, hf, y, c, p, rfl⟩
    have hcirc := S.tubeSplit_circle hl hn (hL hk).1 (hL hk).2
    have hmem : ∀ u, (f u : M) ∈ S.pushedOne l := fun u => by
      rw [hf u, show S.circle (k + l + 1) u = (S.tubeSplit hl hn).circle k u by rw [hcirc]]
      exact ((S.tubeSplit hl hn).circle_mem_surface k u).1
    let f' : C(Circle, S.pushedOne l) :=
      ⟨fun u => ⟨f u, hmem u⟩, (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
    have hRf : ∀ u, R (f u) = f' u := fun u =>
      (congrArg R (show f u = S.pushedIncl l (f' u) from Subtype.ext rfl)).trans (hR _)
    let c' : Path x (f' y) := (c.map R.continuous).cast (hR x).symm (hRf y).symm
    refine ⟨_, ⟨k, hk, f', fun u => (hf u).trans (congrArg (· u) hcirc).symm, y, c', p, rfl⟩, ?_⟩
    show FundamentalGroup.fromPath
      (qmk (((c'.trans (p.map f'.continuous)).trans c'.symm).map (S.pushedIncl l).continuous)) = _
    rw [Path.map_trans, Path.map_trans]
    have hhom : Path.Homotopic c (c'.map (S.pushedIncl l).continuous) :=
      ⟨{ toFun := fun q => H (q.1, c q.2)
         map_zero_left := fun t => hH0 (c t)
         map_one_left := fun t => hH1 (c t)
         prop' := fun s t ht => by
           rcases ht with rfl | rfl
           · show H (s, c 0) = c 0
             rw [c.source]
             exact hfix s x
           · show H (s, c 1) = c 1
             rw [c.target]
             exact (congrArg (fun z => H (s, z))
               (show f y = S.pushedIncl l (f' y) from Subtype.ext rfl)).trans (hfix s _) }⟩
    refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.symm ?_))
    exact (hhom.hcomp (Path.Homotopic.refl _)).hcomp hhom.symm₂

/-- The surface of the split is path connected. -/
theorem isPathConnected_tubeSplit_surface [CompactSpace M] (hl : Odd l) (hn : 2 ≤ S.num)
    (htube : IsPathConnected (S.tubedAt l)) :
    IsPathConnected (S.tubeSplit hl hn).surface := by
  obtain ⟨E, -⟩ := S.exists_tubedAt_homeomorph_pushedTube hl
  have := isPathConnected_iff_pathConnectedSpace.1 htube
  exact isPathConnected_iff_pathConnectedSpace.2
    (E.surjective.pathConnectedSpace E.continuous)

/-- The pushed first piece is path connected. -/
theorem isPathConnected_tubeSplit_pieceOne (hl : Odd l) (hn : 2 ≤ S.num)
    (hone : IsPathConnected S.pieceOne) : IsPathConnected (S.tubeSplit hl hn).pieceOne := by
  obtain ⟨R, -, hR, -⟩ := S.exists_pieceOne_deformation hl
  have := isPathConnected_iff_pathConnectedSpace.1 hone
  exact isPathConnected_iff_pathConnectedSpace.2
    ((Function.RightInverse.surjective hR).pathConnectedSpace R.continuous)

/-- The second piece with the tube is path connected. -/
theorem isPathConnected_tubeSplit_pieceTwo (hl : Odd l) (hn : 2 ≤ S.num)
    (htwo : IsPathConnected S.pieceTwo) : IsPathConnected (S.tubeSplit hl hn).pieceTwo := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let g : Circle × ℝ × ℝ → M := fun p => S.collar ((p.1, S.rimAngle p.2.1), p.2.2.toNNReal)
  have hg : Continuous g := S.isOpenEmbedding_collar.continuous.comp
    ((continuous_fst.prodMk (S.continuous_rimAngle.comp (continuous_fst.comp continuous_snd))).prodMk
      (continuous_real_toNNReal.comp (continuous_snd.comp continuous_snd)))
  have htube : S.tube l = g '' (univ ×ˢ Icc (l : ℝ) (l + 1) ×ˢ Icc (0 : ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨⟨⟨u, θ⟩, r⟩, ⟨⟨t, ht, rfl⟩, hr⟩, rfl⟩
      exact ⟨(u, t, r), ⟨trivial, ht, r.2, hr⟩, by simp [g]⟩
    · rintro ⟨⟨u, t, r⟩, ⟨-, ht, hr⟩, rfl⟩
      exact ⟨((u, S.rimAngle t), r.toNNReal), ⟨mem_image_of_mem _ ht,
        Real.toNNReal_le_iff_le_coe.2 (by simpa using hr.2)⟩, rfl⟩
  have hpc : IsPathConnected (S.tube l) :=
    htube ▸ (isPathConnected_univ.prod (((convex_Icc _ _).isPathConnected
      (nonempty_Icc.2 (by linarith))).prod ((convex_Icc _ _).isPathConnected
        (nonempty_Icc.2 zero_le_one)))).image hg
  refine htwo.union hpc ⟨S.circle l 1, (S.circle_mem_surface l 1).2, ?_⟩
  exact ⟨((1, S.rimAngle l), 0), ⟨mem_image_of_mem _ ⟨le_rfl, by linarith⟩, zero_le⟩, rfl⟩

end CyclicSurgery.Split

end
