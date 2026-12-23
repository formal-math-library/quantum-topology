/-
An arc of a face between two edges of one side of a disc.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.CollarDisc
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.Local
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.Rim
import Canon.Lemmas.Topology.ArcInPath
import Mathlib.Analysis.Convex.PathConnected

/-!
# The arc of a bigon

When a face meets a side of a disc in two edges, their middle points are joined by an arc inside
the face that misses the other discs and runs straight into the collar of the side.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_bigonArc`.
-/

open Set Metric Topology Filter TopManifold

noncomputable section

namespace SkeinStructure.Guts

/-- Preimages under an embedding of a compact set: connectedness and closure are reflected. -/
theorem isPreconnected_and_mem_closure_of_image {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] {f : Y → Z} {K S : Set Y} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hi : InjOn f K) (hS : S ⊆ K) {w : Y} (hw : w ∈ K)
    (hc : IsPreconnected (f '' S)) (hcl : f w ∈ closure (f '' S)) :
    IsPreconnected S ∧ w ∈ closure S := by
  have : Nonempty Y := ⟨w⟩
  have hinv := Jordan.continuousOn_invFunOn hK hf hi
  have himg : Function.invFunOn f K '' (f '' S) = S := hi.invFunOn_image hS
  refine ⟨himg ▸ hc.image _ (hinv.mono (image_mono hS)), ?_⟩
  have h := ((hinv (f w) (mem_image_of_mem f hw)).mono (image_mono hS)).mem_closure_image hcl
  rwa [himg, hi.leftInvOn_invFunOn hw] at h

namespace DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- A face through two edges of a side gives a connected part of itself off the closed slabs. -/
theorem exists_pushed_face (i : Fin m) (b : Bool) (j j' : Fin (D.sides i))
    (hface : D.edgeFace i b j = D.edgeFace i b j') :
    ∃ F : Set X, IsPreconnected F ∧
      F ⊆ P ∩ connectedComponentIn D.cut (D.side i b 0) ∧
      (∀ x ∈ F, ∀ l, x ∉ D.slab l '' (univ ×ˢ Icc (-1) 1)) ∧
      D.slab i (D.edgePoint i j, height b * (3 / 2)) ∈ F ∧
      D.slab i (D.edgePoint i j', height b * (3 / 2)) ∈ F := by
  classical
  let push : ℝ → ℝ := fun t => if 0 ≤ t then max t (3 / 2) else min t (-3 / 2)
  let r : X → X := fun x =>
    if h : ∃ q : Fin m × (closedBall (0 : ℂ) 1 × ℝ), D.slab q.1 q.2 = x then
      D.slab h.choose.1 (h.choose.2.1, push h.choose.2.2) else x
  have hr : ∀ l z t, r (D.slab l (z, t)) = D.slab l (z, push t) := by
    intro l z t
    have h : ∃ q : Fin m × (closedBall (0 : ℂ) 1 × ℝ), D.slab q.1 q.2 = D.slab l (z, t) :=
      ⟨(l, z, t), rfl⟩
    have hq : h.choose = (l, z, t) := by
      obtain ⟨hl, hp⟩ : h.choose.1 = l ∧ h.choose.2 = (z, t) := by
        have hs := h.choose_spec
        generalize h.choose = q at hs
        obtain ⟨l', p⟩ := q
        obtain rfl : l' = l := by
          by_contra hne
          exact disjoint_left.1 (D.disjoint_range hne) ⟨p, rfl⟩ ⟨(z, t), hs.symm⟩
        exact ⟨rfl, (D.isOpenEmbedding_slab l').injective hs⟩
      exact Prod.ext hl hp
    simp only [r, dif_pos h, hq]
  have hpush : ∀ t : ℝ, 1 ≤ |t| → ∀ s ∈ uIcc t (push t), 1 ≤ |s| := by
    intro t ht s hs
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at ht
      rw [show push t = max t (3 / 2) from if_pos h, uIcc_of_le (le_max_left t _)] at hs
      rw [abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.1]
    · rw [abs_of_nonpos h] at ht
      rw [show push t = min t (-3 / 2) from if_neg (by linarith),
        uIcc_of_ge (min_le_left t _)] at hs
      rw [abs_of_nonpos (by linarith [hs.2])]
      linarith [hs.2]
  have hbig : ∀ t : ℝ, 3 / 2 ≤ |push t| := by
    intro t
    simp only [push]
    split_ifs with h
    · exact le_trans (le_max_right t _) (le_abs_self _)
    · refine le_trans ?_ (neg_le_abs _)
      linarith [min_le_right t (-3 / 2 : ℝ)]
  have habs : ∀ {l : Fin m} {z : closedBall (0 : ℂ) 1} {t : ℝ},
      D.slab l (z, t) ∈ D.cut → 1 ≤ |t| := fun {l z t} h => by
    have := (slab_mem_cut_iff l (z, t)).1 h
    simp only [mem_Ioo, not_and_or, not_lt] at this
    rcases this with h | h
    · linarith [neg_le_abs t]
    · linarith [le_abs_self t]
  set F₀ := D.edgeFace i b j with hF₀
  have hF₀s : F₀ ⊆ P ∩ D.cut := connectedComponentIn_subset _ _
  have hF₀p : IsPreconnected F₀ := isPreconnected_connectedComponentIn
  have hmem : ∀ l, D.edgeFace i b l = F₀ → D.side i b (D.edgePoint i l) ∈ F₀ := fun l hl =>
    hl ▸ mem_connectedComponentIn (side_mem b (edgePoint_mem_edges D i l))
  -- a pushed point stays in the face
  have hrF : r '' F₀ ⊆ F₀ := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : ∃ q : Fin m × (closedBall (0 : ℂ) 1 × ℝ), D.slab q.1 q.2 = x
    · obtain ⟨⟨l, z, t⟩, rfl⟩ := h
      rw [hr]
      have ht := hpush t (habs (hF₀s hx).2)
      have hz := (D.slab_mem_iff l (z, t)).1 (hF₀s hx).1
      have hseg : (fun s => D.slab l (z, s)) '' uIcc t (push t) ⊆ P ∩ D.cut := by
        rintro _ ⟨s, hs, rfl⟩
        refine ⟨(D.slab_mem_iff l (z, s)).2 hz, (slab_mem_cut_iff l _).2 fun hs' => ?_⟩
        exact absurd (ht s hs) (not_le.2 (abs_lt.2 hs'))
      have hsub := (isPreconnected_uIcc.image (fun s => D.slab l (z, s))
        ((D.isOpenEmbedding_slab l).continuous.comp (continuous_const.prodMk continuous_id)
          ).continuousOn).subset_connectedComponentIn (mem_image_of_mem _ left_mem_uIcc) hseg
      have hx' : connectedComponentIn (P ∩ D.cut) (D.slab l (z, t)) = F₀ :=
        (connectedComponentIn_eq hx).symm
      exact hx' ▸ hsub (mem_image_of_mem _ right_mem_uIcc)
    · simpa only [r, dif_neg h] using hx
  have hrc : ContinuousOn r F₀ := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h : ∃ l, x ∈ D.slab l '' (univ ×ˢ Icc (-(3 / 2 : ℝ)) (3 / 2))
    · obtain ⟨l, ⟨z, t⟩, -, rfl⟩ := h
      rw [← (D.isOpenEmbedding_slab l).continuousAt_iff]
      have ht := habs (hF₀s hx).2
      have hne : t ≠ 0 := fun e => by simp [e] at ht; linarith
      have heq : r ∘ D.slab l = fun p => D.slab l (p.1, push p.2) := funext fun p => hr l p.1 p.2
      rw [heq]
      refine (D.isOpenEmbedding_slab l).continuous.continuousAt.comp
        (continuous_fst.continuousAt.prodMk ?_)
      show ContinuousAt (push ∘ Prod.snd) (z, t)
      refine ContinuousAt.comp ?_ continuous_snd.continuousAt
      rcases hne.lt_or_gt with h | h
      · refine (ContinuousAt.congr (f := fun s : ℝ => min s (-3 / 2)) (by fun_prop) ?_)
        filter_upwards [Iio_mem_nhds h] with s hs
        exact (if_neg (not_le.2 (mem_Iio.1 hs))).symm
      · refine (ContinuousAt.congr (f := fun s : ℝ => max s (3 / 2)) (by fun_prop) ?_)
        filter_upwards [Ioi_mem_nhds h] with s hs
        exact (if_pos (le_of_lt (mem_Ioi.1 hs))).symm
    · push Not at h
      refine continuousAt_id.congr ?_
      filter_upwards [(isClosed_iUnion_of_finite fun l => (isCompact_image_slab (D := D) l
        (isCompact_Icc (a := -(3 / 2 : ℝ)) (b := 3 / 2))).isClosed).isOpen_compl.mem_nhds
          (by simpa using h)] with y hy
      show y = r y
      by_cases hy' : ∃ q : Fin m × (closedBall (0 : ℂ) 1 × ℝ), D.slab q.1 q.2 = y
      · obtain ⟨⟨l, z, t⟩, rfl⟩ := hy'
        rw [hr]
        have ht : t ∉ Icc (-(3 / 2 : ℝ)) (3 / 2) := fun ht =>
          hy (mem_iUnion.2 ⟨l, (z, t), ⟨mem_univ _, ht⟩, rfl⟩)
        simp only [mem_Icc, not_and_or, not_le] at ht
        refine congrArg (fun s => D.slab l (z, s)) ?_
        simp only [push]
        split_ifs with h0
        · exact (max_eq_left (by rcases ht with h | h <;> linarith)).symm
        · exact (min_eq_left (by rcases ht with h | h <;> linarith)).symm
      · simp only [r, dif_neg hy']
  have hend : ∀ l, D.edgeFace i b l = F₀ →
      D.slab i (D.edgePoint i l, height b * (3 / 2)) ∈ r '' F₀ := fun l hl => by
    refine ⟨_, hmem l hl, ?_⟩
    rw [side, hr]
    cases b <;> norm_num [push, height]
  refine ⟨r '' F₀, hF₀p.image r hrc, fun x hx => ⟨(hF₀s (hrF hx)).1, ?_⟩, ?_, hend j rfl,
    hend j' hface.symm⟩
  · have hsub : F₀ ⊆ connectedComponentIn D.cut (D.side i b (D.edgePoint i j)) :=
      hF₀p.subset_connectedComponentIn (hmem j rfl) (hF₀s.trans inter_subset_right)
    exact connectedComponentIn_side_eq (D := D) i b _ 0 ▸ hsub (hrF hx)
  · rintro _ ⟨x, hx, rfl⟩ l ⟨⟨w, s⟩, ⟨-, hs⟩, he⟩
    by_cases h : ∃ q : Fin m × (closedBall (0 : ℂ) 1 × ℝ), D.slab q.1 q.2 = x
    · obtain ⟨⟨l', z, t⟩, rfl⟩ := h
      rw [hr] at he
      obtain rfl : l = l' := by
        by_contra hne
        exact disjoint_left.1 (D.disjoint_range hne) ⟨(w, s), rfl⟩ ⟨(z, push t), he.symm⟩
      cases (D.isOpenEmbedding_slab l).injective he
      have := hbig t
      linarith [abs_le.2 ⟨hs.1, hs.2⟩]
    · simp only [r, dif_neg h] at he
      exact h ⟨(l, w, s), he⟩

/-- The middle points of two edges with one face are joined by an arc in the face that misses the
closed slabs and runs straight into the collar. -/
theorem exists_bigonArc (hX : IsPared P) (i : Fin m) (b : Bool) {j j' : Fin (D.sides i)}
    (hne : j ≠ j') (hface : D.edgeFace i b j = D.edgeFace i b j') {τ : ℂ → X}
    (hτc : ContinuousOn τ (closedBall 0 2)) (hτi : InjOn τ (closedBall 0 2))
    (hτm : MapsTo τ (closedBall 0 2) (connectedComponentIn D.cut (D.side i b 0) ∩
      (boundary 3 X ∪ ⋃ l, ⋃ c, range (D.side l c))))
    (hsurj : connectedComponentIn D.cut (D.side i b 0) ∩
      (boundary 3 X ∪ ⋃ l, ⋃ c, range (D.side l c)) ⊆ range (D.side i b) ∪ τ '' closedBall 0 2)
    (hcollar : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ 2 →
      τ w = D.slab i (unitPoint w, height b * (3 - ‖w‖))) :
    ∃ (W : Set ℂ) (r : ℝ) (L : Set ℂ), IsOpen W ∧ W ⊆ ball 0 2 ∧
      (∀ w ∈ W, τ w ∈ P ∧ ∀ l, τ w ∉ D.slab l '' (univ ×ˢ Icc (-1) 1)) ∧ r ∈ Ioo (1 : ℝ) 2 ∧
      Jordan.IsArc L ((r : ℂ) * D.edgePoint i j') ((r : ℂ) * D.edgePoint i j) ∧
      L ⊆ ball 0 r ∪ {(r : ℂ) * (D.edgePoint i j' : ℂ), (r : ℂ) * (D.edgePoint i j : ℂ)} ∧
      L ⊆ W := by
  set B := connectedComponentIn D.cut (D.side i b 0) with hBdef
  set bd := boundary 3 X with hbd
  set S : Set X := ⋃ l, D.slab l '' (univ ×ˢ Icc (-1 : ℝ) 1) with hSdef
  have hS : IsClosed S :=
    isClosed_iUnion_of_finite fun l => (isCompact_image_slab l isCompact_Icc).isClosed
  have hsidesS : (⋃ l, ⋃ c, range (D.side l c)) ⊆ S := by
    intro x hx
    obtain ⟨l, c, z, rfl⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion.2 ⟨l, _, ⟨mem_univ _, by cases c <;> simp [height]⟩, rfl⟩
  set W : Set ℂ := {w | w ∈ ball (0 : ℂ) 2 ∧ P ∈ 𝓝[bd] τ w ∧ τ w ∉ S} with hW
  have hτat : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 2 → τ w ∉ S → Tendsto τ (𝓝 w) (𝓝[bd] τ w) := by
    intro w hw hwS
    have hc : ContinuousAt τ w :=
      (hτc.mono ball_subset_closedBall).continuousAt (isOpen_ball.mem_nhds hw)
    refine tendsto_nhdsWithin_iff.2 ⟨hc, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hw, hc.preimage_mem_nhds (hS.isOpen_compl.mem_nhds hwS)]
      with v hv hvS
    exact (hτm (ball_subset_closedBall hv)).2.resolve_right fun h => hvS (hsidesS h)
  have hWo : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro w ⟨hw, hP, hwS⟩
    have hc : ContinuousAt τ w :=
      (hτc.mono ball_subset_closedBall).continuousAt (isOpen_ball.mem_nhds hw)
    filter_upwards [isOpen_ball.mem_nhds hw,
      hc.preimage_mem_nhds (hS.isOpen_compl.mem_nhds hwS),
      (hτat hw hwS).eventually (eventually_eventually_nhdsWithin.2 hP)] with v h1 h2 h3
    exact ⟨h1, h3, h2⟩
  have hWP : ∀ w ∈ W, τ w ∈ P := fun w ⟨hw, hP, hwS⟩ =>
    mem_of_mem_nhdsWithin ((hτm (ball_subset_closedBall hw)).2.resolve_right
      fun h => hwS (hsidesS h)) hP
  -- the collar beside the open edges
  have hWcol : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ < 2 →
      0 < ((unitPoint w : ℂ) ^ D.sides i).im → w ∈ W := by
    intro w h1 h2 him
    have hw : w ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.2 h2
    have e := hcollar w h1 h2.le
    refine ⟨hw, ?_, ?_⟩
    · have hO : IsOpen (D.slab i '' {p | 0 < ((p.1 : ℂ) ^ D.sides i).im}) :=
        (D.isOpenEmbedding_slab i).isOpenMap _ (isOpen_lt continuous_const (by fun_prop))
      refine mem_of_superset (inter_mem_nhdsWithin _ (hO.mem_nhds ⟨_, him, e.symm⟩)) ?_
      rintro _ ⟨hb, p, hp, rfl⟩
      exact (D.slab_mem_iff i p).2 ⟨(D.slab_mem_boundary_iff i p).1 hb, le_of_lt hp⟩
    · rw [e, hSdef, mem_iUnion]
      rintro ⟨l, ⟨z, t⟩, ⟨-, ht⟩, he⟩
      obtain rfl : l = i := by
        by_contra hne'
        exact disjoint_left.1 (D.disjoint_range hne') ⟨_, rfl⟩ ⟨_, he.symm⟩
      cases (D.isOpenEmbedding_slab l).injective he
      cases b <;> simp [height] at ht <;> linarith
  have hzn : ∀ l, ‖(D.edgePoint i l : ℂ)‖ = 1 := fun l => Circle.norm_coe _
  have hedge : ∀ (l : Fin (D.sides i)) (r : ℝ), 1 ≤ r → r < 2 →
      ((r : ℂ) * (D.edgePoint i l : ℂ)) ∈ W := by
    intro l r hr hr2
    refine hWcol _ ?_ ?_ ?_
    · simpa [hzn, abs_of_pos (show 0 < r by linarith)] using hr
    · simpa [hzn, abs_of_pos (show 0 < r by linarith)] using hr2
    · rw [unitPoint_ofReal_mul (hzn l) (by linarith)]
      have h := im_bigonRim_pow (D := D) (j := l) (j' := l) (1 : ℂ)
      rw [bigonRim_one] at h
      simp [h]
  -- the two ends are in one component
  obtain ⟨F, hFp, hFs, hFS, hFj, hFj'⟩ := exists_pushed_face i b j j' hface
  have hFim : F ⊆ τ '' closedBall 0 2 := fun x hx =>
    (hsurj ⟨(hFs hx).2, Or.inl (hX.subset_boundary (hFs hx).1)⟩).resolve_left fun ⟨z, hz⟩ =>
      hFS x hx i ⟨(z, height b), ⟨mem_univ _, by cases b <;> simp [height]⟩, hz⟩
  set C := closedBall (0 : ℂ) 2 ∩ τ ⁻¹' F with hC
  have hCimg : τ '' C = F := by rw [image_inter_preimage, inter_eq_right.2 hFim]
  have hin : ∀ w ∈ C, w ∈ ball (0 : ℂ) 2 := by
    rintro w ⟨hw, hwF⟩
    rw [mem_closedBall_zero_iff] at hw
    refine mem_ball_zero_iff.2 (hw.lt_of_ne fun h => ?_)
    refine hFS _ hwF i ?_
    rw [hcollar w (by linarith) hw, h]
    exact ⟨_, ⟨mem_univ _, by cases b <;> norm_num [height]⟩, rfl⟩
  have hτ32 : ∀ l : Fin (D.sides i), τ (((3 / 2 : ℝ) : ℂ) * D.edgePoint i l) =
      D.slab i (D.edgePoint i l, height b * (3 / 2)) := fun l => by
    have hn : ‖((3 / 2 : ℝ) : ℂ) * (D.edgePoint i l : ℂ)‖ = 3 / 2 := by
      rw [norm_mul, hzn, Complex.norm_real, Real.norm_of_nonneg (by norm_num), mul_one]
    rw [hcollar _ (by rw [hn]; norm_num) (by rw [hn]; norm_num),
      unitPoint_ofReal_mul (hzn l) (by norm_num), hn]
    norm_num
  have hmemC : ∀ l, D.slab i (D.edgePoint i l, height b * (3 / 2)) ∈ F →
      ((3 / 2 : ℝ) : ℂ) * (D.edgePoint i l : ℂ) ∈ C ∩ W := fun l hl => by
    refine ⟨⟨mem_closedBall_zero_iff.2 ?_, by rw [mem_preimage, hτ32]; exact hl⟩,
      hedge l _ (by norm_num) (by norm_num)⟩
    rw [norm_mul, hzn, Complex.norm_real, Real.norm_of_nonneg (by norm_num), mul_one]
    norm_num
  have hCp : IsPreconnected C := (isPreconnected_and_mem_closure_of_image
    (isCompact_closedBall 0 2) hτc hτi inter_subset_left (hmemC j hFj).1.1 (hCimg.symm ▸ hFp)
    (subset_closure (mem_image_of_mem τ (hmemC j hFj).1))).1
  have hcomp : ((3 / 2 : ℝ) : ℂ) * (D.edgePoint i j : ℂ) ∈
      connectedComponentIn W (((3 / 2 : ℝ) : ℂ) * (D.edgePoint i j' : ℂ)) := by
    refine mem_connectedComponentIn_of_locally hCp (fun w hw => ?_) (hmemC j' hFj') (hmemC j hFj)
    have hxS : τ w ∉ S := by
      rw [hSdef, mem_iUnion, not_exists]
      exact hFS _ hw.2
    have hxB : B ∈ 𝓝 (τ w) := by
      have hc := cut_mem_nhds (D := D) (hFS _ hw.2)
      have hx := (hτm hw.1).1
      rw [hBdef, connectedComponentIn_eq hx]
      exact nhdsWithin_eq_nhds.2 hc ▸
        connectedComponentIn_cut_mem_nhdsWithin hX.isManifold (connectedComponentIn_subset _ _ hx)
    obtain ⟨N, hNU, hNbd, hN, hNc, hNx⟩ := hX.exists_nhdsWithin_isPreconnected (hFs hw.2).1
      (inter_mem hxB (hS.isOpen_compl.mem_nhds hxS))
    refine ⟨τ ⁻¹' N ∩ ball 0 2, inter_mem ((hτat (hin w hw) hxS) hN)
      (isOpen_ball.mem_nhds (hin w hw)), ?_⟩
    have himg : τ '' (τ ⁻¹' N ∩ ball 0 2 ∩ W) = N ∩ {y | P ∈ 𝓝[bd] y} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨v, ⟨⟨hv, -⟩, -, hv', -⟩, rfl⟩
        exact ⟨hv, hv'⟩
      · rintro y ⟨hy, hyI⟩
        obtain ⟨hyB, hyS⟩ := hNU hy
        rcases hsurj ⟨hyB, Or.inl (hNbd hy)⟩ with ⟨z, hz⟩ | ⟨v, hv, rfl⟩
        · exact absurd (hz ▸ hsidesS (mem_iUnion₂.2 ⟨i, b, z, rfl⟩)) hyS
        · have hv2 : v ∈ ball (0 : ℂ) 2 := by
            rw [mem_closedBall_zero_iff] at hv
            refine mem_ball_zero_iff.2 (hv.lt_of_ne fun h => hyS ?_)
            rw [hcollar v (by linarith) hv, h]
            exact mem_iUnion.2 ⟨i, _, ⟨mem_univ _, by cases b <;> norm_num [height]⟩, rfl⟩
          exact ⟨v, ⟨⟨hy, hv2⟩, hv2, hyI, hyS⟩, rfl⟩
    exact isPreconnected_and_mem_closure_of_image (isCompact_closedBall 0 2) hτc hτi
      (fun v hv => ball_subset_closedBall hv.1.2) hw.1 (himg ▸ hNc) (himg ▸ hNx)
  obtain ⟨γ, hγ⟩ := ((hWo.connectedComponentIn).isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 (hmemC j' hFj').2)).joinedIn _
      (mem_connectedComponentIn (hmemC j' hFj').2) _ hcomp
  have hγW : ∀ t, γ t ∈ W := fun t => connectedComponentIn_subset _ _ (hγ t)
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_norm.comp γ.continuous).continuousOn
  have hmax : ∀ t, ‖γ t‖ ≤ ‖γ t₀‖ := fun t => ht₀ (mem_univ t)
  have hM1 : (3 / 2 : ℝ) ≤ ‖γ t₀‖ := by
    have := hmax 0
    rwa [γ.source, norm_mul, hzn, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      mul_one] at this
  have hM2 : ‖γ t₀‖ < 2 := mem_ball_zero_iff.1 (hγW t₀).1
  set r := (‖γ t₀‖ + 2) / 2 with hr
  have hr1 : 3 / 2 < r := by linarith
  have hr2 : r < 2 := by linarith
  -- the path out to the radius `r`
  set p : Fin (D.sides i) → ℂ := fun l => (r : ℂ) * (D.edgePoint i l : ℂ) with hp
  set q : Fin (D.sides i) → ℂ := fun l => ((3 / 2 : ℝ) : ℂ) * (D.edgePoint i l : ℂ) with hq
  have hpj : p j' ≠ p j := by
    intro h
    have h' : D.edgePoint i j' = D.edgePoint i j := Subtype.ext
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith)) h)
    refine hne (eq_of_mem_edgeArc (edgePoint_mem_edgeArc i j) ?_)
    rw [← h']
    exact edgePoint_mem_edgeArc i j'
  let full : Path (p j') (p j) :=
    ((Path.segment (p j') (q j')).trans γ).trans (Path.segment (q j) (p j))
  have hrange : range full ⊆ (ball 0 r ∪ {p j', p j}) ∩ W := by
    have hseg : ∀ l, segment ℝ (q l) (p l) ⊆ (ball 0 r ∪ {p l}) ∩ W := by
      intro l x hx
      rw [segment_eq_image] at hx
      obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := hx
      have e : (1 - a) • q l + a • p l =
          (((1 - a) * (3 / 2) + a * r : ℝ) : ℂ) * (D.edgePoint i l : ℂ) := by
        simp only [hp, hq, Complex.real_smul]
        push_cast
        ring
      dsimp only
      rw [e]
      refine ⟨?_, hedge l _ (by nlinarith) (by nlinarith)⟩
      rcases ha1.lt_or_eq with h | h
      · refine Or.inl (mem_ball_zero_iff.2 ?_)
        rw [norm_mul, hzn, Complex.norm_real, Real.norm_of_nonneg (by nlinarith), mul_one]
        nlinarith
      · exact Or.inr (by rw [h]; simp [hp])
    simp only [full, Path.trans_range, Path.range_segment]
    refine union_subset (union_subset ?_ ?_) ?_
    · rw [segment_symm]
      intro x hx
      exact ⟨(hseg j' hx).1.imp id fun h => Or.inl h, (hseg j' hx).2⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨Or.inl (mem_ball_zero_iff.2 (by linarith [hmax t])), hγW t⟩
    · intro x hx
      exact ⟨(hseg j hx).1.imp id fun h => Or.inr h, (hseg j hx).2⟩
  obtain ⟨γ', hγ'i, hγ'r⟩ := full.exists_injective_range_subset hpj
  refine ⟨W, r, range γ', hWo, fun w hw => hw.1,
    fun w hw => ⟨hWP w hw, fun l hl => hw.2.2 (mem_iUnion.2 ⟨l, hl⟩)⟩, ⟨by linarith, hr2⟩, ?_,
    fun x hx => (hrange (hγ'r hx)).1, fun x hx => (hrange (hγ'r hx)).2⟩
  refine ⟨γ'.extend, γ'.continuous_extend.continuousOn, fun s hs t ht h => ?_, ?_,
    γ'.extend_zero, γ'.extend_one⟩
  · rw [γ'.extend_apply hs, γ'.extend_apply ht] at h
    exact congrArg Subtype.val (hγ'i h)
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, (γ'.extend_apply ht).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, γ'.extend_apply t.2⟩

end DiscSystem

end SkeinStructure.Guts

end
