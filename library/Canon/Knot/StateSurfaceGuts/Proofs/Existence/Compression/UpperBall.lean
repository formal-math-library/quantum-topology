/-
What lies above the lower balls is kept by a compression, with its colours.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Alternating.Corner
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.NewFaces
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.PrimedLabels

/-!
# The part above the lower balls under compressions

A set lies above in a labelled system when it misses the lower balls, every parabolic point
outside the lower balls is joined to it in the parabolic part of the balls, and some colouring of
the faces gives the upper edges and the points of the set their prescribed colours.  A compression
on a lower side keeps a set above, as long as the two slots of the bigon have one colour.

Route: Futer–Kalfagianni–Purcell, proof of Proposition 4.18.  Departure: the balls above are
compared through a fixed set and colours instead of through the drawing.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.KeepsAbove`: a coloured set lies above.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsBigonDisc.notMem_parabolic`: the strip of a bigon is not
  parabolic.
* `SkeinStructure.Guts.DiscSystem.IsSplitSystem.keepsAbove`.
-/

open Set Metric Topology Filter TopManifold

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {S C : Type*} {m : ℕ}

/-- `Z` misses the lower balls, every parabolic point outside them is joined to `Z` in the
parabolic part of the balls, and some colouring of faces gives the upper edges the colours `col`
and the points of `Z` the colours `hue`. -/
structure KeepsAbove (D : DiscSystem P m) (slot : (Σ i, Fin (D.sides i)) ≃ S)
    (down : Fin m → Bool) (Z : Set X) (col : S → C) (hue : X → C) : Prop where
  /-- The set is in the balls, off the lower ones. -/
  mem : ∀ z ∈ Z, z ∈ D.cut ∧ ∀ i, z ∉ connectedComponentIn D.cut (D.side i (down i) 0)
  /-- Each parabolic point off the lower balls is joined to the set. -/
  joined : ∀ x ∈ parabolic P ∩ D.cut,
    (∀ i, x ∉ connectedComponentIn D.cut (D.side i (down i) 0)) →
    ∃ z ∈ Z, z ∈ connectedComponentIn (parabolic P ∩ D.cut) x
  /-- The colours of the faces. -/
  colour : ∃ Φ : Set X → C, (∀ x, Φ (D.slotFace slot (fun i => !down i) x) = col x) ∧
    ∀ z ∈ Z ∩ P, Φ (D.face z) = hue z

variable [T2Space X] {D : DiscSystem P m} {i : Fin m} {b : Bool} {j j' : Fin (D.sides i)}
  {c ε : ℝ} {τ : ℂ → X} {s s' : closedBall (0 : ℂ) 1 × ℝ → X} {M O O' : Set X}
  {D' : DiscSystem P (m + 1)}

/-- Inside the strip of a bigon disc the boundary of the manifold is in `P`, so no point there is
parabolic. -/
theorem IsBigonDisc.notMem_parabolic (h : IsBigonDisc D i b j j' c ε τ)
    (hM : IsTopologicalManifold 3 X) {w : ℂ} (hw : ‖w‖ < 2) (him : |w.im| < ε) :
    τ w ∉ parabolic P := by
  have hwm : w ∈ closedBall (0 : ℂ) 2 := mem_closedBall_zero_iff.2 hw.le
  have hside := h.strip_notMem w hw him.le
  set B := connectedComponentIn D.cut (D.side i b 0)
  have hwB : τ w ∈ B := (h.mapsTo hwm).1
  have hwc : τ w ∈ D.cut := connectedComponentIn_subset _ _ hwB
  set K := closedBall (0 : ℂ) 2 ∩ {u | ε ≤ |u.im|}
  have hK : IsClosed (τ '' K) :=
    (((isCompact_closedBall 0 2).inter_right (isClosed_le continuous_const (by fun_prop))
      ).image_of_continuousOn (h.continuousOn.mono inter_subset_left)).isClosed
  have hwK : τ w ∉ τ '' K := by
    rintro ⟨u, hu, e⟩
    obtain rfl := h.injOn hu.1 hwm e
    exact him.not_ge hu.2
  have hcl : IsClosed (range (D.side i b)) := (isCompact_range (continuous_side i b)).isClosed
  have hcut : D.cut ∈ 𝓝 (τ w) := cut_mem_nhds fun l hl => by
    obtain ⟨a, z, e⟩ := exists_side_eq_of_mem hwc hl
    exact hside (mem_iUnion₂.2 ⟨l, a, z, e⟩)
  have hB : B ∈ 𝓝 (τ w) := by
    have := connectedComponentIn_cut_mem_nhdsWithin hM hwc
    rwa [← connectedComponentIn_eq hwB, nhdsWithin_eq_nhds.2 hcut] at this
  intro hp
  obtain ⟨y, ⟨⟨hyB, hys⟩, hyK⟩, hyb, hyP⟩ := mem_closure_iff_nhds.1 hp
    ((B ∩ (range (D.side i b))ᶜ) ∩ (τ '' K)ᶜ) (inter_mem (inter_mem hB
      (hcl.isOpen_compl.mem_nhds fun hs => hside (by
        obtain ⟨z, hz⟩ := hs
        exact mem_iUnion₂.2 ⟨i, b, z, hz⟩))) (hK.isOpen_compl.mem_nhds hwK))
  obtain ⟨u, hu, rfl⟩ := (h.sphere_subset ⟨hyB, Or.inl hyb⟩).resolve_left hys
  have hue : |u.im| ≤ ε := (lt_of_not_ge fun h' => hyK ⟨u, ⟨hu, h'⟩, rfl⟩).le
  exact hyP (connectedComponentIn_subset _ _
    (h.strip u (mem_closedBall_zero_iff.1 hu) hue)).1

/-- A parabolic point of the middle part is joined to the side of the old disc in the parabolic
part of the middle and the old slab. -/
theorem IsBigonSplit.exists_side_of_parabolic (hs : IsBigonSplit D i b j j' ε τ s s' M O O')
    (h : IsBigonDisc D i b j j' c ε τ) (hM : IsTopologicalManifold 3 X) {x : X}
    (hx : x ∈ parabolic P ∩ M) :
    ∃ z, D.side i b z ∈ connectedComponentIn
      (parabolic P ∩ (M ∪ D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1))) x := by
  have hxb : x ∈ boundary 3 X := by
    have hsub : parabolic P ⊆ boundary 3 X :=
      closure_minimal sdiff_subset
        (isClosed_boundary_of_forall_exists_chart hM.exists_halfSpace_chart)
    exact hsub hx.1
  rcases hs.sphere_middle.subset ⟨hx.2, Or.inl hxb⟩ with ⟨z, rfl⟩ | ⟨w, hwM, rfl⟩
  · exact ⟨z, mem_connectedComponentIn ⟨hx.1, Or.inl hx.2⟩⟩
  obtain ⟨hw2, hw⟩ := hwM
  have hwm : w ∈ closedBall (0 : ℂ) 2 := mem_closedBall_zero_iff.2 hw2
  -- a parabolic point is far out in the collar
  have hfar : (25 : ℝ) / 16 ≤ ‖w‖ := by
    by_contra! hlt
    have h1 : bandLevel ε w ≥ 1 / 4 := hw.1
    have h2 : bandLevel ε (-w) ≥ 1 / 4 := hw.2
    simp only [bandLevel, norm_neg, Complex.neg_im, ge_iff_le, le_max_iff] at h1 h2
    have e1 := h1.resolve_left (by intro h'; linarith)
    have e2 := h2.resolve_left (by intro h'; linarith)
    have hε := h.pos
    have g1 : w.im / ε ≤ 7 / 16 := by linarith
    have g2 : -w.im / ε ≤ 7 / 16 := by linarith
    rw [div_le_iff₀ hε] at g1 g2
    exact h.notMem_parabolic hM (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩) hx.1
  set r := ‖w‖
  have hr : 0 < r := by linarith
  have h2r : (1 : ℝ) ≤ 2 / r := by rw [le_div_iff₀ hr]; linarith
  -- out along the ray to the side
  let ray : ℝ → X := fun t => τ ((t : ℂ) * w)
  have hn : ∀ t ∈ Icc 1 (2 / r), ‖(t : ℂ) * w‖ = t * r ∧ r ≤ t * r ∧ t * r ≤ 2 :=
      fun t ht => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
    refine ⟨rfl, le_mul_of_one_le_left hr.le ht.1, ?_⟩
    have := ht.2
    rwa [le_div_iff₀ hr] at this
  have hmid : ∀ t ∈ Icc 1 (2 / r), ray t ∈ M := fun t ht => by
    obtain ⟨e, hrt, ht2⟩ := hn t ht
    refine (hs.sphere_middle.symm.subset
      (Or.inr ⟨(t : ℂ) * w, ⟨e.trans_le ht2, ?_, ?_⟩, rfl⟩)).1
    · refine le_max_iff.2 (Or.inl ?_)
      rw [e]; linarith
    · refine le_max_iff.2 (Or.inl ?_)
      rw [norm_neg, e]; linarith
  have hcol : ∀ t ∈ Icc 1 (2 / r),
      ray t = D.slab i (bigonRim D j j' w, height b * (1 + (2 - t * r) * c)) := fun t ht => by
    obtain ⟨e, hrt, ht2⟩ := hn t ht
    have := h.collar ((t : ℂ) * w) (by rw [e]; linarith) (e.trans_le ht2)
    rw [e, bigonRim_ofReal_mul (by linarith [ht.1])] at this
    exact this
  have h1 : ray 1 = τ w := by simp [ray]
  have hpar : ∀ t ∈ Icc 1 (2 / r), ray t ∈ parabolic P := fun t ht => by
    rw [hcol t ht, slab_mem_parabolic_iff]
    have := hx.1
    rw [← h1, hcol 1 ⟨le_rfl, h2r⟩, slab_mem_parabolic_iff] at this
    exact this
  refine ⟨bigonRim D j j' w, ?_⟩
  have hend : D.side i b (bigonRim D j j' w) = ray (2 / r) := by
    rw [hcol _ ⟨h2r, le_rfl⟩, div_mul_cancel₀ _ hr.ne']
    simp [side]
  rw [hend]
  refine (isPreconnected_Icc.image ray ?_).subset_connectedComponentIn
    ⟨1, ⟨le_rfl, h2r⟩, h1⟩ ?_ ⟨_, ⟨h2r, le_rfl⟩, rfl⟩
  · exact h.continuousOn.comp (by fun_prop) fun t ht =>
      mem_closedBall_zero_iff.2 ((hn t ht).1.trans_le (hn t ht).2.2)
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨hpar t ht, Or.inl (hmid t ht)⟩

/-- **A compression keeps a set above.** -/
theorem IsSplitSystem.keepsAbove {slot : (Σ l, Fin (D.sides l)) ≃ S} {down : Fin m → Bool}
    {slot' : (Σ a, Fin (D'.sides a)) ≃ S} {down' : Fin (m + 1) → Bool} (hX : IsPared P)
    (hD : IsSplitSystem D i j j' s s' D')
    (hs : IsBigonSplit D i (down i) j j' ε τ s s' M O O')
    (h : IsBigonDisc D i (down i) j j' c ε τ) (hne : j ≠ j')
    (hface : D.edgeFace i (down i) j = D.edgeFace i (down i) j')
    (hsep : ∀ l l', connectedComponentIn D.cut (D.side l (down l) 0) ≠
      connectedComponentIn D.cut (D.side l' (!down l') 0))
    (hd1 : down' (Fin.last m) = down i) (hd2 : ∀ l : Fin m, down' l.castSucc = down l)
    (hsub : ∀ a, ∃ l, connectedComponentIn D'.cut (D'.side a (down' a) 0) ⊆
      connectedComponentIn D.cut (D.side l (down l) 0))
    (huppt : ∀ x, ∃ v x₀, Relation.EqvGen (fun u v => D.slotFace slot (fun l => !down l) u =
        D.slotFace slot (fun l => !down l) v ∨
        u = slot ⟨i, j⟩ ∧ v = slot ⟨i, j'⟩) x x₀ ∧
      IsUpperAt D i (down i) M v (D.slotFace slot (fun l => !down l) x₀) ∧
      D'.slotFace slot' (fun a => !down' a) x = connectedComponentIn (P ∩ splitCut D i s s') v)
    {Z : Set X} {col : S → C} {hue : X → C}
    (hpq : col (slot ⟨i, j⟩) = col (slot ⟨i, j'⟩))
    (hK : D.KeepsAbove slot down Z col hue) : D'.KeepsAbove slot' down' Z col hue := by
  classical
  have hM := hX.isManifold
  set b := down i with hb
  have hsep0 := hsep i i
  obtain ⟨hmem, hjoin, Φ, hΦcol, hΦhue⟩ := hK
  obtain ⟨ecut, -, hdO, hdJ⟩ := hs.splitCut_eq hM hsep0
  obtain ⟨hO, hO', hJ, hR⟩ := hs.connectedComponentIn_splitCut hM hsep0
  obtain ⟨hJsub, -⟩ := hs.mem_nhdsWithin_joinedBall hM hsep0
  set B := connectedComponentIn D.cut (D.side i b 0) with hBdef
  set B' := connectedComponentIn D.cut (D.side i (!b) 0) with hB'def
  set T := D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1)
  have hold : ∀ z ∈ D.cut, z ∉ B → z ∈ splitCut D i s s' := fun z hz hzB =>
    Or.inl ⟨hz, fun hn => hzB (hn.elim (fun h => (hs.range_fst (image_subset_range _ _ h)).1)
      fun h => (hs.range_snd (image_subset_range _ _ h)).1)⟩
  refine ⟨fun z hz => ⟨hD.cut_eq ▸ hold z (hmem z hz).1 ((hmem z hz).2 i), fun a ha => ?_⟩,
    fun x hx hxlow => ?_, ?_⟩
  · obtain ⟨l, hl⟩ := hsub a
    exact (hmem z hz).2 l (hl ha)
  · -- from a parabolic point out of the old lower balls
    have hup : ∀ y ∈ parabolic P ∩ D.cut,
        (∀ l, y ∉ connectedComponentIn D.cut (D.side l (down l) 0)) →
        y ∈ connectedComponentIn (parabolic P ∩ D'.cut) x →
        ∃ z ∈ Z, z ∈ connectedComponentIn (parabolic P ∩ D'.cut) x := by
      intro y hy hylow hyx
      obtain ⟨z, hz, hzy⟩ := hjoin y hy hylow
      refine ⟨z, hz, connectedComponentIn_eq hyx ▸ ?_⟩
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hy) (fun u hu => ?_) hzy
      obtain ⟨hu1, hu2⟩ := connectedComponentIn_subset _ _ hu
      refine ⟨hu1, hD.cut_eq ▸ hold u hu2 fun huB => hylow i ?_⟩
      rw [connectedComponentIn_eq
          (show u ∈ connectedComponentIn D.cut (D.side i (down i) 0) from huB),
        ← connectedComponentIn_eq (connectedComponentIn_mono y inter_subset_right hu)]
      exact mem_connectedComponentIn hy.2
    -- down the old slab
    have hB'low : ∀ y ∈ B', ∀ l, y ∉ connectedComponentIn D.cut (D.side l (down l) 0) :=
      fun y hy l hl =>
        hsep l i ((connectedComponentIn_eq hl).trans (connectedComponentIn_eq hy).symm)
    have hslab : ∀ z t, t ∈ Icc (-1 : ℝ) 1 → D.slab i (z, t) ∈ parabolic P →
        D.slab i (z, t) ∈ connectedComponentIn (parabolic P ∩ D'.cut) x →
        ∃ z ∈ Z, z ∈ connectedComponentIn (parabolic P ∩ D'.cut) x := by
      intro z t ht hzp hzx
      have hline : D.side i (!b) z ∈ parabolic P :=
        (slab_mem_parabolic_iff i _).2 ((slab_mem_parabolic_iff i (z, t)).1 hzp :)
      have hyB' : D.side i (!b) z ∈ B' := by
        rw [hB'def, connectedComponentIn_side_eq i (!b) 0 z]
        exact mem_connectedComponentIn (range_side_subset_cut i _ ⟨z, rfl⟩)
      refine hup _ ⟨hline, range_side_subset_cut i _ ⟨z, rfl⟩⟩ (hB'low _ hyB') ?_
      rw [connectedComponentIn_eq hzx]
      refine (((isPreconnected_singleton (x := z)).prod isPreconnected_Icc).image _
        (D.isOpenEmbedding_slab i).continuous.continuousOn).subset_connectedComponentIn
          ⟨(z, t), ⟨rfl, ht⟩, rfl⟩ ?_
          ⟨(z, height (!b)), ⟨rfl, by cases b <;> simp [height]⟩, rfl⟩
      rintro _ ⟨⟨v, u⟩, ⟨rfl, hu⟩, rfl⟩
      exact ⟨(slab_mem_parabolic_iff i _).2 ((slab_mem_parabolic_iff i (v, t)).1 hzp :),
        hD.cut_eq ▸ hJsub (Or.inl (Or.inr ⟨_, ⟨mem_univ _, hu⟩, rfl⟩))⟩
    have hxs : x ∈ splitCut D i s s' := hD.cut_eq ▸ hx.2
    rcases ecut.subset hxs with hxO | (hxO' | hxJ) | hxR
    · refine absurd ?_ (hxlow i.castSucc)
      rw [hD.cut_eq, hd2, hD.side_fst, hO _ (hs.side_fst 0).2]
      exact hxO
    · refine absurd ?_ (hxlow (Fin.last m))
      rw [hD.cut_eq, hd1, hD.side_snd, hO' _ (hs.side_snd 0).2]
      exact hxO'
    · rcases hxJ with (hxM | ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩) | hxB'
      · obtain ⟨z, hz⟩ := hs.exists_side_of_parabolic h hM ⟨hx.1, hxM⟩
        refine hslab z (height b) (by cases b <;> simp [height])
          (connectedComponentIn_subset _ _ hz).1 ?_
        exact connectedComponentIn_mono x (inter_subset_inter_right _ (hD.cut_eq ▸
          (fun u hu => hJsub (Or.inl hu)))) hz
      · exact hslab z t ht hx.1 (mem_connectedComponentIn hx)
      · exact hup x ⟨hx.1, connectedComponentIn_subset _ _ hxB'⟩ (hB'low x hxB')
          (mem_connectedComponentIn hx)
    · refine hup x ⟨hx.1, hxR.1⟩ (fun l hl => ?_) (mem_connectedComponentIn hx)
      by_cases hli : l = i
      · rw [hli] at hl
        exact hxR.2 (Or.inl hl)
      · refine hxlow l.castSucc ?_
        rw [hD.cut_eq, hd2, hD.side_old hli]
        have hzR : D.side l (down l) 0 ∈ otherBalls D i b :=
          (hs.mem_nhdsWithin_otherBalls hM hsep0 hxR).1 (connectedComponentIn_eq hl ▸
            mem_connectedComponentIn (range_side_subset_cut l _ ⟨0, rfl⟩))
        rw [hR _ hzR]
        exact hl
  · -- the colours
    let Φ' : Set X → C := fun F =>
      if hF : ∃ G v, IsUpperAt D i b M v G ∧
          connectedComponentIn (P ∩ splitCut D i s s') v = F
      then Φ hF.choose else Φ F
    have hkey : ∀ v G, IsUpperAt D i b M v G →
        Φ' (connectedComponentIn (P ∩ splitCut D i s s') v) = Φ G := by
      intro v G hv
      have hF : ∃ G' v', IsUpperAt D i b M v' G' ∧
          connectedComponentIn (P ∩ splitCut D i s s') v' =
          connectedComponentIn (P ∩ splitCut D i s s') v := ⟨G, v, hv, rfl⟩
      simp only [Φ', dif_pos hF]
      obtain ⟨v', hv', he⟩ := hF.choose_spec
      have hj : ∀ l, Φ (D.edgeFace i (!b) l) = col (slot ⟨i, l⟩) := fun l => by
        rw [← hΦcol, slotFace, Equiv.symm_apply_apply]
      rcases hs.eq_or_of_isUpperAt h hne hX hface hsep0 hv' hv he with e | ⟨e1, e2⟩
      · rw [e]
      · rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1, e2] <;> simp only [hj, hpq]
    refine ⟨Φ', fun x => ?_, fun z hz => ?_⟩
    · obtain ⟨v, x₀, hR', hv, e⟩ := huppt x
      rw [e, hkey v _ hv, hΦcol]
      symm
      clear e hv
      induction hR' with
      | rel u v huv =>
        rcases huv with e | ⟨rfl, rfl⟩
        exacts [by rw [← hΦcol, e, hΦcol], hpq]
      | refl u => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂
    · have hzc := hmem z hz.1
      rw [face, hD.cut_eq, hkey z (D.face z) (Or.inr ⟨⟨hz.2, hzc.1⟩, hzc.2 i, rfl⟩)]
      exact hΦhue z hz

end SkeinStructure.Guts.DiscSystem

end
