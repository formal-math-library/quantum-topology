/-
The crossing numbers of the colouring of a one-curve diagram, read from the curve.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Homotopic.Monodromy
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.NormalColour

/-!
# The crossing numbers of a coloured curve

The cusp pairs of the arcs and the growth of the loops of a tangle do not change along an isotopy
of tangles.  The slide is a homotopy of loops in the surface less the marked points, and keeps the
cusp pairs of arcs.  So the crossing numbers of the normal diagram that gives the colouring of a
curve are read from the cusp pairs or from the growth of the curve itself.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.HasNormalColour.exists_crossesAlong_of_arc`
* `Canon.MarkedSurface.ShiftBoxes.HasNormalColour.exists_hasLoopGrowth_of_loop`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

open Skein

variable {S : MarkedSurface} {T : IdealTriangulation S}

/-- The shadow of a loop of a tangle on the surface. -/
def Skein.Tangle.loopShadow (α : Tangle S.punctured) (i : Fin α.numLoops) (t : ℝ) : S.carrier :=
  ((α.loop i t).proj.1 : S.carrier)

namespace IdealTriangulation

variable [TopologicalSpace (FreeGroup (Fin T.numEdges))]
  [DiscreteTopology (FreeGroup (Fin T.numEdges))]

/-- Along an isotopy of tangles the cusp pairs of all arcs, and the growth of all loops, stay. -/
lemma shadows_iff_of_isIsotopic {α β : StatedTangle S.punctured} (h : α.IsIsotopic β)
    (Z : Set (Sym2 (T.Cusp T.freeSheets))) (k : Fin T.numEdges → ℕ) :
    α.numLoops = β.numLoops ∧
      ((∀ j, T.endCusps (α.arcShadow j) = Z) ↔ ∀ j, T.endCusps (β.arcShadow j) = Z) ∧
      ((∀ l, T.HasLoopGrowth (α.loopShadow l) k) ↔
        ∀ l, T.HasLoopGrowth (β.loopShadow l) k) := by
  induction h with
  | refl => exact ⟨rfl, Iff.rfl, Iff.rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.symm⟩
  | trans _ _ _ _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, ih.2.1.trans ih'.2.1, ih.2.2.trans ih'.2.2⟩
  | rel α β h =>
    obtain ⟨e, r, ⟨e', r', Φ, Ψ, hΦ, hΨ, hband, hΦ0, hΨ0, hΦ1, hΨ1⟩, -⟩ := h
    have hproj : Continuous fun z : FramedPoint S.punctured => (z.proj.1 : S.carrier) :=
      continuous_subtype_val.comp (continuous_fst.comp (FiberBundle.continuous_proj _ _))
    refine ⟨by simpa using Fintype.card_congr e', ?_, ?_⟩
    · have key : ∀ j, T.endCusps (α.arcShadow j) = T.endCusps (β.arcShadow (e j)) := fun j => by
        have hfam := endCusps_eq_of_family (T := T)
          (H := fun q : ℝ × ℝ => ((Ψ j q).proj.1 : S.carrier))
          (hproj.comp_continuousOn ((hΨ j).continuousOn.mono fun q hq => ⟨trivial, hq.2⟩))
          (fun q _ => (Ψ j q).proj.1.2)
          fun l _ => ⟨(𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
            ((hband l).end_boundary j false), (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
            ((hband l).end_boundary j true)⟩
        rw [endCusps_congr (γ' := α.arcShadow j) fun u hu => by
          show ((Ψ j (0, u)).proj.1 : S.carrier) = _; rw [hΨ0 j u hu]; rfl] at hfam
        rw [hfam]
        rcases hr : r j
        · exact endCusps_congr fun u hu => by
            show ((Ψ j (1, u)).proj.1 : S.carrier) = _
            rw [hΨ1 j u hu, hr]; rfl
        · rw [← endCusps_reverse (γ := β.arcShadow (e j))]
          exact endCusps_congr fun u hu => by
            show ((Ψ j (1, u)).proj.1 : S.carrier) = _
            rw [hΨ1 j u hu, hr]; rfl
      exact ⟨fun h j => by rw [← e.apply_symm_apply j, ← key]; exact h _,
        fun h j => (key j).trans (h _)⟩
    · have key : ∀ l, T.HasLoopGrowth (α.loopShadow l) k ↔
          T.HasLoopGrowth (β.loopShadow (e' l)) k := fun l => by
        have hfam := hasLoopGrowth_iff_of_family (T := T) (k := k)
          (H := fun q : ℝ × ℝ => ((Φ l q).proj.1 : S.carrier))
          (hproj.comp (hΦ l).continuous).continuousOn (fun q _ => (Φ l q).proj.1.2)
          fun s _ u => congrArg (fun z : FramedPoint S.punctured => (z.proj.1 : S.carrier))
            ((hband s).loops.periodic l u)
        simp only [hΦ0, hΦ1] at hfam
        refine hfam.trans ?_
        rcases r' l
        · exact Iff.rfl
        · exact hasLoopGrowth_comp_neg (γ := β.loopShadow (e' l))
      exact ⟨fun h l => by rw [← e'.apply_symm_apply l, ← key]; exact h _,
        fun h l => (key l).2 (h _)⟩

end IdealTriangulation

namespace MarkedSurface.ShiftBoxes

open IdealTriangulation Skein.Shift

variable (B : ShiftBoxes S)

/-- The slide is homotopic to the identity of the interior through maps missing the marked
points: in a box the points move along segments. -/
lemma exists_slideHomotopy : ∃ M : ℝ × S.carrier → S.carrier,
    ContinuousOn M (Icc 0 1 ×ˢ S.boundaryᶜ) ∧
      (∀ x ∉ S.boundary, M (0, x) = x ∧ M (1, x) = B.slide x) ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ S.boundaryᶜ, M q ∉ S.marked := by
  classical
  let M : ℝ × S.carrier → S.carrier := fun q =>
    if h : ∃ p, q.2 ∈ (B.box p).nbhd then (B.box h.choose).point
      ((1 - q.1) • (B.box h.choose).coord q.2 + q.1 • (B.box h.choose).coord (B.slide q.2))
    else q.2
  have hM : ∀ {p : S.marked} {q : ℝ × S.carrier}, q.2 ∈ (B.box p).nbhd → M q = (B.box p).point
      ((1 - q.1) • (B.box p).coord q.2 + q.1 • (B.box p).coord (B.slide q.2)) := by
    intro p q hp
    have h : ∃ p, q.2 ∈ (B.box p).nbhd := ⟨p, hp⟩
    simp only [M, dif_pos h]
    rw [B.eq_of_mem_nbhd h.choose_spec hp]
  have himg : ∀ {p : S.marked} {x : S.carrier}, x ∈ (B.box p).nbhd → x ∉ S.boundary →
      ∀ l ∈ Icc (0 : ℝ) 1,
        (1 - l) • (B.box p).coord x + l • (B.box p).coord (B.slide x) ∈
          (B.box p).coord '' (B.box p).nbhd := by
    intro p x hp hb l hl
    rw [(B.slide_mem hp hb).2]
    by_cases h : ∃ j, 2 ≤ |(B.box p).coord x j|
    · rw [shiftPlane_eq_self h, ← add_smul, sub_add_cancel, one_smul]
      exact mem_image_of_mem _ hp
    · push Not at h
      refine (B.box p).mem_image _ ?_ fun j => ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, shiftPlane_zero]
        rw [← add_mul, sub_add_cancel, one_mul]
        exact (B.coord_pos hp hb).le
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact abs_le.2 (convex_Icc (-2 : ℝ) 2 (abs_le.1 (h j).le)
          (abs_le.1 (shiftPlane_mem_square (B.coord_pos hp hb) h j).le)
          (sub_nonneg.2 hl.2) hl.1 (sub_add_cancel 1 l))
  refine ⟨M, ?_, fun x hx => ?_, ?_⟩
  · rintro ⟨l, x⟩ ⟨hl, hx : x ∉ S.boundary⟩
    by_cases hbx : ∃ p, x ∈ (B.box p).nbhd
    · obtain ⟨p, hp⟩ := hbx
      have hnear : ∀ᶠ q in 𝓝[Icc (0 : ℝ) 1 ×ˢ S.boundaryᶜ] (l, x), q.2 ∈ (B.box p).nbhd :=
        (continuous_snd.continuousWithinAt (x := (l, x))).eventually
          ((B.box p).isOpen_nbhd.mem_nhds hp)
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (hnear.mono fun q hq => hM hq) (hM hp)
      have hc : ∀ {y : S.carrier}, y ∈ (B.box p).nbhd → ContinuousAt (B.box p).coord y := fun hy =>
        (B.box p).contMDiffOn_coord.continuousOn.continuousAt ((B.box p).isOpen_nbhd.mem_nhds hy)
      have hcomb : ContinuousWithinAt (fun q : ℝ × S.carrier =>
          (1 - q.1) • (B.box p).coord q.2 + q.1 • (B.box p).coord (B.slide q.2))
          (Icc 0 1 ×ˢ S.boundaryᶜ) (l, x) :=
        ((continuousWithinAt_const.sub continuous_fst.continuousWithinAt).smul
          ((hc hp).comp_continuousWithinAt (f := Prod.snd) (x := (l, x))
            continuous_snd.continuousWithinAt)).add
          (continuous_fst.continuousWithinAt.smul
            ((hc (B.slide_mem hp hx).1).comp_continuousWithinAt
              (f := fun q : ℝ × S.carrier => B.slide q.2) (x := (l, x))
              ((B.contMDiffAt_slide hx).continuousAt.comp_continuousWithinAt
                (f := Prod.snd) (x := (l, x)) continuous_snd.continuousWithinAt)))
      refine (((B.box p).contMDiffOn_point.continuousOn _ (himg hp hx l hl)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hcomb, ?_⟩) :)
      filter_upwards [hnear, self_mem_nhdsWithin] with q hq hqI
      exact himg hq hqI.2 _ hqI.1
    · -- away from the boxes nothing moves
      have hev := (B.exists_box_or_eventually_eq x).resolve_left hbx
      refine (continuous_snd.continuousWithinAt (x := (l, x))).congr_of_eventuallyEq ?_
        (by simp only [M, dif_neg hbx])
      filter_upwards [(continuous_snd.continuousWithinAt (x := (l, x))).eventually hev]
        with q hq
      by_cases h : ∃ p, q.2 ∈ (B.box p).nbhd
      · obtain ⟨p, hp⟩ := h
        rw [hM hp, show B.slide q.2 = q.2 from hq, ← add_smul, sub_add_cancel, one_smul,
          (B.box p).point_coord _ hp]
      · simp only [M, dif_neg h]
  · by_cases h : ∃ p, x ∈ (B.box p).nbhd
    · obtain ⟨p, hp⟩ := h
      rw [hM (q := (0, x)) hp, hM (q := (1, x)) hp]
      simp [(B.box p).point_coord _ hp, (B.box p).point_coord _ (B.slide_mem hp hx).1]
    · have h1 : B.slide x = x := B.slide_eq_self fun p hp => absurd ⟨p, hp⟩ h
      simp only [M, dif_neg h, h1, and_self]
  · rintro ⟨l, x⟩ ⟨hl, hx : x ∉ S.boundary⟩
    by_cases h : ∃ p, x ∈ (B.box p).nbhd
    · obtain ⟨p, hp⟩ := h
      rw [hM (q := (l, x)) hp]
      obtain ⟨hn, hc⟩ := (B.box p).point_mem (himg hp hx l hl)
      intro hm
      have h0 := ((B.box p).coord_zero_iff _ hn).2 (B.mem_boundary hm)
      rw [hc, (B.slide_mem hp hx).2] at h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, shiftPlane_zero] at h0
      have := B.coord_pos hp hx
      linarith
    · simp only [M, dif_neg h]
      exact fun hm => hx (B.mem_boundary hm)

variable {B} {D : CurveDiagram S} {c : Fin T.numFaces × Fin 3 → ℕ}
  [TopologicalSpace (FreeGroup (Fin T.numEdges))] [DiscreteTopology (FreeGroup (Fin T.numEdges))]

/-- A loop and its slide have the same growth. -/
lemma hasLoopGrowth_slideCurve_iff {i : Fin D.numCurves} (hi : D.isArc i = false)
    (k : Fin T.numEdges → ℕ) :
    T.HasLoopGrowth (B.slideCurve D i) k ↔ T.HasLoopGrowth (D.curve i) k := by
  obtain ⟨M, hMc, hM, hMm⟩ := B.exists_slideHomotopy
  have hin : ∀ t, t ∈ innerDomain (D.isArc i) := fun t => by rw [hi]; exact mem_univ t
  have hb : ∀ t, D.curve i t ∉ S.boundary := fun t => notMem_boundary_inner D (hin t)
  have hc : Continuous (D.curve i) := by
    have := D.isTransverse.continuousOn i
    rw [hi] at this
    exact continuousOn_univ.1 this
  have hfam := hasLoopGrowth_iff_of_family (T := T) (k := k)
    (H := fun q : ℝ × ℝ => M (q.1, D.curve i q.2))
    (hMc.comp (by fun_prop) fun q hq => ⟨hq.1, hb q.2⟩)
    (fun q hq => hMm _ ⟨hq.1, hb q.2⟩)
    fun l _ u => congrArg (fun x => M (l, x)) (D.isTransverse.periodic hi u)
  simp only [fun t => (hM _ (hb t)).1, fun t => (hM _ (hb t)).2] at hfam
  rw [show B.slideCurve D i = fun t => B.slide (D.curve i t) from
    funext fun t => B.slideCurve_inner D (hin t)]
  exact hfam.symm

namespace HasNormalColour

/-- **A coloured arc**: the normal diagram of its colouring is one path through the faces between
boundary sides, with a cusp pair of the arc, and it gives the crossing numbers. -/
theorem exists_crossesAlong_of_arc (h : B.HasNormalColour T D c) {i : Fin D.numCurves}
    (hone : ∀ i', i' = i) (hi : D.isArc i = true) :
    ∃ (γ : ℝ → S.carrier) (s : Fin T.numFaces × Fin 3) (H : List (Fin T.numFaces × Fin 3))
      (t : Fin T.numFaces × Fin 3),
      T.CrossesAlong γ c 0 s H 1 t ∧ (T.edge (T.side s.1 s.2)).IsBoundary ∧
      (T.edge (T.side t.1 t.2)).IsBoundary ∧ T.endCusps γ = T.arcCusps (D.curve i) ∧
      s(T.cuspMk T.freeSheets s.1 (s.2 + 1) 1,
        T.cuspMk T.freeSheets t.1 (t.2 + 1) (T.sidesWord H)) ∈ T.endCusps γ ∧
      ∀ l, (T.gluing.corner (fun e => ((T.side s.1 s.2 ::
        H.map (fun p => T.side p.1 p.2) ++ [T.side t.1 t.2]).count e : ℤ))) l = (c l : ℤ) := by
  obtain ⟨hD, hh, Hh, α, hiso, -, hc⟩ := h
  obtain ⟨hloops, harc, -⟩ :=
    shadows_iff_of_isIsotopic (T := T) hiso (T.arcCusps (D.curve i)) 0
  have hcard : Fintype.card (ArcIndex hD.flatLink) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨i, hi⟩, fun x => Subtype.ext (hone x.1)⟩
  have hempty : Fintype.card (LoopIndex hD.flatLink) = 0 := Fintype.card_eq_zero_iff.2
    ⟨fun x => Bool.false_ne_true (x.2.symm.trans ((congrArg D.isArc (hone x.1)).trans hi))⟩
  have hl0 : α.numLoops = 0 := hloops.symm.trans hempty
  have ha1 : α.numArcs = 1 := (numArcs_eq hiso).symm.trans hcard
  let j : Fin α.numArcs := ⟨0, by omega⟩
  have hj : ∀ j', j' = j := fun j' => Fin.ext (by have := j'.2; simp only [j]; omega)
  set γ := α.arcShadow j
  have hγZ : T.endCusps γ = T.arcCusps (D.curve i) := by
    refine harc.1 (fun j' => ?_) j
    rw [← B.endCusps_slideCurve (T := T) hi]
    refine endCusps_congr fun u _ => ?_
    show B.slideCurve D (arcOf hD.flatLink j') u = _
    rw [hone (arcOf hD.flatLink j')]
  obtain ⟨s, H, t, hcr⟩ := hc.exists_crossesAlong j
  obtain ⟨h0, h1⟩ := hcr.ends_mem
  have hbd : ∀ {p : Fin T.numFaces × Fin 3} (b : Bool),
      γ (endTime b) ∈ (T.edge (T.side p.1 p.2)).inner → (T.edge (T.side p.1 p.2)).IsBoundary :=
    fun {p} b hp => (T.edge _).isInterior_or_isBoundary.resolve_left fun hint =>
      (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hint hp)
        ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (α.isTangleBand.end_boundary j b))
  have hs := hbd false h0
  have ht := hbd true h1
  refine ⟨γ, s, H, t, hcr, hs, ht, hγZ,
    hcr.mem_endCusps (α.continuousOn_arcShadow j) (fun u _ => (α.arc j u).proj.1.2) hs ht,
    fun l => ?_⟩
  rw [hc.eq_corner l]
  congr 2
  funext e
  congr 1
  rw [← hcr.ncard_times e]
  have hinj : InjOn γ (Icc 0 1) := fun u hu v hv e' =>
    (hc.isEmbeddedDiagram.2.2.2.2 j j u hu v hv (Subtype.ext e')).2
  rw [← (hinj.mono fun u hu => hu.1 :
    InjOn γ {u | u ∈ Icc (0 : ℝ) 1 ∧ γ u ∈ (T.edge e).inner}).ncard_image]
  refine congrArg Set.ncard (Subset.antisymm ?_ ?_)
  · rintro _ ⟨u, ⟨hu, hue⟩, rfl⟩
    exact ⟨α.arcShadow_mem j hu, hue⟩
  · rintro _ ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, hwe⟩
    rcases hw with hw | hw <;> obtain ⟨l, hw⟩ := mem_iUnion.1 hw
    · exact absurd (hl0 ▸ l).2 (Nat.not_lt_zero _)
    · obtain ⟨u, hu, rfl⟩ := hw
      obtain rfl := hj l
      exact ⟨u, ⟨hu, hwe⟩, rfl⟩

/-- **A coloured loop**: its growth gives the crossing numbers of its colouring. -/
theorem exists_hasLoopGrowth_of_loop (h : B.HasNormalColour T D c) {i : Fin D.numCurves}
    (hone : ∀ i', i' = i) (hi : D.isArc i = false) :
    ∃ k : Fin T.numEdges → ℕ, T.HasLoopGrowth (D.curve i) k ∧
      ∀ l, T.gluing.corner (fun e => (k e : ℤ)) l = (c l : ℤ) := by
  obtain ⟨hD, hh, Hh, α, hiso, -, hc⟩ := h
  obtain ⟨hloops, -, hgrow⟩ :=
    shadows_iff_of_isIsotopic (T := T) hiso ∅ (fun e => T.crossingCount α.toTangle e)
  have hcard : Fintype.card (LoopIndex hD.flatLink) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨i, hi⟩, fun x => Subtype.ext (hone x.1)⟩
  have hl1 : α.numLoops = 1 := hloops.symm.trans hcard
  have hempty : Fintype.card (ArcIndex hD.flatLink) = 0 := Fintype.card_eq_zero_iff.2
    ⟨fun x => Bool.false_ne_true (hi.symm.trans ((congrArg D.isArc (hone x.1)).symm.trans x.2))⟩
  have ha0 : α.numArcs = 0 := (numArcs_eq hiso).symm.trans hempty
  let l₀ : Fin α.numLoops := ⟨0, by omega⟩
  have hl : ∀ l, l = l₀ := fun l => Fin.ext (by have := l.2; simp only [l₀]; omega)
  set γ := α.loopShadow l₀
  have hshadow : α.surfaceShadow = range γ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rcases hw with hw | hw <;> obtain ⟨l, hw⟩ := mem_iUnion.1 hw
      · obtain ⟨u, rfl⟩ := hw
        obtain rfl := hl l
        exact ⟨u, rfl⟩
      · exact absurd (ha0 ▸ l).2 (Nat.not_lt_zero _)
    · rintro _ ⟨u, rfl⟩
      exact ⟨_, ⟨α.loop l₀ u, .inl (mem_iUnion.2 ⟨l₀, u, rfl⟩), rfl⟩, rfl⟩
  choose N u hu hd hcov _hcount using hc.exists_faceArcs
  have hnl : T.IsNormalLoop γ :=
    { continuous := continuous_subtype_val.comp (continuous_fst.comp
        ((FiberBundle.continuous_proj _ _).comp
          (α.isTangleBand.loops.smooth l₀).continuous))
      periodic := fun t => congrArg (fun z : FramedPoint S.punctured => (z.proj.1 : S.carrier))
        (α.isTangleBand.loops.periodic l₀ t)
      injective := fun s t e =>
        (hc.isEmbeddedDiagram.2.2.1 l₀ l₀ s t (Subtype.ext e)).2
      notMem_marked := fun t => (α.loop l₀ t).proj.1.2
      exists_faceArcs := fun f => ⟨_, u f, hu f, hd f, hshadow ▸ hcov f⟩ }
  refine ⟨fun e => T.crossingCount α.toTangle e, ?_, fun l => (hc.eq_corner l).symm⟩
  have hgrowα : ∀ l, T.HasLoopGrowth (α.loopShadow l) fun e => T.crossingCount α.toTangle e :=
    fun l => by
      rw [hl l]
      have := hnl.hasLoopGrowth
      rw [← hshadow] at this
      exact this
  have hslide := hgrow.2 hgrowα ((Fintype.equivFin (LoopIndex hD.flatLink)) ⟨i, hi⟩)
  refine (hasLoopGrowth_slideCurve_iff (B := B) hi _).1 ?_
  convert hslide using 1
  funext t
  show _ = B.slideCurve D (loopOf hD.flatLink _) t
  rw [hone (loopOf hD.flatLink _)]

end HasNormalColour

end MarkedSurface.ShiftBoxes

end Canon

end
