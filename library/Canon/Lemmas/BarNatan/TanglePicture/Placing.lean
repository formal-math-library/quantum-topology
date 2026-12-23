/-
Placing tangle diagrams into the holes of a planar arc diagram is placing their pictures.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Collared
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Substitution
import Canon.Lemmas.BarNatan.TanglePicture.IsotopyClasses

/-!
# Tangle diagrams in the holes of a planar arc diagram

A planar arc diagram acts on tangle diagrams: they are placed into its holes and joined by its arcs.
In the plane this is done with pictures, `BarNatan.ArcPicture.IsFilling`.  The relation
`BarNatan.PlanarArcCode.IsPlacement` between records says the same.

## Main definitions

* `BarNatan.ArcPicture.IsFilling`: a tangle diagram is the result of placing tangle diagrams into
  the holes of a picture.

## Main results

* `BarNatan.ArcPicture.IsFilling.exists_isIsotopic`: the result is unique up to planar isotopy.
* `BarNatan.PlanarArcCode.exists_isPlacement_iso_iff`: a record is, up to its numbering, the result
  of placing records of tangle diagrams into the holes of a planar arc diagram exactly when the
  pictures are placed so.
-/

open Set Metric Filter Topology
open scoped Real

noncomputable section

namespace BarNatan

/-- Points of sets that are placed into the holes. -/
theorem HoledDisc.coord_mem_iUnion_iff {ι : Type} (H : HoledDisc ι) {A : ι → Set ℂ}
    (hA : ∀ i, A i ⊆ closedBall 0 1) {i : ι} {w : ℂ} (hw : ‖w‖ ≤ 1) :
    H.coord i w ∈ ⋃ i, H.coord i '' A i ↔ w ∈ A i := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, mem_image_of_mem _ h⟩⟩
  obtain ⟨j, w', hw', e⟩ := mem_iUnion.1 h
  obtain rfl : j = i := by
    by_contra hij
    exact disjoint_left.1 (H.pairwise_disjoint hij) ((H.coord_mem_closedBall j).2
      (mem_closedBall_zero_iff.1 (hA j hw'))) (e ▸ (H.coord_mem_closedBall i).2 hw)
  rwa [← H.injective_coord _ e]

variable {ι : Type} {ks : ι → ℕ} {k : ℕ}

/-- The tangle diagram `F` is the result of placing the tangle diagrams `Q i` into the holes of the
picture `P` of a planar arc diagram: every `Q i` is made smaller and turned so that its disc fills
the hole `i`, base point on base point and ends on marked points. -/
structure ArcPicture.IsFilling (P : ArcPicture ι ks k) (Q : ∀ i, TanglePicture (ks i))
    (F : TanglePicture k) : Prop where
  start_none : P.start none = 1
  mem_arcs_iff : ∀ i w, ‖w‖ = 1 → (P.coord i w ∈ ⋃₀ P.arcs ↔ w ∈ (Q i).curve)
  curve_eq : F.curve = ⋃₀ P.arcs ∪ ⋃ i, P.coord i '' (Q i).curve
  crossings_eq : F.crossings = ⋃ i, P.coord i '' (Q i).crossings
  eventually_overpasses_iff : ∀ i, ∀ p ∈ (Q i).crossings, ∀ᶠ w in 𝓝 p,
    P.coord i w ∈ F.overpasses ↔ w ∈ (Q i).overpasses

variable {P P' : ArcPicture ι ks k} {Q Q' : ∀ i, TanglePicture (ks i)} {F F' : TanglePicture k}

/-- **Isotopic diagrams in the holes of pictures with one record** make up isotopic diagrams. -/
theorem ArcPicture.IsFilling.exists_isIsotopic [Fintype ι] [DecidableEq ι]
    {c : PlanarArcCode ι ks k} {L L' : Fin c.toArcDiagram.loops → Set ℂ}
    {R R' : Fin c.regions → Set ℂ}
    (hP : P.IsNumbering c L R) (hP' : P'.IsNumbering c L' R') (h : P.IsFilling Q F)
    (h' : P'.IsFilling Q' F') {ψ : ι → ℂ ≃ₜ ℂ} (hψ : ∀ i, (Q i).IsIsotopic (Q' i) (ψ i)) :
    ∃ f, P.IsIsotopy P' f ∧ F.IsIsotopic F' f ∧
      (∀ i w, ‖w‖ ≤ 1 → f (P.coord i w) = P'.coord i (ψ i w)) ∧ ∀ l, f '' L l = L' l := by
  obtain ⟨f, hf, hfc, hfL⟩ := hP.exists_isIsotopy_coord_eq hP' h.start_none h'.start_none
    (fun i => (hψ i).1) (fun i => (hψ i).2.1) (fun i => (hψ i).2.2.1) fun i p => by
      obtain ⟨hi, hiB, hi1, hiC, -⟩ := hψ i
      obtain ⟨g, hg0, hg, hgψ⟩ := exists_orderIso_of_isotopicB hi hiB hi1
      have hgI θ : g θ ∈ Ioo 0 (2 * π) ↔ θ ∈ Ioo 0 (2 * π) := by
        have := hg 0
        rw [zero_add, hg0, zero_add] at this
        refine and_congr ?_ ?_
        · conv_lhs => rw [← hg0, g.lt_iff_lt]
        · conv_lhs => rw [← this, g.lt_iff_lt]
      have hang {P : ArcPicture ι ks k} {Q : ∀ i, TanglePicture (ks i)} {F}
          (h : P.IsFilling Q F) : range (fun p => P.angle (endOn (some i) p)) =
            {θ ∈ Ioo 0 (2 * π) | (Circle.exp θ : ℂ) ∈ (Q i).curve} := by
        simp only [P.range_angle, P.point_eq_coord, h.mem_arcs_iff i _ (Circle.norm_coe _)]
      refine (hgψ _).trans (congrArg (fun θ => (Circle.exp θ : ℂ)) (congrFun
        (((g.strictMono.comp (P.strictMono_angle_endOn (some i))).range_inj
          (P'.strictMono_angle_endOn (some i))).1 ?_) p))
      rw [range_comp, hang h, hang h']
      ext θ
      obtain ⟨θ, rfl⟩ := g.surjective θ
      rw [g.injective.mem_set_image, mem_ofPred_eq, mem_ofPred_eq, hgI, ← hgψ, ← hiC,
        (ψ i).injective.mem_set_image]
  have himage (A : ∀ i, Set ℂ) (hA : ∀ i, A i ⊆ closedBall 0 1) :
      f '' ⋃ i, P.coord i '' A i = ⋃ i, P'.coord i '' (ψ i '' A i) := by
    rw [image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [image_image, image_image]
    exact image_congr fun w hw => hfc i w (mem_closedBall_zero_iff.1 (hA i hw))
  refine ⟨f, hf, ⟨hf.1, hf.2.1, ?_, ?_, ?_, ?_⟩, hfc, hfL⟩
  · simpa [HoledDisc.point, h.start_none, h'.start_none] using hf.2.2.2.1 none
  · rw [h.curve_eq, h'.curve_eq, image_union, image_sUnion, hf.2.2.2.2,
      himage _ fun i => (Q i).curve_subset]
    exact congrArg _ (iUnion_congr fun i => congrArg _ (hψ i).2.2.2.1)
  · rw [h.crossings_eq, h'.crossings_eq,
      himage _ fun i => (Q i).crossings_subset.trans ball_subset_closedBall]
    exact iUnion_congr fun i => congrArg _ (hψ i).2.2.2.2.1
  · rw [h.crossings_eq]
    intro p hp
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hp
    rw [← P.coordHomeo_apply, ← (P.coordHomeo i).map_nhds_eq, eventually_map]
    filter_upwards [h.eventually_overpasses_iff i q hq, (hψ i).2.2.2.2.2 q hq,
      (ψ i).continuous.continuousAt.eventually (h'.eventually_overpasses_iff i _
        ((hψ i).2.2.2.2.1 ▸ mem_image_of_mem _ hq)),
      isOpen_ball.mem_nhds ((Q i).crossings_subset hq)] with w h1 h2 h3 h4
    rw [P.coordHomeo_apply, hfc i w (mem_ball_zero_iff.1 h4).le, h3, h2, h1]

theorem HoledDisc.inHole_eq_coord {ι κ : Type} (H : HoledDisc ι) (i : ι) {G : HoledDisc κ}
    (hG : G.start none = 1) (z : ℂ) : H.inHole i G z = H.coord i z := by
  rw [inHole, coord, hG, div_one, mul_assoc]

variable {d : ℕ} {ks : Fin d → ℕ} {D : PlanarArcCode (Fin d) ks k}

/-- Drawings that are placed into the holes of a collared picture are placed there as tangle
diagrams. -/
theorem ArcPicture.IsPlacing.isFilling {P : ArcPicture (Fin d) ks k} (hP : P.IsCollared)
    {T : ∀ i, TangleDiagram (ks i)} {Q : ∀ i, (T i).Drawing}
    {f : PlanarArcCode (Fin (∑ i, (T i).numCrossings)) (fun _ => 4) k}
    {S : (TangleDiagram.ofOutside f fun c => (T (finSigmaFinEquiv.symm c).1).oddOver
      (finSigmaFinEquiv.symm c).2).Drawing}
    (hR : P.IsPlacing (fun i => (Q i).toArcPicture) finSigmaFinEquiv S.toArcPicture) :
    P.IsFilling (fun i => (Q i).picture) S.picture := by
  have hS (i : Fin d) (j : (T i).Crossing) (w : ℂ) :
      S.coord (finSigmaFinEquiv ⟨i, j⟩) w = P.coord i ((Q i).coord j w) := by
    have := hR.coord_eq (finSigmaFinEquiv ⟨i, j⟩) w
    rw [Equiv.symm_apply_apply, P.inHole_eq_coord i (Q i).isCollared.start_none] at this
    exact this
  have hU (A : Fin (∑ i, (T i).numCrossings) → Set ℂ) :
      ⋃ c, A c = ⋃ i, ⋃ j, A (finSigmaFinEquiv ⟨i, j⟩) := by
    rw [← finSigmaFinEquiv.surjective.iUnion_comp, iUnion_sigma]
  have hstrand (i : Fin d) (j : (T i).Crossing) (b : Bool) :
      S.strand (finSigmaFinEquiv ⟨i, j⟩) b = P.coord i '' (Q i).strand j b :=
    (image_congr fun w _ => hS i j w).trans (image_comp (P.coord i) _ _)
  refine ⟨hP.start_none, fun i w hw => ?_, ?_, ?_, fun i p hp => ?_⟩
  · obtain ⟨ε, hε, -, h2⟩ := hP.exists_collar
    obtain ⟨δ, hδ⟩ := (Q i).exists_hasCollar
    exact (h2 i w hw.ge (by linarith)).trans ((TangleDiagram.Drawing.mem_curve_iff_of_le hδ
      (by linarith [hδ.pos])).trans (and_iff_right hw.le)).symm
  · have h2 : ⋃ c, ⋃ b, S.strand c b = ⋃ i, P.coord i '' ⋃ j, ⋃ b, (Q i).strand j b :=
      (hU fun c => ⋃ b, S.strand c b).trans (by simp only [hstrand, image_iUnion])
    have h3 (i) : P.inHole i (Q i).toHoledDisc '' ⋃₀ (Q i).arcs = P.coord i '' ⋃₀ (Q i).arcs :=
      image_congr fun z _ => P.inHole_eq_coord i (Q i).isCollared.start_none z
    change ⋃₀ S.arcs ∪ ⋃ c, ⋃ b, S.strand c b =
      ⋃₀ P.arcs ∪ ⋃ i, P.coord i '' (⋃₀ (Q i).arcs ∪ ⋃ j, ⋃ b, (Q i).strand j b)
    rw [hR.sUnion_arcs, h2, union_assoc, ← iUnion_union_distrib]
    simp only [image_union, h3]
  · have h2 (i j) : S.centre (finSigmaFinEquiv ⟨i, j⟩) = P.coord i ((Q i).centre j) := by
      simpa [HoledDisc.coord] using hS i j 0
    change range S.centre = ⋃ i, P.coord i '' range (Q i).centre
    rw [← iUnion_singleton_eq_range]
    refine (hU fun c => {S.centre c}).trans ?_
    simp only [h2, ← range_comp, iUnion_singleton_eq_range, Function.comp_def]
  · have h2 : S.picture.overpasses = ⋃ i, P.coord i '' (Q i).picture.overpasses := by
      refine (hU fun c => S.strand c _).trans (iUnion_congr fun i => ?_)
      refine (iUnion_congr fun j => (hstrand i j _).trans ?_).trans (image_iUnion ..).symm
      let x : Σ i, Fin (T i).numCrossings := ⟨i, j⟩
      exact congrArg (fun b => P.coord i '' (Q i).strand j b) (congrArg
        (fun x : Σ i, Fin (T i).numCrossings => (T x.1).oddOver x.2)
        (finSigmaFinEquiv.symm_apply_apply x))
    filter_upwards [isOpen_ball.mem_nhds ((Q i).picture.crossings_subset hp)] with w hw
    rw [h2]
    refine P.coord_mem_iUnion_iff (fun i => ?_) (mem_ball_zero_iff.1 hw).le
    refine (iUnion_subset fun j => ?_).trans (Q i).picture.curve_subset
    exact fun z hz => .inr (mem_iUnion₂.2 ⟨j, _, hz⟩)

/-- The result of placing records into the holes of a record is drawn by placing drawings. -/
theorem PlanarArcCode.IsSubst.exists_isPlacing {T : ∀ i, TangleDiagram (ks i)}
    {f : PlanarArcCode (Fin (∑ i, (T i).numCrossings)) (fun _ => 4) k}
    (hf : D.IsSubst (fun i => (T i).outside) finSigmaFinEquiv f) :
    ∃ (P : ArcPicture (Fin d) ks k) (Q : ∀ i, (T i).Drawing)
      (S : (TangleDiagram.ofOutside f fun c => (T (finSigmaFinEquiv.symm c).1).oddOver
        (finSigmaFinEquiv.symm c).2).Drawing), P.IsCollared ∧ P.IsRecord D ∧
        P.IsPlacing (fun i => (Q i).toArcPicture) finSigmaFinEquiv S.toArcPicture := by
  obtain ⟨P⟩ := PlanarArcDiagram.nonempty_drawing (.mk D)
  let Q i : (T i).Drawing := (PlanarArcDiagram.nonempty_drawing (.mk (T i).outside)).some
  have hP : P.IsRecord D := by
    obtain ⟨c, hc, h⟩ := P.exists_isRecord
    exact h.of_iso (PlanarArcDiagram.mk_eq_mk_iff.1 hc)
  obtain ⟨R, hR⟩ := ArcPicture.exists_isPlacing_of_angle_eq finSigmaFinEquiv fun i p =>
    ((Q i).isCollared.angle_eq none p).trans (P.isCollared.angle_eq (some i) p).symm
  obtain ⟨r, hr⟩ := R.exists_isRecord
  have h := PlanarArcDiagram.isSubst_mk_iff_exists_isPlacing.2
    ⟨P.toArcPicture, fun i => (Q i).toArcPicture, R, hR, hP, fun i => (Q i).isRecord, hr⟩
  exact ⟨P.toArcPicture, Q, ⟨R, hR.isCollared P.isCollared fun i => (Q i).isCollared, f, rfl,
    hr.of_iso (PlanarArcDiagram.mk_eq_mk_iff.1 (h.unique (PlanarArcDiagram.isSubst_mk_iff.2 hf)))⟩,
    P.isCollared, hP, hR⟩

/-- **Placing tangle diagrams into the holes of a planar arc diagram is placing their pictures into
the holes of its picture.** -/
theorem PlanarArcCode.exists_isPlacement_iso_iff {T : ∀ i, TangleDiagram (ks i)}
    {U : TangleDiagram k} : (∃ U', D.IsPlacement T U' ∧ U'.Iso U) ↔
      ∃ (P : ArcPicture (Fin d) ks k) (Q : ∀ i, TanglePicture (ks i)) (F : TanglePicture k),
        P.IsFilling Q F ∧ P.IsRecord D ∧ (∀ i, ∃ R : (T i).Drawing, R.picture.Isotopic (Q i)) ∧
          ∃ R : U.Drawing, R.picture.Isotopic F := by
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, hU⟩
    obtain ⟨P, Q, R, hPC, hD, hR⟩ := hf.exists_isPlacing
    obtain ⟨S⟩ := PlanarArcDiagram.nonempty_drawing (.mk U.outside)
    exact ⟨P, _, _, hR.isFilling hPC, hD, fun i => ⟨Q i, .refl _⟩, S, (R.isotopic_of_iso S hU).symm⟩
  · rintro ⟨P, Q, F, h, ⟨L, R', hD⟩, hT, R, hR⟩
    obtain ⟨_, f, hf, rfl⟩ := D.exists_isPlacement T
    obtain ⟨P₀, Q₀, R₀, hPC, ⟨L₀, R₀', hD₀⟩, hR₀⟩ := hf.exists_isPlacing
    choose ψ hψ using fun i => let ⟨A, hA⟩ := hT i; ((Q₀ i).isotopic_of_iso A (.refl _)).trans hA
    obtain ⟨f', -, hf', -⟩ := ArcPicture.IsFilling.exists_isIsotopic hD₀ hD (hR₀.isFilling hPC) h hψ
    exact ⟨_, ⟨f, hf, rfl⟩, R₀.iso_of_isotopic R (.trans ⟨f', hf'⟩ hR.symm)⟩

end BarNatan
