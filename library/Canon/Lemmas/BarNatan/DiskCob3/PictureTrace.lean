/-
Homeomorphisms of the disc that are placed into the holes of a picture.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Picture
import Canon.Lemmas.BarNatan.DiskCob3.PlaneMap

/-!
# Homeomorphisms in the holes of a picture

A homeomorphism of the disc that moves only points of a smaller disc can be placed into a hole of a
picture.  The operation of the picture carries the isomorphisms that such homeomorphisms give to the
isomorphism that the homeomorphism of the whole disc gives.

## Main definitions

* `BarNatan.ArcPicture.fill P g`: the homeomorphism of the plane that is `g i` in the hole `i`.

## Main results

* `BarNatan.ArcPicture.placeMap_move`: placing moved cobordisms is moving the placed ones.
* `BarNatan.ArcPicture.placeMap_trace`: the same for the isomorphisms `BarNatan.DiskCob3.traceIso`.
-/

open Set Metric Topology CategoryTheory

noncomputable section

namespace BarNatan

/-- Finitely many homeomorphisms that move points of disjoint sets only, put together. -/
theorem exists_homeomorph_of_pairwise_disjoint {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {U : ι → Set X} (hU : Pairwise fun i j => Disjoint (U i) (U j)) {e : ι → X ≃ₜ X}
    (he : ∀ i, ∀ x ∉ U i, e i x = x) :
    ∃ h : X ≃ₜ X, (∀ i, ∀ x ∈ U i, h x = e i x) ∧ ∀ x, (∀ i, x ∉ U i) → h x = x := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ h : X ≃ₜ X, (∀ i ∈ s, ∀ x ∈ U i, h x = e i x) ∧
      ∀ x, (∀ i ∈ s, x ∉ U i) → h x = x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl X, by simp, fun _ _ => rfl⟩
    | insert a s ha ih =>
      obtain ⟨h, h1, h2⟩ := ih
      refine ⟨(e a).trans h, fun i hi x hx => ?_, fun x hx => ?_⟩
      · rw [Homeomorph.trans_apply]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · refine h2 _ fun j hj hj' => ?_
          have : e i x ∈ U i := Homeomorph.apply_mem_of_forall_notMem (e i) (he i) hx
          exact disjoint_left.1 (hU (ne_of_mem_of_not_mem hj ha)) hj' this
        · have hia : i ≠ a := ne_of_mem_of_not_mem hi ha
          rw [he a x fun hx' => disjoint_left.1 (hU hia) hx hx', h1 i hi x hx]
      · rw [Homeomorph.trans_apply, he a x (hx a (Finset.mem_insert_self a s)),
          h2 x fun i hi => hx i (Finset.mem_insert_of_mem hi)]
  obtain ⟨h, h1, h2⟩ := key Finset.univ
  exact ⟨h, fun i => h1 i (Finset.mem_univ i), fun x hx => h2 x fun i _ => hx i⟩

namespace ArcPicture

variable {ι : Type} [Finite ι] {ks : ι → ℕ} {k : ℕ} (P : ArcPicture ι ks k)

/-- Homeomorphisms of `ℂ × ℝ` that fix the points off the open unit disc, placed into the holes. -/
theorem exists_fill {T : Type*} [TopologicalSpace T] (e : ι → (ℂ × T) ≃ₜ (ℂ × T))
    (he : ∀ i z t, 1 ≤ ‖z‖ → e i (z, t) = (z, t)) :
    ∃ h : (ℂ × T) ≃ₜ (ℂ × T),
      (∀ i w t, ‖w‖ ≤ 1 → h (P.coord i w, t) = Prod.map (P.coord i) id (e i (w, t))) ∧
      ∀ z t, (∀ i, z ∉ ball (P.centre i) (P.radius i)) → h (z, t) = (z, t) := by
  let c : ι → (ℂ × T) ≃ₜ (ℂ × T) := fun i => (P.coordHomeomorph i).prodCongr (Homeomorph.refl T)
  have hc : ∀ i z, (c i).symm z ∉ {p : ℂ × T | ‖p.1‖ < 1} ↔
      z.1 ∉ ball (P.centre i) (P.radius i) := fun i z => by
    obtain ⟨⟨w, t⟩, rfl⟩ := (c i).surjective z
    rw [(c i).symm_apply_apply]
    exact (coord_mem_ball (P := P)).symm.not
  obtain ⟨h, h1, h2⟩ := exists_homeomorph_of_pairwise_disjoint
    (U := fun i => ball (P.centre i) (P.radius i) ×ˢ (univ : Set T))
    (fun i j hij => disjoint_left.2 fun z hz hz' => disjoint_left.1 (P.pairwise_disjoint hij)
      (ball_subset_closedBall hz.1) (ball_subset_closedBall hz'.1))
    (e := fun i => ((c i).symm.trans (e i)).trans (c i)) fun i z hz => by
      have hz' := (hc i z).2 fun h => hz ⟨h, mem_univ _⟩
      have : e i ((c i).symm z) = (c i).symm z := he i _ _ (not_lt.1 hz')
      rw [Homeomorph.trans_apply, Homeomorph.trans_apply, this, (c i).apply_symm_apply]
  refine ⟨h, fun i w t hw => ?_, fun z t hz => h2 _ fun i hi => hz i hi.1⟩
  rcases hw.lt_or_eq with hw | hw
  · rw [h1 i _ ⟨coord_mem_ball.2 hw, mem_univ _⟩]
    exact congrArg (fun p => c i (e i p)) ((c i).symm_apply_apply (w, t))
  · rw [he i w t hw.ge]
    refine h2 _ fun j hj => ?_
    by_cases hij : i = j
    · subst hij
      exact (coord_mem_ball.1 hj.1).ne hw
    · exact coord_notMem_closedBall hij hw.le (ball_subset_closedBall hj.1)

variable {P} {g g' : ι → ℂ ≃ₜ ℂ}

omit [Finite ι] in
/-- A point of the disc lies in a hole or off all open holes. -/
theorem cases_hole (P : ArcPicture ι ks k) (z : ℂ) :
    (∃ i w, ‖w‖ < 1 ∧ P.coord i w = z) ∨ ∀ i, z ∉ ball (P.centre i) (P.radius i) := by
  refine or_iff_not_imp_right.2 fun h => ?_
  push Not at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨w, rfl⟩ := (P.coordHomeomorph i).surjective z
  exact ⟨i, w, coord_mem_ball.1 hi, rfl⟩

theorem exists_fill_plane (P : ArcPicture ι ks k) (hg : ∀ i, DiskCob3.IsInner (g i)) :
    ∃ h : ℂ ≃ₜ ℂ, (∀ i w, ‖w‖ ≤ 1 → h (P.coord i w) = P.coord i (g i w)) ∧
      ∀ z, (∀ i, z ∉ ball (P.centre i) (P.radius i)) → h z = z := by
  obtain ⟨h, h1, h2⟩ := P.exists_fill (T := Unit)
    (fun i => (g i).prodCongr (Homeomorph.refl Unit)) fun i z t hz => by
      obtain ⟨r, hr, h⟩ := hg i
      exact Prod.ext (h z (hr.trans_le hz)) rfl
  refine ⟨((Homeomorph.prodPUnit ℂ).symm.trans h).trans (Homeomorph.prodPUnit ℂ),
    fun i w hw => ?_, fun z hz => ?_⟩
  · exact congrArg Prod.fst (h1 i w () hw)
  · exact congrArg Prod.fst (h2 z () hz)

/-- The homeomorphism of the plane that is `g i` in the hole `i` of the picture and fixes the points
off the holes. -/
def fill (P : ArcPicture ι ks k) (hg : ∀ i, DiskCob3.IsInner (g i)) : ℂ ≃ₜ ℂ :=
  (P.exists_fill_plane hg).choose

theorem fill_coord (hg : ∀ i, DiskCob3.IsInner (g i)) (i : ι) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    P.fill hg (P.coord i w) = P.coord i (g i w) :=
  (P.exists_fill_plane hg).choose_spec.1 i w hw

theorem fill_of_notMem (hg : ∀ i, DiskCob3.IsInner (g i)) {z : ℂ}
    (hz : ∀ i, z ∉ ball (P.centre i) (P.radius i)) : P.fill hg z = z :=
  (P.exists_fill_plane hg).choose_spec.2 z hz

theorem fill_refl : P.fill (fun _ : ι => DiskCob3.IsInner.refl) = Homeomorph.refl ℂ := by
  ext z
  rcases P.cases_hole z with ⟨i, w, hw, rfl⟩ | hz
  · exact fill_coord _ i hw.le
  · exact fill_of_notMem _ hz

theorem exists_hole_radius (P : ArcPicture ι ks k) :
    ∃ r < 1, ∀ z : ℂ, r < ‖z‖ → ∀ i, z ∉ ball (P.centre i) (P.radius i) := by
  obtain ⟨r, hr, hr'⟩ := exists_lt_subset_ball (P.isClosed_iUnion_closedBall univ)
    (x := (0 : ℂ)) (r := 1) (iUnion₂_subset fun i _ => P.closedBall_subset i)
  refine ⟨r, hr, fun z hz i hi => ?_⟩
  have := mem_ball_zero_iff.1 (hr' (mem_iUnion₂.2 ⟨i, trivial, ball_subset_closedBall hi⟩))
  linarith

theorem isInner_fill (hg : ∀ i, DiskCob3.IsInner (g i)) : DiskCob3.IsInner (P.fill hg) := by
  obtain ⟨r, hr, h⟩ := P.exists_hole_radius
  exact ⟨r, hr, fun z hz => fill_of_notMem hg (h z hz)⟩

/-- Tracks placed into the cylinders over the holes. -/
theorem exists_isTrack_fill {G : ι → (ℂ × ℝ) ≃ₜ (ℂ × ℝ)} (hg : ∀ i, DiskCob3.IsInner (g i))
    (hg' : ∀ i, DiskCob3.IsInner (g' i)) (hG : ∀ i, DiskCob3.IsTrack (g i) (g' i) (G i)) :
    ∃ H, DiskCob3.IsTrack (P.fill hg) (P.fill hg') H ∧
      (∀ i w t, ‖w‖ ≤ 1 → H (P.coord i w, t) = Prod.map (P.coord i) id (G i (w, t))) ∧
      ∀ z t, (∀ i, z ∉ ball (P.centre i) (P.radius i)) → H (z, t) = (z, t) := by
  obtain ⟨H, h1, h2⟩ := P.exists_fill G fun i z t hz => by
    obtain ⟨r, hr, h⟩ := (hG i).wall
    exact h z t (hr.trans_le hz)
  refine ⟨H, ⟨?_, ?_, ?_⟩, h1, h2⟩
  · choose ε hε h using fun i => (hG i).top
    obtain ⟨δ, hδ, hδε⟩ := exists_pos_forall_le hε
    refine ⟨δ, hδ, fun z t ht => ?_⟩
    rcases P.cases_hole z with ⟨i, w, hw, rfl⟩ | hz
    · rw [h1 i w t hw.le, h i w t (by linarith [hδε i]), fill_coord _ i hw.le]
      rfl
    · rw [h2 z t hz, fill_of_notMem _ hz]
  · choose ε hε h using fun i => (hG i).bottom
    obtain ⟨δ, hδ, hδε⟩ := exists_pos_forall_le hε
    refine ⟨δ, hδ, fun z t ht => ?_⟩
    rcases P.cases_hole z with ⟨i, w, hw, rfl⟩ | hz
    · rw [h1 i w t hw.le, h i w t (by linarith [hδε i]), fill_coord _ i hw.le]
      rfl
    · rw [h2 z t hz, fill_of_notMem _ hz]
  · obtain ⟨r, hr, h⟩ := P.exists_hole_radius
    exact ⟨r, hr, fun z t hz => h2 z t (h z hz)⟩

/-! ### The operation of the picture -/

variable {S S' T T' : ∀ i, DiskCob3 (circlePoints (ks i))}

theorem image_fill_actCurve (hg : ∀ i, DiskCob3.IsInner (g i)) {A : ι → Set ℂ}
    (hA : ∀ i, A i ⊆ closedBall 0 1) :
    P.fill hg '' P.actCurve A = P.actCurve fun i => g i '' A i := by
  rw [actCurve, actCurve, image_union, image_iUnion]
  congr 1
  · refine (image_congr fun z hz => ?_).trans (image_id _)
    exact fill_of_notMem hg fun i hi => (P.sUnion_arcs_subset hz).2 (mem_iUnion.2 ⟨i, hi⟩)
  · refine iUnion_congr fun i => ?_
    rw [image_image, image_image]
    exact image_congr fun w hw => fill_coord hg i (mem_closedBall_zero_iff.1 (hA i hw))

theorem carries_place (hP : P.IsCollared) (hS : ∀ i, DiskCob3.Carries (g i) (S i) (T i)) :
    DiskCob3.Carries (P.fill fun i => (hS i).isInner) (place hP S) (place hP T) :=
  ⟨isInner_fill _, (image_fill_actCurve _ fun i => (S i).subset_closedBall).trans
    (congrArg P.actCurve (funext fun i => (hS i).image_eq))⟩

/-- **Placing moved cobordisms is moving the placed ones.** -/
theorem placeMap_move (hP : P.IsCollared) (hS : ∀ i, DiskCob3.Carries (g i) (S i) (T i))
    (hS' : ∀ i, DiskCob3.Carries (g' i) (S' i) (T' i)) (f : ∀ i, S i ⟶ S' i) :
    placeMap hP (fun i => DiskCob3.move (hS i) (hS' i) (f i)) =
      DiskCob3.move (carries_place hP hS) (carries_place hP hS') (placeMap hP f) := by
  choose C hC hCf using fun i => DiskCob3.exists_eq_homMk (f i)
  obtain rfl : f = fun i => DiskCob3.homMk (C i) (hC i) := funext hCf
  choose G hG using fun i => DiskCob3.exists_isTrack (hS i).isInner (hS' i).isInner
  obtain ⟨H, hH, h1, h2⟩ := exists_isTrack_fill (P := P) (fun i => (hS i).isInner)
    (fun i => (hS' i).isInner) hG
  have e : (fun i => DiskCob3.move (hS i) (hS' i) (DiskCob3.homMk (C i) (hC i))) =
      fun i => DiskCob3.homMk (G i '' C i) ((hG i).isCobordism (hS i) (hS' i) (hC i)) :=
    funext fun i => (hG i).move_homMk (hS i) (hS' i) (hC i)
  rw [e, placeMap_homMk, placeMap_homMk, hH.move_homMk]
  refine homMk_congr ?_ _ _
  rw [actSurface, actSurface, image_union, image_iUnion]
  congr 1
  · refine ((image_congr fun p hp => ?_).trans (image_id _)).symm
    exact h2 p.1 p.2 fun i hi => (P.sUnion_arcs_subset hp.1).2 (mem_iUnion.2 ⟨i, hi⟩)
  · refine iUnion_congr fun i => ?_
    rw [image_image, image_image]
    exact image_congr fun p hp => (h1 i p.1 p.2
      (mem_closedBall_zero_iff.1 ((hC i).subset_solidCylinder hp).1)).symm

/-- **The operation of a picture carries traces to traces.** -/
theorem placeMap_trace (hP : P.IsCollared) (hS : ∀ i, DiskCob3.Carries (g i) (S i) (T i)) :
    placeMap hP (fun i => (DiskCob3.traceIso (hS i)).hom) =
      (DiskCob3.traceIso (carries_place hP hS)).hom := by
  have key : ∀ {h : ℂ ≃ₜ ℂ} (_ : h = Homeomorph.refl ℂ)
      (hh : DiskCob3.Carries h (place hP S) (place hP S)), DiskCob3.move hh (carries_place hP hS)
        (𝟙 (place hP S)) = (DiskCob3.traceIso (carries_place hP hS)).hom := by
    rintro _ rfl _
    rfl
  refine (placeMap_move hP (fun i => DiskCob3.Carries.refl (S i)) hS fun i => 𝟙 (S i)).trans ?_
  rw [← key fill_refl (carries_place hP fun i => DiskCob3.Carries.refl (S i))]
  exact congrArg _ ((act hP).map_id S)

end ArcPicture

end BarNatan
