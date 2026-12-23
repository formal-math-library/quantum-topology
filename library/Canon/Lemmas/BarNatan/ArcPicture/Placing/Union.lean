/-
Pictures that fit are placed into the holes of a picture.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Placing.PlacedArcs
import Canon.Lemmas.BarNatan.ArcPicture.Record

/-!
# Placing pictures

Pictures whose marked points fit can be placed into the holes of a picture.  The arcs of the result
are the curves made up of the arcs that are joined at the marked points of the holes, and the closed
arcs.

## Main definitions and results

* `BarNatan.HoledDisc.placed`: a disc with holes, with discs placed into its holes.
* `BarNatan.ArcPicture.exists_isPlacing_of_angle_eq`: pictures that fit are placed into the holes of
  a picture.
-/

open Set Metric Jordan
open scoped Real

noncomputable section

namespace BarNatan

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {κ : ι → Type} {ls : ∀ i, κ i → ℕ} {ι' : Type}

namespace HoledDisc

variable (H : HoledDisc ι) (G : ∀ i, HoledDisc (κ i)) (τ : (Σ i, κ i) ≃ ι')

theorem closedBall_inHole_subset (i : ι) (j : κ i) :
    closedBall (H.inHole i (G i) ((G i).centre j)) (H.radius i * (G i).radius j) ⊆
      closedBall (H.centre i) (H.radius i) := fun z hz => by
  obtain ⟨w, rfl⟩ := (H.isHomeomorph_inHole i (G i)).surjective z
  rw [inHole_mem_closedBall_iff] at hz
  exact (H.inHole_mem_closedBall i _).2 (ball_subset_closedBall ((G i).closedBall_subset j hz))

/-- The disc `H` with the discs `G i` placed into its holes. -/
def placed : HoledDisc ι' where
  centre c := H.inHole (τ.symm c).1 (G (τ.symm c).1) ((G (τ.symm c).1).centre (τ.symm c).2)
  radius c := H.radius (τ.symm c).1 * (G (τ.symm c).1).radius (τ.symm c).2
  radius_pos c := mul_pos (H.radius_pos _) ((G _).radius_pos _)
  closedBall_subset c := (H.closedBall_inHole_subset G _ _).trans (H.closedBall_subset _)
  pairwise_disjoint := by
    suffices h : Pairwise fun x y : Σ i, κ i =>
        Disjoint (closedBall (H.inHole x.1 (G x.1) ((G x.1).centre x.2))
          (H.radius x.1 * (G x.1).radius x.2))
          (closedBall (H.inHole y.1 (G y.1) ((G y.1).centre y.2))
            (H.radius y.1 * (G y.1).radius y.2)) from fun c c' hc => h (τ.symm.injective.ne hc)
    rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    by_cases hi : i = i'
    · subst hi
      refine disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨w, rfl⟩ := (H.isHomeomorph_inHole i (G i)).surjective z
      rw [inHole_mem_closedBall_iff] at hz hz'
      exact ((G i).pairwise_disjoint fun e => hne (congrArg (Sigma.mk i) e)).le_bot ⟨hz, hz'⟩
    · exact (H.pairwise_disjoint hi).mono (H.closedBall_inHole_subset G i j)
        (H.closedBall_inHole_subset G i' j')
  start c := c.elim (H.start none) fun c =>
    H.start (some (τ.symm c).1) / (G (τ.symm c).1).start none *
      (G (τ.symm c).1).start (some (τ.symm c).2)

theorem placed_point_some (c : ι') (θ : ℝ) : (H.placed G τ).point (some c) θ =
    H.inHole (τ.symm c).1 (G (τ.symm c).1) ((G (τ.symm c).1).point (some (τ.symm c).2) θ) := by
  simp only [point, placed, inHole, Option.elim_some, Circle.coe_mul]
  push_cast
  ring

theorem inner_subset_placed : H.inner ⊆ (H.placed G τ).inner := fun z hz => by
  refine ⟨hz.1, fun h => hz.2 ?_⟩
  obtain ⟨c, hc⟩ := mem_iUnion.1 h
  exact mem_iUnion.2 ⟨_, H.closedBall_inHole_subset G _ _ hc⟩

theorem inHole_mem_placed {i : ι} {z : ℂ} (hz : z ∈ closedBall 0 1)
    (hz' : z ∉ ⋃ j, closedBall ((G i).centre j) ((G i).radius j)) :
    H.inHole i (G i) z ∈ (H.placed G τ).inner := by
  have h₁ := (H.inHole_mem_closedBall i (G i)).2 hz
  refine ⟨H.closedBall_subset i h₁, fun h => hz' ?_⟩
  obtain ⟨c, hc⟩ := mem_iUnion.1 h
  suffices h : ∀ x : Σ i, κ i, H.inHole i (G i) z ∈ closedBall (H.inHole x.1 (G x.1)
      ((G x.1).centre x.2)) (H.radius x.1 * (G x.1).radius x.2) →
        z ∈ ⋃ j, closedBall ((G i).centre j) ((G i).radius j) from h _ hc
  rintro ⟨i', j⟩ h₂
  obtain rfl : i' = i := by
    by_contra hi
    exact (H.pairwise_disjoint hi).le_bot ⟨H.closedBall_inHole_subset G i' j h₂, h₁⟩
  exact mem_iUnion.2 ⟨j, (H.inHole_mem_closedBall_iff i' _).1 h₂⟩

end HoledDisc

namespace ArcPicture

open ArcDiagram

/-- The marked points of the result. -/
def placedEnd (τ : (Σ i, κ i) ≃ ι') (x : ArcEnd ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k) :
    SubstEnd ι ks k κ ls :=
  substIncl (reindexEndSymm (ks := fun y => ls y.1 y.2) τ x)

theorem exists_placedEnd (τ : (Σ i, κ i) ≃ ι') {z : SubstEnd ι ks k κ ls} (hz : substSeam z = z) :
    ∃ x, placedEnd τ x = z := by
  have key : ∀ x : ArcEnd (Σ i, κ i) (fun y => ls y.1 y.2) k,
      ∃ x' : ArcEnd ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k, placedEnd τ x' =
        (substIncl x : SubstEnd ι ks k κ ls) := fun x =>
    ⟨reindexEnd τ x, congrArg substIncl (reindexEndSymm_reindexEnd τ x)⟩
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩
  · exact key (Sum.inl q)
  · exact absurd hz Sum.inr_ne_inl
  · exact absurd hz Sum.inl_ne_inr
  · exact key (Sum.inr ⟨⟨i, j⟩, p⟩)

variable {D : ArcPicture ι ks k} {E : ∀ i, ArcPicture (κ i) (ls i) (ks i)} (τ : (Σ i, κ i) ≃ ι')
  (hθ : ∀ i p, (E i).angle (Sum.inl p) = D.angle (Sum.inr ⟨i, p⟩))

/-- The angles of the marked points of the result. -/
def placedAngle (D : ArcPicture ι ks k) (E : ∀ i, ArcPicture (κ i) (ls i) (ks i))
    (x : ArcEnd ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k) : ℝ :=
  Sum.elim (fun q => D.angle (Sum.inl q))
    (fun y => (E (τ.symm y.1).1).angle (Sum.inr ⟨(τ.symm y.1).2, y.2⟩)) x

theorem placed_point_angle (x : ArcEnd ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k) :
    (D.placed (fun i => (E i).toHoledDisc) τ).point (circle x) (placedAngle τ D E x) =
      seamMark D E (placedEnd τ x) := by
  rcases x with q | ⟨c, p⟩
  · rfl
  · exact D.placed_point_some _ τ c _

include hθ in
/-- A point of an arc is an inner point of the result or one of its marked points. -/
theorem mem_placed_inner_or {v : SubstEnd ι ks k κ ls} {z : ℂ} (hz : z ∈ seamArc D E v) :
    z ∈ (D.placed (fun i => (E i).toHoledDisc) τ).inner ∨
      ∃ u, substSeam u = u ∧ seamMark D E u = z := by
  have key : ∀ i p, (E i).mark (Sum.inl p) ∈ closedBall 0 1 ∧
      (E i).mark (Sum.inl p) ∉ ⋃ j, closedBall ((E i).centre j) ((E i).radius j) := fun i p => by
    have h := (E i).mark_mem (Sum.inl p)
    refine ⟨((E i).range_circleMap_subset_surface _ h).1, fun h' => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h'
    exact Option.some_ne_none _ ((E i).eq_of_mem_plate (c := some j) hj
      ((E i).range_subset_plate _ h))
  rcases v with x | ⟨i, x⟩
  · rcases mem_inner_or_exists_mark (arcAt_mem x) hz with h | ⟨q | ⟨i, p⟩, rfl⟩
    · exact Or.inl (D.inner_subset_placed _ τ h)
    · exact Or.inr ⟨Sum.inl (Sum.inl q), rfl, rfl⟩
    · rw [← inHole_mark hθ]
      exact Or.inl (D.inHole_mem_placed (fun i => (E i).toHoledDisc) τ (key i p).1 (key i p).2)
  · obtain ⟨w, hw, rfl⟩ := hz
    rcases mem_inner_or_exists_mark (arcAt_mem x) hw with h | ⟨p | y, rfl⟩
    · exact Or.inl (D.inHole_mem_placed (fun i => (E i).toHoledDisc) τ (ball_subset_closedBall h.1)
        h.2)
    · exact Or.inl (D.inHole_mem_placed (fun i => (E i).toHoledDisc) τ (key i p).1 (key i p).2)
    · exact Or.inr ⟨Sum.inr ⟨i, Sum.inr y⟩, rfl, rfl⟩

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

include hθ in
theorem exists_isPlacing {G : ArcDiagram ι ks k} {K : ∀ i, ArcDiagram (κ i) (ls i) (ks i)}
    (hG : ∀ x, ∃ A ∈ D.arcs, IsArc A (D.mark x) (D.mark (G.pair x)))
    (hK : ∀ i x, ∃ A ∈ (E i).arcs, IsArc A ((E i).mark x) ((E i).mark ((K i).pair x))) :
    ∃ F, D.IsPlacing E τ F := by
  have ha := substArc_involutive G K
  have hb := substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := κ) (ls := ls)
  -- the points of a curve that are not inner are its free ends
  have hI : ∀ z, ∀ y ∈ seamCurve G K D E z,
      y ∈ (D.placed (fun i => (E i).toHoledDisc) τ).inner ∨
        ∃ u, curveSetoid ha hb z u ∧ substSeam u = u ∧ seamMark D E u = y := by
    intro z y hy
    obtain ⟨v, hv, hy⟩ := mem_iUnion₂.1 hy
    refine (mem_placed_inner_or τ hθ hy).imp_right ?_
    rintro ⟨u, hu, rfl⟩
    have h := curveSetoid_apply_arc ha hb u
    refine ⟨u, (curveSetoid ha hb).trans hv ((curveSetoid ha hb).symm ?_), hu, rfl⟩
    have := eq_or_of_seamMark_mem hθ hG hK u v hy
    rw [hu] at this
    rcases this with rfl | rfl | rfl | rfl
    exacts [Setoid.refl' _ _, h, Setoid.refl' _ _, h]
  refine ⟨{
    toHoledDisc := D.placed (fun i => (E i).toHoledDisc) τ
    angle := placedAngle τ D E
    angle_mem := ?_
    angle_outer := D.angle_outer
    angle_hole := fun c => (E _).angle_hole _
    arcs := placedArcs G K D E
    finite_arcs := finite_placedArcs
    disjoint_arcs := pairwiseDisjoint_placedArcs hθ hG hK
    closed_or_ends := ?_
    exists_arc := ?_ }, hθ, fun _ => rfl,
      fun c θ => D.placed_point_some (fun i => (E i).toHoledDisc) τ c θ, sUnion_placedArcs⟩
  · rintro (q | ⟨c, p⟩)
    exacts [D.angle_mem _, (E _).angle_mem _]
  · rintro A ((hA | hA) | ⟨z, rfl⟩)
    · exact .inl ⟨hA.2, (subset_inner_of_isJordanCurve hA.1 hA.2).trans (D.inner_subset_placed _ τ)⟩
    · obtain ⟨i, A, hA', rfl⟩ := mem_iUnion.1 hA
      refine .inl ⟨hA'.2.image ((D.isHomeomorph_inHole i _).homeomorph _), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have h := subset_inner_of_isJordanCurve hA'.1 hA'.2 hz
      exact D.inHole_mem_placed (fun i => (E i).toHoledDisc) τ (ball_subset_closedBall h.1) h.2
    · by_cases h : ∃ w, curveSetoid ha hb z w ∧ substSeam w = w
      · obtain ⟨w, hzw, hw⟩ := h
        have hw' := isArc_seamCurve hθ hG hK hw
        obtain ⟨x, hx⟩ := exists_placedEnd τ hw
        obtain ⟨y, hy⟩ := exists_placedEnd τ (b_through ha hb hw)
        refine .inr ⟨x, y, ?_⟩
        rw [placed_point_angle, placed_point_angle, hx, hy, seamCurve_eq hzw]
        refine ⟨hw', fun v hv => (hI w v hv.1).resolve_right ?_⟩
        rintro ⟨u, hwu, hu, rfl⟩
        exact hv.2 ((isArc_seamCurve hθ hG hK hu).left_eq_or (seamCurve_eq hwu ▸ hw'))
      · push Not at h
        refine .inl ⟨isJordanCurve_seamCurve hθ hG hK h, fun v hv =>
          (hI z v hv).resolve_right ?_⟩
        rintro ⟨u, hzu, hu, -⟩
        exact h u hzu hu
  · intro x
    refine ⟨_, .inr ⟨placedEnd τ x, rfl⟩, ?_⟩
    rw [placed_point_angle]
    exact subset_curveUnion ha hb (Setoid.refl' _ _) (isArc_seamArc hG hK _).left_mem

include hθ in
/-- **Pictures that fit are placed into the holes of a picture.** -/
theorem exists_isPlacing_of_angle_eq : ∃ F, D.IsPlacing E τ F := by
  obtain ⟨d, _, _, hd⟩ := D.exists_isRecord
  choose e L R he using fun i => (E i).exists_isRecord
  exact exists_isPlacing τ hθ hd.pair fun i => (he i).pair

end ArcPicture

end BarNatan
