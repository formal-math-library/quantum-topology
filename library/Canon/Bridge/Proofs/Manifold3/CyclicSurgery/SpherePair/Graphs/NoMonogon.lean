import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Graphs.CutOffDisc
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Graphs.Drawing
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.LabelledRegions

/-!
# Good levels have no face with one corner

A face with one corner in either drawing is a disc cut off from its sphere by an arc of
intersection, meeting the tube only along that corner, inside which no arc leaves; so the arc is
trivial.

## Main results

* `Canon.SpherePair.Gluing.GoodLevels.Drawing.exists_ne_cornerRegion_eq_dual`
* `Canon.SpherePair.Gluing.GoodLevels.Drawing.exists_ne_cornerRegion_eq_knot`
-/

noncomputable section

open Set Metric Function
open scoped Manifold

attribute [local instance] finrank_real_complex_fact'

namespace Canon.SpherePair

open PropertyR (SphereGraph mirror mirror_mirror)
open GordonLuecke (CircleLift windingPoint)

/-- A drawing on a level without trivial arcs, with the meridian discs of radius one half as its
vertices, has no region with one corner. -/
theorem SphereLevel.exists_ne_sector_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f : Circle × ℂ → M} (L : SphereLevel f)
    {V D : Type*} [Finite V] [Finite D] (G : SphereGraph V D) (centre : V → Circle) (side : V →
        Bool)
    (hcentre : ∀ z ∈ L.points, ∃ v, centre v = z) (hbase : Surjective G.base)
    (hchart : ∀ v, ∀ w ∈ ball (0 : ℂ) 2,
      L.collar (G.chart v (mirror (side v) w), 0) = f (centre v, w / 2))
    {A : Set M} (hcorner : ∀ d, ∀ φ ∈ Ioo 0 (G.gap d), L.collar (G.cornerPoint d φ, 0) ∉ A)
    (harc : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, L.collar (G.arc d t, 0) ∈ A)
    (hno : ∀ D, ¬ L.IsTrivialArc A D) (c : D) : ∃ e, e ≠ c ∧ G.sector e = G.sector c := by
  classical
  by_contra! huniq
  obtain ⟨g, hgc, hgi, hmem, hup, hlow⟩ := exists_cutOffDisc_free G hbase
    (fun e he => not_not.1 fun h => huniq e h he) (J := fun y => L.collar (y, 0))
    (fun a b h => congrArg Prod.fst (L.collar_isOpenEmbedding.injective h)) (σ := f) centre side
    (fun x w hw hx => hcentre x
      ((L.tube_mem_iff x w (by linarith)).1 ((L.side_eq_zero_iff _).2 hx)))
    hchart
  refine hno g ⟨hgc, hgi, hmem, fun z hz hpos => ?_, fun z hz hneg => ?_⟩
  · obtain ⟨t, ht, hgt⟩ := hup z hz hpos
    exact hgt ▸ harc c t ht
  · obtain ⟨φ, hφ, hgφ⟩ := hlow z hz hneg
    exact hgφ ▸ hcorner c φ hφ

namespace Gluing.GoodLevels.Drawing

variable {S : Gluing} {L : S.GoodLevels} (D : L.Drawing)

/-- The image in the tube of a point of the rim of a meridian disc. -/
private theorem exp_arg_mirror (b : Bool) {u : ℂ} (hu : ‖u‖ = 1) :
    mirror b u / 2 = ((1 / 2 : ℝ) : ℂ) * Circle.exp (mirror b u).arg := by
  have h := Complex.norm_mul_exp_arg_mul_I (mirror b u)
  rw [PropertyR.norm_mirror, hu, Complex.ofReal_one, one_mul] at h
  rw [Circle.coe_exp, h]
  push_cast
  ring

/-- No arc leaves an open corner on the sphere in the target. -/
theorem cornerPoint_notMem_dual
    (d : GraphDart (ZMod L.dualLevel.points.card) (S.framing.natAbs * L.level.points.card))
    {φ : ℝ} (hφ : φ ∈ Ioo 0 (D.dualDraw.gap d)) :
    L.dualLevel.collar (D.dualDraw.cornerPoint d φ, 0) ∉
      S.map '' ((coreCircle S.tube)ᶜ ∩ {x | L.level.side x = 0}) := by
  rintro ⟨x, ⟨hx, hx0⟩, he⟩
  set u : ℂ := Complex.exp ((φ : ℝ) * Complex.I) * D.dualDraw.point d
  have hu : ‖u‖ = 1 := D.dualDraw.norm_cornerPoint d φ
  set i := d.1
  have hc := D.collar_dualDraw i (mirror (D.dualSide i) u) (by simp [hu])
  rw [mirror_mirror, exp_arg_mirror _ hu] at hc
  set θ := (mirror (D.dualSide i) u).arg
  have hdef : L.dualLevel.collar (D.dualDraw.cornerPoint d φ, 0) = S.map (S.tube
      (Circle.exp (D.dualAngle i.val) * Circle.exp θ ^ S.framing,
        ((1 / 2 : ℝ) : ℂ) * Circle.exp θ)) := by
    rw [S.map_tube_exp _ _ (by norm_num), mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero,
      mul_one, ← hc, SphereGraph.cornerPoint, D.base_dualDraw]
  have hxt := S.injOn_map hx (S.tube_notMem_coreCircle _ _ (by norm_num)) (he.trans hdef)
  rw [hxt, mem_ofPred_eq, L.level.tube_mem_iff _ _ (by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]; norm_num)] at hx0
  obtain ⟨j, hj⟩ := D.knot_lift.exists_windingPoint_eq S.framing_ne_zero (D.dualAngle i.val) hx0
  have hp : D.dualDraw.point (i, (j : ZMod _)) = u := by
    rw [D.point_dualDraw, (D.knot_lift.windingPoint_eq_iff S.framing_ne_zero _ (k := j)).2
      (by simp), hj, Circle.coe_exp]
    have h := Complex.norm_mul_exp_arg_mul_I (mirror (D.dualSide i) u)
    rw [PropertyR.norm_mirror, hu, Complex.ofReal_one, one_mul] at h
    rw [h, mirror_mirror]
  exact hφ.2.ne (D.dualDraw.rotation_eq_of_cornerPoint_eq (e := (i, (j : ZMod _)))
    ⟨hφ.1, hφ.2.le⟩ (by
      rw [SphereGraph.cornerPoint, D.dualDraw.arc_zero, D.base_dualDraw, D.base_dualDraw, hp])).2

/-- No arc leaves an open corner on the sphere in the source. -/
theorem cornerPoint_notMem_knot
    (d : GraphDart (ZMod L.level.points.card) (S.framing.natAbs * L.dualLevel.points.card))
    {φ : ℝ} (hφ : φ ∈ Ioo 0 (D.knotDraw.gap d)) :
    L.level.collar (D.knotDraw.cornerPoint d φ, 0) ∉
      (coreCircle S.tube)ᶜ ∩ {x | L.dualLevel.side (S.map x) = 0} := by
  rintro ⟨-, hx0⟩
  set u : ℂ := Complex.exp ((φ : ℝ) * Complex.I) * D.knotDraw.point d
  have hu : ‖u‖ = 1 := D.knotDraw.norm_cornerPoint d φ
  set l := d.1
  have hc := D.collar_knotDraw l (mirror (D.knotSide l) u) (by simp [hu])
  rw [mirror_mirror, exp_arg_mirror _ hu] at hc
  set θ := (mirror (D.knotSide l) u).arg
  rw [mem_ofPred_eq, SphereGraph.cornerPoint, D.base_knotDraw, hc,
    S.map_tube_exp _ _ (by norm_num), L.dualLevel.tube_mem_iff _ _ (by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]; norm_num)] at hx0
  obtain ⟨j, hj⟩ := D.dual_lift.exists_windingPoint_eq (neg_ne_zero.2 S.framing_ne_zero)
    (D.knotAngle l.val) hx0
  have hp : D.knotDraw.point (l, (j : ZMod _)) = u := by
    rw [D.point_knotDraw, (D.dual_lift.windingPoint_eq_iff (neg_ne_zero.2 S.framing_ne_zero) _
      (k := j)).2 (by simp), hj, Circle.coe_exp]
    have h := Complex.norm_mul_exp_arg_mul_I (mirror (D.knotSide l) u)
    rw [PropertyR.norm_mirror, hu, Complex.ofReal_one, one_mul] at h
    rw [h, mirror_mirror]
  exact hφ.2.ne (D.knotDraw.rotation_eq_of_cornerPoint_eq (e := (l, (j : ZMod _)))
    ⟨hφ.1, hφ.2.le⟩ (by
      rw [SphereGraph.cornerPoint, D.knotDraw.arc_zero, D.base_knotDraw, D.base_knotDraw, hp])).2

/-- Each face on the level of the dual knot has two corners. -/
theorem exists_ne_cornerRegion_eq_dual
    (c : GraphDart (ZMod L.dualLevel.points.card) (S.framing.natAbs * L.level.points.card)) :
    ∃ c', c' ≠ c ∧ D.dualDraw.cornerRegion D.dualMap c' = D.dualDraw.cornerRegion D.dualMap c := by
  obtain ⟨e, hne, he⟩ := L.dualLevel.exists_ne_sector_eq D.dualDraw
    (fun i => Circle.exp (D.dualAngle i.val)) D.dualSide
    (fun z hz => by
      obtain ⟨j, rfl⟩ := D.dual_lift.range_exp.symm.subset hz
      exact ⟨j, D.dual_lift.exp_eq_iff.2 (by simp)⟩)
    (fun v => ⟨(v, 0), D.base_dualDraw _⟩) D.collar_dualDraw
    (A := S.map '' ((coreCircle S.tube)ᶜ ∩ {x | L.level.side x = 0}))
    (fun d φ hφ => D.cornerPoint_notMem_dual d hφ)
    (fun d t ht => ⟨_, ⟨D.arc_notMem (D.pair d) t ht, (L.level.side_eq_zero_iff _).2 ⟨_, rfl⟩⟩,
      D.map_arc d t ht⟩)
    L.no_dual_trivialArc (D.dualMap.after.symm c)
  exact ⟨D.dualMap.after e, fun h => hne (by rw [← h, Equiv.symm_apply_apply]),
    Subtype.ext ((D.dualDraw.cornerRegion_after e).trans he)⟩

/-- Each face on the level of the knot has two corners. -/
theorem exists_ne_cornerRegion_eq_knot
    (c : GraphDart (ZMod L.level.points.card) (S.framing.natAbs * L.dualLevel.points.card)) :
    ∃ c', c' ≠ c ∧ D.knotDraw.cornerRegion D.knotMap c' = D.knotDraw.cornerRegion D.knotMap c := by
  obtain ⟨e, hne, he⟩ := L.level.exists_ne_sector_eq D.knotDraw
    (fun l => Circle.exp (D.knotAngle l.val)) D.knotSide
    (fun z hz => by
      obtain ⟨j, rfl⟩ := D.knot_lift.range_exp.symm.subset hz
      exact ⟨j, D.knot_lift.exp_eq_iff.2 (by simp)⟩)
    (fun v => ⟨(v, 0), D.base_knotDraw _⟩) D.collar_knotDraw
    (A := (coreCircle S.tube)ᶜ ∩ {x | L.dualLevel.side (S.map x) = 0})
    (fun d φ hφ => D.cornerPoint_notMem_knot d hφ)
    (fun d t ht => ⟨D.arc_notMem d t ht, by
      obtain ⟨d, rfl⟩ := D.pair.surjective d
      exact (L.dualLevel.side_eq_zero_iff _).2 ⟨_, (D.map_arc d t ht).symm⟩⟩)
    L.no_trivialArc (D.knotMap.after.symm c)
  exact ⟨D.knotMap.after e, fun h => hne (by rw [← h, Equiv.symm_apply_apply]),
    Subtype.ext ((D.knotDraw.cornerRegion_after e).trans he)⟩

end Gluing.GoodLevels.Drawing

end Canon.SpherePair

end
