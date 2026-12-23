/-
The combinatorial types of smoothings and of embedded cobordisms.
-/
import Canon.Lemmas.BarNatan.DiskCob3.SmoothingPicture
import Canon.Lemmas.BarNatan.Reading.Basic
import Canon.Lemmas.Khovanov.MarkedRegion.CurveEnds

/-!
# Readings of smoothings and of embedded cobordisms

A curve in the disc has a combinatorial type, which tells how it joins its boundary points and
numbers its closed components by a finite set.  An embedded cobordism has an underlying abstract
cobordism between the combinatorial types of its ends, with the same components and the same genera.

## Main definitions and results

* `BarNatan.DiskCob3.Smoothing.IsReading S O c`: the type `O` of the curve `S`, whose closed
  components are the curves `c l`.
* `BarNatan.DiskCob3.IsUnderlying c c' C X`: the cobordism `X` underlies the surface `C`.
* `BarNatan.DiskCob3.isCurve`, `BarNatan.DiskCob3.IsCobordism.isSurface`: the shape of smoothings
  and of cobordisms.
-/

open Set Metric Topology FurtherNotions AlgebraicTopology Jordan

noncomputable section

namespace BarNatan.DiskCob3

open Supplements.MarkedRegion (eulerCharacteristic_arc eulerCharacteristic_jordanCurve)

variable {k : ℕ} {O O' : BarNatan.Smoothing k}

/-- The boundary points of the smoothings, numbered counterclockwise from the base point. -/
def boundaryPoint (k : ℕ) (q : Fin k) : ℂ := Circle.exp (markAngle k q)

theorem norm_boundaryPoint (q : Fin k) : ‖boundaryPoint k q‖ = 1 := Circle.norm_coe _

/-- The smoothing `O` is the combinatorial type of the curve `S`: it joins the boundary points as
the arcs of the curve do, and its loop `l` stands for the closed component `c l`. -/
abbrev Smoothing.IsReading (S : Smoothing (circlePoints k)) (O : BarNatan.Smoothing k)
    (c : O.Loop → Set ℂ) : Prop :=
  Reading.IsReading (boundaryPoint k) S.curve O c

/-- The part of the boundary of a cobordism at a port: the vertical line over a boundary point, a
loop of the upper curve or a loop of the lower curve. -/
abbrev edge (c : O.Loop → Set ℂ) (c' : O'.Loop → Set ℂ) : Port O O' → Set (ℂ × ℝ) :=
  Reading.edge (boundaryPoint k) c c'

/-- The abstract cobordism `X` underlies the surface `C` in the cylinder, whose upper and lower
loops are the curves `c l` and `c' l`. -/
abbrev IsUnderlying (c : O.Loop → Set ℂ) (c' : O'.Loop → Set ℂ) (C : Set (ℂ × ℝ))
    (X : Cobordism O O') : Prop :=
  Reading.IsUnderlying (boundaryPoint k) c c' C X

/-- A component of a smoothing is a closed curve off the circle or an arc that meets the circle in
its ends. -/
theorem Smoothing.isJordanCurve_or_inter_sphere (S : Smoothing (circlePoints k)) {K : Set ℂ}
    (hK : K ∈ pieces S.curve) : IsJordanCurve K ∧ Disjoint K (sphere 0 1) ∨
      ∃ p q, p ≠ q ∧ IsArc K p q ∧ K ∩ sphere 0 1 = {p, q} := by
  have hB1 : ∀ b ∈ circlePoints k, ‖b‖ = 1 := forall_mem_range.2 fun q => Circle.norm_coe _
  obtain ⟨z, hz, rfl⟩ := hK
  rcases isJordanCurve_or_isArc S.finite hB1 hz with ⟨h, h'⟩ | ⟨p, hp, q, hq, hpq, h, h'⟩
  · exact Or.inl ⟨h, disjoint_left.2 fun w hw hw' =>
      (mem_ball_zero_iff.1 (h' hw)).ne (mem_sphere_zero_iff_norm.1 hw')⟩
  · refine Or.inr ⟨p, q, hpq, h, Subset.antisymm (fun w hw => ?_) ?_⟩
    · exact (h' hw.1).resolve_left fun hw' =>
        (mem_ball_zero_iff.1 hw').ne (mem_sphere_zero_iff_norm.1 hw.2)
    · rintro w (rfl | rfl)
      exacts [⟨h.left_mem, mem_sphere_zero_iff_norm.2 (hB1 _ hp)⟩,
        ⟨h.right_mem, mem_sphere_zero_iff_norm.2 (hB1 _ hq)⟩]

/-- **A smoothing is a curve** whose ends are the boundary points. -/
theorem isCurve (S : DiskCob3 (circlePoints k)) : Reading.IsCurve (boundaryPoint k) S.curve := by
  have key := fun K hK => S.isJordanCurve_or_inter_sphere (K := K) hK
  have hJ : ∀ {K}, Disjoint K (sphere (0 : ℂ) 1) → ∀ {p q}, ¬ K ∩ sphere 0 1 = {p, q} :=
    fun hd p q h => (insert_nonempty p {q}).ne_empty (h ▸ hd.inter_eq)
  refine ⟨fun p q h => (strictMono_markAngle k).injective (Circle.exp_injOn_Ico (by rw [sub_zero])
      (Ioo_subset_Ico_self (markAngle_mem p)) (Ioo_subset_Ico_self (markAngle_mem q))
      (Circle.ext h)), S.isCompact, locallyConnectedSpace_curve S.finite S, S.subset_closedBall, ?_,
      fun K hK => ?_, fun K hK hd => ?_, fun K hK => ?_, fun K hK hd => ?_, fun K hK hd => ?_⟩
  · ext z
    constructor
    · rintro ⟨hz, hz1⟩
      exact (S.mem_curve_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hz1)).1 hz
    · rintro ⟨q, rfl⟩
      exact ⟨(S.mem_curve_of_norm_eq_one (norm_boundaryPoint q)).2 ⟨q, rfl⟩,
        mem_sphere_zero_iff_norm.2 (norm_boundaryPoint q)⟩
  · rcases key K hK with ⟨⟨γ, hγ, -, rfl⟩, -⟩ | ⟨p, q, -, ⟨γ, hγ, -, rfl, -⟩, -⟩
    · exact isPathConnected_range hγ
    · exact ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩).image' hγ
  · rcases key K hK with ⟨-, h⟩ | ⟨p, q, hpq, -, h⟩
    exacts [absurd h hd, ⟨p, q, hpq, h⟩]
  · rcases key K hK with ⟨h, -⟩ | ⟨p, q, -, h, -⟩
    exacts [⟨3, (eulerCharacteristic_jordanCurve h).1⟩, ⟨3, (eulerCharacteristic_arc h).1⟩]
  · rcases key K hK with ⟨-, h⟩ | ⟨p, q, -, h, -⟩
    exacts [absurd h hd, (eulerCharacteristic_arc h).2]
  · rcases key K hK with ⟨h, -⟩ | ⟨p, q, -, -, h⟩
    exacts [(eulerCharacteristic_jordanCurve h).2, absurd h (hJ hd)]

variable {S S' : Smoothing (circlePoints k)} {C : Set (ℂ × ℝ)} {c : O.Loop → Set ℂ}
  {c' : O'.Loop → Set ℂ}

/-- The components of a smoothing off the circle are its closed components. -/
theorem Smoothing.setOf_disjoint_sphere (S : Smoothing (circlePoints k)) :
    {K ∈ pieces S.curve | Disjoint K (sphere 0 1)} = {K ∈ pieces S.curve | IsJordanCurve K} := by
  ext K
  refine and_congr_right fun hK => ?_
  rcases S.isJordanCurve_or_inter_sphere hK with ⟨h, h'⟩ | ⟨p, q, -, h, h'⟩
  · exact iff_of_true h' h
  · refine iff_of_false (fun hd => ?_) fun hJ => ?_
    · exact (insert_nonempty p {q}).ne_empty (h' ▸ hd.inter_eq)
    · exact one_ne_zero ((eulerCharacteristic_arc h).2.symm.trans
        (eulerCharacteristic_jordanCurve hJ).2)

/-- The type of a smoothing, in terms of arcs and closed curves. -/
theorem isReading_iff : S.IsReading O c ↔ (∀ q, ∃ A ∈ pieces S.curve,
      IsArc A (boundaryPoint k q) (boundaryPoint k (O.pair q))) ∧
    BijOn c univ {K ∈ pieces S.curve | IsJordanCurve K} := by
  constructor
  · refine fun hS => ⟨fun q => ?_, ?_⟩
    · have hq := hS.mem q
      have hK : connectedComponentIn S.curve (boundaryPoint k q) ∈ pieces S.curve := ⟨_, hq.1, rfl⟩
      refine ⟨_, hK, ?_⟩
      have h1 : boundaryPoint k q ∈ connectedComponentIn S.curve (boundaryPoint k q) ∩
          sphere 0 1 := ⟨mem_connectedComponentIn hq.1, mem_sphere_zero_iff_norm.2 hq.2⟩
      have h2 : boundaryPoint k (O.pair q) ∈ connectedComponentIn S.curve (boundaryPoint k q) ∩
          sphere 0 1 := ⟨hS.pair_mem q, mem_sphere_zero_iff_norm.2 (norm_boundaryPoint _)⟩
      have hne := hS.injective.ne (O.pair_ne q)
      rcases S.isJordanCurve_or_inter_sphere hK with ⟨-, h⟩ | ⟨x, y, hxy, h, h'⟩
      · exact absurd h1.2 (disjoint_left.1 h h1.1)
      · rw [h'] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h2.trans h1.symm) hne
        · exact (congrArg₂ (IsArc _) h1 (mem_singleton_iff.1 h2)).mpr h
        · exact (congrArg₂ (IsArc _) (mem_singleton_iff.1 h1) h2).mpr h.symm
        · exact absurd ((mem_singleton_iff.1 h2).trans (mem_singleton_iff.1 h1).symm) hne
    · rw [← S.setOf_disjoint_sphere, ← hS.range_loop, ← image_univ]
      exact hS.injective_loop.injOn.bijOn_image
  · rintro ⟨hA, hc⟩
    refine ⟨isCurve S, fun q => ?_, injOn_univ.1 hc.injOn, ?_⟩
    · obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := hA q
      exact connectedComponentIn_eq h.left_mem ▸ h.right_mem
    · rw [S.setOf_disjoint_sphere, ← hc.image_eq, image_univ]

/-- **A cobordism is a surface** in the cylinder between its edges. -/
theorem IsCobordism.isSurface (hC : IsCobordism S S' C) :
    Reading.IsSurface (boundaryPoint k) S.curve S'.curve C where
  isCompact := hC.isCompact
  locallyConnectedSpace := DiscSystem.locallyConnectedSpace_of_isCobordism S.finite hC
  subset := hC.subset_solidCylinder
  top := hC.top.self_of_nhdsWithin self_mem_Iic
  bottom := hC.bottom.self_of_nhdsWithin self_mem_Ici
  wall z t hz := by
    have h : t ∈ Icc (0 : ℝ) 1 → ((z, t) ∈ C ↔ z ∈ circlePoints k) := fun ht => by
      obtain ⟨r, hr, h⟩ := hC.exists_radial
      rw [h z t (hr.trans_eq hz.symm) hz.le ht.1 ht.2, mem_rays_iff (norm_pos_iff.1 (hz ▸ one_pos)),
        hz, Complex.ofReal_one, div_one]
    exact ⟨fun h' => ⟨(h (hC.subset_solidCylinder h').2).1 h', (hC.subset_solidCylinder h').2⟩,
      fun h' => (h h'.2).2 h'.1⟩
  isHomologyFinite P hP := (DiscSystem.exists_genus S.finite hC hP
    (forall_mem_range.2 fun q => Circle.norm_coe _)).1
  exists_genus P hP := (DiscSystem.exists_genus S.finite hC hP
    (forall_mem_range.2 fun q => Circle.norm_coe _)).2

end BarNatan.DiskCob3

end
