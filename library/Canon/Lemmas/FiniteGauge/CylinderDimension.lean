/-
The dimension of a triangulation is a topological invariant; a triangulated cylinder over a
triangulated manifold has exactly one orientation.
-/
import Canon.Lemmas.FiniteGauge.CylinderOrientationUnique
import Canon.Lemmas.Triangulation.PrismOrientation

/-!
# The dimension of a triangulated cylinder, and the uniqueness of its orientation

The dimension of a triangulation is a topological invariant of the triangulated space: if one
triangulation of a space has no simplex of dimension greater than `m`, no other has.  This is
invariance of domain: a ball of dimension greater than `m` cannot be mapped continuously and
injectively to a finite union of simplices of dimension at most `m`.

A triangulated cylinder over a triangulation `T` of dimension at most `d` triangulates the same
space as the prism over `T`, which has dimension at most `d + 1`; so the cylinder has dimension
at most `d + 1`, whatever the triangulation of its interior.  With the uniqueness of the
orientation of a cylinder of dimension at most `d + 1`, this shows that a triangulated cylinder
over a triangulated oriented `d`-manifold has at most one orientation.

## Main results

* `TriangulationB.card_le_of_forall_card_le`: invariance of the dimension of a triangulation.
* `TriangulationB.prism_card_le`, `TriangulationB.Cylinder.card_le`: the dimension of the prism and
  of every triangulated cylinder.
* `TriangulationB.Cylinder.Orientation.eq_of_base_card_le`,
  `TriangulationB.Cylinder.Orientation.subsingleton_of_base_card_le`,
  `TriangulationB.Cylinder.Orientation.subsingleton_of_chartedSpace`: a triangulated cylinder has
  at most one orientation.
-/

universe u

open Set Metric Topology

namespace TriangulationB

variable {Y : Type u} [TopologicalSpace Y]

/-- Every point of a triangulated space lies on a simplex of the triangulation. -/
theorem exists_mem_range_toSingular (W : TriangulationB Y) (y : Y) :
    ∃ t : {t : Finset (Fin W.numVertices) // t ∈ W.faces},
      y ∈ Set.range (Simplex.toSingular (T := W) (d := t.1.card - 1)
        ⟨t.1, t.2, (Nat.sub_add_cancel (Finset.card_pos.2 (W.nonempty_of_mem t.1 t.2))).symm⟩) := by
  obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 (W.toHomeomorph.symm y).2
  refine ⟨⟨t, ht⟩, ?_⟩
  have h := Simplex.mem_range_toSingular (T := W) (d := t.card - 1)
    ⟨t, ht, (Nat.sub_add_cancel (Finset.card_pos.2 (W.nonempty_of_mem t ht))).symm⟩ hyt
  rwa [Homeomorph.apply_symm_apply] at h

/-- **The dimension of a triangulation is a topological invariant.**  If some triangulation of
a space has no simplex with more than `m + 1` vertices, then no triangulation of the space has
one.  The closed ball parametrising a simplex of the second triangulation is covered by the
finitely many closed sets of the points that go to a given simplex of the first; one of these
sets has an interior point, and near it the ball of the dimension of the one simplex is mapped
continuously and injectively to the ball of the dimension of the other, so the first dimension
is at most the second by invariance of domain. -/
theorem card_le_of_forall_card_le (W W' : TriangulationB Y) {m : ℕ}
    (hW' : ∀ t ∈ W'.faces, t.card ≤ m + 1) {s : Finset (Fin W.numVertices)} (hs : s ∈ W.faces) :
    s.card ≤ m + 1 := by
  classical
  have : T2Space Y := W.toHomeomorph.t2Space
  have hpos : 0 < s.card := Finset.card_pos.2 (W.nonempty_of_mem s hs)
  let σ : W.Simplex (s.card - 1) := ⟨s, hs, (Nat.sub_add_cancel hpos).symm⟩
  let τ : ∀ t : {t : Finset (Fin W'.numVertices) // t ∈ W'.faces}, W'.Simplex (t.1.card - 1) :=
    fun t => ⟨t.1, t.2,
      (Nat.sub_add_cancel (Finset.card_pos.2 (W'.nonempty_of_mem t.1 t.2))).symm⟩
  let F : {t : Finset (Fin W'.numVertices) // t ∈ W'.faces} →
      Set (closedBall (0 : Fin (s.card - 1) → ℝ) 1) :=
    fun t => σ.ballMap ⁻¹' Set.range (τ t).toSingular
  have hF : ∀ t, IsClosed (F t) := fun t => by
    have : CompactSpace (stdSimplex ℝ (Fin (t.1.card - 1 + 1))) :=
      isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
    exact (isCompact_range (τ t).toSingular.continuous).isClosed.preimage σ.ballMap.continuous
  have hcov : ⋃ t, F t = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨t, ht⟩ := W'.exists_mem_range_toSingular (σ.ballMap z)
    exact mem_iUnion.2 ⟨t, ht⟩
  have : CompactSpace (closedBall (0 : Fin (s.card - 1) → ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : Nonempty (closedBall (0 : Fin (s.card - 1) → ℝ) 1) :=
    ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  obtain ⟨t, p, hp⟩ := nonempty_interior_of_iUnion_of_closed hF hcov
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 (isOpen_interior (s := F t))
  have hpO : (p : Fin (s.card - 1) → ℝ) ∈ O := by
    have h : p ∈ Subtype.val ⁻¹' O := by
      rw [hOV]
      exact hp
    exact h
  have hne : (O ∩ ball (0 : Fin (s.card - 1) → ℝ) 1).Nonempty := by
    have hcl : (p : Fin (s.card - 1) → ℝ) ∈ closure (ball (0 : Fin (s.card - 1) → ℝ) 1) := by
      rw [closure_ball 0 one_ne_zero]
      exact p.2
    exact mem_closure_iff.1 hcl O hO hpO
  have hU : IsOpen (O ∩ ball (0 : Fin (s.card - 1) → ℝ) 1) := hO.inter isOpen_ball
  have hsub : O ∩ ball (0 : Fin (s.card - 1) → ℝ) 1 ⊆ closedBall 0 1 := fun u hu =>
    ball_subset_closedBall hu.2
  have hmem : ∀ u ∈ O ∩ ball (0 : Fin (s.card - 1) → ℝ) 1,
      σ.cellFun u ∈ Set.range (τ t).ballMap := by
    intro u hu
    have h1 : (⟨u, hsub hu⟩ : closedBall (0 : Fin (s.card - 1) → ℝ) 1) ∈ interior (F t) := by
      rw [← hOV]
      exact hu.1
    have h2 : (⟨u, hsub hu⟩ : closedBall (0 : Fin (s.card - 1) → ℝ) 1) ∈ F t :=
      interior_subset h1
    obtain ⟨x, hx⟩ := h2
    exact ⟨stdSimplex.toClosedBall _ x, ((τ t).ballMap_toClosedBall x).trans
      (hx.trans (σ.cellFun_coe ⟨u, hsub hu⟩).symm)⟩
  let e := (τ t).isEmbedding_ballMap.toHomeomorph
  let h : (Fin (s.card - 1) → ℝ) → (Fin (t.1.card - 1) → ℝ) := fun u =>
    if hu : σ.cellFun u ∈ Set.range (τ t).ballMap then
      ((e.symm ⟨σ.cellFun u, hu⟩ : closedBall (0 : Fin (t.1.card - 1) → ℝ) 1) :
        Fin (t.1.card - 1) → ℝ)
    else 0
  have hcont : ContinuousOn h (O ∩ ball (0 : Fin (s.card - 1) → ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hr : (O ∩ ball (0 : Fin (s.card - 1) → ℝ) 1).domRestrict h = fun u =>
        ((e.symm ⟨σ.cellFun u.1, hmem u.1 u.2⟩ : closedBall (0 : Fin (t.1.card - 1) → ℝ) 1) :
          Fin (t.1.card - 1) → ℝ) :=
      funext fun u => dif_pos (hmem u.1 u.2)
    rw [hr]
    exact continuous_subtype_val.comp (e.symm.continuous.comp (Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.1 (σ.continuousOn_cellFun.mono hsub)) _))
  have hinj : InjOn h (O ∩ ball (0 : Fin (s.card - 1) → ℝ) 1) := by
    intro u hu u' hu' huu'
    have h1 : h u = ((e.symm ⟨σ.cellFun u, hmem u hu⟩ :
        closedBall (0 : Fin (t.1.card - 1) → ℝ) 1) : Fin (t.1.card - 1) → ℝ) :=
      dif_pos (hmem u hu)
    have h2 : h u' = ((e.symm ⟨σ.cellFun u', hmem u' hu'⟩ :
        closedBall (0 : Fin (t.1.card - 1) → ℝ) 1) : Fin (t.1.card - 1) → ℝ) :=
      dif_pos (hmem u' hu')
    rw [h1, h2] at huu'
    have h3 := congrArg Subtype.val (e.symm.injective (Subtype.ext huu'))
    exact σ.injOn_cellFun (hsub hu) (hsub hu') h3
  have hdim := Brouwer.finrank_le_of_continuousOn_injOn hU hne hcont hinj
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hdim
  have ht := hW' t.1 t.2
  omega

end TriangulationB

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- The prism over a triangulation without simplices of more than `d + 1` vertices has no
simplices of more than `d + 2` vertices: a simplex of the prism has at most one vertex in both
of its layers. -/
theorem prism_card_le (hT : ∀ s ∈ T.faces, s.card ≤ d + 1)
    (S : Finset (Fin (T.numVertices + T.numVertices))) (hS' : S ∈ T.prismFaces) :
    S.card ≤ d + 2 := by
  have h1 := hT _ hS'.1
  rw [image_prismProj] at h1
  have hc := card_eq_card_prismBottom_add (n := T.numVertices) S
  have hi : (prismBottom (n := T.numVertices) S ∩ prismTop S).card ≤ 1 := by
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    rw [Finset.mem_inter, mem_prismBottom, mem_prismTop] at hx hy
    exact le_antisymm (hS'.2 y x hy.2 hx.1) (hS'.2 x y hx.2 hy.1)
  have hu := Finset.card_union_add_card_inter (prismBottom (n := T.numVertices) S) (prismTop S)
  omega

namespace Cylinder

/-- **The dimension of a triangulated cylinder.**  A triangulated cylinder over a triangulation
without simplices of more than `d + 1` vertices has no simplices of more than `d + 2` vertices,
however its interior is triangulated: the prism is another triangulation of the same space. -/
theorem card_le (C : T.Cylinder) (hT : ∀ s ∈ T.faces, s.card ≤ d + 1)
    (S : Finset (Fin C.toTriangulationB.numVertices)) (hS : S ∈ C.toTriangulationB.faces) :
    S.card ≤ d + 2 :=
  card_le_of_forall_card_le C.toTriangulationB T.prism.toTriangulationB
    (fun t ht => prism_card_le hT t ht) hS

/-- **A triangulated cylinder has at most one orientation.**  Over a triangulation oriented in
dimension `d` without simplices of more than `d + 1` vertices, two orientations of a
triangulated cylinder are equal. -/
theorem Orientation.eq_of_base_card_le {C : T.Cylinder} {o : T.Orientation d}
    (ε ε' : C.Orientation o) (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) : ε = ε' :=
  ε.eq_of_card_le ε' hT (C.card_le hT)

/-- A triangulated cylinder over a triangulation oriented in dimension `d` without simplices of
more than `d + 1` vertices has at most one orientation. -/
theorem Orientation.subsingleton_of_base_card_le (C : T.Cylinder) (o : T.Orientation d)
    (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) : Subsingleton (C.Orientation o) :=
  ⟨fun ε ε' => ε.eq_of_base_card_le ε' hT⟩

/-- **A triangulated cylinder over a triangulated oriented manifold has at most one
orientation.**  If the triangulated space is locally Euclidean of dimension `d`, as a closed
surface is for `d = 2`, then every triangulated cylinder over the triangulation, oriented in
dimension `d`, has at most one orientation: the state sum of the cylinder involves no choice of
signs. -/
theorem Orientation.subsingleton_of_chartedSpace [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    (C : T.Cylinder) (o : T.Orientation d) : Subsingleton (C.Orientation o) :=
  Orientation.subsingleton_of_base_card_le C o fun _ hs => T.card_le_of_chartedSpace hs

end Cylinder

end TriangulationB
