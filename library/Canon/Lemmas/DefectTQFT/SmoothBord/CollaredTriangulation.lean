/-
Triangulations of decorated bordisms with cylinders at the ends.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Equivalence
import Canon.Lemmas.OrientedStratified.Labelled.Laws

/-!
# Triangulations with cylinders at the ends

A bordism of complexes that triangulates a stratified bordism still does so with a cylinder attached
at each end.  Its ends are then those of cylinders, so it is a decorated bordism as soon as it is
modelled on the defect data at the vertices in the interior.

## Main results

* `DefectTQFT.Prebordism.IsTriangulation.exists_collared`
* `DefectTQFT.Prebordism.IsTriangulation.exists_defectBordism`
-/

noncomputable section

universe u

namespace DefectTQFT

open OrientedStratified StratifiedComplex

namespace Prebordism

section Links

variable {n : ℕ} {D : DefectData.{u} n} {M N P : DefectObj D}

/-- Off its outgoing end the first part of a composite keeps its links. -/
theorem link_comp_left {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds) (hV : V.HasEnds)
    {v : ℕ} (hv : v ∈ W.complex.vertices) (ho : v ∉ W.outMap '' N.complex.vertices) :
    (W.comp V).complex.link (3 * v) = (W.complex.link v).map (3 * ·) := by
  have hC : 3 * v ∉ ((prism N.complex).map (collarMap W V)).vertices := fun hm => by
    obtain ⟨w, hw, he⟩ := mem_vertices_collar hW hV hm
    rcases he with he | he | he <;> try omega
    exact ho ⟨w, hw, by omega⟩
  have hB : 3 * v ∉ (V.complex.map (3 * · + 2)).vertices := fun hm => by
    have := mod_of_mem_map_three_add_two hm
    omega
  rw [comp_complex, link_union, link_union, link_eq_empty hC, link_eq_empty hB, union_empty,
    union_empty]
  exact link_map (injOn_three _) hv

/-- Off its incoming end the second part of a composite keeps its links. -/
theorem link_comp_right {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds) (hV : V.HasEnds)
    {v : ℕ} (hv : v ∈ V.complex.vertices) (hi : v ∉ V.inMap '' N.complex.vertices) :
    (W.comp V).complex.link (3 * v + 2) = (V.complex.link v).map (3 * · + 2) := by
  have hC : 3 * v + 2 ∉ ((prism N.complex).map (collarMap W V)).vertices := fun hm => by
    obtain ⟨w, hw, he⟩ := mem_vertices_collar hW hV hm
    rcases he with he | he | he <;> try omega
    exact hi ⟨w, hw, by omega⟩
  have hA : 3 * v + 2 ∉ (W.complex.map (3 * ·)).vertices := fun hm => by
    have := mod_of_mem_map_three hm
    omega
  rw [comp_complex, link_union, link_union, link_eq_empty hC, link_eq_empty hA, union_empty,
    StratifiedComplex.empty_union]
  exact link_map (f := (3 * · + 2)) (injOn_three_add_two _) hv

/-- A composite has at its incoming end the cones of its first part. -/
theorem cone_in_comp {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds) (hV : V.HasEnds)
    {v : ℕ} (hv : v ∈ M.complex.vertices) (h : EquivalentRel (M.complex.link v).faces
      (W.complex.link (W.inMap v), W.inMap) (M.complex.endCone v (-1), (· + 1))) :
    EquivalentRel (M.complex.link v).faces
      ((W.comp V).complex.link ((W.comp V).inMap v), (W.comp V).inMap)
      (M.complex.endCone v (-1), (· + 1)) := by
  rw [show (W.comp V).inMap v = 3 * W.inMap v from rfl, link_comp_left hW hV
    (inMap_mem_vertices hW hv) (Set.disjoint_left.1 hW.disjoint_ends ⟨v, hv, rfl⟩)]
  exact h.map (injOn_three _)

/-- A composite has at its outgoing end the cones of its second part. -/
theorem cone_out_comp {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds) (hV : V.HasEnds)
    {v : ℕ} (hv : v ∈ P.complex.vertices) (h : EquivalentRel (P.complex.link v).faces
      (V.complex.link (V.outMap v), V.outMap) (P.complex.endCone v 1, (· + 1))) :
    EquivalentRel (P.complex.link v).faces
      ((W.comp V).complex.link ((W.comp V).outMap v), (W.comp V).outMap)
      (P.complex.endCone v 1, (· + 1)) := by
  rw [show (W.comp V).outMap v = 3 * V.outMap v + 2 from rfl, link_comp_right hW hV
    (outMap_mem_vertices hV hv) (Set.disjoint_right.1 hV.disjoint_ends ⟨v, hv, rfl⟩)]
  exact h.map (f := (3 * · + 2)) (injOn_three_add_two _)

/-- With cylinders at its ends a bordism is decorated as soon as it is modelled at the other
vertices. -/
theorem isDecorated_collared {W : Prebordism M N} (hW : W.HasEnds)
    (h : ∀ v ∈ W.collared.complex.vertices, v ∉ W.collared.inMap '' M.complex.vertices →
      v ∉ W.collared.outMap '' N.complex.vertices →
        IsModelledAt D.adjacency W.collared.complex v) : W.collared.IsDecorated where
  toHasEnds := ((hasEnds_cylinder M).comp hW).comp (hasEnds_cylinder N)
  isModelled := h
  cone_in _ hv := cone_in_comp ((hasEnds_cylinder M).comp hW) (hasEnds_cylinder N) hv
    (cone_in_comp (hasEnds_cylinder M) hW hv (cone_in_cylinder M hv))
  cone_out _ hv := cone_out_comp ((hasEnds_cylinder M).comp hW) (hasEnds_cylinder N) hv
    (cone_out_cylinder N hv)

end Links

variable {n : ℕ} {D : DefectData.{u} (n + 1)} {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label}
  {M N : DefectObj D} {X Y : DecoratedClosed F} {a : M.complex.Space ≃ₜ X.carrier}
  {b : N.complex.Space ≃ₜ Y.carrier} {B : DecoratedBord X Y}

/-- With a cylinder attached at each end the complex triangulates the same bordism. -/
theorem IsTriangulation.exists_collared {W : Prebordism M N} (hW : W.HasEnds)
    (ha : IsLabelledTriangulation M.complex X.strat X.label a)
    (hb : IsLabelledTriangulation N.complex Y.strat Y.label b)
    {h : W.complex.Space ≃ₜ B.carrier} (ht : W.IsTriangulation B.toLabelledBord a b h) :
    ∃ k, W.collared.IsTriangulation B.toLabelledBord a b k := by
  obtain ⟨k, hk⟩ := exists_isTriangulation_cylinder ha
  obtain ⟨l, hl⟩ := exists_isTriangulation_cylinder hb
  have hX := (DecoratedBord.cylinder X).mem_stratum
  have hY := (DecoratedBord.cylinder Y).mem_stratum
  obtain ⟨f, hf⟩ := hk.comp (hasEnds_cylinder M) hW hX B.mem_stratum hX ha ht
  obtain ⟨g, hg⟩ := hf.comp ((hasEnds_cylinder M).comp hW) (hasEnds_cylinder N)
    (((DecoratedBord.cylinder X).comp (.cylinder X)).comp B).mem_stratum hY hY hb hl
  have E := LabelledBord.equiv_equivalence (M := X.toLabelledClosed) (N := Y.toLabelledClosed)
  exact hg.of_equiv (E.trans (LabelledBord.comp_cylinder _) (E.trans (LabelledBord.comp_cylinder _)
    (E.trans (LabelledBord.comp_congr (LabelledBord.cylinder_comp _) (E.refl B.toLabelledBord))
      (LabelledBord.cylinder_comp B.toLabelledBord))))

/-- A vertex off the two ends triangulates a point of the interior. -/
theorem IsTriangulation.vertex_mem_interior {W : Prebordism M N} {h : W.complex.Space ≃ₜ B.carrier}
    (ht : W.IsTriangulation B.toLabelledBord a b h) {x : W.complex.Space}
    {v : ℕ} (hx : x.1 = Pi.single v 1) (hi : v ∉ W.inMap '' M.complex.vertices)
    (ho : v ∉ W.outMap '' N.complex.vertices) : h x ∈ B.strat.interior := by
  have hv : x.1 v ≠ 0 := by simp [hx]
  have key : ∀ (f : ℕ → ℕ) (P : StratifiedComplex D.Label 1) (z : ℕ → ℝ),
      x.1 = markPoint f P.vertexFinset z → v ∈ f '' P.vertices := fun f P z hz => by
    rw [hz, markPoint] at hv
    obtain ⟨u, hu, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    exact ⟨u, mem_vertexFinset.1 (Finset.mem_filter.1 hu).1, (Finset.mem_filter.1 hu).2⟩
  by_contra hn
  rcases B.boundary_eq.subset hn with ⟨y, hy⟩ | ⟨y, hy⟩
  · refine hi (key _ _ (a.symm y).1 (Eq.trans ?_ (ht.symm_in (a.symm y))))
    rw [a.apply_symm_apply]
    exact congrArg Subtype.val (h.eq_symm_apply.2 hy.symm)
  · refine ho (key _ _ (b.symm y).1 (Eq.trans ?_ (ht.symm_out (b.symm y))))
    rw [b.apply_symm_apply]
    exact congrArg Subtype.val (h.eq_symm_apply.2 hy.symm)

/-- **Triangulating bordisms of complexes are decorated.**  If the complexes that triangulate a
bordism are modelled on the defect data at the vertices in its interior, then the bordism has a
triangulation by a decorated bordism as soon as it has one. -/
theorem IsTriangulation.exists_defectBordism {W : Prebordism M N} (hW : W.HasEnds)
    (ha : IsLabelledTriangulation M.complex X.strat X.label a)
    (hb : IsLabelledTriangulation N.complex Y.strat Y.label b)
    (hloc : ∀ (V : StratifiedComplex D.Label 0) (k : V.Space ≃ₜ B.carrier),
      V.IsLabelledTriangulation B.strat B.label k → ∀ (x : V.Space) (v : ℕ), x.1 = Pi.single v 1 →
        k x ∈ B.strat.interior → IsModelledAt D.adjacency V v)
    {h : W.complex.Space ≃ₜ B.carrier} (ht : W.IsTriangulation B.toLabelledBord a b h) :
    ∃ (V : DefectBordism M N) (k : _), V.toPrebordism.IsTriangulation B.toLabelledBord a b k := by
  obtain ⟨k, hk⟩ := ht.exists_collared hW ha hb
  have hd : W.collared.IsDecorated := isDecorated_collared hW fun v hv hi ho =>
    hloc _ k hk.toIsLabelledTriangulation ⟨_, single_mem_points hv⟩ v rfl
      (hk.vertex_mem_interior rfl hi ho)
  exact ⟨⟨_, _, _, hd.injOn_in, hd.injOn_out, hd.label_in, hd.label_out, hd.disjoint_ends,
    hd.isModelled, hd.cone_in, hd.cone_out⟩, k, hk⟩

end Prebordism

end DefectTQFT
