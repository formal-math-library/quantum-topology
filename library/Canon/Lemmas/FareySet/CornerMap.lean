import Canon.FareySet.IdealTriangulation

/-!
# Maps of corners onto the faces of a triangulated surface

A labelling of the pairs of cusps of a Farey set lies over an ideal triangulation `T₀` of a space
`S` when the corners of its lifted faces can be mapped onto the corners of the faces of `T₀` so
that sides go to sides with the same index, consecutive corners go to consecutive corners, and
two corners have the same image exactly when an element of the group carries one to the other.
This is the combinatorial part of the last law of `FareySet.IdealTriangulation`, which adds that
the faces of `T₀` lift to the universal cover and run into the cusps named by the corners.  It
is the form in which the combinatorial lemmas of the library use the surface.

## Main definitions

* `FareySet.IdealTriangulation.HasCornerMap S G label`: the lifted faces of the labelling modulo
  the group are the faces of an ideal triangulation of the space `S`.
* `FareySet.IdealTriangulation.withLabel`: the ideal triangulation given by another labelling
  that is a lift of a triangulation of the surface in the same universal cover.

## Main results

* `FareySet.IdealTriangulation.hasCornerMap`: the map of corners of an ideal triangulation.
-/

namespace FareySet

namespace IdealTriangulation

/-- The lifted faces of the labelling `label` modulo the group `G` are the faces of an ideal
triangulation of the space `S`: there are an ideal triangulation `T₀` of `S` with `n` faces and
edges indexed by `ι`, and a map `π` from the corners of the lifted faces onto the corners
`(f, k)` of the faces of `T₀` (the vertex `k` of the face `f`, at which its side `k` starts),
such that the first side of a lifted corner is a lift of the edge on which the side `k` of `f`
lies, the next corner of a lifted face goes to `(f, k + 1)`, and two corners have the same image
exactly when an element of `G` maps one to the other. -/
def HasCornerMap (S : Type*) [TopologicalSpace S] (G : Type*) {C ι : Type*} [Group G]
    [CircularOrder C] [MulAction G C] (label : Sym2 C → Option ι) : Prop :=
  ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι) (π : C × C × C → Fin n × Fin 3),
    (∀ v x y : C, IsCorner label v x y →
      label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2)) ∧
    (∀ v x y : C, IsCorner label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1)) ∧
    (∀ c : Fin n × Fin 3, ∃ v x y : C, IsCorner label v x y ∧ π (v, x, y) = c) ∧
    ∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [MulAction G E] {p : E → S} {cusp : C → Filter E}
  {ι : Type*}

/-- The lift of an ideal triangulation of a surface to its universal cover gives a map of the
corners of the lifted faces onto the corners of the faces. -/
theorem IsLiftOfSurface.hasCornerMap {label : Sym2 C → Option ι}
    (h : IsLiftOfSurface G p cusp label) : HasCornerMap S G label := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4, -⟩ := h
  exact ⟨n, T₀, π, h1, h2, h3, h4⟩

variable [SimplyConnectedSpace E]

/-- The corners of the lifted faces of an ideal triangulation of a surface are mapped onto the
corners of the faces of an ideal triangulation of that surface. -/
theorem hasCornerMap (T : IdealTriangulation G p cusp ι) : HasCornerMap S G T.label :=
  T.exists_surface.hasCornerMap

/-- The ideal triangulation of the surface of `T`, in the same universal cover, given by another
family of labelled pairs of cusps: one that has the laws of the labelled pairs of the structure
and is the lift of an ideal triangulation of the surface.  The indices may be of another type. -/
def withLabel {ι' : Type*} (T : IdealTriangulation G p cusp ι') (label : Sym2 C → Option ι)
    (label_smul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (exists_smul_eq : ∀ (s t : Sym2 C) (i : ι), label s = some i → label t = some i →
      ∃ g : G, Sym2.map (fun x => g • x) s = t)
    (exists_label_eq : ∀ i : ι, ∃ s : Sym2 C, label s = some i)
    (label_eq_none_of_isDiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    (exists_surface : IsLiftOfSurface G p cusp label) : IdealTriangulation G p cusp ι where
  disjoint_cusp := T.disjoint_cusp
  cusp_neBot := T.cusp_neBot
  tendsto_cusp := T.tendsto_cusp
  exists_isPreconnected_cusp := T.exists_isPreconnected_cusp
  map_smul_cusp := T.map_smul_cusp
  exists_le_cusp := T.exists_le_cusp
  isQuotientCoveringMap := T.isQuotientCoveringMap
  exists_disc := T.exists_disc
  eq_one_of_smul_eq := T.eq_one_of_smul_eq
  eq_one_of_pow_eq_one := T.eq_one_of_pow_eq_one
  btw_smul := T.btw_smul
  label := label
  label_smul := label_smul
  exists_smul_eq := exists_smul_eq
  exists_label_eq := exists_label_eq
  label_eq_none_of_isDiag := label_eq_none_of_isDiag
  not_crosses := not_crosses
  finite_crosses := finite_crosses
  exists_crosses := exists_crosses
  exists_three := T.exists_three
  exists_surface := exists_surface

end IdealTriangulation

end FareySet
