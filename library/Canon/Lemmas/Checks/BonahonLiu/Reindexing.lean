/-
Re-indexing of the components of an ideal triangulation of a surface.
-/
import Canon.Lemmas.FareySet.FlipExistence
import Canon.Lemmas.FareySet.IsotopyInvariance

/-!
# Re-indexing an ideal triangulation of a surface

Bonahon and Liu (page 18) let a permutation `α` act on the isotopy classes of indexed ideal
triangulations `λ` of a surface: the component of `αλ` of index `i` is the component of `λ` of
index `α i`.  In `FareySet.IdealTriangulation.reindex` the isotopy class is recorded by labelled
pairs of cusps of the universal cover.  Here the two are compared on the surface.

## Main definitions and statements

* `Checks.BonahonLiu.Records`: a labelling of the pairs of cusps records an ideal triangulation of
  the surface.
* `Checks.BonahonLiu.eq_reindex_iff`: the triangulations recorded by `T.reindex α` are those which
  are isotopic to one with the components `α i` of a triangulation recorded by `T`.
-/

open Filter Topology

namespace Checks.BonahonLiu

open FareySet FareySet.IdealTriangulation

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {ι : Type*}

/-- The labelled pairs of cusps `T` *record* the ideal triangulation `T₀` of the surface: the
faces of `T₀` lift to the universal cover, and the lifts run into the cusps of the labelled
pairs. -/
def Records (T : FareySet.IdealTriangulation G p cusp ι) {n : ℕ}
    (T₀ : Surface.IdealTriangulation S (Fin n) ι) : Prop :=
  ∃ π : C × C × C → Fin n × Fin 3,
    IsCornerMap G T.label T₀.side π ∧ HasFaceLifts p cusp T.label T₀ π

/-- Every isotopy class has a representative. -/
theorem exists_records (T : FareySet.IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι), Records T T₀ := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4, h5⟩ := T.exists_surface
  exact ⟨n, T₀, π, ⟨h1, h2, h3, h4⟩, h5⟩

/-- If `T` records the ideal triangulation `T₀`, then `T.reindex α` records the ideal triangulation
with the same components, the one of index `α i` now having the index `i`. -/
theorem Records.reindex {T : FareySet.IdealTriangulation G p cusp ι} {n : ℕ}
    {T₀ : Surface.IdealTriangulation S (Fin n) ι} (h : Records T T₀) (α : Equiv.Perm ι) :
    Records (T.reindex α) (T₀.relabel α.symm) := by
  obtain ⟨π, ⟨h1, h2, h3, h4⟩, h5⟩ := h
  have hcor : ∀ v x y : C, IsCorner (T.reindex α).label v x y ↔ IsCorner T.label v x y :=
    fun v x y => by simp only [IsCorner, FareySet.IdealTriangulation.reindex, Option.isSome_map]
  refine ⟨π, ⟨fun v x y hc => ?_, fun v x y hc => h2 v x y ((hcor v x y).1 hc), fun c => ?_,
    fun v x y v' x' y' hc hc' => h4 v x y v' x' y' ((hcor v x y).1 hc) ((hcor v' x' y').1 hc')⟩,
    fun v x y hc => ?_⟩
  · change (T.label s(v, x)).map α.symm = _
    rw [h1 v x y ((hcor v x y).1 hc)]
    rfl
  · obtain ⟨v, x, y, hc, e⟩ := h3 c
    exact ⟨v, x, y, (hcor v x y).2 hc, e⟩
  · exact h5 v x y ((hcor v x y).1 hc)

/-- **Agreement with the page.**  Let `T` record the ideal triangulation `λ` of the surface.  Then
`T.reindex α` is the only class that records an ideal triangulation whose component of index `i`
is the component of `λ` of index `α i`, for all `i`. -/
theorem eq_reindex_iff [T2Space S] [LocallyCompactSpace S] [LocallyConnectedSpace S]
    {T T' : FareySet.IdealTriangulation G p cusp ι} (α : Equiv.Perm ι) {n : ℕ}
    {T₀ : Surface.IdealTriangulation S (Fin n) ι} (h : Records T T₀) :
    T' = T.reindex α ↔ ∃ (m : ℕ) (T₁ : Surface.IdealTriangulation S (Fin m) ι),
      Records T' T₁ ∧ ∀ i, T₁.edgeSet i = T₀.edgeSet (α i) := by
  constructor
  · rintro rfl
    refine ⟨n, T₀.relabel α.symm, h.reindex α, fun i => ?_⟩
    rw [← T₀.relabel_edgeSet α.symm (α i), α.symm_apply_apply]
  · rintro ⟨m, T₁, ⟨π', hπ', hL'⟩, he⟩
    obtain ⟨π, hπ, hL⟩ := h
    have hiso : T₀.IsIsotopic T₁ α.symm := by
      refine ⟨Homeomorph.refl S,
        ⟨ContinuousMap.HomotopyWith.refl _ (Homeomorph.refl S).isHomeomorph⟩, fun e => ?_⟩
      rw [he, α.apply_symm_apply]
      exact Set.image_id _
    refine ext_label (funext fun s => ?_)
    exact label_eq_map_of_isIsotopic T.isQuotientCoveringMap T.disjoint_cusp T.map_smul_cusp
      T.tendsto_cusp (fun l hl hc ht => T.exists_le_cusp l hl ht hc)
      ⟨T.label_smul, T.exists_smul_eq, T.label_eq_none_of_isDiag, T.not_crosses, T.finite_crosses,
        T.exists_crosses, T.exists_three⟩
      ⟨T'.label_smul, T'.exists_smul_eq, T'.label_eq_none_of_isDiag, T'.not_crosses,
        T'.finite_crosses, T'.exists_crosses, T'.exists_three⟩ hπ hπ' hL hL' hiso s

end Checks.BonahonLiu
