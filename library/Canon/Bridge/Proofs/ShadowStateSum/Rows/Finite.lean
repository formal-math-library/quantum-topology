import Canon.Bridge.Proofs.ShadowStateSum.Rows.Germs

/-!
# The row of a triangulated shadow is finite

A finite triangulation has finitely many germs, edges, vertices and triangles, and so its row has
finitely many blocks and pairs of sides.

## Main results

* `Canon.ShadowRow.finite_rowBlock`, `Canon.ShadowRow.finite_threeJoint`,
  `Canon.ShadowRow.finite_triangle`: the index types are finite.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) (hK : IsSpineComplex T)
include hK

/-- The points of the faces are finitely many. -/
theorem finite_points : {v : E | ∃ s ∈ T.faces, v ∈ s}.Finite :=
  (hK.finite.biUnion fun s _ ↦ s.finite_toSet).subset fun _ ⟨_, hs, hv⟩ ↦ Set.mem_biUnion hs hv

theorem finite_triangle : Finite (Triangle T) :=
  (hK.finite.subset (t := {t | t ∈ T.faces ∧ t.card = 3}) fun _ h ↦ h.1).to_subtype

theorem finite_edgePairs (p : E → E → Prop)
    (h : ∀ v y, p v y → ∃ s ∈ T.faces, v ∈ s ∧ y ∈ s) : Finite {e : E × E // p e.1 e.2} :=
  (((finite_points hK).prod (finite_points hK)).subset (t := {e : E × E | p e.1 e.2}) fun e he ↦ by
    obtain ⟨s, hs, h1, h2⟩ := h e.1 e.2 he
    exact ⟨⟨s, hs, h1⟩, s, hs, h2⟩).to_subtype

omit hK [DecidableEq E] in
theorem exists_face_of_isSingularEdge {v y : E} (h : T.IsSingularEdge v y) :
    ∃ s ∈ T.faces, v ∈ s ∧ y ∈ s := by
  obtain ⟨t, ht, -, h1, h2⟩ := Set.encard_pos.1 (lt_of_lt_of_le (by norm_num) h.2)
  exact ⟨t, ht, h1, h2⟩

theorem finite_germ : Finite (Germ T) :=
  finite_edgePairs hK _ fun _ _ h ↦ exists_face_of_isSingularEdge h

theorem finite_firstEnds : Finite (FirstEnds F) :=
  finite_edgePairs hK (fun v y ↦ T.IsSingularEdge v y ∧ F.isFirst v y)
    fun _ _ h ↦ exists_face_of_isSingularEdge h.1

theorem finite_regularEdge : Finite (RegularEdge T) :=
  finite_edgePairs hK (fun v y ↦ IsRegularEdge T v y ∧ WellOrderingRel v y)
    fun v y h ↦ ⟨{v, y}, h.1.2.1, by simp, by simp⟩

theorem finite_discVertex : Finite (DiscVertex T) :=
  ((finite_points hK).subset (t := {v | T.branches v = ∅ ∧ ∃ x, IsRegularEdge T v x})
    fun v ⟨_, x, hx⟩ ↦ ⟨{v, x}, hx.2.1, by simp⟩).to_subtype

theorem finite_vertexOfValence (n : ℕ) (hn : n ≠ 0) :
    Finite {v : E // (T.branches v).ncard = n} :=
  ((finite_points hK).subset (t := {v | (T.branches v).ncard = n}) fun v hv ↦ by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := T.branches v) (hv ▸ hn)
    obtain ⟨s, hs, h1, -⟩ := exists_face_of_isSingularEdge hx
    exact ⟨s, hs, h1⟩).to_subtype

theorem finite_rowBlock : Finite (RowBlock ε F) := by
  have := finite_germ hK
  have := finite_discVertex hK
  have : Finite (PairVertex T) := finite_vertexOfValence hK 2 (by decide)
  have : Finite (TrueVertex T) := finite_vertexOfValence hK 4 (by decide)
  refine Finite.of_surjective (α := PairVertex T ⊕ TrueVertex T × Fin 3 ⊕
    (Σ g : Germ T, Fin (germSteps ε F g.1.1 g.1.2).length) ⊕
    (Σ s : Sector ε F, Fin (sectorLength ε s.1.1.1.1 (sectorStart ε F s) - 1)) ⊕
    (Σ v : DiscVertex T, Fin (discLength ε v.1 - 2)))
    (Sum.elim .pairCore (Sum.elim (fun p ↦ .trueCore p.1 p.2) (Sum.elim (fun p ↦ .step p.1 p.2)
      (Sum.elim (fun p ↦ .sector p.1 p.2) fun p ↦ .disc p.1 p.2)))) ?_
  rintro (v | ⟨v, p⟩ | ⟨g, j⟩ | ⟨s, i⟩ | ⟨v, i⟩)
  exacts [⟨.inl v, rfl⟩, ⟨.inr (.inl (v, p)), rfl⟩, ⟨.inr (.inr (.inl ⟨g, j⟩)), rfl⟩,
    ⟨.inr (.inr (.inr (.inl ⟨s, i⟩))), rfl⟩, ⟨.inr (.inr (.inr (.inr ⟨v, i⟩))), rfl⟩]

theorem finite_threeJoint : Finite (ThreeJoint ε F) := by
  have := finite_germ hK
  have := finite_firstEnds F hK
  have : Finite (TrueVertex T) := finite_vertexOfValence hK 4 (by decide)
  refine Finite.of_surjective (α := FirstEnds F ⊕
    (Σ g : Germ T, Fin (germSteps ε F g.1.1 g.1.2).length) ⊕ TrueVertex T × Bool)
    (Sum.elim .edge (Sum.elim (fun p ↦ .step p.1 p.2) fun p ↦ .core p.1 p.2)) ?_
  rintro (e | ⟨g, j⟩ | ⟨v, b⟩)
  exacts [⟨.inl e, rfl⟩, ⟨.inr (.inl ⟨g, j⟩), rfl⟩, ⟨.inr (.inr (v, b)), rfl⟩]

theorem finite_twoJoint : Finite (TwoJoint ε F) := by
  have := finite_germ hK
  have := finite_discVertex hK
  have := finite_regularEdge hK
  refine Finite.of_surjective (α := RegularEdge T ⊕
    (Σ s : Sector ε F, Fin (sectorLength ε s.1.1.1.1 (sectorStart ε F s) - 1)) ⊕
    (Σ v : DiscVertex T, Fin (discLength ε v.1 - 3)))
    (Sum.elim .edge (Sum.elim (fun p ↦ .sector p.1 p.2) fun p ↦ .disc p.1 p.2)) ?_
  rintro (e | ⟨s, i⟩ | ⟨v, i⟩)
  exacts [⟨.inl e, rfl⟩, ⟨.inr (.inl ⟨s, i⟩), rfl⟩, ⟨.inr (.inr ⟨v, i⟩), rfl⟩]

end Canon.ShadowRow
