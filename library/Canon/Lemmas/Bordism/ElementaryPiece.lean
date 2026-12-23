/-
The components of an elementary bordism: one piece and annuli.
-/
import Canon.Lemmas.Bordism.GenusZero
import Canon.Lemmas.Bordism.SurfaceType

/-!
# The components of an elementary bordism

An elementary bordism is the disjoint union of a cylinder and a piece - a disc, a cap, a pair of
pants or a reversed pair of pants - with relabelled incoming end, marked at a point of the piece
(`BordismB.IsElementaryModel`).

* `BordismB.IsElementaryModel.exists_piece`: the component of the marked point is a surface of
  genus zero with `k` boundary circles; every other component is an annulus which contains
  exactly one circle of the outgoing end; the component of the marked point contains no circle
  of the outgoing end (the cap), exactly one (the disc and the pair of pants), or exactly two,
  and then `k = 3` (the reversed pair of pants).

The proof reads the components off the disjoint union: the components of a disjoint union are
those of its summands (`BordismB.mk_inl_eq_mk_inl_iff`, `BordismB.mk_inr_eq_mk_inr_iff`,
`BordismB.mk_inl_ne_mk_inr`), the piece is connected (`BordismB.IsElementaryPiece.connectedSpace`),
and each component of the cylinder is an annulus with one circle at its outgoing end
(`BordismB.isOfType_fibre_sum_cylinder_of_ne`, `BordismB.existsUnique_compOut_sum_cylinder`).
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

namespace BordismB

open ClosedOrientedManifold

variable {M L : ClosedOrientedManifold 1}

/-! ### The components of a disjoint union -/

/-- Two points of the first summand of a disjoint union lie in the same component of the union
exactly when they lie in the same component of the summand. -/
theorem mk_inl_eq_mk_inl_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b : X} :
    (ConnectedComponents.mk (Sum.inl a) : ConnectedComponents (X ⊕ Y)) =
      ConnectedComponents.mk (Sum.inl b) ↔
      (ConnectedComponents.mk a : ConnectedComponents X) = ConnectedComponents.mk b := by
  rw [← (ConnectedComponents.equivSum X Y).apply_eq_iff_eq, ConnectedComponents.equivSum_mk_inl,
    ConnectedComponents.equivSum_mk_inl, Sum.inl.injEq]

/-- Two points of the second summand of a disjoint union lie in the same component of the union
exactly when they lie in the same component of the summand. -/
theorem mk_inr_eq_mk_inr_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b : Y} :
    (ConnectedComponents.mk (Sum.inr a) : ConnectedComponents (X ⊕ Y)) =
      ConnectedComponents.mk (Sum.inr b) ↔
      (ConnectedComponents.mk a : ConnectedComponents Y) = ConnectedComponents.mk b := by
  rw [← (ConnectedComponents.equivSum X Y).apply_eq_iff_eq, ConnectedComponents.equivSum_mk_inr,
    ConnectedComponents.equivSum_mk_inr, Sum.inr.injEq]

/-- A point of the first summand and a point of the second summand of a disjoint union lie in
different components. -/
theorem mk_inl_ne_mk_inr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (a : X)
    (b : Y) : (ConnectedComponents.mk (Sum.inl a) : ConnectedComponents (X ⊕ Y)) ≠
      ConnectedComponents.mk (Sum.inr b) := fun h => by
  have h' := congrArg (ConnectedComponents.equivSum X Y) h
  rw [ConnectedComponents.equivSum_mk_inl, ConnectedComponents.equivSum_mk_inr] at h'
  exact Sum.inl_ne_inr h'

/-! ### The disjoint union of a cylinder and a connected piece -/

section Piece

variable {M₁ S L₀ : ClosedOrientedManifold 1} (P : BordismB S L₀)
  (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (M₁.sum S).carrier)
  (hφ : M.orientation.Preserves (M₁.sum S).orientation φ)

/-- In the disjoint union of a cylinder and a connected bordism `P`, with its incoming end
relabelled, a circle of the outgoing end lies in the component of `P` exactly when it is a
circle of the outgoing end of `P`. -/
theorem compOut_sum_cylinder_eq_iff [ConnectedSpace P.carrier] (pP : P.carrier)
    (e : ConnectedComponents (M₁.sum L₀).carrier) :
    (((cylinder M₁).sum P).relabelIn φ hφ).compOut e = ConnectedComponents.mk (Sum.inr pP) ↔
      ∃ y : L₀.carrier, e =
        (ConnectedComponents.mk (Sum.inr y) : ConnectedComponents (M₁.sum L₀).carrier) := by
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe e
  rcases z with x | y
  · refine ⟨fun h => absurd h (mk_inl_ne_mk_inr _ _), ?_⟩
    rintro ⟨y, hy⟩
    exact absurd hy (mk_inl_ne_mk_inr _ _)
  · exact ⟨fun _ => ⟨y, rfl⟩, fun _ => mk_inr_eq_mk_inr_iff.2 (Subsingleton.elim _ _)⟩

/-- In the disjoint union of a cylinder and a connected bordism `P`, with its incoming end
relabelled, every component other than that of `P` contains exactly one circle of the outgoing
end. -/
theorem existsUnique_compOut_sum_cylinder [ConnectedSpace P.carrier] (pP : P.carrier)
    {u : ConnectedComponents (((cylinder M₁).sum P).relabelIn φ hφ).carrier}
    (hu : u ≠ ConnectedComponents.mk (Sum.inr pP)) :
    ∃! e, (((cylinder M₁).sum P).relabelIn φ hφ).compOut e = u := by
  have hbij : Bijective (cylinder M₁).compOut :=
    bijective_compOut_ofDiffeo (Diffeomorph.refl (𝓡 1) M₁.carrier ∞)
      (Manifold.Orientation.Preserves.id _)
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe u
  rcases z with w | p
  · obtain ⟨c', hc'⟩ := hbij.2 (ConnectedComponents.mk w)
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c'
    refine ⟨ConnectedComponents.mk (Sum.inl x), mk_inl_eq_mk_inl_iff.2 hc', fun e' he' => ?_⟩
    obtain ⟨z', rfl⟩ := ConnectedComponents.surjective_coe e'
    rcases z' with x' | y'
    · have h1 : (cylinder M₁).compOut (ConnectedComponents.mk x') =
          (cylinder M₁).compOut (ConnectedComponents.mk x) :=
        (mk_inl_eq_mk_inl_iff.1 he').trans hc'.symm
      exact mk_inl_eq_mk_inl_iff.2 (hbij.1 h1)
    · exact absurd he'.symm (mk_inl_ne_mk_inr _ _)
  · exact absurd (mk_inr_eq_mk_inr_iff.2 (Subsingleton.elim _ _)) hu

/-- In the disjoint union of a cylinder and a connected bordism `P`, the components other than
that of `P` are annuli. -/
theorem isOfType_fibre_sum_cylinder_of_ne [ConnectedSpace P.carrier] (pP : P.carrier)
    {u : ConnectedComponents (((cylinder M₁).sum P).relabelIn φ hφ).carrier}
    (hu : u ≠ ConnectedComponents.mk (Sum.inr pP)) :
    Surface.IsOfType ↥(ConnectedComponents.mk ⁻¹' {u} :
      Set (((cylinder M₁).sum P).relabelIn φ hφ).carrier) 0 2 0 := by
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe u
  rcases z with w | p
  · have hset : (ConnectedComponents.mk ⁻¹' {(ConnectedComponents.mk (Sum.inl w) :
        ConnectedComponents ((cylinder M₁).carrier ⊕ P.carrier))} :
        Set ((cylinder M₁).carrier ⊕ P.carrier)) =
        Sum.inl '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk w}) := by
      ext x
      rcases x with w' | p'
      · simp only [mem_preimage, mem_singleton_iff, mk_inl_eq_mk_inl_iff, mem_image,
          Sum.inl.injEq, exists_eq_right]
      · simp only [mem_preimage, mem_singleton_iff, mem_image, reduceCtorEq, and_false,
          exists_false, iff_false]
        exact fun h => mk_inl_ne_mk_inr w p' h.symm
    obtain ⟨e⟩ := nonempty_homeomorph_fibre_of_homeomorph_prod (X := (cylinder M₁).carrier) M₁
      (cylinderDiffeomorph M₁).toHomeomorph (ConnectedComponents.mk w)
    exact Surface.isOfType_cylinder.of_homeomorph ((e.symm.trans
      (Topology.IsEmbedding.inl.homeomorphImage _)).trans (Homeomorph.setCongr hset.symm))
  · exact absurd (mk_inr_eq_mk_inr_iff.2 (Subsingleton.elim _ _)) hu

/-- In the disjoint union of a cylinder and a connected bordism `P`, the component of `P` has
the type of `P`. -/
theorem isOfType_fibre_sum_cylinder [ConnectedSpace P.carrier] (pP : P.carrier)
    {g n p : ℕ} (hP : Surface.IsOfType P.carrier g n p) :
    Surface.IsOfType ↥(ConnectedComponents.mk ⁻¹' {(ConnectedComponents.mk (Sum.inr pP) :
      ConnectedComponents (((cylinder M₁).sum P).relabelIn φ hφ).carrier)} :
      Set (((cylinder M₁).sum P).relabelIn φ hφ).carrier) g n p := by
  have hset : (ConnectedComponents.mk ⁻¹' {(ConnectedComponents.mk (Sum.inr pP) :
      ConnectedComponents ((cylinder M₁).carrier ⊕ P.carrier))} :
      Set ((cylinder M₁).carrier ⊕ P.carrier)) = range Sum.inr := by
    ext x
    rcases x with w' | p'
    · simp only [mem_preimage, mem_singleton_iff, mem_range, reduceCtorEq, exists_false,
        iff_false]
      exact mk_inl_ne_mk_inr w' pP
    · simp only [mem_preimage, mem_singleton_iff, mem_range, Sum.inr.injEq, exists_eq,
        iff_true]
      exact mk_inr_eq_mk_inr_iff.2 (Subsingleton.elim _ _)
  exact hP.of_homeomorph
    ((Topology.IsEmbedding.inr.toHomeomorph).trans (Homeomorph.setCongr hset.symm))

end Piece

/-- The elementary pieces are connected. -/
theorem IsElementaryPiece.connectedSpace {ε₁ ε₂ : ℝ} {S L₀ : ClosedOrientedManifold 1}
    {P : BordismB S L₀} (h : IsElementaryPiece ε₁ ε₂ P) : ConnectedSpace P.carrier := by
  cases h
  exacts [connectedSpace_disc, connectedSpace_cap, connectedSpace_pants, connectedSpace_copants]

/-- **The components of an elementary bordism.**  The component of the marked point is a surface
of genus zero with `k` boundary circles; every other component is an annulus which contains
exactly one circle of the outgoing end; and the component of the marked point contains no circle
of the outgoing end, or exactly one, or exactly two, in which case `k = 3`. -/
theorem IsElementaryModel.exists_piece {ε₁ ε₂ : ℝ} {E : BordismB M L} {pE : E.carrier}
    (hE : IsElementaryModel ε₁ ε₂ E pE) :
    ∃ k : ℕ,
      Surface.IsOfType ↥(ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk pE} : Set E.carrier)
        0 k 0 ∧
      (∀ u : ConnectedComponents E.carrier, u ≠ ConnectedComponents.mk pE →
        Surface.IsOfType ↥(ConnectedComponents.mk ⁻¹' {u} : Set E.carrier) 0 2 0 ∧
          ∃! e, E.compOut e = u) ∧
      ((∀ e, E.compOut e ≠ ConnectedComponents.mk pE) ∨
        (∃ e₀, ∀ e, E.compOut e = ConnectedComponents.mk pE ↔ e = e₀) ∨
        (k = 3 ∧ ∃ e₁ e₂, e₁ ≠ e₂ ∧
          ∀ e, E.compOut e = ConnectedComponents.mk pE ↔ e = e₁ ∨ e = e₂)) := by
  obtain ⟨hP, φ, hφ, pP⟩ := hE
  have hconn := hP.connectedSpace
  have hcirc := connectedSpace_circle
  have hother := fun u hu => And.intro (isOfType_fibre_sum_cylinder_of_ne _ φ hφ pP (u := u) hu)
    (existsUnique_compOut_sum_cylinder _ φ hφ pP (u := u) hu)
  have hiff := compOut_sum_cylinder_eq_iff _ φ hφ pP
  cases hP with
  | disc =>
    refine ⟨1, isOfType_fibre_sum_cylinder _ φ hφ pP isOfType_disc, hother,
      Or.inr (Or.inl ⟨ConnectedComponents.mk (Sum.inr (1 : Circle)), fun e => ?_⟩)⟩
    refine (hiff e).trans ⟨?_, fun h => ⟨(1 : Circle), h⟩⟩
    rintro ⟨y, rfl⟩
    exact mk_inr_eq_mk_inr_iff.2 (Subsingleton.elim _ _)
  | cap =>
    refine ⟨1, isOfType_fibre_sum_cylinder _ φ hφ pP isOfType_cap, hother, Or.inl fun e he => ?_⟩
    obtain ⟨y, -⟩ := (hiff e).1 he
    exact y.elim
  | pants =>
    refine ⟨3, isOfType_fibre_sum_cylinder _ φ hφ pP isOfType_pants, hother,
      Or.inr (Or.inl ⟨ConnectedComponents.mk (Sum.inr (1 : Circle)), fun e => ?_⟩)⟩
    refine (hiff e).trans ⟨?_, fun h => ⟨(1 : Circle), h⟩⟩
    rintro ⟨y, rfl⟩
    exact mk_inr_eq_mk_inr_iff.2 (Subsingleton.elim _ _)
  | copants =>
    refine ⟨3, isOfType_fibre_sum_cylinder _ φ hφ pP isOfType_copants, hother,
      Or.inr (Or.inr ⟨rfl, ConnectedComponents.mk (Sum.inr (Sum.inl (1 : Circle))),
        ConnectedComponents.mk (Sum.inr (Sum.inr (1 : Circle))), fun h =>
          mk_inl_ne_mk_inr _ _ (mk_inr_eq_mk_inr_iff.1 h), fun e => ?_⟩)⟩
    refine (hiff e).trans ⟨?_, ?_⟩
    · rintro ⟨y | y, rfl⟩
      · exact Or.inl (mk_inr_eq_mk_inr_iff.2
          (mk_inl_eq_mk_inl_iff.2 (Subsingleton.elim _ _)))
      · exact Or.inr (mk_inr_eq_mk_inr_iff.2
          (mk_inr_eq_mk_inr_iff.2 (Subsingleton.elim _ _)))
    · rintro (h | h)
      · exact ⟨Sum.inl (1 : Circle), h⟩
      · exact ⟨Sum.inr (1 : Circle), h⟩

end BordismB
