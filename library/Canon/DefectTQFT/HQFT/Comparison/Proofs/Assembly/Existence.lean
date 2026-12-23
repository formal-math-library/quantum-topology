/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Relation
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.Exists
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.PatternEnd
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism

/-!
# Exterior systems exist

If the triangles of a rim are a closed pattern on the frontier of the thickened graph, then every
filling into a path connected space has an exterior system with that rim.  The exterior is a
cobordism with the frontier as its incoming end, the mark is a triangulation of the surface read
backwards, and the system is that of the pattern.

## Main definitions

* `FurtherProofs.HQFTComparison.GraphRim.frontierFace`: the triangles in the frontier.

## Main results

* `FieldTheoryResults.DeltaSurface.IsClosedPattern.comp_homeomorph`: closed patterns follow
  homeomorphisms.
* `FurtherProofs.HQFTComparison.nonempty_exteriorSystem`: exterior systems exist.
-/

open Set Function Topology CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT HQFTExterior
open scoped Manifold ContDiff

universe w w' v' v u v₁ u₁

noncomputable section

/-- A closed pattern goes to one along a homeomorphism. -/
theorem FieldTheoryResults.DeltaSurface.IsClosedPattern.comp_homeomorph {n : ℕ} {A A' : Type}
    [TopologicalSpace A] [TopologicalSpace A'] {tri : Fin n → C(stdSimplex ℝ (Fin 3), A)}
    {positive : Fin n → Bool} {mate : Fin n × Fin 3 → Fin n × Fin 3}
    (h : FieldTheoryResults.DeltaSurface.IsClosedPattern tri positive mate) (e : A ≃ₜ A') :
    FieldTheoryResults.DeltaSurface.IsClosedPattern (fun i => (e : C(A, A')).comp (tri i)) positive mate where
  mate_mate := h.mate_mate
  mate_ne := h.mate_ne
  tri_edge a q := congrArg e (h.tri_edge a q)
  direction := h.direction
  glued z z' hz := h.glued z z' (e.injective hz)
  surjective p :=
    let ⟨i, y, hy⟩ := h.surjective (e.symm p)
    ⟨i, y, (congrArg e hy).trans (e.apply_symm_apply p)⟩

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}

/-- The triangles of a rim in the frontier of the thickened graph. -/
def GraphRim.frontierFace {P : Filling S φ} (r : GraphRim P R) (i : Fin r.card) :
    C(stdSimplex ℝ (Fin 3), frontier (graphBody P.graph)) :=
  ⟨fun q => ⟨r.face i q, r.face_mem i q⟩, (r.face i).continuous.subtype_mk _⟩

/-- **Exterior systems exist**: a rim whose triangles are a closed pattern on the frontier has
one. -/
theorem nonempty_exteriorSystem [PathConnectedSpace X] {P : Filling S φ} (r : GraphRim P R)
    (h : ∃ positive mate,
      FieldTheoryResults.DeltaSurface.IsClosedPattern r.frontierFace positive mate) :
    Nonempty (ExteriorSystem r) := by
  classical
  obtain ⟨positive, mate, h⟩ := h
  obtain ⟨D⟩ := nonempty_exteriorData P
  let V := cobordismBordism D.cob
  have hin : ∀ m, V.inEnd m = D.cob.incl₀ m := cobordismBordism_inCollar D.cob
  have hout : ∀ m, V.outEnd m = D.cob.incl₁ m := cobordismBordism_outCollar D.cob
  have hend : ∀ i q, D.place (V.inEnd (D.endHomeomorph.symm (r.frontierFace i q))) = r.face i q :=
    fun i q => (congrArg D.place (hin _)).trans
      (congrArg Subtype.val (D.endHomeomorph.apply_symm_apply (r.frontierFace i q)))
  obtain ⟨τ'⟩ := nonempty_orderedTriangulation (toClosedSurface D.cob.xBase₁)
  obtain ⟨U, hU, hUo, hUf⟩ :=
    exists_system_of_closedPattern V (h.comp_homeomorph D.endHomeomorph.symm) τ'
  let T : TriangulationB D.cob.xBase₁.M := FieldTheoryResults.Orbifold.reversed τ'.toTriangulation
  let mark : Mark x D.cob.xBase₁ :=
    { T := T
      isOfClass := τ'.isOfClass.reindex Fin.revPerm
      path := fun v => PathConnectedSpace.somePath _ x }
  obtain ⟨H⟩ := D.charMap_homotopic
  let path : ∀ p, Path (D.cob.charMap p) x := fun p =>
    if hp : ∃ v, D.cob.incl₁ (mark.T.vertex v) = p then
      (mark.path hp.choose).cast (congrArg D.cob.charMap hp.choose_spec.symm) rfl
    else if hq : D.place p ∈ P.graph.supportᶜ then
      (H.toHomotopy.evalAt ⟨p, hq⟩).trans (r.path ⟨D.place p, hq⟩)
    else PathConnectedSpace.somePath _ x
  refine ⟨{
    exterior := D
    mark := mark
    system := U
    isGlued := hU
    isOriented := hUo
    freeFaces_eq := ?_
    homotopy := H
    path := path
    path_rim := ?_
    path_mark := ?_ }⟩
  · refine hUf.trans (congrArg₂ (· ∪ ·) (Set.ext fun f => ⟨?_, ?_⟩) (congrArg range
      (funext fun t => funext fun q => hout _)))
    · rintro ⟨i, rfl⟩
      exact ⟨i, hend i⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, funext fun q => D.isClosedEmbedding.injective ((hend i q).trans (hi q).symm)⟩
  · intro i l p hp
    have hne : ¬∃ v, D.cob.incl₁ (mark.T.vertex v) = p := fun ⟨v, hv⟩ => by
      have e : D.place p ∈ D.place '' range D.cob.incl₀ := by
        rw [D.image_incl₀, hp]
        exact r.face_mem i _
      obtain ⟨_, ⟨m, rfl⟩, hm⟩ := e
      exact inEnd_ne_outEnd V m (mark.T.vertex v) ((hin m).trans
        ((D.isClosedEmbedding.injective hm).trans (hv.symm.trans (hout _).symm)))
    have hq : D.place p ∈ P.graph.supportᶜ := p.2
    have e : path p = (H.toHomotopy.evalAt p).trans (r.path ⟨D.place p, p.2⟩) :=
      (dif_neg hne).trans (dif_pos hq)
    exact e ▸ Path.Homotopic.refl _
  · intro v
    have hex : ∃ w, D.cob.incl₁ (mark.T.vertex w) = D.cob.incl₁ (mark.T.vertex v) := ⟨v, rfl⟩
    have key : ∀ w (e : D.cob.incl₁ (mark.T.vertex w) = D.cob.incl₁ (mark.T.vertex v)),
        ((mark.path w).cast (congrArg D.cob.charMap e.symm) rfl).Homotopic (mark.path v) := by
      intro w e
      obtain rfl := TriangulationB.vertex_injective _ (D.cob.isClosedEmbedding₁.injective e)
      exact Path.Homotopic.refl _
    simp only [path, dif_pos hex]
    exact key hex.choose hex.choose_spec

end FurtherProofs.HQFTComparison

end
