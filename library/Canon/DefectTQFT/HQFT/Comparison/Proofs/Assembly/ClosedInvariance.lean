/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.ClosedSystem
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Exists
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimInvarianceFree

/-!
# The vector of a closed filling on any system with the rim of its coupons

The free faces of the exterior system of a closed filling are the triangles on the sheets of the
coupons, a closed pattern on the incoming end.  So every glued oriented system with these free
faces has the sum that gives the vector, in every gauge that is trivial at their vertices.

## Main results

* `FurtherProofs.HQFTComparison.ExteriorSystem.systemSumWith_congr_gauge`: the equality of the
  sums for a rim that is a closed pattern.
* `FurtherProofs.HQFTComparison.vector_graphRim_eq_systemSumWith`: the vector.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior HQFTExterior
open FieldTheoryResults.Orbifold (endsMap faceMapping)
open scoped Manifold ContDiff

universe w w' v' v u v₁ u₁

noncomputable section

namespace FurtherProofs.HQFTComparison

section Rim

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ} [Nonempty R.Label]
  {r : GraphRim P R}

/-- **Without a surface every system with the rim has the sum of the exterior system**, in any
gauge that is trivial at the vertices of the rim. -/
theorem ExteriorSystem.systemSumWith_congr_gauge (E : ExteriorSystem r)
    (hM : IsEmpty P.surface.M) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hr : ∃ positive mate,
      FieldTheoryResults.DeltaSurface.IsClosedPattern r.frontierFace positive mate)
    {T : TetraSystem E.exterior.cob.W ((𝓡∂ (2 + 1)).boundary E.exterior.cob.W)}
    (hT : T.IsGlued) (hor : T.IsOriented E.exterior.cob.orientation.toOrientation)
    (hF : FieldTheoryResults.Orbifold.freeFaces E.system = FieldTheoryResults.Orbifold.freeFaces T)
    (m : E.exterior.cob.W → G)
    (hm : ∀ f ∈ FieldTheoryResults.Orbifold.freeFaces E.system, ∀ v, m (f (stdSimplex.vertex v)) = 1)
    {Φ : (E.exterior.cob.W → R.Label) → (E.exterior.cob.W → ℕ) → k}
    (hΦ : IsRimFunctional ((𝓡∂ (2 + 1)).boundary E.exterior.cob.W) Φ) :
    systemSumWith (holonomyDegree φ E.exterior.cob.charMap E.path) E.system R.gp R.gn
        R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) Φ =
      systemSumWith ((holonomyDegree φ E.exterior.cob.charMap E.path).gauge m) T R.gp R.gn
        R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) Φ := by
  obtain ⟨positive, mate, hr⟩ := hr
  let V := cobordismBordism E.exterior.cob
  have hE : IsEmpty E.exterior.cob.xBase₁.M :=
    E.exterior.toSurface.toDiffeomorph.toEquiv.isEmpty
  have : IsEmpty (toClosedSurface E.exterior.cob.xBase₁).carrier := hE
  let a : frontier (graphBody P.graph) ≃ₜ
      (toClosedSurface E.exterior.cob.xBase₀).carrier ⊕
        (toClosedSurface E.exterior.cob.xBase₁).carrier :=
    E.exterior.endHomeomorph.symm.trans (Homeomorph.sumEmpty _ _).symm
  have hend : ∀ i q, E.exterior.place (endsMap V (a (r.frontierFace i q))) = r.face i q :=
    fun i q => (congrArg E.exterior.place (cobordismBordism_inCollar E.exterior.cob _)).trans
      (congrArg Subtype.val (E.exterior.endHomeomorph.apply_symm_apply (r.frontierFace i q)))
  have hfree : FieldTheoryResults.Orbifold.freeFaces E.system =
      range fun i => endsMap V ∘ (a : C(_, _)).comp (r.frontierFace i) := by
    refine E.freeFaces_eq.trans (Set.ext fun f => ⟨?_, ?_⟩)
    · rintro (⟨i, hi⟩ | ⟨t, -⟩)
      · exact ⟨i, funext fun q =>
          E.exterior.isClosedEmbedding.injective ((hend i q).trans (hi q).symm)⟩
      · exact isEmptyElim (t.toSingular (stdSimplex.vertex 0) : E.exterior.cob.xBase₁.M)
    · rintro ⟨i, rfl⟩
      exact Or.inl ⟨i, hend i⟩
  exact systemSumWith_congr_freeFaces V φ R hγ hc (hr.comp_homeomorph a) E.isGlued E.isOriented
    hT hor hfree (hF ▸ hfree) E.exterior.cob.charMap E.path m
    (fun b hb v => hm _ ⟨b, hb, rfl⟩ v) hΦ

end Rim

open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C] {γ : Grading G C}
  {hγ : γ.IsGFusion k} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A}
  [Nonempty R.Label]
  {P : Filling (Crossing.structure' hγ.anchor cr) φ}

/-- **The vector of a closed filling on any system with the rim of its coupons.** -/
theorem vector_graphRim_eq_systemSumWith (E : ExteriorSystem (graphRim hγ R dec P))
    (hM : IsEmpty P.surface.M) (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {M : Type} [TopologicalSpace M] {B' : Set M} (T : TetraSystem M B') (hT : T.IsGlued)
    (e : M ≃ₜ E.exterior.cob.W) (he : e '' B' = (𝓡∂ (2 + 1)).boundary E.exterior.cob.W)
    (hor : (T.map e he).IsOriented E.exterior.cob.orientation.toOrientation)
    (hfree : ∀ g : stdSimplex ℝ (Fin 3) → M, g ∈ FieldTheoryResults.Orbifold.freeFaces T ↔
      ∃ i : RimIndex P.graph, ∀ q, E.exterior.place (e (g q)) = rimFace P.graph i q)
    (m : M → G) (hm : ∀ g ∈ FieldTheoryResults.Orbifold.freeFaces T, ∀ v, m (g (stdSimplex.vertex v)) = 1)
    (c : E.mark.Col φ R) :
    E.vector c = systemSumWith
      ((holonomyDegree φ (E.exterior.cob.charMap.comp (e : C(M, E.exterior.cob.W)))
        fun p => E.path (e p)).gauge m) T R.gp R.gn R.labelsOfDegree
      (fun a b e => Finset.range (R.rank a b e)) R.weight
      (PivotalCategoryB.categoryDim k (R.S 1)) fun χ s =>
        rimWeight hγ R dec P (extend (E.exterior.place ∘ e) χ fun _ => Classical.arbitrary R.Label)
          (extend (E.exterior.place ∘ e) s fun _ => 0) :=
  E.vector_eq_systemSumWith hM
    (fun _ m' hT' hor' hF hm' _ hΦ => E.systemSumWith_congr_gauge hM hγ hc
      (exists_isClosedPattern_rim P.graph (Fintype.equivFin (RimIndex P.graph)).symm _
        fun _ _ => rfl) hT' hor' hF m' hm' hΦ)
    T hT e he hor
    (fun g => (hfree g).trans
      ⟨fun ⟨i, hi⟩ => let ⟨i', hi'⟩ := exists_graphRim_face_eq hγ R dec P i
        ⟨i', fun q => (hi q).trans (DFunLike.congr_fun hi' q).symm⟩,
      fun ⟨_, hi⟩ => ⟨_, hi⟩⟩) m hm c

end FurtherProofs.HQFTComparison

end
