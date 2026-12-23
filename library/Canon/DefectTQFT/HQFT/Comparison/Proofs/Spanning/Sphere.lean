/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TuraevViro.Projection
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SphereBall
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SpherePrismValue
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.MarkValue

/-!
# Related vectors span on the sphere

The cylinder over a sphere with a tetrahedral mark has a filling of rank one, so the space of the
sphere is at most a line.  The ball with the empty graph has an exterior system with a vector
different from zero; it is the value of fillings of the ball, so the projection of the mark fixes
it, and it spans.

## Main results

* `FurtherProofs.HQFTComparison.exists_forall_eq_smul_sphere`: the space of a sphere is at most
  a line.
* `FurtherProofs.HQFTComparison.markProj_vector_ne_zero`: vectors of exterior systems with
  empty inner end are not lost.
* `FurtherProofs.HQFTComparison.span_rimRelated_sphere`: the related vectors span.
-/

open Set Function Metric CategoryTheory MonoidalCategory TensorCat Matrix HQFT HQFT.StateSum
  DefectTQFT DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT HQFTExterior
  SkeinStructure.GraphBasis
open scoped Manifold ContDiff

universe w w' v' v u v₁ u₁

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S' : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (hγ : γ.IsGFusion k) {n : G → ℕ}
  {S : ∀ a, Fin (n a) → C} (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
  (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0)
  (L : TransportLaws.{0} φ (Reps.ofFamily hγ n S hS))
  (U : UnionLaws.{0} φ (Reps.ofFamily hγ n S hS))

/-- A projected colouring is zero exactly when the projection of the mark kills it. -/
theorem markProj_eq_zero_iff {M : XManifold.{0} X x 2} (m : Mark x M)
    (v : m.Col φ (Reps.ofFamily hγ n S hS) → k) :
    (L.kernel U).markProj m v = 0 ↔ m.idem φ (Reps.ofFamily hγ n S hS) *ᵥ v = 0 := by
  classical
  rw [← map_zero ((L.kernel U).markProj m), (L.kernel U).markProj_eq_iff m v 0]
  change actMatrix φ _ _ m m *ᵥ v = actMatrix φ _ _ m m *ᵥ (0 : m.Col φ (Reps.ofFamily hγ n S hS) →
      k) ↔ _
  rw [L.actMatrix_refl, mulVec_zero]

/-- A filling of rank one between a mark and itself leaves at most a line. -/
theorem exists_markProj_eq_smul {M : XManifold.{0} X x 2} (m : Mark x M)
    (F : HQFT.StateSum.Filling M.cylinderCobordism m m)
    (u v : m.Col φ (Reps.ofFamily hγ n S hS) → k)
    (huv : ∀ c₀ c₁, cylValue φ (Reps.ofFamily hγ n S hS) F c₁ c₀ = u c₁ * v c₀)
    (w : m.Col φ (Reps.ofFamily hγ n S hS) → k) :
    ∃ a : k, (L.kernel U).markProj m w = a • (L.kernel U).markProj m u := by
  classical
  let R := Reps.ofFamily hγ n S hS
  refine ⟨∑ c, v c * (m.idem φ R *ᵥ w) c, ?_⟩
  refine Eq.trans ?_ (map_smul ((L.kernel U).markProj m) _ u)
  refine ((L.kernel U).markProj_eq_iff m _ _).2 ?_
  change actMatrix φ R _ m m *ᵥ w = actMatrix φ R _ m m *ᵥ _
  rw [L.actMatrix_refl]
  have hidem : m.idem φ R = m.idem φ R * cylValue φ R F * m.idem φ R :=
    (L.cylMatrix_self m).symm.trans (L.cylMatrix_eq _)
  conv_lhs => rw [hidem]
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine congrArg (m.idem φ R *ᵥ ·) (funext fun c₁ => ?_)
  refine Eq.trans ?_ (Finset.sum_mul _ _ _).symm
  exact Finset.sum_congr rfl fun c₀ _ => (congrArg (· * _) (huv c₀ c₁)).trans (by ring)

include hD in
/-- **The space of a sphere is at most a line.** -/
theorem exists_forall_eq_smul_sphere [PathConnectedSpace X] {M : XManifold.{0} X x 2}
    (d : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.M) :
    ∃ y₀ : (L.kernel U).theory.space M, ∀ y, ∃ a : k, y = a • y₀ := by
  classical
  let f : (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization ≃ₜ M.M :=
    (Manifold.sphereTriangulation 2).toHomeomorph.trans d.toHomeomorph
  have hC : (tetrahedralSurface f).IsOfClass (𝓡 2) 1 :=
    (SphereModel.isOfClass_sphereTriangulation 2).map_diffeomorph d
  let η : ∀ v, Path (M.charMap ((tetrahedralSurface f).vertex v)) x := fun v =>
    PathConnectedSpace.somePath _ x
  let m : Mark x M := ⟨tetrahedralSurface f, hC, η⟩
  set R := Reps.ofFamily hγ n S hS
  obtain ⟨Z, ε, hε, p, hp₀, hp₁, rfl⟩ := exists_prismFilling f hC η
  obtain ⟨u, v, huv⟩ := exists_value_eq_mul φ hγ hS hD f hC η ε hε p hp₀ hp₁
  refine ⟨(L.kernel U).markProj m u, fun y => ?_⟩
  obtain ⟨w, rfl⟩ := (L.kernel U).markProj_surjective m y
  exact exists_markProj_eq_smul hγ hS L U m (prismFilling f hC η ε hε p hp₀ hp₁) u v huv w

variable {rim : ∀ P : Filling S' φ, GraphRim P (Reps.ofFamily hγ n S hS)}

open scoped Classical in
include hD in
/-- **A vector of an exterior system with empty inner end that is not zero is not lost in the
space**: it is fixed by the projection of the mark. -/
theorem markProj_vector_ne_zero [Nonempty (Reps.ofFamily hγ n S hS).Label] {P : Filling S' φ}
    (E : ExteriorSystem (rim P)) (h₀ : IsEmpty E.exterior.cob.xBase₀.M)
    (hE : ∃ c, E.vector c ≠ 0) : (L.kernel U).markProj E.mark E.vector ≠ 0 := by
  let R := Reps.ofFamily hγ n S hS
  let W := E.exterior.cob
  let a : Mark x W.xBase₀ := (L.kernel U).mark W.xBase₀
  have : IsEmpty (Fin a.T.numVertices) := ⟨fun v => h₀.false (a.T.vertex v)⟩
  let i : a.Col φ R := (a.nonempty_unique_col φ R h₀).some.default
  -- the rim has no triangles and its weight is a constant
  have hfr : frontier (graphBody P.graph) = ∅ := by
    rw [← E.exterior.image_incl₀, image_eq_empty]
    exact range_eq_empty_iff.2 h₀
  have hcard : IsEmpty (Fin (rim P).card) :=
    ⟨fun j => by simpa [hfr] using (rim P).face_mem j (stdSimplex.vertex 0)⟩
  obtain ⟨χ₀⟩ : Nonempty (P.bare.W → R.Label) := inferInstance
  have hw : ∀ χ s, (rim P).weight χ s = (rim P).weight χ₀ fun _ => 0 := fun χ s =>
    (rim P).isRimFunctional_weight (fun q hq => by simp [hfr] at hq)
      (fun q hq => by simp [hfr] at hq)
  have hfree : FieldTheoryResults.Orbifold.freeFaces E.system = markFaces a E.mark := by
    rw [E.freeFaces_eq]
    refine congrArg (· ∪ _) ?_
    rw [range_eq_empty_iff.2 ⟨fun t => h₀.false (t.toSingular (stdSimplex.vertex 0))⟩]
    exact eq_empty_iff_forall_notMem.2 fun g ⟨j, _⟩ => hcard.false j
  -- the vector is a multiple of the value of every filling
  have key : ∀ (F : HQFT.StateSum.Filling W a E.mark) (c : E.mark.Col φ R),
      E.vector c = (rim P).weight χ₀ (fun _ => 0) *
        (F.value φ R c i * gradedWeight hS a.T (a.colEquivGraded hγ hS
          (α := fun e => (a.deg φ e.1.1 e.1.2)⁻¹) (fun _ => (inv_inv _).symm) i)) := by
    intro F c
    refine Eq.trans ?_ (congrArg _ (systemSumWith_markFrozen φ hγ hS (W := W) (m₀ := a)
      (m₁ := E.mark) rfl hD E.path (fun v => isEmptyElim v) (fun v => ⟨rfl, E.path_mark v⟩)
      E.isGlued E.isOriented hfree F i c))
    rw [ExteriorSystem.vector, systemSumWith, systemSumWith, mul_left_comm]
    refine congrArg _ ?_
    rw [StateSum.mul_assignSum]
    refine StateSum.assignSum_congr fun χ _ _ => ?_
    rw [mul_left_comm]
    refine congrArg _ ?_
    rw [StateSum.mul_assignSum]
    refine StateSum.assignSum_congr fun s _ _ => ?_
    rw [hw, markFrozen, ExteriorSystem.markIndicator, ← mul_assoc]
    congr 2
    split_ifs with h₁ h₂ h₂
    exacts [rfl, absurd ⟨h₁, fun e => isEmptyElim e.1.1, fun t => isEmptyElim t.1.1⟩ h₂,
      absurd h₂.1 h₁, rfl]
  have hgw := gradedWeight_ne_zero hS hγ hD a.T (a.colEquivGraded hγ hS
    (α := fun e => (a.deg φ e.1.1 e.1.2)⁻¹) (fun _ => (inv_inv _).symm) i)
  obtain ⟨F⟩ := L.nonempty W a E.mark
  obtain ⟨F', hF'⟩ := L.exists_value_eq_pow_mul F 5
  obtain ⟨c, hc⟩ := hE
  have hfix : E.mark.idem φ R *ᵥ E.vector = E.vector := by
    funext b
    rw [key F' b, hF', Matrix.mul_apply, ← Mark.idem, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [key F j]; ring
  intro h
  rw [markProj_eq_zero_iff hγ hS L U, hfix] at h
  exact hc (congrFun h c)

include hD in
/-- **The related vectors span on every X-sphere.** -/
theorem span_rimRelated_sphere [Nonempty (Reps.ofFamily hγ n S hS).Label]
    (hrim : IsNaturalRim rim) (hX : IsEilenbergMacLaneOneB G X) (M : XManifold.{0} X x 2)
    (e : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (Model.surface 0).carrier)
    (he : M.orientation.IsPreserving
      (SphereCobordism.ofOrientation (Model.surface 0).orientation) e)
    {p : M.M} (hp : p ∈ M.basepoints) (hM : M.basepoints = {p}) :
    Submodule.span k {y | ∃ (P : Filling S' φ) (z : (L.kernel U).theory.space P.surface)
      (f : P.surface.XHomeomorph M),
        RimRelated rim L U P z ∧ y = (L.kernel U).theory.act f z} = ⊤ := by
  have : PathConnectedSpace X := hX.1
  obtain ⟨d₀⟩ := nonempty_diffeomorph_sphere_surface
  obtain ⟨y₀, hy₀⟩ := exists_forall_eq_smul_sphere hγ hS hD L U (M := M) (d₀.trans e.symm)
  obtain ⟨P, f, E, h₀, hE⟩ := exists_sphereExterior hγ hD hrim hX M e he hp hM
  let y₁ := (L.kernel U).theory.act f ((L.kernel U).theory.act E.exterior.toSurface
    ((L.kernel U).markProj E.mark E.vector))
  have h₁ : y₁ ≠ 0 := fun h => markProj_vector_ne_zero hγ hS hD L U E h₀ hE
    ((LinearEquiv.map_eq_zero_iff _).1 ((LinearEquiv.map_eq_zero_iff _).1 h))
  refine Submodule.eq_top_iff'.2 fun y => ?_
  obtain ⟨a, rfl⟩ := hy₀ y
  obtain ⟨b, hb⟩ := hy₀ y₁
  have hb0 : b ≠ 0 := fun h => h₁ (by rw [hb, h, zero_smul])
  rw [show a • y₀ = (a * b⁻¹) • y₁ by rw [hb, smul_smul, mul_assoc, inv_mul_cancel₀ hb0, mul_one]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨P, _, f, ⟨E, rfl⟩, rfl⟩)

end FurtherProofs.HQFTComparison

end
