/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Relation
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Transport
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Gauge

/-!
# The vector of a closed filling on another system

Without a surface the vector of an exterior system is one number.  It is the sum of any system on
any space homeomorphic to the exterior that goes to a glued oriented system with the same rim, in
any gauge that is trivial at the vertices of the rim.

## Main results

* `FurtherProofs.HQFTComparison.ExteriorData.mem_boundary_iff`: without a surface the boundary
  of an exterior lies over the frontier of the thickened graph.
* `FurtherProofs.HQFTComparison.ExteriorSystem.vector_eq_systemSumWith`: the number.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT HQFTExterior
open scoped Manifold ContDiff

universe w w' v' v u v₁ u₁

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- **Without a surface the boundary of an exterior lies over the frontier of the thickened
graph.** -/
theorem ExteriorData.mem_boundary_iff (D : ExteriorData P) (hM : IsEmpty P.surface.M)
    (p : D.cob.W) : p ∈ (𝓡∂ (2 + 1)).boundary D.cob.W ↔
      D.place p ∈ frontier (graphBody P.graph) := by
  have : IsEmpty D.cob.xBase₁.M := D.toSurface.toDiffeomorph.toEquiv.isEmpty
  have h₁ : range D.cob.incl₁ = (∅ : Set D.cob.W) :=
    eq_empty_of_forall_notMem fun _ ⟨m, _⟩ => this.false m
  rw [← D.cob.range_union, h₁, union_empty, ← D.image_incl₀,
    D.isClosedEmbedding.injective.mem_set_image]

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ} [Nonempty R.Label]
  {r : GraphRim P R}

/-- **The vector of a closed filling on another system.** -/
theorem ExteriorSystem.vector_eq_systemSumWith (E : ExteriorSystem r) (hM : IsEmpty P.surface.M)
    (hD : ∀ (T₂ : TetraSystem E.exterior.cob.W ((𝓡∂ (2 + 1)).boundary E.exterior.cob.W))
      (m : E.exterior.cob.W → G), T₂.IsGlued →
      T₂.IsOriented E.exterior.cob.orientation.toOrientation →
      FieldTheoryResults.Orbifold.freeFaces E.system = FieldTheoryResults.Orbifold.freeFaces T₂ →
      (∀ f ∈ FieldTheoryResults.Orbifold.freeFaces E.system, ∀ v, m (f (stdSimplex.vertex v)) = 1) →
      ∀ Φ : (E.exterior.cob.W → R.Label) → (E.exterior.cob.W → ℕ) → k,
        IsRimFunctional ((𝓡∂ (2 + 1)).boundary E.exterior.cob.W) Φ →
        systemSumWith (holonomyDegree φ E.exterior.cob.charMap E.path) E.system R.gp R.gn
            R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
            (PivotalCategoryB.categoryDim k (R.S 1)) Φ =
          systemSumWith ((holonomyDegree φ E.exterior.cob.charMap E.path).gauge m) T₂ R.gp R.gn
            R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
            (PivotalCategoryB.categoryDim k (R.S 1)) Φ)
    {M : Type} [TopologicalSpace M] {B' : Set M} (T : TetraSystem M B') (hT : T.IsGlued)
    (e : M ≃ₜ E.exterior.cob.W) (he : e '' B' = (𝓡∂ (2 + 1)).boundary E.exterior.cob.W)
    (hor : (T.map e he).IsOriented E.exterior.cob.orientation.toOrientation)
    (hfree : ∀ g : stdSimplex ℝ (Fin 3) → M, g ∈ FieldTheoryResults.Orbifold.freeFaces T ↔
      ∃ i, ∀ q, E.exterior.place (e (g q)) = r.face i q)
    (m : M → G) (hm : ∀ g ∈ FieldTheoryResults.Orbifold.freeFaces T, ∀ v, m (g (stdSimplex.vertex v)) = 1)
    (c : E.mark.Col φ R) :
    E.vector c = systemSumWith
      ((holonomyDegree φ (E.exterior.cob.charMap.comp (e : C(M, E.exterior.cob.W)))
        fun p => E.path (e p)).gauge m) T R.gp R.gn R.labelsOfDegree
      (fun a b e => Finset.range (R.rank a b e)) R.weight
      (PivotalCategoryB.categoryDim k (R.S 1)) fun χ s =>
        r.weight (extend (E.exterior.place ∘ e) χ fun _ => Classical.arbitrary R.Label)
          (extend (E.exterior.place ∘ e) s fun _ => 0) := by
  classical
  have hE : IsEmpty E.exterior.cob.xBase₁.M := E.exterior.toSurface.toDiffeomorph.toEquiv.isEmpty
  have hone : ∀ χ s, E.markIndicator c χ s = 1 := fun χ s => if_pos
    ⟨fun a => isEmptyElim (E.mark.T.vertex a.1.1 : E.exterior.cob.xBase₁.M),
      fun t => isEmptyElim (E.mark.T.vertex t.1.1 : E.exterior.cob.xBase₁.M)⟩
  let Φ : (E.exterior.cob.W → R.Label) → (E.exterior.cob.W → ℕ) → k := fun χ s =>
    r.weight (extend E.exterior.place χ fun _ => Classical.arbitrary R.Label)
      (extend E.exterior.place s fun _ => 0)
  have hΦ : IsRimFunctional ((𝓡∂ (2 + 1)).boundary E.exterior.cob.W) Φ := by
    intro χ χ' s s' hχ hs
    refine r.isRimFunctional_weight ?_ ?_ <;>
    · intro y hy
      obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := E.exterior.image_incl₀.ge hy
      simp only [E.exterior.isClosedEmbedding.injective.extend_apply]
      first
        | exact hχ ((E.exterior.mem_boundary_iff hM _).2 hy)
        | exact hs ((E.exterior.mem_boundary_iff hM _).2 hy)
  have hmap : FieldTheoryResults.Orbifold.freeFaces (T.map e he) = _ :=
    freeFaces_map (T := T) (h := e) (hB := he)
  have hfaces : FieldTheoryResults.Orbifold.freeFaces E.system =
      FieldTheoryResults.Orbifold.freeFaces (T.map e he) := by
    rw [hmap, E.freeFaces_eq]
    ext f
    refine ⟨fun hf => ?_, ?_⟩
    · obtain ⟨i, hi⟩ | ⟨t, -⟩ := hf
      · exact ⟨e.symm ∘ f, (hfree _).2 ⟨i, fun q => by simpa using hi q⟩,
          funext fun q => e.apply_symm_apply (f q)⟩
      · exact isEmptyElim (t.toSingular (stdSimplex.vertex 0) : E.exterior.cob.xBase₁.M)
    · rintro ⟨g, hg, rfl⟩
      exact Or.inl ((hfree g).1 hg)
  have hm' : ∀ f ∈ FieldTheoryResults.Orbifold.freeFaces E.system, ∀ v,
      (m ∘ e.symm) (f (stdSimplex.vertex v)) = 1 := by
    intro f hf v
    rw [hfaces, hmap] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    simpa using hm g hg v
  have hvec : E.vector c = systemSumWith (holonomyDegree φ E.exterior.cob.charMap E.path) E.system
      R.gp R.gn R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
      (PivotalCategoryB.categoryDim k (R.S 1)) Φ := by
    simp only [ExteriorSystem.vector, hone, mul_one, Φ]
  rw [hvec, hD (T.map e he) (m ∘ e.symm) (isGlued_map T e he hT) hor hfaces hm' Φ hΦ]
  refine (systemSumWith_map T e he _ _ _ _ _ _ hT (ρ₁ := (holonomyDegree φ
      (E.exterior.cob.charMap.comp (e : C(M, E.exterior.cob.W))) fun p => E.path (e p)).gauge m)
      (fun {a b} p => ?_) Φ).trans ?_
  · simp only [PathDegree.gauge_deg, comp_apply, Homeomorph.symm_apply_apply]
    rfl
  · refine congrArg (systemSumWith _ T _ _ _ _ _ _) (funext fun χ => funext fun s => ?_)
    exact congrArg₂ r.weight
      (extend_comp_symm E.exterior.isClosedEmbedding.injective e.toEquiv χ _)
      (extend_comp_symm E.exterior.isClosedEmbedding.injective e.toEquiv s _)

end FurtherProofs.HQFTComparison

end
