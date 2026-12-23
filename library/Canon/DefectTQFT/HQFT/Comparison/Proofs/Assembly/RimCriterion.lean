/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Relation

/-!
# Related vectors from natural rims

If the exterior systems of a natural choice of rims exist, give vectors that follow gluings and
unions and split on closed pieces, span on connected surfaces and have the surgery values, the
fillings have related vectors.

## Main results

* `FurtherProofs.HQFTComparison.ExteriorSystem.vector_of_isEmpty`: no points give the value one.
* `FurtherProofs.HQFTComparison.hasRelatedVectors_of_rim`: the criterion.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT FieldTheoryResults.HQFTUnique
open scoped Manifold TensorProduct

universe w w' v' v u v₁ u₁

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ} [Nonempty R.Label]
  {rim : ∀ P : Filling S φ, GraphRim P R}

/-- **The exterior systems of a filling without points have the value one.** -/
theorem ExteriorSystem.vector_of_isEmpty (hrim : IsNaturalRim rim) (P : Filling S φ)
    (hW : IsEmpty P.bare.W) (E : ExteriorSystem (rim P)) (c : E.mark.Col φ R) :
    E.vector c = 1 := by
  classical
  have hE : IsEmpty E.exterior.cob.W := ⟨fun p => hW.false (E.exterior.place p)⟩
  have hcard : IsEmpty (Fin E.system.card) :=
    ⟨fun t => hE.false (E.system.cell t (stdSimplex.vertex 0))⟩
  have hM : IsEmpty E.exterior.cob.xBase₁.M :=
    ⟨fun m => hE.false (E.exterior.cob.incl₁ m)⟩
  have hv : E.system.vertexPoints = ∅ := Finset.eq_empty_of_isEmpty _
  have he : E.system.edgeCentres = ∅ := Finset.eq_empty_of_isEmpty _
  have hf : E.system.faceCentres = ∅ := Finset.eq_empty_of_isEmpty _
  have hi : ∀ χ s, E.markIndicator c χ s = 1 := fun χ s => if_pos
    ⟨fun e => isEmptyElim (E.mark.T.vertex e.1.1 : E.exterior.cob.xBase₁.M),
      fun t => isEmptyElim (E.mark.T.vertex t.1.1 : E.exterior.cob.xBase₁.M)⟩
  simp [ExteriorSystem.vector, systemSumWith, hv, he, hf, hi, hrim.weight_empty P hW,
    StateSum.assignSum]

variable [RightRigidCategory B] [PivotalCategoryB B] {Δ : k}
  (L : TransportLaws.{0} φ R) (U : UnionLaws.{0} φ R)

/-- **Related vectors from natural rims.** -/
theorem hasRelatedVectors_of_rim (hrim : IsNaturalRim rim)
    (hexists : ∀ P : Filling S φ, Nonempty (ExteriorSystem (rim P)))
    (hspan : ∀ M : XManifold.{0} X x 2, ConnectedSpace M.M → Submodule.span k
      {y | ∃ (P : Filling S φ) (z : (L.kernel U).theory.space P.surface)
        (e : P.surface.XHomeomorph M),
        RimRelated rim L U P z ∧ y = (L.kernel U).theory.act e z} = ⊤)
    (hglue : ∀ (P : Filling S φ) (W : XCobordism.{0} X x 2) (Q : Filling S φ)
      (f : P.surface.XHomeomorph W.xBase₀)
      (g : XCobordism.Gluing P.bare (W.map (ContinuousMap.const X PUnit.unit) rfl) Q.bare
        (P.attachIso W f))
      (e : W.xBase₁.XHomeomorph Q.surface) (F : P.GraphImage Q g.j₀),
      (∀ m, e.toDiffeomorph m = g.base₁.toDiffeomorph m) → Function.Bijective F.index →
      (∀ w h, Q.map ⟨g.j₁ w, h⟩ = W.charMap w) →
      ∀ y, RimRelated rim L U P y → RimRelated rim L U Q
        ((L.kernel U).theory.act e ((L.kernel U).theory.τ W ((L.kernel U).theory.act f y))))
    (hunion : ∀ (P P' Q : Filling S φ) (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
      (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
      (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j),
      (∀ m, D₁.i m = D₀.base₁.i m) → (∀ m, D₁.j m = D₀.base₁.j m) →
      IsCompl (range F.index) (range F'.index) →
      ∀ y y', RimRelated rim L U P y → RimRelated rim L U P' y' →
        RimRelated rim L U Q (((L.kernel U).theory.tensorIso D₁).symm (y ⊗ₜ y')))
    (hsplit : ∀ (P P' Q : Filling S φ) (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
      (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
      (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j),
      IsEmpty P.surface.M → IsEmpty P'.surface.M →
      (∀ m, D₁.i m = D₀.base₁.i m) → (∀ m, D₁.j m = D₀.base₁.j m) →
      IsCompl (range F.index) (range F'.index) → ∀ y, RimRelated rim L U Q y →
      ∃ z z', RimRelated rim L U P z ∧ RimRelated rim L U P' z' ∧
        (L.kernel U).theory.tensorIso D₁ y = z ⊗ₜ z')
    (hvalue : ∀ P : Filling S φ, IsEmpty P.surface.M → ConnectedSpace P.bare.W →
      Nonempty (SurgeryPresentation P) ∧
        ∀ (E : ExteriorSystem (rim P)) (c : E.mark.Col φ R) (Q : SurgeryPresentation P)
          (N : G → ℕ) (Rep : ∀ a, Fin (N a) → B)
          (hR : ∀ a, S.grading.IsRepresentativeSimples k a (Rep a)),
          E.vector c = Q.value Δ N Rep fun a => (hR a).mem) :
    HasRelatedVectors S Δ φ (L.kernel U).theory := by
  classical
  have hex : ∀ P, ∃ y, RimRelated rim L U P y := fun P =>
    let ⟨E⟩ := hexists P
    ⟨_, E, rfl⟩
  have hval : ∀ (P : Filling S φ) (h : IsEmpty P.surface.M) (E : ExteriorSystem (rim P)),
      ∃ c : E.mark.Col φ R, (L.kernel U).theory.unitIso P.surface h
        ((L.kernel U).theory.act E.exterior.toSurface ((L.kernel U).markProj E.mark E.vector)) =
          E.vector c := by
    intro P h E
    have hM : IsEmpty E.exterior.cob.xBase₁.M :=
      E.exterior.toSurface.toDiffeomorph.toEquiv.isEmpty
    exact ⟨⟨fun e => isEmptyElim (E.mark.T.vertex e.1.1 : E.exterior.cob.xBase₁.M),
      fun t => isEmptyElim (E.mark.T.vertex t.1.1 : E.exterior.cob.xBase₁.M)⟩,
      unitIso_act_markProj L U _ hM h _ _ _⟩
  have hone : ∀ (P : Filling S φ) (h : IsEmpty P.surface.M), IsEmpty P.bare.W →
      ∀ y, RimRelated rim L U P y → (L.kernel U).theory.unitIso P.surface h y = 1 := by
    rintro P h hW _ ⟨E, rfl⟩
    obtain ⟨c, hc⟩ := hval P h E
    exact hc.trans (E.vector_of_isEmpty hrim P hW c)
  refine ⟨RimRelated rim L U, hex, span_related_eq_top_of_connected _ hex hunion hone hspan,
    hglue, hunion, hsplit, hone, fun P h hc => ⟨(hvalue P h hc).1, ?_⟩⟩
  rintro Q N Rep hR _ ⟨E, rfl⟩
  obtain ⟨c, hc'⟩ := hval P h E
  exact hc'.trans ((hvalue P h hc).2 E c Q N Rep hR)

end FurtherProofs.HQFTComparison

end
