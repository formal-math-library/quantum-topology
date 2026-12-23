/-
The manifold of a union of defect cobordisms.
-/
import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.DefectTQFT.Bord.TensorLaws
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.MarkedPieces
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.RealisedEquivalence
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.SumSpace

/-!
# The manifold of a union of defect cobordisms

A union of defect cobordisms between disjoint unions of their surfaces has, by a homeomorphism
that fixes the ends and preserves orientation at an interior point of every component, the
disjoint union of their manifolds as manifold.

## Main definitions and results

* `FieldTheoryResults.RTDefect.sumSurface`: a disjoint union of defect surfaces.
* `FieldTheoryResults.RTDefect.surfaceSpace_evenPoint`, `FieldTheoryResults.RTDefect.surfaceSpace_oddPoint`: its
  realisation on the summands.
* `FieldTheoryResults.RTDefect.exists_union_homeomorph`: the homeomorphism.
-/

open Set Function Topology DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect BordismB
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

variable {D : DefectData.{u} 3} {S T S' T' : DefectSurface D}

/-- The triangulated surface of two defect surfaces side by side, for a triangulation of it. -/
abbrev sumSurface (S T : DefectSurface D)
    (T₁ : TriangulationB (S.toExtendedSurface.sum T.toExtendedSurface).surface.carrier)
    (v : Fin T₁.numVertices → ℕ)
    (h : IsRealisation (S.shape.tensor T.shape).complex T₁ v
      (S.toExtendedSurface.sum T.toExtendedSurface).surface.orientation 2) : DefectSurface D where
  toExtendedSurface := S.toExtendedSurface.sum T.toExtendedSurface
  shape := S.shape.tensor T.shape
  triangulation := T₁
  vertex := v
  isRealisation := h

variable {T₁ : TriangulationB (S.toExtendedSurface.sum T.toExtendedSurface).surface.carrier}
  {v₁ : Fin T₁.numVertices → ℕ}
  {h₁ : IsRealisation (S.shape.tensor T.shape).complex T₁ v₁
    (S.toExtendedSurface.sum T.toExtendedSurface).surface.orientation 2}

/-- A disjoint union of defect surfaces is realised on the first summand as that summand. -/
theorem surfaceSpace_evenPoint
    (hc : ∀ (y : ↥(⋃ s ∈ S.triangulation.faces, AbstractSimplicialComplex.closedFace s))
      (z : ↥(⋃ s ∈ T₁.faces, AbstractSimplicialComplex.closedFace s)),
      (∀ i j, v₁ j = 2 * S.vertex i →
        (z : Fin T₁.numVertices → ℝ) j = (y : Fin S.triangulation.numVertices → ℝ) i) →
      T₁.toHomeomorph z = Sum.inl (S.triangulation.toHomeomorph y))
    (a : S.shape.complex.Space) :
    surfaceSpace (sumSurface S T T₁ v₁ h₁) (evenPoint S.shape.complex T.shape.complex a) =
      Sum.inl (surfaceSpace S a) := by
  rw [surfaceSpace, surfaceSpace,
    realise_eq h₁ (evenPoint S.shape.complex T.shape.complex a)
      ⟨_, mem_stdRealization_of_realisation h₁ (evenPoint S.shape.complex T.shape.complex a)⟩
      fun _ => rfl,
    realise_eq S.isRealisation a ⟨_, mem_stdRealization_of_realisation S.isRealisation a⟩
      fun _ => rfl]
  refine hc _ _ fun i j hij => ?_
  show (evenPoint S.shape.complex T.shape.complex a).1 (v₁ j) = a.1 (S.vertex i)
  rw [hij]
  exact markedPoint_apply _ _ a (mem_vertices_of_mem
    ((S.isRealisation.2.2.1 {i}).1 (S.triangulation.singleton_mem i)) (by simp))

/-- A disjoint union of defect surfaces is realised on the second summand as that summand. -/
theorem surfaceSpace_oddPoint
    (hc : ∀ (y : ↥(⋃ s ∈ T.triangulation.faces, AbstractSimplicialComplex.closedFace s))
      (z : ↥(⋃ s ∈ T₁.faces, AbstractSimplicialComplex.closedFace s)),
      (∀ i j, v₁ j = 2 * T.vertex i + 1 →
        (z : Fin T₁.numVertices → ℝ) j = (y : Fin T.triangulation.numVertices → ℝ) i) →
      T₁.toHomeomorph z = Sum.inr (T.triangulation.toHomeomorph y))
    (a : T.shape.complex.Space) :
    surfaceSpace (sumSurface S T T₁ v₁ h₁) (oddPoint S.shape.complex T.shape.complex a) =
      Sum.inr (surfaceSpace T a) := by
  rw [surfaceSpace, surfaceSpace,
    realise_eq h₁ (oddPoint S.shape.complex T.shape.complex a)
      ⟨_, mem_stdRealization_of_realisation h₁ (oddPoint S.shape.complex T.shape.complex a)⟩
      fun _ => rfl,
    realise_eq T.isRealisation a ⟨_, mem_stdRealization_of_realisation T.isRealisation a⟩
      fun _ => rfl]
  refine hc _ _ fun i j hij => ?_
  show (oddPoint S.shape.complex T.shape.complex a).1 (v₁ j) = a.1 (T.vertex i)
  rw [hij]
  exact markedPoint_apply _ _ a (mem_vertices_of_mem
    ((T.isRealisation.2.2.1 {i}).1 (T.triangulation.singleton_mem i)) (by simp))

variable {T₁' : TriangulationB (S'.toExtendedSurface.sum T'.toExtendedSurface).surface.carrier}
  {v₁' : Fin T₁'.numVertices → ℕ}
  {h₁' : IsRealisation (S'.shape.tensor T'.shape).complex T₁' v₁'
    (S'.toExtendedSurface.sum T'.toExtendedSurface).surface.orientation 2}

/-- **The manifold of a union is the disjoint union of the manifolds**: by the homeomorphism of an
isomorphism of the decorated bordism with the union of the two, which fixes the ends and has in
every component an interior point where it preserves orientation. -/
theorem exists_union_homeomorph {M : DefectCobordism S S'} {M' : DefectCobordism T T'}
    {X : DefectCobordism (sumSurface S T T₁ v₁ h₁) (sumSurface S' T' T₁' v₁' h₁')}
    (hX : DefectCobordism.IsUnion M M' X)
    (hl : ∀ a, surfaceSpace (sumSurface S T T₁ v₁ h₁)
      (evenPoint S.shape.complex T.shape.complex a) = Sum.inl (surfaceSpace S a))
    (hr : ∀ a, surfaceSpace (sumSurface S T T₁ v₁ h₁)
      (oddPoint S.shape.complex T.shape.complex a) = Sum.inr (surfaceSpace T a))
    (hl' : ∀ a, surfaceSpace (sumSurface S' T' T₁' v₁' h₁')
      (evenPoint S'.shape.complex T'.shape.complex a) = Sum.inl (surfaceSpace S' a))
    (hr' : ∀ a, surfaceSpace (sumSurface S' T' T₁' v₁' h₁')
      (oddPoint S'.shape.complex T'.shape.complex a) = Sum.inr (surfaceSpace T' a)) :
    ∃ (e : Iso (sumComplex M.shape.complex M'.shape.complex) X.shape.complex)
      (h : (M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB.carrier ≃ₜ
        X.toExtendedBordismB.toBordismB.carrier),
      (∀ z, h (Sum.inl (bordismSpace M z)) =
        bordismSpace X (e.toHomeomorph (evenPoint _ _ z))) ∧
      (∀ z, h (Sum.inr (bordismSpace M' z)) =
        bordismSpace X (e.toHomeomorph (oddPoint _ _ z))) ∧
      (∀ y, h ((M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB.inEnd y) =
        X.toExtendedBordismB.toBordismB.inEnd y) ∧
      (∀ y, h ((M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB.outEnd y) =
        X.toExtendedBordismB.toBordismB.outEnd y) ∧
      ∀ x, ∃ y ∈ connectedComponent x, (𝓡∂ (2 + 1)).IsInteriorPoint y ∧
        MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) h y ∧
          (M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB.orientation.PreservesAt
            X.toExtendedBordismB.toBordismB.orientation h y := by
  classical
  obtain ⟨e₀, hi₀, ho₀⟩ : ∃ e : Iso X.shape.complex (sumComplex M.shape.complex M'.shape.complex),
      e.Fixes (sumComplex S.shape.complex T.shape.complex).faces X.shape.inMap
        (pairMap M.shape.inMap M'.shape.inMap) ∧
      e.Fixes (sumComplex S'.shape.complex T'.shape.complex).faces X.shape.outMap
        (pairMap M.shape.outMap M'.shape.outMap) :=
    DefectBordism.equivalent_iff_isoRelEnds.1
      (show X.shape.Equivalent (M.shape.tensor M'.shape) from hX.2)
  set e := e₀.symm
  let h : (M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB.carrier ≃ₜ
      X.toExtendedBordismB.toBordismB.carrier :=
    ((bordismSpace M).symm.sumCongr (bordismSpace M').symm).trans
      ((sumSpace _ _).trans (e.toHomeomorph.trans (bordismSpace X)))
  have hhl : ∀ z, h (Sum.inl (bordismSpace M z)) =
      bordismSpace X (e.toHomeomorph (evenPoint _ _ z)) := fun z => by
    show bordismSpace X (e.toHomeomorph (sumSpace _ _
      (Sum.inl ((bordismSpace M).symm (bordismSpace M z))))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hhr : ∀ z, h (Sum.inr (bordismSpace M' z)) =
      bordismSpace X (e.toHomeomorph (oddPoint _ _ z)) := fun z => by
    show bordismSpace X (e.toHomeomorph (sumSpace _ _
      (Sum.inr ((bordismSpace M').symm (bordismSpace M' z))))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hT := M.shape.hasEnds.tensor M'.shape.hasEnds
  have hin : ∀ z, e.toHomeomorph
      (markedPoint hT.injOn_in (fun _ hs => Prebordism.image_in_mem_faces hT hs) z) =
        inPoint X z := fun z => iso_markedPoint e hi₀.symm _ _ _ _ z
  have hout : ∀ z, e.toHomeomorph
      (markedPoint hT.injOn_out (fun _ hs => Prebordism.image_out_mem_faces hT hs) z) =
        outPoint X z := fun z => iso_markedPoint e ho₀.symm _ _ _ _ z
  refine ⟨e, h, hhl, hhr, fun y => ?_, fun y => ?_, fun x => ?_⟩
  · rcases y with p | p
    · obtain ⟨a, rfl⟩ := (surfaceSpace S).surjective p
      show h (Sum.inl (M.toExtendedBordismB.toBordismB.inEnd (surfaceSpace S a))) = _
      rw [← bordismSpace_inPoint, hhl, ← hl a]
      refine Eq.trans ?_ (bordismSpace_inPoint X _)
      refine congrArg (bordismSpace X) (Eq.trans ?_ (hin _))
      refine congrArg e.toHomeomorph (Subtype.ext ?_)
      exact (markPoint_markPoint fun v hv _ => subset_vertexFinset
        (Prebordism.image_in_mem_faces M.shape.hasEnds (mem_vertexFinset.1 hv))
          (Finset.mem_image_of_mem _ (Finset.mem_singleton_self v))).trans
            (markPoint_evenPoint (fun v _ => pairMap_two_mul _ _ v) a).symm
    · obtain ⟨a, rfl⟩ := (surfaceSpace T).surjective p
      show h (Sum.inr (M'.toExtendedBordismB.toBordismB.inEnd (surfaceSpace T a))) = _
      rw [← bordismSpace_inPoint, hhr, ← hr a]
      refine Eq.trans ?_ (bordismSpace_inPoint X _)
      refine congrArg (bordismSpace X) (Eq.trans ?_ (hin _))
      refine congrArg e.toHomeomorph (Subtype.ext ?_)
      exact (markPoint_markPoint fun v hv _ => subset_vertexFinset
        (Prebordism.image_in_mem_faces M'.shape.hasEnds (mem_vertexFinset.1 hv))
          (Finset.mem_image_of_mem _ (Finset.mem_singleton_self v))).trans
            (markPoint_oddPoint (fun v _ => pairMap_two_mul_add_one _ _ v) a).symm
  · rcases y with p | p
    · obtain ⟨a, rfl⟩ := (surfaceSpace S').surjective p
      show h (Sum.inl (M.toExtendedBordismB.toBordismB.outEnd (surfaceSpace S' a))) = _
      rw [← bordismSpace_outPoint, hhl, ← hl' a]
      refine Eq.trans ?_ (bordismSpace_outPoint X _)
      refine congrArg (bordismSpace X) (Eq.trans ?_ (hout _))
      refine congrArg e.toHomeomorph (Subtype.ext ?_)
      exact (markPoint_markPoint fun v hv _ => subset_vertexFinset
        (Prebordism.image_out_mem_faces M.shape.hasEnds (mem_vertexFinset.1 hv))
          (Finset.mem_image_of_mem _ (Finset.mem_singleton_self v))).trans
            (markPoint_evenPoint (fun v _ => pairMap_two_mul _ _ v) a).symm
    · obtain ⟨a, rfl⟩ := (surfaceSpace T').surjective p
      show h (Sum.inr (M'.toExtendedBordismB.toBordismB.outEnd (surfaceSpace T' a))) = _
      rw [← bordismSpace_outPoint, hhr, ← hr' a]
      refine Eq.trans ?_ (bordismSpace_outPoint X _)
      refine congrArg (bordismSpace X) (Eq.trans ?_ (hout _))
      refine congrArg e.toHomeomorph (Subtype.ext ?_)
      exact (markPoint_markPoint fun v hv _ => subset_vertexFinset
        (Prebordism.image_out_mem_faces M'.shape.hasEnds (mem_vertexFinset.1 hv))
          (Finset.mem_image_of_mem _ (Finset.mem_singleton_self v))).trans
            (markPoint_oddPoint (fun v _ => pairMap_two_mul_add_one _ _ v) a).symm
  · rcases x with x | x
    · obtain ⟨O, -, ⟨y, hyO⟩, hsub, hO⟩ :=
        exists_open_preservesAt_of_marked (f := (2 * ·)) (by simp)
        M.isRealisation X.isRealisation (fun a b hab => by simp only; omega)
        (Sub.union_left _ _) (image_even_mem_sumComplex M.shape.complex M'.shape.complex) e
        (h ∘ Sum.inl) hhl x
      obtain ⟨hyi, hd, ho⟩ := hO y hyO
      have hy := hsub hyO
      refine ⟨Sum.inl y, continuous_inl.image_connectedComponent_subset x
        (mem_image_of_mem _ hy), ?_, (Manifold.mdifferentiableAt_comp_inl h y).1 hd,
        (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ h y).1 ho⟩
      exact (Set.ext_iff.1 (ModelWithCorners.interior_disjointUnion (I := 𝓡∂ (2 + 1))
        (M := M.toBordismB.carrier) (M' := M'.toBordismB.carrier)) _).2
          (Or.inl (mem_image_of_mem _ hyi))
    · obtain ⟨O, -, ⟨y, hyO⟩, hsub, hO⟩ :=
        exists_open_preservesAt_of_marked (f := (2 * · + 1)) (by simp)
        M'.isRealisation X.isRealisation (fun a b hab => by simp only; omega)
        (Sub.union_right_of_disjoint (disjoint_map_two _ _))
        (image_odd_mem_sumComplex M.shape.complex M'.shape.complex) e
        (h ∘ Sum.inr) hhr x
      obtain ⟨hyi, hd, ho⟩ := hO y hyO
      have hy := hsub hyO
      refine ⟨Sum.inr y, continuous_inr.image_connectedComponent_subset x
        (mem_image_of_mem _ hy), ?_, (Manifold.mdifferentiableAt_comp_inr h y).1 hd,
        (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ h y).1 ho⟩
      exact (Set.ext_iff.1 (ModelWithCorners.interior_disjointUnion (I := 𝓡∂ (2 + 1))
        (M := M.toBordismB.carrier) (M' := M'.toBordismB.carrier)) _).2
          (Or.inr (mem_image_of_mem _ hyi))

end FieldTheoryResults.RTDefect

end
