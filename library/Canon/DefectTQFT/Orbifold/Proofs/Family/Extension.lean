import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.EmbeddedBoundary
import Canon.DefectTQFT.Orbifold.Proofs.Family.Ends
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.HQFT.StateSum.Existence.Union
import Canon.Lemmas.HQFT.StateSum.Existence.UnionIso
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Triangulation.SumPoints

/-!
# Extending triangulations of the ends of a bordism

Triangulations of class `C¹` of the two ends of a bordism extend to one of the bordism in which
the ends are full: a set of vertices of one end is a simplex only if it is one of the end, and
no edge joins the two ends. The orders of the vertices of the ends are kept.

## Main results

* `DefectTQFT.isOfClass_sum`: disjoint unions of triangulations of class `C¹` are of class `C¹`.
* `DefectTQFT.exists_triangulation_fullEnds`: the extension.
-/

open Function AbstractSimplicialComplex
open scoped Manifold ContDiff

universe u

noncomputable section

namespace DefectTQFT

variable {m : ℕ}

/-- A disjoint union of triangulations of class `C¹` is of class `C¹`. -/
theorem isOfClass_sum {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 m) ∞ N] {T₀ : TriangulationB M} {T₁ : TriangulationB N}
    (h₀ : T₀.IsOfClass (𝓡 m) 1) (h₁ : T₁.IsOfClass (𝓡 m) 1) :
    (T₀.sum T₁).IsOfClass (𝓡 m) 1 := by
  refine ⟨le_rfl, fun s hs => ?_⟩
  rcases (T₀.mem_sum_faces T₁).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact h₀.exists_extension_image (fun p => isLocalDiffeomorphAt_inl (n := ∞) p) (by simp)
      (Fin.castAdd_injective _ _) (T₀.sum_toHomeomorph_of_castAdd T₁) ht
  · exact h₁.exists_extension_image (fun p => isLocalDiffeomorphAt_inr (n := ∞) p) (by simp)
      (Fin.natAdd_injective _ _) (T₀.sum_toHomeomorph_of_natAdd T₁) ht

/-- Triangulations of class `C¹` of the ends extend to one of the bordism with full ends and the
same orders of their vertices. -/
theorem exists_triangulation_fullEnds {M N : BordismB.ClosedOrientedManifold m}
    (W : BordismB M N) {T₀ : TriangulationB M.carrier} {T₁ : TriangulationB N.carrier}
    (h₀ : T₀.IsOfClass (𝓡 m) 1) (h₁ : T₁.IsOfClass (𝓡 m) 1) :
    Nonempty (FullEndsTriangulation W T₀ T₁) := by
  classical
  let TY := T₀.sum T₁
  obtain ⟨T, e, hT, he, hfaces, happly⟩ := Canon.exists_triangulation_of_embeddedBoundary
    (isOfClass_sum h₀ h₁) W.contMDiff_sumElim_ends
    W.isClosedEmbedding_sumElim_ends.injective W.injective_mfderiv_sumElim_ends
    W.range_sumElim_ends
  let ι₀ : Fin T₀.numVertices → Fin T.numVertices := fun v => e (Fin.castAdd _ v)
  let ι₁ : Fin T₁.numVertices → Fin T.numVertices := fun v => e (Fin.natAdd _ v)
  have hsum : ∀ s, s ∈ TY.faces ↔ _ := fun s => T₀.mem_sum_faces T₁ (s := s)
  have hpull : ∀ {n : ℕ} (f : Fin n → Fin (T₀.numVertices + T₁.numVertices)) (s : Finset (Fin n)),
      s.image (fun v => e (f v)) ∈ T.faces ↔ s.image f ∈ TY.faces := fun f s => by
    have hu : (s.image f).map e = s.image (fun v => e (f v)) :=
      Finset.ext fun x => by
        refine Finset.mem_map.trans ⟨?_, fun hx => ?_⟩
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
          exact Finset.mem_image.2 ⟨v, hv, rfl⟩
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
          exact ⟨f v, Finset.mem_image_of_mem f hv, rfl⟩
    exact hu ▸ hfaces (s.image f)
  refine ⟨⟨T, hT, ι₀, ι₁, fun a b h => he _ _ (Fin.strictMono_castAdd _ h),
    fun a b h => he _ _ (Fin.strictMono_natAdd _ h), fun s => ?_, fun s => ?_,
    fun a b h => TriangulationB.castAdd_ne_natAdd a b (e.injective h), fun a b => ?_,
    fun y y' h => ?_, fun y y' h => ?_⟩⟩
  · refine ((hpull _ s).trans (hsum _)).trans ?_
    refine ⟨?_, fun hs => Or.inl ⟨s, hs, rfl⟩⟩
    rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · rwa [← Finset.image_injective (Fin.castAdd_injective _ _) h]
    · obtain ⟨v, hv⟩ := T₁.nonempty_of_mem t ht
      obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem _ hv)
      exact absurd hw (TriangulationB.castAdd_ne_natAdd w v)
  · refine ((hpull _ s).trans (hsum _)).trans ?_
    refine ⟨?_, fun hs => Or.inr ⟨s, hs, rfl⟩⟩
    rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · obtain ⟨v, hv⟩ := T₀.nonempty_of_mem t ht
      obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem _ hv)
      exact absurd hw.symm (TriangulationB.castAdd_ne_natAdd v w)
    · rwa [← Finset.image_injective (Fin.natAdd_injective _ _) h]
  · intro h
    have hu : ({Fin.castAdd _ a, Fin.natAdd _ b} : Finset _).map e = {ι₀ a, ι₁ b} :=
      (Finset.map_insert _ _ _).trans (congrArg (insert (ι₀ a)) (Finset.map_singleton _ _))
    rcases (hsum _).1 ((hfaces _).1 (hu ▸ h)) with ⟨t, -, h⟩ | ⟨t, -, h⟩
    · obtain ⟨w, -, hw⟩ :=
        Finset.mem_image.1 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact TriangulationB.castAdd_ne_natAdd w b hw
    · obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (h ▸ Finset.mem_insert_self _ _)
      exact TriangulationB.castAdd_ne_natAdd a w hw.symm
  · obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization (T' := TY)
      (Fin.castAdd_injective _ _) (fun s hs => (hsum _).2 (Or.inl ⟨s, hs, rfl⟩)) y
    have hz₀ : ∀ v, z.1 (Fin.castAdd _ v) = y.1 v := fun v =>
      (congrFun hz _).trans ((Fin.castAdd_injective _ _).extend_apply _ _ v)
    refine (happly z y' fun w => ?_).trans (congrArg (Sum.elim W.inEnd W.outEnd)
      (T₀.sum_toHomeomorph_of_castAdd T₁ y z hz₀))
    induction w using Fin.addCases with
    | left v => exact (h v).trans (hz₀ v).symm
    | right v =>
      refine (HQFT.StateSum.apply_eq_zero_of_sum_eq_one y' (e.injective.comp
        (Fin.castAdd_injective _ _)) ?_ fun a ha => ?_).trans ?_
      · obtain ⟨t, -, hyt⟩ := Set.mem_iUnion₂.1 y.2
        exact (Finset.sum_congr rfl fun a _ => h a).trans hyt.1.2
      · exact TriangulationB.castAdd_ne_natAdd a v (e.injective ha)
      · exact ((congrFun hz _).trans (Function.extend_apply' _ _ _ fun ⟨a, ha⟩ =>
          TriangulationB.castAdd_ne_natAdd a v ha)).symm
  · obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization (T' := TY)
      (Fin.natAdd_injective _ _) (fun s hs => (hsum _).2 (Or.inr ⟨s, hs, rfl⟩)) y
    have hz₁ : ∀ v, z.1 (Fin.natAdd _ v) = y.1 v := fun v =>
      (congrFun hz _).trans ((Fin.natAdd_injective _ _).extend_apply _ _ v)
    refine (happly z y' fun w => ?_).trans (congrArg (Sum.elim W.inEnd W.outEnd)
      (T₀.sum_toHomeomorph_of_natAdd T₁ y z hz₁))
    induction w using Fin.addCases with
    | right v => exact (h v).trans (hz₁ v).symm
    | left v =>
      refine (HQFT.StateSum.apply_eq_zero_of_sum_eq_one y' (e.injective.comp
        (Fin.natAdd_injective _ _)) ?_ fun a ha => ?_).trans ?_
      · obtain ⟨t, -, hyt⟩ := Set.mem_iUnion₂.1 y.2
        exact (Finset.sum_congr rfl fun a _ => h a).trans hyt.1.2
      · exact TriangulationB.castAdd_ne_natAdd v a (e.injective ha).symm
      · exact ((congrFun hz _).trans (Function.extend_apply' _ _ _ fun ⟨a, ha⟩ =>
          TriangulationB.castAdd_ne_natAdd v a ha.symm)).symm

end DefectTQFT
