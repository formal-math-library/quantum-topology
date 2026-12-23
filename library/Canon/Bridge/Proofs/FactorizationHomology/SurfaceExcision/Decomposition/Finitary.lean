/-
Finitary surfaces are built by collar-gluings from contractible surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.CurveProd
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.Standard
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.FiniteType
import Canon.Lemmas.Surface.InteriorType

/-!
# The decomposition of finitary surfaces

The interior of a finitary surface has finitely many components, closed orientable surfaces less
finitely many points, and its boundary finitely many, lines and circles. The global collar glues
the two, so a property that is closed under decomposition holds on every finitary surface.

## Main results

* `FactorizationHomology.IsDecompositionClosed.of_isFinitary`
-/

universe u v

open Set TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology

namespace IsCollarBuilt

variable {s : Bool}

/-- A space with finitely many components, each of them built by collar-gluings, is built by
collar-gluings. -/
theorem of_components {X : Type v} [TopologicalSpace X] [Finite (ConnectedComponents X)]
    (h : ∀ x : X, IsCollarBuilt.{u} s (connectedComponent x)) : IsCollarBuilt.{u} s X := by
  refine of_partition (fun c => ConnectedComponents.mk ⁻¹' {c})
    (fun c => (isOpen_discrete _).preimage ConnectedComponents.continuous_coe)
    (fun c d hcd => (Set.disjoint_singleton.2 hcd).preimage _)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨_, rfl⟩) fun c => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact (h x).congr (Homeomorph.setCongr connectedComponents_preimage_singleton.symm)

end IsCollarBuilt

variable {s : Bool}

/-- **Finitary surfaces decompose.** A property of surfaces that holds on the contractible
surfaces and passes through finite disjoint unions and collar-gluings holds on every finitary
surface. -/
theorem IsDecompositionClosed.of_isFinitary {P : Surface.{u} s → Prop}
    (hP : IsDecompositionClosed P) (M : Surface.{u} s)
    (hM : IsFinitaryManifoldWithBoundary 2 M) : P M := by
  classical
  refine (?_ : IsCollarBuilt.{u} s M) P hP M ⟨Homeomorph.refl _⟩
  obtain ⟨-, m, U, hU, hint⟩ := id hM
  have hcover : ∀ x : M, ∃ i, x ∈ (U i : Set M) := fun x =>
    Opens.mem_iSup.1 (hU ▸ Opens.mem_top x : x ∈ ⨆ i, U i)
  have htype : ∀ i, (U i : Set M).Nonempty →
      Nonempty (U i ≃ₜ EuclideanSpace ℝ (Fin 2)) ∨ Nonempty (U i ≃ₜ EuclideanHalfSpace 2) := by
    intro i hi
    have h := hint {i} (Finset.singleton_nonempty i) (by simpa using hi)
    have heq : (⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set M)) = U i := by simp
    rw [heq] at h
    exact h
  let ι := {i : Fin m // (U i : Set M).Nonempty ∧ Nonempty (U i ≃ₜ EuclideanHalfSpace 2)}
  let e : ι → OpenPartialHomeomorph M (EuclideanHalfSpace 2) := fun i =>
    ((U i.1).openPartialHomeomorphSubtypeCoe i.2.1.to_subtype).symm.trans
      i.2.2.some.toOpenPartialHomeomorph
  have hes : ∀ i, (e i).source = U i.1 := fun i => by simp [e]
  have het : ∀ i, (e i).target = univ := fun i => by simp [e]
  have hplane : ∀ i, Nonempty (U i ≃ₜ EuclideanSpace ℝ (Fin 2)) →
      ∀ x ∈ (U i : Set M), x ∈ Canon.manifoldInterior 2 M := fun i ⟨φ⟩ x hx => by
    have hne : Nonempty (U i) := ⟨⟨x, hx⟩⟩
    exact ⟨((U i).openPartialHomeomorphSubtypeCoe hne).symm.trans φ.toOpenPartialHomeomorph,
      by simpa using hx⟩
  have hcov : Canon.manifoldBoundary 2 M ⊆ ⋃ i, (e i).source := fun x hx => by
    obtain ⟨i, hi⟩ := hcover x
    rcases htype i ⟨x, hi⟩ with h | h
    · exact absurd (hplane i h x hi) hx
    · exact mem_iUnion.2 ⟨⟨i, ⟨x, hi⟩, h⟩, (hes _).symm.subset hi⟩
  have hmfd : Canon.IsTopologicalManifoldWithBoundary 2 M := by
    refine ⟨inferInstance, ?_, fun x => ?_⟩
    · have : SecondCountableTopology (EuclideanHalfSpace 2) :=
        (IsInducing.subtypeVal : IsInducing (Subtype.val : EuclideanHalfSpace 2 → _))
          |>.secondCountableTopology
      have : ∀ i, SecondCountableTopology (U i : Set M) := fun i => by
        rcases (U i : Set M).eq_empty_or_nonempty with h | h
        · have : IsEmpty (U i : Set M) := isEmpty_coe_sort.2 h
          infer_instance
        · rcases htype i h with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
          · exact φ.secondCountableTopology
          · exact φ.secondCountableTopology
      exact secondCountableTopology_of_countable_cover (fun i => (U i).isOpen)
        (eq_univ_of_forall fun x => mem_iUnion.2 (hcover x))
    · obtain ⟨i, hi⟩ := hcover x
      rcases htype i ⟨x, hi⟩ with h | h
      · exact Canon.exists_halfSpace_chart_of_mem_manifoldInterior (hplane i h x hi)
      · exact ⟨e ⟨i, ⟨x, hi⟩, h⟩, (hes _).symm.subset hi⟩
  -- the interior
  have hinterior : IsCollarBuilt.{u} s (Canon.manifoldInterior 2 M) := by
    have hft := M.isFiniteType_interior hM
    have heq : M.corners.interior M = Canon.manifoldInterior 2 M :=
      _root_.Surface.interior_eq_setOf_isPlanarAt (I := M.corners) finrank_euclideanSpace_fin
    rw [heq] at hft
    obtain ⟨hfin, htyp⟩ := hft
    refine IsCollarBuilt.of_components fun x => ?_
    obtain ⟨g, p, hgp⟩ := htyp x
    exact IsCollarBuilt.of_isOfType hgp
  exact IsCollarBuilt.of_interior hmfd e het hcov hinterior

end FactorizationHomology
