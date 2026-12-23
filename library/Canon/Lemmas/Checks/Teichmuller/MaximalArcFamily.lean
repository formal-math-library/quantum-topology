/-
Ideal triangulations of a punctured surface are the maximal families of disjoint arcs.
-/
import Canon.Lemmas.Links2.ArcGraph.MarkedArcs
import Canon.Lemmas.Surface.CurveGraph.GluedTriangulation

/-!
# Maximal arc families

An arc family of a punctured surface is a set of isotopy classes that is represented by disjoint
essential arcs between punctures, no two of them isotopic.  Every arc family is part of an ideal
triangulation, and the ideal triangulations are the arc families that are maximal.

## Main definitions and results

* `Checks.ArcFamily.IsArcFamily`: the arc families.
* `Checks.ArcFamily.isIdealTriangulation_iff_maximal`: the maximal ones are the ideal
  triangulations.
-/

open Filter Set Surface Teichmuller Topology
open scoped Manifold

namespace Checks.ArcFamily

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-- The set `σ` of isotopy classes is an *arc family* of the surface `S`, included by `ι` in the
closed surface: it consists of the classes of disjoint essential arcs between punctures, no two of
which are isotopic.  For disjoint arcs this is the same as not being homotopic. -/
def IsArcFamily (ι : S → Sbar) (σ : Set (IsotopyClass S)) : Prop :=
  ∃ X : Set (Set S), (∀ A ∈ X, IsIdealArc ι A) ∧ X.PairwiseDisjoint id ∧
    InjOn IsotopyClass.mk X ∧ IsotopyClass.mk '' X = σ

variable {ι : S → Sbar} {g n : ℕ} {σ τ : Set (IsotopyClass S)}

/-- A homeomorphism over the closed surface carries ideal arcs to ideal arcs. -/
theorem isIdealArc_image {S' : Type*} [TopologicalSpace S'] (e : S ≃ₜ S') {j : S' → Sbar}
    {A : Set S} (h : IsIdealArc (j ∘ e) A) : IsIdealArc j (e '' A) := by
  obtain ⟨a, ha, rfl, h0, h1, hd⟩ := h
  rw [e.surjective.range_comp] at h0 h1 hd
  refine ⟨(e : C(S, S')).comp a, e.isEmbedding.comp ha, range_comp e a, h0, h1, ?_⟩
  rwa [image_image]

/-- The edges of an ideal triangulation are an arc family. -/
theorem isArcFamily_of_isIdealTriangulation (hS : IsPuncturedSurface ι g n)
    (h : IsotopyClass.IsIdealTriangulation τ) : IsArcFamily ι τ := by
  obtain ⟨F, E, T, rfl⟩ := h
  refine ⟨range T.edgeSet, ?_, ?_, ?_, (range_comp _ _).symm⟩
  · rintro _ ⟨e, rfl⟩
    exact isIdealArc_edgeSet hS T e
  · rintro _ ⟨e, rfl⟩ _ ⟨e', rfl⟩ hne
    exact T.edgeSet_disjoint fun h => hne (congrArg _ h)
  · rintro _ ⟨e, rfl⟩ _ ⟨e', rfl⟩ he
    rw [T.eq_of_isotopic_edgeSet hS (IsotopyClass.isotopicArcs_of_mk_eq he)]

/-- **Every arc family is part of an ideal triangulation.** -/
theorem exists_isIdealTriangulation_superset (hS : IsPuncturedSurface ι g n) (hn : 0 < n)
    (hχ : 2 < 2 * g + n) (hσ : IsArcFamily ι σ) :
    ∃ τ, IsotopyClass.IsIdealTriangulation τ ∧ σ ⊆ τ := by
  obtain ⟨X, hX, hd, -, rfl⟩ := hσ
  obtain ⟨hc⟩ := hS.1.nonempty_chartedSpace
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace Sbar := hS.1.compactSpace
  -- the closed surface has no boundary
  have hb : (𝓡∂ 2).boundary Sbar = ∅ := by
    obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hS.1
    obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
    let e' : Sbar ≃ₜ standard g := e.trans ((Homeomorph.setCongr (by simp)).trans
      (Homeomorph.Set.univ (standard g)))
    rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.preimage_boundary e',
      TopManifold.boundary_eq_empty_of_chartedSpace, preimage_empty]
  have : BoundarylessManifold (𝓡∂ 2) Sbar :=
    ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 hb
  set M : Finset Sbar := hS.2.2.1.toFinset
  have hset : range ι = {x : Sbar | x ∉ (↑M : Set Sbar)} := Set.ext fun x => by
    rw [Set.mem_ofPred_eq, Set.Finite.coe_toFinset, Set.notMem_compl_iff]
  let e : S ≃ₜ {x : Sbar // x ∉ (↑M : Set Sbar)} :=
    hS.2.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hset)
  have hM : n = M.card := by rw [← hS.2.2.2, Set.ncard_eq_toFinset_card _ hS.2.2.1]
  have hS' : IsOfType {x : Sbar // x ∉ (↑M : Set Sbar)} g 0 M.card :=
    hM ▸ hS.isOfType.of_homeomorph e
  -- the arcs with their ends
  have hcurve : ∀ A : X,
      MarkedSurface.IsSimpleArcCurve (𝓡∂ 2) M (closure (Subtype.val '' (e '' (A : Set S)))) ∧
        Subtype.val ⁻¹' closure (Subtype.val '' (e '' (A : Set S))) = e '' (A : Set S) := fun A =>
    Published2.ArcGraph.isSimpleArcCurve_closure _ (isIdealArc_image e (hX A A.2))
  let a : X → MarkedSurface.Arc (𝓡∂ 2) M := fun A => .mk _ (hcurve A).1
  have hcomp : ∀ A B, (a A).Compatible (a B) := fun A B => by
    by_cases h : A = B
    · exact Or.inl (h ▸ rfl)
    refine Or.inr ⟨_, _, ⟨(hcurve A).1, rfl⟩, ⟨(hcurve B).1, rfl⟩, fun x ⟨hA, hB⟩ => ?_⟩
    by_contra hx
    have key : ∀ A : X, x ∈ closure (Subtype.val '' (e '' (A : Set S))) →
        (⟨x, hx⟩ : {x : Sbar // x ∉ (↑M : Set Sbar)}) ∈ e '' (A : Set S) := fun A h => by
      rw [← (hcurve A).2]
      exact h
    exact disjoint_left.1 ((disjoint_image_iff e.injective).2
      (hd A.2 B.2 fun h' => h (Subtype.ext h'))) (key A hA) (key B hB)
  -- a triangulation of the universal cover which contains them
  obtain ⟨ε, T₀, -⟩ := hS.isOfType.exists_idealTriangulation_glued hn hχ
  have : ConnectedSpace {x : Sbar // x ∉ (↑M : Set Sbar)} := hS'.connectedSpace
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, -⟩ :=
    FareySet.IdealTriangulation.exists_lift_of_surface (T₀.congr e)
  have := T.isFareyAction
  obtain ⟨U, -, hU⟩ := T.exists_subset_arcs (X := range fun A => MarkedSurface.arcOrbit T (a A)) (by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ -
    exact (MarkedSurface.compatible_arcOrbit_iff T _ _).2 (hcomp A B))
  obtain ⟨m, U₀, π, hπ, hL⟩ := MarkedSurface.exists_surface_hasFaceLifts U
  refine ⟨_, ⟨Fin m, ε, U₀.congr e.symm, rfl⟩, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨s, hi, hs, ha⟩ := (MarkedSurface.arcOrbit T (a ⟨A, hA⟩)).exists_mk
  obtain ⟨l, hl⟩ := U.isEdge_iff_exists.mp
    ((U.mk_mem_arcs_iff (hi := hi) (hs := hs)).mp (ha ▸ hU ⟨_, rfl⟩))
  obtain ⟨hB, eB⟩ := MarkedSurface.isRepresentative_closure_edgeSet_of_arcOrbit T U hπ hL ha.symm hl
  have hcl : IsClosed (e '' A) :=
    (hcurve ⟨A, hA⟩).2 ▸ isClosed_closure.preimage continuous_subtype_val
  obtain ⟨h, hh, him⟩ := (MarkedSurface.ambientIsotopic_closure_iff hcl (U₀.isClosed_edgeSet l)).1
    (MarkedSurface.Arc.mk_eq_mk_iff.1 eB.symm)
  refine ⟨l, (Quot.sound ⟨(e.trans h).trans e.symm, hh.conj e, ?_⟩).symm⟩
  rw [IdealTriangulation.congr_edgeSet, ← him, image_image, image_image]
  rfl

/-- **Ideal triangulations are maximal arc families.**  A set of isotopy classes is an ideal
triangulation exactly when it is maximal among the sets of the classes of disjoint ideal arcs, no
two of which are isotopic. -/
theorem isIdealTriangulation_iff_maximal (hS : IsPuncturedSurface ι g n) (hn : 0 < n)
    (hχ : 2 < 2 * g + n) :
    IsotopyClass.IsIdealTriangulation τ ↔ Maximal (fun σ => ∃ X : Set (Set S),
      (∀ A ∈ X, IsIdealArc ι A) ∧ X.PairwiseDisjoint id ∧ InjOn IsotopyClass.mk X ∧
        IsotopyClass.mk '' X = σ) τ := by
  change _ ↔ Maximal (IsArcFamily ι) τ
  constructor
  · intro h
    refine ⟨isArcFamily_of_isIdealTriangulation hS h, fun σ hσ hτσ => ?_⟩
    obtain ⟨ρ, hρ, hσρ⟩ := exists_isIdealTriangulation_superset hS hn hχ hσ
    have hcard : ∀ {τ : Set (IsotopyClass S)}, IsotopyClass.IsIdealTriangulation τ →
        τ.Finite ∧ τ.ncard + 6 = 6 * g + 3 * n := by
      rintro _ ⟨F, E, T, rfl⟩
      have := T.finite_faces
      have : Finite E := Finite.of_surjective (fun q : F × Fin 3 => T.side q.1 q.2) fun e => by
        obtain ⟨f, k, h⟩ := T.side_surjective e
        exact ⟨(f, k), h⟩
      refine ⟨finite_range _, ?_⟩
      rw [← T.card_edges_add_six_of_isOfType hS.isOfType, ← Nat.card_coe_set_eq,
        Nat.card_range_of_injective fun e e' he =>
          T.eq_of_isotopic_edgeSet hS (IsotopyClass.isotopicArcs_of_mk_eq he)]
    have := eq_of_subset_of_ncard_le (hτσ.trans hσρ)
      (by have := (hcard h).2; have := (hcard hρ).2; omega) (hcard hρ).1
    exact this ▸ hσρ
  · intro h
    obtain ⟨ρ, hρ, hτρ⟩ := exists_isIdealTriangulation_superset hS hn hχ h.prop
    rwa [h.eq_of_subset (isArcFamily_of_isIdealTriangulation hS hρ) hτρ]

end Checks.ArcFamily
