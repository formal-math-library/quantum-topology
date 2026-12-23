/-
The list of closed surfaces.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.SingularCohomology.Torsion
import Canon.Lemmas.Surface.ClosedTypes.Classification
import Canon.Lemmas.Surface.ClosedTypesUnique
import Canon.Lemmas.Surface.PuncturedBorderedType
import Canon.Lemmas.Surface.SphereType
import Canon.Lemmas.Topology.BruschlinskyPairing
import Canon.Surface.ClosedOriented
import Canon.Surface.ProjectivePlane

/-!
# The list of closed surfaces

Clay and Rolfsen (p. 32) list the closed surfaces: the sphere and the sums of tori, and the sums of
projective planes.  Here `Surface.IsOfType S g 0 0` and `Surface.IsNonorientableOfGenus S g` are
shown to be such a list without repetitions, `Surface.IsProjectivePlane` is its first entry that is
not orientable, and `Surface.ClosedOriented` is the part of the surfaces with an orientation.

## Main results

* `Checks.ClosedSurfaces.existsUnique_type`: every closed surface is in the list exactly once.
* `Checks.ClosedSurfaces.isProjectivePlane_iff_isNonorientableOfGenus_one`
* `Checks.ClosedSurfaces.isProjectivePlane_iff_card_fundamentalGroup`: a closed surface is a
  projective plane exactly when its fundamental group has order two.
* `Checks.ClosedSurfaces.existsUnique_closedOriented`: every closed surface with an orientation is
  a closed oriented surface of exactly one genus.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Checks.ClosedSurfaces

open Surface Topology

section Topological

variable (X : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- **Every closed surface is in the list exactly once**: either it is an orientable surface of
genus `g`, or a non-orientable surface of genus `g`, and the kind and `g` are determined. -/
theorem existsUnique_type :
    ∃! t : Bool × ℕ, if t.1 then IsOfType X t.2 0 0 else IsNonorientableOfGenus X t.2 := by
  let e := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  let _ : ChartedSpace ℂ (EuclideanSpace ℝ (Fin 2)) :=
    e.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let _ : ChartedSpace ℂ X := ChartedSpace.comp ℂ (EuclideanSpace ℝ (Fin 2)) X
  obtain ⟨b, g, h⟩ := exists_closedType X
  exact ⟨(b, g), h, fun t ht => Prod.ext (closedType_unique ht h).1 (closedType_unique ht h).2⟩

variable {X}

/-- A closed surface whose fundamental group has two elements is non-orientable of genus one. -/
theorem isNonorientableOfGenus_one_of_card (x : X) (hx : Nat.card (FundamentalGroup X x) = 2) :
    IsNonorientableOfGenus X 1 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : Finite (FundamentalGroup X x) := Nat.finite_of_card_ne_zero (by omega)
  have hH : Subsingleton (Bruschlinsky.H1 X) := subsingleton_of_forall_eq 0 fun h =>
    Bruschlinsky.eq_zero_of_loopPairing_eq_zero x h fun a => by
      have ha := congrArg (Bruschlinsky.loopPairing x h) (card_nsmul_eq_zero' (x := a))
      rw [map_nsmul, map_zero, smul_eq_zero] at ha
      exact ha.resolve_left Nat.card_pos.ne'
  obtain ⟨⟨b, g⟩, h, -⟩ := existsUnique_type X
  cases b with
  | true =>
    replace h : IsOfType X g 0 0 := by simpa using h
    have h0 := h.finrank_H1.2.2 rfl
    rw [Module.finrank_zero_of_subsingleton] at h0
    obtain rfl : g = 0 := by omega
    obtain ⟨e⟩ := h.nonempty_homeomorph_sphere
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have : SimplyConnectedSpace X := e.toHomotopyEquiv.simplyConnectedSpace
    have : Subsingleton (FundamentalGroup X x) :=
      inferInstanceAs (Subsingleton (Path.Homotopic.Quotient x x))
    rw [Nat.card_of_subsingleton 1] at hx
    omega
  | false =>
    replace h : IsNonorientableOfGenus X g := by simpa using h
    have h0 := h.finrank_H1
    rw [Module.finrank_zero_of_subsingleton] at h0
    obtain rfl : g = 1 := by omega
    exact h

end Topological

/-- A projective plane is compact, connected and Hausdorff, and it has charts in the plane. -/
theorem exists_chartedSpace {X : Type*} [TopologicalSpace X] (h : IsProjectivePlane X) :
    CompactSpace X ∧ ConnectedSpace X ∧ T2Space X ∧
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) X) := by
  obtain ⟨q, hq, hfib⟩ := h
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hfib' : ∀ x y, q x = q y ↔ y = x ∨ y = -x := fun x y => by
    rw [hfib, eq_comm, eq_comm (a := x) (b := -y), neg_eq_iff_eq_neg]
  have hp : ∀ x : X, IsPlanarAt x := isPlanarAt_of_antipodal hq hfib' fun x =>
    ⟨chartAt (EuclideanSpace ℝ (Fin 2)) x, mem_chart_source _ x⟩
  choose e he using hp
  refine ⟨hq.surjective.compactSpace hq.continuous,
    hq.surjective.connectedSpace hq.continuous, ?_,
    ⟨{ atlas := Set.range e, chartAt := e, mem_chart_source := he,
       chart_mem_atlas := fun x => ⟨x, rfl⟩ }⟩⟩
  rw [t2Space_iff_of_isOpenQuotientMap
    (isQuotientCoveringMap_of_antipodal hq hfib').isOpenQuotientMap]
  simp only [hfib, Set.ofPred_or]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst continuous_snd.neg)

/-- A projective plane is non-orientable of genus one. -/
theorem isNonorientableOfGenus_one_of_isProjectivePlane {X : Type*} [TopologicalSpace X]
    (h : IsProjectivePlane X) : IsNonorientableOfGenus X 1 := by
  obtain ⟨_, _, _, ⟨_⟩⟩ := exists_chartedSpace h
  obtain ⟨q, hq, hfib⟩ := h
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  obtain ⟨x⟩ : Nonempty X := inferInstance
  exact isNonorientableOfGenus_one_of_card x
    (AlgebraicTopology.card_fundamentalGroup_of_antipodal hq hfib x)

/-- **The projective plane is the first non-orientable surface.** -/
theorem isProjectivePlane_iff_isNonorientableOfGenus_one {X : Type*} [TopologicalSpace X] :
    IsProjectivePlane X ↔ IsNonorientableOfGenus X 1 := by
  refine ⟨isNonorientableOfGenus_one_of_isProjectivePlane, fun h => ?_⟩
  obtain ⟨Y, _, q, hq, hfib⟩ :=
    AlgebraicTopology.exists_antipodal_quotient (EuclideanSpace ℝ (Fin 3))
  have hY : IsProjectivePlane Y := ⟨q, hq, hfib⟩
  obtain ⟨e⟩ := (isNonorientableOfGenus_one_of_isProjectivePlane hY).nonempty_homeomorph h
  exact ⟨e ∘ q, e.isQuotientMap.comp hq, fun v w => e.injective.eq_iff.trans (hfib v w)⟩

/-- **A closed surface is a projective plane exactly when its fundamental group has order two.** -/
theorem isProjectivePlane_iff_card_fundamentalGroup {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] (x : X) :
    IsProjectivePlane X ↔ Nat.card (FundamentalGroup X x) = 2 := by
  refine ⟨fun ⟨q, hq, hfib⟩ => ?_, fun h =>
    isProjectivePlane_iff_isNonorientableOfGenus_one.2 (isNonorientableOfGenus_one_of_card x h)⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact AlgebraicTopology.card_fundamentalGroup_of_antipodal hq hfib x

/-- **Every closed surface with an orientation is a closed oriented surface of one genus.** -/
theorem existsUnique_closedOriented {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) :
    ∃! g : ℕ, ∃ Sg : ClosedOriented S g, Sg.orientation = o := by
  let Ψ := Manifold.OverHalfSpace.diffeomorph 2 S ∞
  obtain ⟨oK, -⟩ := (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    o Ψ).exists
  have := Ψ.toHomeomorph.t2Space
  have := Ψ.toHomeomorph.compactSpace
  have : ConnectedSpace (Manifold.OverHalfSpace 2 S) :=
    Ψ.toHomeomorph.surjective.connectedSpace Ψ.toHomeomorph.continuous
  obtain ⟨x⟩ : Nonempty S := inferInstance
  obtain ⟨g, hg⟩ := exists_isOfType_connectedComponent_of_boundary_eq_empty oK
    ModelWithCorners.Boundaryless.boundary_eq_empty (Ψ x)
  have hS : IsOfType S g 0 0 := hg.of_homeomorph
    (((Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ (Ψ x))).trans
      (Homeomorph.Set.univ _)).trans Ψ.toHomeomorph.symm)
  exact ⟨g, ⟨⟨o, hS⟩, rfl⟩, fun g' ⟨Sg, _⟩ => Sg.isOfType.genus_unique hS⟩

end Checks.ClosedSurfaces
