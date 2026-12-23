/-
Smooth triangulations and piecewise linear homeomorphisms of their standard realisations.
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.ExistsTriangulation
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Main
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Lemmas.SimplicialComplex.LinearBijOn
import Canon.Lemmas.SimplicialComplex.PiecewiseAffine
import Canon.Lemmas.SimplicialComplex.PLEquivComposition
import Canon.Other.Proofs.Lemmas.Manifold.PL.Cells
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic.Widening.CheckContinuity
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth triangulations up to piecewise linear homeomorphism

The piecewise linear homeomorphisms of the other part of the library, between realisations in coordinates,
give piecewise linear homeomorphisms of Mathlib's standard realisations. So by Whitehead's
uniqueness theorem the complexes of smooth triangulations of diffeomorphic closed manifolds are
piecewise linearly homeomorphic. Conversely such complexes triangulate homeomorphic spaces.

## Main results

* `TriangulationB.exists_isOfClass_infty`: a closed smooth manifold has a smooth triangulation.
* `TriangulationB.IsOfClass.trans_diffeomorph`: smooth triangulations are carried by
  diffeomorphisms.
* `TriangulationB.nonempty_plEquiv_of_diffeomorph`: Whitehead's uniqueness across a
  diffeomorphism.
* `TriangulationB.nonempty_homeomorph_of_plEquiv`: the converse for the spaces.
-/

open Set Geometry AbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

namespace Geometry.SimplicialComplex

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- The standard realisation of a complex on `Fin n`, carried to the coordinates of
`Fin n → ℝ`. -/
abbrev coordinateRealisation : SimplicialComplex ℝ (Fin n → ℝ) :=
  (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).imageOfInjOn
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).toLinearMap
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).injective.injOn

/-- The standard realisation of a complex on `Fin n` has finitely many faces. -/
theorem finite_faces_onFinsupp_fin :
    (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).faces.Finite := by
  rw [faces_onFinsupp]
  exact (Set.toFinite _).image _

/-- The realisation in coordinates has finitely many faces. -/
theorem finite_faces_coordinateRealisation : (coordinateRealisation K).faces.Finite :=
  finite_faces_imageOfInjOn _ _ _ (finite_faces_onFinsupp_fin K)

/-- Its polyhedron is the union of the closed faces of the standard simplex. -/
theorem space_coordinateRealisation :
    (coordinateRealisation K).space = K.stdRealization := by
  rw [space_imageOfInjOn]
  ext x
  simp only [Set.mem_image, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs, h0, h1, h2⟩ := (mem_space_onFinsupp _ y).1 hy
    refine ⟨s, hs, ⟨h0, ?_⟩, h2⟩
    show ∑ i, y i = 1
    rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => h2 i hi]
    exact h1
  · rintro ⟨s, hs, ⟨h0, h1⟩, h2⟩
    refine ⟨Finsupp.equivFunOnFinite.symm x, (mem_space_onFinsupp _ _).2 ⟨s, hs, ?_, ?_, ?_⟩,
      by ext i; simp⟩
    · simpa using h0
    · rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => h2 i hi] at h1
      simpa using h1
    · simpa using h2

/-- The change to coordinates is a piecewise linear homeomorphism. -/
def coordinateEquiv :
    PLEquiv (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex) (coordinateRealisation K) :=
  PLEquiv.ofLinearBijOn (finite_faces_onFinsupp_fin K) (finite_faces_coordinateRealisation K)
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).toLinearMap (by
      rw [space_imageOfInjOn]
      exact (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).injective.injOn.bijOn_image)

variable {K} {m : ℕ} {L : AbstractSimplicialComplex (Fin m)}

/-- A piecewise affine map between realisations in coordinates is piecewise linear. -/
theorem isPLMap_of_isPiecewiseAffineOn {f : (Fin n → ℝ) → Fin m → ℝ}
    (hf : Canon.IsPiecewiseAffineOn f K.stdRealization) :
    (coordinateRealisation K).IsPLMap fun x => f x := by
  have hc : IsCompact K.stdRealization := space_coordinateRealisation K ▸
    isCompact_space_of_finite_faces (finite_faces_coordinateRealisation K)
  obtain ⟨A, hA, hsel⟩ := hf.exists_finite_selection hc
  refine isPLMap_of_forall_exists_mem (finite_faces_coordinateRealisation K)
    (by rw [space_coordinateRealisation]; exact hf.1)
    (A := (hA.image fun g => g.toAffineMap).toFinset) fun x hx => ?_
  obtain ⟨g, hg, hgx⟩ := hsel x (space_coordinateRealisation K ▸ hx)
  exact ⟨g.toAffineMap, by simpa using ⟨g, hg, rfl⟩, hgx⟩

/-- A piecewise linear homeomorphism between realisations in coordinates gives one between the
standard realisations. -/
theorem nonempty_plEquiv_of_plHomeomorph (h : Canon.PLHomeomorph K L) :
    Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex)
      (onFinsupp (𝕜 := ℝ) L.toPreAbstractSimplicialComplex)) := by
  have hK := space_coordinateRealisation K
  have hL := space_coordinateRealisation L
  have hK' := fun x => Set.ext_iff.1 hK x
  have hL' := fun y => Set.ext_iff.1 hL y
  let e : PLEquiv (coordinateRealisation K) (coordinateRealisation L) :=
    { toFun := fun x => ⟨h.toFun x, (hL' _).2 (h.mapsTo ((hK' _).1 x.2))⟩
      invFun := fun y => ⟨h.invFun y, (hK' _).2 (h.mapsTo_inv ((hL' _).1 y.2))⟩
      left_inv := fun x => Subtype.ext (h.leftInvOn ((hK' _).1 x.2))
      right_inv := fun y => Subtype.ext (h.rightInvOn ((hL' _).1 y.2))
      isPLMap_toFun := isPLMap_of_isPiecewiseAffineOn h.isPiecewiseAffineOn
      isPLMap_invFun := isPLMap_of_isPiecewiseAffineOn h.isPiecewiseAffineOn_inv }
  exact ⟨((coordinateEquiv K).trans e).trans (coordinateEquiv L).symm⟩

end Geometry.SimplicialComplex

namespace TriangulationB

open Geometry.SimplicialComplex

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- Spaces triangulated by piecewise linearly homeomorphic complexes are homeomorphic. -/
theorem nonempty_homeomorph_of_plEquiv (T : TriangulationB M) (T' : TriangulationB M')
    (e : PLEquiv (onFinsupp (𝕜 := ℝ) T.complex.toPreAbstractSimplicialComplex)
      (onFinsupp (𝕜 := ℝ) T'.complex.toPreAbstractSimplicialComplex)) :
    Nonempty (M ≃ₜ M') := by
  let E := ((coordinateEquiv T.complex).symm.trans e).trans (coordinateEquiv T'.complex)
  let h : (coordinateRealisation T.complex).space ≃ₜ (coordinateRealisation T'.complex).space :=
    { toEquiv := E.toEquiv
      continuous_toFun := E.isPLMap_toFun.continuous.subtype_mk _
      continuous_invFun := E.isPLMap_invFun.continuous.subtype_mk _ }
  exact ⟨T.toHomeomorph.symm.trans ((Homeomorph.setCongr
    (space_coordinateRealisation T.complex).symm).trans (h.trans ((Homeomorph.setCongr
      (space_coordinateRealisation T'.complex)).trans T'.toHomeomorph)))⟩

/-- A triangulation carried to a homeomorphic space. -/
abbrev transHomeomorph (T : TriangulationB M) (h : M ≃ₜ M') : TriangulationB M' :=
  ofHomeomorph T.complex (T.toHomeomorph.trans h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I ∞ M] [ChartedSpace H M'] [IsManifold I ∞ M']

omit [FiniteDimensional ℝ E] in
/-- A diffeomorphism carries a smooth triangulation to a smooth triangulation. -/
theorem IsOfClass.trans_diffeomorph {T : TriangulationB M} (hT : T.IsOfClass I ∞)
    (Φ : M ≃ₘ^∞⟮I, I⟯ M') : (T.transHomeomorph Φ.toHomeomorph).IsOfClass I ∞ := by
  refine ⟨hT.1, fun s hs => ?_⟩
  obtain ⟨g, hg, hC, hinj⟩ := hT.2 s hs
  refine ⟨Φ ∘ g, fun y hy => congrArg Φ (hg y hy),
    Φ.contMDiff.comp_contMDiffOn hC, fun y hy L hL v hv hv0 hLv => ?_⟩
  have hΦ : MDifferentiableAt I I Φ.symm ((Φ ∘ g) y) :=
    Φ.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have h := hΦ.hasMFDerivAt.comp_hasMFDerivWithinAt y hL
  refine hinj y hy _ (h.congr_of_eventuallyEq ?_ ?_) v hv hv0 ?_
  · exact Filter.Eventually.of_forall fun z => (Φ.symm_apply_apply (g z)).symm
  · exact (Φ.symm_apply_apply (g y)).symm
  · show mfderiv I I Φ.symm _ (L v) = 0
    rw [hLv, map_zero]

omit [FiniteDimensional ℝ E] in
/-- A triangulation that is a smooth complex read on the coordinate simplices is smooth. -/
theorem isOfClass_infty_of_isSmoothComplexIn {m : ℕ} {K : SimplicialComplex ℝ (Fin m → ℝ)}
    {h : (Fin m → ℝ) → M} (hh : Canon.IsSmoothComplexIn I K h) {T : TriangulationB M}
    {ι : Fin T.numVertices ↪ (Fin m → ℝ)} (hfaces : ∀ s ∈ T.complex.faces, s.map ι ∈ K.faces)
    (hT : ∀ x : T.complex.stdRealization,
      T.toHomeomorph x = h (∑ i, (x : Fin T.numVertices → ℝ) i • ι i)) : T.IsOfClass I ∞ := by
  classical
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  refine ⟨by simp, fun s hs => ?_⟩
  obtain ⟨g', hg', -, hinj⟩ := (isOfClass_one_of_isSmoothComplexIn hh hfaces hT).2 s hs
  obtain ⟨g, O, -, hsO, hg, heq, -⟩ := hh.smooth _ (hfaces s hs)
  let F : (Fin T.numVertices → ℝ) →L[ℝ] (Fin m → ℝ) :=
    (Fintype.linearCombination ℝ ι).toContinuousLinearMap
  have hF : ∀ x, F x = ∑ i, x i • ι i := fun x => Fintype.linearCombination_apply ..
  have hmem : ∀ x ∈ closedFace s,
      F x ∈ convexHull ℝ ((s.map ι : Finset _) : Set (Fin m → ℝ)) := by
    intro x hx
    rw [hF, ← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hx.2 i hi, zero_smul]]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hx.1.1 i)
      ((Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hx.2 i hi).trans hx.1.2)
      fun i hi => subset_convexHull ℝ _ (Finset.mem_map_of_mem ι hi)
  have hgh : ∀ y : T.complex.stdRealization,
      (y : Fin T.numVertices → ℝ) ∈ closedFace s → g (F y) = T.toHomeomorph y := fun y hy => by
    refine ((hT y).trans ?_).symm
    rw [← hF]
    exact heq (hmem _ hy)
  refine ⟨g ∘ F, hgh, hg.comp F.contMDiff.contMDiffOn fun x hx => hsO (hmem x hx),
    fun y hy L hL => hinj y hy L (hL.congr_of_eventuallyEq ?_ ?_)⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hg' ⟨z, mem_iUnion₂.2 ⟨s, hs, hz⟩⟩ hz).trans (hgh ⟨z, mem_iUnion₂.2 ⟨s, hs, hz⟩⟩ hz).symm
  · exact (hg' ⟨y, mem_iUnion₂.2 ⟨s, hs, hy⟩⟩ hy).trans (hgh ⟨y, mem_iUnion₂.2 ⟨s, hs, hy⟩⟩ hy).symm

/-- A closed smooth manifold has a smooth triangulation. -/
theorem exists_isOfClass_infty [T2Space M] [CompactSpace M] [Nonempty M]
    [BoundarylessManifold I M] : ∃ T : TriangulationB M, T.IsOfClass I ∞ := by
  obtain ⟨m, K, h, T, ι, hh, hfaces, hT⟩ :=
    Canon.exists_isSmoothComplexIn_triangulation I (M := M)
  exact ⟨ofHomeomorph T.complex T.homeo,
    isOfClass_infty_of_isSmoothComplexIn hh (fun s hs => (hfaces s).1 hs) hT⟩

/-- Whitehead's uniqueness: smooth triangulations of diffeomorphic closed manifolds have
piecewise linearly homeomorphic complexes. -/
theorem nonempty_plEquiv_of_diffeomorph [T2Space M'] [CompactSpace M'] [BoundarylessManifold I M']
    {T : TriangulationB M} {T' : TriangulationB M'} (hT : T.IsOfClass I ∞)
    (hT' : T'.IsOfClass I ∞) (Φ : M ≃ₘ^∞⟮I, I⟯ M') :
    Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) T.complex.toPreAbstractSimplicialComplex)
      (onFinsupp (𝕜 := ℝ) T'.complex.toPreAbstractSimplicialComplex)) := by
  have : IsManifold I 1 M' := IsManifold.of_le (n := ∞) (by simp)
  have h1 : ∀ S : TriangulationB M', S.IsOfClass I ∞ → S.IsOfClass I 1 := fun S hS =>
    ⟨le_rfl, fun s hs => (hS.2 s hs).imp fun g hg => ⟨hg.1, hg.2.1.of_le (by simp), hg.2.2⟩⟩
  obtain ⟨h, -⟩ := (h1 _ (hT.trans_diffeomorph Φ)).exists_plHomeomorph (h1 _ hT')
  exact nonempty_plEquiv_of_plHomeomorph h

end TriangulationB
