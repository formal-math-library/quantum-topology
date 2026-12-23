/-
Smoothings and slices do not depend on the triangulation.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Slicing
import Canon.Lemmas.SharedLemmasB.FiniteTriangulations
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Topology.PiecewiseLinear.LocallyFinite.Sanity

/-!
# Smoothings and slices for two triangulations of one piecewise linear manifold

Let `P` and `Q` be piecewise linear structures on `M` between which the identity of `M` is
piecewise linear both ways. Then `P` and `Q` have the same smoothings, the same surfaces, the same
Morse functions and the same slice functions.

## Main results

* `ComplementaryLemmas.isSmoothing_congr`: the smoothings agree.
* `ComplementaryLemmas.isSliceOfType_congr`: being a slice of a given type does not depend on the
  triangulation.
* `ComplementaryLemmas.isSmoothing_of_subdivision`: a smooth subdivision of the triangulation shows that
  the manifold is a smoothing.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Manifold
open scoped Manifold ContDiff

namespace ComplementaryLemmas

/-- Piecewise linear maps between piecewise linear manifolds compose. -/
theorem isPLMap_comp {a b c : ℕ} {M N O : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace O] {P : PLManifold a M} {Q : PLManifold b N} {R : PLManifold c O}
    {f : M → N} {g : N → O} (hf : P.IsPLMap Q f) (hg : Q.IsPLMap R g) : P.IsPLMap R (g ∘ f) := by
  have hP := P.isCombinatorialManifoldWithBoundary.1
  have hQ := Q.isCombinatorialManifoldWithBoundary.1
  have h := PiecewiseLinearMapSanity.isPLMap_of_isPiecewiseLinear hP
    (PiecewiseLinearMapSanity.isPiecewiseLinear_comp hP hQ
      (LocallyFiniteSanity.isPiecewiseLinear_of_isPLMap hQ
        (f := fun x => Q.homeo.symm (f (P.homeo x))) hf)
      (LocallyFiniteSanity.isPiecewiseLinear_of_isPLMap R.isCombinatorialManifoldWithBoundary.1
        (f := fun x => R.homeo.symm (g (Q.homeo x))) hg))
  simpa [PLManifold.IsPLMap, Function.comp_def] using h

variable {M : Type} [TopologicalSpace M] {P Q : PLManifold 3 M}

/-- The stored triangulation is given by the stored homeomorphism. -/
theorem spaceTriangulation_homeo (P : PLManifold 3 M) (x : P.complex.space) :
    (spaceTriangulation P).homeo x = P.homeo x :=
  Homeomorph.ofTopologyEq_apply P.homeo _ rfl x

/-- A manifold with a piecewise linear structure is compact. -/
theorem compactSpace_of_plManifold (P : PLManifold 3 M) : CompactSpace M := by
  have : CompactSpace P.complex.space := isCompact_iff_compactSpace.1
    (isCompact_space_of_finite_faces P.isCombinatorialManifoldWithBoundary.1)
  exact P.homeo.compactSpace

/-- Two piecewise linear structures on `M` between which the identity is piecewise linear have the
same smoothings. -/
theorem isSmoothing_congr [ChartedSpace (EuclideanHalfSpace 3) M] (h : P.IsPLMap Q id)
    (h' : Q.IsPLMap P id) : P.IsSmoothing ↔ Q.IsSmoothing := by
  suffices key : ∀ {P Q : PLManifold 3 M}, P.IsPLMap Q id → Q.IsPLMap P id → P.IsSmoothing →
      Q.IsSmoothing from ⟨key h h', key h' h⟩
  rintro P Q h h' ⟨hM, F, _, _, S, hS, hPS⟩
  have := compactSpace_of_plManifold P
  have hP := P.isCombinatorialManifoldWithBoundary.1
  have hQ := Q.isCombinatorialManifoldWithBoundary.1
  refine ⟨hM, F, inferInstance, inferInstance, S, hS, ?_⟩
  have hQP : IsPLHomeomorphism (K := Q.complex) (L := P.complex)
      (Q.homeo.toEquiv.trans P.homeo.symm.toEquiv) :=
    ⟨LocallyFiniteSanity.isPiecewiseLinear_of_isPLMap hP h',
      LocallyFiniteSanity.isPiecewiseLinear_of_isPLMap hQ h⟩
  have h1 := LocallyFiniteSanity.isPLHomeomorphism_trans hQ hP
    (SharedLemmasB.FiniteTriangulations.finite_of_compactSpace S) hQP hPS
  have heq : ((spaceTriangulation Q).homeo.toEquiv.trans S.homeo.symm.toEquiv :
      Q.complex.space ≃ S.complex.space) =
      (Q.homeo.toEquiv.trans P.homeo.symm.toEquiv).trans
        ((spaceTriangulation P).homeo.toEquiv.trans S.homeo.symm.toEquiv) :=
    Equiv.ext fun x => congrArg S.homeo.symm <| (spaceTriangulation_homeo Q x).trans <|
      ((spaceTriangulation_homeo P _).trans (P.homeo.apply_symm_apply _)).symm
  exact (congrArg (IsPLHomeomorphism (K := Q.complex) (L := S.complex)) heq).mpr h1

/-- Two piecewise linear structures on `M` between which the identity is piecewise linear have the
same surfaces. -/
theorem isPLSurface_congr (h : P.IsPLMap Q id) (h' : Q.IsPLMap P id) (S : Set M) :
    IsPLSurface P S ↔ IsPLSurface Q S :=
  ⟨fun ⟨R, hR⟩ => ⟨R, (isPLMap_comp hR h : R.IsPLMap Q (id ∘ (↑)))⟩,
    fun ⟨R, hR⟩ => ⟨R, (isPLMap_comp hR h' : R.IsPLMap P (id ∘ (↑)))⟩⟩

/-- Whether a piecewise linear manifold is a slice of a given type does not depend on the
triangulation by which it is given. -/
theorem isSliceOfType_congr (h : P.IsPLMap Q id) (h' : Q.IsPLMap P id) (N₀ N₁ : Set M)
    (τ : Option CriticalPointType) : P.IsSliceOfType N₀ N₁ τ ↔ Q.IsSliceOfType N₀ N₁ τ := by
  refine exists_congr fun _ => exists_congr fun f => ?_
  unfold PLManifold.IsSliceFunctionOfType
  rw [isSmoothing_congr h h', isPLSurface_congr h h' N₀, isPLSurface_congr h h' N₁]

/-- A smooth manifold with a subdivision of the triangulation of `P` as a smooth triangulation is a
smoothing of `P`. -/
theorem isSmoothing_of_subdivision [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {T : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin P.N))}
    (h : T.space = P.complex.space) (hT : T.faces.Finite)
    (hsub : ∀ t ∈ T.faces, ∃ s ∈ P.complex.faces,
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin P.N))) ⊆ convexHull ℝ ↑s)
    (hsmooth : T.IsPiecewiseSmoothImmersion (𝓡∂ 3) fun x => P.homeo ⟨x, h.subset x.2⟩) :
    P.IsSmoothing := by
  let e : T.space ≃ₜ M := (Homeomorph.setCongr h).trans P.homeo
  let S : SpaceTriangulation M (EuclideanSpace ℝ (Fin P.N)) :=
    ⟨T, e.ofTopologyEq (iSup_coinduced_eq_of_finite hT) rfl⟩
  have hS : ∀ x : T.space, S.homeo x = P.homeo ⟨x, h.subset x.2⟩ := fun x =>
    Homeomorph.ofTopologyEq_apply e _ rfl x
  refine ⟨inferInstance, _, inferInstance, inferInstance, S, ?_, ?_⟩
  · have : (fun x : T.space => S.homeo x) = fun x : T.space => P.homeo ⟨x, h.subset x.2⟩ :=
      funext hS
    exact (congrArg (T.IsPiecewiseSmoothImmersion (𝓡∂ 3)) this).mpr hsmooth
  · have heq : ((spaceTriangulation P).homeo.toEquiv.trans S.homeo.symm.toEquiv :
        P.complex.space ≃ T.space) = (Equiv.setCongr h).symm :=
      Equiv.ext fun x => S.homeo.symm_apply_eq.2 <|
        (spaceTriangulation_homeo P x).trans (hS ((Equiv.setCongr h).symm x)).symm
    exact (congrArg (IsPLHomeomorphism (K := P.complex) (L := T)) heq).mpr
      (LocallyFiniteSanity.isPLHomeomorphism_symm
        (LocallyFiniteSanity.isPLHomeomorphism_of_isSubdivisionOf
          (K' := T) (K := P.complex) ⟨h, hsub, fun _ _ => hT.subset fun _ hs => hs.1⟩))

end ComplementaryLemmas
