/-
The value of a framed link in the basis of multicurves, as a state sum.
-/
import Canon.Lemmas.Export.Skein.CompactCurve
import Canon.Lemmas.Export.Skein.StateSum
import Canon.Lemmas.Skein.Fibred.DiagramMap
import Canon.Lemmas.SurfaceDiagram.SmoothMulticurve

/-!
# The state sum of a framed link in the basis of multicurves

The components of a link diagram without crossings on a surface without marked points are smooth
simple closed curves, so its trivial loops are the components bounding smooth discs and the rest
is a smooth multicurve.  The diagram map of a fibred three-manifold, followed by the coordinates
in the basis of multicurves, sends a framed link with regular shadow to the power of `-A³` given
by its half twists times the sum over the states of `A` to the exponent of the state, the loop
value to the number of trivial circles, and the class of the other circles.

## Main results

* `Export.isSmoothSimpleClosedCurve_connectedComponentIn`: components without crossings.
* `Export.loops_isTrivialLoop`: the trivial loops are the components bounding discs.
* `Export.exists_linearMap_stateSum`: the linear map and its values.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Export

open Skein Skein.Fibred Skein.SurfaceDiagram Surface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A component of a link diagram without crossings on a surface without marked points is a
smooth simple closed curve. -/
theorem isSmoothSimpleClosedCurve_connectedComponentIn {D : SurfaceDiagram (∅ : Set F)}
    (hD : D.crossings = ∅) {q : F} (hq : q ∈ D.carrier) :
    IsSmoothSimpleClosedCurve (connectedComponentIn D.carrier q) := by
  have hK := exists_isCrossingAt_of_local_model D
  obtain ⟨W, hW, hWeq⟩ := exists_isOpen_connectedComponentIn_eq hK q
  refine isSmoothSimpleClosedCurve_of_isArcAt
    (D.isCompact_carrier.of_isClosed_subset
      (isClosed_connectedComponentIn D.isCompact_carrier q)
      (connectedComponentIn_subset _ _)) (isConnected_connectedComponentIn_iff.2 hq) fun x hx => ?_
  have hx' : x ∈ D.carrier := connectedComponentIn_subset _ _ hx
  have hxW : x ∈ W := (hWeq.subset hx).2
  rw [hWeq]
  refine (isArcAt_congr hW hxW (K' := D.carrier) (by rw [inter_assoc, inter_self])).2 ?_
  rcases D.local_model x hx' with h | h | h
  · exact h
  · exact (notMem_empty x (hD.subset h)).elim
  · obtain ⟨-, b, hb, -⟩ := D.end_mem x hx' (isBoundaryPoint_of_isEndAt h)
    exact absurd hb (notMem_empty b)

/-- The trivial loops of a diagram without crossings are its components bounding smooth discs. -/
theorem loops_isTrivialLoop {D : SurfaceDiagram (∅ : Set F)} (hD : D.crossings = ∅) :
    loops IsTrivialLoop D =
      {C | ∃ q ∈ D.carrier, C = connectedComponentIn D.carrier q ∧ BoundsSmoothDisk C} := by
  ext C
  constructor
  · rintro ⟨q, hq, rfl, hT, -⟩
    exact ⟨q, hq, rfl, hT.resolve_right
      (not_not.2 (isSmoothSimpleClosedCurve_connectedComponentIn hD hq))⟩
  · rintro ⟨q, hq, rfl, hb⟩
    exact ⟨q, hq, rfl, Or.inl hb, by rw [hD]; exact disjoint_empty _⟩

/-- The circles of a diagram without crossings which bound no smooth disc form a smooth
multicurve. -/
theorem isSmoothMulticurve_carrier_diff_discs {D : SurfaceDiagram (∅ : Set F)}
    (hD : D.crossings = ∅) :
    IsSmoothMulticurve (D.carrier \
      ⋃₀ {C | ∃ q ∈ D.carrier, C = connectedComponentIn D.carrier q ∧ BoundsSmoothDisk C}) := by
  rw [← loops_isTrivialLoop hD, ← carrier_strip]
  exact isSmoothMulticurve_carrier (isMulticurveOf_strip IsTrivialLoop hD)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- **The state sum of a framed link.**  For a smoothly fibred map there is a linear map from the
skein module to the free module on the isotopy classes of multicurves whose value on a framed
link reaching a regular band germ is the state sum of any shadow diagram of the germ, for any
crossing charts with disjoint domains, times the power of `-A³` given by the half twists. -/
theorem exists_linearMap_stateSum {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsSmoothlyFibred o p) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ f : SkeinModule o R A →ₗ[R] (SmoothMulticurveClass F →₀ R),
      ∀ (L : FramedLink I M) (n : ℕ) (g : Fin n → ℝ × ℝ → M), Reaches I L g →
        IsRegularGerm o p g → ∀ (D : SurfaceDiagram (∅ : Set F)) (h : ℤ),
        IsShadowDiagram o p (fun i u => g i (u, 0)) D → IsHalfTwistNumber o p g h →
        ∀ (e : F → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (s : Finset F),
        (∀ x ∈ s, IsCrossingChart D x (e x)) →
        ((s : Set F).PairwiseDisjoint fun x => (e x).source) →
        ∀ Dst : Finset F → SurfaceDiagram (∅ : Set F),
        (∀ S ⊆ s, open Classical in IsResolution D (Dst S) e s
          fun x => if x ∈ S then smoothingA else smoothingB) →
        ∀ h0 : ∀ S, (Dst S).crossings = ∅,
          f (SkeinModule.mk o R A L) = (((-(A ^ 3)) ^ (h / 2) : Rˣ) : R) •
            ∑ S ∈ s.powerset, ((A ^ (2 * (S.card : ℤ) - s.card) : Rˣ) : R) •
              (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^
                {C | ∃ q ∈ (Dst S).carrier, C = connectedComponentIn (Dst S).carrier q ∧
                  BoundsSmoothDisk C}.ncard •
              Finsupp.single
                (SmoothMulticurveClass.mk _ (isSmoothMulticurve_carrier_diff_discs (h0 S))) 1 := by
  classical
  obtain ⟨Φ, hval, -⟩ := exists_linearMap_shadow hp R A (T := IsTrivialLoop) fun C hC => Or.inl hC
  obtain ⟨b₀, hb₀⟩ := exists_basis_loopSkein_smoothMulticurveClass (F := F) R A
  refine ⟨b₀.repr.toLinearMap.comp Φ, fun L n g hreach hg D h hD hh e s he hd Dst hDst h0 => ?_⟩
  have hx : Φ (SkeinModule.mk o R A L) =
      (((-(A ^ 3)) ^ (h / 2) : Rˣ) : R) • LoopSkein.mk IsTrivialLoop R A D :=
    IsLinkValue.unique hp (fun C hC => Or.inl hC) (hval L)
      (hreach.isLinkValue hp (fun C hC => Or.inl hC) hg ⟨D, h, hD, hh, rfl⟩)
  rw [LinearMap.comp_apply, hx, map_smul,
    loopSkein_mk_eq_stateSum IsTrivialLoop R A he hd Dst hDst, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [LoopSkein.mk_eq_pow_smul_strip IsTrivialLoop R A _ (Dst S) (h0 S) rfl, map_smul, map_smul]
  have hm : IsSmoothMulticurve (strip IsTrivialLoop (Dst S)).carrier :=
    isSmoothMulticurve_carrier (isMulticurveOf_strip IsTrivialLoop (h0 S))
  rw [← hb₀ _ hm (by rw [crossings_strip, h0 S]), LinearEquiv.coe_coe, Module.Basis.repr_self,
    loops_isTrivialLoop (h0 S)]
  congr 2
  · congr 1
    ring
  · congr 1
    refine congrArg (Quot.mk _) (Subtype.ext ?_)
    show (strip IsTrivialLoop (Dst S)).carrier = _
    rw [carrier_strip, loops_isTrivialLoop (h0 S)]

end Export
