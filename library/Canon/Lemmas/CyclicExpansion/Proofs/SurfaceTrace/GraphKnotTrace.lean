/-
The normalised trace of a coloured graph knot as the trace of the quantum representation.
-/
import Canon.Bridge.Proofs.QuantumRep.GraphKnotBridge
import Canon.Bridge.Proofs.Surface.EulerChar
import Canon.Lemmas.CyclicExpansion.Proofs.SurfaceTrace.LoopOperator
import Canon.Lemmas.CyclicExpansion.Proofs.SurfaceTrace.SkeinAction
import Canon.Lemmas.LinearAlgebra.EndRepresentation
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.Dimension
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.SurfaceGroup
import Canon.Lemmas.WRT.PointStateSpace.Parity

/-!
# The trace of the quantum representation of a surface group

A loop on a closed surface lifts to a banded knot in the product of the surface and the circle.  The
normalised trace of this knot at a colour, a limit of values of the coloured Jones polynomial of a
presentation, is the trace of the operator of the loop on the space of the surface with a point of
this colour, over the dimension of the space of the surface.  The skein algebra of the surface
without the point acts on this space and on the slice of the colour in the state space of the next
genus, where the trace is known; a representation of an endomorphism algebra whose commutant is
diagonal is one copy of the standard one, so the two operators have the same trace.

## Main results

* `FurtherNotions.PointAction.finrank_stateSpace_eq`
* `FurtherNotions.PointAction.exists_trace_eq`
* `FurtherNotions.PointAction.exists_monoidHom_trace_eq`
-/

open scoped Manifold ContDiff
open BordismB Function Module FurtherNotions.MarkedPoints Set StatementNotions WRT

noncomputable section

namespace FurtherNotions.PointAction

open LinearEquiv (ProjGenLinGroup quotientCenterEquivAlgAut)
open QuantumRep (punctured thickenedHomeo puncturedOperatorMap)

/-- The vector space of a closed surface of genus `g` has the dimension of the state space of the
standard handlebody of genus `g`. -/
theorem finrank_stateSpace_eq {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (S : ExtendedSurface) {g : ℕ} (hS : Surface.IsOfType S.surface.carrier g 0 0) :
    finrank ℂ (StateSpace p A S) = finrank ℂ (Canon.bhmvStateSpace ℂ A [g]) := by
  obtain ⟨θ, hθ⟩ := Classical.axiom_of_choice fun W =>
    ((Canon.exists_bhmv_tqft_proved p hp A hA).1 W).exists
  have := hS.connectedSpace
  have : ConnectedSpace S.toOther.surface.carrier := ‹ConnectedSpace S.surface.carrier›
  have : ConnectedSpace S.toOther.surface.reverse.carrier := ‹ConnectedSpace S.surface.carrier›
  have : ConnectedSpace (Canon.StandardCollar.surface g).carrier :=
    inferInstanceAs (ConnectedSpace (Canon.RegularFunction.ZeroSet _))
  obtain ⟨e, he⟩ := Canon.StandardSurface.exists_diffeomorph_of_hasEulerChar
    (S := S.toOther.surface.reverse) (S' := Canon.StandardCollar.surface g)
    (by simpa using hS.hasEulerChar) (Canon.StandardSurface.hasEulerChar_surface g)
  exact (stateSpaceEquiv hp hA hθ S).finrank_eq.trans (Canon.bhmvSpace.finrank_eq_of_collar hp hA hθ
    ((Canon.StandardCollar.isBoundaryCollar g).comp_diffeomorph e he))

/-- **The normalised trace of a graph knot** as the trace of an operator that conjugates as the
point push along the loop, for an even colour of the marked point. -/
theorem exists_trace_eq_of_even {S : ExtendedSurface} {g : ℕ}
    (hS : Surface.IsOfType S.surface.carrier g 0 0) (hg : 2 ≤ g) {r : ℕ} (hr : 3 ≤ r)
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)}) {i : Fin (r - 1)} (hi2 : Even (i : ℕ))
    {x₀ : S.surface.carrier} {P : BandedPoints S} (hP : markedPoints P = {x₀})
    (hi : ∀ j, P.colour j = i) {γ : FundamentalGroup S.surface.carrier x₀} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {φ : M → S.surface.carrier × Circle}
    (hφ : o.IsProduct S.surface.orientation Surface.circleOrientation φ)
    {K : Knot.Link (𝓡 3) M 1} {TK : Knot.Tube K} (hK : TK.IsGraphOf (𝓡 2) φ γ) {t : ℂ}
    (ht : IsColouredLinkTrace (A : ℂˣ) r o TK (fun _ => i + 1) t) :
    ∃ T : PointStateSpace (2 * r) A P ≃ₗ[ℂ] PointStateSpace (2 * r) A P,
      IsOfFinOrder (LinearMap.det (T : Module.End ℂ (PointStateSpace (2 * r) A P))) ∧
      t = LinearMap.trace ℂ _ (T : Module.End ℂ (PointStateSpace (2 * r) A P)) /
        finrank ℂ (StateSpace (2 * r) A S) ∧
      ∀ (f : Surface.diffeoGroup S.surface.orientation {x₀}) (h : PreservingDiffeo P),
        Surface.Mod.pointPush S.surface.orientation x₀ BoundarylessManifold.isInteriorPoint γ =
          QuotientGroup.mk f →
        (∀ x, h.1.1 x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) →
        ∀ ρ, IsRibbonQuantumRepresentation (2 * r) A P ρ → ∀ (n : ℤ) X,
          (ρ (RibbonClass.mk h, n)).conj X = T.conj X := by
  have hir := i.2
  have hA := A.2
  have hA' : orderOf (A : ℂˣ) = 2 * (2 * r) := A.2.eq_orderOf.symm.trans (by ring)
  have h4 : orderOf ((A : ℂˣ) ^ 4) = r := (hA.pow (by omega) rfl).eq_orderOf.symm
  have := hS.compactSpace
  have := hS.connectedSpace
  have : SecondCountableTopology S.surface.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _
  -- the graph knot and its operator
  have hknot := hK.exists_isGraphKnot ⟨_, hS⟩ hφ
  obtain ⟨x₁, q, N, Φ, e, L, hΦ, he, hL, hLe⟩ := hknot
  have : ConnectedSpace N.carrier := e.toHomeomorph.surjective.connectedSpace e.continuous
  have hdiagram := N.exists_isLinkPresentedBy (L.map e.contMDiff e.injective
    fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective)
  obtain ⟨D, S', hD⟩ := hdiagram
  have ht' := (ht.map Φ hΦ).isNormalisedTrace (by omega) (hLe ▸ hD) (RingHom.id ℂ)
  let n : Canon.QuantumRep.suTwoColours (orderOf ((A : ℂˣ) ^ 4)) :=
    ⟨i, Finset.mem_range.2 (by omega)⟩
  have hloop := Canon.QuantumRep.exists_loopOperator (o := S.surface.orientation.toOther) hg
    hS.isSurfaceOfType hr hA n hi2 q hL e hD he (t := t) (by simpa using ht')
  obtain ⟨W, i₁, i₂, i₃, i₄, α, T, ⟨ι, b, hb⟩, hT, htr, hpush⟩ := hloop
  -- the skein algebra acts on both spaces
  have hc : ∀ j, P.colour j ∈ theoryColours (2 * r) := fun j => by
    rw [hi, theoryColours, if_pos (even_two_mul r), Nat.mul_div_cancel_left r two_pos]
    exact QuantumRep.mem_colours.2 (by omega)
  have hskein := exists_skeinAlgHom (by omega) hA' hP ⟨x₀, rfl⟩ hc 0 (d := fun _ => (i : ℕ))
    fun j => (hi j).symm
  obtain ⟨m, hm, hker, hconj⟩ := hskein
  have hop := QuantumRep.exists_operatorAlgHom S.surface.orientation (A : ℂˣ)
    (Finset.coe_singleton x₀).symm 0 n
  obtain ⟨π, hπ, hπ0, hπf⟩ := hop
  have hequiv := Module.End.exists_equiv_conj_eq_of_surjective hm hπ
    (fun x hx => hπ0 x (hker x hx)) α b hb
  obtain ⟨Θ, hΘ⟩ := hequiv
  have hU := Module.End.exists_linearEquiv_of_isUnit_det Θ hT.isUnit
  obtain ⟨U, hU1, hU2, hU3⟩ := hU
  have hpush₀ := QuantumRep.exists_isPointPush_pointPush S.surface.orientation x₀ γ
  obtain ⟨f₀, f₀', φ₀, hmk, hff, hφ₀, hf₀⟩ := hpush₀
  refine ⟨U, hU1 ▸ hT, ?_, fun f h hf hfh ρ hρ k X => hU3 X _ ?_⟩
  · rw [hU2, finrank_stateSpace_eq (by omega) (IsPrimitiveRoot.coe_units_iff.2
      (by rwa [← mul_assoc])) S hS]
    exact htr
  · obtain ⟨x, rfl⟩ := hm X
    rw [← hconj f₀ f h (hmk.trans hf) hfh ρ hρ k x, ← hΘ, ← hΘ, hπf f₀ f₀' hff x]
    exact hpush f₀' φ₀ hφ₀ hf₀ (π x)

/-- The same for every colour: for an odd colour the space and the trace are zero. -/
theorem exists_trace_eq {S : ExtendedSurface} {g : ℕ}
    (hS : Surface.IsOfType S.surface.carrier g 0 0) (hg : 2 ≤ g) {r : ℕ} (hr : 3 ≤ r)
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)}) {i : Fin (r - 1)} {x₀ : S.surface.carrier}
    {P : BandedPoints S} (hP : markedPoints P = {x₀}) (hi : ∀ j, P.colour j = i)
    {γ : FundamentalGroup S.surface.carrier x₀} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {φ : M → S.surface.carrier × Circle}
    (hφ : o.IsProduct S.surface.orientation Surface.circleOrientation φ)
    {K : Knot.Link (𝓡 3) M 1} {TK : Knot.Tube K} (hK : TK.IsGraphOf (𝓡 2) φ γ) {t : ℂ}
    (ht : IsColouredLinkTrace (A : ℂˣ) r o TK (fun _ => i + 1) t) :
    ∃ T : PointStateSpace (2 * r) A P ≃ₗ[ℂ] PointStateSpace (2 * r) A P,
      IsOfFinOrder (LinearMap.det (T : Module.End ℂ (PointStateSpace (2 * r) A P))) ∧
      t = LinearMap.trace ℂ _ (T : Module.End ℂ (PointStateSpace (2 * r) A P)) /
        finrank ℂ (StateSpace (2 * r) A S) ∧
      ∀ (f : Surface.diffeoGroup S.surface.orientation {x₀}) (h : PreservingDiffeo P),
        Surface.Mod.pointPush S.surface.orientation x₀ BoundarylessManifold.isInteriorPoint γ =
          QuotientGroup.mk f →
        (∀ x, h.1.1 x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) →
        ∀ ρ, IsRibbonQuantumRepresentation (2 * r) A P ρ → ∀ (n : ℤ) X,
          (ρ (RibbonClass.mk h, n)).conj X = T.conj X := by
  by_cases hi2 : Even (i : ℕ)
  · exact exists_trace_eq_of_even hS hg hr A hi2 hP hi hφ hK ht
  have hsub : Subsingleton (Fin P.count) := ⟨fun j j' =>
    (P.interval_injective j j' 0 (by norm_num) 0 (by norm_num)
      ((hP.subset ⟨j, rfl⟩).trans (hP.subset ⟨j', rfl⟩).symm)).1⟩
  obtain ⟨j, -⟩ := hP.superset rfl
  have : Subsingleton (PointStateSpace (2 * r) A P) := PointStateSpace.subsingleton_of_odd _ _ (by
    rw [BandedPoints.strandCount, Fintype.sum_subsingleton _ j, hi]
    exact Nat.not_even_iff_odd.1 hi2)
  have := hS.connectedSpace
  obtain ⟨x₁, q, N, Φ, e, L, hΦ, he, hL, hLe⟩ := hK.exists_isGraphKnot ⟨_, hS⟩ hφ
  have : ConnectedSpace N.carrier := e.toHomeomorph.surjective.connectedSpace e.continuous
  obtain ⟨D, S', hD⟩ := N.exists_isLinkPresentedBy (L.map e.contMDiff e.injective
    fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective)
  have ht0 : t = 0 := hD.eq_zero_of_isGraphKnot hL e _ (Nat.even_add_one.2 hi2)
    ((ht.map Φ hΦ).isNormalisedTrace (by omega) (hLe ▸ hD) (RingHom.id ℂ))
  refine ⟨.refl ℂ _, ?_, ?_, fun _ _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  · rw [LinearEquiv.refl_toLinearMap, LinearMap.det_id]
    exact IsOfFinOrder.one
  · rw [ht0, Subsingleton.elim (LinearEquiv.refl ℂ (PointStateSpace (2 * r) A P) :
      Module.End ℂ (PointStateSpace (2 * r) A P)) 0, map_zero, zero_div]

/-- **The normalised trace of a coloured graph knot is the trace of the quantum representation.**
Let `Σ` be a closed surface of genus `g ≥ 2` with one banded point, centred at the base point `x₀`
and of colour `i ≤ r - 2`, and let `ρ` be the quantum representation, at level `p = 2 r`, of its
extended mapping class group on the space `V_p(Σ, i)`.  On this space the quantum representation of
the fundamental group at the colour `i` is the conjugation by a homomorphism `q` to
`PGL(V_p(Σ, i))`, which sends a loop to the class of the operators `ρ` of a diffeomorphism that
pushes `x₀` once around it.  Let a banded knot of the loop `γ` in the product of `Σ` and the circle,
with `i + 1` in the numbering of the colours by dimensions, have the normalised trace `t`.  Then `t`
is the trace of `q γ` over the dimension of `V_p(Σ)`: the trace of the automorphisms in the class
`q γ` whose determinant is a root of unity, which is defined up to a root of unity as the banded
structure is arbitrary. -/
theorem exists_monoidHom_trace_eq {S : ExtendedSurface} {g : ℕ}
    (hS : Surface.IsOfType S.surface.carrier g 0 0) (hg : 2 ≤ g) {r : ℕ} (hr : 3 ≤ r)
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)}) (i : Fin (r - 1)) {x₀ : S.surface.carrier}
    {P : BandedPoints S} (hP : markedPoints P = {x₀}) (hi : ∀ j, P.colour j = i)
    {ρ : RibbonExtendedClass P →* (PointStateSpace (2 * r) A P ≃ₗ[ℂ] PointStateSpace (2 * r) A P)}
    (hρ : IsRibbonQuantumRepresentation (2 * r) A P ρ) :
    ∃ (Ψ : QuantumRep.OperatorSpace S.surface.orientation {x₀} A 0 (fun _ => (i : ℕ)) ≃ₗ[ℂ]
        Module.End ℂ (PointStateSpace (2 * r) A P))
      (q : FundamentalGroup S.surface.carrier x₀ →*
        ProjGenLinGroup ℂ (PointStateSpace (2 * r) A P)),
      (∀ γ x, Ψ (QuantumRep.surfaceGroupRep S.surface.orientation x₀ r A γ i x) =
        quotientCenterEquivAlgAut ℂ _ (q γ) (Ψ x)) ∧
      ∀ γ, (∃ (f : Surface.diffeoGroup S.surface.orientation {x₀}) (h : PreservingDiffeo P),
          Surface.Mod.pointPush S.surface.orientation x₀ BoundarylessManifold.isInteriorPoint γ =
            QuotientGroup.mk f ∧ (∀ x, h.1.1 x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) ∧
          ∀ n : ℤ, q γ = QuotientGroup.mk (ρ (RibbonClass.mk h, n))) ∧
        ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
          [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
          {φ : M → S.surface.carrier × Circle},
          o.IsProduct S.surface.orientation Surface.circleOrientation φ →
          ∀ {K : Knot.Link (𝓡 3) M 1} {TK : Knot.Tube K}, TK.IsGraphOf (𝓡 2) φ γ →
          ∀ {t : ℂ}, IsColouredLinkTrace (A : ℂˣ) r o TK (fun _ => i + 1) t →
          ∃ T : PointStateSpace (2 * r) A P ≃ₗ[ℂ] PointStateSpace (2 * r) A P,
            QuotientGroup.mk T = q γ ∧
            IsOfFinOrder (LinearMap.det (T : Module.End ℂ (PointStateSpace (2 * r) A P))) ∧
            t = LinearMap.trace ℂ _ (T : Module.End ℂ (PointStateSpace (2 * r) A P)) /
              finrank ℂ (StateSpace (2 * r) A S) := by
  have := hS.connectedSpace
  obtain ⟨Ψ, q, hq, hqρ⟩ := exists_monoidHom_surfaceGroupRep_eq A i hP hi hρ
  refine ⟨Ψ, q, hq, fun γ => ?_⟩
  obtain ⟨⟨f, h, hf, hh⟩, hγ⟩ := hqρ γ
  refine ⟨⟨f, h, hf, hh, hγ f h hf hh⟩, fun hφ _ _ hK _ ht => ?_⟩
  obtain ⟨T, hT, htr, hconj⟩ := exists_trace_eq hS hg hr A hP hi hφ hK ht
  refine ⟨T, ?_, hT, htr⟩
  rw [hγ f h hf hh 0]
  exact (quotientCenterEquivAlgAut ℂ _).injective
    (AlgEquiv.ext fun X => (hconj f h hf hh ρ hρ 0 X).symm)

end FurtherNotions.PointAction
