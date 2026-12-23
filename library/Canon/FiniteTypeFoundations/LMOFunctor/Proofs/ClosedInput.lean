/-
The LMO functor on cobordisms between discs and the Århus integral of the capped manifolds.
-/
import Canon.Aarhus.Proofs.SurgerySide
import Canon.Bridge.Proofs.LMO.ClosedMoves
import Canon.FiniteTypeFoundations.LMOFunctor.Invariant
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Capping.Congr
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Capping.Exists
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Capping.Surgery
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.ClosedIntegral
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Uniqueness
import Canon.Lemmas.FiniteTypeFoundations.Capping.HomologySphere
import Canon.Lemmas.FiniteTypeFoundations.Capping.Unique
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ReadsLinking
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Exists
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.TubesExist
import Canon.Lemmas.Tangle.Closure.Existence

/-!
# The closed case of the LMO functor

A Lagrangian cobordism between discs can be capped with a ball to an integral homology sphere, and
the unnormalised LMO invariant of the cobordism is the Århus integral of that sphere: a surgery
presentation of a tangle without components is a framed link, the cube filled along it and capped
is the surgery on this link, and the Århus integral does not depend on the link.

Route: two links with homeomorphic surgeries are related by the moves, which keep the unnormalised
invariant of framed tangles without arcs; its value on a link is the Århus integral.

## Main results

* `FiniteTypeFoundations.integral_eq_of_homeomorph`: links with homeomorphic surgeries have one
  Århus integral.
* `FiniteTypeFoundations.exists_eq_ofClosed_isValue_of_isCappedBy`: a value of the invariant is
  the only Århus integral of the capped manifold.
* `FiniteTypeFoundations.closed_input`: capping and values for Lagrangian cobordisms between discs.
-/

open StrandChord Jacobi
open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)} {m n : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Surgery on a framed tangle without arcs gives a bottom-top tangle without components. -/
theorem exists_isSurgeryOn_of_closed (S : FramedTangleB 0 m) :
    ∃ B : BottomTopTangle 0 0, IsSurgeryOn (g := 0) (f := 0) S B := by
  obtain ⟨K, J, hT⟩ := HasStandardEnds.exists_areTubesOf (g := 0) (f := 0) (S := S)
    (fun a => isEmptyElim a) (fun i => i.elim0) fun i => i.elim0
  obtain ⟨B, hB⟩ := hT.exists_isFilledBy
  exact ⟨B, K, J, hT, hB⟩

/-- The Århus integral of a link is a value of the unnormalised invariant of every framed tangle
which is this link moved near the centre of the box. -/
theorem exists_isSurgeryValue_of_isCentred (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    {S : FramedTangleB 0 m} {F : Canon.SpatialFramedLink} {Lk : Matrix (Fin m) (Fin m) ℤ}
    (c : RelativeKirby.IsCentred L S F Lk)
    (hdet : (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0) {T : TangleB m 0}
    (hT : T.IsMorse) (hTL : T.ClosesTo L.toLink) :
    ∃ (B : BottomTopTangle 0 0) (D : QTangleDecomposition (ArcIndex 0 0 ⊕ Fin m))
      (y : Space.Completed ℚ), IsSurgeryOn (g := 0) (f := 0) S B ∧
        D.Presents (presentationComponents 0 0 m) S ∧ D.top = 1 ∧ D.bottom = 1 ∧
          IsSurgeryValue Φ D Lk (JacobiSeries.ofClosed _ y) ∧
            Space.Completed.baseChange (algebraMap ℚ ℂ) y = Aarhus.integral T L := by
  have hLk := c.isCircleLinkingMatrix
  have hC : circleFramedLink3 S Lk = ⟨(circleFramedLink3 S Lk).toLink, L.framing⟩ :=
    congrArg (Knot.IntFramedLink.mk _) c.framing
  have hmat : L.toSphere.toLink.linkingMatrix L.framing = Lk := by
    rw [← hLk.linkingMatrix_eq, hC]
    exact (Aarhus.linkingMatrix_eq_of_isotopicB c.isotopicB).symm
  rw [hmat] at hdet
  obtain ⟨B, hB⟩ := exists_isSurgeryOn_of_closed S
  obtain ⟨D, hD, ht, hb⟩ := QTangleDecomposition.exists_presents_boundary hB 1 1 rfl rfl
  obtain ⟨P, hl, hw, hP⟩ := QTangleDecomposition.exists_parenthesizedDiagram_presents hD ht hb hLk
  obtain ⟨U, C, hU, h1, -⟩ := readsLinking hΦ hG B S Lk D hB hLk hD
  obtain ⟨z, hz⟩ := exists_isSurgeryValue (U := U.map (↑)) (C := C.map (↑)) hG
    (hU.map _) c.isSymm (by rwa [← Int.cast_det, Int.cast_ne_zero])
    (fun a b => (h1 a b).trans (by rcases a with a | a <;> rcases b with b | b <;> rfl))
    fun i => i.elim0
  obtain ⟨y, hy, hyL⟩ := exists_eq_ofClosed_of_isSurgeryValue hΦ hG hz hl.symm ht
    (fun i => (hw i).symm) hP hLk.linkingMatrix_eq hT (Aarhus.closesTo_of_isotopicB hTL c.isotopicB)
  refine ⟨B, D, y, hB, hD, ht, hb, hy ▸ hz, hyL.trans ?_⟩
  unfold Aarhus.integral Aarhus.preIntegral Aarhus.matrixOf
  rw [hLk.linkingMatrix_eq, hmat, c.framing]

/-- **Links with homeomorphic surgeries have one Århus integral.** -/
theorem integral_eq_of_homeomorph (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    (hB2 : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → IntegratesTwistedCircle Φ ε)
    {M M' : BordismB.ClosedOrientedManifold 3}
    (hdet : (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0)
    (hdet' : (L'.toSphere.toLink.linkingMatrix L'.framing).det ≠ 0)
    (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation)
    (hM' : Kirby.IsSurgery L'.toSphere M'.carrier M'.orientation)
    (he : ∃ f : M.carrier ≃ₜ M'.carrier, M.orientation.HomeomorphPreserves M'.orientation f)
    {T : TangleB m 0} {T' : TangleB n 0} (hT : T.IsMorse) (hTL : T.ClosesTo L.toLink)
    (hT' : T'.IsMorse) (hTL' : T'.ClosesTo L'.toLink) :
    Aarhus.integral T L = Aarhus.integral T' L' := by
  obtain ⟨S, F, Lk, c⟩ := RelativeKirby.exists_isCentred L
  obtain ⟨S', F', Lk', c'⟩ := RelativeKirby.exists_isCentred L'
  obtain ⟨B, D, y, hB, hD, ht, hb, hv, hy⟩ :=
    exists_isSurgeryValue_of_isCentred hΦ hG c hdet hT hTL
  obtain ⟨B', D', y', hB', hD', ht', hb', hv', hy'⟩ :=
    exists_isSurgeryValue_of_isCentred hΦ hG c' hdet' hT' hTL'
  have h := eq_of_eqvGen_presentations hΦ hG hB2 hB hB' (.refl _) (.refl _)
    (c.eqvGen_tangleMove c' hM hM' he) hD hD' ht hb ht' hb' hv hv'
  rw [← hy, ← hy', ofClosed_injective _ h]

/-- **The invariant of a cobordism between discs is the Århus integral of the capped manifold.** -/
theorem exists_eq_ofClosed_isValue_of_isCappedBy (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    (hB2 : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → IntegratesTwistedCircle Φ ε)
    {M₀ : Cobordism 0 0} {N : BordismB.ClosedOrientedManifold 3} (hN : M₀.IsCappedBy N)
    (hrat : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    {z : JacobiSeries ℚ (ArcIndex 0 0)} (hz : IsUnnormalizedLMOValue Φ 1 1 M₀ z) :
    ∃ y, z = JacobiSeries.ofClosed _ y ∧
      ∀ x : Space.Completed ℂ,
        Aarhus.IsValue N x ↔ x = Space.Completed.baseChange (algebraMap ℚ ℂ) y := by
  obtain ⟨T, hT, -, k, S, Lk, D, hS, hLk, hD, ht, hb, hval⟩ := hz
  rw [map_one] at ht hb
  obtain ⟨P, hl, hw, hP⟩ := QTangleDecomposition.exists_parenthesizedDiagram_presents hD ht hb hLk
  obtain ⟨T₀, hT₀, hT₀L⟩ := TangleB.exists_isMorse_closesTo (circleFramedLink3 S Lk).toLink
  obtain ⟨y, hy, hyL⟩ := exists_eq_ofClosed_of_isSurgeryValue hΦ hG hval hl.symm ht
    (fun i => (hw i).symm) hP hLk.linkingMatrix_eq hT₀ hT₀L
  obtain ⟨N₁, hN₁, hcap⟩ := hS.2.exists_isCappedBy_isSurgery hLk
  obtain ⟨f, hf⟩ := hN.exists_homeomorph (hcap.congr hT.equivalent_toCobordism)
  have hdet : ((circleFramedLink3 S Lk).toSphere.toLink.linkingMatrix
      (circleFramedLink3 S Lk).framing).det ≠ 0 := by
    rw [hLk.linkingMatrix_eq]
    intro h
    refine hval.1 ?_
    rw [← Int.cast_det, h, Int.cast_zero]
  -- every link with the surgery `N` gives the value `y`
  have key : ∀ {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
      {T' : TangleB m 0}, (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0 →
      Kirby.IsSurgery L.toSphere N.carrier N.orientation → T'.IsMorse →
      T'.ClosesTo L.toLink →
      Aarhus.integral T' L = Space.Completed.baseChange (algebraMap ℚ ℂ) y :=
    fun hdet' hM hT' hT'L => hyL.symm ▸
      integral_eq_of_homeomorph hΦ hG hB2 hdet' hdet hM hN₁ ⟨f, hf⟩ hT' hT'L hT₀ hT₀L
  refine ⟨y, hy, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨m, L, T', hdet', hM, hT', hT'L, rfl⟩
    exact key hdet' hM hT' hT'L
  · rintro rfl
    obtain ⟨m, L, hM, hdet'⟩ := Aarhus.exists_isSurgery_det_ne_zero hrat
    obtain ⟨T', hT', hT'L⟩ := TangleB.exists_isMorse_closesTo L.toLink
    exact ⟨m, L, T', hdet', hM, hT', hT'L, key hdet' hM hT' hT'L⟩

/-- **The closed case of the LMO functor.** A Lagrangian cobordism between discs can be capped,
the capped manifolds are integral homology spheres, and the unnormalised invariant is their Århus
integral. -/
theorem closed_input (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    (hB2 : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → IntegratesTwistedCircle Φ ε) (M₀ : Cobordism 0 0)
    (hL : M₀.IsLagrangian) :
    (∃ N, M₀.IsCappedBy N) ∧
    ∀ N : BordismB.ClosedOrientedManifold 3, M₀.IsCappedBy N →
      Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier ∧
      ∀ z : JacobiSeries ℚ (ArcIndex 0 0), IsUnnormalizedLMOValue Φ 1 1 M₀ z →
        ∃ y, z = JacobiSeries.ofClosed _ y ∧
          ∀ x : Space.Completed ℂ,
            Aarhus.IsValue N x ↔ x = Space.Completed.baseChange (algebraMap ℚ ℂ) y := by
  refine ⟨M₀.exists_isCappedBy, fun N hN => ?_⟩
  have hint := hN.isIntegralHomologySphere hL
  obtain ⟨h3, hT2, hc, hbd, hconn, hsub⟩ := id hint
  exact ⟨hint, fun z hz => exists_eq_ofClosed_isValue_of_isCappedBy hΦ hG hB2 hN
    ⟨h3, hT2, hc, hbd, hconn, Finite.of_subsingleton⟩ hz⟩

end FiniteTypeFoundations

end
