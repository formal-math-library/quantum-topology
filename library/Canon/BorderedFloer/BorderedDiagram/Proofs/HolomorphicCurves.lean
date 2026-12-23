/-
The type D invariant of nice bordered diagrams counts holomorphic curves.
-/
import Canon.BorderedFloer.BorderedDiagram.Proofs.PolygonCounts
import Canon.Lemmas.BorderedFloer.BoxTensor.Representatives
import Canon.Lemmas.FloerTheory.BorderedTwist.Generic
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.TypeAInvariance
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Assembly.ExistsCFD
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Assembly.NiceStructure

/-!
# The two definitions of the type D invariant

`BorderedFloer.IsCFD` counts bigons, squares and triangles in a nice diagram of a bordered
three-manifold with torus boundary, and `BorderedFloer.IsTypeDRepresentative` counts holomorphic
curves in any provincially admissible diagram.  On a nice diagram the two counts are the same, and
the count of curves does not depend on the diagram, so the two invariants agree.

## Main results

* `BorderedFloer.isCFD_iff_isTypeDRepresentative`: the two invariants agree.
* `BorderedFloer.IsCFD.isHomotopyEquivalent`: the invariant of a bordered three-manifold is unique.
-/

open scoped Manifold ContDiff
open BorderedFloer.AnalyticBorderedDiagram BorderedFloer.CurveExistence BorderedFloer.TorusPart
  FloerTheory.Bordered FloerTheory.BorderedTwist FloerTheory.BorderedUniqueness
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FurtherProofs.ImmersedCurves.FloerTheory.BorderedUniqueness (exists_isCFD exists_niceStructure)

noncomputable section

namespace BorderedFloer

/-- A structure that is homotopy equivalent to an invariant `CFD` is one as well. -/
theorem IsCFD.of_isHomotopyEquivalent {M : Type*} [TopologicalSpace M] [T2Space M] {bd : Set M}
    {φ : ℝ × ℝ → M} {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']
    {N : TypeD G} {N' : TypeD G'} (h : IsCFD bd φ N) (e : N'.IsHomotopyEquivalent N) :
    IsCFD bd φ N' := by
  obtain ⟨hb, g, C, U, a, b, l, m, p₀, edge, low, up, P, X, hd, hn, hc, hi, hδ, hX⟩ := h
  exact ⟨hb, g, C, U, a, b, l, m, p₀, edge, low, up, P, X, hd, hn, hc, hi, hδ,
    isHomotopyEquivalent_trans e hX⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The type D structures of a bordered manifold whose boundary has positive genus are homotopy
equivalent. -/
theorem typeDInvariant {k : ℕ} [NeZero k] {Z : PointedMatchedCircle k}
    {o : Manifold.Orientation (𝓡∂ 3) M} {ψ : Z.Surface → M} (h : IsBorderedManifold Z o ψ) :
    TypeDInvariant o ψ := fun H H' hH hp hH' hp' =>
  typeD_invariance_of_generic (holdsForGenericStructure_typeA H hp)
    (holdsForGenericStructure_typeA H' hp')
    (FurtherProofs.BorderedSlides.typeAInvariant h H H' hH hp hH' hp')

/-- An invariant `CFD` read off a nice diagram is the part over the torus algebra of a structure
that counts holomorphic curves. -/
theorem IsCFD.exists_isTypeDRepresentative (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    {φ : ℝ × ℝ → M} {n : ℕ} {N : TypeD (Fin n)} (h : IsCFD ((𝓡∂ 3).boundary M) φ N) :
    ∃ (o : Manifold.Orientation (𝓡∂ 3) M) (N' : TypeDStructure (borderedDGA torusCircle.reverse)),
      IsTypeDRepresentative o (torusParametrisation φ) N' ∧
        N.IsHomotopyEquivalent (typeDPart N') := by
  obtain ⟨o, H, hR, -, hP, γ, m, p₀, edge, low, up, P, X, hread, hi, hδ, hNX⟩ :=
    exists_niceStructure ho h
  -- a generic structure `J` of the nice diagram, equivalent to all others
  have hex := exists_typeD_of_generic (holdsForGenericStructure_typeA H hP)
  obtain ⟨-, -, -, -, J, -, hJ, N', hN'⟩ := exists_of_holdsForGenericStructure H
    (holdsForGenericStructure_and H (typeDInvariant hR.1 H H hR hP hR hP) hex)
  refine ⟨o, N', ⟨H, hR, hP, fun V h₁ h₂ h₃ => ?_⟩, isHomotopyEquivalent_trans hNX ?_⟩
  · obtain ⟨G, hG, hGd, hGJ⟩ := holdsForGenericStructure_and H hJ hex V h₁ h₂ h₃
    refine ⟨G, hG, hGd, fun J' hJ' => ?_⟩
    obtain ⟨he, N'', hN''⟩ := hGJ J' hJ'
    exact ⟨N'', hN'', he _ _ hN' hN''⟩
  · -- its curves are counted by polygons
    have := h.1.compactSpace
    obtain ⟨-, -, -, -, -, -, -, -, hN, -⟩ :=
      exists_typeD_of_isNiceBordered h.1 hR hread.nice hread.loops
    obtain ⟨e, he, hcount⟩ := exists_equiv_algebraPart_typeDCoefficient hread.loops hN hread.code
    obtain ⟨hJa, e', hi', hδ'⟩ := hN'
    refine isHomotopyEquivalent_symm (typeDPart_isHomotopyEquivalent (e'.trans e.symm) (fun x => ?_)
      (fun x => ?_) fun x y => ?_)
    · rw [hi', Finset.card_compl, CurveArcs.card_occupied, Fintype.card_fin]
    · rw [hi, ← he, hi', Equiv.trans_apply, e.apply_symm_apply]
    · rw [hδ, ← hcount J hJa, hδ', Equiv.trans_apply, Equiv.trans_apply, e.apply_symm_apply,
        e.apply_symm_apply]

/-- **Uniqueness of `CFD`.**  The invariants of one bordered structure of an orientable manifold are
homotopy equivalent. -/
theorem IsCFD.isHomotopyEquivalent (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M)) {φ : ℝ × ℝ → M}
    {n n' : ℕ} {N : TypeD (Fin n)} {N' : TypeD (Fin n')} (h : IsCFD ((𝓡∂ 3).boundary M) φ N)
    (h' : IsCFD ((𝓡∂ 3).boundary M) φ N') : N.IsHomotopyEquivalent N' := by
  obtain ⟨o, X, hX, e⟩ := h.exists_isTypeDRepresentative ho
  obtain ⟨o', X', hX', e'⟩ := h'.exists_isTypeDRepresentative ho
  have hR := hX.choose_spec.1.1
  obtain rfl : o' = o := orientation_eq_of_isBorderedManifold hX'.choose_spec.1.1 hR
  exact isHomotopyEquivalent_trans e (isHomotopyEquivalent_trans
    (isHomotopyEquivalent_typeDPart (isHomotopyEquivalent_of_isTypeDRepresentative
      (typeDInvariant hR) hX hX')) (isHomotopyEquivalent_symm e'))

/-- **The two definitions agree**: a type D structure over the torus algebra is the invariant of a
bordered three-manifold that counts polygons in a nice diagram if and only if it is, up to homotopy
equivalence, the part over the torus algebra of the invariant that counts holomorphic curves. -/
theorem isCFD_iff_isTypeDRepresentative (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    {φ : ℝ × ℝ → M} (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) {G : Type*} [Fintype G]
    [DecidableEq G] (N : TypeD G) :
    IsCFD ((𝓡∂ 3).boundary M) φ N ↔
      ∃ (o : Manifold.Orientation (𝓡∂ 3) M) (N' : TypeDStructure (borderedDGA torusCircle.reverse)),
        IsTypeDRepresentative o (torusParametrisation φ) N' ∧
          N.IsHomotopyEquivalent (typeDPart N') := by
  constructor
  · intro h
    obtain ⟨N₁, h₁⟩ := exists_reindex N (Fintype.equivFin G).symm
    obtain ⟨o, N', hN', e⟩ := (h.of_isHomotopyEquivalent
      (isHomotopyEquivalent_symm h₁)).exists_isTypeDRepresentative ho
    exact ⟨o, N', hN', isHomotopyEquivalent_trans h₁ e⟩
  · rintro ⟨o, N', hN', e⟩
    obtain ⟨n, N₀, h₀⟩ := exists_isCFD ho hφ
    obtain ⟨o', N₀', hN₀', e₀⟩ := h₀.exists_isTypeDRepresentative ho
    have hR := hN'.choose_spec.1.1
    obtain rfl : o' = o := orientation_eq_of_isBorderedManifold hN₀'.choose_spec.1.1 hR
    exact h₀.of_isHomotopyEquivalent (isHomotopyEquivalent_trans e (isHomotopyEquivalent_trans
      (isHomotopyEquivalent_typeDPart (isHomotopyEquivalent_of_isTypeDRepresentative
        (typeDInvariant hR) hN' hN₀')) (isHomotopyEquivalent_symm e₀)))

end BorderedFloer

end
