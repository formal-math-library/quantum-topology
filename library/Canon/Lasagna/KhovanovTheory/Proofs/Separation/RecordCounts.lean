/-
Dots on the records of the cables of the two knots are injective two above their lowest lines.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.DotRecord
import Canon.Lemmas.Khovanov.CableBound.KinkedMirrorLine
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.FieldRank
import Canon.Lemmas.Kirby.ExoticTrace.CableLink.KinkedCircle
import Canon.Lemmas.Kirby.ExoticTrace.CableLink.KinkedMirror
import Canon.Lemmas.Kirby.ExoticTrace.LeeBound.LineCounts
import Canon.Lemmas.Knot.SphereCable

/-!
# Dots on records of the two knots

A drawn link to whose vertical mirror a cable with `r` and `r + 1` copies of a knot with framing
`-1` is carried has writhe one and the dimensions of the cable of a code of writhe one of the
mirror image.  For `J(2, -3)` and the unknot these meet the hypotheses on dimensions under which
dots on the record are injective two above its lowest line, at `-2r - 3` and `-2r - 1`.

## Main results

* `Lasagna.numNegative_sub_numPositive_of_carried`: the writhe of such a record.
* `Lasagna.exists_differential_eq_of_basepointMap_record_doubleTwist`: `J(2, -3)`.
* `Lasagna.exists_differential_eq_of_basepointMap_record_unknot`: the unknot.
-/

open scoped Manifold ContDiff
open Metric Module Kirby.ExoticTrace KhovanovB

noncomputable section

namespace Lasagna

open _root_.Diagram (PD)

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube L}
  {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)} {X : DrawnRecord} (e : Fin X.frame.n ≃ Strand k)
  {Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hΞ : Manifold.IsSmoothlyIsotopicRefl Ξ)
  {K' : SphereLink} (hmap : (cable T k).IsMappedTo Ξ K') (hmir : IsVerticalMirror K' X.link)
  (hcurve : ∀ a t, X.link.mirror.toSphere a t = Ξ (strandCurve T (e a) t)) {r : ℕ}
  (hk : k.1 0 = r ∧ k.2 0 = r + 1 ∨ k.1 0 = r + 1 ∧ k.2 0 = r)

include e hΞ hmap hmir hcurve hk in
/-- A code of writhe one of the mirror image gives the writhe of the record and its dimensions in
homological degree zero. -/
theorem exists_cable_finrank_eq_of_carried {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o L.sphereMirror) (hw : P.writhe o = 1)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1) :
    (X.diagram.numNegative : ℤ) - X.diagram.numPositive = -1 ∧
    ∃ od : (P.cable fun _ => 2 * r + 1).Orientation,
      ((Finset.univ.filter fun c => (P.cable fun _ => 2 * r + 1).sign od c = -1).card : ℤ) =
          (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => P.sign o c = -1).card +
            2 * P.writhe o * r * (r + 1) ∧
      ∀ q : ℤ, finrank ℚ (homology ℚ X.diagram.toCode.1 X.diagram.toCode.2 0 q) =
        finrank ℚ (homology ℚ (P.cable fun _ => 2 * r + 1) od 0 q) := by
  obtain ⟨hwr, od, hneg, hchain⟩ := exists_planarChain_of_carried T hP (by rw [hw, hT, neg_neg])
    e hΞ hmap hmir hcurve (n := 2 * r + 1) (by omega)
  refine ⟨?_, od, ?_, fun q => ?_⟩
  · rw [hwr, hw]
    rcases hk with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rw [hp, hq] <;> push_cast <;> ring
  · rw [hneg]
    rcases hk with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rw [hp, hq] <;> push_cast <;> ring
  · obtain ⟨E⟩ := nonempty_homologyEquiv_of_planarChain ℤ hchain 0 q
    rw [finrank_homology_rat, finrank_homology_rat]
    exact E.finrank_eq

include e hΞ hmap hmir hcurve hk in
/-- **The writhe of a record** of a cable of odd class of a knot with framing `-1` and a code of
writhe one of the mirror image is one. -/
theorem numNegative_sub_numPositive_of_carried {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o L.sphereMirror) (hw : P.writhe o = 1)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1) :
    (X.diagram.numNegative : ℤ) - X.diagram.numPositive = -1 :=
  (exists_cable_finrank_eq_of_carried e hΞ hmap hmir hcurve hk hP hw hT).1

include e hΞ hmap hmir hcurve hk in
/-- **Dots on a record of a cable of `J(2, -3)`** with framing `-1` are injective two above the
lowest line, `-2r - 3`. -/
theorem exists_differential_eq_of_basepointMap_record_doubleTwist (F : Type*) [Field F]
    [CharZero F] (hK : Knot.IsDoubleTwist 2 (-3) L)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1)
    {ι : Type*} (f : ι → X.diagram.toCode.1.Edge)
    (hf : Function.Surjective fun j => X.diagram.toCode.1.edgeComponent (f j)) {d N : ℤ}
    (hd : d = ((Finset.univ.filter fun c =>
      X.diagram.toCode.1.sign X.diagram.toCode.2 c = -1).card : ℤ))
    (hN : N = -2 * (r : ℤ) - 3 + (-((Finset.univ.filter fun c =>
        X.diagram.toCode.1.sign X.diagram.toCode.2 c = 1).card : ℤ) +
      2 * ((Finset.univ.filter fun c =>
        X.diagram.toCode.1.sign X.diagram.toCode.2 c = -1).card : ℤ)))
    {z : EnhancedState X.diagram.toCode.1 → F}
    (hz : z ∈ bracketPiece F X.diagram.toCode.1 d (N + 2))
    (hdz : differential F X.diagram.toCode.1 z = 0)
    (hx : ∀ j, ∃ u ∈ bracketPiece F X.diagram.toCode.1 (d - 1) N,
      differential F X.diagram.toCode.1 u = basepointMap F X.diagram.toCode.1 (f j) z) :
    ∃ u ∈ bracketPiece F X.diagram.toCode.1 (d - 1) (N + 2),
      differential F X.diagram.toCode.1 u = z := by
  obtain ⟨o, hP, hw⟩ := exists_isDiagramOfSphere_kinkedMirror hK 6
  have hw1 : (kinkedMirror 6).1.writhe o = 1 := by rw [hw]; norm_num
  obtain ⟨-, od, hneg, hrk⟩ :=
    exists_cable_finrank_eq_of_carried e hΞ hmap hmir hcurve hk hP hw1 hT
  obtain ⟨hlow, hline⟩ := finrank_homology_cable_kinkedMirror_line r T hP hT hw1 hneg
  obtain ⟨h1, hsum⟩ := finrank_homology_cable_kinkedMirror_above hw1 r od hneg
  refine exists_differential_eq_of_basepointMap_record T F hP (by rw [hw1, hT, neg_neg]) e hΞ
    hcurve hk (fun j hj => (hrk j).trans (hlow j hj)) ((hrk _).trans hline).le
    ((hrk _).trans h1) ?_ (fun M => ?_) f hf hd hN hz hdz hx
  · rw [hrk, show -2 * (r : ℤ) - 3 + 2 = -1 - 2 * (r : ℤ) by ring]
    exact finrank_homology_cable_kinkedMirror_second_le r hw1 hneg
  · rw [Finset.sum_congr rfl fun j _ => hrk j]
    exact hsum M

include e hΞ hmap hmir hcurve hk in
/-- **Dots on a record of a cable of the unknot** with framing `-1` are injective two above the
lowest line, `-2r - 1`. -/
theorem exists_differential_eq_of_basepointMap_record_unknot (F : Type*) [Field F]
    [CharZero F] (hL : L.IsotopicB Knot.unknot.toSphere)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1)
    {ι : Type*} (f : ι → X.diagram.toCode.1.Edge)
    (hf : Function.Surjective fun j => X.diagram.toCode.1.edgeComponent (f j)) {d N : ℤ}
    (hd : d = ((Finset.univ.filter fun c =>
      X.diagram.toCode.1.sign X.diagram.toCode.2 c = -1).card : ℤ))
    (hN : N = -2 * (r : ℤ) - 1 + (-((Finset.univ.filter fun c =>
        X.diagram.toCode.1.sign X.diagram.toCode.2 c = 1).card : ℤ) +
      2 * ((Finset.univ.filter fun c =>
        X.diagram.toCode.1.sign X.diagram.toCode.2 c = -1).card : ℤ)))
    {z : EnhancedState X.diagram.toCode.1 → F}
    (hz : z ∈ bracketPiece F X.diagram.toCode.1 d (N + 2))
    (hdz : differential F X.diagram.toCode.1 z = 0)
    (hx : ∀ j, ∃ u ∈ bracketPiece F X.diagram.toCode.1 (d - 1) N,
      differential F X.diagram.toCode.1 u = basepointMap F X.diagram.toCode.1 (f j) z) :
    ∃ u ∈ bracketPiece F X.diagram.toCode.1 (d - 1) (N + 2),
      differential F X.diagram.toCode.1 u = z := by
  obtain ⟨o, hP, hw⟩ := exists_isDiagramOfSphere_kinkCode hL
  obtain ⟨-, od, hneg, hrk⟩ :=
    exists_cable_finrank_eq_of_carried e hΞ hmap hmir hcurve hk hP hw hT
  obtain ⟨hlow, hline⟩ := finrank_homology_cable_kinkCode T hP hw hT r od hneg
  obtain ⟨h1, hsum⟩ := finrank_homology_cable_kinkCode_above hw r od hneg
  refine exists_differential_eq_of_basepointMap_record T F hP (by rw [hw, hT, neg_neg]) e hΞ
    hcurve hk (fun j hj => (hrk j).trans (hlow j hj)) ((hrk _).trans hline).le
    ((hrk _).trans h1) ?_ (fun M => ?_) f hf hd hN hz hdz hx
  · rw [hrk, show -2 * (r : ℤ) - 1 + 2 = 1 - 2 * (r : ℤ) by ring]
    exact finrank_homology_cable_kinkCode_second_le r hw hneg
  · rw [Finset.sum_congr rfl fun j _ => hrk j]
    exact hsum M

end Lasagna

end
