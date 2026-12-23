import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.CurveTurn
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.CylinderShift
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.StdCircles
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.TurningCell
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Reach
import Canon.Lemmas.CobordismLow.RotationWhisker

/-!
# The standard states and circles are all the connected framed bordisms out of nothing

The turned coevaluations, followed by a sheet or by the evaluation, are turnings of one connected
framed bordism on one segment of its strand at the origin. Hence a connected framed bordism from
the empty object to the standard pair is isomorphic to a turned coevaluation, and one from the
empty object to itself to a standard circle. A framed circle on the very curve of the standard
circles is joined to one of them without moving that curve.

## Main results

* `CobordismLow.FramedModel.exists_iso_stateTurn`: states.
* `CobordismLow.FramedModel.exists_iso_circleTurn`: circles.
* `CobordismLow.FramedModel.exists_iso_circleTurn_eqToHom`: circles on the standard curve.
-/

open Set Filter Topology Real CategoryTheory
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedModel

open FramedSurface FramedBordism

/-- The oriented curve of the coevaluation is connected. -/
theorem isPreconnected_coev : IsPreconnected coev.curve := by
  have h : coev.curve = (Canon.Bord2.coevaluation (1 : ℤˣ)).toSubmanifold.carrier :=
    congrArg Canon.SignedSubmanifold.carrier toSubmanifold_oriented_coev
  rw [h]
  refine Canon.MooreBordism.isPreconnected_of_isArcs (Canon.Bord2.isArcs_coevaluation (1 : ℤˣ))
    (z := Sum.inr (0 : Ambient)) (z' := Sum.inr Canon.firstAxis) ?_ ?_
  · change (0 : Ambient) ∈ _
    rw [← orientedPoints_pairEnd, FramedPoints.carrier_orientedPoints]
    exact mem_pairEnd.2 (Or.inl rfl)
  · rintro (w | w) hw
    · exact hw.elim
    · have hw' : w ∈ pairEnd.carrier := by
        rw [← Finset.mem_coe, ← FramedPoints.carrier_orientedPoints, orientedPoints_pairEnd]
        exact hw
      exact (mem_pairEnd.1 hw').imp (congrArg Sum.inr) (congrArg Sum.inr)

/-- The oriented curve of the evaluation is connected. -/
theorem isPreconnected_ev : IsPreconnected ev.curve := by
  have h : ev.curve = (Canon.Bord2.evaluation (1 : ℤˣ)).toSubmanifold.carrier :=
    congrArg Canon.SignedSubmanifold.carrier toSubmanifold_oriented_ev
  rw [h]
  refine Canon.MooreBordism.isPreconnected_of_isArcs (Canon.Bord2.isArcs_evaluation (1 : ℤˣ))
    (z := Sum.inl (0 : Ambient)) (z' := Sum.inl Canon.firstAxis) ?_ ?_
  · change (0 : Ambient) ∈ _
    rw [← orientedPoints_pairEnd, FramedPoints.carrier_orientedPoints]
    exact mem_pairEnd.2 (Or.inl rfl)
  · rintro (w | w) hw
    · have hw' : w ∈ pairEnd.carrier := by
        rw [← Finset.mem_coe, ← FramedPoints.carrier_orientedPoints, orientedPoints_pairEnd]
        exact hw
      exact (mem_pairEnd.1 hw').imp (congrArg Sum.inl) (congrArg Sum.inl)
    · exact hw.elim

/-- Before time `1 / 4` the evaluation is the pair of standard strands. -/
theorem agreeOn_ev_pairEnd :
    FramedSurface.AgreeOn (FramedSurface.beforeTime (1 / 4)) ev.toSurface pairEnd.sheet :=
  (tangentialFraming isRegularFunction_elbowFn).agreeOn_pairEnd (U := {z | z.2 < 1 / 4})
    (fun _ hz ↦ Canon.Bord2.elbowFn_of_le (le_of_lt hz))
    fun _ hq _ ↦ field_tangentialFraming_of_eq_one _ (eventually_elbowFn_eq_one hq)

/-- The turned coevaluations followed by a bordism which keeps the strand at the origin for a
quarter of time are turnings of one bordism on one segment. -/
theorem isTurnedAt_stateTurn_comp {Z : FramedPoints} (R : FramedBordism pairEnd Z)
    (hR : 1 / 4 < R.length)
    (hmem : ∀ t : ℝ, t < 1 / 4 → ((t, 0) : ℝ × Ambient) ∈ R.curve) (n : ℤ) :
    IsTurnedAt (coev.comp R) ((stateTurn n).comp R) (3 / 4) 0 n := by
  have hseg : ∀ s ∈ Ioo (3 / 4 : ℝ) (3 / 4 + 1 / 2),
      ((0 : ℝ), (s, (0 : Ambient))) ∈ (coev.comp R).toSurface.carrier := by
    intro s hs
    rcases le_or_gt s 1 with h | h
    · exact ((agreeOn_comp_of_le coev R ((0 : ℝ), (s, (0 : Ambient))) h).1).2
        ((agreeOn_coev_pairEnd ((0 : ℝ), (s, (0 : Ambient))) hs.1).1.2
          (mem_pairEnd.2 (Or.inl rfl)))
    · refine (agreeOn_comp_of_gt coev R ((0 : ℝ), (s, (0 : Ambient))) h).1.2 ?_
      rw [mem_translate]
      have e := hmem (s - 1) (by linarith [hs.2])
      have hv : ((0 : ℝ) - 0, ((s - coev.length, (0 : Ambient)) : ℝ × Ambient)) =
          ((0 : ℝ), ((s - 1, (0 : Ambient)) : ℝ × Ambient)) := by
        rw [sub_zero, show coev.length = (1 : ℝ) from rfl]
      rw [hv]
      exact e
  have hturn : ∀ q : SurfaceSpace, q.2.1 ≤ 1 → q ∈ coev.toSurface.carrier →
      IsWholeTurn (turnAt (3 / 4) 0 n q.2 - stateAngle n q.2) := fun q hq hqc ↦ by
    rcases le_or_gt q.2.1 (3 / 4) with h | h
    · rw [turnAt_of_notMem fun h' ↦ absurd h'.2.1 (not_lt.2 h), stateAngle_of_le h, sub_self]
      exact isWholeTurn_zero
    · rcases coev_curve_of_gt ((coev.mem_curve_iff q).2 hqc) h with e | e
      · rw [turnAt, if_pos ⟨e, h, by linarith⟩, stateAngle, e]
        simp only [map_zero, sub_zero, mul_one, turnStep]
        rw [show 8 * (q.2.1 - 3 / 4) = 8 * q.2.1 - 6 by ring, sub_self]
        exact isWholeTurn_zero
      · have hne : q.2.2 ≠ 0 := fun h0 ↦ by
          have := congrArg Canon.firstCoord (e.symm.trans h0)
          simp [Canon.firstCoord_firstAxis] at this
        rw [turnAt_of_notMem fun h' ↦ hne h'.1, stateAngle, e, Canon.firstCoord_firstAxis,
          sub_self, mul_zero, sub_self]
        exact isWholeTurn_zero
  have hlate : ∀ q : SurfaceSpace, 1 < q.2.1 → IsWholeTurn (turnAt (3 / 4) 0 n q.2) := fun q hq ↦ by
    by_cases h : q.2.2 = 0 ∧ q.2.1 ∈ Ioo (3 / 4 : ℝ) (3 / 4 + 1 / 2)
    · rw [turnAt, if_pos h, turnStep_of_ge (by linarith)]
      exact ⟨n, by simp⟩
    · rw [turnAt_of_notMem h]
      exact isWholeTurn_zero
  refine ⟨?_, by norm_num, ?_, hseg, fun q ↦ ?_⟩
  · ext q
    rcases le_or_gt q.2.1 1 with h | h
    · exact ((agreeOn_comp_of_le (stateTurn n) R q h).1).trans
        (agreeOn_comp_of_le coev R q h).1.symm
    · exact ((agreeOn_comp_of_gt (stateTurn n) R q h).1).trans
        (agreeOn_comp_of_gt coev R q h).1.symm
  · change (3 / 4 : ℝ) + 1 / 2 < 1 + R.length
    linarith
  · rcases le_or_gt q.2.1 1 with h | h
    · rw [(agreeOn_comp_of_le (stateTurn n) R q h).2, (agreeOn_comp_of_le coev R q h).2]
      change recombine (rotation2 (stateAngle n q.2)) (coev.toSurface.frame q) = _
      refine (recombine_rotation2_congr fun hq ↦ ?_).symm
      exact hturn q h hq
    · rw [(agreeOn_comp_of_gt (stateTurn n) R q h).2, (agreeOn_comp_of_gt coev R q h).2]
      change (R.toSurface.translate 0 1).frame q = _
      exact (recombine_rotation2_eq_self fun _ ↦ hlate q h).symm

/-- A coevaluation followed by a sheet is connected. -/
theorem isPreconnected_coev_comp_cylinder :
    IsPreconnected (coev.comp (cylinder pairEnd 1 zero_le_one)).curve := by
  change IsPreconnected (coev.comp (cylinder pairEnd 1 zero_le_one)).oriented.toSubmanifold.carrier
  rw [oriented_comp]
  refine Canon.MooreBordism.isPreconnected_comp_right _ _ isPreconnected_coev (fun q hq ↦ ?_)
    ⟨0, ?_⟩
  · refine ⟨(univ : Set ℝ) ×ˢ {q.2}, isPreconnected_univ.prod isPreconnected_singleton,
      fun r hr ↦ ?_, ⟨trivial, rfl⟩, q.2, trivial, rfl⟩
    have h₁ : ((0 : ℝ), q) ∈ pairEnd.sheet.carrier := hq
    change ((0 : ℝ), r) ∈ pairEnd.sheet.carrier
    rw [show r = (r.1, q.2) from Prod.ext rfl hr.2]
    exact h₁
  · rw [FramedPoints.carrier_orientedPoints]
    exact mem_pairEnd.2 (Or.inl rfl)

/-- A standard circle is connected. -/
theorem isPreconnected_coev_comp_ev : IsPreconnected (coev.comp ev).curve := by
  change IsPreconnected (coev.comp ev).oriented.toSubmanifold.carrier
  rw [oriented_comp]
  refine Canon.MooreBordism.isPreconnected_comp_right _ _ isPreconnected_coev (fun q hq ↦ ?_)
    ⟨0, ?_⟩
  · exact ⟨ev.curve, isPreconnected_ev, subset_rfl, hq, 0,
      (agreeOn_ev_pairEnd ((0 : ℝ), ((0 : ℝ), (0 : Ambient)))
        (show (0 : ℝ) < 1 / 4 by norm_num)).1.2 (mem_pairEnd.2 (Or.inl rfl))⟩
  · rw [FramedPoints.carrier_orientedPoints]
    exact mem_pairEnd.2 (Or.inl rfl)

/-- The family of turned circles is a family of turnings of the untwisted one. -/
theorem isTurnedAt_circleTurn (n : ℤ) :
    IsTurnedAt (coev.comp ev) (circleTurn n) (3 / 4) 0 n :=
  isTurnedAt_stateTurn_comp ev (show (1 / 4 : ℝ) < 1 by norm_num)
    (fun t ht ↦ (agreeOn_ev_pairEnd ((0 : ℝ), (t, (0 : Ambient))) ht).1.2
      (mem_pairEnd.2 (Or.inl rfl))) n

/-- A connected framed bordism from the empty object to the standard pair is isomorphic to a
turned coevaluation. -/
theorem exists_iso_stateTurn (M : FramedBordism FramedPoints.empty pairEnd)
    (hM : IsPreconnected M.curve) (hne : M.curve.Nonempty) :
    ∃ n, Nonempty (M ≅ stateTurn n) := by
  obtain ⟨n, ⟨e⟩⟩ := exists_iso_of_turned (isTurnedAt_stateTurn_comp
    (cylinder pairEnd 1 zero_le_one) (show (1 / 4 : ℝ) < 1 by norm_num)
    fun t _ ↦ (show ((0 : ℝ), (t, (0 : Ambient))) ∈ pairEnd.sheet.carrier from
      mem_pairEnd.2 (Or.inl rfl))) isPreconnected_coev_comp_cylinder M hM hne
  obtain ⟨e'⟩ := (stateTurn n).nonempty_comp_cylinder_iso (Y := pairEnd) zero_le_one
  exact ⟨n, ⟨e ≪≫ e'⟩⟩

/-- A connected framed bordism from the empty object to itself is isomorphic to a standard
circle. -/
theorem exists_iso_circleTurn (M : FramedBordism FramedPoints.empty FramedPoints.empty)
    (hM : IsPreconnected M.curve) (hne : M.curve.Nonempty) :
    ∃ n, Nonempty (M ≅ circleTurn n) :=
  exists_iso_of_turned isTurnedAt_circleTurn isPreconnected_coev_comp_ev M hM hne

/-- A framed circle on the curve of the standard circles which has their sense is joined to one
of them by an angle of the change of frame. -/
theorem exists_isTurningAngle_circleTurn
    (M : FramedBordism FramedPoints.empty FramedPoints.empty)
    (h : M.oriented = coev.oriented.comp ev.oriented) :
    ∃ n ψ, IsTurningAngle (circleTurn n) M ψ := by
  have hcyl : (coev.comp ev).toSurface.orientation = M.toSurface.orientation := by
    rw [← cylinder_oriented, ← cylinder_oriented, h, oriented_comp]
  have hc : (coev.comp ev).toSurface.carrier = M.toSurface.carrier :=
    congrArg Canon.SignedSubmanifold.carrier hcyl
  refine exists_isTurningAngle_of_turned isTurnedAt_circleTurn isPreconnected_coev_comp_ev hc
    fun q hq ↦ ?_
  have hmem : q ∈ M.toSurface.carrier := hc ▸ hq
  have hψ : Canon.SignedSubmanifold.IsSignedMap id M.oriented.toSubmanifold
      (coev.comp ev).oriented.toSubmanifold := by
    rw [oriented_comp, h]
    exact Canon.SignedSubmanifold.isSignedMap_id _
  exact det2_changeMatrix_pos_of_isSignedMap hψ (by
    rw [Prod.map_id]
    exact isFramedMap_id _) hmem

/-- A framed circle over the oriented standard circle is isomorphic to a standard circle by a
class over the identification of the oriented bordisms. -/
theorem exists_iso_circleTurn_eqToHom
    (M : FramedBordism FramedPoints.empty FramedPoints.empty)
    (h : M.oriented = coev.oriented.comp ev.oriented) :
    ∃ (n : ℤ) (e : circleTurn n ≅ M) (he : (circleTurn n).oriented = M.oriented),
      FramedTwoCell.oriented e.hom = eqToHom he := by
  obtain ⟨n, ψ, hψ⟩ := exists_isTurningAngle_circleTurn M h
  obtain ⟨S, T, ⟨U, hU, hU'⟩, ⟨V, hV, hV'⟩, σ, hσ, hσ', hS⟩ := hψ.exists_inverse
  exact ⟨n, ⟨FramedTwoCell.mk S, FramedTwoCell.mk T,
    (FramedTwoCell.vcomp_mk hU).trans (FramedTwoCell.mk_eq_mk_iff.2 hU'),
    (FramedTwoCell.vcomp_mk hV).trans (FramedTwoCell.mk_eq_mk_iff.2 hV')⟩,
    (oriented_circleTurn n).trans h.symm,
    FramedTwoCell.oriented_mk_eq_eqToHom _ (by rw [hS, hψ.orientation_blendSurface])⟩

end FramedModel

end CobordismLow
