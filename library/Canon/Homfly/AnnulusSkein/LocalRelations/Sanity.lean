/-
Tests for crossing triples and inserted curls.
-/
import Canon.Homfly.AnnulusSkein.LocalRelations
import Canon.Homfly.SurfaceSkein.Sanity
import Canon.Lemmas.FurtherTheory.AnnulusSkein.CurlPictures
import Canon.Lemmas.FurtherTheory.AnnulusSkein.LocalRelations
import Canon.Lemmas.Homfly.Annulus.CrossingTriple
import Canon.Lemmas.Homfly.AnnulusStack
import Canon.Lemmas.Homfly.AxisStrands
import Canon.Lemmas.Homfly.WritheForm

/-!
# Tests for crossing triples and inserted curls

Closed two-braids and the standard pictures in a disc give examples of both moves. The writhe
falls by one from the positive crossing to the smoothing and once more to the negative crossing,
and it rises by one with an inserted curl, so no move can be read backwards and none is trivial.
The relators of `Homfly.CrossingCurlSkein` are those of these moves, so both relations hold there.
-/

namespace FurtherTheory.LocalRelationsSanity

noncomputable section

open Homfly Set AxisStrands

lemma annulus_interior : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior Annulus.region :=
  fun _ h h' => Annulus.mem_interior_region.2 ⟨h, h'⟩

/-- The closures in the annulus of `σ β`, `σ⁻¹ β` and `β` form a crossing triple. -/
theorem closedBraid_crossingTriple (β : Braid.BraidGroup 2) :
    ∃ Dp Dm D₀ : ClosedLink Annulus.region, IsCrossingTriple Dp Dm D₀ ∧
      Quot.mk _ Dp = AnnulusLoop.braidClass annulus_interior (Braid.BraidGroup.σ (0 : Fin 1) * β) ∧
      Quot.mk _ Dm =
        AnnulusLoop.braidClass annulus_interior ((Braid.BraidGroup.σ (0 : Fin 1))⁻¹ * β) ∧
      Quot.mk _ D₀ = AnnulusLoop.braidClass annulus_interior β := by
  obtain ⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, hpm, hpz, ep, em, ez⟩ :=
    AnnulusLoop.exists_crossing_triple (n := 2) (F := Annulus.region)
      (hF := annulus_interior) (0 : Fin 1) β
  exact ⟨Tp, Tm, Tz, ⟨φ, hφ, hp, hm, hz, hpm, hpz⟩, ep, em, ez⟩

/-- A core circle with a curl more is obtained by inserting a curl. -/
theorem core_curlInsertion (m : ℤ) :
    ∃ D D' : ClosedLink Annulus.region, IsCurlInsertion D D' ∧
      Quot.mk _ D = CurlPictures.coreTurns annulus_interior m ∧
      Quot.mk _ D' = CurlPictures.coreTurns annulus_interior (m + 1) := by
  obtain ⟨φ, T, hφ, hs, ha, hc⟩ := CurlPictures.exists_pictures annulus_interior
  exact ⟨T m 0, T m 1, ⟨φ, hφ, hs m 0, hs m 1, ha m 1⟩, by simpa using hc m 0, hc m 1⟩

open SurfaceSkeinSanity in
/-- In a disc with four ends the two crossings and their smoothing form a crossing triple. -/
theorem disc_crossingTriple : IsCrossingTriple posTangle negTangle smoothTangle := by
  refine ⟨id, isChartIn_id, ?_, ?_, ?_, Strands.agreeOff _ _ rfl rfl,
    Strands.agreeOff _ _ rfl ?_⟩
  · refine Strands.showsPicture _ ?_
    ext q
    simp [crossStrands, positiveCrossing, overCurve_one, underCurve_one, Fin.exists_fin_two]
  · refine Strands.showsPicture _ ?_
    ext q
    simp [crossStrands, negativeCrossing, overCurve_neg_one, underCurve_neg_one,
      Fin.exists_fin_two]
  · refine Strands.showsPicture _ ?_
    ext q
    simp [smoothStrands, orientedSmoothing, Fin.exists_fin_two]
  · ext p
    simp only [crossStrands, smoothStrands, mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact or_comm

open SurfaceSkeinSanity in
/-- The diameter of a disc gets a curl inserted. -/
theorem disc_curlInsertion : IsCurlInsertion (twistTangle 0) (twistTangle 1) :=
  ⟨id, isChartIn_id, Strands.showsPicture _ (iUnion_const (twistedStrand 0)),
    Strands.showsPicture _ (iUnion_const (twistedStrand 1)), Strands.agreeOff _ _ rfl rfl⟩

/-- Along a crossing triple the writhe takes the values `w + 1`, `w - 1`, `w`. -/
theorem crossingTriple_writhe {F : Set ℂ} {Dp Dm D₀ : ClosedLink F}
    (h : IsCrossingTriple Dp Dm D₀) :
    Dp.1.writhe = D₀.1.writhe + 1 ∧ Dm.1.writhe = D₀.1.writhe - 1 := by
  obtain ⟨φ, hφ, hp, hm, hz, hpm, hpz⟩ := h
  have := writhe_sub_of_positiveCrossing hφ.1 Dp.2 D₀.2 hp hz hpz
  have := writhe_sub_of_negativeCrossing hφ.1 Dm.2 D₀.2 hm hz (hpm.symm.trans hpz)
  omega

/-- A link does not form a crossing triple with itself, and the two crossings cannot be exchanged. -/
theorem not_crossingTriple {F : Set ℂ} (Dp Dm D₀ : ClosedLink F) :
    ¬ IsCrossingTriple D₀ D₀ D₀ ∧ (IsCrossingTriple Dp Dm D₀ → ¬ IsCrossingTriple Dm Dp D₀) := by
  refine ⟨fun h => ?_, fun h h' => ?_⟩
  · have := crossingTriple_writhe h
    omega
  · have := crossingTriple_writhe h
    have := crossingTriple_writhe h'
    omega

/-- An inserted curl raises the writhe by one. -/
theorem curlInsertion_writhe {F : Set ℂ} {D D' : ClosedLink F} (h : IsCurlInsertion D D') :
    D'.1.writhe = D.1.writhe + 1 := by
  obtain ⟨φ, hφ, h₀, h₁, ha⟩ := h
  have := writhe_sub_of_twistedStrand hφ.1 D'.2 D.2 h₁ h₀ ha
  omega

/-- No link has a curl inserted into itself, and taking a curl out is not inserting one. -/
theorem not_curlInsertion {F : Set ℂ} (D D' : ClosedLink F) :
    ¬ IsCurlInsertion D D ∧ (IsCurlInsertion D D' → ¬ IsCurlInsertion D' D) := by
  refine ⟨fun h => ?_, fun h h' => ?_⟩
  · have := curlInsertion_writhe h
    omega
  · have := curlInsertion_writhe h
    have := curlInsertion_writhe h'
    omega

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

/-- The relators of `Homfly.CrossingCurlSkein` are those of crossing triples and inserted curls. -/
theorem relators_eq (F Qin Qout : Set ℂ) :
    skeinRelators (thickening F) (IsSurfaceTangle F Qin Qout) x v z =
      {w | ∃ Dp Dm D₀ : {L // IsSurfaceTangle F Qin Qout L}, IsCrossingTriple Dp Dm D₀ ∧
        w = Finsupp.single (Quot.mk _ Dp) (↑x⁻¹ : R) - Finsupp.single (Quot.mk _ Dm) (x : R) -
          Finsupp.single (Quot.mk _ D₀) z} ∪
      {w | ∃ D D' : {L // IsSurfaceTangle F Qin Qout L}, IsCurlInsertion D D' ∧
        w = Finsupp.single (Quot.mk _ D') (1 : R) -
          Finsupp.single (Quot.mk _ D) ((x : R) * ↑v⁻¹)} := by
  ext w
  constructor
  · rintro (⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, hpm, hpz, rfl⟩ | ⟨φ, T, T', hφ, h, h', ha, rfl⟩)
    · exact Or.inl ⟨Tp, Tm, Tz, ⟨φ, hφ, hp, hm, hz, hpm, hpz⟩, rfl⟩
    · exact Or.inr ⟨T', T, ⟨φ, hφ, h', h, ha⟩, rfl⟩
  · rintro (⟨Tp, Tm, Tz, ⟨φ, hφ, hp, hm, hz, hpm, hpz⟩, rfl⟩ |
      ⟨T', T, ⟨φ, hφ, h', h, ha⟩, rfl⟩)
    · exact Or.inl ⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, hpm, hpz, rfl⟩
    · exact Or.inr ⟨φ, T, T', hφ, h, h', ha, rfl⟩

/-- The two relations hold in `Homfly.CrossingCurlSkein`, over every surface. -/
theorem relations_hold (F : Set ℂ) :
    (∀ Dp Dm D₀ : ClosedLink F, IsCrossingTriple Dp Dm D₀ →
      (↑x⁻¹ : R) • CrossingCurlSkein.mk x v z Dp - (x : R) • CrossingCurlSkein.mk x v z Dm =
        z • CrossingCurlSkein.mk x v z D₀) ∧
    ∀ D D' : ClosedLink F, IsCurlInsertion D D' →
      CrossingCurlSkein.mk x v z D' = ((x : R) * ↑v⁻¹) • CrossingCurlSkein.mk x v z D :=
  ⟨fun _ _ _ h => mk_crossingTriple h, fun _ _ h => mk_curlInsertion h⟩

end

end FurtherTheory.LocalRelationsSanity
