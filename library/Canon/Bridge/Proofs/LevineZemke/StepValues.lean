/-
The values of relabellings, births and deaths at winding colours.
-/
import Canon.Bridge.Proofs.LevineZemke.ColourValues
import Canon.Bridge.Proofs.LevineZemke.IsotopySteps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.DrawnCycle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelledMap

/-!
# The values of relabellings, births and deaths at winding colours

Each step of a movie has as class the lift of its formal map divided by the value at the winding
colours.  For a relabelling this value is its sign, and for a birth or a death it is the weight of
a disc in the colour of the new circle.

## Main results

* `Canon.LinkHomology.MovieStep.IsSweptOut.exists_class`;
* `Canon.LinkHomology.colourPairing_relabel`, `Canon.LinkHomology.colourPairing_birth`,
  `Canon.LinkHomology.colourPairing_death`.
-/

noncomputable section

open CategoryTheory Set

attribute [local instance] Mat_.linear

namespace Canon.LinkHomology

open _root_.Canon.BarNatan UnorientedVirtualTangleDiagram Canon.ClarkMorrisonWalker LinkCobordism Sum
open VirtualTangleDiagram (ofLinkDiagram gaussianClass)

/-- A step of a movie has as class the lift of its formal map over the value of that map. -/
theorem MovieStep.IsSweptOut.exists_class
    {κ : ∀ Z : DrawnDiagram,
      FormalComparison (plainFunctor GaussianInt gaussianUnitI) Z.drawing.isPlanar_ofLinkDiagram}
    (hκ : ∀ Z : DrawnDiagram, (∀ B, (κ Z).IsColouredAt (windingColour Z) B) ∧
      (κ Z).IsTwistedAt (VirtualTangleDiagram.ofLinkDiagram Z.diagram).orientedLayer.1
        (windingCycle Z).colour)
    {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {D D' : LinkDiagram}
    {V : D.Drawing L} {V' : D'.Drawing L'} {step : MovieStep D D'}
    (hw : step.IsSweptOut T a b V V') (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L') :
    ∃ (χ : disorientedComplex D (isSquareZero GaussianInt gaussianUnitI D) ⟶
        disorientedComplex D' (isSquareZero GaussianInt gaussianUnitI D'))
      (ρ : drawnBracket ⟨L, D, V⟩ ⟶ drawnBracket ⟨L', D', V'⟩),
      step.IsDisorientedStepMap χ ∧
      step.IsFormalStepMap ℤ V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram ρ ∧
      (HomotopyCategory.quotient _ _).map χ = (κ ⟨L, D, V⟩).liftClass (κ ⟨L', D', V'⟩)
        (Ring.inverse (colourPairing (windingCycle ⟨L, D, V⟩) (windingCycle ⟨L', D', V'⟩) ρ) •
          gaussianClass ρ) := by
  have hms : MovieStep.IsMovieStep (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) step :=
    ⟨_, _, T, a, b, hab, hsub, hL, hL', hw⟩
  obtain ⟨χ, hχ, -⟩ := exists_isDisorientedStepMap_of_isMovieStep ⟨_, _, V⟩ ⟨_, _, V'⟩
    (isSquareZero GaussianInt gaussianUnitI D) (isSquareZero GaussianInt gaussianUnitI D') step
    hms
  obtain ⟨_, ⟨ρ, hρ, rfl⟩, hlift⟩ := exists_isNormalisedStep_of_isMovieStep hκ
    (exists_isLiftUpToUnit_and_hasValueOne hκ) _ _ (isSquareZero GaussianInt gaussianUnitI D)
    (isSquareZero GaussianInt gaussianUnitI D') step hms χ hχ
  exact ⟨χ, ρ, hχ, hρ, hlift⟩

variable {D : LinkDiagram}

section general

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {B : Finset (Fin D.numCrossings)} {k : PointColouring D}

/-- The value of the entry of a relabelling at kept colours is its sign. -/
theorem colourEntry_relabelEntry (M : D.Relabelling D') {k' : PointColouring D'}
    (hk : IsColoured D B k) (hk' : IsColoured D' (B.image M.crossing) k')
    (e : ∀ p, k' (M.point p) = k p) :
    colourEntry k k' (MovieStep.relabelEntry ℤ hD hD' M B (B.image M.crossing)) =
      (-1) ^ inversionsOn M.crossing B := by
  classical
  unfold MovieStep.relabelEntry
  rw [if_pos rfl, map_zsmul]
  have hv : ∀ C, circleValue hD' (B.image M.crossing) k' (relabelCircle hD hD' M B C) =
      circleValue hD B k C := fun C => by
    obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    exact ((congrArg (circleValue hD' (B.image M.crossing) k')
      (relabelCircle_closedCircleOf hD hD' M B p)).trans (hk'.circleValue_closedCircleOf _)).trans
        ((e p).trans (hk.circleValue_closedCircleOf p).symm)
  refine (congrArg (_ • ·) ((colourEntry_pointSurface_of_map (relabelCircle hD hD' M B)
    (fun C C' => ⟨?_, fun h => ?_⟩) hv).trans ?_)).trans (b := (_ : ℤ) • (1 : GaussianInt)) ?_
  · rintro ⟨p, q, rfl, rfl, rfl⟩
    exact relabelCircle_closedCircleOf _ _ _ _ p
  · obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    exact ⟨p, M.point p, rfl, rfl, (relabelCircle_closedCircleOf _ _ _ _ p).symm.trans h⟩
  · rw [← (relabelCircle hD hD' M B).prod_comp, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun C _ => (congrArg (_ * colourWeight · 1) (hv C)).trans
      (colourWeight_neg_one_mul_one _)
  · simp

end general

/-- The circle at the new point is not an old one, and all others are. -/
theorem closedCircleOf_keptPoint_ne {hE : (ofLinkDiagram D.addCircle).IsPlanar}
    (B : Finset (Fin D.numCrossings)) (p : MarkedPoint D.toUnorientedDiagram) :
    closedCircleOf hE B (keptPoint D p) ≠ closedCircleOf hE B (inr (Fin.last D.numFreeCircles)) :=
  fun h => (forall_ne_keptCircle_iff B _).2 rfl (markedCircle p B)
    ((keptCircle_markedCircle B p).trans ((closedCircleOf_eq_iff_markedCircle (hD := hE) _ _).1 h :))

open scoped Classical in
/-- A product over the circles with one more is that over the old ones times the new factor. -/
theorem prod_addCircle {hD : (ofLinkDiagram D).IsPlanar}
    {hE : (ofLinkDiagram D.addCircle).IsPlanar} (B : Finset (Fin D.numCrossings))
    {M : Type*} [CommMonoid M] (u : (stateSmoothing hE B).Circle → M)
    (f : (stateSmoothing hD B).Circle → (stateSmoothing hE B).Circle)
    (hf : ∀ p, f (closedCircleOf hD B p) = closedCircleOf hE B (keptPoint D p)) :
    ∏ C', u C' = (∏ C, u (f C)) * u (closedCircleOf hE B (inr (Fin.last D.numFreeCircles))) := by
  have hinj : Function.Injective f := fun C C' h => by
    obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    obtain ⟨q, rfl⟩ := closedCircleOf_surjective hD C'
    rw [hf, hf] at h
    exact (closedCircleOf_eq_iff_markedCircle (hD := hD) p q).2 (keptCircle_injective B
      ((keptCircle_markedCircle B p).trans
        (((closedCircleOf_eq_iff_markedCircle (hD := hE) _ _).1 h).trans (keptCircle_markedCircle B q).symm)))
  have huniv : (Finset.univ : Finset (stateSmoothing hE B).Circle) =
      insert (closedCircleOf hE B (inr (Fin.last D.numFreeCircles)))
        (Finset.univ.image f) := Finset.ext fun C' => by
    refine iff_of_true (Finset.mem_univ _) ?_
    obtain ⟨q, rfl⟩ := closedCircleOf_surjective hE C'
    rcases q with x | i
    · exact Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨_, Finset.mem_univ _, hf (inl x)⟩)
    · revert i
      show ∀ i : Fin (D.numFreeCircles + 1), _
      intro i
      induction i using Fin.lastCases with
      | last => exact Finset.mem_insert_self _ _
      | cast i => exact Finset.mem_insert_of_mem (Finset.mem_image.2
          ⟨_, Finset.mem_univ _, hf (inr i)⟩)
  have hnew : closedCircleOf hE B (inr (Fin.last D.numFreeCircles)) ∉ Finset.univ.image f :=
    fun h => by
      obtain ⟨C, -, hC⟩ := Finset.mem_image.1 h
      obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
      exact closedCircleOf_keptPoint_ne B p ((hf p).symm.trans hC)
  rw [huniv, Finset.prod_insert hnew, Finset.prod_image hinj.injOn, mul_comm]

/-- The map of the circles to those with one more. -/
theorem exists_keptClosedCircle (hD : (ofLinkDiagram D).IsPlanar)
    (hE : (ofLinkDiagram D.addCircle).IsPlanar) (B : Finset (Fin D.numCrossings)) :
    ∃ f : (stateSmoothing hD B).Circle → (stateSmoothing hE B).Circle,
      ∀ p, f (closedCircleOf hD B p) = closedCircleOf hE B (keptPoint D p) := by
  refine ⟨fun C => closedCircleOf hE B
    (keptPoint D (Function.surjInv (closedCircleOf_surjective hD) C)), fun p => ?_⟩
  exact (closedCircleOf_eq_iff_markedCircle (hD := hE) _ _).2 ((keptCircle_markedCircle B _).symm.trans
    ((congrArg (keptCircle B) ((closedCircleOf_eq_iff_markedCircle (hD := hD) _ _).1
      (Function.surjInv_eq (closedCircleOf_surjective hD) _))).trans
        (keptCircle_markedCircle B p)))

section general

variable {D : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hE : (ofLinkDiagram D.addCircle).IsPlanar} {B : Finset (Fin D.numCrossings)}
  {k : PointColouring D} {k' : PointColouring D.addCircle}

/-- The value of the entry of a birth at kept colours is the weight of a disc. -/
theorem colourEntry_birthEntry (hk : IsColoured D B k) (hk' : IsColoured D.addCircle B k')
    (e : ∀ p, k' (keptPoint D p) = k p) :
    colourEntry k k' (MovieStep.birthEntry ℤ hD hE B B) =
      colourWeight (k' (inr (Fin.last D.numFreeCircles))) 1 := by
  classical
  obtain ⟨f, hf⟩ := exists_keptClosedCircle hD hE B
  unfold MovieStep.birthEntry
  rw [if_pos rfl]
  have hv : ∀ C, circleValue hE B k' (f C) = circleValue hD B k C := fun C => by
    obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    exact ((congrArg (circleValue hE B k') (hf p)).trans
      (hk'.circleValue_closedCircleOf _)).trans
        ((e p).trans (hk.circleValue_closedCircleOf p).symm)
  refine (colourEntry_pointSurface_of_map f (fun C C' => ⟨?_, fun h => ?_⟩) hv).trans ?_
  · rintro ⟨p, q, rfl, rfl, rfl⟩
    exact hf p
  · obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    exact ⟨p, keptPoint D p, rfl, rfl, (hf p).symm.trans h⟩
  refine (congrArg (_ * ·) (prod_addCircle B _ f hf)).trans ?_
  rw [← mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun C _ => (congrArg (_ * colourWeight · 1) (hv C)).trans
      (colourWeight_neg_one_mul_one _), one_mul]
  exact congrArg (colourWeight · 1) (hk'.circleValue_closedCircleOf _)

/-- The value of the entry of a death at kept colours is the weight of a disc. -/
theorem colourEntry_deathEntry (hk : IsColoured D B k) (hk' : IsColoured D.addCircle B k')
    (e : ∀ p, k' (keptPoint D p) = k p) :
    colourEntry k' k (MovieStep.deathEntry ℤ hD hE B B) =
      colourWeight (k' (inr (Fin.last D.numFreeCircles))) 1 := by
  classical
  obtain ⟨f, hf⟩ := exists_keptClosedCircle hD hE B
  unfold MovieStep.deathEntry
  rw [if_pos rfl]
  have hv : ∀ C, circleValue hE B k' (f C) = circleValue hD B k C := fun C => by
    obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    exact ((congrArg (circleValue hE B k') (hf p)).trans
      (hk'.circleValue_closedCircleOf _)).trans
        ((e p).trans (hk.circleValue_closedCircleOf p).symm)
  refine (colourEntry_pointSurface_of_map_flip f (fun C C' => ⟨?_, fun h => ?_⟩) hv).trans ?_
  · rintro ⟨p, q, rfl, rfl, rfl⟩
    exact hf q
  · obtain ⟨q, rfl⟩ := closedCircleOf_surjective hD C'
    exact ⟨keptPoint D q, q, rfl, (hf q).symm.trans h, rfl⟩
  refine (congrArg (· * _) (prod_addCircle B _ f hf)).trans ?_
  rw [mul_right_comm, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun C _ => (congrArg (colourWeight · 1 * _) (hv C)).trans
      ((mul_comm _ _).trans (colourWeight_neg_one_mul_one _)), one_mul]
  exact congrArg (colourWeight · 1) (hk'.circleValue_closedCircleOf _)

end general

variable {L L' : Link} {D : LinkDiagram} {V : D.Drawing L}

/-- The value of a relabelling is the sign by which it orders the crossings of the oriented
resolution. -/
theorem colourPairing_relabel {D' : LinkDiagram} {V' : D'.Drawing L'} {M : D.Relabelling D'}
    {φ : _} (hφ : (MovieStep.relabel M).IsFormalStepMap ℤ V.isPlanar_ofLinkDiagram
      V'.isPlanar_ofLinkDiagram φ)
    (e : ∀ p, windingColour ⟨L', D', V'⟩ (M.point p) = windingColour ⟨L, D, V⟩ p) :
    (ofLinkDiagram D').orientedLayer.1 = (ofLinkDiagram D).orientedLayer.1.image M.crossing ∧
    colourPairing (windingCycle ⟨L, D, V⟩) (windingCycle ⟨L', D', V'⟩) φ =
      (-1) ^ inversionsOn M.crossing (ofLinkDiagram D).orientedLayer.1 := by
  have hk := isCanonicalColour_windingColour (⟨L, D, V⟩ : DrawnDiagram)
  have hk' := isCanonicalColour_windingColour (⟨L', D', V'⟩ : DrawnDiagram)
  have hB : (ofLinkDiagram D').orientedLayer.1 =
      (ofLinkDiagram D).orientedLayer.1.image M.crossing := Finset.ext fun c => by
    obtain ⟨c, rfl⟩ := M.crossing.surjective c
    exact (hk.mem_iff_mem hk' fun s => e (inl (c, s))).trans
      M.crossing.injective.mem_finset_image.symm
  refine ⟨hB, ((IsCanonicalColour.colourPairing_eq hk hk' φ).trans
    (congrArg _ (hφ 0 _ _))).trans ?_⟩
  have key : ∀ B', B' = (ofLinkDiagram D).orientedLayer.1.image M.crossing →
      IsColoured D' B' (windingColour ⟨L', D', V'⟩) →
      colourEntry (windingColour ⟨L, D, V⟩) (windingColour ⟨L', D', V'⟩)
        (MovieStep.relabelEntry ℤ V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram M
          (ofLinkDiagram D).orientedLayer.1 B') =
        (-1) ^ inversionsOn M.crossing (ofLinkDiagram D).orientedLayer.1 := by
    rintro _ rfl h
    exact colourEntry_relabelEntry M hk.toIsColoured h e
  exact key _ hB hk'.toIsColoured

variable {V' : D.addCircle.Drawing L'}

/-- The value of a birth is the weight of a disc in the colour of the new circle. -/
theorem colourPairing_birth {φ : _}
    (hφ : (MovieStep.birth D).IsFormalStepMap ℤ V.isPlanar_ofLinkDiagram
      V'.isPlanar_ofLinkDiagram φ)
    (e : ∀ p, windingColour ⟨L', D.addCircle, V'⟩ (keptPoint D p) = windingColour ⟨L, D, V⟩ p) :
    colourPairing (windingCycle ⟨L, D, V⟩) (windingCycle ⟨L', D.addCircle, V'⟩) φ =
      colourWeight (windingColour ⟨L', D.addCircle, V'⟩ (inr (Fin.last D.numFreeCircles))) 1 := by
  have hk := isCanonicalColour_windingColour (⟨L, D, V⟩ : DrawnDiagram)
  have hk' := isCanonicalColour_windingColour (⟨L', D.addCircle, V'⟩ : DrawnDiagram)
  refine ((IsCanonicalColour.colourPairing_eq hk hk' φ).trans (congrArg _ (hφ 0 _ _))).trans ?_
  have key : ∀ B' : Finset (Fin D.numCrossings), B' = (ofLinkDiagram D).orientedLayer.1 →
      IsColoured D.addCircle B' (windingColour ⟨L', D.addCircle, V'⟩) →
      colourEntry (windingColour ⟨L, D, V⟩) (windingColour ⟨L', D.addCircle, V'⟩)
        (MovieStep.birthEntry ℤ V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram
          (ofLinkDiagram D).orientedLayer.1 B') =
        colourWeight (windingColour ⟨L', D.addCircle, V'⟩ (inr (Fin.last D.numFreeCircles))) 1 := by
    rintro _ rfl h
    exact colourEntry_birthEntry hk.toIsColoured h e
  exact key _ (MovieStep.state_eq_of_keptPoint (D := D) hk hk' e) hk'.toIsColoured

/-- The value of a death is the weight of a disc in the colour of the circle that dies. -/
theorem colourPairing_death {φ : _}
    (hφ : (MovieStep.death D).IsFormalStepMap ℤ V'.isPlanar_ofLinkDiagram
      V.isPlanar_ofLinkDiagram φ)
    (e : ∀ p, windingColour ⟨L', D.addCircle, V'⟩ (keptPoint D p) = windingColour ⟨L, D, V⟩ p) :
    colourPairing (windingCycle ⟨L', D.addCircle, V'⟩) (windingCycle ⟨L, D, V⟩) φ =
      colourWeight (windingColour ⟨L', D.addCircle, V'⟩ (inr (Fin.last D.numFreeCircles))) 1 := by
  have hk := isCanonicalColour_windingColour (⟨L, D, V⟩ : DrawnDiagram)
  have hk' := isCanonicalColour_windingColour (⟨L', D.addCircle, V'⟩ : DrawnDiagram)
  refine ((IsCanonicalColour.colourPairing_eq hk' hk φ).trans (congrArg _ (hφ 0 _ _))).trans ?_
  have key : ∀ B' : Finset (Fin D.numCrossings), B' = (ofLinkDiagram D).orientedLayer.1 →
      IsColoured D.addCircle B' (windingColour ⟨L', D.addCircle, V'⟩) →
      colourEntry (windingColour ⟨L', D.addCircle, V'⟩) (windingColour ⟨L, D, V⟩)
        (MovieStep.deathEntry ℤ V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram
          B' (ofLinkDiagram D).orientedLayer.1) =
        colourWeight (windingColour ⟨L', D.addCircle, V'⟩ (inr (Fin.last D.numFreeCircles))) 1 := by
    rintro _ rfl h
    exact colourEntry_deathEntry hk.toIsColoured h e
  exact key _ (MovieStep.state_eq_of_keptPoint (D := D) hk hk' e) hk'.toIsColoured

end Canon.LinkHomology

end
