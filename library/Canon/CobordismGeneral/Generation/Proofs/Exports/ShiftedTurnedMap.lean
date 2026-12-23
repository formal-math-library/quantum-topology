import Canon.CobordismGeneral.Generation.Proofs.Exports.SaddleFamily
import Canon.CobordismGeneral.Generation.Proofs.Exports.ShiftedTurned

/-!
# The turned corner of a shifted birth as a map

On the faces of the corner over the cube the turned profiles, with the square of the time before,
have the minimum as their only critical point, of index the number `c` of the negative vectors
whatever the next label is.  So they give a map of the corner into the bordisms of index at most
`c`.

## Main definitions

* `CobordismGeneral.Generation.shiftedTurnedMap`: the map.

## Main results

* `CobordismGeneral.Generation.isProfileModel_shiftedTurned`: the models.
* `CobordismGeneral.Generation.hasCriticalPointsIn_shiftedTurned`: their critical points.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index part)
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismGeneral.Generation

variable {j c : ℕ} {P : Type} [TopologicalSpace P] (f : C(P, ℝ))
  (hf : ∀ s, f s ∈ Icc (-1 : ℝ) 1) (hc : c ≤ j + 1)
  (B : C(P, FramingSpace (c + 2) (j + 3))) (w : C(P, Coord 2))

include hc in
/-- **The faces of the turned corner are profile models.** -/
theorem isProfileModel_shiftedTurned {d : Index (j + 3)}
    (z : Index.mk 1 (cubePairIndex (j + 1)) ⟶ d) (hz : Local.face z ∈ cubeCorner (j + 1)) :
    IsProfileModel (faceGrid (shiftedGrid (turnedGrid f hf) j) z) (timedRows B)
      (planeProfile (shiftedProfile fun q ↦ turnedProfile (f q.2) q.1)) (modelForm B c)
      (standardFrame (j + 2) P) (colour z) :=
  isProfileModel_planeProfile
    (isSmoothAlongFibres_shiftedProfile
      (isTurnedFace_cubeCorner f hf (j + 1) z hz).isBirthModel.smooth)
    hc (isPlanarModel_shiftedTurned f hf hc z hz)

variable [T2Space P] (hB : ∀ p i l, (B p).1 i ⬝ᵥ (B p).1 l = if i = l then 1 else 0)

include hB in
/-- **Their only critical points are minima in the plane**, of index `c`. -/
theorem hasCriticalPointsIn_shiftedTurned {d : Index (j + 3)}
    (z : Index.mk 1 (cubePairIndex (j + 1)) ⟶ d) (hz : Local.face z ∈ cubeCorner (j + 1))
    {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P)) :
    HasCriticalPointsIn (CriticalData.IsInFiltration (c + 1))
      ((isProfileModel_shiftedTurned f hf hc B z hz).family
        (saddleLabel B w).continuous.continuousOn g) := by
  by_cases ho : (colour z).isSome
  swap
  · refine (isProfileModel_shiftedTurned f hf hc B z hz).hasCriticalPointsIn
      (fun _ ↦ (saddleLabel B w).continuous.continuousOn) g fun i _ _ _ _ _ _ _ _ ↦ ?_
    rw [Option.not_isSome_iff_eq_none.1 ho] at i
    exact i.elim0
  have h := isPlanarModel_shiftedTurned (B := B) f hf hc z hz ho
  have hface := isTurnedFace_cubeCorner f hf (j + 1) z hz
  have hμ := hface.isBirthModel.smooth
  refine h.hasCriticalPointsIn (saddleLabel B w).continuous.continuousOn g
    fun u p _ _ _ hspan _ hd J hlab hH _ ↦ ⟨c, rfl, Or.inl ⟨c, le_rfl, ?_⟩⟩
  obtain ⟨-, hd'⟩ := (fibreDeriv_shiftedProfile_eq_zero_iff hμ _).1 hd
  have eb : ∀ x s,
      (faceGrid (shiftedGrid (turnedGrid f hf) j) z).lo (planeDir j 1).castSucc x s =
          (faceGrid (prefixGrid (turnedGrid f hf) (j + 1)) z).lo (planeDir j 1).castSucc x s ∧
        (faceGrid (shiftedGrid (turnedGrid f hf) j) z).hi (planeDir j 1).castSucc x s =
          (faceGrid (prefixGrid (turnedGrid f hf) (j + 1)) z).hi (planeDir j 1).castSucc x s :=
    fun x s ↦ ⟨by simp [MovingGrid.reindex, (shiftedGrid_of_le (turnedGrid f hf)
        (show j ≤ ((planeDir j 1).castSucc : ℕ) by simp)).1],
      by simp [MovingGrid.reindex, (shiftedGrid_of_le (turnedGrid f hf)
        (show j ≤ ((planeDir j 1).castSucc : ℕ) by simp)).2]⟩
  have hX := hspan 1
  rw [(eb _ _).1, (eb _ _).2] at hX
  obtain ⟨e, -⟩ := hface.eq_of_critical ho hX hd'
  have h2 : deriv (deriv fun t ↦ turnedProfile (f p) t) (plane j (timedRows B p u) 1) = 3 := by
    rw [show (deriv fun t ↦ turnedProfile (f p) t) =
      fun t ↦ 3 * (t - f p) * (1 + f p * (t - f p) / 2) from
        funext fun t ↦ (hasDerivAt_turnedProfile (f p) t).deriv, e]
    have h' := (hasDerivAt_id' (f p)).sub_const (f p)
    exact ((h'.const_mul 3).mul (((h'.const_mul (f p)).div_const 2).const_add 1)).deriv.trans
      (by simp)
  refine isMorse_shifted_of_pos (hB p) (fun x y ↦ ?_) three_pos fun i hi ↦ ?_
  · rw [hH]
    simp only [planeHessian]
    rw [fderiv_fderiv_shiftedProfile hμ, h2]
    rfl
  · rw [hlab]
    exact (saddleLabel_apply B w (u, p) (Fin.castAdd 1 i) hi).trans
      (Fin.append_left (fun i : Fin c ↦ (B p).1 (Fin.castAdd 2 i))
        (fun _ : Fin 1 ↦ planeVector (B p).1 (w p)) i)

variable {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- **The turned corner as a map**, into the bordisms of index at most `c`. -/
def shiftedTurnedMap :
    (part (cubeCorner (j + 1))).toDiagram ⋙ tensorRight S ⟶
      (filtration (j + 2) (c + 1)).toDiagram :=
  Local.Sub.lift
    (profileMap (saddleLabel B w) (part (cubeCorner (j + 1))).ι
      (fun x ↦ isProfileModel_shiftedTurned f hf hc B x.1 x.2) Rd)
    (filtration (j + 2) (c + 1))
    fun y ↦ hasCriticalPointsIn_shiftedTurned f hf hc B w hB y.1.1 y.1.2 (Rd.read y.2)

end CobordismGeneral.Generation
