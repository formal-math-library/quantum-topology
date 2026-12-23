/-
The Euler characteristic of sums with the complex projective plane.
-/
import Canon.Bordism.ProjectivePlaneStable
import Canon.Lemmas.Bordism.SumEulerCharacteristic
import Canon.Lemmas.Kirby.ProjectivePlaneCycles

/-!
# Sums with the projective plane and the Euler characteristic

The plane without a point deforms onto the line at infinity, so its Euler characteristic is three,
and each sum with it adds one, whatever its orientation.

## Main results

* `Kirby.ProjectivePlane.eulerCharacteristic_eq`: `χ(CP²) = 3`.
* `BordismB.IsProjectivePlaneStablyDiffeomorphic.eulerCharacteristic_eq`: `CP²`-stably
  diffeomorphic bordisms have the same Euler characteristic.
* `BordismB.IsProjectivePlaneSum.not_isProjectivePlaneStablyDiffeomorphic`: a bordism is not
  `CP²`-stably diffeomorphic to its sum with the plane.
-/

open Set Function Topology Metric AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

/-- The complex projective plane has Euler characteristic three. -/
theorem Kirby.ProjectivePlane.eulerCharacteristic_eq :
    eulerCharacteristic Kirby.ProjectivePlane = 3 := by
  obtain ⟨N, f⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 4) Kirby.ProjectivePlane
  let e : ContinuousMap.HomotopyEquiv ↥({origin}ᶜ : Set Kirby.ProjectivePlane)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    { toFun := sphereProj
      invFun := infinityLine
      left_inv := homotopic_infinityLine_sphereProj
      right_inv := by
        rw [sphereProj_infinityLine] }
  rw [(BordismB.eulerCharacteristic_puncture f (isOpenEmbedding_chartInv 2)).2]
  show eulerCharacteristic ↥({origin}ᶜ : Set Kirby.ProjectivePlane) + 1 = 3
  rw [eulerCharacteristic_eq_of_homotopyEquiv e, eulerCharacteristic_unitSphere]
  norm_num

namespace BordismB

variable {A B : ClosedOrientedManifold 3} {W W' : BordismB A B}
  {o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane}

/-- A sum with the plane adds one to the Euler characteristic. -/
theorem IsProjectivePlaneSum.eulerCharacteristic_eq (h : IsProjectivePlaneSum o W W') :
    eulerCharacteristic W'.carrier = eulerCharacteristic W.carrier + 1 := by
  obtain ⟨S, ψ, -, hs⟩ := h
  have := hs.eulerCharacteristic_add_two
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph ψ.toHomeomorph,
    Kirby.ProjectivePlane.eulerCharacteristic_eq] at this
  linarith

/-- Sums with `n` planes add `n` to the Euler characteristic. -/
theorem IsProjectivePlaneSums.eulerCharacteristic_eq :
    ∀ {n : ℕ} {W V : BordismB A B}, IsProjectivePlaneSums o n W V →
      eulerCharacteristic V.carrier = eulerCharacteristic W.carrier + n
  | 0, _, _, h => by simp [Equiv.eulerCharacteristic_eq h]
  | n + 1, _, _, ⟨U, hU, hs⟩ => by
    rw [hs.eulerCharacteristic_eq, IsProjectivePlaneSums.eulerCharacteristic_eq hU]
    push_cast
    ring

/-- `CP²`-stably diffeomorphic bordisms have the same Euler characteristic. -/
theorem IsProjectivePlaneStablyDiffeomorphic.eulerCharacteristic_eq
    (h : W.IsProjectivePlaneStablyDiffeomorphic W') :
    eulerCharacteristic W.carrier = eulerCharacteristic W'.carrier := by
  obtain ⟨n, m, U, V, U', V', a, b, c, d, e⟩ := h
  linarith [a.eulerCharacteristic_eq, b.eulerCharacteristic_eq, c.eulerCharacteristic_eq,
    d.eulerCharacteristic_eq, Equiv.eulerCharacteristic_eq e]

/-- A bordism is not `CP²`-stably diffeomorphic to its sum with the plane. -/
theorem IsProjectivePlaneSum.not_isProjectivePlaneStablyDiffeomorphic
    (h : IsProjectivePlaneSum o W W') : ¬ W.IsProjectivePlaneStablyDiffeomorphic W' :=
  fun hs => by linarith [hs.eulerCharacteristic_eq, h.eulerCharacteristic_eq]

end BordismB
