/-
The form of the Bott–Taubes anomaly is the form on the quotient of the configurations on lines.
-/
import Canon.Jacobi.KnotAnomaly
import Canon.Lemmas.Jacobi.Invariance.Renaming
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The form of the anomaly on configurations on lines

In Ohtsuki's problem list, p. 59, the integral `I(Γ)` is taken over the bundle over the sphere of
directions whose fibre is the space of configurations on the line modulo translations along the
line and positive homotheties.  A form that comes from the directions of the edges is
evaluated there at any configuration of the class and on any lifts of the tangent vectors.  The
fibre is oriented so that the translation and the homothety, followed by it, give the orientation
of the configurations.  Here this is compared with `Jacobi.Diagram.anomalyDensity`, which uses one
configuration of each class, coordinates on these, and one vector for each half-edge.

## Main statements

* `Checks.KnotAnomaly.hasDerivAt_linePosition`: the vectors are the coordinate vectors.
* `Checks.KnotAnomaly.directionFormValue_eq_anomalyDensity`: every configuration of the class and
  every lift of the vectors gives the same value.
* `Checks.KnotAnomaly.alternating_translation_homothety`: the translation and the homothety in the
  places of the first and of the last leg keep the orientation of the configurations.
-/

open Jacobi Jacobi.Diagram

noncomputable section

namespace Checks.KnotAnomaly

variable {t m : ℕ}

/-- The Euclidean space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The coordinates of a configuration on a line: its direction, the parameters of the inner legs,
and the points of the trivalent vertices. -/
abbrev Coordinates (t m : ℕ) := (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → Space)

/-- The coordinate that belongs to a half-edge: a component of the point of a trivalent vertex, the
parameter of an inner leg, and for the first and the last leg the two coordinates of the sphere. -/
def coordinateVector : HalfEdge (Fin t) (Fin (m + 2)) → Coordinates t m :=
  Sum.elim (fun q => (0, 0, Pi.single q.1 (EuclideanSpace.single q.2 1)))
    (Fin.cons ((1, 0), 0, 0) (Fin.snoc (fun l => (0, Pi.single l 1, 0)) ((0, 1), 0, 0)))

/-- A vector of functions is differentiable if its entries are. -/
theorem hasDerivAt_toLp {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun u => (WithLp.toLp 2 (f u) : Space)) (WithLp.toLp 2 f') x :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt x h

/-- The derivative of the direction in the first coordinate of the sphere. -/
theorem hasDerivAt_lineDirection_fst (q : ℝ × ℝ) :
    HasDerivAt (fun ε => lineDirection (q.1 + ε, q.2)) (lineDirectionTheta q) 0 := by
  have h1 := (hasDerivAt_id (0 : ℝ)).const_add q.1
  have hs := h1.sin
  have hc := h1.cos
  simp only [id_eq, add_zero, mul_one] at hs hc
  refine hasDerivAt_toLp (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · exact hs.mul_const (Real.cos q.2)
  · exact hs.mul_const (Real.sin q.2)
  · exact hc

/-- The derivative of the direction in the second coordinate of the sphere. -/
theorem hasDerivAt_lineDirection_snd (q : ℝ × ℝ) :
    HasDerivAt (fun ε => lineDirection (q.1, q.2 + ε)) (lineDirectionPhi q) 0 := by
  have h1 := (hasDerivAt_id (0 : ℝ)).const_add q.2
  have hs := h1.sin
  have hc := h1.cos
  simp only [id_eq, add_zero, mul_one] at hs hc
  refine hasDerivAt_toLp (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · exact (hc.const_mul (Real.sin q.1)).congr_deriv (by simp)
  · exact hs.const_mul (Real.sin q.1)
  · exact hasDerivAt_const (0 : ℝ) (Real.cos q.1)

/-- The parameters of the legs move with the coordinates of the inner ones. -/
theorem lineParameter_add_smul (v w : Fin m → ℝ) (ε : ℝ) (u : Fin (m + 2)) :
    lineParameter (v + ε • w) u =
      lineParameter v u + ε * (Fin.cons 0 (Fin.snoc w 0) : Fin (m + 2) → ℝ) u := by
  refine Fin.cases ?_ (fun u => Fin.lastCases ?_ (fun u => ?_) u) u <;> simp [lineParameter]

/-- **The vectors of the half-edges are the coordinate vectors**: the derivatives of the points of
all the vertices in the coordinates of the configurations. -/
theorem hasDerivAt_linePosition (c : Coordinates t m) (h : HalfEdge (Fin t) (Fin (m + 2))) :
    HasDerivAt (fun ε : ℝ => linePosition (c + ε • coordinateVector h)) (lineFrame c h) 0 := by
  have hlast : Fin.last (m + 1) ≠ 0 := Fin.last_pos.ne'
  refine hasDerivAt_pi.2 fun v => ?_
  rcases v with v | u
  · have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const ((coordinateVector h).2.2 v)).const_add (c.2.2 v)
    rw [one_smul] at h1
    refine h1.congr_deriv ?_
    rcases h with q | l
    · simp [coordinateVector, lineFrame, Pi.single_apply]
    · refine Fin.cases ?_ (fun l => Fin.lastCases ?_ (fun l => ?_) l) l
      · simp [coordinateVector, lineFrame]
      · simp [coordinateVector, lineFrame]
      · simp [coordinateVector, lineFrame, ← Fin.succ_last]
  · show HasDerivAt (fun ε : ℝ => lineParameter (c.2.1 + ε • (coordinateVector h).2.1) u •
        lineDirection (c.1 + ε • (coordinateVector h).1)) _ 0
    rcases h with q | l
    · simpa [coordinateVector, lineFrame] using
        hasDerivAt_const (0 : ℝ) (lineParameter c.2.1 u • lineDirection c.1)
    · refine Fin.cases ?_ (fun l => Fin.lastCases ?_ (fun l => ?_) l) l
      · simpa [coordinateVector, lineFrame, Prod.add_def, Pi.smul_def] using
          (hasDerivAt_lineDirection_fst c.1).const_smul (lineParameter c.2.1 u)
      · simpa [coordinateVector, lineFrame, Prod.add_def, Pi.smul_def] using
          (hasDerivAt_lineDirection_snd c.1).const_smul (lineParameter c.2.1 u)
      · have e : ((Pi.single (Sum.inr l.castSucc.succ) (lineDirection c.1) :
            Fin t ⊕ Fin (m + 2) → Space) (Sum.inr u)) =
              (Fin.cons 0 (Fin.snoc (Pi.single l 1) 0) : Fin (m + 2) → ℝ) u •
                lineDirection c.1 := by
          refine Fin.cases (by simp) (fun u => Fin.lastCases (by simp) (fun u => ?_) u) u
          simp [Pi.single_apply]
        have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const ((Fin.cons 0 (Fin.snoc (Pi.single l 1) 0) :
          Fin (m + 2) → ℝ) u)).const_add (lineParameter c.2.1 u)).smul_const (lineDirection c.1)
        rw [one_mul, ← e] at h1
        simpa [coordinateVector, lineFrame, lineParameter_add_smul, ← Fin.succ_last] using h1

/-- **Every configuration of the class and every lift of the vectors gives the value of the form.**
The configuration may be enlarged and moved along its line, multiples of the translation and of
the homothety may be added to the vectors, and the edges may be directed as one likes. -/
theorem directionFormValue_eq_anomalyDensity (D : Diagram (Fin t) (Fin (m + 2)))
    {T : Finset (HalfEdge (Fin t) (Fin (m + 2)))} (hT : D.IsEdgeDirection T) (c : Coordinates t m)
    {a : ℝ} (ha : 0 < a) (b : ℝ) (r s : HalfEdge (Fin t) (Fin (m + 2)) → ℝ) :
    D.directionFormValue T (fun v => a • linePosition c v + b • lineDirection c.1)
      (fun h v => a • lineFrame c h v + r h • lineDirection c.1 + s h • linePosition c v) =
        D.anomalyDensity c := by
  rw [anomalyDensity,
    Invariance.directionFormValue_tails D (Invariance.isEdgeDirection_edgeTails D) hT,
    directionFormValue, directionFormValue]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => congrArg (_ * ·)
    (Finset.prod_congr rfl fun h _ => ?_))
  have e1 : ∀ p q x : Space, a • p + b • x - (a • q + b • x) = a • (p - q) := fun p q x => by module
  have e2 : ∀ (k l : ℝ) (p q x v w : Space), a • v + k • x + l • p - (a • w + k • x + l • q) =
      a • (v - w) + l • (p - q) := fun k l p q x v w => by module
  rw [e1, e2, e2]
  exact Convergence.solidAngleForm_rescale ha _ _ _ _ _

/-- An alternating form sees of a combination of the vectors the multiple of the one in its
place. -/
theorem map_update_combination {H M : Type*} [Fintype H] [DecidableEq H] [AddCommGroup M]
    [Module ℝ M] (f : M [⋀^H]→ₗ[ℝ] ℝ) (F : H → M) (a : H) (z : H → ℝ) :
    f (Function.update F a (∑ b, z b • F b)) = z a * f F := by
  rw [AlternatingMap.map_update_sum, Finset.sum_eq_single a]
  · rw [AlternatingMap.map_update_smul, Function.update_eq_self, smul_eq_mul]
  · intro b _ hb
    rw [AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _ hb.symm, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The combinations of the coordinate vectors of the configurations on a line. -/
theorem sum_smul_knotCoordinateVector (x : Space) (p : Fin (m + 2) → ℝ) (y : Fin t → Space)
    (z : HalfEdge (Fin t) (Fin (m + 2)) → ℝ) :
    ∑ b, z b • knotCoordinateVector (fun u => u • x) (p, y) b =
      Sum.elim (fun v => WithLp.toLp 2 fun i => z (Sum.inl (v, i))) fun l => z (Sum.inr l) • x := by
  have hx : ∀ u : ℝ, deriv (fun u : ℝ => u • x) u = x := fun u => by
    simpa using ((hasDerivAt_id u).smul_const x).deriv
  funext v
  rw [Finset.sum_apply, Fintype.sum_sum_type]
  rcases v with v | l
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
    · ext i
      simp [knotCoordinateVector, Pi.single_apply, Finset.sum_apply]
    · intro u _ hu
      simp [knotCoordinateVector, Ne.symm hu]
    · exact fun h => absurd (Finset.mem_univ v) h
  · simp [knotCoordinateVector, hx, Pi.single_apply]

/-- **The orientation of the fibre.**  If the vectors of the first and of the last leg are replaced
by the translation along the line and by the homothety, every alternating form keeps its value on
the coordinate vectors of the configurations on the line. -/
theorem alternating_translation_homothety (c : Coordinates t m)
    (f : (Fin t ⊕ Fin (m + 2) → Space) [⋀^HalfEdge (Fin t) (Fin (m + 2))]→ₗ[ℝ] ℝ) :
    f (Function.update (Function.update (knotCoordinateVector (fun u => u • lineDirection c.1)
      (lineParameter c.2.1, c.2.2)) (Sum.inr 0) fun _ => lineDirection c.1)
        (Sum.inr (Fin.last (m + 1))) (linePosition c)) =
      f (knotCoordinateVector (fun u => u • lineDirection c.1) (lineParameter c.2.1, c.2.2)) := by
  set F := knotCoordinateVector (fun u => u • lineDirection c.1) (lineParameter c.2.1, c.2.2)
    with hF
  have h1 : (fun _ => lineDirection c.1 : Fin t ⊕ Fin (m + 2) → Space) =
      ∑ b, Sum.elim (fun q : Fin t × Fin 3 => lineDirection c.1 q.2) (fun _ => 1) b • F b := by
    rw [hF, sum_smul_knotCoordinateVector]
    funext v
    rcases v with v | l
    · rfl
    · exact (one_smul ℝ _).symm
  set F' := Function.update F (Sum.inr 0) fun _ => lineDirection c.1 with hF'
  have h2 : linePosition c = ∑ b, Sum.elim (fun q : Fin t × Fin 3 => c.2.2 q.1 q.2)
      (lineParameter c.2.1) b • F' b := by
    have h3 : ∀ b,
        Sum.elim (fun q : Fin t × Fin 3 => c.2.2 q.1 q.2) (lineParameter c.2.1) b • F' b =
          Sum.elim (fun q : Fin t × Fin 3 => c.2.2 q.1 q.2) (lineParameter c.2.1) b • F b := by
      intro b
      rcases eq_or_ne b (Sum.inr 0) with rfl | hb
      · simp [lineParameter]
      · rw [hF', Function.update_of_ne hb]
    rw [Finset.sum_congr rfl fun b _ => h3 b, hF, sum_smul_knotCoordinateVector]
    funext v
    rcases v with v | l <;> rfl
  rw [h2, map_update_combination, hF', h1, map_update_combination]
  simp [lineParameter]

end Checks.KnotAnomaly
