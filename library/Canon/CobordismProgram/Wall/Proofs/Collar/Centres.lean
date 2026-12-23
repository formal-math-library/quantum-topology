import Canon.CobordismProgram.Wall.Proofs.Collar.Germ
import Canon.CobordismProgram.Wall.Proofs.Relative.AtWall

/-!
# Along a collar the critical points of the last time are on the wall

At a point of a collar with first position `y` the curve moving along the collar is tangent to the
family, with the last time moving at the rate `2 * y` and no other time moving.  So near the wall
the points at which a member does not submerse onto the last time are on the wall.

## Main results

* `CobordismProgram.Collar.collarVec_mem_verticalTangent`: the velocity along the collar.
* `CobordismProgram.Collar.keepsCentresOnWall_collarSub`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismGeneral (labelType)
open CobordismGeneral.Generation (IsCentre family)
open scoped Topology

noncomputable section

namespace CobordismProgram.Collar

open CobordismLow

variable {n l : ℕ}

/-- The velocity of the curve along the collar at first position `y`. -/
def collarVec (n : ℕ) (y : ℝ) : Bordism.Ambient (n + 1) :=
  (Pi.single 0 1, Pi.single (Fin.last n) (2 * y))

/-- The shear sees no move along the collar. -/
theorem collarShear_add (x : Bordism.Ambient (n + 1)) (t : ℝ) :
    collarShear n (x + ((Pi.single 0 t, Pi.single (Fin.last n) (2 * x.1 0 * t + t ^ 2)) :
      Bordism.Ambient (n + 1))) = collarShear n x := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
  · rcases eq_or_ne j 0 with rfl | hj
    · simp [collarShear]
    · simp [collarShear, hj]
  · rcases eq_or_ne i (Fin.last n) with rfl | hi
    · simp [collarShear]
      ring
    · simp [collarShear, hi]

/-- **The velocity along the collar is tangent** where membership near the point is that of the
sheared points. -/
theorem collarVec_mem_verticalTangent {M : Set (Point (n + 1) l)} {q : Point (n + 1) l}
    (hq : q ∈ M) (h : ∀ᶠ z in 𝓝 q, z ∈ M ↔ (collarShear n z.1, z.2) ∈ M) :
    collarVec n (q.1.1 0) ∈ verticalTangent M q := by
  set d : ℝ → Bordism.Ambient (n + 1) := fun t ↦
    (Pi.single 0 t, Pi.single (Fin.last n) (2 * q.1.1 0 * t + t ^ 2)) with hd
  have hdc : Continuous d :=
    ((continuous_single (A := fun _ : ℕ ↦ ℝ) 0).comp continuous_id).prodMk
      ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).comp (by fun_prop))
  have hd0 : d 0 = 0 := by simp [d]
  refine Submodule.subset_span (mem_tangentConeAt_of_seq (l := 𝓝[≠] (0 : ℝ)) (fun t ↦ t⁻¹) d
    ((hdc.tendsto' 0 0 hd0).mono_left nhdsWithin_le_nhds) ?_ ?_)
  · have hz : Tendsto (fun t ↦ ((q.1 + d t, q.2) : Point (n + 1) l)) (𝓝[≠] (0 : ℝ)) (𝓝 q) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact ((continuous_const.add hdc).prodMk continuous_const).tendsto' 0 q (by simp [hd0])
    filter_upwards [hz.eventually h] with t ht
    refine ht.2 ?_
    rw [collarShear_add]
    exact h.self_of_nhds.1 hq
  · have hlim : Tendsto (fun t : ℝ ↦ ((Pi.single 0 1, Pi.single (Fin.last n) (2 * q.1.1 0 + t)) :
        Bordism.Ambient (n + 1))) (𝓝[≠] (0 : ℝ)) (𝓝 (collarVec n (q.1.1 0))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (continuous_const.prodMk ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ)
        (Fin.last n)).comp (by fun_prop))).tendsto' 0 _ (by simp [collarVec])
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ ?_)
    refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
    · rcases eq_or_ne j 0 with rfl | hj
      · simp [d, inv_mul_cancel₀ ht]
      · simp [d, hj]
    · rcases eq_or_ne i (Fin.last n) with rfl | hi
      · simp [d]
        field_simp
      · simp [d, hi]

/-- **Near the wall of a collared family the centres are on the wall.** -/
theorem keepsCentresOnWall_collarSub (n : ℕ) :
    Relative.KeepsCentresOnWall (collarSub n) := by
  intro d L z hz p hp
  have h := (HasCollar.product hz p hp).eventually_nhds
  filter_upwards [(continuous_subtype_val.tendsto p).eventually h] with q hq hcentre
  by_contra h0
  refine hcentre.2 fun w ↦ ⟨(w (Fin.last n) / (2 * q.1.1.1 0)) • collarVec n (q.1.1.1 0),
    Submodule.smul_mem _ _ (collarVec_mem_verticalTangent q.2 hq), fun j hj ↦ ?_⟩
  obtain rfl : j = Fin.last n := le_antisymm (Fin.le_last j) hj
  simp [collarVec]
  field_simp

end CobordismProgram.Collar
