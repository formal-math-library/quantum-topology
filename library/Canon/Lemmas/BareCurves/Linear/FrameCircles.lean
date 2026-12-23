/-
Loops of frames in which two planes turn once.
-/
import Canon.Lemmas.BareCurves.Linear.Sign
import Canon.Lemmas.Manifold.FrameRotationMap

/-!
# Loops of frames with two turns

Along a circle the plane of the first two vectors of a frame turns once, and so does the plane of
the last two vectors.  Such a loop of frames passes the test of a spin structure.

## Main result

* `BareCurves.IsSpinTest.closes_of_two_turns`
-/

open Manifold Module
open scoped ContDiff Real

namespace BareCurves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- A constant loop of frames closes up. -/
private theorem IsSpinTest.closes_const (hc : IsSpinTest closes) (p : OrientedFrameBundle o) :
    closes (ContinuousMap.const Circle p) := by
  obtain ⟨s, -, h, hs⟩ := hc.exists_pathSign
  have h1 := h p p p (Path.refl p) (Path.refl p)
  rw [Path.refl_trans_refl] at h1
  exact (hs _).2 (left_eq_mul.1 h1)

/-- A quarter turn of a plane of the frames of a loop gives a homotopic loop. -/
private theorem homotopic_quarter (c : C(Circle, OrientedFrameBundle o))
    {i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))} (h : i ≠ j) :
    c.Homotopic ((OrientedFrameBundle.rotationMap i j h).comp
      ((ContinuousMap.const Circle (Circle.exp (π / 2))).prodMk c)) := by
  refine ⟨⟨(OrientedFrameBundle.rotationMap i j h).comp
    ⟨fun x => (Circle.exp (x.1 * (π / 2)), c x.2), by fun_prop⟩, fun z => ?_, fun z => ?_⟩⟩ <;>
  simp [OrientedFrameBundle.rotationMap_one]

/-- Two quarter turns take a turn of the first two of three vectors to a turn of the last two. -/
private theorem turned_eq {V n : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq n]
    {e : Fin 3 ≃ n} (R : n → n → Circle → (n → V) → n → V) (hR : ∀ i j z v k, R i j z v k =
      if k = i then (z : ℂ).re • v i + (z : ℂ).im • v j
      else if k = j then -(z : ℂ).im • v i + (z : ℂ).re • v j else v k) (v : n → V) (z : Circle) :
    R (e 1) (e 2) (Circle.exp (π / 2)) (R (e 0) (e 2) (Circle.exp (π / 2)) (R (e 0) (e 1) z v)) =
      R (e 1) (e 2) z (R (e 1) (e 2) (Circle.exp (π / 2))
        (R (e 0) (e 2) (Circle.exp (π / 2)) (R (e 0) (e 1) 1 v))) := by
  have h1 : ((Circle.exp (π / 2) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  funext l
  obtain ⟨m, rfl⟩ := e.surjective l
  fin_cases m <;> simp [hR, h1, add_comm]

/-- A loop in which the plane of the first two vectors of a frame turns once, and the plane of the
last two vectors as well, closes up. -/
theorem IsSpinTest.closes_of_two_turns (hc : IsSpinTest closes) (p : OrientedFrameBundle o)
    {e : Fin 3 → Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))}
    (he : e = finCongr finrank_euclideanSpace_fin.symm) (h01 : e 0 ≠ e 1) (h12 : e 1 ≠ e 2) :
    closes ((OrientedFrameBundle.rotationMap (e 1) (e 2) h12).comp
      ((ContinuousMap.id Circle).prodMk (OrientedFrameBundle.rotationLoop p (e 0) (e 1) h01))) := by
  have h02 : e 0 ≠ e 2 := by simp [he]
  obtain ⟨c, hc1, hc2⟩ : ∃ c : C(Circle, OrientedFrameBundle o),
      (OrientedFrameBundle.rotationLoop p (e 0) (e 1) h01).Homotopic c ∧
        ∀ z, (c z).1 = ((c 1).1.1, fun l =>
          ⟨(c 1).1.1, OrientedFrameBundle.rotatedVec (c 1) (e 1) (e 2) z l⟩) := by
    refine ⟨_, (homotopic_quarter _ h02).trans (homotopic_quarter _ h12), fun z => ?_⟩
    refine Prod.ext rfl (funext fun l => congrArg (Bundle.TotalSpace.mk p.1.1) ?_)
    subst he
    exact congrFun (turned_eq (e := finCongr finrank_euclideanSpace_fin.symm)
      (fun i j z v k => if k = i then (z : ℂ).re • v i + (z : ℂ).im • v j
        else if k = j then -(z : ℂ).im • v i + (z : ℂ).re • v j else v k)
      (fun _ _ _ _ _ => rfl) (OrientedFrameBundle.vec p) z) l
  subst he
  refine (hc.turn _ _ 1 fun z => by rw [zpow_one]; rfl).2 (iff_of_false (fun h => ?_) (by decide))
  have h1 := (hc.turn (ContinuousMap.const Circle (c 1)) c 1 fun z => by
    rw [zpow_one]
    exact hc2 z).1 (hc.of_homotopic _ _ hc1 h)
  exact absurd (h1.1 (hc.closes_const _)) (by decide)

end BareCurves
