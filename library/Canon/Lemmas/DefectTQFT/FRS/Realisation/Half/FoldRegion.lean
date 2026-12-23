/-
Regions of the plane around a half disc at the line and a band below it.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Disc

/-!
# The regions of a folded half disc

## Main definitions

* `DefectTQFT.FRS.foldDomain c R τ`: the part of a ball above the height `-τ`.
* `DefectTQFT.FRS.foldBand c rb θ τ`: below the line, the vertical through the centre and a band.
-/

open Set Metric

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane)

/-- The part of the ball about `c` above the height `-τ`. -/
def foldDomain (c : Plane) (R τ : ℝ) : Set Plane :=
  ball c R ∩ {z | -τ < z 0}

/-- Below the line: the vertical through `c` and the band of the width `rb` near the line. -/
def foldBand (c : Plane) (rb θ τ : ℝ) : Set Plane :=
  {z | z 0 < 0 ∧ (z 1 = c 1 ∨ (-(θ * τ) ≤ z 0 ∧ |z 1 - c 1| ≤ rb))}

theorem isOpen_foldDomain (c : Plane) (R τ : ℝ) : IsOpen (foldDomain c R τ) :=
  isOpen_ball.inter (isOpen_lt continuous_const
    ((EuclideanSpace.proj (0 : Fin 2)).continuous))

theorem convex_foldDomain (c : Plane) (R τ : ℝ) : Convex ℝ (foldDomain c R τ) :=
  (convex_ball _ _).inter
    ((convex_Ioi (-τ)).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)

/-- The coordinates of a point of the domain. -/
theorem foldDomain_subset {c : Plane} (hc : c 0 = 0) {R τ : ℝ} {z : Plane}
    (hz : z ∈ foldDomain c R τ) : z 0 ∈ Ioo (-τ) R ∧ |z 1 - c 1| < R := by
  have h : ∀ i, |z i - c i| < R := fun i => (Real.dist_eq (z i) (c i)).symm.trans_lt
    ((PiLp.dist_apply_le (p := 2) z c i).trans_lt (mem_ball.1 hz.1))
  refine ⟨⟨hz.2, ?_⟩, h 1⟩
  have := (abs_lt.1 (h 0)).2
  linarith

end DefectTQFT.FRS

end
