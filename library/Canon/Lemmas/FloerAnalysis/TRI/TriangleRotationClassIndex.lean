/-
The index of a rotated class of triangles.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationIndex
import Canon.Lemmas.HeegaardFloer.CurveFamily

/-!
# The index of rotated triangles

Rotating a Whitney triangle for `(a, b, c)` gives one for `(c, a, b)`.  The edges keep their turns;
the corner between `a` and `b` keeps its angle and the two others are read in the other order, so
their angles become the complementary ones and the index is unchanged.

## Main results

* `FloerAnalysis.isTriangleIndex_rotateClass`: the index of the rotated class.
* `FloerAnalysis.isTriangleMultiplicity_rotateClass`: its multiplicities.
-/

open Set Metric HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {x y v : SymmetricProductSpace S d}

/-- **A rotated triangle has the index of the triangle.** -/
theorem hasTriangleIndex_rotateTriangle {a b c : Fin d → Circle → S}
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hc : CurveFamily.IsCurveFamily c) (hac : CurveFamily.Crosses a c)
    (hbc : CurveFamily.Crosses b c)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    {μ : ℤ} (hμ : HasTriangleIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) (range ∘ c)
      x y v u μ) :
    HasTriangleIndex SymmetricProductSpace.mk (range ∘ c) (range ∘ a) (range ∘ b) v x y
      (rotateTriangle u) μ := by
  obtain ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, hA, hC, hB, hx, hy, hv, heq⟩ := hμ
  obtain ⟨⟨ϑ₁, h₁, e₁⟩, ⟨ϑ₂, h₂, e₂⟩, ⟨ϑ₃, h₃, e₃⟩⟩ :=
    exists_isBoundaryAngle_rotateTriangle hA hC hB
  have hyc : y ∈ torus (range ∘ c) := hu.2.1 ⟨-1, by simp⟩ rfl ▸
    hu.2.2.2.2.2 ⟨-1, by simp⟩ (by simp) (by simp) (by simp)
  have hvc : v ∈ torus (range ∘ c) := hu.2.2.1 ⟨Complex.I, by simp⟩ rfl ▸
    hu.2.2.2.2.2 ⟨Complex.I, by simp⟩ (by simp) (by simp) (by simp)
  refine ⟨_, ϑ₁, ϑ₃, ϑ₂, d * π - Θv, Θx, d * π - Θy, isTrivialization_rotateTriangle hΨ,
    h₁, h₂, h₃,
    Duality.exists_isCornerAngle_swap (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p')
      ha hc hac hvc hv, hx,
    Duality.exists_isCornerAngle_swap (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p')
      hb hc hbc hyc hy, ?_⟩
  rw [e₁, e₂, e₃]
  linarith

/-- **A rotated class has the index of the class.** -/
theorem isTriangleIndex_rotateClass {a b c : Fin d → Circle → S}
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hc : CurveFamily.IsCurveFamily c) (hac : CurveFamily.Crosses a c)
    (hbc : CurveFamily.Crosses b c)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v} {μ : ℤ}
    (h : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) :
    IsTriangleIndex (range ∘ c) (range ∘ a) (range ∘ b) (rotateClass ψ) μ := by
  obtain ⟨u, hu, rfl, hi⟩ := h
  exact ⟨rotateTriangle u, hu.rotate, rfl,
    hasTriangleIndex_rotateTriangle ha hb hc hac hbc hu hi⟩

/-- A rotated class has the multiplicities of the class. -/
theorem isTriangleMultiplicity_rotateClass {Tα Tβ Tγ : Set (SymmetricProductSpace S d)} {p : S}
    {ψ : TriangleClass Tα Tβ Tγ x y v} {n : ℤ} (h : IsTriangleMultiplicity p ψ n) :
    IsTriangleMultiplicity p (rotateClass ψ) n := by
  obtain ⟨u, hu, rfl, hi⟩ := h
  exact ⟨rotateTriangle u, hu.rotate, rfl, hasMultiplicity_rotateTriangle hi⟩

end FloerAnalysis

end
