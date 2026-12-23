/-
The middle face of a finger as a composite with the half-interval as first factor.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.FingerArc
import Canon.Lemmas.HigherFusion.GappedBoundary.FingerStripOfGraph

/-!
# The middle face of a finger in a surface

The face of a pushed product over a band below the top of a bump and a short interval of `t₂` is,
up to paths, the long edge of a cell of two steps in the direction `0` whose first edge is the
half-interval.

## Main results

* `HigherFusion.Push.exists_composite_strip`
-/

open CategoryTheory Simplicial Opposite Filter Topology Set HigherCat
open HigherCat.NUpleSimplicialSpace HigherBord CobordismProgram

noncomputable section

namespace HigherFusion.Push

open scoped ContDiff

variable {r : ℕ} {K : Fin 2 → ℕ} {P : Push 2 r}
  {σ : StrSimplex (EuclideanSpace ℝ (Fin 2))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) r 2 2 K 0}
  {c κ δ : ℝ} {z : Fin 2 → ℝ} {γ : (Fin 2 → ℝ) → (Fin r → ℝ) × (Fin 2 → ℝ)}

/-- **The middle face of a finger in a surface is a composite with the half-interval as first
factor.** -/
theorem exists_composite_strip (hκ : 0 < κ) (hγ : ContDiff ℝ ∞ γ)
    (hback : ∀ y, atVertex y ∈ σ.M →
      (∀ i : Fin 2, 1 ≤ (i : ℕ) → |(y.2 + P.shift y) i - z i| < δ) → 0 < P.height y →
        γ (y.2 + P.shift y) = y ∧ sideSq 1 z (y.2 + P.shift y) < κ)
    (hfwd : ∀ u, sideSq 1 z u < κ → (∀ i : Fin 2, 1 ≤ (i : ℕ) → |u i - z i| < δ) →
      atVertex (γ u) ∈ σ.M ∧ (γ u).2 + P.shift (γ u) = u ∧
        (P.height =ᶠ[𝓝 (γ u)] fun y => κ - sideSq 1 z (y.2 + P.shift y)) ∧
        (∀ e, fderiv ℝ γ u e ∈ verticalSpace σ.M (atVertex (γ u)) ∧
          (fderiv ℝ γ u e).2 + fderiv ℝ P.shift (γ u) (fderiv ℝ γ u e) = e) ∧
        ∀ v ∈ verticalSpace σ.M (atVertex (γ u)),
          fderiv ℝ γ u (v.2 + fderiv ℝ P.shift (γ u) v) = v)
    {outer : IntSimplex 1 0} {J₁ J₂ : IntSimplex 0 0}
    (hJ₁ : ∀ a ∈ Icc (J₁.a 0 (ExtSimplex.vertex 0)) (J₁.b 0 (ExtSimplex.vertex 0)),
      |a - (c - 5 / 8 * κ)| ≤ κ / 16)
    (hJ₂ : ∀ v ∈ Icc (J₂.a 0 (ExtSimplex.vertex 0)) (J₂.b 0 (ExtSimplex.vertex 0)),
      |v - z 1| < δ)
    (hbetween : ∀ y, atVertex y ∈ σ.M → outer.b 0 (ExtSimplex.vertex 0) < (y.2 + P.shift y) 0 ∧
      (y.2 + P.shift y) 0 < outer.a 1 (ExtSimplex.vertex 0))
    {T : Set ℝ} (h : P.IsCell 1 c σ T (Snake.ints (K := arrowIndex 2) outer J₁ J₂)
      (Snake.ints (K := arrowIndex 2) outer J₁ J₂))
    (hw : ∀ s, ExtSimplex.stepTime (fun _ : Fin 1 => (1 : ℝ)) s ∈ T) :
    ∃ d : (((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋2⦌).Obj,
      SSet.π₀.mk (objMap (((freeBoundaryBord 2).obj (1 : ℕ)).curry.δ 1) d) =
          SSet.π₀.mk (X := (((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).core)
            (cell h (fun _ : Fin 1 => (1 : ℝ)) hw) ∧
        SSet.π₀.mk (objMap (((freeBoundaryBord 2).obj (1 : ℕ)).curry.δ 2) d) =
          SSet.π₀.mk (X := (((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).core)
            (halfInterval 2) := by
  obtain ⟨d, h₁, h₂⟩ := FingerArc.exists_composite_arc (κ := 3 / 2 * κ) (J₂ := J₂)
    (by linarith : 0 < 3 / 2 * κ) (J₁ := J₁) (m := c - 5 / 8 * κ)
    fun a ha => (hJ₁ a ha).trans (by linarith)
  exact ⟨d, (congrArg _ h₁).trans
    (π₀_mk_cell_strip hκ hγ hback hfwd hJ₁ hJ₂ hbetween h hw).symm, h₂⟩

end HigherFusion.Push

end
