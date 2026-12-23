/-
Diagrams with turned ends and new parameters on their coupons.
-/
import Canon.Bridge.Proofs.CGP.Graph.SquaresReplaced
import Canon.Lemmas.FieldTheoryResults.Orbifold.Book.RegionValue.Turned

/-!
# Diagrams with turned ends and new squares

A diagram carried by a map of space may get other parameters on its coupons.

## Main results

* `FieldTheoryResults.Orbifold.exists_diagram_turned_squares`: the carried diagram, with any upward
  parametrisations of its coupons.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped ContDiff

universe v u

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C} {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **The carried diagram with new parameters on its coupons.**  The parameters are smooth upward
parametrisations of the carried coupons. -/
theorem exists_diagram_turned_squares (D : Diagram A B) (hΘ : ContDiff ℝ ∞ Θ)
    (hinj : InjOn Θ D.support)
    (hcube : ∀ q ∈ D.support, q ∈ openCube → Θ q ∈ openCube)
    (hdet : ∀ p ∈ D.support, 0 < det3 (fderiv ℝ Θ p (1, 0, 0)) (fderiv ℝ Θ p (0, 1, 0))
      (fderiv ℝ Θ p (0, 0, 1)))
    {κ : Fin D.graph.coupons → ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ∀ c, ContDiff ℝ ∞ (κ c))
    (hκd : ∀ c, ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ (κ c) q))
    (hup : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (κ c) q (0, 1)).2.2)
    (hsame : ∀ c, IsSameCoupon (fun q => Θ (D.plaque c q)) (fun q => κ c q))
    (hend : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∃ top', ∃ b ∈ (if top' then B' else A').pts, TurnsEnd Θ top top' a b)
    (hcover : ∀ top', ∀ b ∈ (if top' then B' else A').pts,
      ∃ top, ∃ a ∈ (if top then B else A).pts,
        Θ (a.1.1, a.1.2, level top) = (b.1.1, b.1.2, level top')) :
    ∃ E : Diagram A' B', E.figure = ((D.figure.map Θ).1,
      range fun c => (unitSquare.domRestrict (κ c), Arrow.mk (D.colouring.coupon c))) := by
  refine exists_diagram_turned_of_legs D hΘ hinj hcube hdet hκ hκd hup hsame (fun c top => ?_) hend
    hcover
  obtain ⟨xs, h1, h2, h3⟩ := exists_carriedLegs D hΘ hdet c top
  refine exists_legs_reparam (K := fun q => Θ (D.plaque c q)) (hΘ.comp (D.plaque_contDiff c)) (hκ c)
    (fun q hq q' hq' h => ?_) (fun q hq x y hxy => ?_) (hκd c) (hsame c)
    (γ := fun b : Fin D.graph.ribbons × Bool => fun s => Θ (D.strand b.1 s))
    (ν := fun b s => fderiv ℝ Θ (D.strand b.1 s) (D.framing b.1 s)) (e := fun b => b.2) h1 h2 h3
  · exact (D.plaque_injective c c q q' hq hq'
      (hinj (D.plaque_mem_support c hq) (D.plaque_mem_support c hq') h)).2
  · have hΘd := hΘ.differentiable (by simp) (D.plaque c q)
    have hPd := (D.plaque_contDiff c).differentiable (by simp) q
    rw [fderiv_comp_space hΘd hPd, fderiv_comp_space hΘd hPd] at hxy
    exact D.plaque_immersion c q hq
      (injective_of_det3_pos _ (hdet _ (D.plaque_mem_support c hq)) hxy)

end FieldTheoryResults.Orbifold
