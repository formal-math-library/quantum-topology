import Canon.Export.CGP.LoopsValue
import Canon.Export.CGP.TwistPower

/-!
# Cylinder twists away from surgery loops

Statement that twisting the strands of a ribbon graph along a cylinder that the surgery loops
miss multiplies the evaluation of the graph with the coloured loops by a power of the twist
scalar.
-/

open CategoryTheory MonoidalCategory QuantumGroup UnrolledSl2

namespace Export

/-- **Cylinder twists.** Let the closed graph `T` cross a twisting cylinder `ε` in parallel
strands with the sequence of ends `s`, such that a full twist of these strands acts as
multiplication by `θ ≠ 0`, and let `T'` be `T` with the `n`-fold twist of these strands in the
cylinder.  For a framed link `L` off `T` and off the cylinder, with components coloured by formal
combinations `Ω i` of weight modules, `T ∪ L` has a value exactly when `T' ∪ L` has one, which
holds when a strand in the cylinder has a projective colour, and the value of `T' ∪ L` is `θ ^ n`
times that of `T ∪ L`.

Catalogue: qt-thm-w-export-valuewithloops-cylindertwist
Convention: the twisting cylinder is an oriented embedded cube; being a twist axis with scalar `θ` is that the evaluation of the twist of its strands is `θ • 𝟙` with `θ ≠ 0`; the `n`-fold twist is `Export.twistPower`; values exist only with an edge of projective colour in each summand; `r ≥ 2`. -/
theorem valueWithLoops_cylinderTwist {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    (T T' : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary (WeightModuleB r)) ∅)
    (ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ) (s : List (WeightModuleB r × Bool))
    (A : FreeMonoidalCategory (WeightModuleB r × Bool))
    (hA : A = s.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit)
    {θ : ℂ} (hθ0 : θ ≠ 0)
    (hθ : RibbonDiagramB.eval (WeightModuleB.twist r) (RibbonDiagramB.twist A) =
      θ • 𝟙 (RibbonDiagramB.obj A))
    (n : ℤ)
    (hT : IsDrawnInSpaceCube ε
      ![RibbonDiagramB.id A, twistPower A n]
      ![T, T'])
    {m : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m)
    (hdisj : IsDisjointFrom T L)
    (haway : ∀ i t, ((L.toFun i t 0, L.toFun i t 1), L.toFun i t 2) ∉ ε '' Set.Icc 0 1)
    (Ω : Fin m → WeightModuleB r →₀ ℂ) :
    ((∃ e ∈ s, Projective e.1) → ∃ x, IsValueWithLoops r T L Ω x) ∧
      ((∃ x, IsValueWithLoops r T L Ω x) ↔ ∃ x', IsValueWithLoops r T' L Ω x') ∧
      ∀ x x' : ℂ, IsValueWithLoops r T L Ω x → IsValueWithLoops r T' L Ω x' →
        x' = θ ^ n * x := sorry

end Export
