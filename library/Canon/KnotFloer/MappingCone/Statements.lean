/-
The surgery formulas of Ozsváth and Szabó in knot Floer homology: statements.
-/
import Canon.DehnSurgery.Knot
import Canon.KnotFloer.MappingConeHomology
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Int.GCD

/-!
# The mapping cone formulas for surgeries on a knot

Let `K` be a knot in the three-sphere.  A Heegaard diagram of the sphere with two basepoints of
`K` and a generic path of almost complex structures give the complex `CFK^∞(K)`, out of which the
complexes `A⁺ₛ`, `B⁺`, the maps `vₛ`, `hₛ` and the mapping cones of `KnotFloer.MappingCone` are
built.  The homology of the cones computes `HF⁺` of the surgeries on `K`, structure by structure.

## Main statements

* `KnotFloer.exists_bijective_integerSurgery`: the formula for a non-zero integer coefficient.
* `KnotFloer.exists_bijective_rationalSurgery_forall_flip`: the formula for a coefficient `p / q`.
-/

open scoped Manifold ContDiff DirectSum Polynomial

open Metric (sphere)

namespace KnotFloer

open HeegaardFloer

/-- **The integer surgery formula of Ozsváth and Szabó.**  Let `K` be a knot in the three-sphere,
`n` a non-zero integer and `(Y, o)` the surgery `S³_n(K)`.  The sphere has doubly pointed diagrams
of `K` of positive genus.  There is a bijection `i ↦ t i` from `ℤ/n` onto the `Spin^c` structures
of `Y` such that, for every such diagram and a generic path, a flip equivalence
`C{j ≥ 0} → C{i ≥ 0}` exists and, with any of them in the maps `h`: for every `i` the homology of
the cone `X⁺_i(n)` of the summands `A⁺ₛ`, `B⁺ₛ` with `s ≡ i` is `HF⁺(Y, t i)` as a relatively
graded module over `F₂[U]`, and the homology of the whole cone `X⁺(n)` is `HF⁺(Y)` as a module
over `F₂[U]`.

Catalogue: qt-thm-w-integer-surgery-mapping-cone-formula-ozsvathszab
Convention: any graded equivariant homotopy equivalence serves as flip, the one from Heegaard moves among them; coefficients in F₂; Spin^c structures are Turaev's Euler structures, classes of nowhere zero fields; `X⁺_i(n)` is the cone of labels `k` standing for `s = i + n k`.
First proved or stated (we believe): Ozsváth, Szabó (2004), Knot Floer homology and integer surgeries. -/
theorem exists_bijective_integerSurgery
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (hT : T.IsZeroFramed) (n : ℤ) (hn : n ≠ 0)
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y)
    (hY : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n)
      (fun _ => 1) o) :
    (∃ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface),
      0 < D₀.genus ∧ IsSecondBasepoint K D₀ z₀) ∧
    ∃ t : ZMod n.natAbs → SmoothEulerStructure (𝓡 3) Y, Function.Bijective t ∧
      ∀ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface), 0 < D₀.genus →
        IsSecondBasepoint K D₀ z₀ → HoldsForKnotComplex K D₀ z₀ fun C =>
          (∃ e, IsFlipEquivalence C e) ∧ ∀ e, ∀ he : IsFlipEquivalence C e,
            IsTotalPlusHomology o (coneHomology C ⟨e, he⟩ id n) ∧
            ∀ i : ℤ, IsSpinPlusHomology o (t (i : ZMod n.natAbs))
              (coneHomologyDegree C ⟨e, he⟩ (fun k => i + n * k) 1) :=
  sorry

/-- **The rational surgery formula of Ozsváth and Szabó.**  Let `K` be a knot in the three-sphere,
`p`, `q` coprime integers with `p ≠ 0` and `q ≥ 1`, and `(Y, o)` the surgery `S³_{p/q}(K)`.  The
sphere has doubly pointed diagrams of `K` of positive genus.  There is a bijection `i ↦ t i` from
`{0, …, |p| - 1}` onto the `Spin^c` structures of `Y` such that, for every such diagram and a
generic path, a flip equivalence exists and, with any of them in the maps `h`:
for every `i` the homology of the cone `X⁺_{i,p/q}`, with the copies `(k, A⁺_{⌊(i + p k)/q⌋})`, is
`HF⁺(Y, t i)` as a relatively graded module over `F₂[U]`, and `HF⁺(Y)` is the direct sum over `i`
of these homologies.

Catalogue: qt-thm-w-ozsvathszabo-rational-surgery-mapping-cone-formu
Convention: any graded equivariant homotopy equivalence serves as flip, the one from Heegaard moves among them; coefficients in F₂; Spin^c structures are Turaev's Euler structures, classes of nowhere zero fields; integer division rounds down as the divisor is positive.
First proved or stated (we believe): Ozsváth, Szabó (2005), Knot Floer homology and rational surgeries. -/
theorem exists_bijective_rationalSurgery_forall_flip
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (hT : T.IsZeroFramed) (p q : ℤ) (hp : p ≠ 0) (hq : 1 ≤ q) (hpq : Int.gcd p q = 1)
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y)
    (hY : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) o) :
    (∃ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface),
      0 < D₀.genus ∧ IsSecondBasepoint K D₀ z₀) ∧
    ∃ t : Fin p.natAbs → SmoothEulerStructure (𝓡 3) Y, Function.Bijective t ∧
      ∀ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface), 0 < D₀.genus →
        IsSecondBasepoint K D₀ z₀ → HoldsForKnotComplex K D₀ z₀ fun C =>
          (∃ e, IsFlipEquivalence C e) ∧ ∀ e, ∀ he : IsFlipEquivalence C e,
            IsTotalPlusHomology o (ModuleCat.of (ZMod 2)[X]
              (⨁ i : Fin p.natAbs, coneHomology C ⟨e, he⟩ (fun k => ((i : ℤ) + p * k) / q) 1)) ∧
            ∀ i : Fin p.natAbs, IsSpinPlusHomology o (t i)
              (coneHomologyDegree C ⟨e, he⟩ (fun k => ((i : ℤ) + p * k) / q) 1) :=
  sorry

end KnotFloer
