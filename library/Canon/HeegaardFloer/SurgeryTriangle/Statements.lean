/-
The surgery exact triangle in Heegaard Floer homology: statement.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Manifold3.OrientedSurgery
import Mathlib.Algebra.Exact.Basic

/-!
# The surgery exact triangle

Let `K` be a knot in a closed oriented three-manifold `Y` with a positively oriented tubular
neighbourhood `T`.  The parallel of `T` is a framing `λ` and `μ` is the meridian, oriented to link
`K` positively.  The manifolds `Y_λ` and `Y_{λ+μ}` are the surgeries along `T` with coefficients
`0/1` and `1/1`.  The Floer groups are the total groups over the field with two elements.

## Main statement

* `HeegaardFloer.exists_surgery_exact_triangle`: the exact triangles in `ĤF` and in `HF⁺`.
-/

open scoped Manifold ContDiff Polynomial

namespace HeegaardFloer

/-- **The surgery exact triangle.**  Let `Y` be a closed connected oriented three-manifold, `K` a
knot in `Y`, `T` a tubular neighbourhood of `K`, and `M₀`, `M₁` oriented
manifolds obtained from `Y` by surgery along `T` with the coefficients `0/1` and `1/1`, so that
they are `Y_λ` and `Y_{λ+μ}` for the parallel `λ` and the meridian `μ` of `T`.  Both are
connected.  The three manifolds have total Floer groups `ĤF` and `HF⁺` over the field with two elements.  For any such
groups there are linear maps `ĤF(Y) → ĤF(M₀) → ĤF(M₁) → ĤF(Y)` exact at each of the three groups,
and maps `HF⁺(Y) → HF⁺(M₀) → HF⁺(M₁) → HF⁺(Y)` linear over `F₂[U]` exact at each of them.

Catalogue: qt-thm-w-surgery-exact-triangle-in-heegaard-floer-homolog
Convention: a framing curve is the parallel of a tubular neighbourhood with its parametrisation; a long exact sequence that repeats with period three is an exact triangle.
First proved or stated (we believe): Ozsváth–Szabó (2001), Holomorphic disks and three-manifold invariants: properties and applications. -/
theorem exists_surgery_exact_triangle
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (oY : Manifold.Orientation (𝓡 3) Y) (K : Knot.Link (𝓡 3) Y 1) (T : Knot.Tube K)
    (M₀ : Type) [TopologicalSpace M₀] [T2Space M₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
    (o₀ : Manifold.Orientation (𝓡 3) M₀)
    (h₀ : Manifold3.IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) o₀)
    (M₁ : Type) [TopologicalSpace M₁] [T2Space M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
    (o₁ : Manifold.Orientation (𝓡 3) M₁)
    (h₁ : Manifold3.IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => 1) o₁) :
    ConnectedSpace M₀ ∧ ConnectedSpace M₁ ∧
    ((∃ A : ModuleCat.{0} (ZMod 2), IsTotalHatHomology oY A) ∧
      (∃ B : ModuleCat.{0} (ZMod 2), IsTotalHatHomology o₀ B) ∧
      ∃ C : ModuleCat.{0} (ZMod 2), IsTotalHatHomology o₁ C) ∧
    ((∃ A : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology oY A) ∧
      (∃ B : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology o₀ B) ∧
      ∃ C : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology o₁ C) ∧
    (∀ A B C : ModuleCat.{0} (ZMod 2), IsTotalHatHomology oY A → IsTotalHatHomology o₀ B →
      IsTotalHatHomology o₁ C →
      ∃ (f : A →ₗ[ZMod 2] B) (g : B →ₗ[ZMod 2] C) (h : C →ₗ[ZMod 2] A),
        Function.Exact f g ∧ Function.Exact g h ∧ Function.Exact h f) ∧
    ∀ A B C : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology oY A → IsTotalPlusHomology o₀ B →
      IsTotalPlusHomology o₁ C →
      ∃ (f : A →ₗ[(ZMod 2)[X]] B) (g : B →ₗ[(ZMod 2)[X]] C) (h : C →ₗ[(ZMod 2)[X]] A),
        Function.Exact f g ∧ Function.Exact g h ∧ Function.Exact h f :=
  sorry

end HeegaardFloer
