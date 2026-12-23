/-
Proof of the surgery exact triangle in Heegaard Floer homology.
-/
import Canon.HeegaardFloer.SurgeryTriangle.Statements
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.TriangleOfInputs

/-!
# The surgery exact triangle, proved

For a framed knot in a closed oriented three-manifold the surgeries with the framings `λ` and
`λ + μ` and the manifold itself have total Floer groups that form exact triangles in `ĤF` and,
linearly over `F₂[U]`, in `HF⁺`.

## Main results

* `HeegaardFloer.exists_surgery_exact_triangle_proved`
-/

open scoped Manifold ContDiff Polynomial

namespace HeegaardFloer

-- The statement's imports know no field structure on `ZMod 2`; elaborate to the same term.
attribute [local instance 2000] CommSemiring.toSemiring CommRing.toCommSemiring CommRing.toRing
  ZMod.commRing
attribute [local instance 2100] Polynomial.ring Polynomial.semiring

/-- **The surgery exact triangle**, in `ĤF` and in `HF⁺` over the field with two elements.

Route: Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and
applications*, Theorem 9.12, by triangle maps of a quadruple diagram adapted to the knot
(`FloerAnalysis.Surgery.exists_triangleDiagrams`), which winding makes admissible
(`FloerAnalysis.Surgery.TriangleFrame.coarse_eq_zero`). The total groups are invariant under the
moves (`FloerAnalysis.FlavourLevels.plusStepInputs`); the composites of two maps are null homotopic
by the ends of rectangles at each truncation (`FloerAnalysis.Surgery.Plus.exists_rectangleEnds`), as
the top classes are cycles with product zero (`FloerAnalysis.Surgery.Plus.hasPlusTops`). The small
triangles are the leading parts of the maps (`FloerAnalysis.Surgery.hasTriangleModels_of_fredholm`),
so the lemma of Braam and Donaldson corrects the first map to an inclusion onto the kernel of the
second (`FloerAnalysis.Surgery.exists_shortExact_of_ordered`); hence the map into the cone of the
second is bijective on hat homology and on that of `HF⁺`
(`FloerAnalysis.Surgery.Plus.OrderedData.exists_exact_triangle`). Departures: the source filters the
plus complexes by area, for an area form in which periodic domains have area zero, here the hat
generators are ordered by multiplicities at finitely many points; the source counts the triangles
between the top classes by gluing along a stretched neck, here an auxiliary family of curves and the
ends of rectangles show that their product vanishes
(`FloerAnalysis.Surgery.TriangleFrame.IsSmall.triangleLevelCount_tops_eq_zero`); the homotopies on
`HF⁺` are a limit of those of the truncations; and the triangles are not sorted by the spin^c
structures of the cobordism, as the groups are sums over all spin^c structures. -/
theorem exists_surgery_exact_triangle_proved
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
  FloerAnalysis.Surgery.Plus.surgery_exact_triangle h₀ h₁

end HeegaardFloer
