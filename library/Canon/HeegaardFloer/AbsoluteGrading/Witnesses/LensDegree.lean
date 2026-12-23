/-
The absolute degrees of the generators of the lens spaces.
-/
import Canon.Lemmas.HeegaardFloer.GenusZeroPlusDegree
import Canon.Lemmas.HeegaardFloer.TorsionChernClass
import Canon.Models.FurtherTheory.LensDegree.LensGenerators

/-!
# The degrees of the generators of the lens spaces

The two-handle cobordism of the unknot with framing `-p` leads from the three-sphere to the lens
space `L(p, 1)`.  A triangle of index zero off the basepoint ends in each generator of the lens
space, and its number `(c₁² - 2 χ - 3 σ) / 4` is `(p - l²) / (4 p)`, so this is the degree of the
generator in the absolute grading.

## Main results

* `FloerAnalysis.LensDiagram.deg_sphereGenerator`: the generator of the three-sphere has degree zero
  when the bottom of `HF⁺(S³)` has.
* `FloerAnalysis.LensDiagram.deg_lensGenerator`: the degrees of the generators of `L(p, 1)`.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer Metric

noncomputable section

namespace FloerAnalysis.LensDiagram

open FramedUnknot Manifold3

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- Where the bottom of `HF⁺(S³)` is in degree zero, the generator of the diagram of genus one
belongs to every `Spin^c` structure and has degree zero. -/
theorem deg_sphereGenerator {deg : DegreeFamily} (h : HasSphereBottomZero deg)
    (s : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    sphereGenerator ∈ sphereDiagram.spinGenerators s ∧ deg sphereDiagram sphereGenerator = 0 := by
  obtain ⟨J, -, ⟨c, hc0, M, a, k, hl, hc, h0⟩, hlow⟩ :=
    AnalyticDiagramSanity.exists_of_holdsForGenericPath _
      (h sphereDiagram s one_pos (isAdmissibleFor_sphere .plus s))
  have key := exists_ne_zero_homologyDegree_iff sphereDiagram J (gradingIndeterminacy_sphere _)
    (fun x y => levelCount_sphere J x.1 y.1) ⟨M, hl.1⟩
  obtain ⟨x, hx, i, rfl⟩ := (key k).1 ⟨c, hc, hc0⟩
  obtain rfl := eq_sphereGenerator x
  obtain ⟨c', hc', hne⟩ := (key (M sphereGenerator)).2 ⟨_, hx, 0, by simp⟩
  have hle := hlow ⟨c', hne, M, a, _, hl, hc', rfl⟩
  refine ⟨hx, ?_⟩
  rw [hl.2 _ hx]
  push_cast at h0 hle
  linarith [(Nat.cast_nonneg i : (0 : ℚ) ≤ i)]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {p : ℕ}
  {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} {o : Manifold.Orientation (𝓡 3) M}

/-- **The degrees of the generators of the lens space** `L(p, 1)`, the quotient of the three-sphere
with its orientation: they are `(p - l²) / (4 p)` for the numbers `l = 2 k + (p mod 2)` between `-p`
and `p`. -/
theorem deg_lensGenerator {deg : DegreeFamily} (h₀ : HasSphereBottomZero deg)
    (hc : HasCobordismDegrees deg) (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) {k : ℤ}
    (h₁ : -(p + 1) ≤ 2 * k) (h₂ : 2 * k ≤ p) {s : Manifold.VectorFieldClass (𝓡 3) M}
    (hs : lensGenerator h hp ho k ∈ (lensDiagram h hp ho).spinGenerators s) :
    deg (lensDiagram h hp ho) (lensGenerator h hp ho k) =
      (p - (2 * k + p % 2 : ℤ) ^ 2) / (4 * p) := by
  have ht : ∀ s, HasTorsionChernClass (Manifold.sphereOrientation 3) s :=
    hasTorsionChernClass_of_isRationalHomologySphere _
      (isRationalHomologySphere isLensSpaceProjection_coordSphere one_pos)
  obtain ⟨hs₀, hd₀⟩ := deg_sphereGenerator h₀
    (Manifold.VectorFieldClass.mk _ isRelativeVectorField_quatFrame_single)
  have key := hc.1 sphereDiagram (lensDiagram h hp ho) _ s (Diffeomorph.refl 𝓘(ℝ, ℂ) AngleTorus ∞)
    rfl (curveC (-p)) 1 sphereGenerator (lensGenerator h hp ho k)
    (SymmetricProductSpace.mk fun _ => AngleTorus.proj ((π / 2 : ℝ) * Complex.I))
    (fun _ => lensPoint p k) (lensTriangle hp k) _ 0 (ht _)
    (hasTorsionChernClass_of_isRationalHomologySphere o (isRationalHomologySphere h hp) s) hs₀ hs
    one_pos (hasSameLowerHalf h hp ho) (fun _ _ => rfl) rfl ((isTwoHandleTriple_iff _ _).2 rfl)
    (isTopIntersectionPoint (-p)) (hasShiftedIndex_zero hp h₁ h₂) (hasTriangleShift_lens hp h₁ h₂)
  rw [hd₀, sub_zero] at key
  rw [key, triangleDegree, Int.cast_zero, sub_zero]

end FloerAnalysis.LensDiagram

end
