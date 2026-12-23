/-
The degrees of the generators of the diagrams of genus one of the lens spaces.
-/
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.LensDiagrams
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.ReversedLens
import Canon.Lemmas.HeegaardFloer.GenusZeroPlusDegree
import Canon.Lemmas.HeegaardFloer.TorsionChernClass
import Canon.Models.FurtherTheory.LensDegree.LensGenerators

/-!
# The degrees of the generators of the lens spaces

An absolute grading puts the generator of the standard diagram of the three-sphere in degree zero,
and the triangles of the surgeries on the unknot carry this to the generators of the lens spaces:
for `L(p, 1)` they have the degrees `(p - l²) / (4 p)` and for `L(p, -1)` the opposite ones, where
`l` runs through the integers of the parity of `p` with `|l| ≤ p`.

## Main results

* `FloerAnalysis.LensDegrees.degree_sphereGenerator`: the generator of the three-sphere.
* `FloerAnalysis.LensDegrees.degree_lensDiagram`: the generators of `L(p, 1)`.
* `FloerAnalysis.LensDegrees.degree_reversedDiagram`: the generators of `L(p, -1)`.
-/

open scoped Manifold ContDiff Real
open Set Metric HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.LensDegrees

open FramedUnknot LensDiagram FurtherNotions

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-! ### The generators -/

/-- The common points of the circles `y = 0` and `y = m x + π / 2`. -/
theorem exists_eq_single {m : ℤ} (hm : m ≠ 0) {x : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ torus (range ∘ curveA) ∩ torus (range ∘ curveC m)) :
    ∃ n : ℤ, x = SineBigon.single (AngleTorus.proj (-(height n / m) : ℝ)) := by
  obtain ⟨⟨q, hq, rfl⟩, hq'⟩ := hx
  have e : q = fun _ => q 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [e] at hq' ⊢
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (q 0).1
  have hq0 : q 0 = AngleTorus.proj (θ : ℝ) :=
    Prod.ext (by simp [AngleTorus.proj, AngleTorus.mk, ← hθ])
      ((TorusCircles.mem_range_meridianCurve.1 (hq 0)).trans
        (by simp [AngleTorus.proj, AngleTorus.mk]))
  have hC := SineBigon.single_mem_torus_iff.1 hq'
  rw [hq0] at hC ⊢
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (proj_mem_curveC.1 hC)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  refine ⟨n, congrArg (fun r : ℝ => SineBigon.single (AngleTorus.proj r)) ?_⟩
  simp only [Complex.ofReal_im, Complex.ofReal_re, zero_sub] at hn
  rw [height]
  field_simp
  linarith

/-- Every class modulo `p` has a member with `|2 k + (p mod 2)| ≤ p`. -/
theorem exists_mem_window {p : ℕ} (hp : 0 < p) {α : Type*} {f : ℤ → α}
    (hf : ∀ k, f (k + p) = f k) (n : ℤ) : ∃ k : ℤ, -(p + 1) ≤ 2 * k ∧
    2 * k ≤ p ∧ f n = f k := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (p + 1) / 2 := ⟨_, rfl⟩
  refine ⟨(n + c) % p - c, ?_, ?_, ?_⟩
  · have := Int.emod_nonneg (n + c) hp'.ne'
    omega
  · have := Int.emod_lt_of_pos (n + c) hp'
    omega
  · have h := Function.Periodic.int_mul (f := f) (c := (p : ℤ)) hf ((n + c) / p) ((n + c) % p - c)
    rw [← h]
    congr 1
    have := Int.emod_add_mul_ediv (n + c) p
    push_cast
    linarith

/-! ### The degrees -/

variable {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)

include hdeg in
/-- An absolute grading puts the generator of the three-sphere in degree zero and in every
structure. -/
theorem degree_sphereGenerator
    (t : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    sphereGenerator ∈ sphereDiagram.spinGenerators t ∧ deg sphereDiagram sphereGenerator = 0 := by
  obtain ⟨J, -, ⟨g, hg, M, a, k, hl, hmem, hq⟩, hlow⟩ :=
    AnalyticDiagramSanity.exists_of_holdsForGenericPath _
      (hdeg.sphere sphereDiagram t one_pos (isAdmissibleFor_sphere .plus t))
  have key := exists_ne_zero_homologyDegree_iff sphereDiagram J (gradingIndeterminacy_sphere _)
    (fun x y n => levelCount_sphere J x.1 y.1 n) ⟨M, hl.1⟩
  obtain ⟨x, hx, i, rfl⟩ := (key k).1 ⟨g, hmem, hg⟩
  obtain rfl := eq_sphereGenerator x
  refine ⟨hx, ?_⟩
  obtain ⟨g', hg', hne⟩ := (key (M sphereGenerator)).2 ⟨_, hx, 0, by simp⟩
  have h₀ := hlow ⟨g', hne, M, a, _, hl, hg', rfl⟩
  have hi : (0 : ℚ) ≤ i := Nat.cast_nonneg i
  rw [hl.2 _ hx]
  push_cast at hq
  linarith

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {p : ℕ}
  {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} {o : Manifold.Orientation (𝓡 3) M}
  {t : Manifold.VectorFieldClass (𝓡 3) M}

include hdeg in
/-- An absolute grading puts the generators of `L(p, 1)` in the degrees `(p - l²) / (4 p)`. -/
theorem degree_lensGenerator (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) {k : ℤ}
    (h₁ : -(p + 1) ≤ 2 * k) (h₂ : 2 * k ≤ p)
    (hk : lensGenerator h hp ho k ∈ (lensDiagram h hp ho).spinGenerators t) :
    deg (lensDiagram h hp ho) (lensGenerator h hp ho k) =
      (p - (2 * k + p % 2 : ℤ) ^ 2) / (4 * p) := by
  let s : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    .mk _ isRelativeVectorField_quatFrame_single
  have hS := degree_sphereGenerator hdeg s
  have := hdeg.cobordisms.1 sphereDiagram (lensDiagram h hp ho) s t
    (Diffeomorph.refl 𝓘(ℝ, ℂ) AngleTorus ∞) rfl (curveC (-p)) 1 sphereGenerator
    (lensGenerator h hp ho k) _ (fun _ => lensPoint p k) (lensTriangle hp k) _ 0
    (hasTorsionChernClass_of_isRationalHomologySphere _
      RationalHomologySphereSanity.isRationalHomologySphere_sphere.1 _)
    (hasTorsionChernClass_of_isRationalHomologySphere _ (isRationalHomologySphere h hp) _)
    hS.1 hk one_pos (hasSameLowerHalf h hp ho) (fun _ _ => rfl) rfl
    ((isTwoHandleTriple_iff _ _).2 rfl) (isTopIntersectionPoint _) (hasShiftedIndex_zero hp h₁ h₂)
    (hasTriangleShift_lens hp h₁ h₂)
  rw [hS.2, sub_zero] at this
  rw [this, triangleDegree, Int.cast_zero, sub_zero]

include hdeg in
/-- An absolute grading puts the generators of `L(p, -1)` in the opposite degrees. -/
theorem degree_reversedGenerator (h : IsLensSpaceProjection (𝓡 3) p (-1) f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) {k : ℤ}
    (h₁ : -(p + 1) ≤ 2 * k) (h₂ : 2 * k ≤ p)
    (hk : ReversedLens.generator h hp ho k ∈ (ReversedLens.diagram h hp ho).spinGenerators t) :
    deg (ReversedLens.diagram h hp ho) (ReversedLens.generator h hp ho k) =
      -((p - (2 * k + p % 2 : ℤ) ^ 2) / (4 * p)) := by
  let s : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    .mk _ isRelativeVectorField_quatFrame_single
  have hS := degree_sphereGenerator hdeg s
  have := hdeg.cobordisms.1 sphereDiagram (ReversedLens.diagram h hp ho) s t
    (Diffeomorph.refl 𝓘(ℝ, ℂ) AngleTorus ∞) rfl (curveC p) 1 sphereGenerator
    (ReversedLens.generator h hp ho k) _ (fun _ => ReversedLens.corner p k)
    (ReversedLens.triangle hp k) _ _
    (hasTorsionChernClass_of_isRationalHomologySphere _
      RationalHomologySphereSanity.isRationalHomologySphere_sphere.1 _)
    (hasTorsionChernClass_of_isRationalHomologySphere _
      (ReversedLens.isRationalHomologySphere h hp) _)
    hS.1 hk one_pos (ReversedLens.hasSameLowerHalf h hp ho) (fun _ _ => rfl) rfl
    ((isTwoHandleTriple_iff _ _).2 rfl) (isTopIntersectionPoint _)
    (ReversedLens.hasShiftedIndex_triangle hp h₁ h₂)
    ((ReversedLens.hasTriangleShift_triangle_iff hp h₁ h₂ _).2 rfl)
  have hp' : (p : ℚ) ≠ 0 := by positivity
  rw [hS.2, sub_zero] at this
  rw [this, triangleDegree]
  push_cast
  field_simp
  ring

/-! ### The diagrams -/

omit [CompactSpace M] in
/-- Every generator of `L(p, 1)` is the end of a first triangle. -/
theorem exists_eq_lensGenerator (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm))
    (x : (lensDiagram h hp ho).Generator) :
    ∃ k : ℤ, -(p + 1) ≤ 2 * k ∧ 2 * k ≤ p ∧ x = lensGenerator h hp ho k := by
  obtain ⟨n, hn⟩ := exists_eq_single (m := -p) (by omega) x.2
  obtain ⟨k, h₁, h₂, hk⟩ := exists_mem_window hp (lensPoint_add hp) n
  refine ⟨k, h₁, h₂, Subtype.ext (hn.trans ?_)⟩
  refine congrArg SineBigon.single (Eq.trans ?_ hk)
  rw [lensPoint]
  congr 2
  push_cast
  rw [div_neg, neg_neg]

omit [CompactSpace M] in
/-- Every generator of `L(p, -1)` is the end of a first triangle. -/
theorem exists_eq_reversedGenerator (h : IsLensSpaceProjection (𝓡 3) p (-1) f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm))
    (x : (ReversedLens.diagram h hp ho).Generator) :
    ∃ k : ℤ, -(p + 1) ≤ 2 * k ∧ 2 * k ≤ p ∧ x = ReversedLens.generator h hp ho k := by
  obtain ⟨n, hn⟩ := exists_eq_single (m := p) (by omega) x.2
  obtain ⟨k, h₁, h₂, hk⟩ := exists_mem_window hp (ReversedLens.corner_add hp) n
  exact ⟨k, h₁, h₂, Subtype.ext (hn.trans (congrArg SineBigon.single hk))⟩

/-- The diagram of the three-sphere is one to read a correction term from. -/
theorem isCorrectionTermDiagram_sphere
    (t : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsCorrectionTermDiagram sphereDiagram t ∧ CorrectionTermSanity.CountsNothing sphereDiagram :=
  ⟨⟨one_pos, isAdmissibleFor_sphere _ t⟩, gradingIndeterminacy_sphere, fun x y φ h =>
    one_ne_zero (eq_zero_of_isMaslovIndex x.2 y.2 φ h)⟩

omit [CompactSpace M] in
/-- The diagram of `L(p, 1)` is that of the circles `y = 0` and `y = -p x + π / 2`. -/
theorem isLineDiagram_lens (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) :
    LensDomains.IsLineDiagram (-p) (lensDiagram h hp ho) :=
  ⟨_, _, _, _, _, _, _, rfl⟩

omit [CompactSpace M] in
/-- The diagram of `L(p, -1)` is that of the circles `y = 0` and `y = p x + π / 2`. -/
theorem isLineDiagram_reversed (h : IsLensSpaceProjection (𝓡 3) p (-1) f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) :
    LensDomains.IsLineDiagram p (ReversedLens.diagram h hp ho) :=
  ⟨_, _, _, _, _, _, _, rfl⟩

/-- The diagram of `L(p, 1)` is one to read a correction term from. -/
theorem isCorrectionTermDiagram_lens (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) :
    IsCorrectionTermDiagram (lensDiagram h hp ho) t ∧
      CorrectionTermSanity.CountsNothing (lensDiagram h hp ho) :=
  have hD := isLineDiagram_lens h hp ho
  ⟨⟨one_pos, hD.isAdmissibleFor (by omega) _ t⟩, hD.countsNothing (by omega)⟩

/-- So is the diagram of `L(p, -1)`. -/
theorem isCorrectionTermDiagram_reversed (h : IsLensSpaceProjection (𝓡 3) p (-1) f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) :
    IsCorrectionTermDiagram (ReversedLens.diagram h hp ho) t ∧
      CorrectionTermSanity.CountsNothing (ReversedLens.diagram h hp ho) :=
  have hD := isLineDiagram_reversed h hp ho
  ⟨⟨one_pos, hD.isAdmissibleFor (by omega) _ t⟩, hD.countsNothing (by omega)⟩

end FloerAnalysis.LensDegrees

end
