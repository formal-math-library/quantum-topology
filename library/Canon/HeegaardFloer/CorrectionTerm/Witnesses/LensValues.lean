/-
The correction terms of the lens spaces L(p, 1).
-/
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.IntegralReading
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.LensConjugation
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.LensReversal
import Canon.Lemmas.FloerTheory.CorrectionTermTests.SphereOrientation
import Canon.Lemmas.StatementNotions.LensInvolution.ConjugateClass
import Canon.Manifold3.OrientedLensSpace.Sanity
import Canon.Models.FurtherNotions.LensField.CompatibleField

/-!
# The correction terms of the lens spaces `L(p, 1)`

On the diagram of genus one nothing is counted and a structure has at most one generator, so the
correction term is the degree of that generator.

## Main results

* `FloerAnalysis.LensValues.exists_eq`: the correction terms are among `(p - l²) / (4 p)`.
* `FloerAnalysis.LensValues.exists_isCorrectionTerm`: each of these numbers is one.
* `FloerAnalysis.LensValues.eq_neg`: the reversed lens space has the opposite ones.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.LensValues

open FramedUnknot LensDiagram FurtherNotions LensDegrees CorrectionTermSanity

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {p : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {t : Manifold.VectorFieldClass (𝓡 3) M} {d d' : ℚ}

omit [T2Space M] [CompactSpace M] in
/-- The projection behind a lens space. -/
theorem exists_projection (h : IsOrientedLensSpace p 1 o) : 0 < p ∧
    ∃ f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M, IsLensSpaceProjection (𝓡 3) p 1 f ∧
      (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm) := by
  obtain ⟨hp, f, h, ho⟩ := h
  rw [IsOrientedLensSpace.Sanity.complexCoordinates_eq_coordSphere] at h
  refine ⟨hp, f ∘ coordSphere, h, ?_⟩
  rwa [Function.comp_assoc, show ⇑coordSphere ∘ ⇑coordSphere.symm = id from
    funext coordSphere.toEquiv.apply_symm_apply]

/-- A correction term over either coefficients. -/
def IsTerm (o : Manifold.Orientation (𝓡 3) M) (t : Manifold.VectorFieldClass (𝓡 3) M) (d : ℚ) :
    Prop :=
  IsCorrectionTerm o t d ∨ IsCorrectionTermModTwo o t d

/-- It is the least degree of a generator where nothing is counted. -/
theorem isLeast_of_isTerm (h : IsTerm o t d) {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    {D : AnalyticDiagram o} (hD : IsCorrectionTermDiagram D t) (h0 : CountsNothing D) :
    IsLeast (deg D '' D.spinGenerators t) d :=
  h.elim (isLeast_of_isCorrectionTerm · hdeg hD h0) (isLeast_of_isCorrectionTermModTwo · hdeg hD h0)

/-- There is an absolute grading where there is a correction term. -/
theorem exists_isAbsoluteGrading (h : IsTerm o t d) :
    ∃ deg : DegreeFamily, IsAbsoluteGrading deg :=
  h.elim (·.2.1) (·.2.1)

/-- The generator of a structure with a correction term. -/
theorem exists_generator {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}
    (hf : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) (h : IsTerm o t d) :
    ∃ k : ℤ, -(p + 1) ≤ 2 * k ∧ 2 * k ≤ p ∧
      lensGenerator hf hp ho k ∈ (lensDiagram hf hp ho).spinGenerators t ∧
      d = (p - (2 * k + p % 2 : ℤ) ^ 2) / (4 * p) := by
  obtain ⟨deg, hdeg⟩ := exists_isAbsoluteGrading h
  have hD := isCorrectionTermDiagram_lens (t := t) hf hp ho
  obtain ⟨⟨x, hx, rfl⟩, -⟩ := isLeast_of_isTerm h hdeg hD.1 hD.2
  obtain ⟨k, h₁, h₂, rfl⟩ := exists_eq_lensGenerator hf hp ho x
  exact ⟨k, h₁, h₂, hx, degree_lensGenerator hdeg hf hp ho h₁ h₂ hx⟩

/-- **The correction terms of** `L(p, 1)`. -/
theorem exists_eq (hM : IsOrientedLensSpace p 1 o) (h : IsTerm o t d) :
    ∃ l : ℤ, |l| ≤ p ∧ l ≡ p [ZMOD 2] ∧ d = (p - l ^ 2) / (4 * p) := by
  obtain ⟨hp, f, hf, ho⟩ := exists_projection hM
  obtain ⟨k, h₁, h₂, -, hd⟩ := exists_generator hf hp ho h
  exact ⟨2 * k + p % 2, abs_le.2 ⟨by omega, by omega⟩, by simp [Int.ModEq], hd⟩

/-- **Each of these numbers** is the correction term of a structure, given an absolute grading. -/
theorem exists_isCorrectionTerm (hM : IsOrientedLensSpace p 1 o)
    (hex : ∃ deg : DegreeFamily, IsAbsoluteGrading deg) {l : ℤ} (hl : |l| ≤ p)
    (hp₂ : l ≡ p [ZMOD 2]) : ∃ t, IsCorrectionTerm o t ((p - l ^ 2) / (4 * p)) ∧
      IsCorrectionTermModTwo o t ((p - l ^ 2) / (4 * p)) := by
  obtain ⟨hp, f, hf, ho⟩ := exists_projection hM
  obtain ⟨e, he⟩ := StatementNotions.LensInvolution.exists_isLocalFrameOn hf
  obtain ⟨h₁, h₂⟩ := abs_le.1 hl
  obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 * k + p % 2 = l := ⟨(l - p % 2) / 2, by
    have : l % 2 = p % 2 := hp₂
    omega⟩
  have h₃ : -(p + 1) ≤ 2 * k := by omega
  have h₄ : 2 * k ≤ p := by omega
  obtain ⟨t, ht⟩ := LensField.exists_mem_spinGenerators_lensDiagram hf hp ho
    (lensGenerator hf hp ho k)
  have hD := isCorrectionTermDiagram_lens (t := t) hf hp ho
  have hY := isRationalHomologySphere hf hp
  have hx : ∀ x, x ∈ (lensDiagram hf hp ho).spinGenerators t ↔ x = lensGenerator hf hp ho k :=
    fun x => ⟨fun hx => (isLineDiagram_lens hf hp ho).eq_of_mem_spinGenerators (by omega) he hx ht,
      fun hx => hx ▸ ht⟩
  have hdeg : ∀ deg : DegreeFamily, IsAbsoluteGrading deg →
      deg (lensDiagram hf hp ho) (lensGenerator hf hp ho k) = (p - l ^ 2) / (4 * p) :=
    fun deg hdeg => hk ▸ degree_lensGenerator hdeg hf hp ho h₃ h₄ ht
  refine ⟨t, isCorrectionTerm_of_generator hY hD.1 hD.2 hx hex hdeg, ?_⟩
  rw [isCorrectionTermModTwo_iff_of_countsNothing hY hex.choose_spec hD.1 hD.2]
  intro deg h
  rw [show (lensDiagram hf hp ho).spinGenerators t = {lensGenerator hf hp ho k} from Set.ext hx,
    Set.image_singleton, hdeg deg h]
  exact isLeast_singleton

/-- **Different structures** of `L(2, 1)` have different correction terms. -/
theorem ne_of_ne (hM : IsOrientedLensSpace 2 1 o) {t' : Manifold.VectorFieldClass (𝓡 3) M}
    (hne : t ≠ t') (h : IsTerm o t d) (h' : IsTerm o t' d') : d ≠ d' := by
  obtain ⟨hp, f, hf, ho⟩ := exists_projection hM
  obtain ⟨e, he⟩ := StatementNotions.LensInvolution.exists_isLocalFrameOn hf
  obtain ⟨k, h₁, h₂, hk, rfl⟩ := exists_generator hf hp ho h
  obtain ⟨k', h₁', h₂', hk', rfl⟩ := exists_generator hf hp ho h'
  intro hd
  have hk₀ : k ^ 2 = k' ^ 2 := by
    push_cast at hd
    have h₃ : (k : ℚ) ^ 2 = (k' : ℚ) ^ 2 := by norm_num at hd; linarith
    exact_mod_cast h₃
  refine hne (SpinClass.eq_of_mem_spinGenerators he _ hk ?_)
  suffices h₀ : lensGenerator hf hp ho k = lensGenerator hf hp ho k' from h₀ ▸ hk'
  have hper : lensGenerator hf hp ho (-1 + (2 : ℕ)) = lensGenerator hf hp ho (-1) :=
    Subtype.ext (congrArg SineBigon.single (lensPoint_add hp (-1)))
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hk₀ with rfl | rfl
  · rfl
  · obtain rfl | rfl | rfl : k' = 0 ∨ k' = 1 ∨ k' = -1 := by omega
    exacts [rfl, hper.symm, hper]

/-- **Conjugate structures** have one correction term. -/
theorem eq_of_conj [TopologicalSpace.MetrizableSpace M] (hM : IsOrientedLensSpace p 1 o)
    (h : IsTerm o t d) (h' : IsTerm o (SmoothEulerStructure.conj t) d') : d' = d := by
  obtain ⟨hp, f, hf, ho⟩ := exists_projection hM
  obtain ⟨deg, hdeg⟩ := exists_isAbsoluteGrading h
  obtain ⟨e, he⟩ := StatementNotions.LensInvolution.exists_isLocalFrameOn hf
  obtain ⟨k, h₁, h₂, hk, rfl⟩ := exists_generator (LensConjugation.isLensSpaceProjection hf) hp
    (LensConjugation.preserves hf ho) h
  have hk' := LensConjugation.mem_spinGenerators hf hp ho hk
  have hD := isCorrectionTermDiagram_lens (t := SmoothEulerStructure.conj t) hf hp ho
  obtain ⟨⟨x, hx, rfl⟩, -⟩ := isLeast_of_isTerm h' hdeg hD.1 hD.2
  obtain rfl := (isLineDiagram_lens hf hp ho).eq_of_mem_spinGenerators (by omega) he hx hk'
  rw [degree_lensGenerator hdeg hf hp ho (by omega) (by omega) hk']
  push_cast
  ring

/-- **The correction terms of the reversed lens space** are the opposite ones. -/
theorem eq_neg (hM : IsOrientedLensSpace p 1 o) (h : IsTerm o t d) (h' : IsTerm (-o) t d') :
    d' = -d := by
  obtain ⟨hp, f, hf, ho⟩ := exists_projection hM
  obtain ⟨deg, hdeg⟩ := exists_isAbsoluteGrading h
  obtain ⟨e, he⟩ := StatementNotions.LensInvolution.exists_isLocalFrameOn hf
  have hf' := LensReversal.isLensSpaceProjection hf
  have ho' := LensReversal.preserves hf ho
  have hD := isCorrectionTermDiagram_lens (t := t) hf hp ho
  have hD' := isCorrectionTermDiagram_reversed (t := t) hf' hp ho'
  obtain ⟨⟨x, hx, rfl⟩, -⟩ := isLeast_of_isTerm h hdeg hD.1 hD.2
  obtain ⟨⟨x', hx', rfl⟩, -⟩ := isLeast_of_isTerm h' hdeg hD'.1 hD'.2
  obtain ⟨k, h₁, h₂, rfl⟩ := exists_eq_reversedGenerator hf' hp ho' x'
  have hk := LensReversal.mem_spinGenerators hf hp ho hx'
  obtain rfl := (isLineDiagram_lens hf hp ho).eq_of_mem_spinGenerators (by omega) he hx hk
  rw [degree_reversedGenerator hdeg hf' hp ho' h₁ h₂ hx',
    degree_lensGenerator hdeg hf hp ho h₁ h₂ hk]

/-! ### The three-sphere -/

/-- On every diagram of the three-sphere where nothing is counted the least degree is zero. -/
theorem isLeast_zero {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {t}
    {D : AnalyticDiagram o} (hD : IsCorrectionTermDiagram D t) (h0 : CountsNothing D) :
    IsLeast (deg D '' D.spinGenerators t) 0 := by
  obtain ⟨J, -, ⟨g, hg, M, a, k, hl, hmem, hq⟩, hlow⟩ :=
    AnalyticDiagramSanity.exists_of_holdsForGenericPath _ (hdeg.sphere D t hD.1
      (FloerTheory.CorrectionTermTests.isAdmissibleFor_plus_of_infinity hD.2))
  have key := exists_ne_zero_homologyDegree_iff D J (h0.1 (D.spinGenerators t)) (fun x y n => by
    unfold levelCount
    split_ifs
    · rfl
    · exact VanishingDifferential.diskCount_eq_zero J (h0.2 x.1 y.1) _) ⟨M, hl.1⟩
  have hle : ∀ x ∈ D.spinGenerators t, 0 ≤ deg D x := fun x hx => by
    obtain ⟨g', hg', hne⟩ := (key (M x)).2 ⟨_, hx, 0, by simp⟩
    rw [hl.2 _ hx]
    exact hlow ⟨g', hne, M, a, _, hl, hg', rfl⟩
  obtain ⟨x, hx, i, rfl⟩ := (key k).1 ⟨g, hmem, hg⟩
  have hi : (0 : ℚ) ≤ i := Nat.cast_nonneg i
  have := hle x hx
  rw [hl.2 _ hx] at this
  push_cast at hq
  refine ⟨⟨x, hx, (hl.2 _ hx).trans (by linarith)⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hle y hy

/-- With either orientation the three-sphere is `L(1, 1)`. -/
theorem isOrientedLensSpace_sphere
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsOrientedLensSpace 1 1 o := by
  obtain ⟨Φ, hΦ⟩ := FloerTheory.CorrectionTermTests.exists_preserves_sphereOrientation o
  exact IsOrientedLensSpace.Sanity.of_diffeomorph Φ.symm hΦ.diffeomorph_symm
    (IsOrientedLensSpace.Sanity.sphere_one 1)

/-- With either orientation the three-sphere has a diagram with at most one generator where nothing
is counted. -/
theorem exists_sphereDiagram
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (t) :
    ∃ D : AnalyticDiagram o, IsCorrectionTermDiagram D t ∧ CountsNothing D ∧
      ∀ x ∈ D.spinGenerators t, ∀ y ∈ D.spinGenerators t, x = y := by
  obtain ⟨hp, f, hf, ho⟩ := exists_projection (isOrientedLensSpace_sphere o)
  obtain ⟨e, he⟩ := StatementNotions.LensInvolution.exists_isLocalFrameOn hf
  have hD := isCorrectionTermDiagram_lens (t := t) hf hp ho
  exact ⟨_, hD.1, hD.2, fun x hx y hy =>
    (isLineDiagram_lens hf hp ho).eq_of_mem_spinGenerators (by omega) he hx hy⟩

end FloerAnalysis.LensValues

end
