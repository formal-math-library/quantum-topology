/-
Tests for the correction term.
-/
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.ComplexTerm
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.LensValues
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.MinusTop
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.TensorTower
import Canon.HeegaardFloer.Involutive
import Canon.Lemmas.FloerTheory.CorrectionTerm.MinusTop
import Canon.Lemmas.FloerTheory.CorrectionTerm.TowerOffset
import Canon.Lemmas.FloerTheory.CorrectionTermTests.Gauge
import Canon.Lemmas.FloerTheory.CorrectionTermTests.GenusOneValues
import Canon.Lemmas.FloerTheory.CorrectionTermTests.Staircase
import Canon.Lemmas.FloerTheory.GenusOneExample.Witnesses.Values
import Canon.Lemmas.FloerTheory.SurgeryChain.RationalSphere
import Canon.Lemmas.HeegaardFloer.Conjugation.Eta
import Canon.Lemmas.HeegaardFloer.TowerDuality
import Canon.Lemmas.HeegaardFloer.TowerRelabel
import Canon.Models.FurtherNotions.GenusOneTriangles.Steps

/-!
# Tests for the correction term

* Given an absolute grading every structure of the three-sphere has a correction term over either
  coefficients, with either orientation: it is zero.
* The correction term is one number, over either coefficients.  In every absolute grading and on
  every diagram to read it from it is the least degree of an element of infinite order of `HF⁺`
  among the values of `π`, and so the degree of some pair `[x, i]` with `i ≥ 0`.
* Modulo two one diagram decides, and orientation preserving diffeomorphisms carry the number.
* On a rational homology sphere a diagram with one generator in the structure, where nothing is
  counted, decides over the integers: the number is the degree of the generator.
* Values: the correction terms of the lens space `L(p, 1)` are the numbers `(p - l²) / (4 p)` with
  `|l| ≤ p` and `l` congruent to `p` modulo two, so `1/4` and `-1/4` for the projective space, where
  different structures have different ones.  Conjugate structures have one number and the reversed
  lens space the opposite.
* Non-examples: no structure of `S² × S¹` or of the empty manifold has a correction term, and it is
  not read from diagrams of genus zero.
* Structures whose complex is given: a class outside the image of `π`, as for `Σ(2, 3, 7)`, does not
  count, nor does over the integers one of order two; a diagram of the sphere with three generators
  has the correction term two above the lowest generator.
* When `HF^∞` is one tower the correction term is two above the top of `HF⁻`, transposed counts
  have the opposite one, and those of two complexes add up, as for a connected sum.
-/

noncomputable section

namespace FloerAnalysis

namespace CorrectionTermSanity

open HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.PolynomialHomology FlavourLevels
open FloerTheory.CorrectionTermTests InfinityImageSanity
open scoped Manifold ContDiff Polynomial

/-- The infinity complex of the counts squares to zero and its homology is one tower. -/
def HasOneTower {R G : Type*} [CommRing R] (c : G → G → ℤ → R) : Prop :=
  (∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0) ∧
    Nonempty (levelHomology c Flavour.infinity.levels ≃ₗ[R[X]] LaurentPolynomial R)

section Number

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y} {d d' : ℚ}

/-- The correction term is one number. -/
theorem isCorrectionTerm_unique (h : IsCorrectionTerm o t d) (h' : IsCorrectionTerm o t d') :
    d = d' := by
  obtain ⟨deg, hdeg⟩ := h.2.1
  obtain ⟨D, hD, hs⟩ := h.2.2.1
  obtain ⟨or⟩ := AnalyticDiagram.nonempty_orientations D
  exact eq_of_isReadFrom (fun _ _ => rfl) or (h.2.2.2 deg D hdeg hD hs) (h'.2.2.2 deg D hdeg hD hs)

/-- So it is over the field with two elements. -/
theorem isCorrectionTermModTwo_unique (h : IsCorrectionTermModTwo o t d)
    (h' : IsCorrectionTermModTwo o t d') : d = d' := by
  obtain ⟨deg, hdeg⟩ := h.2.1
  obtain ⟨D, hD⟩ := (h.2.2 deg hdeg).1
  exact eq_of_holdsForGenericPath_modTwo (fun _ _ => rfl) ((h.2.2 deg hdeg).2 D hD).2
    ((h'.2.2 deg hdeg).2 D hD).2

/-- Over the integers the class `g` of `HF⁺` of the structure has the degree `q` in some lift of
`deg`. -/
def HasIntegralDegree (deg : DegreeFamily) {D : AnalyticDiagram o}
    {t : Manifold.VectorFieldClass (𝓡 3) Y} (or : D.Orientations) (J : D.StructurePath) (q : ℚ)
    (g : plusHomology or J (D.spinGenerators t)) : Prop :=
  ∃ (M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators t) M ∧
      D.gradingIndeterminacy (D.spinGenerators t) = 0}) (a : ℚ) (k : ℤ),
    IsLiftedGrading deg D t M.1 a ∧ g ∈ plusPiece or J (D.spinGenerators t) M k ∧ q = k + a

/-- The source's definition: in every absolute grading and on every diagram to read it from, with
any orientations and at generic paths, the correction term is the least degree of an element of
infinite order of `HF⁺` among the values of `π`. -/
theorem isLeast_degree_of_isCorrectionTerm (h : IsCorrectionTerm o t d) {deg : DegreeFamily}
    (hdeg : IsAbsoluteGrading deg) {D : AnalyticDiagram o} (hD : IsCorrectionTermDiagram D t)
    (hs : HasSignedComplexes D t) (or : D.Orientations) : D.HoldsForGenericPath fun J =>
      IsLeast {q : ℚ | ∃ g : plusHomology or J (D.spinGenerators t),
        (∃ h, MapsToPlus or J (D.spinGenerators t) h g) ∧
          (∀ r : ℤ, r ≠ 0 → Polynomial.C r • g ≠ 0) ∧ HasIntegralDegree deg or J q g} d := by
  obtain ⟨h0, hb⟩ := h.2.2.2 deg D hdeg hD hs
  refine holdsForGenericPath_mono (hb or) fun J ⟨M, a, hl, hb⟩ => ⟨?_, ?_⟩
  · obtain ⟨k, g, hg, hi, hr, rfl⟩ := hb.1
    exact ⟨g, (mem_infinityImage_iff g).1 hi, hr, ⟨M, hl.1, h0⟩, a, k, hl, hg, rfl⟩
  · rintro q ⟨g, hi, hr, M', a', k, hl', hg, rfl⟩
    have := nonempty_of_levelTowerBottom hb
    exact ((levelTowerBottom_iff_of_lifts (M' := fun x : D.spinGenerators t => M'.1 x.1) (a' := a')
      (fun x => (hl.2 x.1 x.2).symm.trans (hl'.2 x.1 x.2)) d).1 hb).2
        ⟨k, g, hg, (mem_infinityImage_iff g).2 hi, hr, rfl⟩

/-- The source's definition modulo two: in every absolute grading and on every diagram to read it
from, at generic paths, the correction term is the least degree of a non-zero homogeneous class of
`HF⁺` that every power of `U` divides. -/
theorem isLeast_degree_of_isCorrectionTermModTwo (h : IsCorrectionTermModTwo o t d)
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) {D : AnalyticDiagram o}
    (hD : IsCorrectionTermDiagram D t) : D.HoldsForGenericPath fun J =>
      IsLeast {q : ℚ | ∃ g : D.homology J .plus (D.spinGenerators t), g ≠ 0 ∧
        HasPlusDegree deg D t J q g ∧ ∀ n : ℕ, ∃ g', (Polynomial.X ^ n : (ZMod 2)[X]) • g' = g}
        d := by
  have := AnalyticBridge.finite_generator D
  obtain ⟨h0, hr⟩ := (h.2.2 deg hdeg).2 D hD
  refine holdsForGenericPath_mono hr fun J ⟨M, a, hl, hb⟩ => ?_
  obtain ⟨x₀, hx₀⟩ := nonempty_of_levelTowerBottom hb
  have H := GradedTower.isGradedBy_levelCount J hl.1 h0
  refine (iff_of_eq (congrArg (fun s => IsLeast s d) (Set.ext fun q => ⟨?_, ?_⟩))).1 hb
  · rintro ⟨k, g, hg, hi, hr, rfl⟩
    have hg0 : g ≠ 0 := fun e => hr 1 one_ne_zero (by rw [e, smul_zero])
    exact ⟨g, hg0, (hasPlusDegree_iff h0 hx₀ hl _ g).2 ⟨k, hg, rfl⟩,
      (GradedTower.mem_infinityImage_iff_forall_pow_smul H hg).1 hi⟩
  · rintro ⟨g, hne, hq, hdiv⟩
    obtain ⟨k, hg, rfl⟩ := (hasPlusDegree_iff h0 hx₀ hl _ g).1 hq
    refine ⟨k, g, hg, (GradedTower.mem_infinityImage_iff_forall_pow_smul H hg).2 hdiv,
      fun r hr e => hne ?_, rfl⟩
    obtain rfl : r = 1 := (by decide : ∀ r : ZMod 2, r ≠ 0 → r = 1) r hr
    exact (one_smul _ g).symm.trans
      ((congrArg (· • g) (map_one Polynomial.C).symm).trans e)

/-- The correction term is the degree of some pair `[x, i]` with `i ≥ 0` of the structure, in every
absolute grading and on every diagram to read it from. -/
theorem exists_generator_of_isCorrectionTerm (h : IsCorrectionTerm o t d) {deg : DegreeFamily}
    (hdeg : IsAbsoluteGrading deg) {D : AnalyticDiagram o} (hD : IsCorrectionTermDiagram D t)
    (hs : HasSignedComplexes D t) : ∃ x ∈ D.spinGenerators t, ∃ i : ℕ, d = deg D x + 2 * i := by
  obtain ⟨or⟩ := AnalyticDiagram.nonempty_orientations D
  obtain ⟨J, M, a, hl, hb⟩ := FlavourLevels.exists_path D ((h.2.2.2 deg D hdeg hD hs).2 or)
  have := AnalyticBridge.finite_generator D
  obtain ⟨⟨x, hx⟩, i, rfl⟩ := exists_pair_of_isTowerBottom
    (fun x y n hn => integralCoefficients_of_neg or J _ x y hn) hb
  exact ⟨x, hx, i, by rw [hl.2 x hx]; ring⟩

/-- The same over the field with two elements. -/
theorem exists_generator_of_isCorrectionTermModTwo (h : IsCorrectionTermModTwo o t d)
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) {D : AnalyticDiagram o}
    (hD : IsCorrectionTermDiagram D t) :
    ∃ x ∈ D.spinGenerators t, ∃ i : ℕ, d = deg D x + 2 * i := by
  obtain ⟨J, M, a, hl, hb⟩ := FlavourLevels.exists_path D ((h.2.2 deg hdeg).2 D hD).2
  have := AnalyticBridge.finite_generator D
  obtain ⟨⟨x, hx⟩, i, rfl⟩ := exists_pair_of_isTowerBottom (fun x y n hn => if_pos hn) hb
  exact ⟨x, hx, i, by rw [hl.2 x hx]; ring⟩

/-- One diagram decides modulo two: given an absolute grading, `d` is the correction term when every
grading reads it from one diagram whose relative grading is by the integers. -/
theorem isCorrectionTermModTwo_iff_of_diagram (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hdeg : ∃ deg : DegreeFamily, IsAbsoluteGrading deg) {D : AnalyticDiagram o}
    (hD : IsCorrectionTermDiagram D t) (h0 : D.gradingIndeterminacy (D.spinGenerators t) = 0) :
    IsCorrectionTermModTwo o t d ↔ ∀ deg : DegreeFamily, IsAbsoluteGrading deg →
      D.HoldsForGenericPath fun J => ReadsModTwo deg D t J d := by
  refine ⟨fun h deg hdeg => ((h.2.2 deg hdeg).2 D hD).2, fun h => ⟨hY, hdeg, fun deg hdeg =>
    ⟨⟨D, hD⟩, fun D' hD' => ?_⟩⟩⟩
  have : ConnectedSpace Y := hY.2.2.2.2.1
  have htt := hasTorsionChernClass_of_isRationalHomologySphere o hY t
  exact holdsForGenericPath_readsModTwo hdeg (Diffeomorph.refl (𝓡 3) Y ∞)
    (Manifold.Orientation.preserves_diffeomorph_refl _) (isCarriedBy_self t) htt htt hD h0
    (h deg hdeg) hD'

/-- An orientation preserving diffeomorphism carries the correction term modulo two. -/
theorem isCorrectionTermModTwo_of_diffeomorph {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
    [CompactSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o' : Manifold.Orientation (𝓡 3) Y'} {t' : Manifold.VectorFieldClass (𝓡 3) Y'}
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ) (hs : IsCarriedBy Φ t t')
    (h : IsCorrectionTermModTwo o t d) : IsCorrectionTermModTwo o' t' d := by
  have hY' := (Manifold3.isRationalHomologySphere_iff_of_homeomorph
    Φ.toHomeomorph).1 h.1
  refine ⟨hY', h.2.1, fun deg hdeg => ?_⟩
  obtain ⟨⟨D, hD⟩, hread⟩ := h.2.2 deg hdeg
  obtain ⟨D₁, hg, hadm, -⟩ := exists_transport D Φ hΦ hs
  have : ConnectedSpace Y := h.1.2.2.2.2.1
  have : ConnectedSpace Y' := hY'.2.2.2.2.1
  exact ⟨⟨D₁, hg ▸ hD.1, hadm _ hD.2⟩, fun D' hD' => holdsForGenericPath_readsModTwo hdeg Φ hΦ hs
    (hasTorsionChernClass_of_isRationalHomologySphere o h.1 t)
    (hasTorsionChernClass_of_isRationalHomologySphere o' hY' t') hD (hread D hD).1 (hread D hD).2
    hD'⟩

end Number

section Sphere

open LensValues

variable {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {t : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {d : ℚ}

/-- Value: the correction term of the three-sphere is zero, with either orientation. -/
theorem eq_zero_of_isCorrectionTerm_sphere (h : IsCorrectionTerm o t d) : d = 0 := by
  obtain ⟨deg, hdeg⟩ := h.2.1
  obtain ⟨D, hD, h0, -⟩ := exists_sphereDiagram o t
  exact (isLeast_of_isCorrectionTerm h hdeg hD h0).unique (isLeast_zero hdeg hD h0)

/-- So it is over the field with two elements, where it exists as soon as there is an absolute
grading. -/
theorem isCorrectionTermModTwo_sphere_iff (hdeg : ∃ deg : DegreeFamily, IsAbsoluteGrading deg)
    (o t d) : IsCorrectionTermModTwo (Y := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o t d ↔
      d = 0 := by
  obtain ⟨deg, hdeg⟩ := hdeg
  obtain ⟨D, hD, h0, -⟩ := exists_sphereDiagram o t
  rw [isCorrectionTermModTwo_iff_of_countsNothing
    Manifold3.RationalHomologySphereSanity.isRationalHomologySphere_sphere.1 hdeg hD h0]
  exact ⟨fun h => (h deg hdeg).unique (isLeast_zero hdeg hD h0), fun hd deg hdeg =>
    hd ▸ isLeast_zero hdeg hD h0⟩

/-- Over the integers as well it exists as soon as there is an absolute grading. -/
theorem isCorrectionTerm_sphere_iff (hdeg : ∃ deg : DegreeFamily, IsAbsoluteGrading deg)
    (o t d) : IsCorrectionTerm (Y := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o t d ↔
      d = 0 := by
  refine ⟨eq_zero_of_isCorrectionTerm_sphere, fun hd => hd ▸ ?_⟩
  obtain ⟨D, hD, h0, hx⟩ := exists_sphereDiagram o t
  have key : ∀ deg : DegreeFamily, IsAbsoluteGrading deg → ∃ x ∈ D.spinGenerators t, deg D x = 0 :=
    fun deg hdeg => (isLeast_zero hdeg hD h0).1
  obtain ⟨x₀, hx₀, -⟩ := key _ hdeg.choose_spec
  refine isCorrectionTerm_of_generator
    Manifold3.RationalHomologySphereSanity.isRationalHomologySphere_sphere.1 hD h0
    (fun x => ⟨fun h => hx x h x₀ hx₀, fun h => h ▸ hx₀⟩) hdeg fun deg hdeg => ?_
  obtain ⟨x, h, h'⟩ := key deg hdeg
  exact hx x h x₀ hx₀ ▸ h'

end Sphere

section OneGenerator

open LensValues

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y} {d : ℚ}

/-- On every rational homology sphere, as the lens spaces, a diagram with one generator in the
structure, where nothing is counted, decides over the integers: given an absolute grading the
correction term is the degree of the generator. -/
theorem isCorrectionTerm_iff_of_generator (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hdeg : ∃ deg : DegreeFamily, IsAbsoluteGrading deg) {D : AnalyticDiagram o}
    (hD : IsCorrectionTermDiagram D t) (h0 : CountsNothing D) {x : D.Generator}
    (hx : ∀ y, y ∈ D.spinGenerators t ↔ y = x) :
    IsCorrectionTerm o t d ↔ ∀ deg : DegreeFamily, IsAbsoluteGrading deg → deg D x = d := by
  refine ⟨fun h deg hdeg => ?_, isCorrectionTerm_of_generator hY hD h0 hx hdeg⟩
  obtain ⟨⟨y, hy, rfl⟩, -⟩ := isLeast_of_isCorrectionTerm h hdeg hD h0
  rw [(hx y).1 hy]

/-- So the correction term is the bottom of the tower of such a diagram, for all orientations and
generic paths. -/
theorem isTowerBottom_iff_isCorrectionTerm (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {D : AnalyticDiagram o} (hD : IsCorrectionTermDiagram D t) (h0 : CountsNothing D)
    {x : D.Generator} (hx : ∀ y, y ∈ D.spinGenerators t ↔ y = x) (or : D.Orientations)
    {J : D.StructurePath} (hJ : J ∈ GenericPaths D) :
    IsTowerBottom or J t d ↔ IsCorrectionTerm o t d := by
  have key : ∀ deg : DegreeFamily, IsAbsoluteGrading deg →
      (IsTowerBottomIn deg or J t d ↔ deg D x = d) := fun deg hdeg => by
    obtain ⟨M, a, hl⟩ := hdeg.lifts D t hD.1 (hasTorsionChernClass_of_isRationalHomologySphere o hY t)
    rw [isTowerBottomIn_iff_of_countsNothing h0 hl, show D.spinGenerators t = {x} from Set.ext hx,
      Set.image_singleton]
    exact ⟨fun h => h.1.symm, fun h => h ▸ isLeast_singleton⟩
  refine ⟨fun h => (isCorrectionTerm_iff_of_generator hY h.2.1 hD h0 hx).2 fun deg hdeg =>
    (key deg hdeg).1 (h.2.2 deg hdeg), fun h => ⟨⟨hY, hD.1, hD.2, hJ⟩, h.2.1, fun deg hdeg =>
      (key deg hdeg).2 ((isCorrectionTerm_iff_of_generator hY h.2.1 hD h0 hx).1 h deg hdeg)⟩⟩

end OneGenerator

section Lens

open LensValues Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {p : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {t : Manifold.VectorFieldClass (𝓡 3) M} {d d' : ℚ}

/-- Values: the correction terms of the lens space `L(p, 1)`, the surgery on the unknot with framing
`-p`, are among the numbers `(p - l²) / (4 p)`.  Ozsváth and Szabó write `-L(p, 1)` for it. -/
theorem exists_eq_of_isCorrectionTerm_lens (hM : IsOrientedLensSpace p 1 o)
    (h : IsCorrectionTerm o t d) :
    ∃ l : ℤ, |l| ≤ p ∧ l ≡ p [ZMOD 2] ∧ d = (p - l ^ 2) / (4 * p) :=
  exists_eq hM (.inl h)

/-- So they are over the field with two elements. -/
theorem exists_eq_of_isCorrectionTermModTwo_lens (hM : IsOrientedLensSpace p 1 o)
    (h : IsCorrectionTermModTwo o t d) :
    ∃ l : ℤ, |l| ≤ p ∧ l ≡ p [ZMOD 2] ∧ d = (p - l ^ 2) / (4 * p) :=
  exists_eq hM (.inr h)

/-- Existence: given an absolute grading each of these numbers is the correction term of some
structure on `L(p, 1)`, over the integers and over the field with two elements. -/
theorem exists_isCorrectionTerm_lens (hM : IsOrientedLensSpace p 1 o)
    (hdeg : ∃ deg : DegreeFamily, IsAbsoluteGrading deg) {l : ℤ} (hl : |l| ≤ p)
    (hl' : l ≡ p [ZMOD 2]) : ∃ t, IsCorrectionTerm o t ((p - l ^ 2) / (4 * p)) ∧
      IsCorrectionTermModTwo o t ((p - l ^ 2) / (4 * p)) :=
  exists_isCorrectionTerm hM hdeg hl hl'

/-- Value: a correction term of the projective space `L(2, 1)` is `1/4` or `-1/4`. -/
theorem eq_or_eq_of_isCorrectionTerm_projectiveSpace (hM : IsOrientedLensSpace 2 1 o)
    (h : IsCorrectionTerm o t d) : d = 1 / 4 ∨ d = -1 / 4 := by
  obtain ⟨l, h₁, h₂, rfl⟩ := exists_eq_of_isCorrectionTerm_lens hM h
  obtain ⟨h₃, h₄⟩ := abs_le.1 h₁
  obtain rfl | rfl | rfl : l = 0 ∨ l = 2 ∨ l = -2 := by
    have : l % 2 = 2 % 2 := h₂
    push_cast at h₃ h₄
    omega
  all_goals norm_num

/-- Different structures of the projective space have different correction terms. -/
theorem ne_of_isCorrectionTerm_projectiveSpace (hM : IsOrientedLensSpace 2 1 o)
    {t' : Manifold.VectorFieldClass (𝓡 3) M} (hne : t ≠ t') (h : IsCorrectionTerm o t d)
    (h' : IsCorrectionTerm o t' d') : d ≠ d' :=
  ne_of_ne hM hne (.inl h) (.inl h')

/-- Value: a correction term of `L(3, 1)` is `1/6` or `-1/2`. -/
theorem eq_or_eq_of_isCorrectionTerm_lens_three (hM : IsOrientedLensSpace 3 1 o)
    (h : IsCorrectionTerm o t d) : d = 1 / 6 ∨ d = -1 / 2 := by
  obtain ⟨l, h₁, h₂, rfl⟩ := exists_eq_of_isCorrectionTerm_lens hM h
  obtain ⟨h₃, h₄⟩ := abs_le.1 h₁
  obtain rfl | rfl | rfl | rfl : l = 1 ∨ l = -1 ∨ l = 3 ∨ l = -3 := by
    have : l % 2 = 3 % 2 := h₂
    push_cast at h₃ h₄
    omega
  all_goals norm_num

/-- Reversing the orientation of the lens space changes the sign: `d(-Y, t) = -d(Y, t)`. -/
theorem eq_neg_of_isCorrectionTerm_lens (hM : IsOrientedLensSpace p 1 o)
    (h : IsCorrectionTerm o t d) (h' : IsCorrectionTerm (-o) t d') : d' = -d :=
  eq_neg hM (.inl h) (.inl h')

/-- So it does over the field with two elements. -/
theorem eq_neg_of_isCorrectionTermModTwo_lens (hM : IsOrientedLensSpace p 1 o)
    (h : IsCorrectionTermModTwo o t d) (h' : IsCorrectionTermModTwo (-o) t d') : d' = -d :=
  eq_neg hM (.inr h) (.inr h')

/-- Conjugate structures on a lens space have one correction term: `d(Y, t̄) = d(Y, t)`. -/
theorem eq_of_isCorrectionTerm_conj_lens [TopologicalSpace.MetrizableSpace M]
    (hM : IsOrientedLensSpace p 1 o) (h : IsCorrectionTerm o t d)
    (h' : IsCorrectionTerm o (SmoothEulerStructure.conj t) d') : d' = d :=
  eq_of_conj hM (.inl h) (.inl h')

/-- So they have over the field with two elements. -/
theorem eq_of_isCorrectionTermModTwo_conj_lens [TopologicalSpace.MetrizableSpace M]
    (hM : IsOrientedLensSpace p 1 o) (h : IsCorrectionTermModTwo o t d)
    (h' : IsCorrectionTermModTwo o (SmoothEulerStructure.conj t) d') : d' = d :=
  eq_of_conj hM (.inr h) (.inr h')

/-- On a lens space both coefficients give one number. -/
theorem eq_of_isCorrectionTermModTwo_lens (hM : IsOrientedLensSpace p 1 o)
    (h : IsCorrectionTerm o t d) (h' : IsCorrectionTermModTwo o t d') : d = d' := by
  obtain ⟨deg, hdeg⟩ := h.2.1
  obtain ⟨hp, f, hf, ho⟩ := exists_projection hM
  have hD := LensDegrees.isCorrectionTermDiagram_lens (t := t) hf hp ho
  exact (isLeast_of_isCorrectionTerm h hdeg hD.1 hD.2).unique
    (isLeast_of_isCorrectionTermModTwo h' hdeg hD.1 hD.2)

end Lens

section Diagrams

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Every structure of the sphere has a diagram to read its correction term from, where that is the
degree of a generator.  The diagram of genus zero, on which an absolute grading is not constrained,
is not one. -/
theorem isCorrectionTermDiagram_sphere
    (t : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    (∃ D : AnalyticDiagram (Manifold.sphereOrientation 3), IsCorrectionTermDiagram D t ∧
      ∀ (d : ℚ) (deg : DegreeFamily), IsCorrectionTerm (Manifold.sphereOrientation 3) t d →
        IsAbsoluteGrading deg → ∃ x ∈ D.spinGenerators t, deg D x = d) ∧
      ¬ IsCorrectionTermDiagram SphereDiagram.analyticDiagram t :=
  ⟨⟨_, (LensDegrees.isCorrectionTermDiagram_sphere t).1, fun _ _ h hdeg =>
    (isLeast_of_isCorrectionTerm h hdeg (LensDegrees.isCorrectionTermDiagram_sphere t).1
      (LensDegrees.isCorrectionTermDiagram_sphere t).2).1⟩, fun h => lt_irrefl 0 h.1⟩

open Manifold3.RationalHomologySphereSanity in
/-- Non-example: no structure of `S² × S¹`, which is no rational homology sphere, has a correction
term over either coefficients. -/
theorem not_isCorrectionTerm_sphereCircle (t) (d : ℚ) :
    ¬ IsCorrectionTerm SphereCircleModel.orientation t d ∧
      ¬ IsCorrectionTermModTwo SphereCircleModel.orientation t d := by
  have h : ¬ Manifold3.IsRationalHomologySphere (𝓡 3) SphereCircleModel.Space := fun h => by
    have h1 := firstHomologyOrder_pos h
    rw [firstHomologyOrder_eq_of_homeomorph (Homeomorph.prodComm _ _),
      not_isRationalHomologySphere_circle_prod_sphere.1] at h1
    exact lt_irrefl 0 h1
  exact ⟨fun hc => h hc.1, fun hc => h hc.1⟩

/-- Nothing holds on every diagram of the empty manifold, as there is none, so it has no correction
term. -/
theorem not_holdsOnEveryDiagram_of_isEmpty {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [IsEmpty Y]
    (o : Manifold.Orientation (𝓡 3) Y) (t : Manifold.VectorFieldClass (𝓡 3) Y)
    (P : AnalyticDiagram o → Prop) (d : ℚ) :
    ¬ HoldsOnEveryDiagram o t P ∧ ¬ IsCorrectionTerm o t d := by
  have key : IsEmpty (AnalyticDiagram o) :=
    ⟨fun D => isEmptyElim (D.inclusion (Classical.arbitrary D.Surface))⟩
  exact ⟨fun h => key.elim h.1.choose, fun h => key.elim h.2.2.1.choose⟩

open FloerTheory.GenusOneExample in
/-- On every diagram of the three-sphere the correction term modulo two is the degree of some pair
`[x, i]`.
Not every diagram has one generator, though the one of genus one with two circles that meet once
has. -/
theorem holdsOnEveryDiagram_sphere
    (t : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    (∀ (d : ℚ) (deg : DegreeFamily), IsCorrectionTermModTwo (Manifold.sphereOrientation 3) t d →
      IsAbsoluteGrading deg → HoldsOnEveryDiagram (Manifold.sphereOrientation 3) t fun D =>
        ∃ x ∈ D.spinGenerators t, ∃ i : ℕ, d = deg D x + 2 * i) ∧
      ¬ HoldsOnEveryDiagram (Manifold.sphereOrientation 3) t fun D =>
        ∀ x y : D.Generator, x = y :=
  ⟨fun _ deg h hdeg => ⟨(h.2.2 deg hdeg).1, fun _ hD =>
    exists_generator_of_isCorrectionTermModTwo h hdeg hD⟩, fun h =>
    absurd (h.2 analyticDiagram ⟨one_pos, isAdmissibleFor _ _⟩ (generator 0) (generator 1))
      fun e => absurd (generator_bijective.1 e) (by decide)⟩

end Diagrams

section Minus

/-- The source's formula `d⁻ = d - 2`: for graded counts over the integers whose infinity homology
is one tower, the greatest degree in which the map from `HF⁻` to `HF^∞` is not zero is two below
the correction term. -/
theorem isTermOfComplex_iff_minus {G : Type} [Finite G] {c : G → G → ℤ → ℤ} {M : G → ℤ}
    (H : GradedTower.IsGradedBy c M) (h : HasOneTower c) (a d : ℚ) :
    MinusTop.IsTop c M a (d - 2) ↔ IsTermOfComplex c M a d :=
  h.2.elim fun e => (MinusTop.isTop_iff H h.1 e a d).trans isTermOfComplex_iff.symm

/-- The same modulo two, where the top of the minus complex raised by two is the correction term of
the minus flavour. -/
theorem isTermOfComplexModTwo_iff_minus {G : Type} [Finite G] {c : G → G → ℤ → ZMod 2}
    {M : G → ℤ} (H : GradedTower.IsGradedBy c M) (h : HasOneTower c) (a d : ℚ) :
    HeegaardFloer.IsCorrectionTerm (lowerLevel (ZMod 2) G Flavour.minus.levels)
        (levelDifferential c Flavour.minus.levels) (levelDegree M) (a + 2) d ↔
      IsTermOfComplexModTwo c M a d :=
  h.2.elim fun e => (FloerTheory.CorrectionTerm.isCorrectionTerm_minus_iff H h.1 e a d).trans
    isTermOfComplexModTwo_iff.symm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y} {d : ℚ}

/-- In degrees raised by two `d` is the correction term of the minus complex modulo two. -/
def IsReadFromMinus (deg : DegreeFamily) (D : AnalyticDiagram o)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) (J : D.StructurePath) (d : ℚ) : Prop :=
  ∃ (M : D.Generator → ℤ) (a : ℚ), IsLiftedGrading deg D t M a ∧
    HeegaardFloer.IsCorrectionTerm (lowerLevel (ZMod 2) (D.spinGenerators t) Flavour.minus.levels)
      (levelDifferential (countsModTwo D J t) Flavour.minus.levels) (levelDegree fun x => M x.1)
      (a + 2) d

/-- The same for a manifold: given an absolute grading and a diagram on which `HF^∞` is one tower at
generic paths, the correction term modulo two is read from `HF⁻` of that diagram, two above the top
of its tower. -/
theorem isCorrectionTermModTwo_iff_minus (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hdeg : ∃ deg : DegreeFamily, IsAbsoluteGrading deg) {D : AnalyticDiagram o}
    (hD : IsCorrectionTermDiagram D t) (h0 : D.gradingIndeterminacy (D.spinGenerators t) = 0)
    (hinf : D.HoldsForGenericPath fun J => HasOneTower (countsModTwo D J t)) :
    IsCorrectionTermModTwo o t d ↔ ∀ deg : DegreeFamily, IsAbsoluteGrading deg →
      D.HoldsForGenericPath fun J => IsReadFromMinus deg D t J d := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  rw [isCorrectionTermModTwo_iff_of_diagram hY hdeg hD h0]
  refine forall₂_congr fun deg _ => ⟨fun h => ?_, fun h => ?_⟩ <;>
    refine holdsForGenericPath_mono (FlavourLevels.holdsForGenericPath_and D h hinf)
      fun J ⟨⟨M, a, hl, hd⟩, hinf⟩ => ⟨M, a, hl, ?_⟩
  · exact (isTermOfComplexModTwo_iff_minus (GradedTower.isGradedBy_levelCount J hl.1 h0) hinf a
      d).2 (isTermOfComplexModTwo_iff.2 hd)
  · exact ((isTermOfComplexModTwo_iff_minus (GradedTower.isGradedBy_levelCount J hl.1 h0) hinf a
      d).1 hd).1

end Minus

section Conjugation

/-- Conjugate pairs have the same correction term: when corresponding generators have equal degrees,
the complexes of a pair at `s` and of its conjugate at `s̄` have their towers in one degree. -/
theorem isTermOfComplexModTwo_conjugate {X : BasedThreeManifold} {f : Flavour}
    {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier} {n : FloerVertex X f s}
    {n' : FloerVertex X f s'} {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hc : n.IsConjugate n' h) (hs : SmoothEulerStructure.conj s = s')
    (hs' : SmoothEulerStructure.conj s' = s) [Finite (n.diagram.spinGenerators s)]
    [Finite (n'.diagram.spinGenerators s')] {M : n.diagram.spinGenerators s → ℤ}
    {M' : n'.diagram.spinGenerators s' → ℤ}
    (hM : ∀ x y, Carries h x.1.1 y.1.1 → M' y = M x) :
    let c := countsModTwo n.diagram n.path s
    let c' := countsModTwo n'.diagram n'.path s'
    GradedTower.IsGradedBy c M → GradedTower.IsGradedBy c' M' → ∀ a d,
      (IsTermOfComplexModTwo c' M' a d ↔ IsTermOfComplexModTwo c M a d) := by
  intro c c' H H' a d
  rw [isTermOfComplexModTwo_iff, isTermOfComplexModTwo_iff]
  obtain ⟨e, he, -⟩ := hc.exists_equiv hs hs'
  exact GradedTower.isLevelTowerBottom_equiv_iff e
    (fun x y k => hc.1.levelCount_eq n.mem_generic.1.1 n'.mem_generic.1.1 hc.2
      ((he x (e x)).2 rfl) ((he y (e y)).2 rfl) k)
    (fun x => hM x (e x) ((he x (e x)).2 rfl)) H H' a d

end Conjugation

section Complexes

/-- With one generator and nothing counted the correction term is the degree of the generator. -/
theorem isTermOfComplexModTwo_single {G : Type} [Finite G] [Unique G] {c : G → G → ℤ → ZMod 2}
    (hc : ∀ x y n, c x y n = 0) (M : G → ℤ) (a d : ℚ) :
    IsTermOfComplexModTwo c M a d ↔ d = M default + a :=
  isTermOfComplexModTwo_iff.trans (isTowerBottom_iff_of_zero hc M a d)

/-- Value: one generator of degree `1 - 3/4` gives the correction term `1/4`, not `-1/4`, `7/4` or
`1`. -/
theorem isTermOfComplexModTwo_shifted (d : ℚ) :
    IsTermOfComplexModTwo (G := Unit) (fun _ _ _ => 0) (fun _ => 1) (-3 / 4) d ↔ d = 1 / 4 := by
  rw [isTermOfComplexModTwo_single fun _ _ _ => rfl]; norm_num

/-- So it does over the integers. -/
theorem isTermOfComplex_shifted (d : ℚ) :
    IsTermOfComplex (G := Unit) (fun _ _ _ => 0) (fun _ => 1) (-3 / 4) d ↔ d = 1 / 4 := by
  rw [isTermOfComplex_iff, IsTowerBottomIntegral, ← IsLevelTowerBottom,
    isTowerBottom_iff_of_zero fun _ _ _ => rfl]
  norm_num

/-- Value: as for the Brieskorn sphere `Σ(2, 3, 7)` let there be a tower from degree `0` and beside
it an arrow `[x, i] ↦ [y, i - 1]`, which leaves a class of degree `-1` in `HF⁺` that `π` does not
reach.  The correction term is `0`, not `-1`. -/
theorem isTermOfComplexModTwo_brieskorn (d : ℚ) :
    IsTermOfComplexModTwo (arrowCoeff (0 : Fin 3) 1 (1 : ZMod 2) 1) ![-1, 0, 0] 0 d ↔ d = 0 := by
  have h : IsLevelTowerBottom (arrowCoeff (0 : Fin 3) 1 (1 : ZMod 2) 1) ![-1, 0, 0] 0 0 := by
    simpa using isTowerBottom_arrow (x := (0 : Fin 3)) (y := 1) (z := 2) (m := (1 : ZMod 2))
      zero_le_one one_ne_zero (by decide) (by decide) (by decide) ![-1, 0, 0] (by decide) 0
  exact isTermOfComplexModTwo_iff.trans ⟨fun hd => hd.unique h, fun hd => hd ▸ h⟩

/-- Over the integers the class of degree `-1` has infinite order, and the correction term is `0`
all the same. -/
theorem isTermOfComplex_brieskorn :
    (∃ g ∈ levelPlusPiece (arrowCoeff (0 : Fin 3) 1 (1 : ℤ) 1) ![-1, 0, 0] (-1),
      ∀ r : ℤ, r ≠ 0 → Polynomial.C r • g ≠ 0) ∧
      ∀ d, IsTermOfComplex (arrowCoeff (0 : Fin 3) 1 (1 : ℤ) 1) ![-1, 0, 0] 0 d ↔ d = 0 := by
  classical
  have h : IsLevelTowerBottom (arrowCoeff (0 : Fin 3) 1 (1 : ℤ) 1) ![-1, 0, 0] 0 0 := by
    simpa using isTowerBottom_arrow (x := (0 : Fin 3)) (y := 1) (z := 2) (m := (1 : ℤ))
      zero_le_one one_ne_zero (by decide) (by decide) (by decide) ![-1, 0, 0] (by decide) 0
  refine ⟨?_, fun d => isTermOfComplex_iff.trans ⟨fun hd => hd.unique h, fun hd => hd ▸ h⟩⟩
  let i₀ : Flavour.plus.levels := ⟨0, le_refl (0 : ℤ)⟩
  have hz : levelDifferential (arrowCoeff (0 : Fin 3) 1 (1 : ℤ) 1) _ (Finsupp.single (0, i₀) 1) =
      0 := Finsupp.ext fun ⟨u, k⟩ => by
    have hk : (0 : ℤ) ≤ k := k.2
    rw [arrow_apply, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs
    · rw [Finsupp.single_eq_of_ne fun e => ?_, mul_zero]
      have := congrArg (fun p : Fin 3 × Flavour.plus.levels => (p.2 : ℤ)) e
      simp only [i₀] at this
      omega
    · rfl
  refine ⟨plusClass (commute_plus (arrow_neg _ _ _ zero_le_one)) _ hz, cycleClass_mem_piece _
    (Finsupp.single_mem_supported ℤ 1 (by simp [levelDegree, i₀])), fun r hr h0 => hr ?_⟩
  obtain ⟨u, hu⟩ := (C_smul_plusClass_eq_zero r).1 h0
  have := DFunLike.congr_fun hu (0, i₀)
  rw [arrow_apply, dif_neg fun h => absurd h.1 (by decide)] at this
  simpa using this.symm

/-- Values: the staircase on three generators has the correction term `-1`, and with the counts
transposed and the degrees negated, as for the reversed orientation, it has `1`. -/
theorem isTermOfComplexModTwo_staircase (d : ℚ) :
    (IsTermOfComplexModTwo (staircase (1 : ZMod 2)) ![1, 0, -1] 0 d ↔ d = -1) ∧
      (IsTermOfComplexModTwo (fun x y => staircase (1 : ZMod 2) y x) ![-1, 0, 1] 0 d ↔ d = 1) :=
  ⟨isTermOfComplexModTwo_iff.trans (isTowerBottomModTwo_staircase d),
    isTermOfComplexModTwo_iff.trans (isTowerBottomModTwo_staircase_transpose d)⟩

/-- Over the integers an arrow counted twice leaves a class of order two in the image of `π` in
degree `-1`; the correction term is the least degree of a class of infinite order, `1`. -/
theorem isTermOfComplex_torsion_below (d : ℚ) :
    IsTermOfComplex (fun x y => staircase (2 : ℤ) y x) ![-1, 0, 1] 0 d ↔ d = 1 :=
  isTermOfComplex_iff.trans (isLevelTowerBottom_doubled_staircase d)

/-- So it is with a class of order two in the image of `π` far below the tower. -/
theorem isTermOfComplex_torsion_far_below :
    (∃ g ∈ levelPlusPiece (arrowCoeff (0 : Fin 3) 1 (2 : ℤ) 0) ![-10, -11, 0] (-11),
      g ≠ 0 ∧ g ∈ levelInfinityImage (arrowCoeff (0 : Fin 3) 1 (2 : ℤ) 0)) ∧
      ∀ d, IsTermOfComplex (arrowCoeff (0 : Fin 3) 1 (2 : ℤ) 0) ![-10, -11, 0] (1 / 2) d ↔
        d = 1 / 2 :=
  ⟨isTowerBottom_torsion.2, fun _ => isTermOfComplex_iff.trans
    ⟨fun hd => hd.unique isTowerBottom_torsion.1, fun hd => hd ▸ isTowerBottom_torsion.1⟩⟩

/-- Equivalent systems of orientations are harmless: counts changed by signs at the generators have
the same correction term. -/
theorem isTermOfComplex_changeSigns {G : Type} [Finite G] {c : G → G → ℤ → ℤ} {M : G → ℤ}
    (H : GradedTower.IsGradedBy c M) (σ : G → ℤˣ) (a d : ℚ) :
    IsTermOfComplex (fun x y n => σ x * σ y * c x y n) M a d ↔ IsTermOfComplex c M a d := by
  rw [isTermOfComplex_iff, isTermOfComplex_iff]
  exact isLevelTowerBottom_gauge_iff (σ := σ) H
    ⟨fun x y n hn => by rw [H.eq_zero_of_neg x y n hn, mul_zero],
      fun x y n hn => H.degree_eq x y n (right_ne_zero_of_mul hn)⟩ (fun _ _ _ => rfl) a d

/-- Reversal: transposed counts with opposite degrees, those of the reversed manifold, have the
opposite correction term when the infinity complex is one tower: `d(-Y) = -d(Y)`. -/
theorem isTermOfComplex_transpose {G : Type} [Finite G] {c : G → G → ℤ → ℤ} {M : G → ℤ}
    (H : GradedTower.IsGradedBy c M) (h : HasOneTower c) {a d : ℚ} (hd : IsTermOfComplex c M a d) :
    IsTermOfComplex (fun x y => c y x) (fun x => -M x) (-a) (-d) :=
  isTermOfComplex_iff.2 <| h.2.elim fun e =>
    FloerTheory.MirrorSigns.isLevelTowerBottom_signedTranspose H h.1
      (FloerTheory.RationalTower.IsRationalTower.of_equiv H e) (fun _ => 1) (fun _ _ _ => by simp)
      (κ := 1) (fun _ _ _ _ => by simp) hd.1

/-- So it is over the field with two elements. -/
theorem isTermOfComplexModTwo_transpose {G : Type} [Finite G] {c : G → G → ℤ → ZMod 2} {M : G → ℤ}
    (H : GradedTower.IsGradedBy c M) (h : HasOneTower c) {a d : ℚ}
    (hd : IsTermOfComplexModTwo c M a d) :
    IsTermOfComplexModTwo (fun x y => c y x) (fun x => -M x) (-a) (-d) :=
  isTermOfComplexModTwo_iff.2 <| h.2.elim fun e =>
    GradedTower.isLevelTowerBottom_transpose H h.1 e hd.1

/-- Additivity: the complex of a connected sum is generated by pairs, of which one member moves
along each arrow, and the degrees add up.  When the infinity complexes of both summands are one
tower the correction terms add up: `d(Y # Y') = d(Y) + d(Y')`. -/
theorem isTermOfComplex_pairCounts {G G' : Type} [Finite G] [Finite G'] [DecidableEq G]
    [DecidableEq G'] {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ} {M : G → ℤ} {M' : G' → ℤ}
    (H : GradedTower.IsGradedBy c M) (H' : GradedTower.IsGradedBy c' M') (h : HasOneTower c)
    (h' : HasOneTower c') {a a' d d' : ℚ} (hd : IsTermOfComplex c M a d)
    (hd' : IsTermOfComplex c' M' a' d') :
    IsTermOfComplex (TensorTower.pairCounts M c c') (fun x => M x.1 + M' x.2) (a + a') (d + d') :=
  isTermOfComplex_iff.2 <| h.2.elim fun e => h'.2.elim fun e' =>
    TensorTower.isLevelTowerBottom_pairCounts_int H H' h.1 h'.1 e e' hd.1 hd'.1

/-- So they do over the field with two elements. -/
theorem isTermOfComplexModTwo_pairCounts {G G' : Type} [Finite G] [Finite G'] [DecidableEq G]
    [DecidableEq G'] {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2} {M : G → ℤ} {M' : G' → ℤ}
    (H : GradedTower.IsGradedBy c M) (H' : GradedTower.IsGradedBy c' M') (h : HasOneTower c)
    (h' : HasOneTower c') {a a' d d' : ℚ} (hd : IsTermOfComplexModTwo c M a d)
    (hd' : IsTermOfComplexModTwo c' M' a' d') :
    IsTermOfComplexModTwo (TensorTower.pairCounts M c c') (fun x => M x.1 + M' x.2) (a + a')
      (d + d') :=
  isTermOfComplexModTwo_iff.2 <| h.2.elim fun e => h'.2.elim fun e' =>
    TensorTower.isLevelTowerBottom_pairCounts H H' h.1 h'.1 e e' hd.1 hd'.1

end Complexes

section TwoWaves

open FloerTheory.GenusOneExample FurtherTheory FloerAnalysis.GradedTower
open FloerTheory.CorrectionTermTests (finsum_ite_single)

/-- On the diagram of the sphere with three generators `a`, `b`, `c` the degrees `1`, `0`, `-1`
follow index and multiplicity: each class from one to another has their difference as
`μ - 2 n_z`. -/
theorem sub_eq_index_sub_multiplicity_twoWaves (i j : Fin 3)
    (φ : WhitneyClass (torus (Set.range ∘ analyticDiagram.lower))
      (torus (Set.range ∘ analyticDiagram.upper)) (generator i).1 (generator j).1) (μ n : ℤ)
    (hμ : IsMaslovIndex (Set.range ∘ analyticDiagram.lower) (Set.range ∘ analyticDiagram.upper) φ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ analyticDiagram.lower)
      (Set.range ∘ analyticDiagram.upper) analyticDiagram.basepoint φ n) :
    (![1, 0, -1] : Fin 3 → ℤ) i - ![1, 0, -1] j = μ - 2 * n := by
  rw [(TrefoilDiagram.isMaslovIndex_iff φ μ).1 hμ,
    (TrefoilDiagram.multiplicity_wPoint_iff φ n).1 hn]
  fin_cases i <;> fin_cases j <;> simp [TrefoilDiagram.height]

/-- The counts behind the bottom modulo two on that diagram: every class from `b` to `c` has the
Maslov index one, its discs are counted as one, from `b` to `c` at the multiplicity zero of the
basepoint, and none is counted backwards. -/
theorem levelCount_twoWaves (s : Manifold.VectorFieldClass (𝓡 3) basedSphere.carrier) :
    let c := fun i j : Fin 3 =>
      countsModTwo (vertex Flavour.plus s).diagram (vertex Flavour.plus s).path s
        (spinGenerator Flavour.plus s i) (spinGenerator Flavour.plus s j)
    (∀ φ : WhitneyClass (torus (Set.range ∘ analyticDiagram.lower))
        (torus (Set.range ∘ analyticDiagram.upper)) (generator 1).1 (generator 2).1,
      IsMaslovIndex (Set.range ∘ analyticDiagram.lower) (Set.range ∘ analyticDiagram.upper) φ 1) ∧
      c 1 2 0 = 1 ∧ (∀ n ≠ 0, c 1 2 n = 0) ∧ ∀ n, c 2 1 n = 0 := by
  intro c
  have hc : ∀ i j n, c i j n = count Flavour.plus s i j n := fun _ _ _ => rfl
  refine ⟨fun φ => (TrefoilDiagram.isMaslovIndex_iff φ 1).2 rfl, ?_, fun n hn => ?_, fun n => ?_⟩
  · rw [hc, levelCount_vertex, if_pos ⟨rfl, rfl, rfl⟩]
  · rw [hc, levelCount_vertex, if_neg (fun h => hn h.2.2), if_neg]
    simp
  · rw [hc, levelCount_vertex, if_neg (by simp), if_neg (by simp)]

/-- Value: on that diagram a disc of index one runs from `b` to `c`, so the class of the lowest
generator `c`, of degree `-1`, is zero; the bottom is `1`, the degree of `a`. -/
theorem isTermOfComplexModTwo_twoWaves
    (s : Manifold.VectorFieldClass (𝓡 3) basedSphere.carrier) (d : ℚ) :
    IsTermOfComplexModTwo
        (fun i j : Fin 3 =>
          countsModTwo (vertex Flavour.plus s).diagram (vertex Flavour.plus s).path s
            (spinGenerator Flavour.plus s i) (spinGenerator Flavour.plus s j))
        ![1, 0, -1] 0 d ↔ d = 1 := by
  set c : Fin 3 → Fin 3 → ℤ → ZMod 2 := count Flavour.plus s with hc
  have hval := levelCount_vertex Flavour.plus s
  have H : IsGradedBy c ![1, 0, -1] := by
    refine ⟨fun i j n hn => ?_, fun i j n hne => ?_⟩
    · rw [hc, hval]
      split_ifs with h h' <;> first | rfl | omega
    · rw [hc, hval] at hne
      split_ifs at hne with h h'
      · obtain ⟨rfl, rfl, rfl⟩ := h; simp
      · obtain ⟨rfl, rfl, rfl⟩ := h'; simp
      · exact absurd rfl hne
  have hf : ∀ w : Fin 3 →₀ ZMod 2, foldedDifferential c w =
      Finsupp.single 2 (w 1) + Finsupp.single 0 (count Flavour.plus s 1 0 1 * w 1) := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' =>
      rw [map_add, hv, hv', Finsupp.add_apply, mul_add, Finsupp.single_add, Finsupp.single_add]
      abel
    | single x r =>
      ext y
      rw [foldedDifferential_single_apply, hc, finsum_congr (hval x y)]
      generalize count Flavour.plus s 1 0 1 = e
      fin_cases x <;> fin_cases y <;> simp [finsum_ite_single, mul_comm]
  have h : IsLevelTowerBottom c ![1, 0, -1] 0 1 := by
    refine (isLevelTowerBottom_iff H 0 1).2
      ⟨⟨1, ⟨Finsupp.single 0 1, by simp [hf], fun hmem => ?_⟩, by norm_num⟩, ?_⟩
    · obtain ⟨v, hv, _, ⟨u, rfl⟩, e⟩ := Submodule.mem_sup.1 hmem
      have h0 := DFunLike.congr_fun e 0
      have h2 := DFunLike.congr_fun e 2
      rw [hf, Finsupp.add_apply,
        (Finsupp.mem_supported' _ _).1 hv 0 (fun h => h (by simp))] at h0
      rw [hf, Finsupp.add_apply,
        (Finsupp.mem_supported' _ _).1 hv 2 (fun h => h (by simp))] at h2
      simp at h0 h2
      simp [h2] at h0
    · rintro q ⟨k, ⟨w, hw, hn⟩, rfl⟩
      by_contra hlt
      have hk : k ≤ 0 := by
        by_contra hk
        exact hlt (by
          have : ((1 : ℤ) : ℚ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
          push_cast at this
          linarith)
      have hw1 : w 1 = 0 := by simpa [hf] using DFunLike.congr_fun hw 2
      refine hn (Submodule.mem_sup.2 ⟨w - (Finsupp.single 2 (w 2) +
        Finsupp.single 0 (count Flavour.plus s 1 0 1 * w 2)),
        (Finsupp.mem_supported' _ _).2 fun x hx => ?_, _, ⟨Finsupp.single 1 (w 2), rfl⟩, ?_⟩)
      · have := (not_not.1 hx).2
        fin_cases x
        · simp at this; omega
        · simpa using hw1
        · simp
      · rw [hf]
        simp
  exact isTermOfComplexModTwo_iff.trans ⟨fun hd => IsLeast.unique hd h, fun hd => hd ▸ h⟩

end TwoWaves

section GenusOne

open StabilisationExample (stabilisedBase straightening)

/-- Value over the integers, without an absolute grading: the torus diagram of the sphere is one to
read the correction term from, and when its generator has the degree `q` the number read from it is
`q`; not `-q`, and not `q + 2`, where classes of infinite order in the image of `π` lie as well. -/
theorem isReadFrom_genusOne_iff {deg : DegreeFamily} {q : ℚ} (hq : ∀ x, deg stabilisedBase x = q)
    (d : ℚ) (t) : IsCorrectionTermDiagram stabilisedBase t ∧ HasSignedComplexes stabilisedBase t ∧
      (IsReadFrom deg stabilisedBase t d ↔ d = q) := by
  have h0 : CountsNothing stabilisedBase := ⟨gradingIndeterminacy_genusOne, fun x y φ h =>
    one_ne_zero (eq_zero_of_hasClassMaslovIndex_genusOne x y φ 1 h)⟩
  obtain ⟨w, hw⟩ := FingerSteps.exists_compatibleField_standard
  obtain ⟨x⟩ := nonempty_unique_genusOne
  have hx := FingerSteps.mem_spinGenerators (D := stabilisedBase)
    ⟨_, isCompatibleField_pushField straightening hw⟩ t x.default.1
  have hl : IsLiftedGrading deg stabilisedBase t (fun _ => 0) q :=
    ⟨isRelativeGrading_genusOne _ _, fun x _ => by rw [hq, Int.cast_zero, zero_add],
      hasTorsionChernClass_of_isRationalHomologySphere _
        Manifold3.RationalHomologySphereSanity.isRationalHomologySphere_sphere.1 t⟩
  refine ⟨⟨one_pos, StabilisedVertex.isAdmissibleFor _ t⟩, hasSignedComplexes_of_countsNothing h0 t,
    (isReadFrom_iff_of_countsNothing h0 hl).trans ?_⟩
  rw [show deg stabilisedBase = fun _ => q from funext hq, Set.Nonempty.image_const ⟨_, hx⟩]
  exact ⟨fun h => h.1, fun h => h ▸ isLeast_singleton⟩

end GenusOne

end CorrectionTermSanity

end FloerAnalysis

end
