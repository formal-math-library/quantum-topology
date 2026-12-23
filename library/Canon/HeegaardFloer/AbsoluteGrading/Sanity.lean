/-
Tests for the absolute grading.
-/
import Canon.FloerAnalysis.Naturality.TopGenerator
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.HeegaardFloer.AbsoluteGrading.Witnesses.LensDegree
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.LensValues
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram.Sanity
import Canon.HeegaardFloer.InfinityImage.Witnesses.TwoWaves
import Canon.HeegaardFloer.RelativeGrading.Sanity
import Canon.HeegaardFloer.TorsionStructure.Sanity
import Canon.HeegaardFloer.TwoHandleTriple.Sanity
import Canon.Lemmas.FloerAnalysis.Diagram.BigonClasses
import Canon.Lemmas.HeegaardFloer.CobordismMap.TriangleCount
import Canon.Lemmas.HeegaardFloer.GenusZeroPlusDegree
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.HeegaardFloer.RelativeGradings
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.StatementNotions.SignedPerturbation.PlaneStrips
import Canon.Models.FloerAnalysis.SineBigonGrading
import Canon.Models.FloerAnalysis.SphereCircleFingerData
import Canon.Models.FurtherNotions.AbsoluteGrading.SphereCircleDegree
import Canon.Lemmas.FloerAnalysis.Diagram.TorusSymmetries
import Canon.Lemmas.FloerAnalysis.SphereCircle.WaveDiagram
import Canon.Lemmas.HeegaardFloer.OneHandleGenerators
import Canon.Lemmas.FloerAnalysis.OneHandle.SphereFeet
import Canon.Models.RiemannSphereOnePoint

/-!
# Tests for the absolute grading

* A family is given by its values at the generators, which are free rational numbers.
* A lift gives the degrees; the wrong constant gives none, constant degrees on the diagram of the
  sphere with three generators have none, and there is none for a class on `S² × S¹` whose first
  Chern class is not torsion.  Between two generators a lift differs by `μ - 2 n` of a class joining
  them, and the degrees of generators of other structures are free.
* `U` lowers degrees by two.  On the diagram of genus zero of the sphere the degree `c` of the
  generator puts the bottom of `HF⁺` in degree zero exactly when `c = 0`.
* The relative gradings of all diagrams have a common lift.  It may be moved by a constant of its own
  on each diagram, and so may differ between two diagrams of one manifold.
* Invariant degrees give two diagrams of one manifold isomorphic graded homology.  They stay
  invariant when moved by one constant, but not by the number of generators of each diagram.
* A rational grading puts `μ - 2 n` degrees between two generators joined by a class.  Constant
  degrees are none, and a rational grading moved by a non-zero constant, or by the number of
  generators of each diagram, is none.
* The degrees are `(p - l²) / (4 p)` at the generators of lens spaces, for which the degrees of
  cobordisms suffice, `0` and `0`, `-1`, `-2` at those of two diagrams of genus one of the sphere,
  whole at every diagram of the sphere, and `1 / 2` and `-1 / 2` at the generators of `S² × S¹`.
* Degrees are kept by the identity of `HF⁺` and differ for two different bottoms.
* A rigid triangle with multiplicity `n` carries `[x, i]` to `[y, i - n]`, `r` degrees higher, and
  the map of `HF⁺` that counts such triangles is homogeneous of degree `r`.  The two sums of a
  generator with those of `S¹ × S²` lie around it as the corners of a bigon do in the relative
  grading.
* That the map of every cobordism has the degree `(c₁(s)² - 2 χ(W) - 3 σ(W)) / 4` is the theorem
  `FloerAnalysis.IsCobordismMap.shiftsDegree`.
* The degrees are those that the source constructs: a class of triangles that leads by a surgery on
  `n` components from the only generator of the three-sphere to `y` gives `y` the degree
  `(c₁² - 2 n - 3 σ) / 4 - μ + 2 m`, as for the lens spaces.
* That there is just one absolute grading is the theorem
  `AdditionalLemmas.AbsoluteGrading.exists_isAbsoluteGrading_and_eq`.
* For `-1` surgery on the unknot every class of triangles keeps the degree, from `0` to `0`.
* Of the two corners of a bigon with the basepoint outside the one it leads from is the top point
  and the other is not, and so for a meridian and a sine wave over it; disjoint circles have no top
  point.  The diagram of genus one of `S² × S¹` with two crossings is the sum of the diagram of
  genus zero of the sphere with `S¹ × S²`, and no diagram is such a sum of itself.  A sum has twice
  as many generators.  The map of the surfaces has to carry the basepoint to the basepoint and to
  keep the orientation, the handle has two feet, and it leaves out a connected set around both
  circles.
* On the diagram of genus one of `S² × S¹` with two crossings a reflection keeps no lower half, as it
  reverses the orientation, a quarter turn moves the lower circle, and the identity keeps the lower
  half exactly if the basepoints agree.
-/

noncomputable section

namespace FloerAnalysis.AbsoluteGradingSanity

open scoped Manifold ContDiff Polynomial
open Set
open HeegaardFloer HeegaardFloer.AnalyticDiagramSanity HeegaardFloer.RelativeGradingSanity FloerTheory

variable {ι : AngleTorus → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  (hι : IsCliffordEmbedding ι)

/-- The family with the degree `c` at every generator. -/
def constDegree (c : ℚ) : DegreeFamily := fun ⦃_⦄ _ _ _ _ _ ⦃_⦄ _ _ => c

/-- The class of the first field of the quaternion frame, to which the generator of the diagram of
genus zero belongs. -/
abbrev sphereClass :
    Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single

section Families

/-- Property: a family is given by its values at the generators of the diagrams. -/
theorem degreeFamily_ext {deg deg' : DegreeFamily}
    (h : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) (x : D.Generator),
      deg D x = deg' D x) : deg = deg' := by
  funext Y _ _ _ _ _ o D x
  exact h D x

/-- Example: any rational degrees of the generators of one diagram are those of a family. -/
theorem exists_degreeFamily_eq {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) (f : D.Generator → ℚ) :
    ∃ deg : DegreeFamily, deg D = f := by
  classical
  refine ⟨fun ⦃_⦄ _ _ _ _ _ ⦃_⦄ _ x' => if h : ∃ x : D.Generator, HEq x x' then f h.choose else 0,
    funext fun x => ?_⟩
  have h : ∃ x' : D.Generator, HEq x' x := ⟨x, HEq.rfl⟩
  exact (dif_pos h).trans (congrArg f (eq_of_heq h.choose_spec))

end Families

section Lifted

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- Example: the relative grading one and the constant `-1 / 2` give the generator of the diagram of
genus zero the degree one half. -/
theorem isLiftedGrading_sphereDiagram :
    IsLiftedGrading (constDegree (1 / 2)) SphereDiagram.analyticDiagram sphereClass (fun _ => 1)
      (-(1 / 2)) :=
  ⟨SphereDiagram.isRelativeGrading_analyticDiagram _ _, fun x _ => by norm_num [constDegree],
    TorsionStructureSanity.hasTorsionChernClass_sphere _⟩

/-- Example: every rational number is the degree of the generator of the diagram of genus zero in
some family. -/
theorem exists_isLiftedGrading_sphereDiagram (a : ℚ) : ∃ deg : DegreeFamily,
    IsLiftedGrading deg SphereDiagram.analyticDiagram sphereClass (fun _ => 0) a :=
  ⟨constDegree a, SphereDiagram.isRelativeGrading_analyticDiagram _ _,
    fun x _ => by simp [constDegree], TorsionStructureSanity.hasTorsionChernClass_sphere _⟩

/-- Non-example: with the constant `1 / 2` they are no lift of this degree. -/
theorem not_isLiftedGrading_sphereDiagram :
    ¬ IsLiftedGrading (constDegree (1 / 2)) SphereDiagram.analyticDiagram sphereClass (fun _ => 1)
      (1 / 2) := by
  rintro ⟨-, h, -⟩
  obtain ⟨x, hx⟩ := SphereDiagram.spinGenerators_nonempty
  have := h x hx
  norm_num [constDegree] at this

/-- Non-example: on the diagram of the sphere with three generators no lift has constant degrees. -/
theorem not_isLiftedGrading_constDegree (c : ℚ) (t M a) :
    ¬ IsLiftedGrading (constDegree c) GenusOneExample.analyticDiagram t M a := by
  intro h
  have hG : ∀ x, x ∈ GenusOneExample.analyticDiagram.spinGenerators t := fun x =>
    (Set.ext_iff.1 (GenusOneExample.spinGenerators_eq_univ t) x).2 trivial
  have h01 := (TwoWaves.degree_eq hG h.1 (TwoWaves.isRelativeGrading_degree _).2).1
  have h0 := h.2 _ (hG (GenusOneExample.generator 0))
  have h1 := h.2 _ (hG (GenusOneExample.generator 1))
  rw [h01] at h0
  simp only [constDegree] at h0 h1
  push_cast at h0
  linarith

/-- Example: some family lifts the relative gradings of all diagrams in all structures with torsion
first Chern class. -/
theorem exists_forall_isLiftedGrading : ∃ deg : DegreeFamily, ∀ {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
    (s : Manifold.VectorFieldClass (𝓡 3) Y),
    HasTorsionChernClass o s → ∃ M a, IsLiftedGrading deg D s M a :=
  ⟨fun ⦃_⦄ _ _ _ _ _ ⦃_⦄ D x => (FurtherNotions.RelativeGradings.exists_isRelativeGrading D).choose x,
    fun D _ hs => ⟨(FurtherNotions.RelativeGradings.exists_isRelativeGrading D).choose, 0,
      (FurtherNotions.RelativeGradings.exists_isRelativeGrading D).choose_spec _,
      fun _ _ => (add_zero _).symm, hs⟩⟩

/-- Value: where the grading has no indeterminacy, a class from `x` to `y` of index `μ` and
multiplicity `n` puts `x` in `μ - 2 n` degrees above `y`. -/
theorem deg_sub_of_class {deg : DegreeFamily} {D : AnalyticDiagram o}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {M : D.Generator → ℤ} {a : ℚ}
    (h : IsLiftedGrading deg D s M a) (h0 : D.gradingIndeterminacy (D.spinGenerators s) = 0)
    {x y : D.Generator} (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators s)
    (φ : WhitneyClass (torus.model SymmetricProductSpace.mk (range ∘ D.lower))
      (torus.model SymmetricProductSpace.mk (range ∘ D.upper)) (x : D.SymProduct) y)
    {μ n : ℤ} (hμ : HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) φ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint φ n) : deg D x - deg D y = ((μ - 2 * n : ℤ) : ℚ) := by
  have := h.1 x hx y hy φ μ n hμ hn
  rw [show gradingIndeterminacyModel SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
    D.basepoint (D.spinGenerators s) = 0 from h0, Nat.cast_zero] at this
  rw [Int.modEq_zero_iff] at this
  rw [h.2 x hx, h.2 y hy, ← this]
  push_cast
  ring

/-- Value: two generators of a lift differ in degree as in the relative grading, by a whole
number. -/
theorem deg_sub_eq {deg : DegreeFamily} {D : AnalyticDiagram o}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {M : D.Generator → ℤ} {a : ℚ}
    (h : IsLiftedGrading deg D s M a) {x y : D.Generator} (hx : x ∈ D.spinGenerators s)
    (hy : y ∈ D.spinGenerators s) : deg D x - deg D y = ((M x - M y : ℤ) : ℚ) := by
  rw [h.2 x hx, h.2 y hy]
  push_cast
  ring

/-- Property: only the degrees of the generators of the structure count. -/
theorem isLiftedGrading_congr {deg deg' : DegreeFamily} {D : AnalyticDiagram o}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {M : D.Generator → ℤ} {a : ℚ}
    (h : ∀ x ∈ D.spinGenerators s, deg D x = deg' D x) :
    IsLiftedGrading deg D s M a ↔ IsLiftedGrading deg' D s M a :=
  ⟨fun hd => ⟨hd.1, fun x hx => (h x hx).symm.trans (hd.2 x hx), hd.3⟩,
    fun hd => ⟨hd.1, fun x hx => (h x hx).trans (hd.2 x hx), hd.3⟩⟩

/-- Property: moving a whole number from the constant into the grading keeps a lift, for a
grading that stays relative. -/
theorem isLiftedGrading_shift {deg : DegreeFamily} {D : AnalyticDiagram o}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {M : D.Generator → ℤ} {a : ℚ}
    (h : IsLiftedGrading deg D s M a) (k : ℤ) :
    IsLiftedGrading deg D s (fun x => M x + k) (a - k) := by
  refine ⟨fun x hx y hy φ μ n hμ hn => ?_, fun x hx => ?_, h.3⟩
  · simpa using h.1 x hx y hy φ μ n hμ hn
  · rw [h.2 x hx]
    push_cast
    ring

end Lifted

section SphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Non-example: on a diagram of `S² × S¹` a relative grading of the generators of the class of the
radial field, whose first Chern class is not torsion, is the integer part of no lift. -/
theorem exists_isRelativeGrading_forall_not_isLiftedGrading :
    ∃ (D : AnalyticDiagram SphereCircleModel.orientation) (M : D.Generator → ℤ),
      D.IsRelativeGrading (D.spinGenerators SphereCircleModel.radialClass) M ∧
        ∀ deg a, ¬ IsLiftedGrading deg D SphereCircleModel.radialClass M a := by
  obtain ⟨M, hM⟩ := exists_isRelativeGrading
    (SphereCircleFinger.diagram SphereCircleFinger.inclusion_torusBasepoint_mem) _
  exact ⟨_, M, hM, fun _ _ h => TorsionStructureSanity.not_hasTorsionChernClass_radialClass h.3⟩

end SphereCircle

section Bottom

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- Property: `U` lowers degrees by two. -/
theorem hasPlusDegree_X_smul {deg : DegreeFamily} {D : AnalyticDiagram o}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {J : D.StructurePath} {q : ℚ}
    {h : D.homology J .plus (D.spinGenerators s)} (hq : HasPlusDegree deg D s J q h) :
    HasPlusDegree deg D s J (q - 2) ((Polynomial.X : (ZMod 2)[X]) • h) := by
  obtain ⟨M, a, k, hM, hh, rfl⟩ := hq
  exact ⟨M, a, k - 2, hM, X_smul_mem_homologyDegree J _ _ _ hh, by push_cast; ring⟩

/-- With degree `c` at the generators of a torsion structure, nothing counted and no indeterminacy,
the degrees with a non-zero class are `c + 2 i`, `i ≥ 0`. -/
theorem exists_ne_zero_hasPlusDegree_iff {D : AnalyticDiagram o}
    {t : Manifold.VectorFieldClass (𝓡 3) Y} {deg : DegreeFamily} {c : ℚ} (J : D.StructurePath)
    (hd : D.gradingIndeterminacy (D.spinGenerators t) = 0)
    (hcount : ∀ (x y : D.spinGenerators t) n, levelCount SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct) n = 0)
    (hne : (D.spinGenerators t).Nonempty)
    (h0 : D.IsRelativeGrading (D.spinGenerators t) fun _ => 0) (ht : HasTorsionChernClass o t)
    (hc : ∀ x, deg D x = c) (q : ℚ) :
    (∃ h, h ≠ 0 ∧ HasPlusDegree deg D t J q h) ↔ ∃ i : ℕ, q = c + 2 * i := by
  constructor
  · rintro ⟨h, hh0, M, a, k, hl, hh, rfl⟩
    obtain ⟨x, hx, i, rfl⟩ :=
      (exists_ne_zero_homologyDegree_iff D J hd hcount ⟨M, hl.1⟩ k).1 ⟨h, hh, hh0⟩
    have := hl.2 x hx
    rw [hc] at this
    exact ⟨i, by push_cast; linarith⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := hne
    have hl : IsLiftedGrading deg D t (fun _ => 0) c := ⟨h0, fun x _ => by simp [hc], ht⟩
    obtain ⟨h, hh, hh0⟩ :=
      (exists_ne_zero_homologyDegree_iff D J hd hcount ⟨fun _ => 0, hl.1⟩ (2 * i)).2
        ⟨x, hx, i, by simp⟩
    exact ⟨h, hh0, fun _ => 0, c, 2 * i, hl, hh, by push_cast; ring⟩

/-- The degrees of the non-zero classes on the diagram of genus zero. -/
theorem exists_ne_zero_hasPlusDegree_sphereDiagram_iff {deg : DegreeFamily} {c : ℚ}
    (hc : ∀ x, deg SphereDiagram.analyticDiagram x = c)
    (J : SphereDiagram.analyticDiagram.StructurePath) (q : ℚ) :
    (∃ h, h ≠ 0 ∧ HasPlusDegree deg SphereDiagram.analyticDiagram sphereClass J q h) ↔
      ∃ i : ℕ, q = c + 2 * i :=
  exists_ne_zero_hasPlusDegree_iff J (SphereDiagram.gradingIndeterminacy_analyticDiagram _)
    (fun x y => SphereDiagram.levelCount_analyticDiagram J x.1 y.1)
    SphereDiagram.spinGenerators_nonempty (SphereDiagram.isRelativeGrading_analyticDiagram _ _)
    (TorsionStructureSanity.hasTorsionChernClass_sphere _) hc q

/-- The degrees of the non-zero classes on the standard diagram of genus one. -/
theorem exists_ne_zero_hasPlusDegree_clifford_iff {deg : DegreeFamily}
    (x : (cliffordDiagram hι).Generator) (J : (cliffordDiagram hι).StructurePath) (q : ℚ) :
    (∃ h, h ≠ 0 ∧ HasPlusDegree deg (cliffordDiagram hι) sphereClass J q h) ↔
      ∃ i : ℕ, q = deg (cliffordDiagram hι) x + 2 * i := by
  obtain ⟨⟨hV⟩, hG⟩ := InvarianceSanity.spinGenerators_cliffordDiagram hι sphereClass
  exact exists_ne_zero_hasPlusDegree_iff J (gradingIndeterminacy_clifford hι _)
    (fun x y n => levelCount_eq_zero hι J x.1 y.1 n) ⟨x, hG.symm ▸ mem_univ _⟩
    (isRelativeGrading_clifford hι _ _) (TorsionStructureSanity.hasTorsionChernClass_sphere _)
    (fun y => by rw [hV.uniq y, hV.uniq x]) q

/-- The standard diagram of genus one is admissible. -/
theorem isAdmissibleFor_clifford : (cliffordDiagram hι).IsAdmissibleFor .plus sphereClass :=
  InvarianceSanity.isAdmissibleFor_of_eq_zero _ _ (periodicDomain_eq_zero_cliffordDiagram hι) .plus

/-- Value: the bottom is in degree zero exactly when the generator is. -/
theorem hasPlusBottomZero_sphereDiagram_iff (c : ℚ)
    (J : SphereDiagram.analyticDiagram.StructurePath) :
    HasPlusBottomZero (constDegree c) SphereDiagram.analyticDiagram sphereClass J ↔ c = 0 := by
  unfold HasPlusBottomZero
  rw [show {q : ℚ | ∃ h, h ≠ 0 ∧
      HasPlusDegree (constDegree c) SphereDiagram.analyticDiagram sphereClass J q h} =
    {q | ∃ i : ℕ, q = c + 2 * i} from Set.ext fun q =>
      exists_ne_zero_hasPlusDegree_sphereDiagram_iff (fun _ => rfl) J q]
  constructor
  · rintro ⟨⟨i, hi⟩, hlow⟩
    have := hlow ⟨0, (add_zero c).symm.trans (by simp)⟩
    have hi0 : (0 : ℚ) ≤ i := Nat.cast_nonneg i
    linarith
  · rintro rfl
    refine ⟨⟨0, by simp⟩, ?_⟩
    rintro q ⟨i, rfl⟩
    positivity

/-- Value: with the bottom of the sphere in degree zero so is the generator of the standard
diagram. -/
theorem deg_clifford_of_hasSphereBottomZero {deg : DegreeFamily} (h : HasSphereBottomZero deg)
    (x : (cliffordDiagram hι).Generator) : deg (cliffordDiagram hι) x = 0 := by
  obtain ⟨J, -, hb⟩ := exists_of_holdsForGenericPath _
    (h (cliffordDiagram hι) sphereClass one_pos (isAdmissibleFor_clifford hι))
  have key := exists_ne_zero_hasPlusDegree_clifford_iff (deg := deg) hι x J
  obtain ⟨i, hi⟩ := (key 0).1 hb.1
  have := hb.2 ((key _).2 ⟨0, rfl⟩)
  have hi0 : (0 : ℚ) ≤ i := Nat.cast_nonneg i
  push_cast at this
  linarith

/-- Non-example: in constant degree one the bottom of the sphere is not in degree zero. -/
theorem not_hasSphereBottomZero_constDegree_one : ¬ HasSphereBottomZero (constDegree 1) := by
  intro h
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  obtain ⟨hU⟩ := nonempty_unique_generator hι
  exact one_ne_zero (deg_clifford_of_hasSphereBottomZero hι h hU.default)

end Bottom

section Rational

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {deg : DegreeFamily}

/-- Value: a rational grading puts `μ - 2 n` degrees between two generators of a torsion structure
joined by a class of index `μ` and multiplicity `n`, where nothing is indeterminate. -/
theorem rationalGrading_sub_of_class (hdeg : IsRationalGrading deg) (D : AnalyticDiagram o)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (hg : 0 < D.genus) (hs : HasTorsionChernClass o s)
    (h0 : D.gradingIndeterminacy (D.spinGenerators s) = 0)
    {x y : D.Generator} (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators s)
    (φ : WhitneyClass (torus.model SymmetricProductSpace.mk (range ∘ D.lower))
      (torus.model SymmetricProductSpace.mk (range ∘ D.upper)) (x : D.SymProduct) y)
    {μ n : ℤ} (hμ : HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) φ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint φ n) : deg D x - deg D y = ((μ - 2 * n : ℤ) : ℚ) := by
  obtain ⟨M, a, hM⟩ := hdeg.lifts D s hg hs
  exact deg_sub_of_class hM h0 hx hy φ hμ hn

/-- Non-example: constant degrees are no rational grading, as they lift nothing on the diagram of
the sphere with three generators. -/
theorem not_isRationalGrading_constDegree (c : ℚ) : ¬ IsRationalGrading (constDegree c) := by
  intro h
  obtain ⟨M, a, hM⟩ := h.lifts GenusOneExample.analyticDiagram sphereClass Nat.one_pos
    (TorsionStructureSanity.hasTorsionChernClass_sphere _)
  exact not_isLiftedGrading_constDegree c _ _ _ hM

end Rational

section Invariant

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {deg : DegreeFamily}

/-- Property: for invariant degrees two diagrams of one manifold have isomorphic homology in each
degree. -/
theorem hasDegreeEquiv_of_diagrams [ConnectedSpace Y] (hdeg : HasInvariantDegrees deg)
    (D D' : AnalyticDiagram o) {s : Manifold.VectorFieldClass (𝓡 3) Y}
    (hs : HasTorsionChernClass o s) (hg : 0 < D.genus) (hg' : 0 < D'.genus)
    (hadm : D.IsAdmissibleFor .plus s) (hadm' : D'.IsAdmissibleFor .plus s) :
    D.HoldsForGenericPath fun J : D.StructurePath =>
      D'.HoldsForGenericPath fun J' : D'.StructurePath =>
        HasDegreeEquiv deg D s J deg D' s J' :=
  hdeg (Diffeomorph.refl (𝓡 3) Y ∞) s s D D'
    (Manifold.Orientation.Preserves.id o) (TorsionStructureSanity.isCarriedBy_id s) hs hg hg' hadm
    hadm'

/-- Degrees moved by a constant on a diagram move those of its homology. -/
theorem hasPlusDegree_add_iff {deg' : DegreeFamily} {D : AnalyticDiagram o}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {J : D.StructurePath} {c : ℚ}
    (hc : ∀ x, deg' D x = deg D x + c) (q : ℚ) (h : D.homology J .plus (D.spinGenerators s)) :
    HasPlusDegree deg' D s J q h ↔ HasPlusDegree deg D s J (q - c) h := by
  constructor
  · rintro ⟨M, a, k, hM, hh, rfl⟩
    refine ⟨M, a - c, k, ⟨hM.1, fun x hx => ?_, hM.3⟩, hh, by ring⟩
    linarith [hc x, hM.2 x hx]
  · rintro ⟨M, a, k, hM, hh, hq⟩
    refine ⟨M, a + c, k, ⟨hM.1, fun x hx => ?_, hM.3⟩, hh, by linarith⟩
    linarith [hc x, hM.2 x hx]

/-- Property: moved by one constant for all diagrams invariant degrees stay invariant. -/
theorem hasInvariantDegrees_add (hdeg : HasInvariantDegrees deg) (c : ℚ) :
    HasInvariantDegrees fun ⦃_⦄ _ _ _ _ _ ⦃_⦄ D x => deg D x + c := by
  intro Y _ _ _ _ _ _ Y' _ _ _ _ _ _ o o' Φ s s' D D' hΦ hs ht hg hg' ha ha'
  refine AnalyticDiagram.holdsForGenericPath_mono (hdeg Φ s s' D D' hΦ hs ht hg hg' ha ha')
    fun J hJ => AnalyticDiagram.holdsForGenericPath_mono hJ ?_
  rintro J' ⟨φ, hφ⟩
  exact ⟨φ, fun q h => (hasPlusDegree_add_iff (deg := deg) (fun _ => rfl) q h).trans
    ((hφ _ h).trans (hasPlusDegree_add_iff (deg := deg) (fun _ => rfl) q (φ h)).symm)⟩

end Invariant

section Absolute

variable {deg : DegreeFamily}

/-- Value: every absolute grading gives the generator of the standard diagram of the sphere degree
zero. -/
theorem deg_clifford_eq_zero (h : IsAbsoluteGrading deg) (x : (cliffordDiagram hι).Generator) :
    deg (cliffordDiagram hι) x = 0 :=
  deg_clifford_of_hasSphereBottomZero hι h.sphere x

/-- Value: in every absolute grading the non-zero classes of `HF⁺(S³)` have the degrees `0`, `2`,
`4` and so on. -/
theorem exists_ne_zero_hasPlusDegree_iff_of_isAbsoluteGrading (h : IsAbsoluteGrading deg)
    (J : (cliffordDiagram hι).StructurePath) (q : ℚ) :
    (∃ a, a ≠ 0 ∧ HasPlusDegree deg (cliffordDiagram hι) sphereClass J q a) ↔
      ∃ i : ℕ, q = 2 * i := by
  obtain ⟨hU⟩ := nonempty_unique_generator hι
  rw [exists_ne_zero_hasPlusDegree_clifford_iff hι hU.default J q, deg_clifford_eq_zero hι h]
  simp only [zero_add]

/-- Value: every absolute grading gives the three generators of the diagram of the sphere by a
circle and a wave the degrees `0`, `-1` and `-2`. -/
theorem deg_threeGenerators (h : IsAbsoluteGrading deg) (i : Fin 3) :
    deg GenusOneExample.analyticDiagram (GenusOneExample.generator i) = -(i : ℚ) := by
  obtain ⟨M, a, hM, ha⟩ := TwoWaves.exists_isLiftedGrading h sphereClass
  have hG : ∀ x, x ∈ GenusOneExample.analyticDiagram.spinGenerators sphereClass := fun x =>
    (Set.ext_iff.1 (GenusOneExample.spinGenerators_eq_univ _) x).2 trivial
  obtain ⟨h0, h1⟩ := TwoWaves.degree_eq hG hM.1 (TwoWaves.isRelativeGrading_degree _).2
  rw [hM.2 _ (hG _)]
  fin_cases i <;> simp_all <;> linarith

/-- Property: the degrees of the generators of the sphere are whole numbers. -/
theorem exists_int_deg_eq (h : IsAbsoluteGrading deg)
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (D : AnalyticDiagram o) {s} (hg : 0 < D.genus) (hadm : D.IsAdmissibleFor .plus s)
    {x : D.Generator} (hx : x ∈ D.spinGenerators s) : ∃ n : ℤ, deg D x = n := by
  obtain ⟨J, -, hb⟩ := exists_of_holdsForGenericPath _ (h.sphere D s hg hadm)
  obtain ⟨-, -, M, a, k, hM, -, hk⟩ := hb.1
  refine ⟨M x - k, ?_⟩
  rw [hM.2 x hx]
  push_cast
  linarith

/-- Property: the grading has no additive freedom: moved by a non-zero constant it is none. -/
theorem not_isAbsoluteGrading_add (h : IsAbsoluteGrading deg) {c : ℚ} (hc : c ≠ 0) :
    ¬ IsAbsoluteGrading (fun ⦃_⦄ _ _ _ _ _ ⦃_⦄ D x => deg D x + c) := by
  intro h'
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  obtain ⟨hU⟩ := nonempty_unique_generator hι
  have h1 := deg_clifford_eq_zero hι h' hU.default
  simp only [deg_clifford_eq_zero hι h hU.default, zero_add] at h1
  exact hc h1

section Surgery

open IsCobordismMap CorrectionTermSanity

variable {o₀ : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {deg : DegreeFamily}

/-- In the triple of a surgery on `n` components, from the diagram `D` of the three-sphere to `D'`,
a class of triangles of index `μ` and multiplicity `m` leads from `x` and the top generator to `y`;
the square of its first Chern class is `q`, and `σ` is the signature. -/
def LeadsBySurgery (D : AnalyticDiagram o₀) (D' : AnalyticDiagram o) (x : D.Generator)
    (y : D'.Generator) (n : ℕ) (μ m σ : ℤ) (q : ℚ) : Prop :=
  ∃ (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (h : D.genus + 1 - 1 = D'.genus + 1 - 1)
    (θ : D.SymProduct) (p : Fin (D.genus + 1 - 1) → D.Surface)
    (ψ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (torus (range ∘ pull e h D'.upper)) x.1 θ (SymmetricProductSpace.mk p)),
    HasSameLowerHalf D D' e ∧ SymmetricProductSpace.mk (fun i => e (p (Fin.cast h.symm i))) = y.1 ∧
      IsTwoHandleTriple D.lower D.upper (pull e h D'.upper) D.basepoint n ∧
      IsTopIntersectionPoint (range ∘ D.upper) (range ∘ pull e h D'.upper) D.basepoint θ ∧
      IsTriangleIndex (range ∘ D.lower) (range ∘ D.upper) (range ∘ pull e h D'.upper) ψ μ ∧
      IsTriangleMultiplicity D.basepoint ψ m ∧ HasTriangleChernSquare D.basepoint ψ q ∧
      IsTripleSignature D.lower D.upper (pull e h D'.upper) D.basepoint σ

/-- Property: an absolute grading has the degrees that the source constructs.  On a diagram of the
three-sphere where nothing is counted let the structure have just one generator; if a class of
triangles leads by a surgery on `n` components from it to `y`, then `y` has the degree
`(c₁² - 2 n - 3 σ) / 4 - μ + 2 m`. -/
theorem deg_of_leadsBySurgery (hdeg : IsAbsoluteGrading deg) {D : AnalyticDiagram o₀} {t}
    (hg : 0 < D.genus) (hD : D.IsAdmissibleFor .infinity t) (h0 : CountsNothing D) {x : D.Generator}
    (hx : ∀ z, z ∈ D.spinGenerators t ↔ z = x) {D' : AnalyticDiagram o}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (hs : HasTorsionChernClass o s) {y : D'.Generator}
    (hy : y ∈ D'.spinGenerators s) {n : ℕ} {μ m σ : ℤ} {q : ℚ}
    (h : LeadsBySurgery D D' x y n μ m σ q) : deg D' y = (q - 2 * n - 3 * σ) / 4 - μ + 2 * m := by
  obtain ⟨e, hd, θ, p, ψ, he, hp, hT, hθ, hμ, hm, hq, hσ⟩ := h
  have hz : deg D x = 0 := by
    obtain ⟨z, hz, hz0⟩ := (LensValues.isLeast_zero hdeg ⟨hg, hD⟩ h0).1
    rwa [(hx z).1 hz] at hz0
  have ht := hasTorsionChernClass_of_isRationalHomologySphere o₀
    Manifold3.RationalHomologySphereSanity.isRationalHomologySphere_sphere.1 t
  have key := hdeg.cobordisms.1 D D' t s e hd _ n x y θ p ψ _ _ ht hs ((hx x).2 rfl) hy hg he
    (fun _ _ => rfl) hp hT hθ ⟨μ, m, hμ, hm, rfl⟩ ⟨hT, q, σ, hq, hσ, rfl⟩
  rw [hz, sub_zero, triangleDegree] at key
  rw [key]
  push_cast
  ring

end Surgery

section Lens

open LensDiagram Manifold3

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- Value: every rational grading gives the generators of the lens space `L(p, 1)`, the quotient of
the three-sphere with its orientation, the degrees `(p - l²) / (4 p)` for the numbers
`l = 2 k + (p mod 2)` between `-p` and `p`. -/
theorem deg_lensGenerator {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {p : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} {o : Manifold.Orientation (𝓡 3) M}
    (hdeg : IsRationalGrading deg) (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) {k : ℤ}
    (h₁ : -(p + 1) ≤ 2 * k) (h₂ : 2 * k ≤ p) {s : Manifold.VectorFieldClass (𝓡 3) M}
    (hs : lensGenerator h hp ho k ∈ (lensDiagram h hp ho).spinGenerators s) :
    deg (lensDiagram h hp ho) (lensGenerator h hp ho k) =
      (p - (2 * k + p % 2 : ℤ) ^ 2) / (4 * p) :=
  LensDiagram.deg_lensGenerator hdeg.sphere hdeg.cobordisms h hp ho h₁ h₂ hs

open FramedUnknot in
/-- Value: the degrees of cobordisms alone, without a normalisation and without relative gradings,
put the generators of the lens space `L(p, 1)` by `(p - l²) / (4 p)` above that of the sphere, and
not below it. -/
theorem deg_lensGenerator_sub {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {p : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} {o : Manifold.Orientation (𝓡 3) M}
    (hc : HasCobordismDegrees deg) (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) {k : ℤ}
    (h₁ : -(p + 1) ≤ 2 * k) (h₂ : 2 * k ≤ p)
    {t : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (ht : sphereGenerator ∈ sphereDiagram.spinGenerators t) {s : Manifold.VectorFieldClass (𝓡 3) M}
    (hs : lensGenerator h hp ho k ∈ (lensDiagram h hp ho).spinGenerators s) :
    deg (lensDiagram h hp ho) (lensGenerator h hp ho k) - deg sphereDiagram sphereGenerator =
      (p - (2 * k + p % 2 : ℤ) ^ 2) / (4 * p) := by
  rw [hc.1 sphereDiagram (lensDiagram h hp ho) t s (Diffeomorph.refl 𝓘(ℝ, ℂ) AngleTorus ∞) rfl
    (FramedUnknot.curveC (-p)) 1 sphereGenerator (lensGenerator h hp ho k)
    (SymmetricProductSpace.mk fun _ => AngleTorus.proj ((Real.pi / 2 : ℝ) * Complex.I))
    (fun _ => lensPoint p k) (lensTriangle hp k) _ 0
    (TorsionStructureSanity.hasTorsionChernClass_sphere _)
    (hasTorsionChernClass_of_isRationalHomologySphere o (isRationalHomologySphere h hp) s) ht hs
    one_pos (hasSameLowerHalf h hp ho) (fun _ _ => rfl) rfl ((isTwoHandleTriple_iff _ _).2 rfl)
    (isTopIntersectionPoint (-p)) (hasShiftedIndex_zero hp h₁ h₂) (hasTriangleShift_lens hp h₁ h₂),
    triangleDegree, Int.cast_zero, sub_zero]

open FramedUnknot in
/-- Example: so the generators of the standard diagram of `L(p, 1)` are reached by surgery on one
unknot in the three-sphere, with the number `(p - l²) / (4 p)`. -/
theorem exists_leadsBySurgery_lens {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {p : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} {o : Manifold.Orientation (𝓡 3) M}
    (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) {k : ℤ}
    (h₁ : -(p + 1) ≤ 2 * k) (h₂ : 2 * k ≤ p) : ∃ (μ m σ : ℤ) (q : ℚ),
      LeadsBySurgery sphereDiagram (lensDiagram h hp ho) sphereGenerator (lensGenerator h hp ho k) 1
        μ m σ q ∧
      (q - 2 * (1 : ℕ) - 3 * σ) / 4 - μ + 2 * m = (p - (2 * k + p % 2 : ℤ) ^ 2) / (4 * p) := by
  obtain ⟨μ, m, hμ, hm, h0⟩ := hasShiftedIndex_zero hp h₁ h₂
  obtain ⟨hT, q, σ, hq, hσ, hr⟩ := hasTriangleShift_lens hp h₁ h₂
  refine ⟨μ, m, σ, q, ⟨Diffeomorph.refl 𝓘(ℝ, ℂ) AngleTorus ∞, rfl, _, _, lensTriangle hp k,
    hasSameLowerHalf h hp ho, rfl, hT, isTopIntersectionPoint (-p), hμ, hm, hq, hσ⟩, ?_⟩
  have h0' : (μ : ℚ) = 2 * m := by exact_mod_cast sub_eq_zero.1 h0.symm
  rw [hr, h0']
  ring

end Lens

section SphereCircle

open FurtherTheory.OrientationSystems.SphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Value: the map of the unknot with the framing zero lowers degrees by one half, so every absolute
grading gives the two crossings of the diagram of genus one of `S² × S¹` the degrees `1 / 2` and
`-1 / 2`, the first being that from which the bigons lead. -/
theorem deg_sphereCircle (hdeg : IsAbsoluteGrading deg) :
    deg (diagram SphereCircleFinger.inclusion_torusBasepoint_mem) (source _) = 1 / 2 ∧
      deg (diagram SphereCircleFinger.inclusion_torusBasepoint_mem) (target _) = -(1 / 2) :=
  (FurtherNotions.AbsoluteGrading.deg_sphereCircle hdeg.sphere hdeg.cobordisms _).imp id fun h => by
    rw [h]
    norm_num

/-- Property: these are the degrees that the sums of the generator of the three-sphere with those of
`S¹ × S²` have. -/
theorem range_deg_sphereCircle (hdeg : IsAbsoluteGrading deg) :
    range (deg (diagram SphereCircleFinger.inclusion_torusBasepoint_mem)) = oneHandleDegrees 0 := by
  obtain ⟨h₁, h₂⟩ := deg_sphereCircle hdeg
  refine Set.ext fun r => ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    rcases eq_source_or_eq_target _ x with rfl | rfl
    · exact Or.inl (h₁.trans (zero_add _).symm)
    · exact Or.inr (h₂.trans (zero_sub _).symm)
  · rintro (rfl | rfl)
    · exact ⟨_, h₁.trans (zero_add _).symm⟩
    · exact ⟨_, h₂.trans (zero_sub _).symm⟩

end SphereCircle

/-- `D'` is a diagram of the sum of the manifold of `D` with `S¹ × S²`, and `x₁` and `x₂` are the
two generators that add to the image of `x` one of the two points in which the new circles meet.
The three belong to structures with torsion first Chern classes. -/
def AreOneHandleSums {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
    (D : AnalyticDiagram o) (D' : AnalyticDiagram o') (x : D.Generator) (x₁ x₂ : D'.Generator) :
    Prop :=
  ∃ (s : Manifold.VectorFieldClass (𝓡 3) Y) (s' : Manifold.VectorFieldClass (𝓡 3) Y')
    (f : OpenPartialHomeomorph D.Surface D'.Surface) (a b : Fin (D'.genus + 1 - 1))
    (θ₁ θ₂ : D'.Surface), HasTorsionChernClass o s ∧ HasTorsionChernClass o' s' ∧
    IsOneHandleSum D D' f a b ∧ x ∈ D.spinGenerators s ∧ x₁ ∈ D'.spinGenerators s' ∧
    x₂ ∈ D'.spinGenerators s' ∧ θ₁ ≠ θ₂ ∧ {θ₁, θ₂} = range (D'.lower a) ∩ range (D'.upper b) ∧
    SymmetricProductSpace.points x₁.1 = θ₁ ::ₘ (SymmetricProductSpace.points x.1).map f ∧
    SymmetricProductSpace.points x₂.1 = θ₂ ::ₘ (SymmetricProductSpace.points x.1).map f

/-- Value: in an absolute grading the two sums of a generator with those of `S¹ × S²` differ by one
degree, around that of the generator. -/
theorem absoluteGrading_oneHandle {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
    (hdeg : IsAbsoluteGrading deg) {D : AnalyticDiagram o} {D' : AnalyticDiagram o'}
    (hg : 0 < D.genus) {x : D.Generator} {x₁ x₂ : D'.Generator}
    (hx : AreOneHandleSums D D' x x₁ x₂) :
    |deg D' x₁ - deg D' x₂| = 1 ∧ deg D' x₁ + deg D' x₂ = 2 * deg D x := by
  obtain ⟨s, s', f, a, b, θ₁, θ₂, hs, hs', hf, hx, hx₁, hx₂, hne, hθ, h₁, h₂⟩ := hx
  have h := hdeg.cobordisms.2 D D' s s' f a b x x₁ x₂ θ₁ θ₂ hs hs' hg hf hx hx₁ hx₂ hne hθ h₁ h₂
  simp only [oneHandleDegrees] at h
  rcases Set.pair_eq_pair_iff.1 h with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
    (rw [e₁, e₂]; constructor <;> ring_nf; norm_num)

open IsCobordismMap in
/-- The map `F` counts the triangles of a two-handle triple between the diagrams of `n` and `n'`
whose classes have the number `(c₁² - 2 χ - 3 σ) / 4 = r`. -/
def CountsTwoHandleTriangles {X X' : BasedThreeManifold} {t : X.SpinClass} {t' : X'.SpinClass}
    (n : FloerVertex X .plus t) (n' : FloerVertex X' .plus t') (r : ℚ)
    (F : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup) : Prop :=
  ∃ (e : n.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface)
    (hd : n.diagram.genus + 1 - 1 = n'.diagram.genus + 1 - 1) (k : ℕ),
    HasSameLowerHalf n.diagram n'.diagram e ∧
    IsTwoHandleTriple n.diagram.lower n.diagram.upper (pull e hd n'.diagram.upper)
      n.diagram.basepoint k ∧
    IsTriangleCount e (pull e hd n'.diagram.upper)
      (fun ψ => HasTriangleShift n.diagram.basepoint k ψ r) F

open IsCobordismMap in
/-- Property: the map of `HF⁺` that counts the triangles of a two-handle triple whose classes have
the number `r = (c₁² - 2 χ - 3 σ) / 4` is homogeneous of degree `r`. -/
theorem shiftsDegree_of_isTriangleCount (hdeg : IsAbsoluteGrading deg) {X X' : BasedThreeManifold}
    {t : X.SpinClass} {t' : X'.SpinClass} {n : FloerVertex X .plus t} {n' : FloerVertex X' .plus t'}
    (ht : HasTorsionChernClass X.orientation t) (ht' : HasTorsionChernClass X'.orientation t')
    (hn : 0 < n.diagram.genus) (hn' : 0 < n'.diagram.genus)
    (h0 : n.diagram.gradingIndeterminacy (n.diagram.spinGenerators t) = 0) {r : ℚ}
    {F : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup} (hF : CountsTwoHandleTriangles n n' r F) :
    ShiftsDegree deg F r := by
  obtain ⟨e, hd, k, he, hT, hF⟩ := hF
  exact hF.shiftsDegree hdeg.cobordisms ht ht' hn h0 (hdeg.lifts _ _ hn' ht') he hT fun _ h => h

end Absolute

section Equiv

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- Example: the identity keeps the degrees. -/
theorem hasDegreeEquiv_refl (deg : DegreeFamily) (D : AnalyticDiagram o)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) (J : D.StructurePath) :
    HasDegreeEquiv deg D s J deg D s J :=
  ⟨LinearEquiv.refl _ _, fun _ _ => Iff.rfl⟩

/-- Non-example: degree zero and degree one at the generator of the diagram of genus zero are
kept by no isomorphism. -/
theorem not_hasDegreeEquiv_sphereDiagram (J : SphereDiagram.analyticDiagram.StructurePath) :
    ¬ HasDegreeEquiv (constDegree 0) SphereDiagram.analyticDiagram sphereClass J
      (constDegree 1) SphereDiagram.analyticDiagram sphereClass J := by
  rintro ⟨φ, hφ⟩
  obtain ⟨h, h0, hh⟩ := (exists_ne_zero_hasPlusDegree_sphereDiagram_iff (deg := constDegree 0)
    (c := 0) (fun _ => rfl) J 0).2 ⟨0, by simp⟩
  obtain ⟨i, hi⟩ := (exists_ne_zero_hasPlusDegree_sphereDiagram_iff (deg := constDegree 1)
    (c := 1) (fun _ => rfl) J 0).1 ⟨φ h, by simpa using h0, (hφ 0 h).1 hh⟩
  have : (0 : ℚ) ≤ i := Nat.cast_nonneg i
  linarith

end Equiv

section Cobordisms

/-- Value: a rigid triangle of multiplicity `n` carries `[x, i]` to `[y, i - n]`, which is `r`
degrees higher. -/
theorem degree_of_rigid_triangle {r d d' : ℚ} {n : ℤ} (i : ℤ)
    (h : d' - d = triangleDegree r (0 - 2 * n)) :
    (d' + 2 * ((i - n : ℤ) : ℚ)) - (d + 2 * (i : ℚ)) = r := by
  simp only [triangleDegree] at h
  push_cast at h ⊢
  linarith

open BigonSymmetric Complex in
/-- Value: two circles that meet twice, with the basepoint outside their bigon, give `S¹ × S²`.
When a relative grading of the two corners is moved so that `q` is in the middle, they have the
degrees of the sums with a generator of degree `q`. -/
theorem oneHandleDegrees_eq_range {M : Gen → ℤ} {a q : ℚ}
    (hM : ∀ (x y : Gen) (φ : WhitneyClass (torus axisCurve) (torus circleCurve)
      (x : SymmetricProductSpace ℂ 1) y) (μ n : ℤ), IsMaslovIndex axisCurve circleCurve φ μ →
      HasClassMultiplicity SymmetricProductSpace.mk axisCurve circleCurve (2 * I) φ n →
        M x - M y = μ - 2 * n)
    (hq : (M minusGen + a) + (M plusGen + a) = 2 * q) :
    oneHandleDegrees q = range fun x => M x + a := by
  obtain ⟨φ, μ, n, hμ, hn⟩ := exists_class (z := 2 * I) (by simp) (by norm_num) minusGen plusGen
  have h := hM _ _ φ μ n hμ hn
  rw [multiplicity_eq_off (Or.inr ⟨by norm_num, by norm_num⟩) _ _ φ n hn, maslov_eq _ _ φ μ hμ] at h
  have h' : (M minusGen : ℚ) = M plusGen + 1 := by
    simp at h
    exact_mod_cast (by linarith : M minusGen = M plusGen + 1)
  have hu : q + 1 / 2 = M minusGen + a := by linarith
  have hl : q - 1 / 2 = M plusGen + a := by linarith
  refine Set.ext fun r => ⟨?_, ?_⟩
  · rintro (rfl | rfl)
    exacts [⟨_, hu.symm⟩, ⟨_, hl.symm⟩]
  · rintro ⟨x, rfl⟩
    rcases eq_minusGen_or_eq_plusGen x with rfl | rfl
    exacts [Or.inl hu.symm, Or.inr hl.symm]

/-- Example: the real axis and the unit circle meet twice. -/
theorem meetTwice_axis_circle : MeetTwice {w : ℂ | w.im = 0} (Metric.sphere 0 1) := by
  have h : {w : ℂ | w.im = 0} ∩ Metric.sphere 0 1 = {-1, 1} := Set.ext fun w => by
    constructor
    · rintro ⟨hi : w.im = 0, hn⟩
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg w) zero_le_one, Complex.sq_norm,
        Complex.normSq_apply, hi] at hn
      simp only [mul_zero, add_zero, one_pow] at hn
      rcases mul_self_eq_one_iff.1 hn with e | e
      · exact Or.inr (Complex.ext (by simpa using e) (by simpa using hi))
      · exact Or.inl (Complex.ext (by simpa using e) (by simpa using hi))
    · rintro (rfl | rfl) <;> simp
  rw [MeetTwice, h, ncard_pair]
  intro e
  norm_num [Complex.ext_iff] at e

/-- Value: for `-1` surgery on the unknot every class of triangles keeps the degree, as the
generators at both ends are the bottom of `HF⁺(S³)`. -/
theorem triangleDegree_minusOneSurgery
    (ψ : TriangleClass (torus (range ∘ ScaledTriangle.curveA))
      (torus (range ∘ ScaledTriangle.curveB)) (torus (range ∘ ScaledTriangle.curveC))
      (TriangleModel.torusPt 0) (TriangleModel.torusPt (Real.pi * Complex.I))
      (TriangleModel.torusPt Real.pi))
    {r : ℚ} {F : ℤ} (hr : HasTriangleShift TorusTriple.basepoint 1 ψ r)
    (hF : HasShiftedIndex TorusTriple.basepoint ψ F) : triangleDegree r F = 0 := by
  rw [triangleDegree, TwoHandleTripleSanity.shift_eq_shiftedIndex ψ hr hF, sub_self]

open BigonSymmetric Complex in
/-- Example: with the basepoint outside the bigon of the axis and the circle, its corner `-1` is
the top point. -/
theorem isTopIntersectionPoint_minusGen :
    IsTopIntersectionPoint axisCurve circleCurve (2 * I) minusGen.1 := by
  refine ⟨minusGen.2, fun θ' hθ' => ?_⟩
  obtain ⟨φ, μ, n, hμ, hn⟩ := exists_class (z := 2 * I) (by simp) (by norm_num) minusGen ⟨θ', hθ'⟩
  refine ⟨φ, μ, n, hμ, hn, ?_⟩
  simp only [degreeDrop]
  rw [maslov_eq minusGen ⟨θ', hθ'⟩ φ μ hμ,
    multiplicity_eq_off (Or.inr ⟨by norm_num, by norm_num⟩) minusGen ⟨θ', hθ'⟩ φ n hn]
  rcases eq_minusGen_or_eq_plusGen ⟨θ', hθ'⟩ with h | h <;> simp [h]

open BigonSymmetric Complex in
/-- Non-example: the corner `1` is not. -/
theorem not_isTopIntersectionPoint_plusGen :
    ¬ IsTopIntersectionPoint axisCurve circleCurve (2 * I) plusGen.1 := by
  rintro ⟨-, h⟩
  obtain ⟨φ, μ, n, hμ, hn, hle⟩ := h minusGen.1 minusGen.2
  simp only [degreeDrop] at hle
  rw [maslov_eq plusGen minusGen φ μ hμ,
    multiplicity_eq_off (Or.inr ⟨by norm_num, by norm_num⟩) plusGen minusGen φ n hn] at hle
  simp at hle

open BigonSymmetric Complex in
/-- Value: the bigon of the axis and the circle leads one degree up when the basepoint lies in it
and one degree down when it lies outside. -/
theorem degreeDrop_bigon {z : ℂ} (hz : z ∉ ⋃ i, axisCurve i ∪ circleCurve i)
    {φ : WhitneyClass (torus axisCurve) (torus circleCurve) (minusGen : SymmetricProductSpace ℂ 1)
      plusGen} {μ n : ℤ} (hμ : IsMaslovIndex axisCurve circleCurve φ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk axisCurve circleCurve z φ n) :
    degreeDrop μ n = if ‖z‖ < 1 ∧ 0 < z.im then -1 else 1 := by
  rw [maslov_eq minusGen plusGen φ μ hμ, StatementNotions.PlaneStrips.multiplicity_eq hz hn]
  split_ifs <;> simp [degreeDrop]

/-- Property: in a degree of the torsion generators the top point lies highest. -/
theorem le_of_isTopIntersectionPoint {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {b c : Fin d → Set S} {z : S}
    {M : ↥(torus b ∩ torus c) → ℤ} (hM : IsTorsionDegree b c z M)
    {θ θ' : ↥(torus b ∩ torus c)} (ht : IsTorsionGenerator b c z θ)
    (ht' : IsTorsionGenerator b c z θ') (hθ : IsTopIntersectionPoint b c z θ.1) : M θ' ≤ M θ := by
  obtain ⟨φ, μ, n, hμ, hn, hle⟩ := hθ.2 θ'.1 θ'.2
  have := hM θ θ' ht ht' φ μ n hμ hn
  simp only [degreeDrop] at hle
  omega

open SineBigon in
/-- Example: of a meridian and a sine wave over it, with the basepoint off their bigons, the upper
crossing is the top point. -/
theorem isTopIntersectionPoint_upperGen :
    IsTopIntersectionPoint (range ∘ TorusSlopes.flat) (range ∘ wave 1) outerPoint upperGen.1 := by
  refine ⟨upperGen.2, fun θ' hθ' => ?_⟩
  obtain ⟨φ, μ, n, hμ, hn⟩ := exists_class_outerPoint upperGen ⟨θ', hθ'⟩
  refine ⟨φ, μ, n, hμ, hn, ?_⟩
  simp only [degreeDrop]
  rw [(isMaslovIndex_iff_height upperGen ⟨θ', hθ'⟩ φ μ).1 hμ,
    multiplicity_outerPoint_eq_zero upperGen ⟨θ', hθ'⟩ φ hn]
  rcases eq_upperGen_or_eq_lowerGen ⟨θ', hθ'⟩ with h | h <;> simp [h]

open SineBigon in
/-- Non-example: the lower crossing is not. -/
theorem not_isTopIntersectionPoint_lowerGen :
    ¬ IsTopIntersectionPoint (range ∘ TorusSlopes.flat) (range ∘ wave 1) outerPoint lowerGen.1 := by
  rintro ⟨-, h⟩
  obtain ⟨φ, μ, n, hμ, hn, hle⟩ := h upperGen.1 upperGen.2
  simp only [degreeDrop] at hle
  rw [(isMaslovIndex_iff_height lowerGen upperGen φ μ).1 hμ,
    multiplicity_outerPoint_eq_zero lowerGen upperGen φ hn] at hle
  simp at hle

/-- Value: two disjoint circles have no top point. -/
theorem not_isTopIntersectionPoint_of_disjoint (z : ℂ) (θ : SymmetricProductSpace ℂ 1) :
    ¬ IsTopIntersectionPoint (fun _ => Metric.sphere (0 : ℂ) 1) (fun _ => Metric.sphere 0 2)
      z θ := by
  rintro ⟨⟨⟨p, hp, rfl⟩, q, hq, h⟩, -⟩
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 h.symm
  have h1 := mem_sphere_zero_iff_norm.1 (hp (σ 0))
  have h2 := mem_sphere_zero_iff_norm.1 (hq 0)
  simp [h1] at h2

section OneHandle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold
open Canon.Models.RiemannSphereOnePoint

open SphereCircleFinger in
/-- Example: the diagram of genus one of `S² × S¹` with two crossings is the sum of the diagram of
genus zero of the sphere with `S¹ × S²`. -/
theorem isOneHandleSum_sphere :
    IsOneHandleSum SphereDiagram.analyticDiagram (diagram inclusion_torusBasepoint_mem)
      OneHandleAnnulus.annulus (0 : Fin 1) (0 : Fin 1) := by
  have hπ := Real.pi_gt_three
  have hhalf : half ≠ 1 := fun h => by
    have := eq_of_exp_eq (y := 0) (h.trans Circle.exp_zero.symm)
      (by rw [sub_zero, abs_of_pos Real.pi_pos]; linarith)
    linarith
  have hflat : range (lowerCurve 0) = {p : AngleTorus | p.2 = 1} := Set.ext fun p =>
    ⟨fun ⟨u, hu⟩ => hu ▸ rfl, fun h => ⟨p.1 * half, Prod.ext
      (show p.1 * half * half = p.1 by rw [mul_assoc, half_mul_half, mul_one]) h.symm⟩⟩
  have hwave : range (upperCurve 0) = {p : AngleTorus | p.2 = Circle.exp ((p.1 : ℂ).im)} :=
    Set.ext fun p => ⟨fun ⟨u, hu⟩ => by
      subst hu
      exact congrArg Circle.exp (one_mul _),
      fun h => ⟨p.1 * half, Prod.ext
        (show p.1 * half * half = p.1 by rw [mul_assoc, half_mul_half, mul_one])
        (show Circle.exp (1 * ((p.1 * half * half : Circle) : ℂ).im) = p.2 by
          rw [mul_assoc, half_mul_half, mul_one, one_mul]; exact h.symm)⟩⟩
  have hband : range (lowerCurve 0) ∪ range (upperCurve 0) ⊆ OneHandleAnnulus.band := by
    rintro ⟨u, v⟩ (h | h)
    · rw [hflat] at h
      rw [show (u, v) = AngleTorus.mk u (Circle.exp 0) from
        Prod.ext rfl (h.trans Circle.exp_zero.symm)]
      exact OneHandleAnnulus.mk_exp_mem_band u (by norm_num)
    · rw [hwave] at h
      rw [show (u, v) = AngleTorus.mk u (Circle.exp (u : ℂ).im) from Prod.ext rfl h]
      exact OneHandleAnnulus.mk_exp_mem_band u
        (abs_le.1 ((Complex.abs_im_le_norm _).trans (Circle.norm_coe u).le))
  have hconn : ∀ x : OnePoint ℂ, x ∈ connectedComponentIn
      (Manifold3.circleSet SphereDiagram.analyticDiagram.lower ∪
        Manifold3.circleSet SphereDiagram.analyticDiagram.upper)ᶜ
      SphereDiagram.analyticDiagram.basepoint := fun x => by
    have hu : (Manifold3.circleSet SphereDiagram.analyticDiagram.lower ∪
        Manifold3.circleSet SphereDiagram.analyticDiagram.upper)ᶜ = univ :=
      eq_univ_of_forall fun y hy => by
        rcases hy with h | h <;> obtain ⟨i, -⟩ := mem_iUnion.1 h <;> exact i.elim0
    rw [hu, connectedComponentIn_univ]
    exact (connectedComponent_sphere _).symm ▸ mem_univ x
  refine ⟨rfl, ?_, ⟨fun p => AngleTorus.mk (p.2 * half) (Circle.exp ((p.1 : ℝ) *
      ((p.2 * half : Circle) : ℂ).im)), ?_, fun u => ?_, ?_, ?_, fun p => ?_⟩,
    ⟨OnePoint.infty, ((1 : ℂ) : OnePoint ℂ), OneHandleAnnulus.band, OnePoint.infty_ne_coe _,
      ?_, ?_, OneHandleAnnulus.isCompact_band, OneHandleAnnulus.isConnected_band, hband, rfl,
      rfl⟩, ?_, ?_, OneHandleAnnulus.contMDiffOn_annulus,
    OneHandleAnnulus.contMDiffOn_annulus_symm, fun x => OneHandleAnnulus.det_mfderiv_annulus_pos,
    ?_, ?_⟩
  · show (range (lowerCurve 0) ∩ range (upperCurve 0)).ncard = 2
    rw [show range (lowerCurve 0) ∩ range (upperCurve 0) =
      {AngleTorus.mk 1 1, AngleTorus.mk half 1} from Set.ext fun p => ?_,
      ncard_pair (α := AngleTorus) (a := AngleTorus.mk 1 1) (b := AngleTorus.mk half 1)
        fun h => hhalf (congrArg Prod.fst h).symm]
    rw [hflat, hwave]
    constructor
    · rintro ⟨h2, h1⟩
      have h1' : Circle.exp (p.1 : ℂ).im = 1 := h1.symm.trans h2
      have him : ((p.1 : ℂ)).im = 0 := eq_of_exp_eq (y := 0) (h1'.trans Circle.exp_zero.symm) (by
        rw [sub_zero]
        linarith [(Complex.abs_im_le_norm (p.1 : ℂ)).trans (Circle.norm_coe p.1).le])
      have hsq : (p.1 : ℂ).re * (p.1 : ℂ).re = 1 := by
        have h := Circle.normSq_coe p.1
        rw [Complex.normSq_apply, him] at h
        linarith
      rcases mul_self_eq_one_iff.1 hsq with h | h
      · have e : p.1 = 1 := Circle.ext (Complex.ext (by simpa using h) (by simpa using him))
        exact Or.inl (Prod.ext e h2)
      · have e : p.1 = half := Circle.ext (by
          rw [coe_half]
          exact Complex.ext (by simpa using h) (by simpa using him))
        exact Or.inr (Prod.ext e h2)
    · rintro (rfl | rfl)
      · exact ⟨rfl, show (1 : Circle) = Circle.exp ((1 : Circle) : ℂ).im by simp⟩
      · exact ⟨rfl, show (1 : Circle) = Circle.exp ((half : Circle) : ℂ).im by simp⟩
  · exact AngleTorus.continuous_mk (continuous_snd.mul continuous_const)
      (Circle.exp.continuous.comp ((continuous_subtype_val.comp continuous_fst).mul
        (Complex.continuous_im.comp (continuous_subtype_val.comp
          (continuous_snd.mul continuous_const)))))
  · simp [AngleTorus.mk]
    rfl
  · intro u v h
    exact mul_right_cancel (congrArg Prod.fst h)
  · show range _ = range (upperCurve 0)
    refine congrArg range (funext fun u => ?_)
    simp [upperCurve, SineBigon.wave]
  · have he : ∀ (v : Fin 1 → Circle → AngleTorus), otherCircles v ∅ (0 : Fin 1) = ∅ := fun v =>
      FramedUnknot.otherCircles_fin_one v ∅ 0
    rintro (h | h)
    · have h2 : Circle.exp ((p.1 : ℝ) * ((p.2 * half : Circle) : ℂ).im) = half :=
        congrArg Prod.snd h
      have hb : |(p.1 : ℝ) * ((p.2 * half : Circle) : ℂ).im| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg p.1.2.1]
        exact mul_le_one₀ p.1.2.2 (abs_nonneg _)
          ((Complex.abs_im_le_norm _).trans (Circle.norm_coe _).le)
      obtain ⟨hl, hr⟩ := abs_le.1 hb
      have := eq_of_exp_eq h2 (by rw [abs_lt]; constructor <;> linarith)
      linarith
    · rcases h with h | h <;> exact Set.notMem_empty _ ((he _).le h)
  all_goals first
    | (rintro (h | h)
       · exact OnePoint.coe_ne_infty _ h
       · exact zero_ne_one (OnePoint.coe_eq_coe.1 h))
    | exact OneHandleAnnulus.annulus_zero
    | exact hconn _
    | (ext A
       simp only [mem_range, Function.comp_apply, mem_insert_iff]
       constructor
       · rintro ⟨i, rfl⟩
         exact Or.inl (by rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) i 0])
       · rintro (rfl | ⟨i, -⟩)
         · exact ⟨(0 : Fin 1), rfl⟩
         · exact i.elim0)

end OneHandle

/-- Non-example: no diagram is the sum of itself with `S¹ × S²`. -/
theorem not_isOneHandleSum_self {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
    (f : OpenPartialHomeomorph D.Surface D.Surface) (a b : Fin (D.genus + 1 - 1)) :
    ¬ IsOneHandleSum D D f a b := fun h => by
  have := h.1
  omega

/-- Value: the sum of a diagram with the diagram of `S¹ × S²` has twice as many generators. -/
theorem card_generator_of_isOneHandleSum {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
    {D : AnalyticDiagram o} {D' : AnalyticDiagram o'}
    {f : OpenPartialHomeomorph D.Surface D'.Surface} {a b : Fin (D'.genus + 1 - 1)}
    (h : IsOneHandleSum D D' f a b) : Nat.card D'.Generator = 2 * Nat.card D.Generator :=
  h.card_generator

section Feet

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold
open OneHandleAnnulus

/-- Value: the sphere less two points, as the torus less a band around the two circles, makes the
diagram of `S² × S¹` the sum for the one basepoint to which it carries that of the sphere. -/
theorem isOneHandleSum_annulus_iff {z : AngleTorus} (hz : z ∉ band) :
    IsOneHandleSum SphereDiagram.analyticDiagram (waveDiagram hz) annulus (0 : Fin 1) (0 : Fin 1) ↔
      z = centre := by
  have h0 : annulus ((0 : ℂ) : OnePoint ℂ) = centre := annulus_zero
  constructor
  · rintro ⟨-, -, -, -, -, h, -⟩
    exact (h0.symm.trans h).symm
  · rintro rfl
    have hs : ((0 : ℂ) : OnePoint ℂ) ∉ ({OnePoint.infty, ((1 : ℂ) : OnePoint ℂ)} : Set _) := by
      simp
    exact ⟨rfl, ncard_curves, exists_homotopy hz, ⟨OnePoint.infty, ((1 : ℂ) : OnePoint ℂ), band,
      OnePoint.infty_ne_coe _, mem_region _ _ _ _, mem_region _ _ _ _, isCompact_band,
      isConnected_band, curves_subset_band, rfl, rfl⟩, hs, h0, contMDiffOn_annulus,
      contMDiffOn_annulus_symm, fun _ => det_mfderiv_annulus_pos, range_circles _ _ _,
      range_circles _ _ _⟩

/-- Non-example: the reflected annulus turns the orientation round. -/
theorem not_isOneHandleSum_reflected : ¬ IsOneHandleSum SphereDiagram.analyticDiagram
    (waveDiagram centre_notMem_band) reflected (0 : Fin 1) (0 : Fin 1) := by
  rintro ⟨-, -, -, -, h, -, -, -, hd, -⟩
  exact (hd _ h).not_gt (smooth_reflected h).2

/-- Non-example: the handle may not run over the two circles. -/
theorem not_isOneHandleSum_pushed : ¬ IsOneHandleSum SphereDiagram.analyticDiagram
    (waveDiagram pushedCentre_notMem_band) pushed (0 : Fin 1) (0 : Fin 1) := by
  rintro ⟨-, -, -, ⟨p, q, K, -, -, -, -, -, hK, -, ht⟩, -⟩
  obtain ⟨K', -, -, ht', h1⟩ := exists_pushed_target
  rw [compl_injective (ht.symm.trans ht')] at hK
  exact h1 (hK (Or.inl ⟨SphereCircleWaves.half, by
    show AngleTorus.mk _ _ = _
    simp [SphereCircleWaves.half_mul_half]⟩))

/-- Non-example: a handle has two feet. -/
theorem not_isOneHandleSum_square : ¬ IsOneHandleSum SphereDiagram.analyticDiagram
    (waveDiagram centre_notMem_band) square (0 : Fin 1) (0 : Fin 1) := by
  rintro ⟨-, -, -, ⟨p, q, K, hpq, -, -, -, -, -, hs, -⟩, -⟩
  have h : ({OnePoint.infty} : Set (OnePoint ℂ)) = {p, q} := compl_injective hs
  have hp : p ∈ ({OnePoint.infty} : Set (OnePoint ℂ)) := h ▸ mem_insert _ _
  have hq : q ∈ ({OnePoint.infty} : Set (OnePoint ℂ)) := h ▸ mem_insert_of_mem _ rfl
  exact hpq (Eq.trans hp hq.symm)

/-- Non-example: what the handle leaves out is connected, not a point and the rest. -/
theorem not_isOneHandleSum_punctured : ¬ IsOneHandleSum SphereDiagram.analyticDiagram
    (waveDiagram centre_notMem_band) punctured (0 : Fin 1) (0 : Fin 1) := by
  rintro ⟨-, -, -, ⟨p, q, K, -, -, -, -, hc, hK, -, ht⟩, -⟩
  have h1 : ((1 : ℂ) : OnePoint ℂ) ∈ square.source := OnePoint.coe_ne_infty _
  have hKt : K = square.targetᶜ ∪ {square ((1 : ℂ) : OnePoint ℂ)} :=
    (compl_compl K).symm.trans ((congrArg compl ht).symm.trans compl_punctured_target)
  obtain ⟨x, -, hx, rfl⟩ := isPreconnected_closed_iff.1 hc.isPreconnected _ _
    square.open_target.isClosed_compl (isClosed_singleton (x := square ((1 : ℂ) : OnePoint ℂ)))
    hKt.subset
    ⟨_, hK (Or.inl ⟨1, rfl⟩), band_subset_compl_square (curves_subset_band (Or.inl ⟨1, rfl⟩))⟩
    ⟨_, hKt.symm.subset (Or.inr rfl), rfl⟩
  exact hx (square.map_source h1)

end Feet

/-- Example: the identity keeps the lower half of a diagram. -/
theorem hasSameLowerHalf_refl {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) :
    HasSameLowerHalf D D (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) := by
  refine ⟨fun x => ?_, rfl, rfl⟩
  rw [show ⇑(Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) = id from rfl, mfderiv_id]
  show 0 < (ContinuousLinearMap.id ℝ ℂ).det
  simp [ContinuousLinearMap.det]

end Cobordisms

section LowerHalf

open SphereCircleWaves TorusSymmetries

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

variable {z z' : AngleTorus} (hz : SphereCircleWaves.inclusion z ∈ offWaves 0 Complex.I)
  (hz' : SphereCircleWaves.inclusion z' ∈ offWaves 0 Complex.I)

/-- Non-example: a reflection keeps the lower circle of the diagram of `S² × S¹` with two crossings,
but reverses the orientation. -/
theorem not_hasSameLowerHalf_reflection :
    ¬ HasSameLowerHalf (diagram hz) (diagram hz') reflection := fun h => by
  have h1 : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) reflection z).det := h.1 z
  rw [det_mfderiv_reflection] at h1
  norm_num at h1

/-- Non-example: a quarter turn keeps the orientation, but not the lower circle. -/
theorem not_hasSameLowerHalf_quarterTurn {e : AngleTorus ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
    (he : ∀ p, e p = quarterTurn 1 p) : ¬ HasSameLowerHalf (diagram hz) (diagram hz') e := by
  intro h
  have h1 : range (e ∘ curve 0 0) ∈ range (range ∘ curve 0) := h.2.1 ▸ mem_range_self (0 : Fin 1)
  obtain ⟨i, hi⟩ := h1
  obtain ⟨v, hv⟩ := hi.ge (mem_range_self 1)
  have h2 := congrArg Prod.snd hv
  rw [Function.comp_apply, he] at h2
  have h3 : (curve 0 i v).2 = 1 := by simp [curve, AngleTorus.mk]
  have h4 : (1 : Circle) = (1 * half)⁻¹ := h3.symm.trans h2
  rw [one_mul, eq_comm, inv_eq_one] at h4
  exact absurd (coe_half.symm.trans ((congrArg _ h4).trans Circle.coe_one)) (by norm_num)

/-- Value: the identity keeps the lower half exactly if the basepoints agree. -/
theorem hasSameLowerHalf_refl_iff :
    HasSameLowerHalf (diagram hz) (diagram hz') (Diffeomorph.refl 𝓘(ℝ, ℂ) AngleTorus ∞) ↔
      z = z' := by
  refine ⟨fun h => h.2.2, ?_⟩
  rintro rfl
  exact hasSameLowerHalf_refl _

end LowerHalf

end FloerAnalysis.AbsoluteGradingSanity

namespace Supplements.AbsoluteGradingSanity

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.AnalyticDiagramSanity FloerTheory FloerAnalysis
  FloerAnalysis.AbsoluteGradingSanity

variable {deg : DegreeFamily}

section Lifted

/-- Example: the relative gradings of all diagrams have a common lift. -/
theorem exists_hasLiftedDegrees : ∃ deg, HasLiftedDegrees deg :=
  exists_forall_isLiftedGrading.imp fun _ h _ _ _ _ _ _ _ D s _ hs => h D s hs

/-- Non-example: constant degrees lift nothing on the diagram of the sphere with three generators. -/
theorem not_hasLiftedDegrees_constDegree (c : ℚ) : ¬ HasLiftedDegrees (constDegree c) := by
  intro h
  obtain ⟨M, a, hM⟩ := h GenusOneExample.analyticDiagram sphereClass Nat.one_pos
    (TorsionStructureSanity.hasTorsionChernClass_sphere _)
  exact not_isLiftedGrading_constDegree c _ _ _ hM

/-- Property: lifts may be moved by a constant of its own on each diagram. -/
theorem hasLiftedDegrees_add (hdeg : HasLiftedDegrees deg)
    (c : ∀ ⦃Y : Type⦄ [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      ⦃o : Manifold.Orientation (𝓡 3) Y⦄, AnalyticDiagram o → ℚ) :
    HasLiftedDegrees fun ⦃_⦄ _ _ _ _ _ ⦃_⦄ D x => deg D x + c D := by
  intro Y _ _ _ _ _ o D s hg hs
  obtain ⟨M, a, hM⟩ := hdeg D s hg hs
  exact ⟨M, a + c D, hM.1, fun x hx => by rw [hM.2 x hx]; ring, hM.3⟩

/-- Example: lifted degrees need not be whole. Some give a generator of a diagram of the sphere the
degree one half. -/
theorem exists_hasLiftedDegrees_eq_half : ∃ (deg : DegreeFamily)
    (D : AnalyticDiagram (Manifold.sphereOrientation 3))
    (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
    HasLiftedDegrees deg ∧ 0 < D.genus ∧ ∃ x ∈ D.spinGenerators s, deg D x = 1 / 2 := by
  obtain ⟨deg, hdeg⟩ := exists_hasLiftedDegrees
  exact ⟨_, GenusOneExample.analyticDiagram, sphereClass,
    hasLiftedDegrees_add hdeg fun ⦃_⦄ _ _ _ _ _ ⦃_⦄ _ =>
      1 / 2 - deg GenusOneExample.analyticDiagram (GenusOneExample.generator 0), Nat.one_pos,
    GenusOneExample.generator 0,
    (Set.ext_iff.1 (GenusOneExample.spinGenerators_eq_univ _) _).2 trivial, by ring⟩

end Lifted

section Diagrams

/-- Property: degrees that diffeomorphisms keep are the same for all diagrams of a manifold. -/
theorem hasManifoldDegrees_of_hasInvariantDegrees (hdeg : HasInvariantDegrees deg) :
    HasManifoldDegrees deg :=
  fun _ D D' hs hg hg' ha ha' => hasDegreeEquiv_of_diagrams hdeg D D' hs hg hg' ha ha'

/-- Property: moved by one constant for all diagrams such degrees stay the same for all diagrams. -/
theorem hasManifoldDegrees_add (hdeg : HasManifoldDegrees deg) (c : ℚ) :
    HasManifoldDegrees fun ⦃_⦄ _ _ _ _ _ ⦃_⦄ D x => deg D x + c := by
  intro Y _ _ _ _ _ _ o s D D' ht hg hg' ha ha'
  refine AnalyticDiagram.holdsForGenericPath_mono (hdeg s D D' ht hg hg' ha ha')
    fun J hJ => AnalyticDiagram.holdsForGenericPath_mono hJ ?_
  rintro J' ⟨φ, hφ⟩
  exact ⟨φ, fun q h => (hasPlusDegree_add_iff (deg := deg) (fun _ => rfl) q h).trans
    ((hφ _ h).trans (hasPlusDegree_add_iff (deg := deg) (fun _ => rfl) q (φ h)).symm)⟩

/-- Non-example: moved on each diagram by its number of generators they are so no more, as the
three-sphere has diagrams with one generator and with three. -/
theorem not_hasManifoldDegrees_add_card (hdeg : HasManifoldDegrees deg) :
    ¬ HasManifoldDegrees fun ⦃_⦄ _ _ _ _ _ ⦃_⦄ D x => deg D x + Nat.card D.Generator := by
  intro h
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  obtain ⟨hU⟩ := nonempty_unique_generator hι
  have hs := TorsionStructureSanity.hasTorsionChernClass_sphere sphereClass
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.connectedSpace_sphere 3
  have hadm := isAdmissibleFor_clifford hι
  have hadm' := GenusOneExample.isAdmissibleFor .plus sphereClass
  obtain ⟨J, -, hJ, hJ'⟩ := exists_of_holdsForGenericPath _
    (AnalyticDiagram.holdsForGenericPath_and
      (hdeg _ _ GenusOneExample.analyticDiagram hs one_pos Nat.one_pos hadm hadm')
      (h _ _ GenusOneExample.analyticDiagram hs one_pos Nat.one_pos hadm hadm'))
  obtain ⟨J', -, ⟨φ, hφ⟩, φ', hφ'⟩ := exists_of_holdsForGenericPath _
    (AnalyticDiagram.holdsForGenericPath_and hJ hJ')
  have h1 : Nat.card (cliffordDiagram hι).Generator = 1 := Nat.card_unique
  have h3 : Nat.card GenusOneExample.analyticDiagram.Generator = 3 :=
    (Nat.card_eq_of_bijective _ GenusOneExample.generator_bijective).symm.trans (Nat.card_fin 3)
  obtain ⟨b, hb0, hb⟩ := (exists_ne_zero_hasPlusDegree_clifford_iff hι hU.default J _).2 ⟨0, rfl⟩
  have hb' := (hasPlusDegree_add_iff (deg := deg) (fun _ => rfl) _ _).1 ((hφ' _ b).1 hb)
  rw [← φ.apply_symm_apply (φ' b), ← hφ, h1, h3] at hb'
  obtain ⟨i, hi⟩ := (exists_ne_zero_hasPlusDegree_clifford_iff hι hU.default J _).1
    ⟨_, by simpa using hb0, hb'⟩
  have hi0 : (0 : ℚ) ≤ i := Nat.cast_nonneg i
  push_cast at hi
  linarith

/-- Non-example: degrees may lift the relative grading of each diagram and differ between two
diagrams of one manifold. -/
theorem exists_hasLiftedDegrees_not_hasManifoldDegrees :
    ∃ deg, HasLiftedDegrees deg ∧ ¬ HasManifoldDegrees deg := by
  obtain ⟨deg, hdeg⟩ := exists_hasLiftedDegrees
  by_cases h : HasManifoldDegrees deg
  · exact ⟨_, hasLiftedDegrees_add hdeg fun ⦃_⦄ _ _ _ _ _ ⦃_⦄ D => Nat.card D.Generator,
      not_hasManifoldDegrees_add_card h⟩
  · exact ⟨deg, hdeg, h⟩

/-- Non-example: such degrees are not kept by diffeomorphisms. -/
theorem exists_hasLiftedDegrees_not_hasInvariantDegrees :
    ∃ deg, HasLiftedDegrees deg ∧ ¬ HasInvariantDegrees deg :=
  exists_hasLiftedDegrees_not_hasManifoldDegrees.imp fun _ h =>
    ⟨h.1, fun h' => h.2 (hasManifoldDegrees_of_hasInvariantDegrees h')⟩

end Diagrams

section Rational

/-- Property: a rational grading has no constant of its own on each diagram: moved by the numbers of
generators it is none. -/
theorem not_isRationalGrading_add_card (hdeg : IsRationalGrading deg) :
    ¬ IsRationalGrading fun ⦃_⦄ _ _ _ _ _ ⦃_⦄ D x => deg D x + Nat.card D.Generator :=
  fun h => not_hasManifoldDegrees_add_card hdeg.diagrams h.diagrams

/-- Property: nor has it a common constant: moved by a non-zero number it is none. -/
theorem not_isRationalGrading_add (hdeg : IsRationalGrading deg) {c : ℚ} (hc : c ≠ 0) :
    ¬ IsRationalGrading fun ⦃_⦄ _ _ _ _ _ ⦃_⦄ D x => deg D x + c := by
  intro h
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  obtain ⟨hU⟩ := nonempty_unique_generator hι
  have h1 := deg_clifford_of_hasSphereBottomZero hι h.sphere hU.default
  rw [deg_clifford_of_hasSphereBottomZero hι hdeg.sphere hU.default, zero_add] at h1
  exact hc h1

end Rational

section OneHandle

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'} {D : AnalyticDiagram o} {D' : AnalyticDiagram o'}

/-- The generators `y` and `z` are the sums of the generator `x` with the two of `S¹ × S²`. -/
def AreOneHandleSums (x : D.Generator) (y z : D'.Generator) : Prop :=
  ∃ (f : OpenPartialHomeomorph D.Surface D'.Surface) (a b : Fin (D'.genus + 1 - 1))
    (θ θ' : D'.Surface), IsOneHandleSum D D' f a b ∧ θ ≠ θ' ∧
      {θ, θ'} = range (D'.lower a) ∩ range (D'.upper b) ∧
      SymmetricProductSpace.points y.1 = θ ::ₘ (SymmetricProductSpace.points x.1).map f ∧
      SymmetricProductSpace.points z.1 = θ' ::ₘ (SymmetricProductSpace.points x.1).map f

/-- Value: a rational grading puts the two sums of a generator with those of `S¹ × S²` one half above
and one half below it. -/
theorem deg_of_areOneHandleSums (hdeg : IsRationalGrading deg) (hg : 0 < D.genus) {s s'}
    (hs : HasTorsionChernClass o s) (hs' : HasTorsionChernClass o' s') {x : D.Generator}
    {y z : D'.Generator} (h : AreOneHandleSums x y z) (hx : x ∈ D.spinGenerators s)
    (hy : y ∈ D'.spinGenerators s') (hz : z ∈ D'.spinGenerators s') :
    {deg D' y, deg D' z} = ({deg D x + 1 / 2, deg D x - 1 / 2} : Set ℚ) := by
  obtain ⟨f, a, b, θ, θ', hf, hne, hθ, h₁, h₂⟩ := h
  exact hdeg.cobordisms.2 D D' s s' f a b x y z θ θ' hs hs' hg hf hx hy hz hne hθ h₁ h₂

end OneHandle

end Supplements.AbsoluteGradingSanity

end
