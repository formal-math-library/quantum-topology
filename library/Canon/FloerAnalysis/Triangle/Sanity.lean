/-
Tests for Whitney triangles, their multiplicities and index, families over the triangle and
their moduli.
-/
import Canon.FloerAnalysis.Triangle
import Canon.HeegaardFloer.Holomorphic.GenericPath.Sanity
import Canon.HeegaardFloer.Holomorphic.Moduli.Sanity
import Canon.HeegaardFloer.Holomorphic.WhitneyDisk.Sanity
import Canon.Lemmas.FurtherTheory.TriangleClass.AddedPoint
import Canon.Lemmas.FurtherTheory.TriangleClass.EdgePaths
import Canon.Lemmas.FurtherTheory.TriangleClass.FoldedDisks
import Canon.Lemmas.FurtherTheory.TriangleClass.SphereClasses
import Canon.Lemmas.FurtherTheory.TriangleClass.TripleClasses
import Canon.Lemmas.FloerAnalysis.HS.EdgeGluing
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.TRI.Positivity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity
import Canon.Lemmas.FloerAnalysis.Triangle.RoughShear
import Canon.Lemmas.FloerAnalysis.Triangle.RoundTriangle
import Canon.Lemmas.FloerAnalysis.Triangle.ShearFamily
import Canon.Lemmas.FloerAnalysis.Triangle.ShearedFamily
import Canon.Lemmas.FloerAnalysis.Triangle.TorusClass
import Canon.Lemmas.FloerAnalysis.Triangle.TorusTriangle
import Canon.Lemmas.FloerAnalysis.Triangle.TriangleTurning
import Canon.Lemmas.HeegaardFloer.CoefficientDiffeomorph
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Canon.Lemmas.FurtherNotions.TriangleExpectedDimension
import Canon.Lemmas.FurtherNotions.TriangleIndex.Representative
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Instances.Irrational

/-!
# Tests for `FloerAnalysis.IsWhitneyTriangle` and the notions on it

* Classes: the triangle between the axes and the line through `1` and `i`; the vertices lie
  where the subsets meet; constant triangles; triangles with two equal subsets are Whitney disks;
  one class between convex subsets; the bigons, and two triangles in the circle, are different
  classes; there is a class exactly when paths in the subsets bound; over one point the classes are
  Mathlib's `π₂`; on a pointed triple they are an affine copy of the integers and the triply
  periodic domains, in genus two after the identification that a stabilisation makes.
* Multiplicity: `1` inside the triangle and `0` outside, and no other number, in the plane and on
  the torus of two angles; `-1` inside the mirrored triangle; zero, and no other number, for a
  folded disk, which passes its points twice with opposite signs or touches a divisor, and for a
  disk of pairs with a double point; that of the class, not of the vertices; zero for constant
  triangles off their points in every dimension; exactly one at every point off the curves,
  additive for a disk spliced at a vertex.
* Index: zero, and no other, for every class between three lines in the plane or three straight
  circles on the torus with vertices in the order of the figure of the source; `-1` for the other
  order; zero for the quarter of the disk, whose round edge turns; exactly one for every class
  between crossing families of curves in every dimension; in the symmetric square zero and `-2`
  for constant triangles in the two orders; additive for a disk spliced at a vertex.  As in the
  source it is the expected dimension: the index of the Cauchy-Riemann operator of a
  representative, of the linearised equation at each holomorphic triangle of a pointed triple, and
  the dimension of a generic moduli space.
* Ends: `t < -T` at `-i`, the same after `z ↦ i z` at `-1`, `t > T` at `i`, disjoint for `T ≥ 1`.
* Families: on the torus a family with a different non-constant path at each vertex; constant
  families; larger corner sizes allow more; no family without smoothness, none with a marked
  point on the third curves.  The topology sees derivatives and only compact subsets of the
  punctured triangle; a generic family differs from a given one, and has an irrational coefficient
  at a point, which no open dense set of families has; generic is neither empty nor equality with
  a given family at a point.
* Moduli: for the structures of the source, the triangles with a complex linear derivative; the
  constant triangle; the inclusion of the disk for `i` and not for `-i`; a triangle that
  is holomorphic for structures that change with the point of the disk, and not for the same ones
  at the conjugate point; a non-constant triangle in the symmetric square; smoothness inside is
  asked; a triangle is in one class only; positive multiplicities, at all points off the curves
  when the marked points meet every region, as in the source.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real

open Complex Metric Set
open HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel

namespace FloerAnalysis

namespace TriangleSanity

open PlaneTriangle TriangleModel FurtherTheory.FoldedDisks

/-! ### Classes -/

section Classes

variable {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ : Set X} {x y v : X}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- The vertices `-i`, `-1`, `i` as points of the disk. -/
theorem coe_vertices : (circlePt (-(π / 2)) : ℂ) = -I ∧ (circlePt π : ℂ) = -1 ∧
    (circlePt (π / 2) : ℂ) = I :=
  ⟨coe_circlePt_neg_pi_div_two, by rw [coe_circlePt, Complex.exp_pi_mul_I],
    coe_circlePt_pi_div_two⟩

/-- The other form. In terms of the points `exp (i θ)`: the vertices have the angles `-π / 2`,
`π`, `π / 2`; the first subset carries the angles in `[-π / 2, π / 2]`, the third those in
`[π / 2, π]` and the second those in `[π, 3π / 2]`. -/
theorem arcs_of_isWhitneyTriangle (h : IsWhitneyTriangle Tα Tβ Tγ x y v u) :
    u (circlePt (-(π / 2))) = x ∧ u (circlePt π) = y ∧ u (circlePt (π / 2)) = v ∧
      (∀ θ ∈ Icc (-(π / 2)) (π / 2), u (circlePt θ) ∈ Tα) ∧
      (∀ θ ∈ Icc (π / 2) π, u (circlePt θ) ∈ Tγ) ∧
      ∀ θ ∈ Icc π (3 * π / 2), u (circlePt θ) ∈ Tβ := by
  obtain ⟨hx, hy, hv, hα, hβ, hγ⟩ := h
  obtain ⟨e1, e2, e3⟩ := coe_vertices
  have hπ := Real.pi_pos
  refine ⟨hx _ e1, hy _ e2, hv _ e3, fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · exact hα _ (norm_circlePt θ) (by rw [re_circlePt]; exact cos_nonneg_of_mem hθ)
  · refine hγ _ (norm_circlePt θ) ?_ ?_
    · rw [re_circlePt]
      exact cos_nonpos_of_mem ⟨hθ.1, by linarith [hθ.2]⟩
    · rw [im_circlePt]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) hθ.2
  · refine hβ _ (norm_circlePt θ) ?_ ?_
    · rw [re_circlePt]
      exact cos_nonpos_of_mem ⟨by linarith [hθ.1], hθ.2⟩
    · rw [im_circlePt, show Real.sin θ = -Real.sin (θ - π) by simp [Real.sin_sub_pi]]
      exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
        (by linarith [hθ.2]))

/-- Property. The vertices lie where the pairs of subsets meet. -/
theorem mem_inter_of_isWhitneyTriangle (h : IsWhitneyTriangle Tα Tβ Tγ x y v u) :
    x ∈ Tα ∩ Tβ ∧ y ∈ Tβ ∩ Tγ ∧ v ∈ Tα ∩ Tγ := by
  obtain ⟨hx, hy, hv, ha, hc, hb⟩ := arcs_of_isWhitneyTriangle h
  have hπ := Real.pi_pos
  have e : circlePt (3 * π / 2) = circlePt (-(π / 2)) :=
    Subtype.ext (coe_circlePt_three_pi_div_two.trans coe_circlePt_neg_pi_div_two.symm)
  refine ⟨⟨hx ▸ ha _ ⟨le_rfl, by linarith⟩, hx ▸ e ▸ hb _ ⟨by linarith, le_rfl⟩⟩,
    ⟨hy ▸ hb _ ⟨le_rfl, by linarith⟩, hy ▸ hc _ ⟨by linarith, le_rfl⟩⟩,
    ⟨hv ▸ ha _ ⟨by linarith, le_rfl⟩, hv ▸ hc _ ⟨le_rfl, by linarith⟩⟩⟩

/-- Example and non-example. A constant map is a triangle exactly when the three vertices are
its value, which lies in all three subsets. -/
theorem isWhitneyTriangle_const_iff (p : X) :
    IsWhitneyTriangle Tα Tβ Tγ x y v (ContinuousMap.const (closedBall (0 : ℂ) 1) p) ↔
      x = p ∧ y = p ∧ v = p ∧ p ∈ Tα ∧ p ∈ Tβ ∧ p ∈ Tγ := by
  constructor
  · intro h
    obtain ⟨hx, hy, hv, -⟩ := arcs_of_isWhitneyTriangle h
    obtain ⟨⟨h1, h2⟩, ⟨-, h3⟩, -⟩ := mem_inter_of_isWhitneyTriangle h
    simp only [ContinuousMap.const_apply] at hx hy hv
    exact ⟨hx.symm, hy.symm, hv.symm, hx ▸ h1, hx ▸ h2, hy ▸ h3⟩
  · rintro ⟨rfl, rfl, rfl, h1, h2, h3⟩
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => h1, fun _ _ _ _ => h2,
      fun _ _ _ _ => h3⟩

/-- Link with Whitney disks. When the second and third subsets are equal a triangle is a
Whitney disk, from its first vertex to its third, with a marked point on the left arc. -/
theorem isWhitneyTriangle_self_right_iff :
    IsWhitneyTriangle Tα Tβ Tβ x y v u ↔
      IsWhitneyDisk Tα Tβ x v u ∧ u (circlePt π) = y := by
  constructor
  · intro h
    refine ⟨⟨h.1, h.2.2.1, h.2.2.2.1, fun z hz hre => ?_⟩, (arcs_of_isWhitneyTriangle h).2.1⟩
    rcases le_total (z : ℂ).im 0 with hi | hi
    · exact h.2.2.2.2.1 z hz hre hi
    · exact h.2.2.2.2.2 z hz hre hi
  · rintro ⟨⟨hx, hv, hα, hβ⟩, hy⟩
    exact ⟨hx, fun z hz => by rw [show z = circlePt π from
      Subtype.ext (hz.trans coe_vertices.2.1.symm)]; exact hy, hv, hα,
      fun z hz hre _ => hβ z hz hre, fun z hz hre _ => hβ z hz hre⟩

/-- Value. Between convex subsets of a vector space there is one class at most. -/
theorem subsingleton_triangleClass_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {A B C : Set E}
    (hA : Convex ℝ A) (hB : Convex ℝ B) (hC : Convex ℝ C) (x y v : E) :
    Subsingleton (TriangleClass A B C x y v) := by
  refine ⟨fun φ ψ => ?_⟩
  obtain ⟨u, rfl⟩ := Quot.exists_rep φ
  obtain ⟨u', rfl⟩ := Quot.exists_rep ψ
  refine Quot.sound ⟨{ toHomotopy := ContinuousMap.Homotopy.affine u.1 u'.1, prop' := fun t => ?_ }⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := u.2
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := u'.2
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hr => ?_,
    fun z hz hr hi => ?_, fun z hz hr hi => ?_⟩
  · change AffineMap.lineMap (u.1 z) (u'.1 z) (t : ℝ) = x
    rw [h1 z hz, k1 z hz, AffineMap.lineMap_same_apply]
  · change AffineMap.lineMap (u.1 z) (u'.1 z) (t : ℝ) = y
    rw [h2 z hz, k2 z hz, AffineMap.lineMap_same_apply]
  · change AffineMap.lineMap (u.1 z) (u'.1 z) (t : ℝ) = v
    rw [h3 z hz, k3 z hz, AffineMap.lineMap_same_apply]
  · exact hA.lineMap_mem (h4 z hz hr) (k4 z hz hr) t.2
  · exact hB.lineMap_mem (h5 z hz hr hi) (k5 z hz hr hi) t.2
  · exact hC.lineMap_mem (h6 z hz hr hi) (k6 z hz hr hi) t.2

end Classes

/-- The two bigons between the unit circle and the imaginary axis, with the middle of the axis
as the second vertex, are triangles. -/
theorem isWhitneyTriangle_bigons :
    IsWhitneyTriangle (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} {z : ℂ | z.re = 0} (-I) 0 I
        rightBigon ∧
      IsWhitneyTriangle (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} {z : ℂ | z.re = 0} (-I) 0 I
        leftBigon := by
  have h0 : rightBigon (circlePt π) = 0 := by
    have h1 := re_rightBigon_of_re_nonpos (z := circlePt π) (by rw [re_circlePt]; simp)
    refine Complex.ext h1 ?_
    have h2 : (circlePt π : ℂ).im = 0 := by rw [im_circlePt, Real.sin_pi]
    rw [rightBigon_apply]
    simp [h2]
  exact ⟨isWhitneyTriangle_self_right_iff.2 ⟨PlaneModel.isWhitneyDisk_rightBigon, h0⟩,
    isWhitneyTriangle_self_right_iff.2 ⟨PlaneModel.isWhitneyDisk_leftBigon, by
      rw [leftBigon_apply, h0, map_zero, neg_zero]⟩⟩

/-- Value. The two bigons are different classes of triangles: the subsets matter in a homotopy,
not only the vertices. -/
theorem triangleClass_bigons_ne :
    (Quot.mk _ ⟨rightBigon, isWhitneyTriangle_bigons.1⟩ :
      TriangleClass (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} {z : ℂ | z.re = 0} (-I) 0 I) ≠
      Quot.mk _ ⟨leftBigon, isWhitneyTriangle_bigons.2⟩ := by
  intro h
  obtain ⟨F⟩ := (Polygon.triangleClass_mk_eq_iff _ _).1 h
  exact whitneyClass_rightBigon_ne_leftBigon (Quot.sound
    ⟨{ toHomotopy := F.toHomotopy,
       prop' := fun t => (isWhitneyTriangle_self_right_iff.1 (F.prop t)).1 }⟩)

/-- Value. So there are at least two classes between the circle and the axis, although the plane is
convex. -/
theorem not_subsingleton_triangleClass_bigons :
    ¬ Subsingleton
      (TriangleClass (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} {z : ℂ | z.re = 0} (-I) 0 I) :=
  fun h => triangleClass_bigons_ne (h.elim _ _)

/-- The map `z ↦ exp (2π i max (Im z, 0))` of the disk to the circle. -/
def upperWind : C(closedBall (0 : ℂ) 1, Circle) :=
  ⟨fun z => Circle.exp (2 * π * max (z : ℂ).im 0), Circle.exp.continuous.comp (by fun_prop)⟩

/-- The map `upperWind` is a triangle with all three vertices `1`. -/
theorem isWhitneyTriangle_upperWind :
    IsWhitneyTriangle (univ : Set Circle) univ univ 1 1 1 upperWind := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun _ _ _ => mem_univ _,
    fun _ _ _ _ => mem_univ _, fun _ _ _ _ => mem_univ _⟩ <;>
  · show Circle.exp _ = 1
    rw [hz]
    simp [Circle.exp_two_pi]

/-- Value. In the circle, all three subsets being the whole circle, the constant triangle and the
winding one are different classes: the vertices stay fixed in a homotopy of triangles. -/
theorem triangleClass_const_ne_upperWind :
    (Quot.mk _ ⟨ContinuousMap.const (closedBall (0 : ℂ) 1) 1, (isWhitneyTriangle_const_iff 1).2
        ⟨rfl, rfl, rfl, mem_univ _, mem_univ _, mem_univ _⟩⟩ :
      TriangleClass (univ : Set Circle) univ univ 1 1 1) ≠
      Quot.mk _ ⟨upperWind, isWhitneyTriangle_upperWind⟩ := by
  intro h
  obtain ⟨F⟩ := (Polygon.triangleClass_mk_eq_iff _ _).1 h
  have key := apply_one_eq_of_homotopy_exp ⟨fun _ : unitInterval => 0, by fun_prop⟩
    ⟨fun s : unitInterval => 2 * π * max (-Real.cos (π * s)) 0, by fun_prop⟩ (by simp)
    ⟨fun p => F (p.1, rightArc p.2),
      F.continuous.comp (continuous_fst.prodMk (continuous_rightArc.comp continuous_snd))⟩
    (fun t t' => ((F.prop t).1 _ coe_rightArc_zero).trans ((F.prop t').1 _ coe_rightArc_zero).symm)
    (fun t t' => ((F.prop t).2.2.1 _ coe_rightArc_one).trans
      ((F.prop t').2.2.1 _ coe_rightArc_one).symm)
    (fun s => by
      change F (0, rightArc s) = _
      rw [F.apply_zero]
      simp)
    (fun s => by
      change F (1, rightArc s) = _
      rw [F.apply_one]
      show Circle.exp _ = Circle.exp _
      rw [im_rightArc]
      rfl)
  simp only [ContinuousMap.coe_mk, Icc.coe_one, mul_one, Real.cos_pi, neg_neg,
    max_eq_left zero_le_one] at key
  linarith [Real.pi_pos]

/-- Value. So there are at least two classes in the circle, although any two maps of the disk to the
circle are homotopic. -/
theorem not_subsingleton_triangleClass_circle :
    ¬ Subsingleton (TriangleClass (univ : Set Circle) univ univ 1 1 1) :=
  fun h => triangleClass_const_ne_upperWind (h.elim _ _)

/-- Property (Proposition 8.3). There is a class of triangles exactly when some paths in the three
subsets between the vertices bound. -/
theorem nonempty_triangleClass_iff {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ : Set X}
    {x y v : X} :
    Nonempty (TriangleClass Tα Tβ Tγ x y v) ↔ ∃ (p : Path x v) (q : Path x y) (r : Path y v),
      (∀ t, p t ∈ Tα) ∧ (∀ t, q t ∈ Tβ) ∧ (∀ t, r t ∈ Tγ) ∧ p.Homotopic (q.trans r) :=
  FurtherTheory.nonempty_triangleClass_iff

/-- Link with Mathlib. When the three subsets are one point, the classes are the second homotopy
group of the space: a triangle is composed with a homeomorphism of the square to the disk. -/
theorem triangleClass_equiv_homotopyGroup {X : Type*} [TopologicalSpace X] (x : X) :
    ∃ (e : (Fin 2 → unitInterval) ≃ₜ closedBall (0 : ℂ) 1)
      (F : TriangleClass {x} {x} {x} x x x ≃ HomotopyGroup (Fin 2) X x),
      ∀ (u : C(closedBall (0 : ℂ) 1, X)) (h : IsWhitneyTriangle {x} {x} {x} x x x u)
        (g : GenLoop (Fin 2) X x), (∀ s, g s = u (e s)) → F (Quot.mk _ ⟨u, h⟩) = Quotient.mk _ g :=
  FurtherTheory.exists_equiv_homotopyGroup x

/-- Value. The inside of a triangle counts: on a closed surface, for two or more entries, there is
more than one class over a single tuple, although these triangles all have one boundary. -/
theorem nontrivial_triangleClass_singleton {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {d : ℕ} (hd : 2 ≤ d)
    (x : SymmetricProductSpace S d) : Nontrivial (TriangleClass {x} {x} {x} x x x) :=
  FurtherTheory.nontrivial_triangleClass_singleton hd x

/-- Example. The plane triangle between the real axis, the imaginary axis and the line through `1`
and `i` is a Whitney triangle. -/
theorem isWhitneyTriangle_triangleDisk :
    IsWhitneyTriangle horizontal vertical oblique 0 I 1 triangleDisk := by
  obtain ⟨h0, h1, hI⟩ := triangleMap_corners
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hz => (triangleDisk_mem z hz).1, fun z hz => (triangleDisk_mem z hz).2.2,
    fun z hz => (triangleDisk_mem z hz).2.1⟩ <;>
  rw [triangleDisk_apply, hz] <;> assumption

/-- Non-example. It is none with the last two subsets exchanged, nor with the first two vertices
exchanged. -/
theorem not_isWhitneyTriangle_triangleDisk :
    (¬ IsWhitneyTriangle horizontal oblique vertical 0 I 1 triangleDisk) ∧
      ¬ IsWhitneyTriangle horizontal vertical oblique I 0 1 triangleDisk := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := (mem_inter_of_isWhitneyTriangle h).1.2
    simp [oblique] at h1
  · have h1 := (mem_inter_of_isWhitneyTriangle h).1.1
    simp [horizontal] at h1

/-- The mirror image of the plane triangle: the vertices in the other order. -/
theorem isWhitneyTriangle_mirror :
    IsWhitneyTriangle horizontal oblique vertical 1 I 0 (triangleDisk.comp conjDisk) := by
  obtain ⟨hx, hy, hv, hA, hB, hC⟩ := isWhitneyTriangle_triangleDisk
  refine ⟨fun z hz => hv _ ?_, fun z hz => hy _ ?_, fun z hz => hx _ ?_,
    fun z hz h => hA _ ?_ ?_, fun z hz h hi => hC _ ?_ ?_ ?_, fun z hz h hi => hB _ ?_ ?_ ?_⟩ <;>
  simp [coe_conjDisk, *]

/-! ### The first symmetric product of the plane -/

/-- Triangles in the plane and in its first symmetric product correspond. -/
theorem isWhitneyTriangle_symDisk_iff {A B C : Set ℂ} {x y v : ℂ}
    {u : C(closedBall (0 : ℂ) 1, ℂ)} :
    IsWhitneyTriangle (torus (single A)) (torus (single B)) (torus (single C)) (pt x) (pt y)
      (pt v) (symDisk u) ↔ IsWhitneyTriangle A B C x y v u := by
  have hp : ∀ a b : ℂ, pt a = pt b ↔ a = b := fun a b =>
    ⟨fun h => congrFun (TorusModel.mk_injective h) 0, congrArg pt⟩
  simp only [IsWhitneyTriangle, symDisk_apply, hp]
  simp only [pt, mk_mem_torus_single_iff]

/-- The class of the plane triangle. -/
def triangleClass : TriangleClass (torus (single horizontal)) (torus (single vertical))
    (torus (single oblique)) (pt 0) (pt I) (pt 1) :=
  Quot.mk _ ⟨symDisk triangleDisk, isWhitneyTriangle_symDisk_iff.2 isWhitneyTriangle_triangleDisk⟩

/-! ### Multiplicity -/

/-- Values. The multiplicity of the plane triangle is `1` at the points inside and `0` at the
points outside that are off the three lines, and no other number. -/
theorem isTriangleMultiplicity_triangleClass_iff {w : ℂ} {n : ℤ} :
    (0 < w.re → 0 < w.im → w.re + w.im < 1 →
        (IsTriangleMultiplicity w triangleClass n ↔ n = 1)) ∧
      (w.re ≠ 0 → w.im ≠ 0 → w.re + w.im ≠ 1 → (w.re < 0 ∨ w.im < 0 ∨ 1 < w.re + w.im) →
        (IsTriangleMultiplicity w triangleClass n ↔ n = 0)) := by
  have ex : ∀ m : ℤ, HasMultiplicity (fun p : Fin 1 → ℂ => p) w (planeDisk triangleDisk) m →
      IsTriangleMultiplicity w triangleClass m := fun m h =>
    ⟨_, _, rfl, hasMultiplicity_symDisk_iff.2 h⟩
  refine ⟨fun ha hb hab => ⟨fun h => ?_, fun h => ex n ((hasMultiplicity_iff_one ha hb hab).2 h)⟩,
    fun ha hb hab hout => ⟨fun h => ?_, fun h => ex n ((hasMultiplicity_iff_zero hout).2 h)⟩⟩
  · exact isTriangleMultiplicity_unique (a := single horizontal) (b := single vertical)
      (c := single oblique) (p := w) (fun _ => ⟨hb.ne', ha.ne', hab.ne⟩) h
      (ex 1 ((hasMultiplicity_iff_one ha hb hab).2 rfl))
  · exact isTriangleMultiplicity_unique (a := single horizontal) (b := single vertical)
      (c := single oblique) (p := w) (fun _ => ⟨hb, ha, hab⟩) h
      (ex 0 ((hasMultiplicity_iff_zero hout).2 rfl))

/-- Values. The plane triangle avoids a basepoint outside and no basepoint inside; with no
basepoint every class is `w`-free. -/
theorem isWFreeTriangle_triangleClass :
    IsWFreeTriangle ![(-1 : ℂ) - I] triangleClass ∧
      ¬ IsWFreeTriangle ![(-1 : ℂ) - I, ⟨1 / 4, 1 / 4⟩] triangleClass ∧
      IsWFreeTriangle ![] triangleClass := by
  refine ⟨fun i n => ?_, fun h => ?_, fun i => i.elim0⟩
  · rw [Subsingleton.elim i 0]
    exact (isTriangleMultiplicity_triangleClass_iff.2) (by simp) (by simp) (by simp; norm_num)
      (Or.inl (by simp))
  · have h1 := (h 1 1).1 ((isTriangleMultiplicity_triangleClass_iff.1 (by norm_num) (by norm_num)
      (by norm_num)).2 rfl)
    exact one_ne_zero h1

/-- Non-example. No class is `w`-free when a basepoint is one of the points of its first vertex:
there it has no multiplicity. -/
theorem not_isWFreeTriangle_of_vertex {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d k : ℕ} {Tα Tβ Tγ : Set (SymmetricProductSpace S d)}
    {p : Fin d → S} {y v : SymmetricProductSpace S d} {w : Fin k → S} {i : Fin k} {l : Fin d}
    (h : p l = w i) (ψ : TriangleClass Tα Tβ Tγ (SymmetricProductSpace.mk p) y v) :
    (∀ n, ¬ IsTriangleMultiplicity (w i) ψ n) ∧ ¬ IsWFreeTriangle w ψ := by
  have key : ∀ n, ¬ IsTriangleMultiplicity (w i) ψ n := by
    rintro n ⟨u, hu, -, Z, ε, hZ, hε, -⟩
    have h1 : -I ∈ closedBall (0 : ℂ) 1 := by simp
    have h2 : diskExtension u (-I) = SymmetricProductSpace.mk p := by
      rw [diskExtension, dif_pos h1]
      exact hu.1 _ rfl
    have h3 := (hε _ ((hZ _ h1).1 ⟨p, h2.symm, l, h⟩)).1
    simp at h3
  exact ⟨key, fun hw => key 0 ((hw i 0).2 rfl)⟩

/-- The bigons in the first symmetric product, as triangles. -/
theorem isWhitneyTriangle_symBigons :
    IsWhitneyTriangle (torus (single (sphere (0 : ℂ) 1))) (torus (single {z : ℂ | z.re = 0}))
        (torus (single {z : ℂ | z.re = 0})) (pt (-I)) (pt 0) (pt I) (symDisk rightBigon) ∧
      IsWhitneyTriangle (torus (single (sphere (0 : ℂ) 1))) (torus (single {z : ℂ | z.re = 0}))
        (torus (single {z : ℂ | z.re = 0})) (pt (-I)) (pt 0) (pt I) (symDisk leftBigon) :=
  ⟨isWhitneyTriangle_symDisk_iff.2 isWhitneyTriangle_bigons.1,
    isWhitneyTriangle_symDisk_iff.2 isWhitneyTriangle_bigons.2⟩

/-- Value. The multiplicity is that of the class: at `1 / 2` the class of the right bigon has
multiplicity one and that of the left bigon, with the same vertices, does not. -/
theorem isTriangleMultiplicity_bigons :
    IsTriangleMultiplicity (1 / 2 : ℂ) (Quot.mk _ ⟨_, isWhitneyTriangle_symBigons.1⟩ :
        TriangleClass (torus (single (sphere (0 : ℂ) 1))) (torus (single {z : ℂ | z.re = 0}))
          (torus (single {z : ℂ | z.re = 0})) (pt (-I)) (pt 0) (pt I)) 1 ∧
      ¬ IsTriangleMultiplicity (1 / 2 : ℂ) (Quot.mk _ ⟨_, isWhitneyTriangle_symBigons.2⟩ :
        TriangleClass (torus (single (sphere (0 : ℂ) 1))) (torus (single {z : ℂ | z.re = 0}))
          (torus (single {z : ℂ | z.re = 0})) (pt (-I)) (pt 0) (pt I)) 1 := by
  refine ⟨⟨_, _, rfl, hasMultiplicity_symDisk_iff.2
    ((hasMultiplicity_rightBigon_iff (by norm_num) (by norm_num)).2 rfl)⟩, fun h => ?_⟩
  have h0 : HasMultiplicity SymmetricProductSpace.mk (1 / 2 : ℂ) (symDisk leftBigon) 0 :=
    hasMultiplicity_symDisk_iff.2
      ((hasMultiplicity_leftBigon_iff_of_notMem (Or.inl (by norm_num))).2 rfl)
  exact one_ne_zero (isTriangleMultiplicity_unique (a := single (sphere (0 : ℂ) 1))
    (b := single {z : ℂ | z.re = 0}) (c := single {z : ℂ | z.re = 0}) (p := (1 / 2 : ℂ))
    (fun _ => ⟨fun e => by simpa using mem_sphere_zero_iff_norm.1 e,
      fun e => by simp [single] at e, fun e => by simp [single] at e⟩) h ⟨_, _, rfl, h0⟩)

/-- The class of the mirrored plane triangle. -/
def mirrorClass : TriangleClass (torus (single horizontal)) (torus (single oblique))
    (torus (single vertical)) (pt 1) (pt I) (pt 0) :=
  Quot.mk _ ⟨symDisk (triangleDisk.comp conjDisk),
    isWhitneyTriangle_symDisk_iff.2 isWhitneyTriangle_mirror⟩

/-- Value. With the vertices in the other order the multiplicity inside the triangle is `-1`, and
no other number: crossings count with their signs. -/
theorem isTriangleMultiplicity_mirrorClass_iff {w : ℂ} (ha : 0 < w.re) (hb : 0 < w.im)
    (hab : w.re + w.im < 1) {n : ℤ} : IsTriangleMultiplicity w mirrorClass n ↔ n = -1 := by
  have hA : ∀ k, w ∉ single horizontal k := fun _ => hb.ne'
  have hB : ∀ k, w ∉ single vertical k := fun _ => ha.ne'
  have hC : ∀ k, w ∉ single oblique k := fun _ => hab.ne
  have h1 := (isTriangleMultiplicity_mk_iff hA hB hC
    (isWhitneyTriangle_symDisk_iff.2 isWhitneyTriangle_triangleDisk)).1
      ((isTriangleMultiplicity_triangleClass_iff.1 ha hb hab).2 rfl)
  have h2 := (isTriangleMultiplicity_mk_iff hA hC hB
    (isWhitneyTriangle_symDisk_iff.2 isWhitneyTriangle_mirror)).2
      (HS.hasWindingAt_comp_conjDisk h1)
  exact ⟨fun h => (existsUnique_isTriangleMultiplicity hA hC hB _).unique h h2, fun h => h ▸ h2⟩

/-- The fold `x + i y ↦ x² + i y` of the disk is a triangle with its edges on a parabola. -/
theorem isWhitneyTriangle_foldDisk :
    IsWhitneyTriangle parabola parabola parabola (-I) 1 I foldDisk := by
  refine ⟨fun z hz => foldDisk_eq_iff.2 ?_, fun z hz => foldDisk_eq_iff.2 ?_,
    fun z hz => foldDisk_eq_iff.2 ?_, fun z hz _ => foldDisk_mem_parabola hz,
    fun z hz _ _ => foldDisk_mem_parabola hz, fun z hz _ _ => foldDisk_mem_parabola hz⟩ <;>
  simp [hz]

/-- The class of the fold. -/
def foldClass : TriangleClass (torus (single parabola)) (torus (single parabola))
    (torus (single parabola)) (pt (-I)) (pt 1) (pt I) :=
  Quot.mk _ ⟨symDisk foldDisk, isWhitneyTriangle_symDisk_iff.2 isWhitneyTriangle_foldDisk⟩

/-- Value. The fold passes twice, with opposite signs, through the points on one side of the
imaginary axis and touches the axis: its class has multiplicity zero at every point off the
parabola, and no other number. -/
theorem isTriangleMultiplicity_foldClass_iff {w : ℂ} (hw : w ∉ parabola) {n : ℤ} :
    IsTriangleMultiplicity w foldClass n ↔ n = 0 := by
  have hw' : ∀ k, w ∉ single parabola k := fun _ => hw
  rw [foldClass, isTriangleMultiplicity_mk_iff hw' hw' hw']
  exact ⟨fun h => h.unique SymmetricProductSpace.mk_surjective (hasDiscWinding_foldDisk hw),
    fun h => h ▸ hasDiscWinding_foldDisk hw⟩

/-- The pairs of points of the unit circle. -/
def circlePairs : Fin 2 → Set ℂ := fun _ => sphere 0 1

/-- The disk `z ↦ {z, conj z}` of the symmetric square is a triangle with its edges on the torus
of pairs of points of the circle. -/
theorem isWhitneyTriangle_conjPair :
    IsWhitneyTriangle (torus circlePairs) (torus circlePairs) (torus circlePairs)
      (SymmetricProductSpace.mk ![-I, I]) (SymmetricProductSpace.mk ![-1, -1])
      (SymmetricProductSpace.mk ![I, -I]) conjPair := by
  have hm : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → conjPair z ∈ torus circlePairs :=
    fun z hz => ⟨![(z : ℂ), (starRingEnd ℂ) z], fun k => by
      fin_cases k <;> simp [circlePairs, hz], rfl⟩
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz _ => hm z hz,
    fun z hz _ _ => hm z hz, fun z hz _ _ => hm z hz⟩ <;>
  · show SymmetricProductSpace.mk ![(z : ℂ), (starRingEnd ℂ) z] = _
    simp [hz]

/-- The class of the disk of conjugate pairs. -/
def pairClass : TriangleClass (torus circlePairs) (torus circlePairs) (torus circlePairs)
    (SymmetricProductSpace.mk ![-I, I]) (SymmetricProductSpace.mk ![-1, -1])
    (SymmetricProductSpace.mk ![I, -I]) :=
  Quot.mk _ ⟨conjPair, isWhitneyTriangle_conjPair⟩

/-- Value in dimension two. At the centre both points of the disk `z ↦ {z, conj z}` are `0`, which
is no transverse crossing: moved off that double point, the class has multiplicity zero at `0` and
no other number. -/
theorem isTriangleMultiplicity_pairClass_iff {n : ℤ} :
    IsTriangleMultiplicity (0 : ℂ) pairClass n ↔ n = 0 := by
  have hw' : ∀ k, (0 : ℂ) ∉ circlePairs k := fun _ h => by simpa using mem_sphere_zero_iff_norm.1 h
  rw [pairClass, isTriangleMultiplicity_mk_iff hw' hw' hw']
  exact ⟨fun h => h.unique SymmetricProductSpace.mk_surjective hasDiscWinding_conjPair,
    fun h => h ▸ hasDiscWinding_conjPair⟩

/-- Value in every dimension. A constant triangle does not meet the divisor of a point outside
its tuple: it has multiplicity zero there. -/
theorem isTriangleMultiplicity_const {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {Tα Tβ Tγ : Set (SymmetricProductSpace S d)}
    {x : SymmetricProductSpace S d}
    (h : IsWhitneyTriangle Tα Tβ Tγ x x x (ContinuousMap.const (closedBall (0 : ℂ) 1) x)) {p : S}
    (hp : ∀ q, SymmetricProductSpace.mk q = x → ∀ k, q k ≠ p) :
    IsTriangleMultiplicity p (Quot.mk _ ⟨_, h⟩ : TriangleClass Tα Tβ Tγ x x x) 0 := by
  refine ⟨_, h, rfl, ∅, fun _ => 0, fun z hz => ?_, by simp, by simp⟩
  simp only [Finset.notMem_empty, iff_false]
  rintro ⟨q, hq, k, hk⟩
  unfold diskExtension at hq
  rw [dif_pos hz] at hq
  exact hp q hq k hk

/-- Values on a closed surface. The class of the triangle on the torus has multiplicity one
inside, zero outside and no other numbers; it avoids the outside point and not the inside one. -/
theorem isTriangleMultiplicity_torus :
    (∀ n, IsTriangleMultiplicity (AngleTorus.proj (π * ⟨1 / 4, 1 / 4⟩))
        TorusTriangle.triangleClass n ↔ n = 1) ∧
      IsWFreeTriangle ![AngleTorus.proj (π * ⟨3 / 2, 1 / 2⟩)] TorusTriangle.triangleClass ∧
      ¬ IsWFreeTriangle ![AngleTorus.proj (π * ⟨1 / 4, 1 / 4⟩)] TorusTriangle.triangleClass := by
  refine ⟨fun n => TorusTriangle.isTriangleMultiplicity_inside, fun i n => ?_, fun h => ?_⟩
  · rw [Subsingleton.elim i 0]
    exact TorusTriangle.isTriangleMultiplicity_outside
  · exact one_ne_zero ((h 0 1).1 (TorusTriangle.isTriangleMultiplicity_inside.2 rfl))

/-- Property in every dimension. At a point off the curves every class has exactly one
multiplicity. -/
theorem existsUnique_multiplicity {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Set S} {p : S}
    (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k) (hpc : ∀ k, p ∉ c k)
    {x y v : SymmetricProductSpace S d}
    (ψ : TriangleClass (torus a) (torus b) (torus c) x y v) :
    ∃! n, IsTriangleMultiplicity p ψ n :=
  existsUnique_isTriangleMultiplicity hpa hpb hpc ψ

/-- Property. The multiplicity adds when a class of disks is spliced at the first vertex. -/
theorem multiplicity_spliceFirst {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Set S} {p : S}
    (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k) (hpc : ∀ k, p ∉ c k)
    {x x' y v : SymmetricProductSpace S d} {φ : WhitneyClass (torus a) (torus b) x x'}
    {ψ : TriangleClass (torus a) (torus b) (torus c) x' y v} {n m : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a b p φ n)
    (hm : IsTriangleMultiplicity p ψ m) :
    IsTriangleMultiplicity p (spliceFirst φ ψ) (n + m) :=
  isTriangleMultiplicity_spliceFirst hpa hpb hpc hn hm

section Triples

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x y v : SymmetricProductSpace S d}

/-- Proposition 8.3 for genus three or more: the classes are an affine copy of the integers and the
triply periodic domains. A class, a domain `P` and an integer `k` give one class, whose
multiplicities are those of the first plus `P` plus `k`. So the whole surface, `P = 0` and `k = 1`,
counts one everywhere, and `P` counts zero at the basepoint. -/
theorem existsUnique_triangleClass (hT : IsPointedTriple a b c z) (hd : 3 ≤ d)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    {P : S → ℤ} (hP : IsTriplyPeriodicDomain a b c z P) (k : ℤ) :
    ∃! ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v,
      ∀ p ∈ offTriple a b c, ∃ n,
        IsTriangleMultiplicity p ψ n ∧ IsTriangleMultiplicity p ψ' (n + P p + k) :=
  FurtherTheory.existsUnique_triangleClass_add hT hd ψ hP k

/-- Proposition 8.3, onto: two classes with the same vertices differ by a triply periodic domain and
an integer. -/
theorem exists_periodic_of_triangleClass (hT : IsPointedTriple a b c z)
    (ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    ∃ (P : S → ℤ) (k : ℤ), IsTriplyPeriodicDomain a b c z P ∧ ∀ p ∈ offTriple a b c, ∃ n,
      IsTriangleMultiplicity p ψ n ∧ IsTriangleMultiplicity p ψ' (n + P p + k) :=
  FurtherTheory.exists_periodic_of_triangleClass hT ψ ψ'

/-- The velocity of a smoothly embedded circle does not vanish. -/
private theorem deriv_ne_zero_of_isSmoothEmbedding {f : Circle → S}
    (h : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (s : Circle) :
    deriv (fun θ : ℝ => chartAt ℂ (f s) (f (s * Circle.exp θ))) 0 ≠ 0 := by
  obtain ⟨α, rfl⟩ : ∃ α, Circle.exp α = s := ⟨_, Circle.exp_arg s⟩
  intro h0
  have hz : Circle.exp α * Circle.exp 0 = Circle.exp α := by
    rw [Circle.exp_zero, mul_one]
  have hi := h.isImmersion.isImmersionAt (Circle.exp α)
  have hs : Circle.exp α ∈ hi.domChart.source := hi.mem_domChart_source
  have hw : ∀ t ∈ hi.domChart.source, hi.codChart (f t) = hi.equiv (hi.domChart t, 0) := by
    intro t ht
    have hD : t ∈ (hi.domChart.extend (𝓡 1)).source := by
      rwa [OpenPartialHomeomorph.extend_source]
    have h1 := hi.writtenInCharts ((hi.domChart.extend (𝓡 1)).map_source hD)
    exact (congrArg (fun r => hi.codChart (f r))
      ((hi.domChart.extend (𝓡 1)).left_inv hD)).symm.trans h1
  let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) hi.complement).comp
      (hi.equiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) × hi.complement)
  have hLt : ∀ t ∈ hi.domChart.source, L (hi.codChart (f t)) = hi.domChart t := by
    intro t ht
    rw [hw t ht]
    exact congrArg Prod.fst (hi.equiv.symm_apply_apply (hi.domChart t, 0))
  have e : (chartAt ℂ (f (Circle.exp α))).symm
      (chartAt ℂ (f (Circle.exp α)) (f (Circle.exp α))) = f (Circle.exp α) :=
    (chartAt ℂ (f (Circle.exp α))).left_inv (mem_chart_source ℂ _)
  -- a smooth left inverse of the curve near the point
  have c0 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ (f (Circle.exp α))).symm
      (chartAt ℂ (f (Circle.exp α))).target := contMDiffOn_chart_symm
  have c1 := c0.contMDiffAt ((chartAt ℂ (f (Circle.exp α))).open_target.mem_nhds
    (mem_chart_target ℂ (f (Circle.exp α))))
  have c2 := (contMDiffOn_of_mem_maximalAtlas hi.codChart_mem_maximalAtlas).contMDiffAt
    (hi.codChart.open_source.mem_nhds hi.mem_codChart_source)
  have c3 := (L.contDiff (n := ∞)).contMDiff.contMDiffAt.comp_of_eq (c2.comp_of_eq c1 e) rfl
  have c4 := (contMDiffOn_symm_of_mem_maximalAtlas hi.domChart_mem_maximalAtlas).contMDiffAt
    (hi.domChart.open_target.mem_nhds (hi.domChart.map_source hs))
  have c5 : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun t : Circle => (t : ℂ)) := by
    haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    first
      | exact contMDiff_coe_sphere
      | exact contMDiff_coe_sphere (E := ℂ) (n := 1)
      | (set_option backward.isDefEq.respectTransparency false in
          exact contMDiff_coe_sphere (E := ℂ) (n := 1))
  have hG := c5.contMDiffAt.comp_of_eq (c4.comp_of_eq c3
    ((congrArg (fun q => L (hi.codChart q)) e).trans (hLt _ hs))) rfl
  have dG : DifferentiableAt ℝ (fun w : ℂ => ((hi.domChart.symm (L (hi.codChart
      ((chartAt ℂ (f (Circle.exp α))).symm w))) : Circle) : ℂ))
      (chartAt ℂ (f (Circle.exp α)) (f (Circle.exp α))) :=
    (contMDiffAt_iff_contDiffAt.1 hG).differentiableAt (by simp)
  -- the curve in the chart
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      fun θ : ℝ => f (Circle.exp α * Circle.exp θ) := by
    have h1 := (h.contMDiff.comp contMDiff_circleExp).comp
      (contDiff_const.add contDiff_id : ContDiff ℝ ∞ fun θ : ℝ => α + θ).contMDiff
    simpa only [Function.comp_def, Circle.exp_add] using h1
  have g0 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ (f (Circle.exp α)))
      (chartAt ℂ (f (Circle.exp α))).source := contMDiffOn_chart
  have g1 := (g0.contMDiffAt ((chartAt ℂ (f (Circle.exp α))).open_source.mem_nhds
    (mem_chart_source ℂ (f (Circle.exp α))))).comp_of_eq (hc.contMDiffAt (x := (0 : ℝ)))
      (congrArg f hz)
  have dγ : DifferentiableAt ℝ (fun θ : ℝ =>
      chartAt ℂ (f (Circle.exp α)) (f (Circle.exp α * Circle.exp θ))) 0 :=
    (contMDiffAt_iff_contDiffAt.1 g1).differentiableAt (by simp)
  have hγ := dγ.hasDerivAt
  rw [h0] at hγ
  have k1 := dG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ
    (congrArg (fun t => chartAt ℂ (f (Circle.exp α)) (f t)) hz.symm)
  have n1 : ∀ᶠ θ : ℝ in 𝓝 0, Circle.exp α * Circle.exp θ ∈ hi.domChart.source := by
    have hcont : Continuous fun θ : ℝ => Circle.exp α * Circle.exp θ :=
      continuous_const.mul Circle.exp.continuous
    refine hcont.continuousAt.eventually_mem (hi.domChart.open_source.mem_nhds ?_)
    show Circle.exp α * Circle.exp 0 ∈ hi.domChart.source
    rw [hz]
    exact hs
  have n2 : ∀ᶠ θ : ℝ in 𝓝 0, f (Circle.exp α * Circle.exp θ) ∈
      (chartAt ℂ (f (Circle.exp α))).source := by
    refine hc.continuous.continuousAt.eventually_mem
      ((chartAt ℂ (f (Circle.exp α))).open_source.mem_nhds ?_)
    show f (Circle.exp α * Circle.exp 0) ∈ (chartAt ℂ (f (Circle.exp α))).source
    rw [hz]
    exact mem_chart_source ℂ _
  have k3 : HasDerivAt (fun θ : ℝ => ((Circle.exp α * Circle.exp θ : Circle) : ℂ)) _ 0 :=
    k1.congr_of_eventuallyEq (by
      filter_upwards [n1, n2] with θ h1 h2
      show _ = ((hi.domChart.symm (L (hi.codChart ((chartAt ℂ (f (Circle.exp α))).symm
        (chartAt ℂ (f (Circle.exp α)) (f (Circle.exp α * Circle.exp θ)))))) : Circle) : ℂ)
      rw [(chartAt ℂ (f (Circle.exp α))).left_inv h2, hLt _ h1, hi.domChart.left_inv h1])
  have b : HasDerivAt (fun θ : ℝ => Complex.exp (θ * I)) I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp
  have k4 : HasDerivAt (fun θ : ℝ => ((Circle.exp α * Circle.exp θ : Circle) : ℂ))
      ((Circle.exp α : ℂ) * I) 0 := by
    simpa only [Circle.coe_mul, Circle.coe_exp] using b.const_mul (Circle.exp α : ℂ)
  have k5 := k3.unique k4
  rw [map_zero] at k5
  exact mul_ne_zero (Circle.coe_ne_zero _) I_ne_zero k5.symm

open HeegaardFloer.CurveFamily in
/-- Disjoint smoothly embedded circles are a family of curves. -/
private theorem isCurveFamily_of_isSmoothEmbedding {a : Fin d → Circle → S}
    (h : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hd : Pairwise (Function.onFun Disjoint (range ∘ a))) : IsCurveFamily a := by
  have hexp : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ) :=
    fun i => (h i).contMDiff.comp contMDiff_circleExp
  have hinj : ∀ i, Function.Injective (a i) := fun i => (h i).isEmbedding.injective
  constructor
  all_goals first
    | exact hd
    | exact fun i j hij => hd hij
    | exact hinj
    | exact h
    | exact hexp
    | exact fun i => (hexp i).of_le (by simp)
    | exact fun i => (h i).contMDiff
    | exact fun i => (h i).contMDiff.of_le (by simp)
    | exact fun i => (h i).contMDiff.continuous
    | exact fun i s => deriv_ne_zero_of_isSmoothEmbedding (h i) s

open HeegaardFloer.CurveFamily in
/-- Curves whose crossings have a sign cross transversally. -/
private theorem crosses_of_crossingSign_ne_zero {a b : Fin d → Circle → S}
    (h : ∀ (i j : Fin d) (s t : Circle), a i s = b j t → crossingSign (a i) (b j) s t ≠ 0) :
    Crosses a b := by
  intro i j s t e h0
  refine h i j s t e ?_
  first
    | exact h0
    | simp [crossingSign, h0]

/-- Proposition 8.3 in genus two. The source identifies classes there, by the action of `π₁` on `π₂`
or by stabilising. Adding a fixed point `e` to all tuples does so: it joins two classes exactly
when their multiplicities are equal, and every domain and integer are still attained. -/
theorem addPoint_eq_iff (hT : IsPointedTriple a b c z) (hd : 2 ≤ d) (e : S)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    (∀ ψ', FurtherTheory.addPoint e ψ = FurtherTheory.addPoint e ψ' ↔
      ∀ p ∈ offTriple a b c, ∃ n, IsTriangleMultiplicity p ψ n ∧ IsTriangleMultiplicity p ψ' n) ∧
    ∀ P, IsTriplyPeriodicDomain a b c z P → ∀ k : ℤ,
      ∃ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v,
        ∀ p ∈ offTriple a b c, ∃ n,
          IsTriangleMultiplicity p ψ n ∧ IsTriangleMultiplicity p ψ' (n + P p + k) := by
  refine ⟨fun ψ' => (FurtherTheory.addPoint_eq_iff hT.1 hd
    (isCurveFamily_of_isSmoothEmbedding hT.2.1.1 hT.2.1.2.1)
    (isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1)
    (isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1)
    (crosses_of_crossingSign_ne_zero hT.2.2.2.2.1)
    (crosses_of_crossingSign_ne_zero hT.2.2.2.2.2.2.1)
    (crosses_of_crossingSign_ne_zero hT.2.2.2.2.2.1) e ψ ψ').trans ?_,
    fun P hP k => FurtherTheory.exists_triangleClass_add hT hd ψ hP k⟩
  refine forall_congr' fun p => ?_
  simp [offTriple, Manifold3.circleSet]

end Triples

/-! ### Index -/

section Transport

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X']

/-- A diffeomorphism of two models carries the indices of a triangle to those of its image. -/
theorem hasTriangleIndex_comp (Φ : X ≃ₘ^1⟮𝓘(ℂ, Fin d → ℂ), 𝓘(ℂ, Fin d → ℂ)⟯ X')
    {q : (Fin d → S) → X} {a b c : Fin d → Set S} {x y v : X}
    {u : C(closedBall (0 : ℂ) 1, X)} {μ : ℤ} (h : HasTriangleIndex q a b c x y v u μ) :
    HasTriangleIndex (Φ ∘ q) a b c (Φ x) (Φ y) (Φ v)
      ((Φ.toHomeomorph : C(X, X')).comp u) μ := by
  obtain ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, ha, hc, hb, hx, hy, hv, hμ⟩ := h
  exact ⟨_, ϑa, ϑb, ϑc, Θx, Θy, Θv, MaslovTransport.isTrivialization_comp Φ hΨ,
    MaslovTransport.isBoundaryAngle_comp Φ ha, MaslovTransport.isBoundaryAngle_comp Φ hc,
    MaslovTransport.isBoundaryAngle_comp Φ hb, MaslovTransport.isCornerAngle_comp Φ hx,
    MaslovTransport.isCornerAngle_comp Φ hy, MaslovTransport.isCornerAngle_comp Φ hv, hμ⟩

/-- The indices of a triangle do not change under a diffeomorphism of models. -/
theorem hasTriangleIndex_comp_iff (Φ : X ≃ₘ^1⟮𝓘(ℂ, Fin d → ℂ), 𝓘(ℂ, Fin d → ℂ)⟯ X')
    (q : (Fin d → S) → X) (a b c : Fin d → Set S) (x y v : X)
    (u : C(closedBall (0 : ℂ) 1, X)) (μ : ℤ) :
    HasTriangleIndex (Φ ∘ q) a b c (Φ x) (Φ y) (Φ v) ((Φ.toHomeomorph : C(X, X')).comp u) μ ↔
      HasTriangleIndex q a b c x y v u μ := by
  refine ⟨fun h => ?_, hasTriangleIndex_comp Φ⟩
  have h' := hasTriangleIndex_comp Φ.symm h
  have e1 : Φ.symm ∘ Φ ∘ q = q := funext fun p => Φ.symm_apply_apply (q p)
  have e2 : (Φ.symm.toHomeomorph : C(X', X)).comp ((Φ.toHomeomorph : C(X, X')).comp u) = u :=
    ContinuousMap.ext fun z => Φ.symm_apply_apply (u z)
  rwa [e1, e2, Φ.symm_apply_apply, Φ.symm_apply_apply, Φ.symm_apply_apply] at h'

end Transport

/-- The indices of a disk of the first symmetric product are those of the disk of the plane. -/
theorem hasTriangleIndex_symDisk_iff {A B C : Set ℂ} {x y v : ℂ}
    {u : C(closedBall (0 : ℂ) 1, ℂ)} {μ : ℤ} :
    HasTriangleIndex SymmetricProductSpace.mk (single A) (single B) (single C) (pt x) (pt y)
        (pt v) (symDisk u) μ ↔
      HasTriangleIndex (fun p : Fin 1 → ℂ => p) (single A) (single B) (single C) (fun _ => x)
        (fun _ => y) (fun _ => v) (planeDisk u) μ := by
  have h := hasTriangleIndex_comp_iff planeSym (fun p : Fin 1 → ℂ => p) (single A) (single B)
    (single C) (fun _ => x) (fun _ => y) (fun _ => v) (planeDisk u) μ
  have hp : ∀ w : ℂ, planeSym (fun _ : Fin 1 => w) = pt w := fun w =>
    CoefficientDiffeomorph.plane_apply 1 _
  rwa [planeSym_comp, hp, hp, hp] at h

/-- The index of a triangle in the plane is read off from the turning of the tangent lines along
the edges and from the corner angles, whatever the trivialisation. -/
theorem two_pi_mul_eq_of_hasTriangleIndex {A B C : Set ℂ} {x y v : ℂ}
    {u : C(closedBall (0 : ℂ) 1, ℂ)} {μ : ℤ}
    (h : HasTriangleIndex (fun p : Fin 1 → ℂ => p) (single A) (single B) (single C) (fun _ => x)
      (fun _ => y) (fun _ => v) (planeDisk u) μ)
    {va vc vb : ℝ → ℂ} {ga gc gb : ℝ → ℝ}
    (hga : ContinuousOn ga (Icc (-(π / 2)) (π / 2))) (hgc : ContinuousOn gc (Icc (π / 2) π))
    (hgb : ContinuousOn gb (Icc π (3 * π / 2)))
    (hva : ∀ t ∈ Icc (-(π / 2)) (π / 2),
      (∀ τ, IsTangentVector A (u (circlePt t)) τ → ∃ r : ℝ, τ = r * va t) ∧
        va t ^ 2 = Complex.exp (ga t * I))
    (hvc : ∀ t ∈ Icc (π / 2) π,
      (∀ τ, IsTangentVector C (u (circlePt t)) τ → ∃ r : ℝ, τ = r * vc t) ∧
        vc t ^ 2 = Complex.exp (gc t * I))
    (hvb : ∀ t ∈ Icc π (3 * π / 2),
      (∀ τ, IsTangentVector B (u (circlePt t)) τ → ∃ r : ℝ, τ = r * vb t) ∧
        vb t ^ 2 = Complex.exp (gb t * I))
    {θx θy θv : ℝ}
    (hx : ∀ Θ, IsCornerAngle (fun p : Fin 1 → ℂ => p) (single A) (single B) (fun _ => x) Θ →
      Θ = θx)
    (hy : ∀ Θ, IsCornerAngle (fun p : Fin 1 → ℂ => p) (single B) (single C) (fun _ => y) Θ →
      Θ = θy)
    (hv : ∀ Θ, IsCornerAngle (fun p : Fin 1 → ℂ => p) (single A) (single C) (fun _ => v) Θ →
      Θ = θv) :
    2 * π * μ = (ga (π / 2) - ga (-(π / 2))) + (gc π - gc (π / 2)) +
      (gb (3 * π / 2) - gb π) + 2 * (θv - θx - θy) := by
  obtain ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, ha, hc, hb, h1, h2, h3, hμ⟩ := h
  rw [← hx Θx h1, ← hy Θy h2, ← hv Θv h3]
  linarith [TriangleTurning.increase_eq_of_isBoundaryAngle hΨ ha hc hb hga hgc hgb hva hvc hvb]

/-- An integer `m` with `2π μ = 2π m` is `μ`. -/
theorem eq_of_two_pi_mul {μ m : ℤ} (h : 2 * π * μ = 2 * π * m) : μ = m := by
  exact_mod_cast mul_left_cancel₀ (show (2 * π) ≠ 0 by positivity) h

/-- In the plane, every disk with the edges on the three lines and the vertices in the order of
the triangle has index zero, and no other index. -/
theorem hasTriangleIndex_lines_iff {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyTriangle horizontal vertical oblique 0 I 1 u) {μ : ℤ} :
    HasTriangleIndex (fun p : Fin 1 → ℂ => p) (single horizontal) (single vertical)
      (single oblique) (fun _ => 0) (fun _ => I) (fun _ => 1) (planeDisk u) μ ↔ μ = 0 := by
  obtain ⟨-, -, -, hA, hC, hB⟩ := arcs_of_isWhitneyTriangle hu
  obtain ⟨q1, q2, q3⟩ := sq_unit_vectors
  constructor
  · intro h
    have key := two_pi_mul_eq_of_hasTriangleIndex h (ga := fun _ => 0) (gc := fun _ => 3 * π / 2)
      (gb := fun _ => π) continuousOn_const continuousOn_const continuousOn_const
      (fun t ht => ⟨fun τ => tangent_lines.1 (hA t ht), q1⟩)
      (fun t ht => ⟨fun τ => tangent_lines.2.2 (hC t ht), q3⟩)
      (fun t ht => ⟨fun τ => tangent_lines.2.1 (hB t ht), q2⟩)
      (fun Θ h => isCornerAngle_zero.1 h) (fun Θ h => PlaneTriangle.isCornerAngle_I.1 h)
      (fun Θ h => (isCornerAngle_reverse.1 Θ).1 h)
    refine eq_of_two_pi_mul ?_
    rw [key]
    push_cast
    ring
  · rintro rfl
    exact ⟨fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ), fun _ => 0, fun _ => π,
      fun _ => 3 * π / 2, π / 2, π / 4, 3 * π / 4,
      (isTrivialization_iff _ _).2 fun _ _ =>
        ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩,
      isBoundaryAngle_of continuousOn_const fun t ht =>
        ⟨hA t ht, (isTangentVector_horizontal_iff (hA t ht)).2 ⟨1, by simp⟩, q1⟩,
      isBoundaryAngle_of continuousOn_const fun t ht =>
        ⟨hC t ht, (isTangentVector_oblique_iff (hC t ht)).2 ⟨(Real.sqrt 2)⁻¹, rfl⟩, q3⟩,
      isBoundaryAngle_of continuousOn_const fun t ht =>
        ⟨hB t ht, (isTangentVector_vertical_iff (hB t ht)).2 ⟨1, by simp⟩, q2⟩,
      isCornerAngle_zero.2 rfl, PlaneTriangle.isCornerAngle_I.2 rfl,
      (isCornerAngle_reverse.1 _).2 rfl, by push_cast; ring⟩

/-- Value. The index of every class of triangles between the three lines, with the vertices in
the order of the source's figure, is zero and no other: the convex triangle is rigid. -/
theorem isTriangleIndex_lines_iff (ψ : TriangleClass (torus (single horizontal))
    (torus (single vertical)) (torus (single oblique)) (pt 0) (pt I) (pt 1)) (μ : ℤ) :
    IsTriangleIndex (single horizontal) (single vertical) (single oblique) ψ μ ↔ μ = 0 := by
  constructor
  · rintro ⟨U, hU, -, hμ⟩
    obtain ⟨u, rfl⟩ := exists_eq_symDisk U
    exact (hasTriangleIndex_lines_iff (isWhitneyTriangle_symDisk_iff.1 hU)).1
      (hasTriangleIndex_symDisk_iff.1 hμ)
  · rintro rfl
    induction ψ using Quot.ind with
    | _ U =>
      obtain ⟨U, hU⟩ := U
      obtain ⟨u, rfl⟩ := exists_eq_symDisk U
      exact ⟨_, hU, rfl, hasTriangleIndex_symDisk_iff.2
        ((hasTriangleIndex_lines_iff (isWhitneyTriangle_symDisk_iff.1 hU)).2 rfl)⟩

/-- Value. With the vertices in the other order every class between the three lines has index
`-1` and no other. -/
theorem isTriangleIndex_mirror_iff (ψ : TriangleClass (torus (single horizontal))
    (torus (single oblique)) (torus (single vertical)) (pt 1) (pt I) (pt 0)) (μ : ℤ) :
    IsTriangleIndex (single horizontal) (single oblique) (single vertical) ψ μ ↔ μ = -1 := by
  obtain ⟨q1, q2, q3⟩ := sq_unit_vectors
  constructor
  · rintro ⟨U, hU, -, hμ⟩
    obtain ⟨u, rfl⟩ := exists_eq_symDisk U
    obtain ⟨-, -, -, hA, hC, hB⟩ :=
      arcs_of_isWhitneyTriangle (isWhitneyTriangle_symDisk_iff.1 hU)
    have key := two_pi_mul_eq_of_hasTriangleIndex (hasTriangleIndex_symDisk_iff.1 hμ)
      (ga := fun _ => 0) (gc := fun _ => π) (gb := fun _ => 3 * π / 2) continuousOn_const
      continuousOn_const continuousOn_const
      (fun t ht => ⟨fun τ => tangent_lines.1 (hA t ht), q1⟩)
      (fun t ht => ⟨fun τ => tangent_lines.2.1 (hC t ht), q2⟩)
      (fun t ht => ⟨fun τ => tangent_lines.2.2 (hB t ht), q3⟩)
      (fun Θ h => (isCornerAngle_reverse.1 Θ).1 h) (fun Θ h => (isCornerAngle_reverse.2 Θ).1 h)
      (fun Θ h => isCornerAngle_zero.1 h)
    refine eq_of_two_pi_mul ?_
    rw [key]
    push_cast
    ring
  · rintro rfl
    induction ψ using Quot.ind with
    | _ U =>
      obtain ⟨U, hU⟩ := U
      obtain ⟨u, rfl⟩ := exists_eq_symDisk U
      obtain ⟨-, -, -, hA, hC, hB⟩ :=
        arcs_of_isWhitneyTriangle (isWhitneyTriangle_symDisk_iff.1 hU)
      exact ⟨_, hU, rfl, hasTriangleIndex_symDisk_iff.2
        ⟨fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ), fun _ => 0, fun _ => 3 * π / 2,
          fun _ => π, 3 * π / 4, 3 * π / 4, π / 2,
          (isTrivialization_iff _ _).2 fun _ _ =>
            ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩,
          isBoundaryAngle_of continuousOn_const fun t ht =>
            ⟨hA t ht, (isTangentVector_horizontal_iff (hA t ht)).2 ⟨1, by simp⟩, q1⟩,
          isBoundaryAngle_of continuousOn_const fun t ht =>
            ⟨hC t ht, (isTangentVector_vertical_iff (hC t ht)).2 ⟨1, by simp⟩, q2⟩,
          isBoundaryAngle_of continuousOn_const fun t ht =>
            ⟨hB t ht, (isTangentVector_oblique_iff (hB t ht)).2 ⟨(Real.sqrt 2)⁻¹, rfl⟩, q3⟩,
          (isCornerAngle_reverse.1 _).2 rfl, (isCornerAngle_reverse.2 _).2 rfl,
          isCornerAngle_zero.2 rfl, by push_cast; ring⟩⟩

/-- The quarter of the unit disk is a triangle between the real axis, the imaginary axis and the
circle. -/
theorem isWhitneyTriangle_roundDisk :
    IsWhitneyTriangle horizontal vertical (sphere (0 : ℂ) 1) 0 I 1 RoundTriangle.roundDisk :=
  ⟨fun z hz => (RoundTriangle.roundDisk_corners z).1 hz,
    fun z hz => (RoundTriangle.roundDisk_corners z).2.2 hz,
    fun z hz => (RoundTriangle.roundDisk_corners z).2.1 hz,
    fun z hz => (RoundTriangle.roundDisk_mem z hz).1,
    fun z hz => (RoundTriangle.roundDisk_mem z hz).2.2,
    fun z hz h hi => ((RoundTriangle.roundDisk_mem z hz).2.1 h hi).1⟩

/-- Value. The quarter of the disk has index zero and no other: the turn of its round edge enters
with the counterclockwise sign. -/
theorem hasTriangleIndex_roundDisk_iff {μ : ℤ} :
    HasTriangleIndex (fun p : Fin 1 → ℂ => p) (single horizontal) (single vertical)
      (single (sphere (0 : ℂ) 1)) (fun _ => 0) (fun _ => I) (fun _ => 1)
      (planeDisk RoundTriangle.roundDisk) μ ↔ μ = 0 := by
  obtain ⟨-, -, -, hA, -, hB⟩ := arcs_of_isWhitneyTriangle isWhitneyTriangle_roundDisk
  obtain ⟨q1, q2, -⟩ := sq_unit_vectors
  constructor
  · intro h
    have key := two_pi_mul_eq_of_hasTriangleIndex h (ga := fun _ => 0)
      (gc := RoundTriangle.angle) (gb := fun _ => π) continuousOn_const
      RoundTriangle.continuousOn_angle continuousOn_const
      (fun t ht => ⟨fun τ => tangent_lines.1 (hA t ht), q1⟩)
      (fun t ht => ⟨fun τ => ((RoundTriangle.tangent_round ht).1 τ).1,
        (RoundTriangle.tangent_round ht).2⟩)
      (fun t ht => ⟨fun τ => tangent_lines.2.1 (hB t ht), q2⟩)
      (fun Θ h => isCornerAngle_zero.1 h) (fun Θ h => RoundTriangle.isCornerAngle_I.1 h)
      (fun Θ h => RoundTriangle.isCornerAngle_one.1 h)
    refine eq_of_two_pi_mul ?_
    rw [key, RoundTriangle.angle_sub]
    push_cast
    ring
  · rintro rfl
    exact ⟨fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ), fun _ => 0, fun _ => π,
      RoundTriangle.angle, π / 2, π / 2, π / 2,
      (isTrivialization_iff _ _).2 fun _ _ =>
        ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩,
      isBoundaryAngle_of continuousOn_const fun t ht =>
        ⟨hA t ht, (isTangentVector_horizontal_iff (hA t ht)).2 ⟨1, by simp⟩, q1⟩,
      isBoundaryAngle_of RoundTriangle.continuousOn_angle fun t ht =>
        ⟨(RoundTriangle.roundDisk_circlePt ht).1,
          ((RoundTriangle.tangent_round ht).1 _).2 ⟨1, by simp⟩,
          (RoundTriangle.tangent_round ht).2⟩,
      isBoundaryAngle_of continuousOn_const fun t ht =>
        ⟨hB t ht, (isTangentVector_vertical_iff (hB t ht)).2 ⟨1, by simp⟩, q2⟩,
      isCornerAngle_zero.2 rfl, RoundTriangle.isCornerAngle_I.2 rfl,
      RoundTriangle.isCornerAngle_one.2 rfl, by
        rw [RoundTriangle.angle_sub]
        push_cast
        ring⟩

/-- Value. The class of the quarter of the disk in the first symmetric product has index zero. -/
theorem isTriangleIndex_roundDisk :
    IsTriangleIndex (single horizontal) (single vertical) (single (sphere (0 : ℂ) 1))
      (Quot.mk _ ⟨symDisk RoundTriangle.roundDisk,
        isWhitneyTriangle_symDisk_iff.2 isWhitneyTriangle_roundDisk⟩ :
        TriangleClass (torus (single horizontal)) (torus (single vertical))
          (torus (single (sphere (0 : ℂ) 1))) (pt 0) (pt I) (pt 1)) 0 :=
  ⟨_, _, rfl, hasTriangleIndex_symDisk_iff.2 (hasTriangleIndex_roundDisk_iff.2 rfl)⟩

open HeegaardFloer.CurveFamily in
/-- Property in every dimension. For three families of curves that cross in pairs every class has
exactly one index. -/
theorem existsUnique_index {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {a b c : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c)
    (hac : Crosses a c) {x y v : SymmetricProductSpace S d}
    (ψ : TriangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v) :
    ∃! μ, IsTriangleIndex (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      ψ μ :=
  Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac ψ

open HeegaardFloer.CurveFamily in
/-- Property in every dimension. The index adds when a class of disks is spliced at the first
vertex. -/
theorem index_spliceFirst {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {a b c : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c)
    (hac : Crosses a c) {x x' y v : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus fun k => range (a k)) (torus fun k => range (b k)) x x'}
    {ψ : TriangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x' y v} {μ ν : ℤ}
    (hφ : IsMaslovIndex (fun k => range (a k)) (fun k => range (b k)) φ μ)
    (hψ : IsTriangleIndex (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      ψ ν) :
    IsTriangleIndex (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      (spliceFirst φ ψ) (μ + ν) :=
  Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hφ hψ

/-! ### The symmetric square -/

section Square

/-- The points `0` and `5 + 3i` of the plane. -/
def pair : Fin 2 → ℂ := ![0, ⟨5, 3⟩]

/-- The horizontal lines through the two points. -/
def flat : Fin 2 → Set ℂ := fun k => {w | w.im = (pair k).im}

/-- The vertical lines through the two points. -/
def upright : Fin 2 → Set ℂ := fun k => {w | w.re = (pair k).re}

/-- The descending diagonal lines through the two points. -/
def slanted : Fin 2 → Set ℂ := fun k => {w | w.re + w.im = (pair k).re + (pair k).im}

/-- Each point lies on its three lines, with these tangent vectors. -/
theorem mem_pair_lines (k : Fin 2) :
    (pair k ∈ flat k ∧ IsTangentVector (flat k) (pair k) 1) ∧
      (pair k ∈ upright k ∧ IsTangentVector (upright k) (pair k) I) ∧
      (pair k ∈ slanted k ∧ IsTangentVector (slanted k) (pair k) (I - 1)) := by
  refine ⟨⟨rfl, (isTangentVector_horizontal_iff_exists rfl).2 ⟨1, by simp⟩⟩,
    ⟨rfl, (VietaModel.isTangentVector_vertical_iff_exists rfl).2 ⟨1, by simp⟩⟩, rfl, ?_⟩
  refine (isTangentVector_plane_iff (τ := I - 1)).2
    ⟨fun t => pair k + t * (I - 1), by simp, fun t => ?_, by fun_prop, ?_⟩
  · simp [slanted]
    ring
  · simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (I - 1)).const_add (pair k)

/-- Along a constant disk at the pair twice the argument of the determinant is constant. -/
theorem isBoundaryAngle_pair {L : Fin 2 → Set ℂ} {τ : ℂ} (hτ : τ ≠ 0)
    (h : ∀ k, pair k ∈ L k ∧ IsTangentVector (L k) (pair k) τ) (t₀ t₁ : ℝ) :
    IsBoundaryAngle VietaModel.vieta L (ContinuousMap.const _ (VietaModel.vieta pair))
      (fun _ => ContinuousLinearMap.id ℂ (Fin 2 → ℂ)) t₀ t₁
      fun _ => ((τ * τ * (pair 0 - pair 1)) ^ 2).arg := by
  refine VietaModel.isBoundaryAngle_of (P := fun _ => pair) (τ := fun _ _ => τ)
    continuousOn_const fun t _ => ⟨rfl, h, ‖(τ * τ * (pair 0 - pair 1)) ^ 2‖, norm_pos_iff.2 ?_,
      (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  refine pow_ne_zero _ (mul_ne_zero (mul_ne_zero hτ hτ) (sub_ne_zero.2 fun e => ?_))
  simp [pair, Complex.ext_iff] at e

/-- At the pair the angle from lines of direction `v` to lines of direction `w`. -/
theorem isCornerAngle_pair {L L' : Fin 2 → Set ℂ} {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : ∀ k, pair k ∈ L k ∧ IsTangentVector (L k) (pair k) v)
    (h' : ∀ k, pair k ∈ L' k ∧ IsTangentVector (L' k) (pair k) w) :
    IsCornerAngle VietaModel.vieta L L' (VietaModel.vieta pair) (2 * lineAngle v w) :=
  ⟨pair, fun _ => v, fun _ => w, rfl, fun k => ⟨(h k).1, (h k).2, hv,
    isTangentVector_mono (subset_iUnion L' k) (h' k).2, hw⟩, by rw [Fin.sum_univ_two]; ring⟩

/-- The unordered pair. -/
def pairPt : SymmetricProductSpace ℂ 2 := SymmetricProductSpace.mk pair

/-- The constant triangle at the pair, the lines in the order of the figure and in the other. -/
theorem isWhitneyTriangle_pair :
    IsWhitneyTriangle (torus flat) (torus upright) (torus slanted) pairPt pairPt pairPt
        (ContinuousMap.const _ pairPt) ∧
      IsWhitneyTriangle (torus flat) (torus slanted) (torus upright) pairPt pairPt pairPt
        (ContinuousMap.const _ pairPt) := by
  have hm : pairPt ∈ torus flat ∧ pairPt ∈ torus upright ∧ pairPt ∈ torus slanted :=
    ⟨⟨pair, fun k => (mem_pair_lines k).1.1, rfl⟩, ⟨pair, fun k => (mem_pair_lines k).2.1.1, rfl⟩,
      ⟨pair, fun k => (mem_pair_lines k).2.2.1, rfl⟩⟩
  exact ⟨(isWhitneyTriangle_const_iff _).2 ⟨rfl, rfl, rfl, hm.1, hm.2.1, hm.2.2⟩,
    (isWhitneyTriangle_const_iff _).2 ⟨rfl, rfl, rfl, hm.1, hm.2.2, hm.2.1⟩⟩

/-- Values in dimension two. At a common point of three pairs of lines the constant triangle has
index zero with the lines in the order of the figure, and index `-2` in the other order. -/
theorem isTriangleIndex_pair :
    IsTriangleIndex flat upright slanted (Quot.mk _ ⟨_, isWhitneyTriangle_pair.1⟩ :
        TriangleClass (torus flat) (torus upright) (torus slanted) pairPt pairPt pairPt) 0 ∧
      IsTriangleIndex flat slanted upright (Quot.mk _ ⟨_, isWhitneyTriangle_pair.2⟩ :
        TriangleClass (torus flat) (torus slanted) (torus upright) pairPt pairPt pairPt) (-2) := by
  have hq : (CoefficientDiffeomorph.square 1 : (Fin 2 → ℂ) → _) ∘ VietaModel.vieta =
      SymmetricProductSpace.mk := funext (CoefficientDiffeomorph.square_vieta 1)
  have he : CoefficientDiffeomorph.square 1 (VietaModel.vieta pair) = pairPt :=
    CoefficientDiffeomorph.square_vieta 1 pair
  have hu : ((CoefficientDiffeomorph.square 1).toHomeomorph :
      C(Fin 2 → ℂ, SymmetricProductSpace ℂ 2)).comp
        (ContinuousMap.const (closedBall (0 : ℂ) 1) (VietaModel.vieta pair)) =
      ContinuousMap.const _ pairPt := ContinuousMap.ext fun _ => he
  have hI : I - 1 ≠ 0 := fun h => by simpa using congrArg Complex.im h
  obtain ⟨l1, l2, l3⟩ : lineAngle 1 I = π / 2 ∧ lineAngle I (I - 1) = π / 4 ∧
      lineAngle 1 (I - 1) = 3 * π / 4 :=
    ⟨lineAngle_lines.1, lineAngle_lines.2.1, lineAngle_lines.2.2.1⟩
  have l4 : lineAngle (I - 1) I = 3 * π / 4 := lineAngle_lines.2.2.2
  have ht : IsTrivialization (ContinuousMap.const (closedBall (0 : ℂ) 1) (VietaModel.vieta pair))
      fun _ => ContinuousLinearMap.id ℂ (Fin 2 → ℂ) := (isTrivialization_iff _ _).2 fun _ _ =>
    ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩
  have hA := fun k => (mem_pair_lines k).1
  have hB := fun k => (mem_pair_lines k).2.1
  have hC := fun k => (mem_pair_lines k).2.2
  refine ⟨⟨_, _, rfl, ?_⟩, ⟨_, _, rfl, ?_⟩⟩ <;> rw [← hu, ← hq, ← he] <;>
    refine hasTriangleIndex_comp (CoefficientDiffeomorph.square 1) ?_
  · exact ⟨_, _, _, _, _, _, _, ht, isBoundaryAngle_pair one_ne_zero hA _ _,
      isBoundaryAngle_pair hI hC _ _, isBoundaryAngle_pair I_ne_zero hB _ _,
      isCornerAngle_pair one_ne_zero I_ne_zero hA hB, isCornerAngle_pair I_ne_zero hI hB hC,
      isCornerAngle_pair one_ne_zero hI hA hC, by rw [l1, l2, l3]; push_cast; ring⟩
  · exact ⟨_, _, _, _, _, _, _, ht, isBoundaryAngle_pair one_ne_zero hA _ _,
      isBoundaryAngle_pair I_ne_zero hB _ _, isBoundaryAngle_pair hI hC _ _,
      isCornerAngle_pair one_ne_zero hI hA hC, isCornerAngle_pair hI I_ne_zero hC hB,
      isCornerAngle_pair one_ne_zero I_ne_zero hA hB, by rw [l1, l3, l4]; push_cast; ring⟩

end Square

/-! ### A closed surface -/

section Torus

open TorusTriangle AngleTorus

/-- Value. On the torus of two angles every class of triangles between the three straight
circles, with the vertices in the order of the figure, has index zero and no other. -/
theorem isTriangleIndex_torus_iff (ψ : TriangleClass (torus (single meridian))
    (torus (single longitude)) (torus (single antidiagonal)) (torusPt 0) (torusPt (π * I))
    (torusPt π)) (μ : ℤ) :
    IsTriangleIndex (single meridian) (single longitude) (single antidiagonal) ψ μ ↔ μ = 0 := by
  obtain ⟨hA, hC, hB⟩ := (arcs_of_isWhitneyTriangle isWhitneyTriangle_triangleDisk).2.2.2
  have hq : (torusSym : (Fin 1 → AngleTorus) → _) ∘ (fun p : Fin 1 → AngleTorus => p) =
      SymmetricProductSpace.mk := rfl
  constructor
  · rintro ⟨U, -, -, hμ⟩
    have hU : (torusSym.toHomeomorph : C(Fin 1 → AngleTorus, _)).comp
        ((torusSym.symm.toHomeomorph : C(SymmetricProductSpace AngleTorus 1, _)).comp U) = U :=
      ContinuousMap.ext fun z => torusSym.apply_symm_apply (U z)
    rw [← hU, ← hq] at hμ
    obtain ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, ha, hc, hb, hx, hy, hv, hμ'⟩ :=
      (hasTriangleIndex_comp_iff torusSym _ _ _ _ _ _ _ _ μ).1 hμ
    exact (hasTriangleIndex_lines_iff isWhitneyTriangle_triangleDisk).1
      ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, (TorusModel.isTrivialization_planeDisk _).1 hΨ,
        isBoundaryAngle_plane hA (fun _ _ => isTangentVector_plane.1) ha,
        isBoundaryAngle_plane hC (fun _ _ => isTangentVector_plane.2.2) hc,
        isBoundaryAngle_plane hB (fun _ _ => isTangentVector_plane.2.1) hb,
        isCornerAngle_plane (L := horizontal) (M := vertical) (w := 0)
          (by simp [horizontal]) (by simp [vertical])
          (fun _ _ => isTangentVector_plane.1) (fun _ _ => isTangentVector_plane.2.1) hx,
        isCornerAngle_plane (L := vertical) (M := oblique) (w := I)
          (by simp [vertical]) (by simp [oblique])
          (fun _ _ => isTangentVector_plane.2.1) (fun _ _ => isTangentVector_plane.2.2) hy,
        isCornerAngle_plane (L := horizontal) (M := oblique) (w := 1)
          (by simp [horizontal]) (by simp [oblique])
          (fun _ _ => isTangentVector_plane.1) (fun _ _ => isTangentVector_plane.2.2) hv, hμ'⟩
  · rintro rfl
    induction ψ using Quot.ind with
    | _ U =>
      obtain ⟨U, hU⟩ := U
      refine ⟨U, hU, rfl, ?_⟩
      set W : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus) :=
        (torusSym.symm.toHomeomorph : C(SymmetricProductSpace AngleTorus 1, _)).comp U with hW
      have hUW : (torusSym.toHomeomorph : C(Fin 1 → AngleTorus, _)).comp W = U :=
        ContinuousMap.ext fun z => torusSym.apply_symm_apply (U z)
      have hWm : ∀ {A : Set AngleTorus} (t : ℝ), U (circlePt t) ∈ torus (single A) →
          W (circlePt t) 0 ∈ A := fun t h => by
        rw [← hUW] at h
        exact (mk_mem_torus_single_iff _).1 h
      obtain ⟨-, -, -, kA, kC, kB⟩ := arcs_of_isWhitneyTriangle hU
      obtain ⟨q1, q2, q3⟩ := sq_unit_vectors
      rw [← hUW, ← hq]
      refine hasTriangleIndex_comp torusSym (u := W) (x := fun _ => proj 0)
        (y := fun _ => proj (π * I)) (v := fun _ => proj π) ?_
      obtain ⟨l1, l2, l3, -⟩ := lineAngle_lines
      have hI1 : I - 1 ≠ 0 := fun h => by simpa using congrArg Complex.im h
      have m0 : proj 0 ∈ meridian ∧ proj 0 ∈ longitude :=
        ⟨show Circle.exp (0 : ℂ).im = 1 by simp, show Circle.exp (0 : ℂ).re = 1 by simp⟩
      have mI : proj (π * I) ∈ longitude ∧ proj (π * I) ∈ antidiagonal :=
        ⟨show Circle.exp (π * I : ℂ).re = 1 by simp,
          show Circle.exp (π * I : ℂ).re * Circle.exp (π * I : ℂ).im = Circle.exp π by simp⟩
      have mπ : proj (π : ℂ) ∈ meridian ∧ proj (π : ℂ) ∈ antidiagonal :=
        ⟨show Circle.exp (π : ℂ).im = 1 by simp,
          show Circle.exp (π : ℂ).re * Circle.exp (π : ℂ).im = Circle.exp π by simp⟩
      exact ⟨fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ), fun _ => 0, fun _ => π,
        fun _ => 3 * π / 2, π / 2, π / 4, 3 * π / 4,
        (TorusModel.isTrivialization_iff _ _).2 fun _ _ =>
          ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩,
        isBoundaryAngle_torus one_ne_zero (fun t ht => hWm t (kA t ht))
          (fun p hp => TorusModel.isTangentVector_one hp) (by simp),
        isBoundaryAngle_torus hI1 (fun t ht => hWm t (kC t ht))
          (fun p hp => isTangentVector_antidiagonal hp) (by
            have he : Complex.exp (((3 * π / 2 : ℝ) : ℂ) * I) = -I := by
              rw [← coe_circlePt, coe_circlePt_three_pi_div_two]
            rw [he, ← Complex.ofReal_pow, Complex.sq_norm]
            apply Complex.ext <;> norm_num [pow_two, Complex.normSq_apply]),
        isBoundaryAngle_torus I_ne_zero (fun t ht => hWm t (kB t ht))
          (fun p hp => TorusModel.isTangentVector_I hp) (by simp),
        l1 ▸ isCornerAngle_torus m0.1 (TorusModel.isTangentVector_one m0.1) one_ne_zero
          (TorusModel.isTangentVector_I m0.2) I_ne_zero,
        l2 ▸ isCornerAngle_torus mI.1 (TorusModel.isTangentVector_I mI.1) I_ne_zero
          (isTangentVector_antidiagonal mI.2) hI1,
        l3 ▸ isCornerAngle_torus mπ.1 (TorusModel.isTangentVector_one mπ.1) one_ne_zero
          (isTangentVector_antidiagonal mπ.2) hI1,
        by push_cast; ring⟩

end Torus

/-! ### Ends of the triangle -/

/-- The strip coordinate `t` at the ends: the point of the disk over `s + i t` lies in the
neighbourhood of `-i` of size `T` exactly when `t < -T`, and in that of `i` exactly when `T < t`. -/
theorem stripMap_mem_end_iff {T : ℝ} {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) :
    (stripMap w ∈ incomingEnd T ↔ w.im < -T) ∧ (stripMap w ∈ outgoingEnd T ↔ T < w.im) := by
  have hh := halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero h0 h1)
  set z := stripMap w with hz
  have hd : 1 - I * z ≠ 0 := fun h => Complex.exp_ne_zero (π * I * w) (by
    rw [← hh, halfPlanePoint, h, div_zero])
  have hn : ‖1 + I * z‖ = Real.exp (-(π * w.im)) * ‖1 - I * z‖ := by
    have h2 := congrArg norm hh
    rw [halfPlanePoint, norm_div, norm_mul, norm_I, one_mul, Complex.norm_exp,
      div_eq_iff (norm_ne_zero_iff.2 hd)] at h2
    rw [h2]
    simp
  have hp : 0 < ‖1 - I * z‖ := norm_pos_iff.2 hd
  constructor
  · show Real.exp (π * T) * ‖1 - I * z‖ < ‖1 + I * z‖ ↔ _
    rw [hn, mul_lt_mul_iff_left₀ hp, Real.exp_lt_exp]
    constructor <;> intro h <;> nlinarith [Real.pi_pos]
  · show Real.exp (π * T) * ‖1 + I * z‖ < ‖1 - I * z‖ ↔ _
    rw [hn, ← mul_assoc, mul_lt_iff_lt_one_left hp, ← Real.exp_add, Real.exp_lt_one_iff]
    constructor <;> intro h <;> nlinarith [Real.pi_pos]

/-- Value. For `T ≥ 1` each end lies within `1 / 5` of its vertex. -/
theorem norm_le_of_mem_end {T : ℝ} (hT : 1 ≤ T) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (z ∈ incomingEnd T → ‖z + I‖ ≤ 1 / 5) ∧ (I * z ∈ incomingEnd T → ‖z + 1‖ ≤ 1 / 5) ∧
      (z ∈ outgoingEnd T → ‖z - I‖ ≤ 1 / 5) := by
  have he : (10 : ℝ) ≤ Real.exp (π * T) := by
    have h3 : Real.exp 3 ≤ Real.exp (π * T) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three, hT])
    have h4 : Real.exp 3 = Real.exp (1 / 2) ^ 6 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h5 : (3 / 2 : ℝ) ^ 6 ≤ Real.exp (1 / 2) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]) 6
    norm_num at h5
    linarith
  have key : ∀ w a b : ℂ, Real.exp (π * T) * ‖a‖ < ‖b‖ → ‖b‖ ≤ 2 → ‖w‖ = ‖a‖ → ‖w‖ ≤ 1 / 5 := by
    intro w a b h1 h2 h3
    rw [h3]
    nlinarith [norm_nonneg a]
  have hb : ∀ c : ℂ, ‖c‖ ≤ 1 → ‖1 + I * c‖ ≤ 2 ∧ ‖1 - I * c‖ ≤ 2 := fun c hc => by
    refine ⟨(norm_add_le _ _).trans ?_, (norm_sub_le _ _).trans ?_⟩ <;> simp <;> linarith
  refine ⟨fun h => key _ _ _ h (hb z hz).1 ?_, fun h => key _ _ _ h (hb _ ?_).1 ?_,
    fun h => key _ _ _ h (hb z hz).2 ?_⟩
  · rw [show 1 - I * z = -I * (z + I) by ring_nf; rw [I_sq]; ring, norm_mul, norm_neg, norm_I,
      one_mul]
  · simpa using hz
  · rw [show 1 - I * (I * z) = z + 1 by ring_nf; rw [I_sq]; ring]
  · rw [show 1 + I * z = I * (z - I) by ring_nf; rw [I_sq]; ring, norm_mul, norm_I, one_mul]

/-- Property. For `T ≥ 1` the three ends are disjoint on the disk. -/
theorem disjoint_ends {T : ℝ} (hT : 1 ≤ T) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ¬ (z ∈ incomingEnd T ∧ I * z ∈ incomingEnd T) ∧ ¬ (z ∈ incomingEnd T ∧ z ∈ outgoingEnd T) ∧
      ¬ (I * z ∈ incomingEnd T ∧ z ∈ outgoingEnd T) := by
  obtain ⟨h1, h2, h3⟩ := norm_le_of_mem_end hT hz
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
  · have := norm_sub_le (z + I) (z + 1)
    rw [show z + I - (z + 1) = I - 1 by ring] at this
    have e : (1 : ℝ) ≤ ‖(I - 1 : ℂ)‖ := le_trans (by simp) (Complex.abs_im_le_norm (I - 1))
    linarith [h1 a, h2 b]
  · have := norm_sub_le (z + I) (z - I)
    rw [show z + I - (z - I) = I + I by ring] at this
    have e : (1 : ℝ) ≤ ‖(I + I : ℂ)‖ :=
      le_trans (by norm_num) (Complex.abs_im_le_norm (I + I))
    linarith [h1 a, h3 b]
  · have := norm_sub_le (z + 1) (z - I)
    rw [show z + 1 - (z - I) = 1 + I by ring] at this
    have e : (1 : ℝ) ≤ ‖(1 + I : ℂ)‖ := le_trans (by simp) (Complex.abs_im_le_norm (1 + I))
    linarith [h2 a, h3 b]

/-- A point of the closed disk other than the three vertices. -/
theorem mem_puncturedTriangle_iff {z : ℂ} :
    z ∈ puncturedTriangle ↔ ‖z‖ ≤ 1 ∧ z ≠ -I ∧ z ≠ -1 ∧ z ≠ I := by
  simp [puncturedTriangle]

/-- The point `1` is a point of the punctured triangle. -/
theorem one_mem_puncturedTriangle : (1 : ℂ) ∈ puncturedTriangle := by
  rw [mem_puncturedTriangle_iff]
  refine ⟨by simp, fun h => ?_, by norm_num, fun h => ?_⟩ <;>
  · have := congrArg Complex.re h
    simp at this

/-! ### Families -/

section Families

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {T : ℝ} {J J' : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- Property. A family for a corner size is one for every larger size. -/
theorem isTriangleFamily_mono (h : IsTriangleFamily a b c B V g Jab Jbc Jac T J) {T' : ℝ}
    (hT : T ≤ T') : IsTriangleFamily a b c B V g Jab Jbc Jac T' J := by
  have hle : Real.exp (π * T) ≤ Real.exp (π * T') :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hT Real.pi_pos.le)
  have hin : incomingEnd T' ⊆ incomingEnd T := fun z hz =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) hz
  have hout : outgoingEnd T' ⊆ outgoingEnd T := fun z hz =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) hz
  exact ⟨h.1, h.2.1, fun z hz he => h.2.2.1 z hz (hin he),
    fun z hz he => h.2.2.2.1 z hz (hin he), fun z hz he => h.2.2.2.2 z hz (hout he)⟩

/-- Property. Only the values on the punctured triangle matter. -/
theorem isTriangleFamily_congr (h : IsTriangleFamily a b c B V g Jab Jbc Jac T J)
    (he : ∀ z ∈ puncturedTriangle, J' z = J z) :
    IsTriangleFamily a b c B V g Jab Jbc Jac T J' := by
  refine ⟨h.1.congr fun p hp => ?_, fun z hz => he z hz ▸ h.2.1 z hz,
    fun z hz k => (he z hz).trans (h.2.2.1 z hz k),
    fun z hz k => (he z hz).trans (h.2.2.2.1 z hz k),
    fun z hz k => (he z hz).trans (h.2.2.2.2 z hz k)⟩
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (congrArg (fun L => L p.2.1 p.2.2) (he _ hp.1)))

/-- Property. The structures of a family are nearly symmetric for the first and third families
of curves as well. -/
theorem isNearlySymmetric_fst_third (h : IsTriangleFamily a b c B V g Jab Jbc Jac T J) {z : ℂ}
    (hz : z ∈ puncturedTriangle) : IsNearlySymmetric a c B V g (J z) := by
  obtain ⟨⟨⟨hfin, hab, hV, hd, hB, hdis, hg⟩, hJ⟩, ⟨⟨-, hbc, -, -, -, hdis', -⟩, -⟩⟩ := h.2.1 z hz
  refine ⟨⟨hfin, ?_, hV, hd, hB, ?_, hg⟩, hJ⟩
  · rw [Set.disjoint_iUnion_right] at hab hbc ⊢
    exact fun k => ((hab k).mono_right subset_union_left).union_right
      ((hbc k).mono_right subset_union_right)
  · exact (hdis.mono_right subset_union_left).union_right (hdis'.mono_right subset_union_right)

/-- Non-example. With a marked point on a curve of the third family there is no family. -/
theorem not_isTriangleFamily_of_mem_third {p : S} {k : Fin d} (hp : p ∈ B) (hk : p ∈ c k) :
    ¬ IsTriangleFamily a b c B V g Jab Jbc Jac T J := fun h =>
  Set.disjoint_left.1 (h.2.1 1 one_mem_puncturedTriangle).2.1.2.1 hp
    (mem_iUnion.2 ⟨k, Or.inr hk⟩)

/-- Example. A structure nearly symmetric for both pairs gives a constant family, with itself
as the three paths, for every corner size. -/
theorem isTriangleFamily_const {F : ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hab : IsNearlySymmetric a b B V g F) (hbc : IsNearlySymmetric b c B V g F) (T : ℝ) :
    IsTriangleFamily a b c B V g (fun _ => F) (fun _ => F) (fun _ => F) T fun _ => F :=
  ⟨hab.2.1.2.comp ((contMDiffOn_const (c := (0 : ℝ))).prodMk contMDiffOn_snd)
      fun _ _ => ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩,
    fun _ _ => ⟨hab, hbc⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The convention of the edges. On each end the structure over the edge of the first family of
the pair is that of `s = 1` and over the edge of the second that of `s = 0`. -/
theorem edge_values (h : IsTriangleFamily a b c B V g Jab Jbc Jac T J) {z : ℂ} (hn : ‖z‖ = 1)
    (hz : z ∈ puncturedTriangle) :
    (z ∈ incomingEnd T → (0 < z.re → J z = Jab 1) ∧ (z.re < 0 → J z = Jab 0)) ∧
      (I * z ∈ incomingEnd T → (z.im < 0 → J z = Jbc 1) ∧ (0 < z.im → J z = Jbc 0)) ∧
      (z ∈ outgoingEnd T → (0 < z.re → J z = Jac 1) ∧ (z.re < 0 → J z = Jac 0)) := by
  have hn' : ‖I * z‖ = 1 := by simpa using hn
  refine ⟨fun he => ⟨fun hre => ?_, fun hre => ?_⟩, fun he => ⟨fun hre => ?_, fun hre => ?_⟩,
    fun he => ⟨fun hre => ?_, fun hre => ?_⟩⟩
  · rw [h.2.2.1 z hz he, ModuliSanity.stripCoordinate_of_re_pos hn hre]
  · rw [h.2.2.1 z hz he, ModuliSanity.stripCoordinate_of_re_neg hn hre]
  · rw [h.2.2.2.1 z hz he, ModuliSanity.stripCoordinate_of_re_pos hn' (by simpa using hre)]
  · rw [h.2.2.2.1 z hz he, ModuliSanity.stripCoordinate_of_re_neg hn' (by simpa using hre)]
  · rw [h.2.2.2.2 z hz he, ModuliSanity.stripCoordinate_of_re_pos hn hre]
  · rw [h.2.2.2.2 z hz he, ModuliSanity.stripCoordinate_of_re_neg hn hre]

end Families

section TorusFamilies

open TorusTriangle ShearFamily TorusShear

/-- A smooth parameter on the punctured triangle gives a smooth family of sheared structures,
nearly symmetric for both pairs. -/
theorem isTriangleFamily_shear {τ : ℂ → ℝ} (hτ : ContDiffOn ℝ ∞ τ puncturedTriangle)
    {ρab ρbc ρac : ℝ → ℝ} {T : ℝ}
    (h1 : ∀ z ∈ puncturedTriangle, z ∈ incomingEnd T → τ z = ρab (stripCoordinate z))
    (h2 : ∀ z ∈ puncturedTriangle, I * z ∈ incomingEnd T → τ z = ρbc (stripCoordinate (I * z)))
    (h3 : ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T → τ z = ρac (stripCoordinate z)) :
    IsTriangleFamily (single meridian) (single longitude) (single antidiagonal) markedPoint
      cornerSet AngleTorus.flatMetric (fun s => shearField (ρab s)) (fun s => shearField (ρbc s))
      (fun s => shearField (ρac s)) T fun z => shearField (τ z) := by
  refine ⟨?_, fun z _ => isNearlySymmetric_shearField (τ z),
    fun z hz he => congrArg shearField (h1 z hz he),
    fun z hz he => congrArg shearField (h2 z hz he),
    fun z hz he => congrArg shearField (h3 z hz he)⟩
  exact contMDiff_shearField.comp_contMDiffOn
    ((hτ.contMDiffOn.comp contMDiffOn_fst fun _ hp => hp.1).prodMk contMDiffOn_snd)

/-- Example. On the torus the parameter of the model gives a family whose paths at the three
vertices are three different non-constant paths, for every corner size at least one. -/
theorem isTriangleFamily_profile {T : ℝ} (hT : 1 ≤ T) :
    IsTriangleFamily (single meridian) (single longitude) (single antidiagonal) markedPoint
      cornerSet AngleTorus.flatMetric (fun s => shearField s) (fun s => shearField (2 + s))
      (fun s => shearField (4 + s)) T fun z => shearField (ShearFamily.profile z) := by
  have hb : ∀ z ∈ puncturedTriangle, ‖z‖ ≤ 1 := fun z hz => (mem_puncturedTriangle_iff.1 hz).1
  exact isTriangleFamily_shear contDiffOn_profile
    (fun z hz he => profile_eq.1 ((norm_le_of_mem_end hT (hb z hz)).1 he))
    (fun z hz he => profile_eq.2.1 ((norm_le_of_mem_end hT (hb z hz)).2.1 he))
    (fun z hz he => profile_eq.2.2 ((norm_le_of_mem_end hT (hb z hz)).2.2 he))

/-- Non-example. The constant family is not one for those paths. -/
theorem not_isTriangleFamily_complexStructure {T : ℝ} (hT : 1 ≤ T) :
    ¬ IsTriangleFamily (single meridian) (single longitude) (single antidiagonal) markedPoint
      cornerSet AngleTorus.flatMetric (fun s => shearField s) (fun s => shearField (2 + s))
      (fun s => shearField (4 + s)) T fun _ => shearField 0 := by
  intro h
  set w : ℂ := 1 + (T + 1 : ℝ) * I with hw
  have h0 : (0 : ℝ) ≤ w.re := by simp [hw]
  have h1 : w.re ≤ 1 := by simp [hw]
  have hn : ‖stripMap w‖ = 1 := norm_stripMap_of_re_eq_one (by simp [hw])
  have hout : stripMap w ∈ outgoingEnd T := (stripMap_mem_end_iff h0 h1).2.2 (by simp [hw])
  have hz : stripMap w ∈ puncturedTriangle := by
    obtain ⟨-, -, k⟩ := norm_le_of_mem_end hT hn.le
    have kk := k hout
    rw [mem_puncturedTriangle_iff]
    refine ⟨hn.le, fun e => ?_, fun e => ?_, fun e => ?_⟩
    · rw [e, show -I - I = -(I + I) by ring, norm_neg] at kk
      linarith [le_trans (by norm_num : (1 : ℝ) ≤ |(I + I).im|) (Complex.abs_im_le_norm (I + I))]
    · rw [e, show (-1 : ℂ) - I = -(1 + I) by ring, norm_neg] at kk
      linarith [le_trans (by simp : (1 : ℝ) ≤ |(1 + I).im|) (Complex.abs_im_le_norm (1 + I))]
    · have hh := halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero h0 h1)
      rw [e, halfPlanePoint, I_mul_I] at hh
      simp at hh
      exact Complex.exp_ne_zero _ hh.symm
  have key := h.2.2.2.2 _ hz hout
  rw [ModuliSanity.stripCoordinate_stripMap h0 h1] at key
  have := shearField_crossing_injective (congrFun key crossing)
  simp [hw] at this
  norm_num at this

/-- Non-example on the torus. With the third curves through the marked points there is no family,
whatever the paths. -/
theorem not_isTriangleFamily_markedThird :
    ¬ IsTriangleFamily (single meridian) (single longitude) (single markedPoint) markedPoint
      cornerSet AngleTorus.flatMetric (fun _ => shearField 0) (fun _ => shearField 0)
      (fun _ => shearField 0) 1 fun _ => shearField 0 := fun h =>
  not_isTriangleFamily_of_mem_third (B := markedPoint) (c := single markedPoint)
    (p := AngleTorus.mk (-1) (-1)) (k := 0) rfl rfl h

/-- Non-example. A family that jumps at one point is not one: smoothness is asked. -/
theorem not_isTriangleFamily_jump (T : ℝ) :
    ¬ IsTriangleFamily (single meridian) (single longitude) (single antidiagonal) markedPoint
      cornerSet AngleTorus.flatMetric (fun _ => shearField 0) (fun _ => shearField 0)
      (fun _ => shearField 0) T fun z => shearField (if z = 0 then 1 else 0) := by
  intro h
  have h0 : (0 : ℂ) ∈ puncturedTriangle :=
    mem_puncturedTriangle_iff.2 ⟨by simp, by simp [eq_comm], by simp, by simp [eq_comm]⟩
  set X := SymmetricProductSpace AngleTorus 1
  set e := trivializationAt (Fin 1 → ℂ) (TangentSpace 𝓘(ℝ, Fin 1 → ℂ)) (crossing : X)
  have hcont : ∀ v : Fin 1 → ℂ, ContinuousWithinAt (fun z : ℂ =>
      (e (⟨crossing, shearField (if z = 0 then 1 else 0) crossing v⟩ :
        TangentBundle 𝓘(ℝ, Fin 1 → ℂ) X)).2) puncturedTriangle 0 := fun v => by
    have h2 := (h.1.comp
      (contMDiffOn_id.prodMk (contMDiffOn_const (c := (⟨crossing, v⟩ :
        TangentBundle 𝓘(ℝ, Fin 1 → ℂ) X)))) fun z hz => ⟨hz, mem_univ _⟩).continuousOn 0 h0
    have h3 := (e.continuousOn.continuousAt (e.open_source.mem_nhds
      (e.mem_source.2 (mem_baseSet_trivializationAt (Fin 1 → ℂ)
        (TangentSpace 𝓘(ℝ, Fin 1 → ℂ)) crossing)))).comp_continuousWithinAt h2
    exact continuous_snd.continuousAt.comp_continuousWithinAt h3
  have hne : (𝓝[puncturedTriangle \ {0}] (0 : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    refine mem_closure_of_tendsto (f := fun n : ℕ => ((1 / ((n : ℝ) + 2) : ℝ) : ℂ))
      (b := Filter.atTop) ?_ (Filter.Eventually.of_forall fun n => ?_)
    · have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat 1))
      refine (continuous_ofReal.tendsto' 0 0 ofReal_zero).comp (this.congr fun n => ?_)
      simp only [Function.comp_apply]
      push_cast
      ring
    · have hp : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hl : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [n.cast_nonneg (α := ℝ)]
      refine ⟨mem_puncturedTriangle_iff.2 ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
        exact hl
      · intro e'
        simpa using congrArg Complex.im e'
      · intro e'
        have := congrArg Complex.re e'
        rw [ofReal_re, neg_re, one_re] at this
        linarith
      · intro e'
        simpa using congrArg Complex.im e'
      · simp only [mem_singleton_iff, ofReal_eq_zero]
        exact hp.ne'
  have key : ∀ v : Fin 1 → ℂ, (e (⟨crossing, shearField 0 crossing v⟩ :
      TangentBundle 𝓘(ℝ, Fin 1 → ℂ) X)).2 =
      (e (⟨crossing, shearField 1 crossing v⟩ : TangentBundle 𝓘(ℝ, Fin 1 → ℂ) X)).2 := fun v => by
    have h2 := ((hcont v).mono sdiff_subset (s := puncturedTriangle \ {0}))
    have h3 : Filter.Tendsto (fun _ : ℂ => (e (⟨crossing, shearField 0 crossing v⟩ :
        TangentBundle 𝓘(ℝ, Fin 1 → ℂ) X)).2) (𝓝[puncturedTriangle \ {0}] (0 : ℂ))
        (𝓝 (e (⟨crossing, shearField 1 crossing v⟩ : TangentBundle 𝓘(ℝ, Fin 1 → ℂ) X)).2) := by
      have h4 : Filter.Tendsto _ _ _ := h2
      simp only [if_true] at h4
      refine h4.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [if_neg (fun h => hz.2 (mem_singleton_iff.2 h))]
    exact tendsto_const_nhds_iff.1 h3
  refine zero_ne_one (shearField_crossing_injective (t := 0) (t' := 1)
    (ContinuousLinearMap.ext fun v => ?_))
  have hb := mem_baseSet_trivializationAt (Fin 1 → ℂ) (TangentSpace 𝓘(ℝ, Fin 1 → ℂ)) (crossing : X)
  have := key v
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hb,
    ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hb] at this
  exact (e.symmL_continuousLinearMapAt (R := ℝ) hb _).symm.trans
    ((congrArg (e.symmL ℝ crossing) this).trans (e.symmL_continuousLinearMapAt (R := ℝ) hb _))

/-- Non-example. A family that is only continuously differentiable is not one. -/
theorem not_isTriangleFamily_rough :
    ¬ IsTriangleFamily (single meridian) (single longitude) (single antidiagonal) markedPoint
      cornerSet AngleTorus.flatMetric (fun _ => shearField 0) (fun _ => shearField 0)
      (fun _ => shearField 0) 1 fun z => shearField (roughParameter z) := fun h =>
  not_contDiffAt_roughParameter ((((contDiffOn_of_contMDiffOn_shearField h.1).mono
    fun z hz => mem_puncturedTriangle_iff.2 ⟨(mem_ball_zero_iff.1 hz).le, fun e => by
      simp [e] at hz, fun e => by simp [e] at hz, fun e => by simp [e] at hz⟩).contDiffAt
    (ball_mem_nhds (0 : ℂ) one_pos)).of_le (WithTop.coe_le_coe.2 le_top))

end TorusFamilies

/-! ### The topology of families -/

section Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I₀ : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- In a chart the derivatives of the coefficients at a point of the punctured triangle times the
chart depend continuously on the family. -/
theorem continuous_iteratedFDerivWithin_familyInChart (x₀ : X) (k : ℕ) {p : ℂ × E}
    (hp : p ∈ puncturedTriangle ×ˢ (extChartAt I₀ x₀).target) :
    Continuous (fun J : EndomorphismFamily I₀ X =>
      iteratedFDerivWithin ℝ k (familyInChart I₀ J x₀)
        (puncturedTriangle ×ˢ (extChartAt I₀ x₀).target) p) := by
  have h1 : Continuous (fun J : EndomorphismFamily I₀ X =>
      UniformOnFun.ofFun
        {K | IsCompact K ∧ K ⊆ puncturedTriangle ×ˢ (extChartAt I₀ x₀).target}
        (iteratedFDerivWithin ℝ k (familyInChart I₀ J x₀)
          (puncturedTriangle ×ˢ (extChartAt I₀ x₀).target))) :=
    continuous_iInf_dom (i := x₀) (continuous_iInf_dom (i := k) continuous_induced_dom)
  have h2 := (UniformOnFun.uniformContinuous_eval_of_mem (β := ContinuousMultilinearMap ℝ
    (fun _ : Fin k => ℂ × E) (E →L[ℝ] E))
    (𝔖 := {K | IsCompact K ∧ K ⊆ puncturedTriangle ×ˢ (extChartAt I₀ x₀).target})
    (Set.mem_singleton p) ⟨isCompact_singleton, Set.singleton_subset_iff.mpr hp⟩).continuous
  exact h2.comp h1

/-- Convergence of families: in every chart and every order, uniformly on the compact subsets of
the punctured triangle times the chart. -/
theorem tendsto_family_iff {ι : Type*} {l : Filter ι} {F : ι → EndomorphismFamily I₀ X}
    {J : EndomorphismFamily I₀ X} :
    Filter.Tendsto F l (𝓝 J) ↔ ∀ (x₀ : X) (k : ℕ) (K : Set (ℂ × E)), IsCompact K →
      K ⊆ puncturedTriangle ×ˢ (extChartAt I₀ x₀).target →
      TendstoUniformlyOn
        (fun i => iteratedFDerivWithin ℝ k (familyInChart I₀ (F i) x₀)
          (puncturedTriangle ×ˢ (extChartAt I₀ x₀).target))
        (iteratedFDerivWithin ℝ k (familyInChart I₀ J x₀)
          (puncturedTriangle ×ˢ (extChartAt I₀ x₀).target)) l K := by
  simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff]
  refine forall₂_congr fun x₀ k => ?_
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  exact ⟨fun h K hK hKs => h K ⟨hK, hKs⟩, fun h K hK => h K hK.1 hK.2⟩

/-- Only the punctured triangle matters: families that agree there are limits of one another. -/
theorem tendsto_of_eqOn {ι : Type*} {l : Filter ι} {F : ι → EndomorphismFamily I₀ X}
    {J J' : EndomorphismFamily I₀ X} (h : Filter.Tendsto F l (𝓝 J))
    (he : ∀ z ∈ puncturedTriangle, J' z = J z) : Filter.Tendsto F l (𝓝 J') := by
  rw [tendsto_family_iff] at h ⊢
  intro x₀ k K hK hKs
  refine (h x₀ k K hK hKs).congr_right fun p hp => ?_
  refine iteratedFDerivWithin_congr (fun q hq => ?_) (hKs hp) k
  unfold familyInChart pathInChart
  rw [he q.1 hq.1]

end Topology

/-- On the line the coefficients of a family are its values. -/
theorem familyInChart_real (J : ℂ → ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x)
    (x₀ : ℝ) (p : ℂ × ℝ) : familyInChart 𝓘(ℝ, ℝ) J x₀ p = J p.1 p.2 :=
  GenericPathSanity.pathInChart_model (E := ℝ) (fun _ => J p.1) x₀ (0, p.2)

/-- The family `J_z = ((Re z)^(n + 1) / (n + 1)) · id` on the line. -/
def powFamily (n : ℕ) : EndomorphismFamily 𝓘(ℝ, ℝ) ℝ :=
  fun z _ => (z.re ^ (n + 1) / (n + 1)) • ContinuousLinearMap.id ℝ ℝ

/-- The zero family on the line. -/
def zeroFamily : EndomorphismFamily 𝓘(ℝ, ℝ) ℝ := fun _ _ => 0

/-- The punctured triangle times the line has unique derivatives. -/
theorem uniqueDiffOn_puncturedTriangle : UniqueDiffOn ℝ puncturedTriangle := by
  have h : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) := uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0, by rw [interior_closedBall _ one_ne_zero]; simp⟩
  exact h.inter (Set.toFinite _).isClosed.isOpen_compl

/-- The topology sees derivatives: these families tend to zero uniformly but not in `C^∞`. -/
theorem not_tendsto_powFamily : ¬ Filter.Tendsto powFamily Filter.atTop (𝓝 zeroFamily) := by
  intro h
  have hS : UniqueDiffWithinAt ℝ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target)
      ((1 : ℂ), (0 : ℝ)) := by
    rw [extChartAt_model_space_eq_id]
    exact (uniqueDiffOn_puncturedTriangle.prod uniqueDiffOn_univ) _
      ⟨one_mem_puncturedTriangle, Set.mem_univ _⟩
  have hp : ((1 : ℂ), (0 : ℝ)) ∈
      puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target :=
    ⟨one_mem_puncturedTriangle, by rw [extChartAt_model_space_eq_id]; exact Set.mem_univ _⟩
  have hc := ((continuous_iteratedFDerivWithin_familyInChart 𝓘(ℝ, ℝ) (X := ℝ) 0 1 hp).tendsto
    zeroFamily).comp h
  have hev : Continuous (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => ℂ × ℝ)
      (ℝ →L[ℝ] ℝ) => m (fun _ => (1, 0)) 1) :=
    (continuous_eval_const (1 : ℝ)).comp (continuous_eval_const _)
  have hval : ∀ n : ℕ, (iteratedFDerivWithin ℝ 1 (familyInChart 𝓘(ℝ, ℝ) (powFamily n) 0)
      (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target) ((1 : ℂ), (0 : ℝ)))
      (fun _ => (1, 0)) 1 = 1 := by
    intro n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : familyInChart 𝓘(ℝ, ℝ) (powFamily n) 0 = fun p : ℂ × ℝ =>
        (p.1.re ^ (n + 1) / (n + 1)) • ContinuousLinearMap.id ℝ ℝ :=
      funext fun p => familyInChart_real _ 0 p
    have h1 : HasDerivAt (fun s : ℝ => s ^ (n + 1) / (n + 1)) 1 ((1 : ℂ) : ℂ).re := by
      have h0 := (hasDerivAt_pow (n + 1) (1 : ℝ)).div_const ((n : ℝ) + 1)
      have h3 : ((n + 1 : ℕ) : ℝ) * 1 ^ (n + 1 - 1) / ((n : ℝ) + 1) = 1 := by
        push_cast
        rw [one_pow, mul_one]
        exact div_self hn
      rw [h3] at h0
      rw [one_re]
      exact h0
    have h2 : HasFDerivAt (fun p : ℂ × ℝ => p.1.re) (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))
        ((1 : ℂ), (0 : ℝ)) := (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
    have hd : HasFDerivAt (fun p : ℂ × ℝ =>
        (p.1.re ^ (n + 1) / (n + 1)) • ContinuousLinearMap.id ℝ ℝ) _ ((1 : ℂ), (0 : ℝ)) :=
      (HasDerivAt.comp_hasFDerivAt (h₂ := fun s : ℝ => s ^ (n + 1) / (n + 1))
        ((1 : ℂ), (0 : ℝ)) h1 h2).smul_const (ContinuousLinearMap.id ℝ ℝ)
    rw [iteratedFDerivWithin_one_apply hS, hf, hd.hasFDerivWithinAt.fderivWithin hS]
    simp
  have h0 : (iteratedFDerivWithin ℝ 1 (familyInChart 𝓘(ℝ, ℝ) zeroFamily 0)
      (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target) ((1 : ℂ), (0 : ℝ)))
      (fun _ => (1, 0)) 1 = 0 := by
    have hf : familyInChart 𝓘(ℝ, ℝ) zeroFamily 0 = fun _ => 0 :=
      funext fun p => familyInChart_real _ 0 p
    rw [hf, iteratedFDerivWithin_const_of_ne one_ne_zero]
    rfl
  have ht := ((hev.tendsto _).comp hc).congr fun n => hval n
  rw [h0] at ht
  exact one_ne_zero (tendsto_const_nhds_iff.1 ht)

/-- The family `n` within distance `1 / 5n` of the vertex `-i`, cut off at twice the distance. -/
def spikeFamily (n : ℕ) : EndomorphismFamily 𝓘(ℝ, ℝ) ℝ :=
  fun z _ => ((n : ℝ) * ShearFamily.bump ((n : ℂ) * (z + I))) • ContinuousLinearMap.id ℝ ℝ

/-- Only compact subsets of the punctured triangle count: spikes that shrink to a vertex tend to
zero, however high. -/
theorem tendsto_spikeFamily : Filter.Tendsto spikeFamily Filter.atTop (𝓝 zeroFamily) := by
  rw [tendsto_family_iff]
  intro x₀ k K hK hKs
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne
    (f := fun p : ℂ × ℝ => ‖p.1 + I‖) (by fun_prop)
  have hpos : 0 < ‖p₀.1 + I‖ := norm_pos_iff.2 fun h =>
    (mem_puncturedTriangle_iff.1 (hKs hp₀).1).2.1 (eq_neg_of_add_eq_zero_left h)
  intro u hu
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    (2 / 5 / ‖p₀.1 + I‖)] with n hn p hp
  have hbig : 2 / 5 < (n : ℝ) * ‖p.1 + I‖ :=
    lt_of_lt_of_le ((div_lt_iff₀ hpos).1 hn)
      (mul_le_mul_of_nonneg_left (hmin hp) n.cast_nonneg)
  have hev : familyInChart 𝓘(ℝ, ℝ) (spikeFamily n) x₀
      =ᶠ[𝓝 p] familyInChart 𝓘(ℝ, ℝ) zeroFamily x₀ := by
    have ho : IsOpen {q : ℂ × ℝ | 2 / 5 < (n : ℝ) * ‖q.1 + I‖} :=
      isOpen_lt continuous_const (continuous_const.mul (continuous_fst.add continuous_const).norm)
    filter_upwards [ho.mem_nhds hbig] with q hq
    refine (familyInChart_real _ _ q).trans (Eq.trans ?_ (familyInChart_real _ _ q).symm)
    show ((n : ℝ) * ShearFamily.bump ((n : ℂ) * (q.1 + I))) • ContinuousLinearMap.id ℝ ℝ = 0
    rw [ShearFamily.bump_eq_zero (by rw [norm_mul, Complex.norm_natCast]; exact hq.le), mul_zero,
      zero_smul]
  rw [(hev.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hev.eq_of_nhds k]
  exact refl_mem_uniformity hu

/-! ### Generic families -/

section Generic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {P Q : (ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}

/-- Property. What follows from a generic property is generic. -/
theorem holdsForGeneric_mono
    (h : HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac P) (hPQ : ∀ J, P J → Q J) :
    HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac Q := fun T hT => by
  obtain ⟨he, G, h1, h2, h3⟩ := h T hT
  exact ⟨he, G, h1, h2, fun J hJ => hPQ _ (h3 J hJ)⟩

/-- Property. A generic property holds for some family of each corner size at least one. -/
theorem exists_of_holdsForGeneric
    (h : HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac P) {T : ℝ} (hT : 1 ≤ T) :
    ∃ J, IsTriangleFamily a b c B V g Jab Jbc Jac T J ∧ P J := by
  obtain ⟨⟨J₀, hJ₀⟩, G, -, h2, h3⟩ := h T hT
  have hne : Nonempty {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
      IsTriangleFamily a b c B V g Jab Jbc Jac T J} := ⟨⟨J₀, hJ₀⟩⟩
  obtain ⟨J, hJ⟩ := h2.nonempty
  exact ⟨J.1, J.2, h3 J hJ⟩

/-- Property. For each corner size at least one, a generic property fails at most on a meagre set
of families. -/
theorem setOf_mem_residual_of_holdsForGeneric
    (h : HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac P) {T : ℝ} (hT : 1 ≤ T) :
    {J : {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
      IsTriangleFamily a b c B V g Jab Jbc Jac T J} | P J.1} ∈ residual _ := by
  obtain ⟨-, G, h1, h2, h3⟩ := h T hT
  exact Filter.mem_of_superset (residual_of_dense_Gδ h1 h2) h3

/-- Property. Where the spaces of families are Baire spaces, two generic properties hold together
for a generic family. -/
theorem holdsForGeneric_and
    [∀ T, BaireSpace {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
      IsTriangleFamily a b c B V g Jab Jbc Jac T J}]
    (hP : HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac P)
    (hQ : HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac Q) :
    HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac fun J => P J ∧ Q J := fun T hT => by
  obtain ⟨he, G, h1, h2, h3⟩ := hP T hT
  obtain ⟨-, G', h1', h2', h3'⟩ := hQ T hT
  exact ⟨he, G ∩ G', h1.inter h1', h2.inter_of_Gδ h1 h1' h2', fun J hJ => ⟨h3 J hJ.1, h3' J hJ.2⟩⟩

/-- Non-example. No property that no family has is generic. -/
theorem not_holdsForGeneric_false :
    ¬ HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac fun _ => False := fun h =>
  (exists_of_holdsForGeneric h le_rfl).elim fun _ hJ => hJ.2

end Generic

section TorusGeneric

open TorusTriangle ShearFamily TorusShear

/-- On the torus, evaluation of a family at a point of the punctured triangle is continuous. -/
theorem continuous_family_apply {z : ℂ} (hz : z ∈ puncturedTriangle)
    (x : SymmetricProductSpace AngleTorus 1) :
    Continuous (fun J : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) =>
      (J z x : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))) := by
  have h := continuous_iteratedFDerivWithin_familyInChart 𝓘(ℝ, Fin 1 → ℂ) x 0
    (p := (z, extChartAt 𝓘(ℝ, Fin 1 → ℂ) x x)) ⟨hz, mem_extChartAt_target x⟩
  have h2 : Continuous (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℂ × (Fin 1 → ℂ))
      ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) => m 0) := continuous_eval_const 0
  refine (h2.comp h).congr fun J => ?_
  refine (iteratedFDerivWithin_zero_apply 0).trans ?_
  exact (congrFun (GenericPathSanity.pathInChart_eq_coefficients (E := Fin 1 → ℂ)
    (fun _ => J z) x) _).trans (PathCoefficients.coefficients_self (E := Fin 1 → ℂ) _ 0 x)

/-- A multiple of a bump at the centre gives a family with constant paths at the vertices. -/
theorem isTriangleFamily_bumpShear {T : ℝ} (hT : 1 ≤ T) (r : ℝ) :
    IsTriangleFamily (single meridian) (single longitude) (single antidiagonal) markedPoint
      cornerSet AngleTorus.flatMetric (fun _ => shearField 0) (fun _ => shearField 0)
      (fun _ => shearField 0) T fun z => shearField (r * bump (2 * z)) := by
  have hz0 : ∀ z w : ℂ, ‖w‖ = 1 → ‖z + w‖ ≤ 1 / 5 → r * bump (2 * z) = 0 := by
    intro z w hw h
    have := norm_sub_le (z + w) z
    rw [show z + w - z = w by ring, hw] at this
    rw [bump_eq_zero (by rw [norm_mul, Complex.norm_ofNat]; linarith), mul_zero]
  refine isTriangleFamily_shear (ρab := fun _ => 0) (ρbc := fun _ => 0) (ρac := fun _ => 0)
    ((contDiff_const.mul (contDiff_bump.comp (contDiff_const.mul contDiff_id))).contDiffOn)
    (fun z hz he => ?_) (fun z hz he => ?_) (fun z hz he => ?_) <;>
  have hn := (mem_puncturedTriangle_iff.1 hz).1
  · exact hz0 z I norm_I ((norm_le_of_mem_end hT hn).1 he)
  · exact hz0 z 1 norm_one ((norm_le_of_mem_end hT hn).2.1 he)
  · exact hz0 z (-I) (by simp) (by
      rw [← sub_eq_add_neg]
      exact (norm_le_of_mem_end hT hn).2.2 he)

/-- Value. On the torus with constant paths at the vertices a generic family differs somewhere
from the complex structure, although the constant family does not. -/
theorem holdsForGeneric_ne_complexStructure :
    HoldsForGenericTriangleFamily (single meridian) (single longitude) (single antidiagonal)
        markedPoint cornerSet AngleTorus.flatMetric (fun _ => shearField 0) (fun _ => shearField 0)
        (fun _ => shearField 0) (fun J => ∃ z ∈ puncturedTriangle, J z ≠ shearField 0) ∧
      ∀ T, IsTriangleFamily (single meridian) (single longitude) (single antidiagonal) markedPoint
        cornerSet AngleTorus.flatMetric (fun _ => shearField 0) (fun _ => shearField 0)
        (fun _ => shearField 0) T fun _ => shearField 0 := by
  refine ⟨fun T hT => ⟨⟨fun _ => shearField 0, isTriangleFamily_const
      (isNearlySymmetric_shearField 0).1 (isNearlySymmetric_shearField 0).2 T⟩, ?_⟩,
    fun T => isTriangleFamily_const (isNearlySymmetric_shearField 0).1
      (isNearlySymmetric_shearField 0).2 T⟩
  set X := SymmetricProductSpace AngleTorus 1
  set U : Set {J : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) X //
      IsTriangleFamily (single meridian) (single longitude) (single antidiagonal) markedPoint
        cornerSet AngleTorus.flatMetric (fun _ => shearField 0) (fun _ => shearField 0)
        (fun _ => shearField 0) T J} :=
    {J | ∃ z ∈ puncturedTriangle, J.1 z ≠ shearField 0} with hU
  have hopen : IsOpen U := by
    have : U = ⋃ z ∈ puncturedTriangle, ⋃ x : X,
        {J | (J.1 z x : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) ≠ shearField 0 x} := by
      ext J
      simp only [hU, mem_ofPred_eq, mem_iUnion, exists_prop]
      exact exists_congr fun z => and_congr_right fun _ => Function.ne_iff
    rw [this]
    refine isOpen_biUnion fun z hz => isOpen_iUnion fun x => ?_
    let c₀ : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := shearField 0 x
    exact (isClosed_singleton (x := c₀)).isOpen_compl.preimage
      ((continuous_family_apply hz x).comp continuous_subtype_val)
  refine ⟨U, hopen.isGδ, fun J => ?_, fun J hJ => hJ⟩
  by_cases hJ : J ∈ U
  · exact subset_closure hJ
  have hJ' : ∀ z ∈ puncturedTriangle, J.1 z = shearField 0 := fun z hz =>
    not_not.1 fun h => hJ ⟨z, hz, h⟩
  set τ : ℕ → ℂ → ℝ := fun n z => 1 / ((n : ℝ) + 1) * bump (2 * z) with hτ
  have hb2 : ContDiff ℝ ∞ fun z : ℂ => bump (2 * z) :=
    contDiff_bump.comp (contDiff_const.mul contDiff_id)
  have hfam : ∀ n, IsTriangleFamily (single meridian) (single longitude) (single antidiagonal)
      markedPoint cornerSet AngleTorus.flatMetric (fun _ => shearField 0) (fun _ => shearField 0)
      (fun _ => shearField 0) T fun z => shearField (τ n z) := fun n =>
    isTriangleFamily_bumpShear hT _
  have hlim : Filter.Tendsto
      (β := EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) X) (fun n z => shearField (τ n z)) Filter.atTop
      (𝓝 fun _ => shearField 0) := by
    refine (tendsto_family_iff _).2 fun x₀ k K hK hKs => ?_
    obtain ⟨C, A, B, hC, hA, hB, hco⟩ := exists_coefficients_shearField x₀
    set s := puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target with hs
    have hf : ∀ t : ℂ → ℝ, ∀ p ∈ s, familyInChart 𝓘(ℝ, Fin 1 → ℂ) (fun z => shearField (t z)) x₀ p =
        C p.2 + t p.1 • A p.2 + t p.1 ^ 2 • B p.2 := fun t p hp =>
      (congrFun (GenericPathSanity.pathInChart_eq_coefficients (E := Fin 1 → ℂ)
        (fun _ => shearField (t p.1)) x₀) (0, p.2)).trans (hco _ _ hp.2)
    have hb : ContDiff ℝ ∞ fun p : ℂ × (Fin 1 → ℂ) => bump (2 * p.1) := hb2.comp contDiff_fst
    have hsnd : ∀ {F : (Fin 1 → ℂ) → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)},
        ContDiffOn ℝ ∞ F (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target →
          ContDiffOn ℝ k (fun p : ℂ × (Fin 1 → ℂ) => F p.2) s := fun h =>
      ((h.comp contDiff_snd.contDiffOn fun p hp => hp.2)).of_le (by exact_mod_cast le_top)
    have key := PathCoefficients.tendstoUniformlyOn_add_smul
      (t := fun n : ℕ => 1 / ((n : ℝ) + 1)) tendsto_one_div_add_atTop_nhds_zero_nat
      (uniqueDiffOn_puncturedTriangle.prod (isOpen_extChartAt_target x₀).uniqueDiffOn)
      (F := fun p : ℂ × (Fin 1 → ℂ) => C p.2)
      (A := fun p : ℂ × (Fin 1 → ℂ) => bump (2 * p.1) • A p.2)
      (B := fun p : ℂ × (Fin 1 → ℂ) => bump (2 * p.1) ^ 2 • B p.2) (k := k)
      (hsnd hC) (((hb.of_le (by exact_mod_cast le_top)).contDiffOn).smul (hsnd hA))
      ((((hb.pow 2).of_le (by exact_mod_cast le_top)).contDiffOn).smul (hsnd hB)) hK hKs
    refine (key.congr (Filter.Eventually.of_forall fun n p hp => ?_)).congr_right fun p hp => ?_
    · refine iteratedFDerivWithin_congr (fun q hq => ?_) (hKs hp) k
      rw [hf (τ n) q hq]
      simp [hτ, smul_smul, mul_pow]
    · refine iteratedFDerivWithin_congr (fun q hq => ?_) (hKs hp) k
      rw [hf (fun _ => 0) q hq]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      refine (?_ : C q.2 = C q.2 + (0 : ℝ) • A q.2 + (0 : ℝ) • B q.2)
      exact ContinuousLinearMap.ext fun v => by simp
  refine mem_closure_of_tendsto (f := fun n => (⟨fun z => shearField (τ n z), hfam n⟩ :
      {J : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) X // _}))
    (b := Filter.atTop) (tendsto_subtype_rng.2 (tendsto_of_eqOn _ hlim hJ'))
    (Filter.Eventually.of_forall fun n => ?_)
  refine ⟨0, mem_puncturedTriangle_iff.2 ⟨by simp, by simp [eq_comm], by simp, by simp [eq_comm]⟩,
    fun h => ?_⟩
  have h1 := shearField_crossing_injective (congrFun h crossing)
  simp [bump_eq_one] at h1
  exact absurd h1 (by positivity)

/-- Non-example. Although some family is the complex structure at the centre, this is not generic:
it cuts out a closed subset that is not everything. -/
theorem not_holdsForGeneric_eq_complexStructure :
    ¬ HoldsForGenericTriangleFamily (single meridian) (single longitude) (single antidiagonal)
        markedPoint cornerSet AngleTorus.flatMetric (fun _ => shearField 0) (fun _ => shearField 0)
        (fun _ => shearField 0) (fun J => J 0 crossing = shearField 0 crossing) := by
  intro h
  obtain ⟨-, G, -, hG, hP⟩ := h 1 le_rfl
  have h0 : (0 : ℂ) ∈ puncturedTriangle :=
    mem_puncturedTriangle_iff.2 ⟨by simp, by simp [eq_comm], by simp, by simp [eq_comm]⟩
  let c₀ : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := shearField 0 crossing
  have hcl : IsClosed _ := (isClosed_singleton (x := c₀)).preimage
    ((continuous_family_apply h0 crossing).comp (continuous_subtype_val (p := fun J :
        EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) =>
      IsTriangleFamily (single meridian) (single longitude) (single antidiagonal) markedPoint
        cornerSet AngleTorus.flatMetric (fun _ => shearField 0) (fun _ => shearField 0)
        (fun _ => shearField 0) 1 J)))
  have h1 := closure_minimal (fun J hJ => hP J hJ) hcl
    (hG ⟨_, isTriangleFamily_bumpShear le_rfl 1⟩)
  have h2 := shearField_crossing_injective (h1 :)
  simp [bump_eq_one] at h2

/-- Value. Generic is a countable condition: on the torus a generic family sends the horizontal
vector at the crossing, over the centre of the triangle, to one with irrational horizontal part.
The families for which this part is rational are dense too, so no open dense set would do. -/
theorem holdsForGeneric_irrational :
    HoldsForGenericTriangleFamily (single meridian) (single longitude) (single antidiagonal)
        markedPoint cornerSet AngleTorus.flatMetric (fun _ => shearField 0) (fun _ => shearField 0)
        (fun _ => shearField 0) fun J => Irrational (horizontalImage (J 0 crossing)).re := by
  intro T hT
  have h0 : (0 : ℂ) ∈ puncturedTriangle :=
    mem_puncturedTriangle_iff.2 ⟨by simp, by simp [eq_comm], by simp, by simp [eq_comm]⟩
  refine ⟨⟨fun _ => shearField 0, isTriangleFamily_const (isNearlySymmetric_shearField 0).1
    (isNearlySymmetric_shearField 0).2 T⟩, {J | Irrational (horizontalImage (J.1 0 crossing)).re},
    IsGδ.setOfPred_irrational.preimage (continuous_re.comp (continuous_horizontalImage.comp
      ((continuous_family_apply h0 crossing).comp continuous_subtype_val))), ?_, fun _ hJ => hJ⟩
  rintro ⟨J, hJ⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hJ
  set x : ℝ := (horizontalImage (J 0 crossing)).re
  choose q hq hxq hqx using fun n : ℕ => exists_irrational_btwn
    (lt_add_of_pos_right x (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))
  obtain ⟨F, hF, hlim⟩ := exists_shearedFamily uniqueDiffOn_puncturedTriangle h0 h1 h2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add x)
      (fun n => (hxq n).le) fun n => (hqx n).le : Filter.Tendsto q Filter.atTop (𝓝 x))
  have hmem : ∀ n, IsTriangleFamily (single meridian) (single longitude) (single antidiagonal)
      markedPoint cornerSet AngleTorus.flatMetric (fun _ => shearField 0) (fun _ => shearField 0)
      (fun _ => shearField 0) T (F n) := fun n => by
    refine ⟨(hF n).2.2.1, (hF n).2.2.2, fun z hz he => ?_, fun z hz he => ?_, fun z hz he => ?_⟩
    · exact ((hF n).2.1 z (bump_eq_zero_of_lt hT (w := I * z) (by simp) he)).trans (h3 z hz he)
    · exact ((hF n).2.1 z (bump_eq_zero_of_lt hT (w := I * (I * z)) (by simp) he)).trans
        (h4 z hz he)
    · refine ((hF n).2.1 z (bump_eq_zero_of_lt hT (w := -(I * z)) (by simp) ?_)).trans (h5 z hz he)
      rw [sub_neg_eq_add, ← sub_eq_add_neg]
      exact he
  refine mem_closure_of_tendsto (f := fun n => (⟨F n, hmem n⟩ :
      {J : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) // _}))
    (b := Filter.atTop) (tendsto_subtype_rng.2 ((tendsto_family_iff _).2 fun x₀ k K hK hKs => ?_))
    (Filter.Eventually.of_forall fun n => ?_)
  · have e : ∀ J' : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1),
        familyInChart 𝓘(ℝ, Fin 1 → ℂ) J' x₀ = fun p =>
          PathCoefficients.coefficients (E := Fin 1 → ℂ) (fun _ => J' p.1) x₀ (0, p.2) := fun J' =>
      funext fun p => congrFun (GenericPathSanity.pathInChart_eq_coefficients (E := Fin 1 → ℂ)
        (fun _ => J' p.1) x₀) (0, p.2)
    simpa only [e J, fun n => e (F n)] using hlim x₀ k K hK hKs
  · exact (congrArg Irrational (hF n).1).mpr (hq n)

/-- The sheared structures with the parameter `sin ((n + 1) x) / (n + 1)` around the centre. -/
def waveFamily (n : ℕ) : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) :=
  fun z => shearField (Real.sin ((n + 1) * z.re) / (n + 1) * bump (2 * z))

/-- **The topology of `generic` sees derivatives**: on the torus these triangle families tend to the
constant one uniformly, their waves getting lower but not flatter, and they do not tend to it in the
space of triangle families. -/
theorem not_tendsto_waveFamily :
    (∀ n, IsTriangleFamily (single meridian) (single longitude) (single antidiagonal) markedPoint
      cornerSet AngleTorus.flatMetric (fun _ => shearField 0) (fun _ => shearField 0)
      (fun _ => shearField 0) 1 (waveFamily n)) ∧
      ¬ Filter.Tendsto waveFamily Filter.atTop (𝓝 fun _ => shearField 0) := by
  have hre : ∀ n : ℕ, ContDiff ℝ ∞ fun z : ℂ => Real.sin ((n + 1) * z.re) / (n + 1) := fun n =>
    (Real.contDiff_sin.comp (contDiff_const.mul reCLM.contDiff)).div_const _
  have hb2 : ContDiff ℝ ∞ fun z : ℂ => bump (2 * z) :=
    contDiff_bump.comp (contDiff_const.mul contDiff_id)
  constructor
  · intro n
    have hz0 : ∀ z w : ℂ, ‖w‖ = 1 → ‖z + w‖ ≤ 1 / 5 →
        Real.sin ((n + 1) * z.re) / (n + 1) * bump (2 * z) = 0 := by
      intro z w hw h
      have := norm_sub_le (z + w) z
      rw [show z + w - z = w by ring, hw] at this
      rw [bump_eq_zero (by rw [norm_mul, Complex.norm_ofNat]; linarith), mul_zero]
    refine isTriangleFamily_shear (ρab := fun _ => 0) (ρbc := fun _ => 0) (ρac := fun _ => 0)
      ((hre n).mul hb2).contDiffOn
      (fun z hz he => ?_) (fun z hz he => ?_) (fun z hz he => ?_) <;>
    have hn := (mem_puncturedTriangle_iff.1 hz).1
    · exact hz0 z I norm_I ((norm_le_of_mem_end le_rfl hn).1 he)
    · exact hz0 z 1 norm_one ((norm_le_of_mem_end le_rfl hn).2.1 he)
    · exact hz0 z (-I) (by simp) (by
        rw [← sub_eq_add_neg]
        exact (norm_le_of_mem_end le_rfl hn).2.2 he)
  · intro h
    set X := SymmetricProductSpace AngleTorus 1
    obtain ⟨C, A, B, hC, hA, hB, hco⟩ := exists_coefficients_shearField crossing
    set e₀ := extChartAt 𝓘(ℝ, Fin 1 → ℂ) (crossing : X) crossing with he₀
    set s := puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (crossing : X)).target with hs
    have h0 : (0 : ℂ) ∈ puncturedTriangle :=
      mem_puncturedTriangle_iff.2 ⟨by simp, by simp [eq_comm], by simp, by simp [eq_comm]⟩
    have ht : e₀ ∈ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (crossing : X)).target := mem_extChartAt_target _
    have hp : ((0 : ℂ), e₀) ∈ s := ⟨h0, ht⟩
    have hu : UniqueDiffWithinAt ℝ s ((0 : ℂ), e₀) :=
      (uniqueDiffOn_puncturedTriangle.prod
        (isOpen_extChartAt_target (crossing : X)).uniqueDiffOn) _ hp
    have hdiff : ∀ {F : (Fin 1 → ℂ) → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)},
        ContDiffOn ℝ ∞ F (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (crossing : X)).target →
          HasFDerivAt F (fderiv ℝ F e₀) e₀ := fun h =>
      ((h.contDiffAt ((isOpen_extChartAt_target (crossing : X)).mem_nhds ht)).differentiableAt
        (by simp)).hasFDerivAt
    have key : ∀ (τ : ℂ → ℝ) (L : ℂ →L[ℝ] ℝ), HasFDerivAt τ L 0 → τ 0 = 0 →
        iteratedFDerivWithin ℝ 1
          (familyInChart 𝓘(ℝ, Fin 1 → ℂ) (fun z => shearField (τ z)) crossing)
          s ((0 : ℂ), e₀) (fun _ => (1, 0)) = L 1 • A e₀ := by
      intro τ L hτ hτ0
      have hf : ∀ q ∈ s, familyInChart 𝓘(ℝ, Fin 1 → ℂ) (fun z => shearField (τ z)) crossing q =
          C q.2 + τ q.1 • A q.2 + τ q.1 ^ 2 • B q.2 := fun q hq =>
        (congrFun (GenericPathSanity.pathInChart_eq_coefficients (E := Fin 1 → ℂ)
          (fun _ => shearField (τ q.1)) crossing) (0, q.2)).trans (hco _ _ hq.2)
      have hsnd : ∀ {F : (Fin 1 → ℂ) → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)},
          ContDiffOn ℝ ∞ F (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (crossing : X)).target →
            HasFDerivAt (fun q : ℂ × (Fin 1 → ℂ) => F q.2)
              ((fderiv ℝ F e₀).comp (ContinuousLinearMap.snd ℝ ℂ (Fin 1 → ℂ))) ((0 : ℂ), e₀) :=
        fun h => HasFDerivAt.comp ((0 : ℂ), e₀) (hdiff h) hasFDerivAt_snd
      have hfst : HasFDerivAt (fun q : ℂ × (Fin 1 → ℂ) => τ q.1)
          (L.comp (ContinuousLinearMap.fst ℝ ℂ (Fin 1 → ℂ))) ((0 : ℂ), e₀) :=
        HasFDerivAt.comp ((0 : ℂ), e₀) hτ hasFDerivAt_fst
      have hd := (((hsnd hC).add (hfst.smul (hsnd hA))).add
        ((hfst.pow 2).smul (hsnd hB))).hasFDerivWithinAt (s := s)
      rw [iteratedFDerivWithin_one_apply hu, (hd.congr hf (hf _ hp)).fderivWithin hu]
      simp [hτ0]
    have hτ : ∀ n : ℕ, HasFDerivAt
        (fun z : ℂ => Real.sin ((n + 1) * z.re) / (n + 1) * bump (2 * z)) reCLM 0 := fun n => by
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have h1 : HasDerivAt (fun x : ℝ => Real.sin ((n + 1) * x) / (n + 1)) 1 (reCLM 0) := by
        have := (((hasDerivAt_id (reCLM 0)).const_mul ((n : ℝ) + 1)).sin).div_const ((n : ℝ) + 1)
        simpa [hn] using this
      have h2 := h1.comp_hasFDerivAt (0 : ℂ) reCLM.hasFDerivAt
      rw [one_smul] at h2
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [closedBall_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 10 by norm_num)] with z hz
      rw [bump_eq_one (by
        rw [norm_mul, Complex.norm_ofNat]
        linarith [mem_closedBall_zero_iff.1 hz]), mul_one]
      rfl
    have hc := ((continuous_eval_const
      (fun _ : Fin 1 => ((1 : ℂ), (0 : Fin 1 → ℂ)))).tendsto _).comp
      (((continuous_iteratedFDerivWithin_familyInChart 𝓘(ℝ, Fin 1 → ℂ) (crossing : X) 1 hp).tendsto
        _).comp h)
    have hl := tendsto_nhds_unique (hc.congr fun n => key _ _ (hτ n) (by simp)) tendsto_const_nhds
    have hA0 : A e₀ = 0 :=
      ((one_smul ℝ (A e₀)).symm.trans
        (hl.symm.trans (key (fun _ => 0) 0 (hasFDerivAt_const 0 0) rfl))).trans (zero_smul ℝ (A e₀))
    have hP : ∀ {W : Type} [AddCommGroup W] [Module ℝ W] (c a b : W), a = 0 →
        c + (1 : ℝ) • a + (1 : ℝ) ^ 2 • b = c + (-1 : ℝ) • a + (-1 : ℝ) ^ 2 • b := by
      rintro W _ _ c _ b rfl
      simp
    have hv : ∀ t : ℝ, shearField t crossing = C e₀ + t • A e₀ + t ^ 2 • B e₀ := fun t =>
      (PathCoefficients.coefficients_self (E := Fin 1 → ℂ) (fun _ => shearField t) 0
        (crossing : X)).symm.trans (hco t e₀ ht)
    have := shearField_crossing_injective ((hv 1).trans ((hP _ _ _ hA0).trans (hv (-1)).symm))
    norm_num at this

end TorusGeneric

/-! ### Moduli -/

section Moduli

/-- Multiplication by `w` on every tangent space of the plane, for every point of the disk. -/
def mulFamily (w : ℂ) : ℂ → ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x :=
  fun _ _ => (w • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

/-- Example. A constant map at a common point is a holomorphic triangle, for every family. -/
theorem const_mem_triangleModuli {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I₀ : ModelWithCorners ℝ E H} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X]
    (J : ℂ → ∀ x : X, TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x) {Tα Tβ Tγ : Set X} {p : X}
    (h : IsWhitneyTriangle Tα Tβ Tγ p p p (ContinuousMap.const (closedBall (0 : ℂ) 1) p)) :
    ContinuousMap.const (closedBall (0 : ℂ) 1) p ∈
      triangleModuli I₀ J (Quot.mk _ ⟨_, h⟩ : TriangleClass Tα Tβ Tγ p p p) := by
  have hc : diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1) p) = fun _ => p :=
    funext fun z => by unfold diskExtension; split_ifs <;> rfl
  refine ⟨h, rfl, ?_, fun z _ => ?_⟩
  · rw [hc]
    exact contMDiffOn_const
  · rw [hc, mfderiv_const]
    exact (map_zero _).symm

/-- Property. A holomorphic triangle lies in the moduli space of its own class only. -/
theorem eq_of_mem_triangleModuli {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I₀ : ModelWithCorners ℝ E H} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X]
    {J : ℂ → ∀ x : X, TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x} {Tα Tβ Tγ : Set X} {x y v : X}
    {ψ φ : TriangleClass Tα Tβ Tγ x y v} {u : C(closedBall (0 : ℂ) 1, X)}
    (h : u ∈ triangleModuli I₀ J ψ) (h' : u ∈ triangleModuli I₀ J φ) : ψ = φ :=
  h.choose_spec.1.symm.trans h'.choose_spec.1

/-- Property. The analogue of Lemma 3.2: for a family over the triangle the class of a
holomorphic triangle has no negative multiplicity at a marked point, and with multiplicity zero
there the triangle misses the divisor of the point. -/
theorem multiplicity_nonneg_of_mem_triangleModuli {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Set S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {T : ℝ} {J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsTriangleFamily a b c B V g Jab Jbc Jac T J) {p : S} (hp : p ∈ B)
    {x y v : SymmetricProductSpace S d} {ψ : TriangleClass (torus a) (torus b) (torus c) x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ) {m : ℤ}
    (hm : IsTriangleMultiplicity p ψ m) :
    0 ≤ m ∧ (m = 0 → ∀ z, u z ∉ SymmetricProductSpace.mk '' {q | ∃ k, q k = p}) := by
  obtain ⟨hW, rfl, hsm, hhol⟩ := hu
  obtain ⟨⟨⟨-, hab, hV, -, hB, -, -⟩, -⟩, ⟨⟨-, hbc, -⟩, -⟩⟩ := hJ.2.1 1 one_mem_puncturedTriangle
  rw [Set.disjoint_iUnion_right] at hab hbc
  have hpa : ∀ k, p ∉ a k := fun k h => Set.disjoint_left.1 (hab k) hp (Or.inl h)
  have hpb : ∀ k, p ∉ b k := fun k h => Set.disjoint_left.1 (hab k) hp (Or.inr h)
  have hpc : ∀ k, p ∉ c k := fun k h => Set.disjoint_left.1 (hbc k) hp (Or.inr h)
  obtain ⟨G, hG, hGl, hw⟩ := (isTriangleMultiplicity_mk_iff hpa hpb hpc hW).1 hm
  refine Polygon.nonneg_of_hasWinding (J := J) hV ?_ ?_ hsm (fun z hz _ => hhol z hz) ?_ hG hGl hw
  · rintro _ ⟨q, ⟨k, rfl⟩, rfl⟩
    exact hB ⟨q, ⟨k, hp⟩, rfl⟩
  · intro z hz x hx w
    refine (hJ.2.1 z ⟨ball_subset_closedBall hz, fun e => ?_⟩).1.2.2.1 0
      (left_mem_Icc.2 zero_le_one) x hx w
    simp only [mem_insert_iff, mem_singleton_iff] at e
    rcases e with rfl | rfl | rfl <;> simp at hz
  · intro z hz
    have hoff := (triangle_boundary_off hpa hpb hpc hW).2 z (mem_sphere_zero_iff_norm.2 hz)
    rintro ⟨q, ⟨k, hk⟩, hq⟩
    exact hoff q (hq.trans (Pinch.diskExtension_coe u z).symm) k hk

open HeegaardFloer.CurveFamily Manifold3 in
/-- The source's marked points meet every region of the three families. For a family over the
triangle with such points a holomorphic triangle has no negative multiplicity at any point off the
curves, marked or not. -/
theorem multiplicity_nonneg_of_meets_regions {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) {B : Set S}
    (hB : ∀ p ∈ offTriple a b c, (B ∩ connectedComponentIn (offTriple a b c) p).Nonempty)
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {T : ℝ} {J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsTriangleFamily (range ∘ a) (range ∘ b) (range ∘ c) B V g Jab Jbc Jac T J)
    {x y v : SymmetricProductSpace S d}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ) {p : S} (hp : p ∈ offTriple a b c) {m : ℤ}
    (hm : IsTriangleMultiplicity p ψ m) : 0 ≤ m := by
  obtain ⟨q, hqB, hq⟩ := hB p hp
  obtain ⟨hW, rfl, -⟩ := id hu
  obtain ⟨f, hwind, hf⟩ := HS.exists_isTriangleDomain ha hb hc hW
  have key : ∀ r ∈ offTriple a b c, ∀ n, IsTriangleMultiplicity r
      (Quot.mk _ ⟨u, hW⟩ :
        TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) n ↔
      n = f r := fun r hr n => by
    simp only [offTriple, mem_compl_iff, mem_union, not_or] at hr
    exact (isTriangleMultiplicity_mk_iff (fun k hk => hr.1.1 (mem_iUnion.2 ⟨k, hk⟩))
      (fun k hk => hr.1.2 (mem_iUnion.2 ⟨k, hk⟩)) (fun k hk => hr.2 (mem_iUnion.2 ⟨k, hk⟩))
      hW).trans ⟨fun h => h.unique SymmetricProductSpace.mk_surjective (hwind r hr.1.1 hr.1.2 hr.2),
        fun h => h ▸ hwind r hr.1.1 hr.1.2 hr.2⟩
  have hoff : (univ \ (circleSet a ∪ circleSet b)) \ circleSet c = offTriple a b c := by
    simp only [offTriple, compl_eq_univ_sdiff, sdiff_sdiff]
  rw [(key p hp m).1 hm, ← hf.const p (hoff ▸ hp) q (hoff ▸ hq)]
  exact (multiplicity_nonneg_of_mem_triangleModuli hJ hqB hu
    ((key q (connectedComponentIn_subset _ _ hq) _).2 rfl)).1

/-- The source's equation. For a family of nearly symmetric structures over the triangle the
holomorphic triangles of a class in the symmetric product are its triangles that are smooth inside
and have a complex linear derivative there: `du ∘ i = J_z ∘ du`, in every direction. -/
theorem mem_triangleModuli_iff_complexLinear {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Set S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {T : ℝ} {J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsTriangleFamily a b c B V g Jab Jbc Jac T J)
    {x y v : SymmetricProductSpace S d} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u) :
    u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J (Quot.mk _ ⟨u, hu⟩ : TriangleClass _ _ _ x y v) ↔
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1) ∧
        ∀ z ∈ ball (0 : ℂ) 1, ∀ ζ : ℂ,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (I * ζ) =
            J z (diskExtension u z)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z ζ) := by
  constructor
  · rintro ⟨-, -, hs, h⟩
    refine ⟨hs, fun z hz ζ => ?_⟩
    have hz' : z ∈ puncturedTriangle := by
      refine ⟨ball_subset_closedBall hz, ?_⟩
      rintro (rfl | rfl | rfl) <;> simp at hz
    have hsq : ∀ p w, J z p (J z p w) = -w := (hJ.2.1 z hz').1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
    set L : ℂ →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z with hL
    set K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := J z (diskExtension u z) with hK
    have h1 : L I = K (L 1) := h z hz
    have h2 : K (K (L 1)) = -L 1 := hsq _ _
    have e1 : I * ζ = ζ.re • I - ζ.im • (1 : ℂ) := by
      apply Complex.ext <;> simp
    have e2 : ζ = ζ.re • (1 : ℂ) + ζ.im • I := by
      apply Complex.ext <;> simp
    change L (I * ζ) = K (L ζ)
    rw [e1, map_sub, map_smul, map_smul, h1]
    conv_rhs => rw [e2, map_add, map_smul, map_smul, h1, map_add, map_smul, map_smul, h2]
    rw [smul_neg, sub_eq_add_neg]
  · rintro ⟨hs, h⟩
    exact ⟨hu, rfl, hs, fun z hz => by simpa using h z hz 1⟩

/-- The inclusion of the disk is a triangle with the unit circle for the three subsets. -/
theorem isWhitneyTriangle_incl :
    IsWhitneyTriangle (sphere (0 : ℂ) 1) (sphere 0 1) (sphere 0 1) (-I) (-1) I incl :=
  ⟨fun _ hz => hz, fun _ hz => hz, fun _ hz => hz, fun _ hz _ => mem_sphere_zero_iff_norm.2 hz,
    fun _ hz _ _ => mem_sphere_zero_iff_norm.2 hz, fun _ hz _ _ => mem_sphere_zero_iff_norm.2 hz⟩

/-- The derivative of the inclusion inside the disk is the identity. -/
theorem mfderiv_incl {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension incl) z v = v := by
  have hev : diskExtension incl =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact ModuliSanity.diskExtension_incl (ball_subset_closedBall hw)
  rw [mfderiv_eq_fderiv, hev.fderiv_eq, fderiv_id]
  rfl

/-- Example and non-examples. The inclusion of the disk is a holomorphic triangle for `i`, not
for `-i`, nor for a family that is `-i` at the centre of the disk alone. -/
theorem incl_mem_triangleModuli :
    incl ∈ triangleModuli 𝓘(ℝ, ℂ) (mulFamily I)
        (Quot.mk _ ⟨incl, isWhitneyTriangle_incl⟩ :
          TriangleClass (sphere (0 : ℂ) 1) (sphere 0 1) (sphere 0 1) (-I) (-1) I) ∧
      incl ∉ triangleModuli 𝓘(ℝ, ℂ) (mulFamily (-I))
        (Quot.mk _ ⟨incl, isWhitneyTriangle_incl⟩ :
          TriangleClass (sphere (0 : ℂ) 1) (sphere 0 1) (sphere 0 1) (-I) (-1) I) ∧
      incl ∉ triangleModuli 𝓘(ℝ, ℂ) (fun z => mulFamily (if z = 0 then -I else I) z)
        (Quot.mk _ ⟨incl, isWhitneyTriangle_incl⟩ :
          TriangleClass (sphere (0 : ℂ) 1) (sphere 0 1) (sphere 0 1) (-I) (-1) I) := by
  refine ⟨⟨isWhitneyTriangle_incl, rfl, ?_, fun z hz => ?_⟩, fun h => ?_, fun h => ?_⟩
  · exact (contMDiff_id.contMDiffOn).congr fun w hw =>
      ModuliSanity.diskExtension_incl (ball_subset_closedBall hw)
  · rw [mfderiv_incl hz, mfderiv_incl hz]
    show (I : ℂ) = I • (1 : ℂ)
    simp
  · have h0 := h.2.2.2 0 (mem_ball_self one_pos)
    rw [mfderiv_incl (mem_ball_self one_pos), mfderiv_incl (mem_ball_self one_pos)] at h0
    change (I : ℂ) = (-I) • (1 : ℂ) at h0
    norm_num [Complex.ext_iff] at h0
  · have h0 := h.2.2.2 0 (mem_ball_self one_pos)
    rw [mfderiv_incl (mem_ball_self one_pos), mfderiv_incl (mem_ball_self one_pos)] at h0
    change (I : ℂ) = (if (0 : ℂ) = 0 then -I else I) • (1 : ℂ) at h0
    norm_num [Complex.ext_iff] at h0

/-- Example. With the three arcs between the vertices for the three subsets the inclusion of the
disk is a holomorphic triangle with three different edges. -/
theorem incl_mem_triangleModuli_arcs :
    ∃ h : IsWhitneyTriangle {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ z.im ≤ 0}
        {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ 0 ≤ z.im} (-I) (-1) I incl,
      incl ∈ triangleModuli 𝓘(ℝ, ℂ) (mulFamily I) (Quot.mk _ ⟨incl, h⟩ :
        TriangleClass _ _ _ _ _ _) :=
  ⟨⟨fun _ hz => hz, fun _ hz => hz, fun _ hz => hz, fun _ hz h => ⟨hz, h⟩,
      fun _ hz h hi => ⟨hz, h, hi⟩, fun _ hz h hi => ⟨hz, h, hi⟩⟩,
    _, rfl, incl_mem_triangleModuli.1.choose_spec.2.1, incl_mem_triangleModuli.1.choose_spec.2.2⟩

/-- The complex structures `J_z` of the plane with `J_z 1 = (1 + Im z / 2) i`. -/
def stretchFamily : EndomorphismFamily 𝓘(ℝ, ℂ) ℂ := fun z _ =>
  reCLM.smulRight ((1 + z.im / 2) * I) - imCLM.smulRight (1 + z.im / 2 : ℂ)⁻¹

/-- The map `x + i y ↦ x + i (y + y² / 4)` of the disk to the plane. -/
def stretchDisk : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => (z : ℂ) + ((z : ℂ).im ^ 2 * (1 / 4)) • I, by fun_prop⟩

/-- It is a triangle with the whole plane for the three subsets. -/
theorem isWhitneyTriangle_stretchDisk :
    IsWhitneyTriangle (univ : Set ℂ) univ univ (-(3 / 4) * I) (-1) (5 / 4 * I) stretchDisk := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun _ _ _ => mem_univ _,
    fun _ _ _ _ => mem_univ _, fun _ _ _ _ => mem_univ _⟩ <;>
  · show (z : ℂ) + ((z : ℂ).im ^ 2 * (1 / 4)) • I = _
    rw [hz]
    norm_num [Complex.ext_iff]

/-- Value. This triangle is holomorphic for these structures, which change with the point of the
disk, and not for the structures at the conjugate point. -/
theorem stretchDisk_mem_triangleModuli :
    stretchDisk ∈ triangleModuli 𝓘(ℝ, ℂ) stretchFamily
        (Quot.mk _ ⟨stretchDisk, isWhitneyTriangle_stretchDisk⟩ :
          TriangleClass (univ : Set ℂ) univ univ (-(3 / 4) * I) (-1) (5 / 4 * I)) ∧
      stretchDisk ∉ triangleModuli 𝓘(ℝ, ℂ) (fun z => stretchFamily (starRingEnd ℂ z))
        (Quot.mk _ ⟨stretchDisk, isWhitneyTriangle_stretchDisk⟩ :
          TriangleClass (univ : Set ℂ) univ univ (-(3 / 4) * I) (-1) (5 / 4 * I)) := by
  have hev : ∀ w ∈ ball (0 : ℂ) 1, diskExtension stretchDisk w = w + (w.im ^ 2 * (1 / 4)) • I :=
    fun w hw => dif_pos (ball_subset_closedBall hw)
  have hd : ∀ z ∈ ball (0 : ℂ) 1, ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension stretchDisk) z v =
      (v + (z.im / 2 * v.im) • I : ℂ) := by
    intro z hz v
    have h := ((hasFDerivAt_id (𝕜 := ℝ) z).add
      ((((imCLM.hasFDerivAt (x := z)).pow 2).mul_const (1 / 4)).smul_const I)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hev)
    rw [mfderiv_eq_fderiv, h.fderiv]
    show v + (1 / 4 * (2 • z.im ^ (2 - 1) * v.im)) • I = _
    congr 2
    norm_num
    ring
  have hJ : ∀ z w : ℂ, z ∈ ball (0 : ℂ) 1 →
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension stretchDisk) z I =
        stretchFamily w (diskExtension stretchDisk z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension stretchDisk) z (1 : ℂ)) ↔ z.im = w.im) := by
    intro z w hz
    rw [hd z hz, hd z hz]
    show (I + (z.im / 2 * I.im) • I : ℂ) = ((1 : ℂ) + (z.im / 2 * (1 : ℂ).im) • I).re •
      ((1 + w.im / 2) * I) - ((1 : ℂ) + (z.im / 2 * (1 : ℂ).im) • I).im • (1 + w.im / 2 : ℂ)⁻¹ ↔ _
    simp [Complex.ext_iff]
  refine ⟨⟨isWhitneyTriangle_stretchDisk, rfl, ?_, fun z hz => (hJ z z hz).2 rfl⟩, fun h => ?_⟩
  · exact contMDiffOn_iff_contDiffOn.2 ((contDiff_id.add
      (((imCLM.contDiff.pow 2).mul contDiff_const).smul contDiff_const)).contDiffOn.congr hev)
  · have hb : I / 2 ∈ ball (0 : ℂ) 1 := by norm_num
    have h0 := (hJ (I / 2) (starRingEnd ℂ (I / 2)) hb).1 (h.2.2.2 (I / 2) hb)
    rw [conj_im] at h0
    norm_num at h0

/-- The arcs between the vertices, each with a line through `3`, as three families of two
curves. -/
def arcLines : Fin 3 → Fin 2 → Set ℂ :=
  ![![{z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re}, {z : ℂ | z.im = 0}],
    ![{z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ z.im ≤ 0}, {z : ℂ | z.re = 3}],
    ![{z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ 0 ≤ z.im}, {z : ℂ | z.re + z.im = 3}]]

/-- The disk paired with the point `3`, in the symmetric square. -/
def squareDisk : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 2) :=
  ((ModuliTransport.realDiffeomorph (CoefficientDiffeomorph.square ω)).toHomeomorph :
    C(Fin 2 → ℂ, SymmetricProductSpace ℂ 2)).comp (VietaModel.pairDisk incl 3)

/-- The value of `squareDisk`. -/
theorem squareDisk_apply (z : closedBall (0 : ℂ) 1) :
    squareDisk z = SymmetricProductSpace.mk ![(z : ℂ), 3] :=
  CoefficientDiffeomorph.square_vieta ω _

/-- It is a Whitney triangle for the tori of the three families. -/
theorem isWhitneyTriangle_squareDisk :
    IsWhitneyTriangle (torus (arcLines 0)) (torus (arcLines 1)) (torus (arcLines 2))
      (SymmetricProductSpace.mk ![-I, 3]) (SymmetricProductSpace.mk ![-1, 3])
      (SymmetricProductSpace.mk ![I, 3]) squareDisk := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz h => ?_, fun z hz h hi => ?_,
    fun z hz h hi => ?_⟩ <;> rw [squareDisk_apply]
  · rw [hz]
  · rw [hz]
  · rw [hz]
  all_goals refine ⟨![(z : ℂ), 3], fun k => ?_, rfl⟩
  all_goals fin_cases k <;> simp [arcLines, *]

/-- Example in dimension two. The disk paired with a point is a holomorphic triangle in the
symmetric square for the complex structure. -/
theorem squareDisk_mem_triangleModuli :
    squareDisk ∈ triangleModuli 𝓘(ℝ, Fin 2 → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace ℂ 2))
      (Quot.mk _ ⟨squareDisk, isWhitneyTriangle_squareDisk⟩ :
        TriangleClass (torus (arcLines 0)) (torus (arcLines 1)) (torus (arcLines 2))
          (SymmetricProductSpace.mk ![-I, 3]) (SymmetricProductSpace.mk ![-1, 3])
          (SymmetricProductSpace.mk ![I, 3])) := by
  have h := ModuliTransport.isHolomorphicDisk_comp
    (ModuliTransport.intertwines_smul_I (CoefficientDiffeomorph.square ω))
    (VietaModel.isHolomorphicDisk_pairDisk 3 (u := incl)
      (differentiableOn_id.congr fun w hw =>
        ModuliSanity.diskExtension_incl (ball_subset_closedBall hw)))
  exact ⟨isWhitneyTriangle_squareDisk, rfl, h.1, h.2⟩

/-- The map `z ↦ |Re z|` of the disk to the line. -/
def absRe : C(closedBall (0 : ℂ) 1, ℝ) := ⟨fun z => |(z : ℂ).re|, by fun_prop⟩

/-- The map `|Re z|` is a triangle between whole lines. -/
theorem isWhitneyTriangle_absRe :
    IsWhitneyTriangle (univ : Set ℝ) univ univ 0 1 0 absRe := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun _ _ _ => mem_univ _,
    fun _ _ _ _ => mem_univ _, fun _ _ _ _ => mem_univ _⟩ <;>
  · show |(z : ℂ).re| = _
    rw [hz]
    simp

/-- Non-example. The equation alone is not enough: `|Re z|` satisfies it for the zero family
wherever it is differentiable, and where it is not its derivative reads as zero; but it is not
smooth inside. -/
theorem absRe_notMem_triangleModuli :
    absRe ∉ triangleModuli 𝓘(ℝ, ℝ) zeroFamily
      (Quot.mk _ ⟨absRe, isWhitneyTriangle_absRe⟩ :
        TriangleClass (univ : Set ℝ) univ univ 0 1 0) := by
  rintro ⟨-, -, hsm, -⟩
  have h1 : ContinuousAt (diskExtension absRe) 0 :=
    (hsm.continuousOn).continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have h2 : DifferentiableAt ℝ (diskExtension absRe) (0 : ℂ) :=
    ((contMDiffOn_iff_contDiffOn.1 hsm).differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have h3 : DifferentiableAt ℝ (fun t : ℝ => diskExtension absRe (t : ℂ)) 0 :=
    DifferentiableAt.comp (g := diskExtension absRe) (0 : ℝ) (by simpa using h2)
      Complex.ofRealCLM.differentiableAt
  refine not_differentiableAt_abs_zero (h3.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 one_pos) one_pos] with t ht
  have hb : (t : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨ht.1.le, ht.2.le⟩
  unfold diskExtension
  rw [dif_pos hb]
  exact (congrArg abs (ofReal_re t)).symm

end Moduli

/-! ### The expected dimension -/

section ExpectedDimension

open FarFloer.Signs (triangleSectionSubmodule triangleTargetSubmodule)
open FarFloer.ContactIndependence (IsOverTriangle triangleOperator)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- The source's definition. The index of a class is the expected dimension of its moduli space:
for a generic family over the triangle the holomorphic triangles of a class of index `μ` have,
near each of them, a chart in the space of dimension `μ`, and there are none for negative `μ`. -/
theorem dimension_of_isTriangleIndex (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac) :
    HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac fun J =>
      ∀ (x y v : SymmetricProductSpace D.Surface D.d)
        (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x y v) (μ : ℤ),
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
        ∀ u : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ,
          ∃ (n : ℕ) (c : OpenPartialHomeomorph (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ)
            (EuclideanSpace ℝ (Fin n))), u ∈ c.source ∧ (n : ℤ) = μ :=
  FurtherNotions.holdsForGenericTriangleFamily_dimension Δ hij hjl hil hab hbc hac

/-- The index is a Fredholm index. A class has index `μ` exactly when a triangle of the class, with
a frame that is real on the three tori, has a Cauchy-Riemann operator whose kernel and cokernel are
finite-dimensional with difference of dimensions `μ`. -/
theorem isTriangleIndex_iff_fredholmIndex (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {T : ℝ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
        {x y v : SymmetricProductSpace D.Surface D.d}
    (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v) (μ : ℤ) :
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ↔
      ∃ (r : StripRep D.d (SymmetricProductSpace D.Surface D.d))
        (A : triangleSectionSubmodule D.d →ₗ[ℝ] triangleTargetSubmodule D.d),
        IsOverTriangle r K ψ ∧ (∀ ξ, (A ξ : ℝ × ℝ → Fin D.d → ℂ) = triangleOperator r K ξ) ∧
        FiniteDimensional ℝ A.ker ∧ FiniteDimensional ℝ (triangleTargetSubmodule D.d ⧸ A.range) ∧
        (Module.finrank ℝ A.ker : ℤ) -
          Module.finrank ℝ (triangleTargetSubmodule D.d ⧸ A.range) = μ := by
  have hexp : ∀ i k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => D.curve i k (Circle.exp θ) :=
    fun i k => (D.curve_isSmoothEmbedding i k).contMDiff.comp contMDiff_circleExp
  exact FurtherNotions.TriangleIndex.isTriangleIndex_iff_exists
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
    (hexp i) (hexp j) (hexp l) hK (D.transverse i j hij) (D.transverse j l hjl)
    (D.transverse i l hil) (D.torus_inter_inter_eq_empty hij hjl hil) ψ

end ExpectedDimension

end TriangleSanity

end FloerAnalysis

end
