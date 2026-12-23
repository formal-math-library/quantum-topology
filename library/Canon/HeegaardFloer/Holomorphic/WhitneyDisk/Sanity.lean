/-
Tests for Whitney disks and their homotopy classes.
-/
import Canon.HeegaardFloer.Holomorphic.WhitneyDisk
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.CLS.Juxtaposition
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.Diagram.GreatCircleDiscs
import Canon.Lemmas.HeegaardFloer.ModelDisk
import Canon.Lemmas.HeegaardFloer.WhitneyPath
import Mathlib.Topology.Homotopy.Affine
import Canon.Lemmas.HeegaardFloer.FirstPower
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Tests for `HeegaardFloer.IsWhitneyDisk` and `HeegaardFloer.WhitneyClass`

* Examples: the constant disc at a point of both subsets; the inclusion of the disc in the plane,
  from `-i` to `i` between the right and the left half of the unit circle; the two bigons between
  the unit circle and the imaginary axis, which are the disc folded onto its right half and the
  mirror image of that map; a disc in the circle that winds once around it.
* The other form: in terms of the points `exp (i θ)` of the unit circle, the ends are the points
  of angles `-π / 2` and `π / 2`, the first subset carries the angles between `-π / 2` and
  `π / 2` and the second those between `π / 2` and `3 π / 2`.
* Values and properties: the ends of a Whitney disk lie in both subsets, and are joined by a
  path in each of them; the subsets may be enlarged; a continuous map carries Whitney disks to
  Whitney disks; the half turn of the disc exchanges the ends and the subsets, the reflection
  in the real axis exchanges the ends only.  Two Whitney disks give the same class exactly when
  they are homotopic through Whitney disks; there is a class exactly when there is a Whitney
  disk; for convex subsets of a vector space there is one class at most, and exactly one between
  two points of both subsets, as in a space with one point; the two bigons between the unit
  circle and the imaginary axis are different classes, also with the two curves exchanged, and
  become one class when the circle is replaced by the whole plane; in the circle the constant disc
  and the winding disc are different classes.
* Splicing: stacking a disk from `x` to `y` below one from `y` to `z` gives an operation on
  classes, associative, with the constant disks as units and the mirror images as inverses, so
  that the classes from `x` to `x` form a group; it is not trivial for the two bigons.
* Symmetric products: a tuple of Whitney disks in the surface gives one between the two tori in
  the symmetric product; in the square of the plane the two bigons, each next to a fixed second
  point, are different classes between the tori of two pairs of circles and lines.
* Multiplicities: between the two tori of a Riemann surface a class has exactly one intersection
  number with the tuples through a point off the curves; these numbers add under splicing and are
  constant on the components of the surface minus the curves.  For a bigon on the sphere they are
  one inside the bigon and zero elsewhere.
* Non-examples: the inclusion of the disc is not a Whitney disk from `i` to `-i`, nor with the
  two halves of the circle exchanged; the right bigon is not a Whitney disk with the circle and
  the axis exchanged; no Whitney disk joins `-1` to `1` when the first subset is the complement
  of the imaginary axis.
-/

namespace HeegaardFloer

open Set Metric Complex ModelDisk

open scoped ComplexConjugate Real

section General

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y : X} {u : C(closedBall (0 : ℂ) 1, X)}

/-- Example. The constant disc at a point of both subsets is a Whitney disk from this point to
itself. -/
theorem isWhitneyDisk_const (hα : x ∈ Tα) (hβ : x ∈ Tβ) :
    IsWhitneyDisk Tα Tβ x x (ContinuousMap.const (closedBall (0 : ℂ) 1) x) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hα, fun _ _ _ => hβ⟩

/-- The other form. In terms of the points `exp (i θ)` of the unit circle: the disc sends the
point of angle `-π / 2` to `x`, the point of angle `π / 2` to `y`, the points of angle between
`-π / 2` and `π / 2` into the first subset and the points of angle between `π / 2` and `3 π / 2`
into the second. -/
theorem isWhitneyDisk_iff_circlePt :
    IsWhitneyDisk Tα Tβ x y u ↔ u (circlePt (-(π / 2))) = x ∧ u (circlePt (π / 2)) = y ∧
      (∀ θ ∈ Icc (-(π / 2)) (π / 2), u (circlePt θ) ∈ Tα) ∧
      ∀ θ ∈ Icc (π / 2) (3 * π / 2), u (circlePt θ) ∈ Tβ := by
  constructor
  · rintro ⟨hx, hy, hα, hβ⟩
    refine ⟨hx _ coe_circlePt_neg_pi_div_two, hy _ coe_circlePt_pi_div_two, fun θ hθ => ?_,
      fun θ hθ => ?_⟩
    · refine hα _ (norm_circlePt θ) ?_
      rw [re_circlePt]
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le hθ.1 hθ.2
    · refine hβ _ (norm_circlePt θ) ?_
      rw [re_circlePt]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])
  · rintro ⟨hx, hy, hα, hβ⟩
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_, fun z hz hre => ?_⟩
    · rw [show z = circlePt (-(π / 2)) from
        Subtype.ext (hz.trans coe_circlePt_neg_pi_div_two.symm)]
      exact hx
    · rw [show z = circlePt (π / 2) from Subtype.ext (hz.trans coe_circlePt_pi_div_two.symm)]
      exact hy
    · obtain ⟨θ, hθ, rfl⟩ := exists_circlePt_of_re_nonneg hz hre
      exact hα θ hθ
    · obtain ⟨θ, hθ, rfl⟩ := exists_circlePt_of_re_nonpos hz hre
      exact hβ θ hθ

/-- Property. The two ends of a Whitney disk lie in both subsets. -/
theorem IsWhitneyDisk.mem_inter (h : IsWhitneyDisk Tα Tβ x y u) :
    x ∈ Tα ∩ Tβ ∧ y ∈ Tα ∩ Tβ := by
  have hm : ‖(circlePt (-(π / 2)) : ℂ)‖ = 1 := norm_circlePt _
  have hr : (circlePt (-(π / 2)) : ℂ).re = 0 := by
    rw [coe_circlePt_neg_pi_div_two]
    simp
  have hp : ‖(circlePt (π / 2) : ℂ)‖ = 1 := norm_circlePt _
  have hr' : (circlePt (π / 2) : ℂ).re = 0 := by
    rw [coe_circlePt_pi_div_two]
    simp
  have ex : u (circlePt (-(π / 2))) = x := h.1 _ coe_circlePt_neg_pi_div_two
  have ey : u (circlePt (π / 2)) = y := h.2.1 _ coe_circlePt_pi_div_two
  exact ⟨⟨ex ▸ h.2.2.1 _ hm hr.ge, ex ▸ h.2.2.2 _ hm hr.le⟩,
    ey ▸ h.2.2.1 _ hp hr'.ge, ey ▸ h.2.2.2 _ hp hr'.le⟩

/-- Property. A Whitney disk stays one when the two subsets are enlarged. -/
theorem IsWhitneyDisk.mono {Tα' Tβ' : Set X} (h : IsWhitneyDisk Tα Tβ x y u) (hα : Tα ⊆ Tα')
    (hβ : Tβ ⊆ Tβ') : IsWhitneyDisk Tα' Tβ' x y u :=
  ⟨h.1, h.2.1, fun z hz hr => hα (h.2.2.1 z hz hr), fun z hz hr => hβ (h.2.2.2 z hz hr)⟩

/-- Property. A continuous map carries a Whitney disk to a Whitney disk between the images of
the two subsets. -/
theorem IsWhitneyDisk.map {Y : Type*} [TopologicalSpace Y] (h : IsWhitneyDisk Tα Tβ x y u)
    (f : C(X, Y)) : IsWhitneyDisk (f '' Tα) (f '' Tβ) (f x) (f y) (f.comp u) :=
  ⟨fun z hz => congrArg f (h.1 z hz), fun z hz => congrArg f (h.2.1 z hz),
    fun z hz hr => mem_image_of_mem f (h.2.2.1 z hz hr),
    fun z hz hr => mem_image_of_mem f (h.2.2.2 z hz hr)⟩

/-- Property. The half turn of the disc exchanges the two ends and the two arcs of the circle:
it turns a Whitney disk from `x` to `y` into a Whitney disk from `y` to `x` for the two subsets
in the other order. -/
theorem IsWhitneyDisk.comp_negDisk (h : IsWhitneyDisk Tα Tβ x y u) :
    IsWhitneyDisk Tβ Tα y x (u.comp negDisk) := by
  refine ⟨fun z hz => h.2.1 _ ?_, fun z hz => h.1 _ ?_, fun z hz hr => h.2.2.2 _ ?_ ?_,
    fun z hz hr => h.2.2.1 _ ?_ ?_⟩
  · rw [coe_negDisk, hz, neg_neg]
  · rw [coe_negDisk, hz]
  · rw [coe_negDisk, norm_neg]
    exact hz
  · rw [coe_negDisk, neg_re]
    linarith
  · rw [coe_negDisk, norm_neg]
    exact hz
  · rw [coe_negDisk, neg_re]
    linarith

/-- Property. The reflection of the disc in the real axis exchanges the two ends and keeps each
arc of the circle: it turns a Whitney disk from `x` to `y` into a Whitney disk from `y` to `x`
for the same subsets. -/
theorem IsWhitneyDisk.comp_conjDisk (h : IsWhitneyDisk Tα Tβ x y u) :
    IsWhitneyDisk Tα Tβ y x (u.comp conjDisk) := by
  refine ⟨fun z hz => h.2.1 _ ?_, fun z hz => h.1 _ ?_, fun z hz hr => h.2.2.1 _ ?_ ?_,
    fun z hz hr => h.2.2.2 _ ?_ ?_⟩
  · rw [coe_conjDisk, hz]
    simp
  · rw [coe_conjDisk, hz]
    simp
  · rw [coe_conjDisk, RCLike.norm_conj]
    exact hz
  · rw [coe_conjDisk, conj_re]
    exact hr
  · rw [coe_conjDisk, RCLike.norm_conj]
    exact hz
  · rw [coe_conjDisk, conj_re]
    exact hr

/-- Property. The two ends of a Whitney disk are joined by a path in the first subset, the image
of the right half of the circle, and by a path in the second subset, the image of the left
half. -/
theorem IsWhitneyDisk.joinedIn (h : IsWhitneyDisk Tα Tβ x y u) :
    JoinedIn Tα x y ∧ JoinedIn Tβ x y :=
  ⟨⟨⟨⟨fun s => u (rightArc s), u.continuous.comp continuous_rightArc⟩,
      h.1 _ coe_rightArc_zero, h.2.1 _ coe_rightArc_one⟩,
      fun s => h.2.2.1 _ (norm_rightArc s) (re_rightArc_nonneg s)⟩,
    ⟨⟨⟨fun s => u (leftArc s), u.continuous.comp continuous_leftArc⟩,
      h.1 _ coe_leftArc_zero, h.2.1 _ coe_leftArc_one⟩,
      fun s => h.2.2.2 _ (norm_leftArc s) (re_leftArc_nonpos s)⟩⟩

end General

section Plane

/-- Example. The inclusion of the closed unit disc in the plane is a Whitney disk from `-i` to
`i` between the right half and the left half of the unit circle. -/
theorem isWhitneyDisk_incl :
    IsWhitneyDisk {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} (-I) I incl :=
  ⟨fun _ hz => hz, fun _ hz => hz, fun _ hz hr => ⟨hz, hr⟩, fun _ hz hr => ⟨hz, hr⟩⟩

/-- Non-example. The inclusion of the disc is not a Whitney disk from `i` to `-i`: the first end
is the image of `-i`. -/
theorem not_isWhitneyDisk_incl_swap_ends :
    ¬ IsWhitneyDisk {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} I (-I) incl := by
  intro h
  have h1 := h.1 (circlePt (-(π / 2))) coe_circlePt_neg_pi_div_two
  rw [incl_apply, coe_circlePt_neg_pi_div_two] at h1
  have h2 := congrArg Complex.im h1
  norm_num at h2

/-- Non-example. The inclusion of the disc is not a Whitney disk with the two halves of the
circle exchanged: the first subset carries the points of non-negative real part, such as `1`. -/
theorem not_isWhitneyDisk_incl_swap_arcs :
    ¬ IsWhitneyDisk {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} (-I) I incl := by
  intro h
  have h1 : (circlePt 0 : ℂ).re ≤ 0 :=
    (h.2.2.1 (circlePt 0) (norm_circlePt 0) (by rw [re_circlePt, Real.cos_zero]; norm_num)).2
  rw [re_circlePt, Real.cos_zero] at h1
  linarith

/-- Example. The closed unit disc folded onto its right half is a Whitney disk from `-i` to `i`
between the unit circle and the imaginary axis: the bigon on the side of `1`. -/
theorem isWhitneyDisk_rightBigon :
    IsWhitneyDisk (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} (-I) I rightBigon := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hr => ?_, fun z hz hr => ?_⟩
  · rw [rightBigon_of_re_nonneg (by rw [hz]; simp), hz]
  · rw [rightBigon_of_re_nonneg (by rw [hz]; simp), hz]
  · rw [rightBigon_of_re_nonneg hr]
    exact mem_sphere_zero_iff_norm.2 hz
  · exact re_rightBigon_of_re_nonpos hr

/-- Example. The mirror image of the fold is a Whitney disk from `-i` to `i` between the unit
circle and the imaginary axis: the bigon on the side of `-1`. -/
theorem isWhitneyDisk_leftBigon :
    IsWhitneyDisk (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} (-I) I leftBigon := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hr => ?_, fun z hz hr => ?_⟩
  · rw [leftBigon_apply, rightBigon_of_re_nonneg (by rw [hz]; simp), hz]
    simp
  · rw [leftBigon_apply, rightBigon_of_re_nonneg (by rw [hz]; simp), hz]
    simp
  · rw [leftBigon_apply, rightBigon_of_re_nonneg hr, mem_sphere_zero_iff_norm, norm_neg,
      RCLike.norm_conj]
    exact hz
  · change (leftBigon z).re = 0
    rw [leftBigon_apply, neg_re, conj_re, re_rightBigon_of_re_nonpos hr, neg_zero]

/-- Non-example. The right bigon is not a Whitney disk with the circle and the axis exchanged:
it sends `1`, a point of the right half of the circle, off the imaginary axis. -/
theorem not_isWhitneyDisk_rightBigon_swap :
    ¬ IsWhitneyDisk {z : ℂ | z.re = 0} (sphere (0 : ℂ) 1) (-I) I rightBigon := by
  intro h
  have h0 : 0 ≤ (circlePt 0 : ℂ).re := by
    rw [re_circlePt, Real.cos_zero]
    norm_num
  have h1 : (rightBigon (circlePt 0)).re = 0 := h.2.2.1 (circlePt 0) (norm_circlePt 0) h0
  rw [rightBigon_of_re_nonneg h0, re_circlePt, Real.cos_zero] at h1
  exact one_ne_zero h1

/-- Non-example. No Whitney disk joins `-1` to `1` when the first subset is the complement of
the imaginary axis and the second the whole plane, although both points lie in both subsets:
the two points are not joined by a path off the axis. -/
theorem not_isWhitneyDisk_compl_axis (u : C(closedBall (0 : ℂ) 1, ℂ)) :
    ¬ IsWhitneyDisk {z : ℂ | z.re ≠ 0} univ (-1) 1 u := by
  intro h
  obtain ⟨γ, hγ⟩ := h.joinedIn.1
  have hc : Continuous fun s => (γ s).re := Complex.continuous_re.comp γ.continuous
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge (c := (0 : ℝ)) hc ⟨0, by simp⟩
    ⟨1, by simp⟩
  exact hγ s hs

end Plane

section Classes

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y : X}

/-- Property. Two Whitney disks give the same class exactly when they are homotopic through
Whitney disks: this relation is already an equivalence. -/
theorem whitneyClass_mk_eq_mk_iff
    (u v : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}) :
    (Quot.mk _ u : WhitneyClass Tα Tβ x y) = Quot.mk _ v ↔
      ContinuousMap.HomotopicWith u.1 v.1 (IsWhitneyDisk Tα Tβ x y) := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel a b hab => exact hab
    | refl a => exact ContinuousMap.HomotopicWith.refl a.1 a.2
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · exact fun h => Quot.sound h

/-- Property. There is a class of Whitney disks exactly when there is a Whitney disk. -/
theorem nonempty_whitneyClass_iff :
    Nonempty (WhitneyClass Tα Tβ x y) ↔ ∃ u, IsWhitneyDisk Tα Tβ x y u := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨u, -⟩ := Quot.exists_rep φ
    exact ⟨u.1, u.2⟩
  · rintro ⟨u, hu⟩
    exact ⟨Quot.mk _ ⟨u, hu⟩⟩

/-- Value. There is no class of Whitney disks between two points that are not joined by a path
in the first subset, or not joined by a path in the second. -/
theorem isEmpty_whitneyClass_of_not_joinedIn (h : ¬ (JoinedIn Tα x y ∧ JoinedIn Tβ x y)) :
    IsEmpty (WhitneyClass Tα Tβ x y) :=
  not_nonempty_iff.1 fun hn => by
    obtain ⟨u, hu⟩ := nonempty_whitneyClass_iff.1 hn
    exact h hu.joinedIn

/-- Value. In a space with one point there is exactly one class of Whitney disks. -/
theorem nonempty_unique_whitneyClass_unit :
    Nonempty (Unique (WhitneyClass (univ : Set Unit) univ () ())) := by
  refine ⟨⟨⟨Quot.mk _ ⟨ContinuousMap.const (closedBall (0 : ℂ) 1) (),
    isWhitneyDisk_const (mem_univ _) (mem_univ _)⟩⟩, fun φ => ?_⟩⟩
  obtain ⟨u, rfl⟩ := Quot.exists_rep φ
  congr 1

end Classes

section Convex

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Module ℝ E]
  [ContinuousSMul ℝ E] {Tα Tβ : Set E}

/-- Value. Between two convex subsets of a real topological vector space any two Whitney disks
with the same ends are in one class: the segments joining their values form a homotopy through
Whitney disks. -/
theorem subsingleton_whitneyClass_of_convex (hα : Convex ℝ Tα) (hβ : Convex ℝ Tβ) (x y : E) :
    Subsingleton (WhitneyClass Tα Tβ x y) := by
  refine ⟨fun φ ψ => ?_⟩
  obtain ⟨u, rfl⟩ := Quot.exists_rep φ
  obtain ⟨v, rfl⟩ := Quot.exists_rep ψ
  refine Quot.sound ⟨{ toHomotopy := ContinuousMap.Homotopy.affine u.1 v.1, prop' := fun t => ?_ }⟩
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hr => ?_, fun z hz hr => ?_⟩
  · change AffineMap.lineMap (u.1 z) (v.1 z) (t : ℝ) = x
    rw [u.2.1 z hz, v.2.1 z hz, AffineMap.lineMap_same_apply]
  · change AffineMap.lineMap (u.1 z) (v.1 z) (t : ℝ) = y
    rw [u.2.2.1 z hz, v.2.2.1 z hz, AffineMap.lineMap_same_apply]
  · exact hα.lineMap_mem (u.2.2.2.1 z hz hr) (v.2.2.2.1 z hz hr) t.2
  · exact hβ.lineMap_mem (u.2.2.2.2 z hz hr) (v.2.2.2.2 z hz hr) t.2

/-- Value. Between two convex subsets of a real topological vector space there is a class of
Whitney disks from any point of both subsets to any other: the disc may run along the segment
that joins them. -/
theorem nonempty_whitneyClass_of_convex (hα : Convex ℝ Tα) (hβ : Convex ℝ Tβ) {x y : E}
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) : Nonempty (WhitneyClass Tα Tβ x y) := by
  have hb : ∀ z : closedBall (0 : ℂ) 1,
      0 ≤ 1 - (1 + (z : ℂ).im) / 2 ∧ 0 ≤ (1 + (z : ℂ).im) / 2 := by
    intro z
    have h1 := abs_le.1 ((Complex.abs_im_le_norm (z : ℂ)).trans (mem_closedBall_zero_iff.1 z.2))
    constructor <;> linarith [h1.1, h1.2]
  refine nonempty_whitneyClass_iff.2
    ⟨⟨fun z => (1 - (1 + (z : ℂ).im) / 2) • x + ((1 + (z : ℂ).im) / 2) • y, by fun_prop⟩,
      fun z hz => ?_, fun z hz => ?_, fun z _ _ => ?_, fun z _ _ => ?_⟩
  · change (1 - (1 + (z : ℂ).im) / 2) • x + ((1 + (z : ℂ).im) / 2) • y = x
    rw [hz]
    simp
  · change (1 - (1 + (z : ℂ).im) / 2) • x + ((1 + (z : ℂ).im) / 2) • y = y
    rw [hz]
    simp
  · exact hα hx.1 hy.1 (hb z).1 (hb z).2 (by ring)
  · exact hβ hx.2 hy.2 (hb z).1 (hb z).2 (by ring)

end Convex

section Bigons

/-- Value. The two bigons between the unit circle and the imaginary axis are different classes
of Whitney disks from `-i` to `i`: a homotopy through Whitney disks would deform the right half
of the circle into the left half inside the circle, with fixed ends. -/
theorem whitneyClass_rightBigon_ne_leftBigon :
    (Quot.mk _ ⟨rightBigon, isWhitneyDisk_rightBigon⟩ :
      WhitneyClass (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} (-I) I) ≠
      Quot.mk _ ⟨leftBigon, isWhitneyDisk_leftBigon⟩ := by
  intro h
  obtain ⟨F⟩ := (whitneyClass_mk_eq_mk_iff _ _).1 h
  refine not_exists_homotopy_rightArc_leftArc ⟨⟨fun p => F (p.1, rightArc p.2), ?_⟩,
    fun p => ?_, fun t => ?_, fun t => ?_, fun s => ?_, fun s => ?_⟩
  · exact F.continuous.comp (continuous_fst.prodMk (continuous_rightArc.comp continuous_snd))
  · exact mem_sphere_zero_iff_norm.1
      ((F.prop p.1).2.2.1 _ (norm_rightArc p.2) (re_rightArc_nonneg p.2))
  · exact (F.prop t).1 _ coe_rightArc_zero
  · exact (F.prop t).2.1 _ coe_rightArc_one
  · change F (0, rightArc s) = _
    rw [F.apply_zero]
    exact rightBigon_of_re_nonneg (re_rightArc_nonneg s)
  · change F (1, rightArc s) = _
    rw [F.apply_one]
    change leftBigon (rightArc s) = _
    rw [leftBigon_apply, rightBigon_of_re_nonneg (re_rightArc_nonneg s), neg_conj_rightArc]

/-- Value. Between the unit circle and the imaginary axis the Whitney disks from `-i` to `i` do
not form a single class. -/
theorem not_subsingleton_whitneyClass_sphere_axis :
    ¬ Subsingleton (WhitneyClass (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} (-I) I) :=
  fun h => whitneyClass_rightBigon_ne_leftBigon (h.elim _ _)

/-- Value. The same holds with the two curves exchanged, for the bigons turned by the half turn of
the disc: the boundary condition on the left half of the circle separates classes too. -/
theorem not_subsingleton_whitneyClass_axis_sphere :
    ¬ Subsingleton (WhitneyClass {z : ℂ | z.re = 0} (sphere (0 : ℂ) 1) I (-I)) := by
  intro h
  obtain ⟨F⟩ := (whitneyClass_mk_eq_mk_iff _ _).1
    (h.elim (Quot.mk _ ⟨_, isWhitneyDisk_rightBigon.comp_negDisk⟩)
      (Quot.mk _ ⟨_, isWhitneyDisk_leftBigon.comp_negDisk⟩))
  have hneg (z : closedBall (0 : ℂ) 1) : negDisk (negDisk z) = z := Subtype.ext (neg_neg _)
  exact whitneyClass_rightBigon_ne_leftBigon (Quot.sound ⟨
    { toFun := fun p => F (p.1, negDisk p.2)
      continuous_toFun := F.continuous.comp
        (continuous_fst.prodMk (negDisk.continuous.comp continuous_snd))
      map_zero_left := fun z => (F.apply_zero _).trans (congrArg rightBigon (hneg z))
      map_one_left := fun z => (F.apply_one _).trans (congrArg leftBigon (hneg z))
      prop' := fun t => (F.prop t).comp_negDisk }⟩)

/-- Value. When the unit circle is replaced by the whole plane, the two bigons are in one
class: the boundary condition on the right half of the circle is what separates them. -/
theorem whitneyClass_rightBigon_eq_leftBigon_univ :
    (Quot.mk _ ⟨rightBigon, isWhitneyDisk_rightBigon.mono (subset_univ _) subset_rfl⟩ :
      WhitneyClass (univ : Set ℂ) {z : ℂ | z.re = 0} (-I) I) =
      Quot.mk _ ⟨leftBigon, isWhitneyDisk_leftBigon.mono (subset_univ _) subset_rfl⟩ := by
  have hc : Convex ℝ {z : ℂ | z.re = 0} := by
    intro a ha b hb s t _ _ _
    have ha' : a.re = 0 := ha
    have hb' : b.re = 0 := hb
    change (s • a + t • b).re = 0
    simp [ha', hb']
  exact (subsingleton_whitneyClass_of_convex convex_univ hc _ _).elim _ _

/-- Example. The map `z ↦ exp (i π (1 + Im z))` of the disc to the circle is a Whitney disk from
`1` to `1`, both subsets being the whole circle. -/
theorem isWhitneyDisk_wind : IsWhitneyDisk (univ : Set Circle) univ 1 1 wind :=
  ⟨fun _ hz => wind_of_eq_neg_I hz, fun _ hz => wind_of_eq_I hz, fun _ _ _ => mem_univ _,
    fun _ _ _ => mem_univ _⟩

/-- Value. In the circle, both subsets being the whole circle, the constant disc at `1` and the
winding disc are different classes: the two ends stay fixed in a homotopy through Whitney disks,
and the winding disc sends the right half of the unit circle to a loop that is not
contractible. -/
theorem whitneyClass_const_ne_wind :
    (Quot.mk _ ⟨ContinuousMap.const (closedBall (0 : ℂ) 1) 1,
        isWhitneyDisk_const (mem_univ _) (mem_univ _)⟩ :
      WhitneyClass (univ : Set Circle) univ 1 1) ≠ Quot.mk _ ⟨wind, isWhitneyDisk_wind⟩ := by
  intro h
  obtain ⟨F⟩ := (whitneyClass_mk_eq_mk_iff _ _).1 h
  refine not_exists_homotopy_const_wind ⟨⟨fun p => F (p.1, rightArc p.2), ?_⟩,
    fun t => ?_, fun t => ?_, fun s => ?_, fun s => ?_⟩
  · exact F.continuous.comp (continuous_fst.prodMk (continuous_rightArc.comp continuous_snd))
  · exact (F.prop t).1 _ coe_rightArc_zero
  · exact (F.prop t).2.1 _ coe_rightArc_one
  · change F (0, rightArc s) = _
    rw [F.apply_zero]
    rfl
  · change F (1, rightArc s) = _
    rw [F.apply_one]

/-- Value. In the circle, both subsets being the whole circle, the Whitney disks from `1` to `1`
do not form a single class. -/
theorem not_subsingleton_whitneyClass_circle :
    ¬ Subsingleton (WhitneyClass (univ : Set Circle) univ 1 1) :=
  fun h => whitneyClass_const_ne_wind (h.elim _ _)

end Bigons

section Splicing

open WhitneyPath

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y z w : X}
  {hx : x ∈ Tα ∩ Tβ} {hy : y ∈ Tα ∩ Tβ} {hz : z ∈ Tα ∩ Tβ} {hw : w ∈ Tα ∩ Tβ}

/-- The splicing of a class from `x` to `y` with one from `y` to `z`. -/
noncomputable def spliceClass (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (φ : WhitneyClass Tα Tβ x y) (ψ : WhitneyClass Tα Tβ y z) : WhitneyClass Tα Tβ x z :=
  (classEquiv hx hz).symm ((classEquiv hx hy φ).trans (classEquiv hy hz ψ))

/-- Property. The spliced class is that of the disk which is the first disk below the real
diameter and the second disk above it, and which sends the diameter to `y`. -/
theorem spliceClass_mk (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z v}) :
    spliceClass hx hy hz (Quot.mk _ u) (Quot.mk _ v) = Quot.mk _ (splice u v hx hy hz) ∧
      (∀ t s t' : unitInterval, (t' : ℝ) = 2 * (t : ℝ) →
        (splice u v hx hy hz).1 (strip (t, s)) = u.1 (strip (t', s))) ∧
      (∀ t s t' : unitInterval, (t' : ℝ) = 2 * (t : ℝ) - 1 →
        (splice u v hx hy hz).1 (strip (t, s)) = v.1 (strip (t', s))) ∧
      ∀ p : closedBall (0 : ℂ) 1, (p : ℂ).im = 0 → (splice u v hx hy hz).1 p = y := by
  refine ⟨?_, splice_lower u v, splice_upper u v, fun p hp => ?_⟩
  · exact ((classEquiv hx hz).symm_apply_eq).2 (classEquiv_splice u v).symm
  · obtain ⟨⟨t, s⟩, rfl⟩ := surjective_strip p
    rw [coe_strip] at hp
    simp only at hp
    have ht : (t : ℝ) = 1 / 2 := by
      have h1 := Real.injOn_sin (angle_mem t)
        (show (0 : ℝ) ∈ Icc (-(π / 2)) (π / 2) by constructor <;> linarith [Real.pi_pos])
        (by rw [hp, Real.sin_zero])
      have := (mul_eq_zero.1 h1).resolve_left Real.pi_pos.ne'
      linarith
    rw [splice_lower u v t s 1 (by rw [ht]; norm_num)]
    exact u.2.2.1 _ (coe_strip_one s)

/-- Property. Splicing is associative. -/
theorem spliceClass_assoc (φ : WhitneyClass Tα Tβ x y) (ψ : WhitneyClass Tα Tβ y z)
    (χ : WhitneyClass Tα Tβ z w) :
    spliceClass hx hz hw (spliceClass hx hy hz φ ψ) χ =
      spliceClass hx hy hw φ (spliceClass hy hz hw ψ χ) := by
  simp only [spliceClass, Equiv.apply_symm_apply, Path.Homotopic.Quotient.trans_assoc]

/-- The constant disk at a point of both subsets, as a class. -/
noncomputable def constClass (hx : x ∈ Tα ∩ Tβ) : WhitneyClass Tα Tβ x x :=
  Quot.mk _ ⟨ContinuousMap.const (closedBall (0 : ℂ) 1) x, isWhitneyDisk_const hx.1 hx.2⟩

/-- The mirror image in the real axis, on classes. -/
noncomputable def mirrorClass : WhitneyClass Tα Tβ x y → WhitneyClass Tα Tβ y x :=
  Quot.map (fun u => ⟨u.1.comp conjDisk, u.2.comp_conjDisk⟩) fun u v h => by
    obtain ⟨F⟩ := h
    exact ⟨{ toFun := fun p => F (p.1, conjDisk p.2)
             continuous_toFun := F.continuous.comp
               (continuous_fst.prodMk (conjDisk.continuous.comp continuous_snd))
             map_zero_left := fun p => F.apply_zero _
             map_one_left := fun p => F.apply_one _
             prop' := fun r => (F.prop r).comp_conjDisk }⟩

/-- The class of the constant disk is the constant path of arcs. -/
theorem classEquiv_constClass :
    classEquiv hx hx (constClass hx) = Path.Homotopic.Quotient.refl _ :=
  congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)))

/-- The mirror image is the reversed path of arcs. -/
theorem classEquiv_mirrorClass (φ : WhitneyClass Tα Tβ x y) :
    classEquiv hy hx (mirrorClass φ) = (classEquiv hx hy φ).symm := by
  obtain ⟨u, rfl⟩ := Quot.exists_rep φ
  refine congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun t => Subtype.ext (ContinuousMap.ext fun s => ?_)))
  change u.1 (conjDisk (strip (t, s))) = u.1 (strip (unitInterval.symm t, s))
  congr 1
  apply Subtype.ext
  rw [coe_conjDisk, coe_strip, coe_strip]
  have e : π * ((unitInterval.symm t : ℝ) - 1 / 2) = -(π * ((t : ℝ) - 1 / 2)) := by
    rw [unitInterval.coe_symm_eq]
    ring
  apply Complex.ext
  · simp only [conj_re, e, Real.cos_neg]
  · simp only [conj_im, e, Real.sin_neg]

/-- Property. The constant disks are units for splicing, and the mirror image in the real axis is
inverse to a class on both sides. In particular the classes from `x` to `x` form a group. -/
theorem spliceClass_units_inverses (φ : WhitneyClass Tα Tβ x y) :
    spliceClass hx hx hy (constClass hx) φ = φ ∧ spliceClass hx hy hy φ (constClass hy) = φ ∧
      spliceClass hx hy hx φ (mirrorClass φ) = constClass hx ∧
      spliceClass hy hx hy (mirrorClass φ) φ = constClass hy := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [spliceClass, classEquiv_constClass, classEquiv_mirrorClass (hx := hx) (hy := hy),
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.symm_trans,
      Equiv.symm_apply_eq]

/-- The two corners of the bigons lie on the circle and on the axis. -/
theorem neg_I_mem_sphere_axis : -I ∈ sphere (0 : ℂ) 1 ∩ {z : ℂ | z.re = 0} :=
  isWhitneyDisk_rightBigon.mem_inter.1

/-- The second corner. -/
theorem I_mem_sphere_axis : I ∈ sphere (0 : ℂ) 1 ∩ {z : ℂ | z.re = 0} :=
  isWhitneyDisk_rightBigon.mem_inter.2

/-- Value. Between the unit circle and the imaginary axis the right bigon spliced with the
mirror image of the left bigon is not the constant class: `π₂(-i, -i)` is a non-trivial group. -/
theorem spliceClass_bigons_ne_const :
    spliceClass neg_I_mem_sphere_axis I_mem_sphere_axis neg_I_mem_sphere_axis
      (Quot.mk _ ⟨rightBigon, isWhitneyDisk_rightBigon⟩)
      (mirrorClass (Quot.mk _ ⟨leftBigon, isWhitneyDisk_leftBigon⟩)) ≠
      constClass neg_I_mem_sphere_axis := by
  have key : ∀ R L : WhitneyClass (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} (-I) I,
      spliceClass neg_I_mem_sphere_axis I_mem_sphere_axis neg_I_mem_sphere_axis R (mirrorClass L) =
        constClass neg_I_mem_sphere_axis → R = L := by
    intro R L h
    have a := neg_I_mem_sphere_axis
    have b := I_mem_sphere_axis
    have h2 : spliceClass a a b (spliceClass a b a R (mirrorClass L)) L = R := by
      rw [spliceClass_assoc (hy := b), (spliceClass_units_inverses (hx := a) (hy := b) L).2.2.2]
      exact (spliceClass_units_inverses (hx := a) (hy := b) R).2.1
    rw [h, (spliceClass_units_inverses (hx := a) (hy := b) L).1] at h2
    exact h2.symm
  exact fun h => whitneyClass_rightBigon_ne_leftBigon (key _ _ h)

end Splicing

section SymmetricProduct

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- Example (`Sym^d(Σ)`, `T_α`, `T_β`). A tuple of Whitney disks in the surface, the `k`-th from
`x k` to `y k` between `a k` and `b k`, gives a Whitney disk in the symmetric product from the
unordered tuple `x` to the unordered tuple `y` between the two tori. -/
theorem isWhitneyDisk_symmetricProduct {a b : Fin d → Set S} {x y : Fin d → S}
    {u : Fin d → C(closedBall (0 : ℂ) 1, S)}
    (h : ∀ k, IsWhitneyDisk (a k) (b k) (x k) (y k) (u k)) :
    IsWhitneyDisk (torus a) (torus b) (SymmetricProductSpace.mk x)
      (SymmetricProductSpace.mk y) (SymmetricProductSpace.mk.comp (ContinuousMap.pi u)) :=
  ⟨fun z hz => congrArg SymmetricProductSpace.mk (funext fun k => (h k).1 z hz),
    fun z hz => congrArg SymmetricProductSpace.mk (funext fun k => (h k).2.1 z hz),
    fun z hn hr => mem_image_of_mem _ fun k => (h k).2.2.1 z hn hr,
    fun z hn hr => mem_image_of_mem _ fun k => (h k).2.2.2 z hn hr⟩

/-- The weight that is `1` for real part at most `2` and `0` from real part `3` on. -/
noncomputable def cutoff (z : ℂ) : ℝ := max 0 (min 1 (3 - z.re))

/-- The point itself near the unit circle, `1` far to the right of it. -/
noncomputable def nearCircle (z : ℂ) : ℂ := cutoff z * z + (1 - cutoff z)

theorem continuous_nearCircle : Continuous nearCircle := by
  unfold nearCircle cutoff
  fun_prop

theorem nearCircle_of_re_le_two {z : ℂ} (h : z.re ≤ 2) : nearCircle z = z := by
  have : cutoff z = 1 := by
    rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]
  simp [nearCircle, this]

theorem nearCircle_of_three_le_re {z : ℂ} (h : 3 ≤ z.re) : nearCircle z = 1 := by
  have : cutoff z = 0 := by
    rw [cutoff, min_eq_right (by linarith), max_eq_left (by linarith)]
  simp [nearCircle, this]

/-- A continuous function on the square of the plane that gives the point on the unit circle of
an unordered pair with the other point far to the right. -/
theorem exists_circleCoordinate :
    ∃ f : C(SymmetricProductSpace ℂ 2, ℂ),
      ∀ p, f (SymmetricProductSpace.mk p) = nearCircle (p 0) * nearCircle (p 1) := by
  refine ⟨⟨fun s => (Multiset.map nearCircle (Subtype.val (show Sym ℂ 2 from s))).prod,
    continuous_coinduced_dom.2 ?_⟩, fun p => ?_⟩
  · refine ((continuous_nearCircle.comp (continuous_apply 0)).mul
      (continuous_nearCircle.comp (continuous_apply 1))).congr fun p => ?_
    change _ = (Multiset.map nearCircle (Subtype.val (Sym.ofVector (List.Vector.ofFn p)))).prod
    simp [Sym.ofVector, List.Vector.ofFn, List.Vector.cons, List.Vector.nil]
  · change (Multiset.map nearCircle (Subtype.val (Sym.ofVector (List.Vector.ofFn p)))).prod = _
    simp [Sym.ofVector, List.Vector.ofFn, List.Vector.cons, List.Vector.nil]

/-- Value (`Sym²` of the plane, two curves in each family). With the unit circle and the circle of
radius `1` about `5` in one family, the axis and the line `Re z = 5` in the other, the two bigons
of the first pair, each next to the crossing `5 + i` of the second pair, are different classes of
Whitney disks between the tori. -/
theorem whitneyClass_symmetricSquare_not_subsingleton :
    ¬ Subsingleton (WhitneyClass (torus ![sphere (0 : ℂ) 1, sphere (5 : ℂ) 1])
      (torus ![{z : ℂ | z.re = 0}, {z : ℂ | z.re = 5}])
      (SymmetricProductSpace.mk ![-I, 5 + I]) (SymmetricProductSpace.mk ![I, 5 + I])) := by
  intro hsub
  have hc : (5 + I : ℂ) ∈ sphere (5 : ℂ) 1 ∧ (5 + I : ℂ) ∈ {z : ℂ | z.re = 5} := by
    refine ⟨?_, by simp⟩
    rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_I]
  have disk : ∀ u : C(closedBall (0 : ℂ) 1, ℂ),
      IsWhitneyDisk (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} (-I) I u →
      IsWhitneyDisk (torus ![sphere (0 : ℂ) 1, sphere (5 : ℂ) 1])
        (torus ![{z : ℂ | z.re = 0}, {z : ℂ | z.re = 5}])
        (SymmetricProductSpace.mk ![-I, 5 + I]) (SymmetricProductSpace.mk ![I, 5 + I])
        (SymmetricProductSpace.mk.comp
          (ContinuousMap.pi ![u, ContinuousMap.const (closedBall (0 : ℂ) 1) (5 + I)])) := by
    refine fun u hu => isWhitneyDisk_symmetricProduct fun k => ?_
    fin_cases k
    · simpa using hu
    · simpa using isWhitneyDisk_const hc.1 hc.2
  obtain ⟨F⟩ := (whitneyClass_mk_eq_mk_iff _ _).1
    (hsub.elim (Quot.mk _ ⟨_, disk _ isWhitneyDisk_rightBigon⟩)
      (Quot.mk _ ⟨_, disk _ isWhitneyDisk_leftBigon⟩))
  obtain ⟨f, hf⟩ := exists_circleCoordinate
  have h1 : nearCircle (5 + I) = 1 := nearCircle_of_three_le_re (by simp; norm_num)
  have hnear : ∀ z : ℂ, ‖z‖ = 1 → nearCircle z = z := fun z hz =>
    nearCircle_of_re_le_two ((Complex.re_le_norm z).trans (by rw [hz]; norm_num))
  refine not_exists_homotopy_rightArc_leftArc
    ⟨⟨fun p => f (F (p.1, rightArc p.2)), f.continuous.comp (F.continuous.comp
      (continuous_fst.prodMk (continuous_rightArc.comp continuous_snd)))⟩,
      fun p => ?_, fun t => ?_, fun t => ?_, fun s => ?_, fun s => ?_⟩
  · obtain ⟨q, hq, he⟩ := (F.prop p.1).2.2.1 _ (norm_rightArc p.2) (re_rightArc_nonneg p.2)
    have hq0 : ‖q 0‖ = 1 := by simpa using hq 0
    have hq1 : ‖q 1 - 5‖ = 1 := by simpa [dist_eq_norm] using hq 1
    have hre := (abs_le.1 ((Complex.abs_re_le_norm (q 1 - 5)).trans hq1.le)).1
    rw [sub_re] at hre
    change ‖f (F (p.1, rightArc p.2))‖ = 1
    have he' : F (p.1, rightArc p.2) = SymmetricProductSpace.mk q := he.symm
    rw [he', hf, hnear _ hq0,
      nearCircle_of_three_le_re (z := q 1) (by norm_num at hre ⊢; linarith), mul_one, hq0]
  · change f (F (t, rightArc 0)) = _
    rw [show F (t, rightArc 0) = SymmetricProductSpace.mk ![-I, 5 + I] from
      (F.prop t).1 _ coe_rightArc_zero, hf]
    simp [h1, hnear]
  · change f (F (t, rightArc 1)) = _
    rw [show F (t, rightArc 1) = SymmetricProductSpace.mk ![I, 5 + I] from
      (F.prop t).2.1 _ coe_rightArc_one, hf]
    simp [h1, hnear]
  · change f (F (0, rightArc s)) = _
    rw [F.apply_zero]
    refine (hf _).trans ?_
    change nearCircle (rightBigon (rightArc s)) * nearCircle (5 + I) = _
    rw [h1, mul_one, rightBigon_of_re_nonneg (re_rightArc_nonneg s),
      hnear _ (norm_rightArc s)]
  · change f (F (1, rightArc s)) = _
    rw [F.apply_one]
    refine (hf _).trans ?_
    change nearCircle (leftBigon (rightArc s)) * nearCircle (5 + I) = _
    rw [h1, mul_one, leftBigon_apply, rightBigon_of_re_nonneg (re_rightArc_nonneg s),
      neg_conj_rightArc, hnear _ (norm_leftArc s)]

end SymmetricProduct

section Multiplicity

open WhitneyPath

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {x y z : SymmetricProductSpace S d} {p s : S}

/-- Property (`n_p`). A class between the two tori of the symmetric product of a Riemann surface
has exactly one intersection number with the tuples through a point `p` off the curves. -/
theorem existsUnique_whitneyClass_multiplicity (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    (φ : WhitneyClass (torus a) (torus b) x y) :
    ∃! n, HasClassMultiplicity SymmetricProductSpace.mk a b p φ n :=
  FloerAnalysis.CLS.existsUnique_hasClassMultiplicity hpa hpb φ

/-- Property (`n_p` is additive). The number of a spliced class is the sum of the two numbers, the
constant class has number zero and the mirror image has the opposite number. -/
theorem whitneyClass_multiplicity_splice (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b) (hz : z ∈ torus a ∩ torus b)
    {φ : WhitneyClass (torus a) (torus b) x y} {ψ : WhitneyClass (torus a) (torus b) y z}
    {n m : ℤ} (hn : HasClassMultiplicity SymmetricProductSpace.mk a b p φ n)
    (hm : HasClassMultiplicity SymmetricProductSpace.mk a b p ψ m) :
    HasClassMultiplicity SymmetricProductSpace.mk a b p (spliceClass hx hy hz φ ψ) (n + m) ∧
      HasClassMultiplicity SymmetricProductSpace.mk a b p (constClass hx) 0 ∧
      HasClassMultiplicity SymmetricProductSpace.mk a b p (mirrorClass φ) (-n) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, hk, -⟩ := existsUnique_whitneyClass_multiplicity hpa hpb (spliceClass hx hy hz φ ψ)
    have := FloerAnalysis.hasClassMultiplicity_trans SymmetricProductSpace.isQuotientMap_mk
      SymmetricProductSpace.mk_eq_mk_iff hpa hpb hx hy hz (Equiv.apply_symm_apply _ _) hn hm hk
    exact this ▸ hk
  · exact FloerAnalysis.hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff hpa hx
      classEquiv_constClass
  · obtain ⟨k, hk, -⟩ := existsUnique_whitneyClass_multiplicity hpa hpb (mirrorClass φ)
    have := FloerAnalysis.hasClassMultiplicity_symm SymmetricProductSpace.isQuotientMap_mk
      SymmetricProductSpace.mk_eq_mk_iff hpa hpb hx hy (classEquiv_mirrorClass φ) hn hk
    exact this ▸ hk

/-- Property (the domain `𝒟(φ)`). When the curves are closed, the number `n_p` of a class is the
same for all points `p` of a component of the surface minus the curves: the class gives an integral
combination of these components. -/
theorem whitneyClass_multiplicity_component (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    (hp : p ∉ ⋃ k, a k ∪ b k) (hs : s ∈ connectedComponentIn (⋃ k, a k ∪ b k)ᶜ p)
    (φ : WhitneyClass (torus a) (torus b) x y) (n : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk a b p φ n ↔
      HasClassMultiplicity SymmetricProductSpace.mk a b s φ n := by
  have hs' : s ∉ ⋃ k, a k ∪ b k := connectedComponentIn_subset _ _ hs
  refine ⟨FloerAnalysis.CLS.hasClassMultiplicity_of_mem_connectedComponentIn ha hb hp hs,
    FloerAnalysis.CLS.hasClassMultiplicity_of_mem_connectedComponentIn ha hb hs' ?_⟩
  rw [← connectedComponentIn_eq hs]
  exact mem_connectedComponentIn hp

section Sphere

open FloerAnalysis.GreatCircles SphereMaslov Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- Value (`n_p` of a bigon on the Riemann sphere). The upper half of the unit disc, as a Whitney
disk from `-1` to `1` between the real circle and the unit circle, has the number one at its
interior points and the number zero at all other points off the two circles. -/
theorem whitneyClass_multiplicity_sphereBigon {v : ℂ} (hr : v.im ≠ 0) (hn : ‖v‖ ≠ 1) (n : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk realCircle unitCircle (v : OnePoint ℂ)
      bigonClassOne n ↔ n = if 0 < v.im ∧ ‖v‖ < 1 then 1 else 0 := by
  rw [hasClassMultiplicity_bigonOne_iff (coe_mem_offCircles.2 ⟨hr, hn⟩), bigonWeight]
  have h : (v : OnePoint ℂ) ∈ sphereRegion 0 ↔ 0 < v.im ∧ ‖v‖ < 1 := by
    have h0 : 0 < (regionPoint 0).im ∧ ‖regionPoint 0‖ < 1 := by
      constructor <;> norm_num [regionPoint]
    simp only [sphereRegion, mem_image, OnePoint.coe_eq_coe, exists_eq_right, regionSet,
      mem_ofPred_eq, SameRegion, h0.1, h0.2, true_iff]
    tauto
  by_cases hv : 0 < v.im ∧ ‖v‖ < 1
  · rw [indicator_of_mem (h.2 hv), if_pos hv, Pi.one_apply]
  · rw [indicator_of_notMem (mt h.1 hv), if_neg hv]

end Sphere

end Multiplicity

end HeegaardFloer
