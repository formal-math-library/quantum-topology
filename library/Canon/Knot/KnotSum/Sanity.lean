/-
Tests for the connected sum of two knots as an isotopy class.
-/
import Canon.Knot.KnotSum
import Canon.Knot.FigureEight
import Canon.Knot.Seifert
import Canon.Knot.Standard
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.Knot.OpenBookSeifert
import Canon.Lemmas.Knot.SphereConnectedSum
import Canon.Lemmas.Knot.TrefoilFibration
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Tests for `Knot.knotSum`

Throughout, `unknot.toSphere`, `leftTrefoil.toSphere`, `rightTrefoil.toSphere` and
`figureEight.toSphere` are the unknot, the two trefoils and the figure-eight knot of the
3-sphere.

* The knot sum is an isotopy class: it is not empty, two of its members are isotopic, and it
  contains every knot isotopic to one of its members (`knotSum_eq_of_mem`).  It only depends on
  the isotopy classes of the two summands.
* The construction: if a knot of `ℝ³` is cut by the plane `x = 0` in two points, and its left
  and its right part, closed by the two halves of a circle, are the knots `k₁` and `k₂`, then its
  image in the 3-sphere lies in the knot sum of the images of `k₁` and `k₂`
  (`toSphere_mem_knotSum_of_isSumPosition`); up to isotopy every member of a knot sum arises in
  this way (`mem_knotSum_iff_exists_isSumPosition`).
* Laws: the knot sum is commutative and associative, and the unknot is a unit: the sum of a knot
  and the unknot is the isotopy class of the knot.
* Examples: the trefoil lies in the sum of the trefoil and the unknot, in either order; it does
  not lie in the sum of two unknots; no member of the sum of the two trefoils (the square knot)
  is trivial; the unknot lies in no sum with a trefoil summand, so the trefoil has no inverse.
* The genus is additive: a member of the sum of `K₁` and `K₂` has genus `g(K₁) + g(K₂)`; the
  square knot and the granny knot have genus two.
-/

namespace Knot

namespace KnotSumSanity

open scoped Manifold
open Metric

variable {K₁ K₂ K₃ K K' K₁' K₂' A : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-! ### The knot sum is an isotopy class -/

/-- A knot lies in the knot sum of `K₁` and `K₂` exactly when it is a connected sum of `K₁` and
`K₂` in the sense of `Knot.IsSphereConnectedSum`. -/
theorem mem_knotSum : K ∈ knotSum K₁ K₂ ↔ IsSphereConnectedSum K₁ K₂ K := by
  constructor
  · rintro ⟨k₁, k₂, k, i₁, i₂, i, hs⟩
    exact ((IsConnectedSum.of_isSumPosition hs).toSphere).congr i₁.symm i₂.symm i.symm
  · rintro ⟨a₁, a₂, a, i₁, i₂, i, k₁, k₂, k, j₁, j₂, j, hs⟩
    exact ⟨k₁, k₂, k, i₁.trans (Link.isotopic_toSphere_iff.2 j₁.symm),
      i₂.trans (Link.isotopic_toSphere_iff.2 j₂.symm),
      i.trans (Link.isotopic_toSphere_iff.2 j.symm), hs⟩

/-- Any two knots of the 3-sphere have a connected sum: the knot sum is not empty. -/
theorem knotSum_nonempty (K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (knotSum K₁ K₂).Nonempty :=
  (exists_isSphereConnectedSum K₁ K₂).imp fun _ => mem_knotSum.2

/-- The connected sum is unique up to isotopy: two members of a knot sum are isotopic. -/
theorem isotopic_of_mem_knotSum (h : K ∈ knotSum K₁ K₂) (h' : K' ∈ knotSum K₁ K₂) :
    K.IsotopicB K' :=
  IsSphereConnectedSum.isotopic (mem_knotSum.1 h) (mem_knotSum.1 h')

/-- **The knot sum is an isotopy class**: it consists of the knots isotopic to any one of its
members. -/
theorem knotSum_eq_of_mem (h : K ∈ knotSum K₁ K₂) : knotSum K₁ K₂ = {K' | K.IsotopicB K'} :=
  Set.ext fun _ => mem_knotSum.trans (IsSphereConnectedSum.iff_isotopic (mem_knotSum.1 h))

/-- The knot sum only depends on the isotopy classes of the two summands. -/
theorem knotSum_congr (h₁ : K₁.IsotopicB K₁') (h₂ : K₂.IsotopicB K₂') :
    knotSum K₁ K₂ = knotSum K₁' K₂' :=
  Set.ext fun K =>
    ⟨fun h => mem_knotSum.2
      (IsSphereConnectedSum.congr (mem_knotSum.1 h) h₁ h₂ (Link.IsotopicB.refl K)),
    fun h => mem_knotSum.2
      (IsSphereConnectedSum.congr (mem_knotSum.1 h) h₁.symm h₂.symm (Link.IsotopicB.refl K))⟩

/-! ### The construction -/

/-- **The construction.**  Let the knots `k₁`, `k₂`, `k` of `ℝ³` be in sum position: `k₁`
contains the right half of the unit circle of the plane `z = 0` and is otherwise on the left of
the plane `x = 0`, `k₂` contains the left half of that circle and is otherwise on the right of
the plane, and `k` is made of the left part of `k₁` and the right part of `k₂`, which are joined
at the points `(0, ±1, 0)`.  So an unknotted arc, half of the circle, is cut out of each of `k₁`
and `k₂`, and the remaining arcs are joined, with their directions, to the knot `k`.  Then the
image of `k` in the 3-sphere lies in the knot sum of the images of `k₁` and `k₂`. -/
theorem toSphere_mem_knotSum_of_isSumPosition
    {k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) : k.toSphere ∈ knotSum k₁.toSphere k₂.toSphere :=
  ⟨k₁, k₂, k, Link.IsotopicB.refl _, Link.IsotopicB.refl _, Link.IsotopicB.refl _, h⟩

/-- Up to isotopy every member of a knot sum arises by this construction: a knot `K` lies in the
knot sum of `K₁` and `K₂` exactly when the three knots are isotopic, in the 3-sphere, to the
images of three knots of `ℝ³` in sum position. -/
theorem mem_knotSum_iff_exists_isSumPosition :
    K ∈ knotSum K₁ K₂ ↔ ∃ k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      K₁.IsotopicB k₁.toSphere ∧ K₂.IsotopicB k₂.toSphere ∧ K.IsotopicB k.toSphere ∧
        IsSumPosition (k₁ 0) (k₂ 0) (k 0) :=
  Iff.rfl

/-! ### Laws -/

/-- The knot sum is commutative. -/
theorem knotSum_comm (K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    knotSum K₁ K₂ = knotSum K₂ K₁ :=
  Set.ext fun _ => ⟨fun h => mem_knotSum.2 (mem_knotSum.1 h).comm,
    fun h => mem_knotSum.2 (mem_knotSum.1 h).comm⟩

/-- The unknot is a right unit: the knot sum of a knot `K` and the unknot is the isotopy class of
`K`. -/
theorem knotSum_unknot_right (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    knotSum K unknot.toSphere = {K' | K.IsotopicB K'} :=
  knotSum_eq_of_mem (mem_knotSum.2 (isSphereConnectedSum_unknot_right K))

/-- The unknot is a left unit: the knot sum of the unknot and a knot `K` is the isotopy class of
`K`. -/
theorem knotSum_unknot_left (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    knotSum unknot.toSphere K = {K' | K.IsotopicB K'} :=
  knotSum_eq_of_mem (mem_knotSum.2 (isSphereConnectedSum_unknot_left K))

/-- The knot sum is associative: a sum of a sum of `K₁` and `K₂` with `K₃` is a sum of `K₁` with
a sum of `K₂` and `K₃`. -/
theorem knotSum_assoc (h₁ : A ∈ knotSum K₁ K₂) (h₂ : K ∈ knotSum A K₃) :
    ∃ B ∈ knotSum K₂ K₃, K ∈ knotSum K₁ B := by
  obtain ⟨B, hB, hK⟩ := IsSphereConnectedSum.assoc (mem_knotSum.1 h₁) (mem_knotSum.1 h₂)
  exact ⟨B, mem_knotSum.2 hB, mem_knotSum.2 hK⟩

/-! ### Examples -/

/-- Example: the trefoil lies in the knot sum of the trefoil and the unknot. -/
theorem leftTrefoil_mem_knotSum_leftTrefoil_unknot :
    leftTrefoil.toSphere ∈ knotSum leftTrefoil.toSphere unknot.toSphere :=
  mem_knotSum.2 (isSphereConnectedSum_unknot_right _)

/-- Example: the trefoil lies in the knot sum of the unknot and the trefoil. -/
theorem leftTrefoil_mem_knotSum_unknot_leftTrefoil :
    leftTrefoil.toSphere ∈ knotSum unknot.toSphere leftTrefoil.toSphere :=
  mem_knotSum.2 (isSphereConnectedSum_unknot_left _)

/-- A knot that is not in a knot sum: the trefoil is not a connected sum of two unknots. -/
theorem leftTrefoil_notMem_knotSum_unknot_unknot :
    leftTrefoil.toSphere ∉ knotSum unknot.toSphere unknot.toSphere := fun h =>
  not_isotopic_leftTrefoil_unknot (Link.isotopic_toSphere_iff.1
    (IsSphereConnectedSum.isotopic (mem_knotSum.1 h) (isSphereConnectedSum_unknot_right _)))

/-- The trefoil has no inverse: the unknot lies in no knot sum with a trefoil summand, on either
side.  So the isotopy classes of knots do not form a group under the knot sum. -/
theorem unknot_notMem_knotSum_leftTrefoil
    (K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    unknot.toSphere ∉ knotSum leftTrefoil.toSphere K₂ ∧
      unknot.toSphere ∉ knotSum K₂ leftTrefoil.toSphere :=
  ⟨fun h => (mem_knotSum.1 h).not_isotopic_unknot_of_leftTrefoil (Link.IsotopicB.refl _),
    fun h => (mem_knotSum.1 h).comm.not_isotopic_unknot_of_leftTrefoil (Link.IsotopicB.refl _)⟩

/-- Example: the knot sum of the left and the right trefoil (the square knot) is a class of
knotted knots. -/
theorem not_isotopic_unknot_of_mem_knotSum_trefoils
    (h : K ∈ knotSum leftTrefoil.toSphere rightTrefoil.toSphere) :
    ¬ K.IsotopicB unknot.toSphere :=
  IsSphereConnectedSum.not_isotopic_unknot_of_leftTrefoil (mem_knotSum.1 h)

/-- Example: the figure-eight knot and the trefoil have a knot sum, an isotopy class of knotted
knots. -/
theorem exists_knotSum_figureEight_leftTrefoil :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      knotSum figureEight.toSphere leftTrefoil.toSphere = {K' | K.IsotopicB K'} ∧
        ¬ K.IsotopicB unknot.toSphere := by
  obtain ⟨K, hK⟩ := knotSum_nonempty figureEight.toSphere leftTrefoil.toSphere
  exact ⟨K, knotSum_eq_of_mem hK, (mem_knotSum.1 hK).comm.not_isotopic_unknot_of_leftTrefoil⟩

/-! ### The genus -/

/-- The genus is additive under the knot sum: a knot in the sum of `K₁` and `K₂` has genus
`g(K₁) + g(K₂)`. -/
theorem genus_eq_add_of_mem_knotSum (h : K ∈ knotSum K₁ K₂) : genus K = genus K₁ + genus K₂ :=
  IsSphereConnectedSum.genus_eq (mem_knotSum.1 h)

/-- Values: the knots in the sum of the left and the right trefoil (the square knot) have genus
two, and so have the knots in the sum of two left trefoils (the granny knot); the trefoils have
genus one. -/
theorem genus_eq_two_of_mem_knotSum_trefoils
    (h : K ∈ knotSum leftTrefoil.toSphere rightTrefoil.toSphere)
    (h' : K' ∈ knotSum leftTrefoil.toSphere leftTrefoil.toSphere) :
    genus K = 2 ∧ genus K' = 2 ∧ genus leftTrefoil.toSphere = 1 ∧
      genus rightTrefoil.toSphere = 1 := by
  have hR : genus rightTrefoil = 1 := by
    rw [← genus_toSphere, genus_eq_of_isotopic_sphere
      (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)),
      TrefoilFibre.genus_torusKnot_three_two]
  have hL : genus leftTrefoil = 1 := (genus_mirror leftTrefoil).symm.trans hR
  rw [genus_eq_add_of_mem_knotSum h, genus_eq_add_of_mem_knotSum h', genus_toSphere,
    genus_toSphere, hL, hR]
  exact ⟨rfl, rfl, rfl, rfl⟩

end KnotSumSanity

end Knot
