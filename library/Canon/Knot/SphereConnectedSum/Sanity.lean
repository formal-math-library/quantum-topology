/-
Tests for the connected sum of knots in the 3-sphere.
-/
import Canon.Knot.SphereConnectedSum
import Canon.Knot.FigureEight
import Canon.Knot.Seifert
import Canon.Knot.Standard
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Knot.ConnectedSumAssoc
import Canon.Lemmas.Knot.ConcordanceSum
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Knot.ConnectedSumUnique
import Canon.Lemmas.Knot.GenusSum
import Canon.Lemmas.Knot.OpenBookSeifert
import Canon.Lemmas.Knot.RasmussenInvariantSum
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Knot.SummandGroup
import Canon.Lemmas.Knot.TrefoilChiral
import Canon.Lemmas.Knot.TrefoilFibration
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Tests for `Knot.IsSphereConnectedSum`

* On the images of knots of `ℝ³` the relation is the connected sum relation of `ℝ³`
  (`isSphereConnectedSum_toSphere_iff`), and every triple of the relation is of this kind up to
  isotopy (`isSphereConnectedSum_iff_exists`).
* The relation only depends on the isotopy classes in the 3-sphere, and the two summands may be
  exchanged.
* Any two knots of the 3-sphere have a connected sum, and it is unique up to isotopy; the unknot
  is a unit on both sides: the sums of a knot and the unknot are the knots isotopic to it.
* The connected sum is associative (`isSphereConnectedSum_assoc`).
* The point at infinity may be any point of the sphere
  (`exists_isometry_pole_isSphereConnectedSum_iff`).
* Examples: the figure-eight knot and a trefoil have a connected sum, as have the two trefoils,
  which are knotted in the 3-sphere; a trefoil is a sum of itself and the unknot, and it is not
  isotopic to the unknot, so the first summand and the sum cannot be exchanged with the second
  summand in the definition; the great circle through the pole, which is not the image of a knot
  of `ℝ³`, is a sum of itself and the unknot.
* A triple that fails: the trefoil is not a connected sum of two unknots.
* The trefoil has no inverse: no sum with a trefoil summand is trivial
  (`not_isSphereConnectedSum_leftTrefoil_unknot`), so the sum of the two trefoils is knotted.
* The genus (`Knot.genus`) is additive on the sums with the unknot
  (`genus_eq_add_of_isSphereConnectedSum_unknot`); a sum of the trefoil and the unknot has genus
  one.
* The relation respects handedness and orientation: a right trefoil and an unknot do not sum to
  a left trefoil, reversing all three knots preserves the relation, and the granny knots (sums
  of two left or of two right trefoils) and the square knot are three different knots, told
  apart by Rasmussen's invariant `-4`, `4`, `0`.
* The genus is additive on all sums (`genus_add_of_isSphereConnectedSum`, from the additivity of
  the genus of knots of `ℝ³`, `Knot.genus_eq_add_of_isConnectedSum`): the sums of two trefoils
  have genus two, the summands of a knot of genus zero have genus zero, and one of the two
  summands of a trefoil has genus zero.
-/

namespace Knot

namespace SphereConnectedSumSanity

open scoped Manifold
open Metric

/-- The images in the 3-sphere of three knots of `ℝ³` are in the connected sum relation of the
3-sphere exactly when the three knots are in the connected sum relation of `ℝ³`. -/
theorem isSphereConnectedSum_toSphere_iff (k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsSphereConnectedSum k₁.toSphere k₂.toSphere k.toSphere ↔ IsConnectedSum k₁ k₂ k := by
  constructor
  · rintro ⟨a₁, a₂, a, h₁, h₂, h, hs⟩
    exact hs.congr (Link.isotopic_toSphere_iff.1 h₁).symm (Link.isotopic_toSphere_iff.1 h₂).symm
      (Link.isotopic_toSphere_iff.1 h).symm
  · intro hs
    exact ⟨k₁, k₂, k, Link.IsotopicB.refl _, Link.IsotopicB.refl _, Link.IsotopicB.refl _, hs⟩

/-- The relation only depends on the isotopy classes of the three knots in the 3-sphere. -/
theorem isSphereConnectedSum_congr
    {K₁ K₂ K K₁' K₂' K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h₁ : K₁.IsotopicB K₁') (h₂ : K₂.IsotopicB K₂') (h : K.IsotopicB K') :
    IsSphereConnectedSum K₁ K₂ K ↔ IsSphereConnectedSum K₁' K₂' K' := by
  constructor
  · rintro ⟨k₁, k₂, k, i₁, i₂, i, hs⟩
    exact ⟨k₁, k₂, k, h₁.symm.trans i₁, h₂.symm.trans i₂, h.symm.trans i, hs⟩
  · rintro ⟨k₁, k₂, k, i₁, i₂, i, hs⟩
    exact ⟨k₁, k₂, k, h₁.trans i₁, h₂.trans i₂, h.trans i, hs⟩

/-- Every triple of the relation is, up to isotopy in the 3-sphere, the image of a triple of
knots of `ℝ³` in the connected sum relation of `ℝ³`; so the relation is the one induced by the
bijection between isotopy classes of knots of `ℝ³` and of the 3-sphere. -/
theorem isSphereConnectedSum_iff_exists
    (K₁ K₂ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsSphereConnectedSum K₁ K₂ K ↔
      ∃ k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        K₁.IsotopicB k₁.toSphere ∧ K₂.IsotopicB k₂.toSphere ∧ K.IsotopicB k.toSphere ∧
          IsSphereConnectedSum k₁.toSphere k₂.toSphere k.toSphere := by
  constructor
  · rintro ⟨k₁, k₂, k, i₁, i₂, i, hs⟩
    exact ⟨k₁, k₂, k, i₁, i₂, i, (isSphereConnectedSum_toSphere_iff k₁ k₂ k).2 hs⟩
  · rintro ⟨k₁, k₂, k, i₁, i₂, i, hs⟩
    exact (isSphereConnectedSum_congr i₁ i₂ i).2 hs

/-- The connected sum is commutative: the two summands may be exchanged. -/
theorem isSphereConnectedSum_comm
    {K₁ K₂ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsSphereConnectedSum K₁ K₂ K ↔ IsSphereConnectedSum K₂ K₁ K := by
  constructor
  · rintro ⟨k₁, k₂, k, i₁, i₂, i, hs⟩
    exact ⟨k₂, k₁, k, i₂, i₁, i, hs.comm⟩
  · rintro ⟨k₁, k₂, k, i₁, i₂, i, hs⟩
    exact ⟨k₂, k₁, k, i₂, i₁, i, hs.comm⟩

/-- Any two knots of the 3-sphere have a connected sum. -/
theorem exists_isSphereConnectedSum
    (K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsSphereConnectedSum K₁ K₂ K := by
  obtain ⟨k₁, i₁⟩ := K₁.exists_isotopic_toSphere
  obtain ⟨k₂, i₂⟩ := K₂.exists_isotopic_toSphere
  obtain ⟨k, hs⟩ := exists_isConnectedSum k₁ k₂
  exact ⟨k.toSphere, k₁, k₂, k, i₁, i₂, Link.IsotopicB.refl _, hs⟩

/-- The unknot is a right unit: every knot of the 3-sphere is a connected sum of itself and the
unknot. -/
theorem isSphereConnectedSum_unknot_right
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsSphereConnectedSum K unknot.toSphere K := by
  obtain ⟨k, i⟩ := K.exists_isotopic_toSphere
  exact ⟨k, unknot, k, i, Link.IsotopicB.refl _, i, isConnectedSum_unknot_right k⟩

/-- The unknot is a left unit: every knot of the 3-sphere is a connected sum of the unknot and
itself. -/
theorem isSphereConnectedSum_unknot_left
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsSphereConnectedSum unknot.toSphere K K :=
  isSphereConnectedSum_comm.1 (isSphereConnectedSum_unknot_right K)

/-- The left trefoil is knotted in the 3-sphere: its image is not isotopic to the image of the
plane circle. -/
theorem not_isotopic_leftTrefoil_toSphere :
    ¬ leftTrefoil.toSphere.IsotopicB unknot.toSphere := fun h =>
  not_isotopic_leftTrefoil_unknot (Link.isotopic_toSphere_iff.1 h)

/-- Example: the two trefoils, seen in the 3-sphere, have a connected sum there, and both
summands are knotted. -/
theorem exists_isSphereConnectedSum_trefoils :
    (∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        IsSphereConnectedSum leftTrefoil.toSphere rightTrefoil.toSphere K) ∧
      ¬ leftTrefoil.toSphere.IsotopicB unknot.toSphere ∧
      ¬ rightTrefoil.toSphere.IsotopicB unknot.toSphere :=
  ⟨exists_isSphereConnectedSum _ _, not_isotopic_leftTrefoil_toSphere, fun h =>
    not_isotopic_rightTrefoil_unknot (Link.isotopic_toSphere_iff.1 h)⟩

/-- Example: the trefoil of the 3-sphere is a connected sum of itself and the unknot, in this
order and in the other, although it is not isotopic to the unknot. -/
theorem isSphereConnectedSum_leftTrefoil_unknot :
    IsSphereConnectedSum leftTrefoil.toSphere unknot.toSphere leftTrefoil.toSphere ∧
      IsSphereConnectedSum unknot.toSphere leftTrefoil.toSphere leftTrefoil.toSphere ∧
      ¬ leftTrefoil.toSphere.IsotopicB unknot.toSphere :=
  ⟨isSphereConnectedSum_unknot_right _, isSphereConnectedSum_unknot_left _,
    not_isotopic_leftTrefoil_toSphere⟩

/-- Example: the great circle through the pole `(0, 0, 0, 1)` is a connected sum of itself and
the unknot, although no knot of `ℝ³` has it as its image: the relation is closed under isotopy in
the 3-sphere. -/
theorem isSphereConnectedSum_poleCircle :
    IsSphereConnectedSum Link.poleCircle unknot.toSphere Link.poleCircle ∧
      ∀ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, k.toSphere ≠ Link.poleCircle :=
  ⟨isSphereConnectedSum_unknot_right _, Link.toSphere_ne_poleCircle⟩

/-- The connected sum of two knots of the 3-sphere is unique up to isotopy. -/
theorem isSphereConnectedSum_isotopic
    {K₁ K₂ K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSphereConnectedSum K₁ K₂ K) (h' : IsSphereConnectedSum K₁ K₂ K') : K.IsotopicB K' := by
  obtain ⟨k₁, k₂, k, i₁, i₂, i, hs⟩ := h
  obtain ⟨k₁', k₂', k', i₁', i₂', i', hs'⟩ := h'
  have hk : k.IsotopicB k' := hs.isotopic_of_isotopic hs'
    (Link.isotopic_toSphere_iff.1 (i₁.symm.trans i₁'))
    (Link.isotopic_toSphere_iff.1 (i₂.symm.trans i₂'))
  exact i.trans ((Link.isotopic_toSphere_iff.2 hk).trans i'.symm)

/-- Once one connected sum `K` of two knots of the 3-sphere is known, their connected sums are
exactly the knots isotopic to `K`: with `exists_isSphereConnectedSum`, the relation is the graph
of an operation on isotopy classes. -/
theorem isSphereConnectedSum_iff_isotopic
    {K₁ K₂ K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSphereConnectedSum K₁ K₂ K) : IsSphereConnectedSum K₁ K₂ K' ↔ K.IsotopicB K' :=
  ⟨isSphereConnectedSum_isotopic h, fun hi =>
    (isSphereConnectedSum_congr (Link.IsotopicB.refl K₁) (Link.IsotopicB.refl K₂) hi).1 h⟩

/-- The unknot is a unit: the connected sums of a knot `K` of the 3-sphere and the unknot are
exactly the knots isotopic to `K`. -/
theorem isSphereConnectedSum_unknot_right_iff
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsSphereConnectedSum K unknot.toSphere K' ↔ K.IsotopicB K' :=
  isSphereConnectedSum_iff_isotopic (isSphereConnectedSum_unknot_right K)

/-- The connected sum is associative: a sum of a sum of `K₁` and `K₂` with `K₃` is a sum of `K₁`
with a sum of `K₂` and `K₃`. -/
theorem isSphereConnectedSum_assoc
    {K₁ K₂ K₃ A K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h₁ : IsSphereConnectedSum K₁ K₂ A) (h₂ : IsSphereConnectedSum A K₃ K) :
    ∃ B : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsSphereConnectedSum K₂ K₃ B ∧ IsSphereConnectedSum K₁ B K := by
  obtain ⟨k₁, k₂, a, i₁, i₂, ia, hs⟩ := h₁
  obtain ⟨a', k₃, k, ia', i₃, i, hs'⟩ := h₂
  have haa : a.IsotopicB a' := Link.isotopic_toSphere_iff.1 (ia.symm.trans ia')
  have hs'' : IsConnectedSum a k₃ k :=
    hs'.congr haa.symm (Link.IsotopicB.refl k₃) (Link.IsotopicB.refl k)
  obtain ⟨b, hb, hk⟩ := hs.assoc hs''
  exact ⟨b.toSphere, ⟨k₂, k₃, b, i₂, i₃, Link.IsotopicB.refl _, hb⟩,
    ⟨k₁, b, k, i₁, Link.IsotopicB.refl _, i, hk⟩⟩

/-- Associativity in the other direction: a sum of `K₁` with a sum of `K₂` and `K₃` is a sum of
a sum of `K₁` and `K₂` with `K₃`. -/
theorem isSphereConnectedSum_assoc_symm
    {K₁ K₂ K₃ B K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h₁ : IsSphereConnectedSum K₂ K₃ B) (h₂ : IsSphereConnectedSum K₁ B K) :
    ∃ A : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsSphereConnectedSum K₁ K₂ A ∧ IsSphereConnectedSum A K₃ K := by
  obtain ⟨A, hA, hK⟩ := isSphereConnectedSum_assoc (isSphereConnectedSum_comm.1 h₁)
    (isSphereConnectedSum_comm.1 h₂)
  exact ⟨A, isSphereConnectedSum_comm.1 hA, isSphereConnectedSum_comm.1 hK⟩

/-- A triple that is not in the relation: the trefoil of the 3-sphere is not a connected sum of
two unknots. -/
theorem not_isSphereConnectedSum_unknot_unknot_leftTrefoil :
    ¬ IsSphereConnectedSum unknot.toSphere unknot.toSphere leftTrefoil.toSphere := fun h =>
  not_isotopic_leftTrefoil_toSphere (isSphereConnectedSum_unknot_right_iff.1 h).symm

/-- Example: the figure-eight knot and the left trefoil, seen in the 3-sphere, have a connected
sum there, and every knot of the 3-sphere isotopic to that sum is again a sum of the two. -/
theorem exists_isSphereConnectedSum_figureEight_leftTrefoil :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ∀ K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        IsSphereConnectedSum figureEight.toSphere leftTrefoil.toSphere K' ↔ K.IsotopicB K' := by
  obtain ⟨K, hK⟩ := exists_isSphereConnectedSum figureEight.toSphere leftTrefoil.toSphere
  exact ⟨K, fun K' => isSphereConnectedSum_iff_isotopic hK⟩

/-- The point at infinity may be any point of the 3-sphere.  For every point `p` of the sphere
there is a rotation `B` of `ℝ⁴` that carries the pole `(0, 0, 0, 1)` to `p` and preserves the
relation: three knots are in the relation exactly when their images under `B` are.  So the sum
formed in the complement of `p`, seen through `B`, is the sum formed in the complement of the
pole. -/
theorem exists_isometry_pole_isSphereConnectedSum_iff (p : EuclideanSpace ℝ (Fin 4))
    (hp : ‖p‖ = 1) :
    ∃ B : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      B (EuclideanSpace.single 3 1) = p ∧
        ∀ K₁ K₂ K K₁' K₂' K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
          (∀ t, (K₁' 0 t : EuclideanSpace ℝ (Fin 4)) = B (K₁ 0 t)) →
          (∀ t, (K₂' 0 t : EuclideanSpace ℝ (Fin 4)) = B (K₂ 0 t)) →
          (∀ t, (K' 0 t : EuclideanSpace ℝ (Fin 4)) = B (K 0 t)) →
            (IsSphereConnectedSum K₁' K₂' K' ↔ IsSphereConnectedSum K₁ K₂ K) := by
  obtain ⟨B, hB, hiso⟩ := Link.exists_isometry_pole_forall_isotopic p hp
  refine ⟨B, hB, fun K₁ K₂ K K₁' K₂' K' h₁ h₂ h => ?_⟩
  have key : ∀ L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (∀ t, (L' 0 t : EuclideanSpace ℝ (Fin 4)) = B (L 0 t)) → L'.IsotopicB L := by
    intro L L' hL
    obtain ⟨L'', hL'', hi⟩ := hiso 1 L
    have hLL : L' = L'' := by
      ext i t
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst hi0
      rw [hL t, hL'' 0 t]
    rw [hLL]
    exact hi
  exact isSphereConnectedSum_congr (key K₁ K₁' h₁) (key K₂ K₂' h₂) (key K K' h)

/-- A connected sum in the 3-sphere one of whose summands is the trefoil is knotted: the summand
cannot be cancelled by the other one. -/
theorem not_isotopic_unknot_of_isSphereConnectedSum_leftTrefoil
    {K₂ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSphereConnectedSum leftTrefoil.toSphere K₂ K) : ¬ K.IsotopicB unknot.toSphere := by
  obtain ⟨k₁, k₂, k, i₁, -, i, hs⟩ := h
  have hs' : IsConnectedSum leftTrefoil k₂ k :=
    hs.congr (Link.isotopic_toSphere_iff.1 i₁).symm (Link.IsotopicB.refl k₂) (Link.IsotopicB.refl k)
  exact fun hK => hs'.not_isotopic_unknot_of_leftTrefoil
    (Link.isotopic_toSphere_iff.1 (i.symm.trans hK))

/-- The trefoil has no inverse: the unknot of the 3-sphere is not a connected sum of the trefoil
and another knot, in either order.  So the isotopy classes of knots of the 3-sphere do not form a
group under the connected sum. -/
theorem not_isSphereConnectedSum_leftTrefoil_unknot
    (K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ IsSphereConnectedSum leftTrefoil.toSphere K₂ unknot.toSphere ∧
      ¬ IsSphereConnectedSum K₂ leftTrefoil.toSphere unknot.toSphere :=
  ⟨fun h => not_isotopic_unknot_of_isSphereConnectedSum_leftTrefoil h (Link.IsotopicB.refl _),
    fun h => not_isotopic_unknot_of_isSphereConnectedSum_leftTrefoil
      (isSphereConnectedSum_comm.1 h) (Link.IsotopicB.refl _)⟩

/-- Example: the connected sum of the left and the right trefoil in the 3-sphere (the square
knot) is knotted. -/
theorem exists_isSphereConnectedSum_trefoils_not_isotopic_unknot :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsSphereConnectedSum leftTrefoil.toSphere rightTrefoil.toSphere K ∧
        ¬ K.IsotopicB unknot.toSphere := by
  obtain ⟨K, hK⟩ := exists_isSphereConnectedSum leftTrefoil.toSphere rightTrefoil.toSphere
  exact ⟨K, hK, not_isotopic_unknot_of_isSphereConnectedSum_leftTrefoil hK⟩

/-- The genus is additive on the sums with the unknot: if `K'` is a connected sum of a knot `K`
of the 3-sphere and the unknot, then the genus of `K'` is the genus of `K` plus the genus of the
unknot, which is zero. -/
theorem genus_eq_add_of_isSphereConnectedSum_unknot
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSphereConnectedSum K unknot.toSphere K') :
    genus K' = genus K + genus unknot.toSphere ∧ genus unknot.toSphere = 0 := by
  have h0 : genus unknot.toSphere = 0 := Knot.OpenBook.genus_unknot_toSphere
  refine ⟨?_, h0⟩
  rw [h0, add_zero]
  exact (genus_eq_of_isotopic_sphere (isSphereConnectedSum_unknot_right_iff.1 h)).symm

/-- Value: a connected sum of the trefoil of the 3-sphere and the unknot has genus one. -/
theorem genus_eq_one_of_isSphereConnectedSum_leftTrefoil_unknot
    {K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSphereConnectedSum leftTrefoil.toSphere unknot.toSphere K') : genus K' = 1 := by
  have hR : genus rightTrefoil = 1 := by
    rw [← Knot.genus_toSphere, Knot.genus_eq_of_isotopic_sphere
      (Knot.TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)),
      Knot.TrefoilFibre.genus_torusKnot_three_two]
  have hL : genus leftTrefoil = 1 := (Knot.genus_mirror Knot.leftTrefoil).symm.trans hR
  rw [(genus_eq_add_of_isSphereConnectedSum_unknot h).1,
    (genus_eq_add_of_isSphereConnectedSum_unknot h).2, add_zero, Knot.genus_toSphere, hL]

/-- The genus is additive under the connected sum of knots of the 3-sphere: the genus of a
connected sum of `K₁` and `K₂` is the sum of the genera of `K₁` and `K₂`. -/
theorem genus_add_of_isSphereConnectedSum
    {K₁ K₂ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSphereConnectedSum K₁ K₂ K) : genus K = genus K₁ + genus K₂ := by
  obtain ⟨k₁, k₂, k, h₁, h₂, h₃, hs⟩ := h
  rw [Knot.genus_eq_of_isotopic_sphere h₁, Knot.genus_eq_of_isotopic_sphere h₂,
    Knot.genus_eq_of_isotopic_sphere h₃, Knot.genus_toSphere, Knot.genus_toSphere,
    Knot.genus_toSphere]
  exact Knot.genus_eq_add_of_isConnectedSum hs

/-- The two trefoils of the 3-sphere have genus one. -/
theorem genus_trefoil_toSphere :
    genus leftTrefoil.toSphere = 1 ∧ genus rightTrefoil.toSphere = 1 := by
  have hR : genus rightTrefoil = 1 := by
    rw [← Knot.genus_toSphere, Knot.genus_eq_of_isotopic_sphere
      (Knot.TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)),
      Knot.TrefoilFibre.genus_torusKnot_three_two]
  have hL : genus leftTrefoil = 1 := (Knot.genus_mirror Knot.leftTrefoil).symm.trans hR
  exact ⟨by rw [Knot.genus_toSphere, hL], by rw [Knot.genus_toSphere, hR]⟩

/-- Value: every connected sum of the left and the right trefoil (the square knot) has genus
two, and so has every connected sum of two left trefoils (the granny knot). -/
theorem genus_eq_two_of_isSphereConnectedSum_trefoils
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSphereConnectedSum leftTrefoil.toSphere rightTrefoil.toSphere K)
    (h' : IsSphereConnectedSum leftTrefoil.toSphere leftTrefoil.toSphere K') :
    genus K = 2 ∧ genus K' = 2 := by
  rw [genus_add_of_isSphereConnectedSum h, genus_add_of_isSphereConnectedSum h',
    genus_trefoil_toSphere.1, genus_trefoil_toSphere.2]
  exact ⟨rfl, rfl⟩

/-- A knot of genus zero is a connected sum only of knots of genus zero; in particular both
summands of a sum that is trivial have genus zero. -/
theorem genus_eq_zero_of_isSphereConnectedSum
    {K₁ K₂ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSphereConnectedSum K₁ K₂ K) (hK : genus K = 0) : genus K₁ = 0 ∧ genus K₂ = 0 := by
  have := genus_add_of_isSphereConnectedSum h
  omega

/-- A knot of genus one is not a connected sum of two knots of positive genus: one of the two
summands of a trefoil has genus zero. -/
theorem genus_eq_zero_or_of_isSphereConnectedSum_leftTrefoil
    {K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSphereConnectedSum K₁ K₂ leftTrefoil.toSphere) : genus K₁ = 0 ∨ genus K₂ = 0 := by
  have := genus_add_of_isSphereConnectedSum h
  rw [genus_trefoil_toSphere.1] at this
  omega

/-- Handedness is kept: the left trefoil is not a connected sum of the right trefoil and the
unknot, in either order, although it is the mirror image of one. -/
theorem not_isSphereConnectedSum_rightTrefoil_unknot_leftTrefoil :
    ¬ IsSphereConnectedSum unknot.toSphere rightTrefoil.toSphere leftTrefoil.toSphere ∧
      ¬ IsSphereConnectedSum rightTrefoil.toSphere unknot.toSphere leftTrefoil.toSphere :=
  ⟨fun h => not_isotopic_toSphere_leftTrefoil_rightTrefoil
      (isSphereConnectedSum_unknot_right_iff.1 (isSphereConnectedSum_comm.1 h)).symm,
    fun h => not_isotopic_toSphere_leftTrefoil_rightTrefoil
      (isSphereConnectedSum_unknot_right_iff.1 h).symm⟩

/-- The orientations match: reversing both summands reverses the sum. -/
theorem isSphereConnectedSum_reverse
    {K₁ K₂ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSphereConnectedSum K₁ K₂ K) :
    IsSphereConnectedSum K₁.reverse K₂.reverse K.reverse := by
  obtain ⟨k₁, k₂, k, i₁, i₂, i, hs⟩ := h
  exact ⟨k₁.reverse, k₂.reverse, k.reverse,
    i₁.reverse.trans (Link.IsotopicB.of_eq (Link.toSphere_reverse k₁).symm),
    i₂.reverse.trans (Link.IsotopicB.of_eq (Link.toSphere_reverse k₂).symm),
    i.reverse.trans (Link.IsotopicB.of_eq (Link.toSphere_reverse k).symm), hs.reverse⟩

/-- Rasmussen's invariant tells the two trefoils of the 3-sphere apart by its sign. -/
theorem rasmussenInvariant_trefoil_toSphere :
    rasmussenInvariant leftTrefoil.toSphere = -2 ∧
      rasmussenInvariant rightTrefoil.toSphere = 2 := by
  have hi : ∀ {A B : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}, A.IsotopicB B →
      rasmussenInvariant B = rasmussenInvariant A := fun {A B} hAB => by
    have h := ((isSphereConnectedSum_unknot_right_iff (K := A)).2 hAB).rasmussenInvariant_eq
    rwa [rasmussenInvariant_toSphere_unknot, add_zero] at h
  have hR : rasmussenInvariant rightTrefoil.toSphere = 2 := by
    rw [← hi (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)),
      rasmussenInvariant_torusKnot_three_two]
  refine ⟨?_, hR⟩
  obtain ⟨J, hJ⟩ := exists_isConnectedSum leftTrefoil leftTrefoil.mirror.reverse
  have h1 := ((isSphereConnectedSum_toSphere_iff _ _ _).2 hJ).rasmussenInvariant_eq
  rw [(hJ.concordant_unknot_of_mirror_reverse.toSphere).rasmussenInvariant_eq,
    rasmussenInvariant_toSphere_unknot,
    hi (Link.isotopic_toSphere_iff.2 rightTrefoil_isotopic_reverse :
      rightTrefoil.toSphere.IsotopicB leftTrefoil.mirror.reverse.toSphere), hR] at h1
  linarith

/-- Example: the two granny knots and the square knot are three different knots of the
3-sphere, so the sum depends on the oriented isotopy classes of both summands, not only on
their unoriented complements or their genera. -/
theorem granny_and_square_knots_distinct
    {G G' S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hG : IsSphereConnectedSum leftTrefoil.toSphere leftTrefoil.toSphere G)
    (hG' : IsSphereConnectedSum rightTrefoil.toSphere rightTrefoil.toSphere G')
    (hS : IsSphereConnectedSum leftTrefoil.toSphere rightTrefoil.toSphere S) :
    ¬ G.IsotopicB G' ∧ ¬ G.IsotopicB S ∧ ¬ G'.IsotopicB S := by
  have hi : ∀ {A B : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}, A.IsotopicB B →
      rasmussenInvariant B = rasmussenInvariant A := fun {A B} hAB => by
    have h := ((isSphereConnectedSum_unknot_right_iff (K := A)).2 hAB).rasmussenInvariant_eq
    rwa [rasmussenInvariant_toSphere_unknot, add_zero] at h
  obtain ⟨hl, hr⟩ := rasmussenInvariant_trefoil_toSphere
  have g := hG.rasmussenInvariant_eq
  have g' := hG'.rasmussenInvariant_eq
  have s := hS.rasmussenInvariant_eq
  rw [hl] at g s
  rw [hr] at g' s
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> · have := hi h; omega

end SphereConnectedSumSanity

end Knot
