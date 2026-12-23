/-
Tests for `Canon.Clasper.PureBraid`: links related by pure braids up to ambient isotopy, and the
insertion of a pure braid into a link as it stands.
-/
import Canon.Clasper.PureBraid
import Canon.Lemmas.Clasper.PureBraid
import Canon.Lemmas.Clasper.PureBraidOutside
import Canon.Lemmas.Clasper.PureBraidSelf
import Canon.Lemmas.Clasper.PureBraidMirror
import Canon.Lemmas.Clasper.PureBraidStringLink
import Canon.Lemmas.Clasper.CurveSystem
import Canon.Lemmas.Clasper.FigureEight
import Canon.Models.AxisCirclesBraid
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Knot.StandardSymmetries

namespace Clasper

namespace Link

namespace PureBraidSanity

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-! ### Links related by a pure braid -/

/-- Property. A link and the link obtained from it, as the two stand, by the insertion of a pure
braid in a cylinder are related by that braid. -/
theorem isRelatedByBraid_of_isBraidInsertion {γ γ' : Link I M P c} {n : ℕ}
    {b : Braid.PureBraidGroup n} (h : γ.IsBraidInsertion o γ' b) : γ.IsRelatedByBraid o γ' b :=
  h.isRelatedByBraid

/-- Property. The relation by a pure braid only depends on the classes of the two links up to
ambient isotopy. -/
theorem isRelatedByBraid_congr {γ γ' γ₁ γ₁' : Link I M P c} {n : ℕ} {b : Braid.PureBraidGroup n}
    (h : γ.Equivalent γ₁) (h' : γ'.Equivalent γ₁') :
    γ.IsRelatedByBraid o γ' b ↔ γ₁.IsRelatedByBraid o γ₁' b :=
  ⟨fun hrel => hrel.of_equivalent h h', fun hrel => hrel.of_equivalent h.symm h'.symm⟩

/-- Property (the orientation plays no part, up to mirror images). Links related by the pure
braid `b` for one orientation of the manifold are related, for any other orientation, by `b` or
by the mirror image of `b`: a cylinder embedded by a map that reverses orientation is turned
into one embedded by a map that preserves it by the reflection in the plane of the picture. -/
theorem isRelatedByBraid_of_orientation (o o' : Manifold.Orientation I M) {γ γ' : Link I M P c}
    {n : ℕ} {b : Braid.PureBraidGroup n} (h : γ.IsRelatedByBraid o γ' b) :
    γ.IsRelatedByBraid o' γ' b ∨
      γ.IsRelatedByBraid o' γ'
        (⟨Braid.BraidGroup.mirror n b, Braid.BraidGroup.mirror_mem_pureBraidGroup b.2⟩ :
          Braid.PureBraidGroup n) :=
  h.of_orientation o'

/-- Property. Links are related by a pure braid only in a manifold of dimension three. -/
theorem isRelatedByBraid_finrank {γ γ' : Link I M P c} {n : ℕ} {b : Braid.PureBraidGroup n}
    (h : γ.IsRelatedByBraid o γ' b) : Module.finrank ℝ E = 3 := h.finrank_eq

/-- Value (no strands). Links related by a braid without strands are ambient isotopic: nothing
is replaced. -/
theorem equivalent_of_isRelatedByBraid_zero {γ γ' : Link I M P c} {b : Braid.PureBraidGroup 0}
    (h : γ.IsRelatedByBraid o γ' b) : γ.Equivalent γ' := h.equivalent_of_zero

/-! ### The insertion of a pure braid into a link -/

/-- The insertion of a braid without strands changes a link only by orientation-preserving
changes of parameter of its components: nothing is replaced, and outside the cylinder the two
links coincide. -/
theorem reparam_of_isBraidInsertion_zero {γ γ' : Link I M P c} {b : Braid.PureBraidGroup 0}
    (h : γ.IsBraidInsertion o γ' b) :
    (∀ j, ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Set.Icc (0 : ℝ) 1,
      φ (0 : unitInterval) = (0 : unitInterval) ∧ ∀ t, γ'.arc j t = γ.arc j (φ t)) ∧
    ∀ j, ∃ φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
      (∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧ ∀ s, γ'.toFun j s = γ.toFun j (φ s) :=
  h.reparam_of_zero

/-- The insertion of a braid without strands does not change the image of a link. -/
theorem carrier_eq_of_isBraidInsertion_zero {γ γ' : Link I M P c} {b : Braid.PureBraidGroup 0}
    (h : γ.IsBraidInsertion o γ' b) : γ'.carrier = γ.carrier := h.carrier_eq_of_zero

/-- The braid may be drawn from a word, and the links may agree parameter by parameter: if two
links agree at every parameter at which one of them is outside an embedded box, which the first
meets in the trivial braid and the second in the geometric braid of a word for `b`, the second
is obtained from the first by the insertion of `b`. -/
theorem isBraidInsertion_of_word {γ γ' : Link I M P c} {n : ℕ} {b : Braid.PureBraidGroup n}
    (w : List (Fin (n - 1) × Bool)) (i : EuclideanSpace ℝ (Fin 3) → M)
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) = b) (hi : ContMDiff (𝓡 3) I ∞ i)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o i)
    (hinj : Set.InjOn i (Braid.braidBox n))
    (h1 : γ.carrier ∩ i '' Braid.braidBox n =
      i '' Braid.geometricBraid ([] : List (Fin (n - 1) × Bool)))
    (h2 : γ'.carrier ∩ i '' Braid.braidBox n = i '' Braid.geometricBraid w)
    (harc : ∀ j t, γ.arc j t ∉ i '' Braid.braidBox n ∨ γ'.arc j t ∉ i '' Braid.braidBox n →
      γ.arc j t = γ'.arc j t)
    (hcirc : ∀ j s, γ.toFun j s ∉ i '' Braid.braidBox n ∨ γ'.toFun j s ∉ i '' Braid.braidBox n →
      γ.toFun j s = γ'.toFun j s) : γ.IsBraidInsertion o γ' b :=
  Link.isBraidInsertion_of_word w i hw hi ho hinj h1 h2 harc hcirc

/-- A link is obtained from itself by the insertion of a pure braid only if the trivial braid,
the vertical segments, represents that braid: the strands that are put into the cylinder are the
strands that were there. -/
theorem isGeometricBraidOf_nil_of_isBraidInsertion_self {γ : Link I M P c} {n : ℕ}
    {b : Braid.PureBraidGroup n} (h : γ.IsBraidInsertion o γ b) :
    Braid.IsGeometricBraidOf (b : Braid.BraidGroup n)
      (Braid.geometricBraid ([] : List (Fin (n - 1) × Bool))) :=
  h.isGeometricBraidOf_nil_of_self

/-- On two strands a link is obtained from itself by the insertion of the trivial braid only:
the insertion depends on the braid, on what the first link is in the cylinder and on what the
second link is there. -/
theorem eq_one_of_isBraidInsertion_self_two {γ : Link I M P c} {b : Braid.PureBraidGroup 2}
    (h : γ.IsBraidInsertion o γ b) : γ.IsRelatedByBraid o γ b ∧ b = 1 :=
  ⟨h.isRelatedByBraid, h.eq_one_of_self_two⟩

/-- No link is obtained from itself by the insertion of the full twist of two strands, the
square of the generator of the braid group on two strands. -/
theorem not_isBraidInsertion_self_fullTwist (γ : Link I M P c) :
    ¬ γ.IsBraidInsertion o γ
      (⟨Braid.BraidGroup.mk 2 (FreeGroup.mk [(0, true), (0, true)]),
        mk_mem_pureBraidGroup (strandPerm_pair 0 true true)⟩ : Braid.PureBraidGroup 2) :=
  fun h => Braid.not_isGeometricBraidOf_one_fullTwist
    (Braid.isGeometricBraidOf_of_mk_eq (Subtype.ext_iff.1 h.eq_one_of_self_two))

end General

/-! ### Closed links in Euclidean space -/

section Space

/-- The unknot, the unit circle of the horizontal plane, as a link without arcs in `ℝ³`. -/
noncomputable def unknot :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1 :=
  ofLink Knot.unknot

/-- The left-handed trefoil as a link without arcs in `ℝ³`. -/
noncomputable def leftTrefoil :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1 :=
  ofLink Knot.leftTrefoil

/-- The unknot translated by the vector `v`, as a link without arcs in `ℝ³`. -/
noncomputable def translatedUnknot (v : EuclideanSpace ℝ (Fin 3)) :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1 :=
  ofLink (Knot.unknot.translate v)

/-- The closed link of the fixture `unknot` is the unknot. -/
theorem toLink_unknot : unknot.toLink = Knot.unknot := rfl

/-- The closed link of the fixture `leftTrefoil` is the left-handed trefoil. -/
theorem toLink_leftTrefoil : leftTrefoil.toLink = Knot.leftTrefoil := rfl

/-- The fixture `translatedUnknot v` is the unit circle of the horizontal plane moved by `v`. -/
theorem translatedUnknot_apply (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (translatedUnknot v).toFun 0 t = Knot.unknot 0 t + v := rfl

variable {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}

/-- Value (no strands). In `ℝ³` with its standard orientation, two closed links are related by
the braid without strands exactly when they are ambient isotopic: the cylinder is a box away
from the links, and nothing is replaced. -/
theorem isRelatedByBraid_zero_iff_equivalent {c : ℕ}
    (γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c) :
    γ.IsRelatedByBraid (Manifold.Orientation.euclidean 3) γ' (1 : Braid.PureBraidGroup 0) ↔
      γ.Equivalent γ' :=
  Link.isRelatedByBraid_zero_iff_equivalent 1

/-- Non-example. The left trefoil and the unknot are not related by the braid without strands:
they are not ambient isotopic. -/
theorem not_isRelatedByBraid_zero_leftTrefoil_unknot :
    ¬ leftTrefoil.IsRelatedByBraid (Manifold.Orientation.euclidean 3) unknot
      (1 : Braid.PureBraidGroup 0) :=
  fun h => not_equivalent_ofLink_leftTrefoil_unknot h.equivalent_of_zero

/-- In `ℝ³` with its standard orientation, a closed link is obtained from another one by the
insertion of the braid without strands exactly when it is obtained from it by
orientation-preserving changes of parameter of the components: the insertion compares the links
themselves, as oriented links with labelled components. -/
theorem isBraidInsertion_zero_iff {c : ℕ} (γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c) :
    γ.IsBraidInsertion (Manifold.Orientation.euclidean 3) γ' (1 : Braid.PureBraidGroup 0) ↔
      ∀ j, ∃ φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
        (∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧
          ∀ s, γ'.toFun j s = γ.toFun j (φ s) :=
  Link.isBraidInsertion_zero_iff 1

/-- The insertion of the braid without strands into a closed link in `ℝ³` gives the same link
with the parameters of its components shifted: the insertion does not see where the parameter of
a circle starts. -/
theorem isBraidInsertion_zero_of_shift {c : ℕ}
    (γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c) (d : Fin c → ℝ)
    (h : ∀ j s, γ'.toFun j s = γ.toFun j (s + d j)) :
    γ.IsBraidInsertion (Manifold.Orientation.euclidean 3) γ' (1 : Braid.PureBraidGroup 0) ∧
      γ.IsRelatedByBraid (Manifold.Orientation.euclidean 3) γ' (1 : Braid.PureBraidGroup 0) :=
  ⟨Link.isBraidInsertion_zero_of_shift 1 d h,
    (Link.isBraidInsertion_zero_of_shift 1 d h).isRelatedByBraid⟩

/-- The reverse of the unknot is not obtained from the unknot by the insertion of the braid
without strands: outside the cylinder the links coincide with their orientations. -/
theorem not_isBraidInsertion_zero_reverse_unknot :
    ¬ unknot.IsBraidInsertion (Manifold.Orientation.euclidean 3)
      (ofLink Knot.unknot.reverse) (1 : Braid.PureBraidGroup 0) :=
  Link.not_isBraidInsertion_zero_reverse Knot.unknot 0 1

/-- Example (the ambient isotopies matter). The reverse of the unknot is related to the unknot by
the braid without strands: a half-turn about a horizontal axis carries the unknot to its reverse,
so the two are ambient isotopic. -/
theorem isRelatedByBraid_zero_reverse_unknot :
    unknot.IsRelatedByBraid (Manifold.Orientation.euclidean 3)
      (ofLink Knot.unknot.reverse) (1 : Braid.PureBraidGroup 0) :=
  (isRelatedByBraid_zero_iff_equivalent _ _).2
    (equivalent_iff_isotopic_toLink.2 Knot.unknot_isotopic_reverse)

/-- A closed link in `ℝ³` with at least one component is not obtained by the insertion of a pure
braid from a link with a disjoint image, whatever the number of strands and the cylinder: the
two links coincide outside the cylinder, and a closed component is never inside it. -/
theorem not_isBraidInsertion_of_disjoint_carrier {c : ℕ} [NeZero c]
    {γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c} (h : Disjoint γ.carrier γ'.carrier)
    {n : ℕ} (b : Braid.PureBraidGroup n) :
    ¬ γ.IsBraidInsertion (Manifold.Orientation.euclidean 3) γ' b :=
  fun hrel => hrel.not_disjoint_carrier 0 h

/-- Example (the ambient isotopies matter). The unknot moved to another height is related to the
unknot by the braid without strands, the two being ambient isotopic; but the unknot is not
obtained from it, as the two links stand, by the insertion of any pure braid on any number of
strands, because the two links do not coincide outside a cylinder. -/
theorem isRelatedByBraid_zero_translatedUnknot {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 ≠ 0) :
    (translatedUnknot v).IsRelatedByBraid (Manifold.Orientation.euclidean 3) unknot
        (1 : Braid.PureBraidGroup 0) ∧
      ∀ (n : ℕ) (b : Braid.PureBraidGroup n),
        ¬ (translatedUnknot v).IsBraidInsertion (Manifold.Orientation.euclidean 3) unknot b := by
  refine ⟨(isRelatedByBraid_zero_iff_equivalent _ _).2
    (equivalent_iff_isotopic_toLink.2 (Knot.Link.translate_isotopic Knot.unknot v)),
    fun n b => not_isBraidInsertion_of_disjoint_carrier
      (Set.disjoint_left.2 fun x hx hx' => hv ?_) b⟩
  obtain ⟨j, t, ht⟩ | ⟨j, t, ht⟩ := mem_carrier.1 hx
  · exact j.elim0
  obtain ⟨j', s, hs⟩ | ⟨j', s, hs⟩ := mem_carrier.1 hx'
  · exact j'.elim0
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have e2 : Knot.unknot 0 t 2 = 0 := rfl
  have e2' : unknot.toFun j' s 2 = 0 := rfl
  have h1 : x 2 = v 2 := by
    rw [← ht, translatedUnknot_apply, PiLp.add_apply, e2, zero_add]
  rw [← h1, ← hs, e2']

end Space

/-! ### Insertion of a pure braid into concentric circles -/

section Insertion

/-- `IsBentBraid w γ` says that the closed link `γ` in `ℝ³` consists of `n` circles around the
vertical axis, the `k`-th of which, at the angle `t` of its parameter, follows during the first
half turn the strand `k` of the geometric braid of the word `w`, bent around the axis (where the
strand is at the point `x + y i` of the picture plane, the circle is at the distance `exp (-x)`
from the axis and at the height `-y`), and runs during the second half turn along the horizontal
circle of radius `exp (-k)`. For the empty word these are `n` concentric circles. -/
def IsBentBraid {n : ℕ} {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}
    (w : List (Fin (n - 1) × Bool)) (γ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P n) : Prop :=
  (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, γ.toFun k t =
      !₂[Real.exp (-(Braid.strand w k (w.length * (t / Real.pi))).re) * Real.cos t,
        Real.exp (-(Braid.strand w k (w.length * (t / Real.pi))).re) * Real.sin t,
        -(Braid.strand w k (w.length * (t / Real.pi))).im]) ∧
    ∀ k, ∀ t ∈ Set.Icc Real.pi (2 * Real.pi), γ.toFun k t =
      !₂[Real.exp (-(k.val : ℝ)) * Real.cos t, Real.exp (-(k.val : ℝ)) * Real.sin t, 0]

variable {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}

/-- The circles of a word that does not permute the strands. -/
theorem isBentBraid_braidCircles {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (hw : Braid.strandPerm w = 1) :
    IsBentBraid w (ofLink (braidCircles w hw) : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P n) :=
  ⟨fun k _ ht => braidCircles_apply_of_le_pi w hw k ht.1 ht.2,
    fun k _ ht => braidCircles_apply_of_pi_le w hw k ht.1 ht.2⟩

/-- The bent braid of the empty word consists of concentric horizontal circles: the `k`-th one
has radius `exp (-k)`. -/
theorem isBentBraid_nil {n : ℕ} {γ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P n}
    (h : IsBentBraid ([] : List (Fin (n - 1) × Bool)) γ) (k : Fin n) (t : ℝ) :
    γ.toFun k t =
      !₂[Real.exp (-(k.val : ℝ)) * Real.cos t, Real.exp (-(k.val : ℝ)) * Real.sin t, 0] := by
  obtain ⟨θ, m, h0, h1, rfl⟩ := exists_eq_add_int_mul_two_pi t
  have hper : γ.toFun k (θ + m * (2 * Real.pi)) = γ.toFun k θ :=
    (γ.toLink.periodic k).int_mul m θ
  rw [hper, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  rcases le_or_gt θ Real.pi with hθ | hθ
  · rw [h.1 k θ ⟨h0, hθ⟩]
    simp
  · exact h.2 k θ ⟨hθ.le, h1.le⟩

/-- The unknot is the bent braid of the empty word on one strand. -/
theorem isBentBraid_unknot : IsBentBraid ([] : List (Fin (1 - 1) × Bool)) unknot := by
  have h := isBentBraid_braidCircles (P := fun e : Fin 0 × Bool => e.1.elim0)
    ([] : List (Fin (1 - 1) × Bool)) Braid.strandPerm_nil
  rwa [braidCircles_nil_one] at h

/-- **Insertion of a braid.** For every word `w` of a pure braid `b` on `n` strands, the circles
that contain the geometric braid of `w`, bent over half a turn, are obtained from the `n`
concentric circles by the insertion of `b`. -/
theorem exists_isBraidInsertion_bentBraid {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (b : Braid.PureBraidGroup n) (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) = b) :
    ∃ γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P n,
      IsBentBraid ([] : List (Fin (n - 1) × Bool)) γ ∧ IsBentBraid w γ' ∧
        γ.IsBraidInsertion (Manifold.Orientation.euclidean 3) γ' b :=
  ⟨_, _, isBentBraid_braidCircles [] Braid.strandPerm_nil,
    isBentBraid_braidCircles w (strandPerm_eq_one_of_mk_eq hw),
    Clasper.isBraidInsertion_braidCircles hw⟩

/-- Example (the full twist, as the links stand). Some link of two circles in `ℝ³` is obtained
from another one by the insertion of the full twist of two strands, the square of the generator
of the braid group on two strands: the braid sits in the second link. -/
theorem exists_isBraidInsertion_fullTwist :
    ∃ γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 2,
      γ.IsBraidInsertion (Manifold.Orientation.euclidean 3) γ'
        (⟨Braid.BraidGroup.mk 2 (FreeGroup.mk [(0, true), (0, true)]),
          mk_mem_pureBraidGroup (strandPerm_pair 0 true true)⟩ : Braid.PureBraidGroup 2) ∧
      γ.IsRelatedByBraid (Manifold.Orientation.euclidean 3) γ'
        (⟨Braid.BraidGroup.mk 2 (FreeGroup.mk [(0, true), (0, true)]),
          mk_mem_pureBraidGroup (strandPerm_pair 0 true true)⟩ : Braid.PureBraidGroup 2) := by
  obtain ⟨γ, γ', -, -, h⟩ := exists_isBraidInsertion_bentBraid (P := P) (n := 2)
    [(0, true), (0, true)]
    ⟨Braid.BraidGroup.mk 2 (FreeGroup.mk [(0, true), (0, true)]),
      mk_mem_pureBraidGroup (strandPerm_pair 0 true true)⟩ rfl
  exact ⟨γ, γ', h, h.isRelatedByBraid⟩

/-- Example. For every word `w` of a pure braid `b` on `n` strands, the `n` concentric circles
are related by `b` to the circles that contain the geometric braid of `w`, bent over half a
turn. -/
theorem exists_isRelatedByBraid_bentBraid {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (b : Braid.PureBraidGroup n) (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) = b) :
    ∃ γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P n,
      IsBentBraid ([] : List (Fin (n - 1) × Bool)) γ ∧ IsBentBraid w γ' ∧
        γ.IsRelatedByBraid (Manifold.Orientation.euclidean 3) γ' b := by
  obtain ⟨γ, γ', h, h', hins⟩ := exists_isBraidInsertion_bentBraid (P := P) w b hw
  exact ⟨γ, γ', h, h', hins.isRelatedByBraid⟩

/-- Example (the full twist). Two concentric circles are related to the two circles that are
clasped by a full twist by the full twist, the square of the generator of the braid group on
two strands. -/
theorem exists_isRelatedByBraid_fullTwist :
    ∃ γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 2,
      IsBentBraid ([] : List (Fin (2 - 1) × Bool)) γ ∧
        IsBentBraid [(0, true), (0, true)] γ' ∧
        γ.IsRelatedByBraid (Manifold.Orientation.euclidean 3) γ'
          (⟨Braid.BraidGroup.mk 2 (FreeGroup.mk [(0, true), (0, true)]),
            mk_mem_pureBraidGroup (strandPerm_pair 0 true true)⟩ : Braid.PureBraidGroup 2) :=
  exists_isRelatedByBraid_bentBraid _ _ rfl

/-- The insertion does not see in which directions the strands cross the cylinder: whatever
components of the concentric circles and of the bent braid are reversed, the same components in
both links, the second link is still related to the first by the braid. -/
theorem isRelatedByBraid_reorient_bentBraid {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (b : Braid.PureBraidGroup n) (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) = b)
    (ε : Fin n → Bool) {γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P n}
    (hγ : γ.toLink = (braidCircles ([] : List (Fin (n - 1) × Bool)) Braid.strandPerm_nil).reorient ε)
    (hγ' : γ'.toLink = (braidCircles w (strandPerm_eq_one_of_mk_eq hw)).reorient ε) :
    γ.IsRelatedByBraid (Manifold.Orientation.euclidean 3) γ' b := by
  have hcar : ∀ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      (L.reorient ε).carrier = L.carrier := by
    intro L
    ext x
    simp only [Knot.Link.mem_carrier]
    exact ⟨fun ⟨i, t, h⟩ => ⟨i, Knot.Link.flip (ε i) t, h⟩, fun ⟨i, t, h⟩ =>
      ⟨i, Knot.Link.flip (ε i) t, (congrArg (L i) (Knot.Link.flip_flip _ t)).trans h⟩⟩
  refine (Link.isBraidInsertion_of_word w sectorMap hw contDiff_sectorMap.contMDiff
    preserves_sectorMap (injOn_sectorMap n) ?_ ?_ (fun j => j.elim0)
    fun j s h => ?_).isRelatedByBraid
  · rw [carrier_eq_toLink_carrier, hγ, hcar]
    exact braidCircles_carrier_inter [] Braid.strandPerm_nil
  · rw [carrier_eq_toLink_carrier, hγ', hcar]
    exact braidCircles_carrier_inter w (strandPerm_eq_one_of_mk_eq hw)
  · change γ.toLink j s ∉ _ ∨ γ'.toLink j s ∉ _ at h
    change γ.toLink j s = γ'.toLink j s
    rw [hγ, hγ'] at h ⊢
    exact braidCircles_eq_of_notMem w (strandPerm_eq_one_of_mk_eq hw) j _ h

/-- Example (antiparallel strands). Two concentric circles that run in opposite senses around the
axis cross a cylinder in two strands of opposite directions; they are related by the full twist
to some link of two circles. -/
theorem exists_isRelatedByBraid_antiparallel :
    ∃ γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 2,
      (∀ t, γ.toFun 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
      (∀ t, γ.toFun 1 t =
        !₂[Real.exp (-1) * Real.cos t, -(Real.exp (-1) * Real.sin t), 0]) ∧
      γ.IsRelatedByBraid (Manifold.Orientation.euclidean 3) γ'
        (⟨Braid.BraidGroup.mk 2 (FreeGroup.mk [(0, true), (0, true)]),
          mk_mem_pureBraidGroup (strandPerm_pair 0 true true)⟩ : Braid.PureBraidGroup 2) := by
  have e := fun k t => isBentBraid_nil
    (isBentBraid_braidCircles (P := P) ([] : List (Fin (2 - 1) × Bool)) Braid.strandPerm_nil) k t
  refine ⟨ofLink ((braidCircles ([] : List (Fin (2 - 1) × Bool)) Braid.strandPerm_nil).reorient
      ![false, true]),
    ofLink ((braidCircles [(0, true), (0, true)] (strandPerm_pair 0 true true)).reorient
      ![false, true]), fun t => ?_, fun t => ?_,
    isRelatedByBraid_reorient_bentBraid [(0, true), (0, true)] _ rfl ![false, true] rfl rfl⟩
  · refine (e 0 t).trans ?_
    simp
  · refine (e 1 (-t)).trans ?_
    simp

/-- The unknot is obtained from itself by the insertion of the trivial braid on one strand: the
cylinder is a box around an arc of the circle, which it meets in one unknotted strand. -/
theorem isBraidInsertion_unknot_one :
    unknot.IsBraidInsertion (Manifold.Orientation.euclidean 3) unknot
      (1 : Braid.PureBraidGroup 1) :=
  Clasper.isBraidInsertion_unknot_one

/-- The `n` concentric circles are obtained from themselves by the insertion of the trivial
braid on `n` strands. -/
theorem isBraidInsertion_self_of_isBentBraid_nil {n : ℕ}
    {γ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P n}
    (hγ : IsBentBraid ([] : List (Fin (n - 1) × Bool)) γ) :
    γ.IsBraidInsertion (Manifold.Orientation.euclidean 3) γ (1 : Braid.PureBraidGroup n) := by
  obtain ⟨γ₁, γ₂, h₁, h₂, h⟩ := exists_isBraidInsertion_bentBraid (P := P)
    ([] : List (Fin (n - 1) × Bool)) 1 rfl
  have e : ∀ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P n,
      IsBentBraid ([] : List (Fin (n - 1) × Bool)) γ' → γ' = γ := fun γ' h' =>
    Link.ext (fun i => i.elim0) fun k t => by rw [isBentBraid_nil h', isBentBraid_nil hγ]
  rwa [e γ₁ h₁, e γ₂ h₂] at h

/-- Two concentric circles are obtained from themselves by the insertion of a pure braid on two
strands exactly when the braid is trivial: in particular not by the insertion of the full twist,
which gives the clasped circles. -/
theorem isBraidInsertion_self_two_iff {γ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 2}
    (hγ : IsBentBraid ([] : List (Fin (2 - 1) × Bool)) γ) (b : Braid.PureBraidGroup 2) :
    γ.IsBraidInsertion (Manifold.Orientation.euclidean 3) γ b ↔ b = 1 :=
  ⟨fun h => h.eq_one_of_self_two, fun h => h ▸ isBraidInsertion_self_of_isBentBraid_nil hγ⟩

end Insertion

/-! ### String links -/

section StringLinks

/-- Example (links with arcs). In the thickened plane, for one of its orientations, the vertical
string link on `n` strings is related by every pure braid `b` to the string link that follows
the geometric braid of a word of `b` at the heights between `1 / 2` and `3 / 4`, where the point
of the strand at the height `z` of the box is at the height `1 / 2 + arctan z / π`, and is
vertical elsewhere: the braid is inserted into arcs, which keep their directions outside. -/
theorem exists_isRelatedByBraid_stringLink :
    ∃ o : Manifold.Orientation ((𝓡 2).prod (𝓡∂ 1))
        (EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1),
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (b : Braid.PureBraidGroup n),
        Braid.BraidGroup.mk n (FreeGroup.mk w) = b →
        ∃ γ γ' : Link ((𝓡 2).prod (𝓡∂ 1)) (EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1)
            (slabPattern n) 0,
          (∀ k t, γ.arc k t = (!₂[(k.val : ℝ), 0], t)) ∧
          (∀ k (t : Set.Icc (0 : ℝ) 1), (t : ℝ) ≤ 1 / 2 ∨ 3 / 4 ≤ (t : ℝ) →
            γ'.arc k t = (!₂[(k.val : ℝ), 0], t)) ∧
          (∀ k (t : Set.Icc (0 : ℝ) 1) (z : ℝ), (t : ℝ) = 1 / 2 + Real.arctan z / Real.pi →
            γ'.arc k t = (!₂[(Braid.strand w k (w.length * (1 - z))).re,
              (Braid.strand w k (w.length * (1 - z))).im], t)) ∧
          γ.IsRelatedByBraid o γ' b ∧ γ.IsBraidInsertion o γ' b := by
  obtain ⟨o, ho⟩ := exists_preserves_slabMap
  refine ⟨o, fun n w b hb => ?_⟩
  have hw := strandPerm_eq_one_of_mk_eq hb
  refine ⟨braidStringLink [] Braid.strandPerm_nil, braidStringLink w hw, braidStringLink_nil_arc,
    fun k t ht => ?_, fun k t z hz => ?_,
    (isBraidInsertion_braidStringLink ho hb hw).isRelatedByBraid,
    isBraidInsertion_braidStringLink ho hb hw⟩
  · rw [braidStringLink_arc, slabStrand_of_outside hw k t.2.1 t.2.2 ht]
  · have hpi := Real.pi_pos
    have h : Real.tan (Real.pi * ((t : ℝ) - 1 / 2)) = z := by
      rw [hz, show Real.pi * (1 / 2 + Real.arctan z / Real.pi - 1 / 2) = Real.arctan z by
        field_simp; ring, Real.tan_arctan]
    rw [braidStringLink_arc, slabStrand, h]

/-- Value (links with arcs). A string link in the thickened plane is obtained from itself by the
insertion of the braid without change: for one orientation the vertical string link on `n`
strings is related to itself by the trivial pure braid on `n` strands, and on two strands it is
obtained from itself by the insertion of no other braid. -/
theorem exists_isRelatedByBraid_stringLink_self :
    ∃ o : Manifold.Orientation ((𝓡 2).prod (𝓡∂ 1))
        (EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1),
      (∀ n, (braidStringLink ([] : List (Fin (n - 1) × Bool))
          Braid.strandPerm_nil).IsRelatedByBraid o
        (braidStringLink [] Braid.strandPerm_nil) (1 : Braid.PureBraidGroup n)) ∧
      ∀ b : Braid.PureBraidGroup 2, (braidStringLink ([] : List (Fin (2 - 1) × Bool))
          Braid.strandPerm_nil).IsBraidInsertion o (braidStringLink [] Braid.strandPerm_nil) b ↔
        b = 1 := by
  obtain ⟨o, ho⟩ := exists_preserves_slabMap
  refine ⟨o, fun n => (isBraidInsertion_braidStringLink ho rfl _).isRelatedByBraid,
    fun b => ⟨fun h => h.eq_one_of_self_two, ?_⟩⟩
  rintro rfl
  exact isBraidInsertion_braidStringLink ho rfl _

end StringLinks

/-! ### Two copies of space -/

section Sum

/-- The knot `t ↦ (cos t, sin 2t, sin t)` in the first of two copies of Euclidean `3`-space, as
a link without arcs in their disjoint union. -/
noncomputable def inlKnot :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))
      (fun e : Fin 0 × Bool => e.1.elim0) 1 :=
  Link.ofLink (linkInl (M' := EuclideanSpace ℝ (Fin 3)) (figureEightKnot 1 one_ne_zero).toLink)

/-- The knot `t ↦ (cos t, sin 2t, sin t)` in the second of two copies of Euclidean `3`-space. -/
noncomputable def inrKnot :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))
      (fun e : Fin 0 × Bool => e.1.elim0) 1 :=
  Link.ofLink (linkInr (M := EuclideanSpace ℝ (Fin 3)) (figureEightKnot 1 one_ne_zero).toLink)

/-- The points of the fixture `inlKnot`. -/
theorem inlKnot_apply (t : ℝ) :
    inlKnot.toFun 0 t = Sum.inl !₂[Real.cos t, Real.sin (2 * t), Real.sin t] :=
  congrArg Sum.inl (figureEightKnot_one_toFun t)

/-- The points of the fixture `inrKnot`. -/
theorem inrKnot_apply (t : ℝ) :
    inrKnot.toFun 0 t = Sum.inr !₂[Real.cos t, Real.sin (2 * t), Real.sin t] :=
  congrArg Sum.inr (figureEightKnot_one_toFun t)

/-- Non-example in a 3-manifold, for every braid. In the disjoint union of two copies of
Euclidean `3`-space, a knot in the first copy and the same knot in the second copy are links of
one pattern that are related by no pure braid, on any number of strands and for any orientation.
A link and a link obtained from it by the insertion of a pure braid share a point, and an
ambient isotopy keeps each of the two knots in its copy of space. -/
theorem not_isRelatedByBraid_inlKnot_inrKnot
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)))
    {n : ℕ} (b : Braid.PureBraidGroup n) : ¬ inlKnot.IsRelatedByBraid o inrKnot b := by
  rintro ⟨γ₀, γ₀', h, h', hins⟩
  obtain ⟨s, t, e⟩ := hins.exists_circle_eq 0
  have hl : (γ₀.toFun 0 t).isLeft = true := by
    by_contra hr
    exact not_curveHomotopic_of_isLeft_of_isRight (Sum.inr (0, t)) rfl
      (by simpa using hr) h.curveHomotopic
  have hr : (γ₀'.toFun 0 s).isRight = true := by
    by_contra hl'
    exact not_curveHomotopic_of_isLeft_of_isRight (Sum.inr (0, s))
      (by simpa using hl') rfl h'.curveHomotopic.symm
  rw [e] at hr
  cases hx : γ₀.toFun 0 t <;> simp [hx] at hl hr

end Sum

/-! ### Space without a line -/

section OffAxis

/-- Non-example in a connected 3-manifold, for every braid. Space without the vertical axis is
connected. There the unit circle around the axis, `t ↦ (cos t, sin t, 0)`, and the unit circle
beside the axis, `t ↦ (3 + cos t, sin t, 0)`, are related by no pure braid, on any number of
strands and for any orientation: the first circle goes once around the axis and the second does
not, and neither the insertion of a pure braid, which changes a link inside a cylinder only,
nor an ambient isotopy changes how often a closed component goes around the axis. -/
theorem not_isRelatedByBraid_roundCircle_sideCircle :
    ConnectedSpace offAxis ∧
      (∀ t, ((roundCircle.toFun 0 t : offAxis) : EuclideanSpace ℝ (Fin 3)) =
        !₂[Real.cos t, Real.sin t, 0]) ∧
      (∀ t, ((sideCircle.toFun 0 t : offAxis) : EuclideanSpace ℝ (Fin 3)) =
        !₂[3 + Real.cos t, Real.sin t, 0]) ∧
      ∀ (o : Manifold.Orientation (𝓡 3) offAxis) (n : ℕ) (b : Braid.PureBraidGroup n),
        ¬ roundCircle.IsRelatedByBraid o sideCircle b :=
  ⟨inferInstance, roundCircle_apply, sideCircle_apply,
    fun o _ b => Clasper.not_isRelatedByBraid_roundCircle_sideCircle o b⟩

end OffAxis

/-! ### The plane -/

section Plane

/-- Non-example. In the plane no two links are related by a pure braid, not even a link and
itself: the cylinder does not embed. -/
theorem not_isRelatedByBraid_plane {a c n : ℕ} {P : Fin a × Bool → EuclideanSpace ℝ (Fin 2)}
    (b : Braid.PureBraidGroup n) (γ γ' : Link (𝓡 2) (EuclideanSpace ℝ (Fin 2)) P c) :
    ¬ γ.IsRelatedByBraid (Manifold.Orientation.euclidean 2) γ' b := by
  intro h
  have h3 := h.finrank_eq
  rw [finrank_euclideanSpace_fin] at h3
  exact absurd h3 (by norm_num)

end Plane

end PureBraidSanity

end Link

end Clasper
