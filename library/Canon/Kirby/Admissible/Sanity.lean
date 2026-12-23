/-
Tests for admissible framed links.
-/
import Canon.Kirby.Admissible
import Canon.Kirby.BlowUp.Sanity
import Canon.Knot.LinkingNumber.Sanity
import Canon.Knot.Torus
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Tests for `DehnSurgery.IsAdmissible`

* Examples: a framed knot is admissible exactly when its framing is `±1`, for instance a trefoil
  with framing `-1`; a standard trivial link is admissible exactly when all its framings are
  `±1`; the empty link is admissible.
* Non-examples: the Hopf link, whatever its framings, since its two circles have linking number
  `1`; the unknot with framing `0`; the great circle with its `k` times twisted parallel for
  `k ≠ 0`; the trivial link with two components and framings `1` and `0`.
* Properties: a framed link is admissible exactly when its linking matrix is diagonal with
  entries `±1`; then the determinant of the linking matrix is `±1`; admissibility does not
  depend on the orientations and the labelling of the components and is kept by an isotopy of
  framed links; adding an unknotted component with framing `±1` that is unlinked from the
  others to an admissible framed link gives an admissible framed link.
-/

namespace DehnSurgery

open scoped Manifold ContDiff
open Metric

variable {m n : ℕ}

/-! ### Examples -/

/-- The first clause of `IsAdmissible` is the library's notion of an algebraically split link
(`Knot.Link.IsAlgebraicallySplit`): a framed link is admissible exactly when its link is
algebraically split and every framing is `1` or `-1`. -/
theorem isAdmissible_iff_isAlgebraicallySplit
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsAdmissible L ↔
      L.toLink.IsAlgebraicallySplit ∧ ∀ i, L.framing i = 1 ∨ L.framing i = -1 :=
  Iff.rfl

/-- A framed knot is admissible exactly when its framing is `1` or `-1`: a link with one
component is algebraically split. -/
theorem isAdmissible_knot_iff
    (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsAdmissible K ↔ K.framing 0 = 1 ∨ K.framing 0 = -1 := by
  constructor
  · exact fun h => h.2 0
  · intro h
    refine ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    exact h

/-- The torus knot `T(2, 3)`, a trefoil, with framing `-1` is admissible. -/
theorem isAdmissible_torusKnot_two_three :
    IsAdmissible (⟨Knot.torusKnot 2 3 (by decide), ![-1]⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :=
  (isAdmissible_knot_iff _).2 (Or.inr rfl)

/-- The standard unknot with framing `a` is admissible exactly when `a` is `1` or `-1`. -/
theorem isAdmissible_toSphere_unknot_iff (a : ℤ) :
    IsAdmissible (Knot.IntFramedLink.toSphere ⟨Knot.unknot, fun _ => a⟩) ↔ a = 1 ∨ a = -1 :=
  isAdmissible_knot_iff _

/-- The standard trivial link with `t` components and framings `g₁, …, g_t` is admissible
exactly when every `g_i` is `1` or `-1`. -/
theorem isAdmissible_toSphere_unlink_iff (t : ℕ) (g : Fin t → ℤ) :
    IsAdmissible (Knot.IntFramedLink.toSphere ⟨Knot.unlink t, g⟩) ↔ ∀ i, g i = 1 ∨ g i = -1 := by
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨(Knot.Link.isAlgebraicallySplit_toSphere _).2
      fun i j _ => Knot.Link.linkingNumber_unlink t i j, h⟩

/-- The empty link is admissible. -/
theorem isAdmissible_empty
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    IsAdmissible L :=
  ⟨fun i => i.elim0, fun i => i.elim0⟩

/-! ### Non-examples -/

/-- The Hopf link is not admissible, whatever its framings: its two circles have linking number
`1`. -/
theorem not_isAdmissible_complexHopf (f : Fin 2 → ℤ) :
    ¬ IsAdmissible (⟨Kirby.complexHopf, f⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) := by
  intro h
  have h1 := h.1 0 1 (by decide)
  rw [Kirby.sphereLinkingNumber_complexHopf] at h1
  exact absurd h1 one_ne_zero

/-- The standard unknot with framing `0` is not admissible. -/
theorem not_isAdmissible_toSphere_unknot_zero :
    ¬ IsAdmissible (Knot.IntFramedLink.toSphere ⟨Knot.unknot, fun _ => 0⟩) := by
  rw [isAdmissible_toSphere_unknot_iff]
  norm_num

/-- The trivial link with two components and the framings `1` and `0` is algebraically split
but not admissible. -/
theorem not_isAdmissible_toSphere_unlink_one_zero :
    (Knot.unlink 2).toSphere.IsAlgebraicallySplit ∧
      ¬ IsAdmissible (Knot.IntFramedLink.toSphere ⟨Knot.unlink 2, ![1, 0]⟩) := by
  refine ⟨(Knot.Link.isAlgebraicallySplit_toSphere _).2
    fun i j _ => Knot.Link.linkingNumber_unlink 2 i j, fun h => ?_⟩
  have h1 := (isAdmissible_toSphere_unlink_iff 2 ![1, 0]).1 h 1
  simp at h1

/-- The great circle together with its `k` times twisted parallel, whose linking number with it
is `k`, with framings `f₀` and `f₁`: the link is admissible exactly when `k = 0` and both
framings are `±1`. -/
theorem isAdmissible_corePair_tube_iff (k : ℤ) (f : Fin 2 → ℤ) :
    IsAdmissible (⟨(Knot.SphereTube.tube k).corePair 0, f⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) ↔
      k = 0 ∧ ∀ i, f i = 1 ∨ f i = -1 := by
  rw [isAdmissible_iff_isAlgebraicallySplit,
    Knot.LinkingNumberSanity.isAlgebraicallySplit_corePair_tube_iff]

/-! ### Properties -/

section Properties

variable {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The linking matrix of an admissible framed link is diagonal. -/
theorem IsAdmissible.linkingMatrix_eq (h : IsAdmissible L) :
    L.toLink.linkingMatrix L.framing = Matrix.diagonal L.framing :=
  (Knot.Link.isAlgebraicallySplit_iff_linkingMatrix _ _).1 h.1

/-- A framed link is admissible exactly when its linking matrix, the matrix of the linking
numbers of its components with the framings on the diagonal, is a diagonal matrix with entries
`1` and `-1`. -/
theorem isAdmissible_iff_linkingMatrix :
    IsAdmissible L ↔ ∃ d : Fin m → ℤ, (∀ i, d i = 1 ∨ d i = -1) ∧
      L.toLink.linkingMatrix L.framing = Matrix.diagonal d := by
  constructor
  · exact fun h => ⟨L.framing, h.2, h.linkingMatrix_eq⟩
  · rintro ⟨d, hd, hM⟩
    have hfr : L.framing = d := by
      funext i
      rw [← Knot.Link.linkingMatrix_apply_self L.toLink L.framing i, hM,
        Matrix.diagonal_apply_eq]
    rw [← hfr] at hM hd
    exact ⟨(Knot.Link.isAlgebraicallySplit_iff_linkingMatrix _ _).2 hM, hd⟩

/-- The determinant of the linking matrix of an admissible framed link is `1` or `-1`. -/
theorem IsAdmissible.natAbs_det_linkingMatrix (h : IsAdmissible L) :
    (L.toLink.linkingMatrix L.framing).det.natAbs = 1 := by
  rw [h.linkingMatrix_eq, Matrix.det_diagonal]
  refine Int.isUnit_iff_natAbs_eq.1 ((IsUnit.prod_univ_iff).2 fun i => ?_)
  rcases h.2 i with hi | hi <;> rw [hi]
  · exact isUnit_one
  · exact isUnit_one.neg

/-- Reversing some components of a framed link does not change whether it is admissible. -/
theorem isAdmissible_reorient (ε : Fin m → Bool) :
    IsAdmissible (⟨L.toLink.reorient ε, L.framing⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) ↔ IsAdmissible L := by
  rw [isAdmissible_iff_isAlgebraicallySplit, isAdmissible_iff_isAlgebraicallySplit,
    Knot.Link.isAlgebraicallySplit_reorient]

/-- Admissibility is kept by an isotopy of framed links, which may relabel the components and
reverse some of them. -/
theorem IsAdmissible.of_isotopicB (hL : IsAdmissible L) (h : L.IsotopicB L') :
    IsAdmissible L' := by
  obtain ⟨e, ε, hiso, hf⟩ := h
  refine (isAdmissible_iff_isAlgebraicallySplit L').2
    ⟨?_, fun j => by rw [hf j]; exact hL.2 (e j)⟩
  rw [← Knot.Link.IsotopicB.isAlgebraicallySplit_iff hiso,
    Knot.Link.isAlgebraicallySplit_reorient]
  intro a b hab
  rw [Knot.Link.sphereLinkingNumber_sublink]
  exact hL.1 _ _ fun h' => hab (e.injective h')

/-- Adding to an admissible framed link an unknotted component with framing `±1` that is
unlinked from the other components (`Kirby.IsBlowUp`) gives an admissible framed link. -/
theorem IsAdmissible.of_isBlowUp (hL : IsAdmissible L) (h : Kirby.IsBlowUp L L') :
    IsAdmissible L' := by
  obtain ⟨k, ι, hι, hsub, hfr, hk, hsplit⟩ := h
  have hmem : ∀ j, j ≠ k → ∃ i, ι i = j := fun j hj => by
    have : j ∈ Set.range ι := by rw [hι]; exact hj
    exact this
  refine ⟨fun a b hab => ?_, fun j => ?_⟩
  · by_cases hb : b = k
    · rw [hb]
      exact Kirby.IsSplitUnknot.sphereLinkingNumber_eq_zero hsplit a
    · by_cases ha : a = k
      · rw [ha, Knot.Link.sphereLinkingNumber_symm]
        exact Kirby.IsSplitUnknot.sphereLinkingNumber_eq_zero hsplit b
      · obtain ⟨a', rfl⟩ := hmem a ha
        obtain ⟨b', rfl⟩ := hmem b hb
        rw [← Knot.Link.sphereLinkingNumber_sublink, hsub]
        exact hL.1 a' b' fun h' => hab (congrArg ι h')
  · by_cases hj : j = k
    · rw [hj]
      exact hk
    · obtain ⟨i, rfl⟩ := hmem j hj
      rw [hfr]
      exact hL.2 i

end Properties

end DehnSurgery
