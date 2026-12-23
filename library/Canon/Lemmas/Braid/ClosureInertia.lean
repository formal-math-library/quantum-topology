/-
The inertia of the linking matrix of a braid word and of its framed closures.
-/
import Canon.Lemmas.Braid.ClosureSurgeryBasic
import Canon.Lemmas.Knot.LinkingInertia
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.ReshetikhinTuraev.ClosedBraidLinking

/-!
# The linking matrix of a word and of its framed closure

The linking matrix of a braid word is the linking matrix of every framed closure of the word,
the components being matched with the cycles of the word.  So the numbers of positive and of
negative eigenvalues of the linking matrix of a word are invariants of the framed closure up to
isotopy, and they do not change under a handle slide.

## Main results

* `Braid.IsFramedClosure.linkingMatrix_apply`: the linking matrix of a framed closure.
* `Braid.IsFramedClosure.posInertia_eq_of_isotopic`,
  `Braid.IsFramedClosure.negInertia_eq_of_isotopic`: words with isotopic framed closures.
* `Braid.IsFramedClosure.posInertia_eq_of_isHandleSlide`,
  `Braid.IsFramedClosure.negInertia_eq_of_isHandleSlide`: words whose framed closures differ by
  a handle slide.
-/

open scoped Manifold ContDiff

namespace Braid

variable {n n' m m' : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}
  {e : Fin m → ReshetikhinTuraev.Component w} {e' : Fin m' → ReshetikhinTuraev.Component w'}

/-- **The linking matrix of a framed closure is the linking matrix of the word**: the framings
are the diagonal entries and the linking numbers in the 3-sphere the other entries. -/
theorem IsFramedClosure.linkingMatrix_apply (h : IsFramedClosure w L e) (a b : Fin m) :
    L.toLink.linkingMatrix L.framing a b = ReshetikhinTuraev.linkingMatrix w (e a) (e b) := by
  obtain ⟨f, L₀, hf, hiso, he, hfr⟩ := h
  change (if a = b then L.framing a else L.toLink.sphereLinkingNumber a b) = _
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, hfr a]
  · rw [if_neg hab, Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso a b,
      ReshetikhinTuraev.linkingNumber_eq_linkingMatrix hf hab, he a, he b]

/-- The number of positive eigenvalues of the linking matrix of a word is that of the linking
matrix of its framed closure. -/
theorem IsFramedClosure.posInertia_linkingMatrix (h : IsFramedClosure w L e) :
    ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia =
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia :=
  (Matrix.posInertia_map_intCast_eq_of_equiv (Equiv.ofBijective e h.bijective) _ _ fun a b =>
    h.linkingMatrix_apply a b).symm

/-- The number of negative eigenvalues of the linking matrix of a word is that of the linking
matrix of its framed closure. -/
theorem IsFramedClosure.negInertia_linkingMatrix (h : IsFramedClosure w L e) :
    ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia =
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia :=
  (Matrix.negInertia_map_intCast_eq_of_equiv (Equiv.ofBijective e h.bijective) _ _ fun a b =>
    h.linkingMatrix_apply a b).symm

/-- Two words whose framed closures are isotopic, after a relabelling of the components and a
reversal of some of them, have linking matrices with the same number of positive
eigenvalues. -/
theorem IsFramedClosure.posInertia_eq_of_isotopic (h : IsFramedClosure w L e)
    (h' : IsFramedClosure w' L' e') (hiso : L.IsotopicB L') :
    ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia =
      ((ReshetikhinTuraev.linkingMatrix w').map (Int.cast : ℤ → ℝ)).posInertia := by
  rw [h.posInertia_linkingMatrix, h'.posInertia_linkingMatrix, hiso.posInertia_linkingMatrix_eq]

/-- Two words whose framed closures are isotopic, after a relabelling of the components and a
reversal of some of them, have linking matrices with the same number of negative
eigenvalues. -/
theorem IsFramedClosure.negInertia_eq_of_isotopic (h : IsFramedClosure w L e)
    (h' : IsFramedClosure w' L' e') (hiso : L.IsotopicB L') :
    ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia =
      ((ReshetikhinTuraev.linkingMatrix w').map (Int.cast : ℤ → ℝ)).negInertia := by
  rw [h.negInertia_linkingMatrix, h'.negInertia_linkingMatrix, hiso.negInertia_linkingMatrix_eq]

/-- Two words whose framed closures differ by a handle slide have linking matrices with the
same number of positive eigenvalues. -/
theorem IsFramedClosure.posInertia_eq_of_isHandleSlide (h : IsFramedClosure w L e)
    (h' : IsFramedClosure w' L' e') (hs : Kirby.IsHandleSlide L L') :
    ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia =
      ((ReshetikhinTuraev.linkingMatrix w').map (Int.cast : ℤ → ℝ)).posInertia := by
  rw [h.posInertia_linkingMatrix, h'.posInertia_linkingMatrix, hs.posInertia_linkingMatrix_eq]

/-- Two words whose framed closures differ by a handle slide have linking matrices with the
same number of negative eigenvalues. -/
theorem IsFramedClosure.negInertia_eq_of_isHandleSlide (h : IsFramedClosure w L e)
    (h' : IsFramedClosure w' L' e') (hs : Kirby.IsHandleSlide L L') :
    ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia =
      ((ReshetikhinTuraev.linkingMatrix w').map (Int.cast : ℤ → ℝ)).negInertia := by
  rw [h.negInertia_linkingMatrix, h'.negInertia_linkingMatrix, hs.negInertia_linkingMatrix_eq]

end Braid
