/-
Tests for the second Kirby move, the handle slide.
-/
import Canon.Kirby.BlowUp.Sanity
import Canon.Kirby.HandleSlide.Sanity
import Canon.Kirby.SecondMove

/-!
# Tests for `KirbyCalculus.IsSecondMove`

* Link with `Kirby.IsHandleSlide`, through which the relation is defined.
* Examples: in the complex Hopf link with framings `k` and `a`, sliding the second circle over
  the first one gives the framing `a + k + 2`, for instance `1`, `4` from `1`, `1`; the same
  slide beside a third circle, which stays in its place; handle addition and handle subtraction
  of one framed link, the Hopf link with framings `0` and `a`, with the framings `a + 2` and
  `a - 2`.
* Non-examples: a framed knot admits no handle slide; a framed link and itself; handle addition
  with the framing of handle subtraction; the band sum with a push-off that is not the one along
  the framing; a link in which the component that is slid over has been replaced; an insertion
  or a deletion of a component, which is the first Kirby move.
* Properties: the move keeps the number of components and needs two of them; all components but
  one are kept with their framings and the new one has the framing `n₁ + n₂ ± 2 lk(K₁, K₂)`; on
  the Hopf link the framing is forced; the move depends neither on the orientations of the
  components nor on the labelling of the new link; it keeps the determinant of the linking
  matrix and the values of its linking form.
-/

namespace KirbyCalculus

open scoped Manifold ContDiff
open Metric Kirby

variable {m n : ℕ}

/-! ### The link with the relation of the theorem library -/

/-- The relation is the handle slide `Kirby.IsHandleSlide` between framed links. -/
theorem isSecondMove_iff_isHandleSlide
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsSecondMove L L' ↔ IsHandleSlide L L' :=
  Iff.rfl

/-! ### Examples -/

/-- Sliding the second circle of the complex Hopf link, with framing `a`, over the first circle,
with framing `k`, is a handle slide: the new component has the framing `a + k + 2`, the two
circles having linking number `1`. -/
theorem isSecondMove_hopfSlide (a k : ℤ) :
    IsSecondMove (⟨complexHopf, ![k, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide k, ![k, a + k + 2]⟩ :=
  isHandleSlide_hopfSlide a k

/-- From the framings `1`, `1` the slide gives the framings `1`, `1 + 1 + 2 = 4`. -/
theorem isSecondMove_hopfSlide_one :
    IsSecondMove (⟨complexHopf, ![1, 1]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide 1, ![1, 4]⟩ :=
  isHandleSlide_hopfSlide_one

/-- The slide beside a third circle: in the complex Hopf link with a third circle, with the
framings `k`, `a`, `c`, sliding the second circle over the first one gives the framings `k`,
`a + k + 2`, `c`, the first and the third circle staying in their places. -/
theorem isSecondMove_tripleSlide (a c k : ℤ) :
    IsSecondMove (⟨tripleHopf, ![k, a, c]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
      ⟨tripleSlide k, ![k, a + k + 2, c]⟩ :=
  (isHandleSlideAt_tripleSlide a c k).isHandleSlide

/-- Handle addition and handle subtraction: the complex Hopf link with the framings `0` and `a`
has a slide that gives the new component the framing `a + 0 + 2` and, along the mirror image of
the band, one that gives it the framing `a + 0 - 2`. -/
theorem isSecondMove_complexHopf_add_two_sub_two (a : ℤ) :
    IsSecondMove (⟨complexHopf, ![0, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide 0, ![0, a + 2]⟩ ∧
    IsSecondMove (⟨complexHopf, ![0, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlideMirror, ![0, a - 2]⟩ :=
  isHandleSlide_complexHopf_add_two_sub_two a

/-! ### Non-examples -/

/-- A framed knot admits no handle slide: the move needs two different components. -/
theorem not_isSecondMove_of_one
    (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ¬ IsSecondMove K L' :=
  not_isHandleSlide_of_one K

/-- No framed link arises from itself by a handle slide. -/
theorem not_isSecondMove_self
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ¬ IsSecondMove L L :=
  not_isHandleSlide_self L

/-- Handle addition is not handle subtraction: the Hopf slide from the framings `1`, `1`, which
gives the new component the framing `1 + 1 + 2 = 4`, is not a handle slide when the new
component is given the framing `1 + 1 - 2 = 0`. -/
theorem not_isSecondMove_hopfSlide_zero :
    ¬ IsSecondMove (⟨complexHopf, ![1, 1]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide 1, ![1, 0]⟩ :=
  not_isHandleSlide_hopfSlide_zero

/-- The push-off is the one along the framing: in `Kirby.hopfSlide 1` the second circle is
joined to a push-off of the first circle that has linking number `1` with it, and this link is
not a handle slide of the Hopf link whose first circle has the framing `0`, whatever framings
it is given. -/
theorem not_isSecondMove_hopfSlide_one_of_zero (a : ℤ) (f : Fin 2 → ℤ) :
    ¬ IsSecondMove (⟨complexHopf, ![0, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide 1, f⟩ :=
  not_isHandleSlide_hopfSlide_one_of_zero a f

/-- The component that is slid over stays in its place: the link `Kirby.strayHopfSlide k`, in
which it has been replaced by another circle, is not a handle slide of the Hopf link, whatever
the framings. -/
theorem not_isSecondMove_strayHopfSlide (a k : ℤ) (f : Fin 2 → ℤ) :
    ¬ IsSecondMove (⟨complexHopf, ![k, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨strayHopfSlide k, f⟩ :=
  not_isHandleSlide_strayHopfSlide a k f

/-- The second move is not the first one: the insertion or the deletion of an unknotted,
unlinked component with framing `±1` is never a handle slide. -/
theorem not_isSecondMove_of_isStabilization
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsStabilization L L') : ¬ IsSecondMove L L' := fun h' => by
  have h1 := isStabilization_card L L' h
  have h2 := IsHandleSlide.card_eq h'
  omega

/-! ### Properties -/

/-- A handle slide keeps the number of components. -/
theorem IsSecondMove.card_eq
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsSecondMove L L') : m = n :=
  IsHandleSlide.card_eq h

/-- A handle slide needs two components. -/
theorem IsSecondMove.two_le
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsSecondMove L L') : 2 ≤ m :=
  IsHandleSlide.two_le h

/-- What is kept and what changes.  The components of `L'` are matched with those of `L` so
that, for two different components `K₁ = L_i` and `K₂ = L_j`, every component other than `K₁`
is a component of `L'` with the same parametrization and the same framing, and the component
matched with `K₁` has the framing `n₁ + n₂ + 2 lk(K₁, K₂)` or `n₁ + n₂ - 2 lk(K₁, K₂)`, the
linking number being that of the components with the orientations they have in `L`. -/
theorem IsSecondMove.exists_framing
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsSecondMove L L') :
    ∃ (e : Fin m ≃ Fin n) (i j : Fin m), i ≠ j ∧
      (∀ k, k ≠ i → L'.toLink (e k) = L.toLink k ∧ L'.framing (e k) = L.framing k) ∧
      (L'.framing (e i) = L.framing i + L.framing j + 2 * L.toLink.sphereLinkingNumber i j ∨
        L'.framing (e i) =
          L.framing i + L.framing j - 2 * L.toLink.sphereLinkingNumber i j) := by
  obtain ⟨e, i, j, h⟩ := h
  exact ⟨e, i, j, h.1, h.2.1, h.framing_eq_add_or_sub⟩

/-- The sign of the framing formula is not free.  If the circle of the Hopf link that is slid
over has a framing `k ≠ 0`, the link `Kirby.hopfSlide k` with the framings `k`, `x` is a handle
slide of the Hopf link with the framings `k`, `a` exactly when `x = a + k + 2`. -/
theorem isSecondMove_hopfSlide_iff {k : ℤ} (hk : k ≠ 0) (a x : ℤ) :
    IsSecondMove (⟨complexHopf, ![k, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide k, ![k, x]⟩ ↔ x = a + k + 2 :=
  isHandleSlide_hopfSlide_iff hk a x

/-- Every handle slide of the complex Hopf link with the framings `k` and `a` gives a framed
link with the framing `a + k + 2` or `a + k - 2` on one component and the framing `k` or `a` on
the other one. -/
theorem exists_framing_of_isSecondMove_complexHopf (a k : ℤ)
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : IsSecondMove (⟨complexHopf, ![k, a]⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) L') :
    ∃ x y : Fin 2, x ≠ y ∧ (L'.framing x = a + k + 2 ∨ L'.framing x = a + k - 2) ∧
      (L'.framing y = k ∨ L'.framing y = a) :=
  exists_framing_of_isHandleSlide_complexHopf a k h

/-- The move does not depend on the orientations of the components: after reversing any
components of `L`, the link `L'` with the matching components reversed still arises by a handle
slide, with the same framings. -/
theorem IsSecondMove.reorient
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsSecondMove L L') (δ : Fin m → Bool) :
    ∃ δ' : Fin n → Bool, IsSecondMove (⟨L.toLink.reorient δ, L.framing⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      ⟨L'.toLink.reorient δ', L'.framing⟩ :=
  IsHandleSlide.reorient h δ

/-- The move does not depend on the labelling of the new link: `L'` with its components and
their framings relabelled by a permutation still arises from `L` by a handle slide. -/
theorem IsSecondMove.reindex
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsSecondMove L L') (σ : Equiv.Perm (Fin n)) :
    IsSecondMove L (⟨L'.toLink.reindex σ, L'.framing ∘ σ⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :=
  IsHandleSlide.reindex h σ

/-- A handle slide keeps the determinant of the linking matrix, the matrix of the linking
numbers of the components with the framings on the diagonal. -/
theorem IsSecondMove.det_linkingMatrix_eq
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsSecondMove L L') :
    (L'.toLink.linkingMatrix L'.framing).det = (L.toLink.linkingMatrix L.framing).det :=
  IsHandleSlide.det_linkingMatrix_eq h

/-- A handle slide keeps the values of the linking form of the linking matrix. -/
theorem IsSecondMove.linkingFormValues_eq
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsSecondMove L L') :
    (L'.toLink.linkingMatrix L'.framing).linkingFormValues =
      (L.toLink.linkingMatrix L.framing).linkingFormValues :=
  IsHandleSlide.linkingFormValues_eq h

end KirbyCalculus
