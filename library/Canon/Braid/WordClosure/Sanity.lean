import Canon.Braid.WordClosure
import Canon.Braid.Closure.Sanity

/-!
# Tests for the closure of a braid word

* Examples: the unknot is the closure of the empty word on one strand and of the words `σ₀`,
  `σ₀⁻¹` on two strands; the left trefoil is the closure of `σ₀⁻¹ σ₀⁻¹ σ₀⁻¹` and the right
  trefoil of `σ₀ σ₀ σ₀`; the figure-eight knot is the closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three
  strands, and the closures of this word are exactly the knots isotopic to it; the closure of
  the empty word on no strand is the empty link.
* Non-examples: the unknot is not the closure of `σ₀⁻¹ σ₀⁻¹ σ₀⁻¹`, the left trefoil is not the
  closure of the empty word on one strand, and no knot is the closure of the empty word on two
  strands.
* The closure is the link type of the model curve of the word, the geometric braid of the word
  wrapped around an axis; every word has a closure, it is unique up to equivalence of oriented
  links, and it has as many components as the permutation of the word has cycles.
* The closures of a braid are the closures of the words that represent it, and two words for one
  braid have the same closures; inverting every letter gives the mirror image.
-/

namespace Braid

namespace WordClosureSanity

open scoped Manifold

open ClosedBraid ClosureSanity

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-! ### Examples -/

/-- Example. The unknot is the closure of the empty word on one strand. -/
theorem isWordClosure_nil_unknot :
    IsWordClosure ([] : List (Fin (1 - 1) × Bool)) Knot.unknot :=
  isClosure_mk_of_isClosedBraid ClosureSanity.isClosedBraid_nil_unknot

/-- Example, and the sign of the crossings. The left trefoil is the closure of the word
`σ₀⁻¹ σ₀⁻¹ σ₀⁻¹` on two strands. -/
theorem isWordClosure_leftTrefoil :
    IsWordClosure ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool))
      Knot.leftTrefoil := by
  have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), false), (0, false), (0, false)] :
      FreeGroup (Fin (2 - 1))) = (FreeGroup.of 0)⁻¹ ^ 3 := rfl
  rw [IsWordClosure, h1, map_pow, map_inv, BraidGroup.mk_of]
  exact isClosure_inv_cube_leftTrefoil

/-- Example. The right trefoil is the closure of the word `σ₀ σ₀ σ₀` on two strands. -/
theorem isWordClosure_rightTrefoil :
    IsWordClosure ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool))
      Knot.rightTrefoil := by
  have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
      FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
  rw [IsWordClosure, h1, map_pow, BraidGroup.mk_of]
  exact isClosure_cube_rightTrefoil

/-- **The figure-eight knot as a closed braid**: it is the closure of the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`
on three strands, and also of the word `σ₀⁻¹ σ₁ σ₀⁻¹ σ₁`. -/
theorem isWordClosure_figureEight :
    IsWordClosure ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))
        Knot.figureEight ∧
      IsWordClosure ([(0, false), (1, true), (0, false), (1, true)] : List (Fin (3 - 1) × Bool))
        Knot.figureEight := by
  refine ⟨?_, ?_⟩
  · rw [IsWordClosure, mk_figureEightWord]
    exact ClosureSanity.isClosure_figureEight
  · rw [IsWordClosure, mk_figureEightWord_inv]
    exact ClosureSanity.isClosure_figureEight_inv

/-- Value. The closures of the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands are exactly the knots
isotopic to the figure-eight knot. -/
theorem isWordClosure_iff_isotopic_figureEight
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsWordClosure ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool)) K ↔
      K.IsotopicB Knot.figureEight := by
  rw [IsWordClosure, mk_figureEightWord]
  exact isClosure_iff_isotopic_figureEight

/-- Example. The unknot is the closure of the one-letter words `σ₀` and `σ₀⁻¹` on two strands. -/
theorem isWordClosure_singleton_unknot (b : Bool) :
    IsWordClosure ([(0, b)] : List (Fin (2 - 1) × Bool)) Knot.unknot := by
  have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), true)] : FreeGroup (Fin (2 - 1))) =
      FreeGroup.of 0 := rfl
  have h2 : (FreeGroup.mk [((0 : Fin (2 - 1)), false)] : FreeGroup (Fin (2 - 1))) =
      (FreeGroup.of 0)⁻¹ := rfl
  cases b
  · rw [IsWordClosure, h2, map_inv, BraidGroup.mk_of]
    exact isClosure_σ_unknot.2
  · rw [IsWordClosure, h1, BraidGroup.mk_of]
    exact isClosure_σ_unknot.1

/-- **No strand**: the closure of the empty word on `0` strands is the empty link. -/
theorem isWordClosure_nil_zero
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0) :
    IsWordClosure ([] : List (Fin (0 - 1) × Bool)) L := by
  obtain ⟨m, L', h⟩ := exists_isClosedBraid_of_word ([] : List (Fin (0 - 1) × Bool))
  have hm := (isClosure_mk_of_isClosedBraid h).card_eq
  have h0 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
      (BraidGroup.toPerm 0 (BraidGroup.mk 0 (FreeGroup.mk []))))) = 0 := by
    rw [Nat.card_eq_zero]
    exact Or.inl ⟨fun q => q.inductionOn fun k => k.elim0⟩
  rw [h0] at hm
  subst hm
  have e : L' = L := Knot.Link.ext fun i => i.elim0
  exact e ▸ isClosure_mk_of_isClosedBraid h

/-! ### Non-examples -/

/-- Non-example. The unknot is not the closure of the word `σ₀⁻¹ σ₀⁻¹ σ₀⁻¹` on two strands: the
trefoil is knotted. -/
theorem not_isWordClosure_unknot :
    ¬ IsWordClosure ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool))
      Knot.unknot := by
  have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), false), (0, false), (0, false)] :
      FreeGroup (Fin (2 - 1))) = (FreeGroup.of 0)⁻¹ ^ 3 := rfl
  rw [IsWordClosure, h1, map_pow, map_inv, BraidGroup.mk_of]
  exact not_isClosure_inv_cube_unknot

/-- Non-example. The left trefoil is not the closure of the empty word on one strand. -/
theorem not_isWordClosure_nil_leftTrefoil :
    ¬ IsWordClosure ([] : List (Fin (1 - 1) × Bool)) Knot.leftTrefoil :=
  not_isClosure_one_leftTrefoil

/-- Non-example. No knot is the closure of the empty word on two strands, whose closures have
two components. -/
theorem not_isWordClosure_nil_of_knot
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ IsWordClosure ([] : List (Fin (2 - 1) × Bool)) K :=
  not_isClosure_one_of_knot K

/-! ### The model curve and well-definedness -/

/-- The closed braid of a word, the geometric braid of the word drawn around the axis with its
bottom joined to its top, is a closure of the word. -/
theorem isWordClosure_of_isClosedBraid (h : IsClosedBraid w L) : IsWordClosure w L :=
  isClosure_mk_of_isClosedBraid h

/-- **The closure is the wrapped geometric braid up to isotopy**: a closure of the word `w` is
isotopic to a link whose image is the geometric braid of `w`, drawn in a box of height `1`, with
the point `(x, y, h)` of the box put at distance `n - x` from the axis, at the angle `2π (1 - h)`
and at height `-y`; so the top of the box is joined to its bottom. -/
theorem exists_isotopic_carrier_eq_wrapped_geometricBraid (h : IsWordClosure w L) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      L'.IsotopicB L ∧
      L'.carrier = (fun p : EuclideanSpace ℝ (Fin 3) =>
        (!₂[((n : ℝ) - p 0) * Real.cos (2 * Real.pi * (1 - p 2)),
          ((n : ℝ) - p 0) * Real.sin (2 * Real.pi * (1 - p 2)), -p 1] :
            EuclideanSpace ℝ (Fin 3))) '' geometricBraid w := by
  obtain ⟨w', L', hw, hL', hiso⟩ := h
  obtain ⟨L'', hL'', hiso'⟩ := hL'.exists_isotopic_of_mk_eq hw
  exact ⟨L'', hiso'.symm.trans hiso, carrier_eq_wrapped_geometricBraid hL''⟩

/-- Every word has a closure. -/
theorem exists_isWordClosure (w : List (Fin (n - 1) × Bool)) :
    ∃ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      IsWordClosure w L := by
  obtain ⟨m, L, h⟩ := exists_isClosedBraid_of_word w
  exact ⟨m, L, isClosure_mk_of_isClosedBraid h⟩

/-- **The closure is well defined**: two closures of a word, with their components numbered by
the same set, are equivalent as oriented links, and a link equivalent to a closure is a
closure. -/
theorem isWordClosure_iff_equivalent
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsWordClosure w L) : IsWordClosure w L' ↔ L.Equivalent L' :=
  ⟨fun h' => equivalent_of_isClosure h h', fun h' => isClosure_of_equivalent h h'⟩

/-- A closure of a word has as many components as the permutation of its braid has cycles. -/
theorem card_cycles_eq_of_isWordClosure (h : IsWordClosure w L) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
      (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))))) = m :=
  card_components_eq_card_cycles h

/-! ### Words and braids -/

/-- **The closure of a braid**: the closures of a braid are the closures of the words which
represent it. -/
theorem isClosure_iff_exists_isWordClosure {β : BraidGroup n} :
    IsClosure β L ↔
      ∃ w : List (Fin (n - 1) × Bool), BraidGroup.mk n (FreeGroup.mk w) = β ∧ IsWordClosure w L :=
  ⟨fun ⟨w, L', hw, hL', hiso⟩ => ⟨w, hw, w, L', rfl, hL', hiso⟩, fun ⟨_, hw, h⟩ => hw ▸ h⟩

/-- Two words which represent the same braid have the same closures. -/
theorem isWordClosure_congr {w' : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    IsWordClosure w L ↔ IsWordClosure w' L := by
  rw [IsWordClosure, IsWordClosure, hw]

/-- Inverting every letter of a word replaces its closures by their mirror images. -/
theorem isWordClosure_map_not_mirror (h : IsWordClosure w L) :
    IsWordClosure (w.map fun a => (a.1, !a.2)) L.mirror :=
  isClosure_map_not_mirror h

end WordClosureSanity

end Braid
