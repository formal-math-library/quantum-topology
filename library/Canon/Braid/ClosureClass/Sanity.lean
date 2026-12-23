import Canon.Braid.ClosureClass
import Canon.Braid.Closure.Sanity
import Canon.Braid.WordClosure
import Canon.Lemmas.Knot.TrefoilChiral

/-!
# Tests for the closure of a braid as a link type

* Link tests: a link lies in `β.closure m` exactly when it is a closure of `β`
  (`Braid.IsClosure`), and for the braid of a word exactly when it is a closure of the word
  (`Braid.IsWordClosure`).
* Examples: the figure-eight knot lies in the closure of the braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three
  strands, and this closure is the isotopy class of the figure-eight knot; the closure of the
  trivial braid on one strand is the class of the trivial knots, which is also the closure of
  `σ₀` and of `σ₀⁻¹` on two strands; the closure of `σ₀⁻³` is the class of the left trefoil and
  the right trefoil lies in the closure of `σ₀³`.
* Non-examples: the unknot and the right trefoil do not lie in the closure of `σ₀⁻³`, the left
  trefoil does not lie in the closure of the trivial braid on one strand, the trivial braid on
  two strands has no closure with one component and `σ₀` on two strands none with two.
* The closure is one link type: it is not empty for the right number of components, which is
  the number of cycles of the permutation of the braid, and its members are the links
  equivalent to any one of them; for knots it is an isotopy class.
* Every member is isotopic to the geometric braid of a word for the braid, wrapped once around
  an axis so that its top meets its bottom, with all strands turning the same way.
* The closure does not change under conjugation and stabilisation of the braid (the Markov
  moves), and inverting the letters of a word gives the mirror images.
* For the braid on no strand the closure is the link without components.
-/

namespace Braid

namespace ClosureClassSanity

open scoped Manifold

open ClosureSanity

variable {n m : ℕ}

/-! ### The relation behind the set -/

/-- Link test. A link lies in the closure of `β` exactly when it is a closure of `β`. -/
theorem mem_closure_iff_isClosure {β : BraidGroup n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} :
    L ∈ β.closure m ↔ IsClosure β L :=
  Iff.rfl

/-- Link test. A link lies in the closure of the braid of a word exactly when it is a closure of
the word. -/
theorem mem_closure_mk_iff_isWordClosure {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} :
    L ∈ (BraidGroup.mk n (FreeGroup.mk w)).closure m ↔ IsWordClosure w L :=
  Iff.rfl

/-! ### Examples -/

/-- Example (the source's). The figure-eight knot lies in the closure of the braid
`σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands. -/
theorem figureEight_mem_closure :
    Knot.figureEight ∈ (BraidGroup.σ 0 * (BraidGroup.σ 1)⁻¹ * BraidGroup.σ 0 *
      (BraidGroup.σ 1)⁻¹ : BraidGroup 3).closure 1 :=
  isClosure_figureEight

/-- Value. The closure of the braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands is the isotopy class of
the figure-eight knot. -/
theorem closure_eq_setOf_isotopic_figureEight :
    (BraidGroup.σ 0 * (BraidGroup.σ 1)⁻¹ * BraidGroup.σ 0 * (BraidGroup.σ 1)⁻¹ :
      BraidGroup 3).closure 1 = {K | K.IsotopicB Knot.figureEight} :=
  Set.ext fun _ => isClosure_iff_isotopic_figureEight

/-- Value. The closure of the trivial braid on one strand is the class of the trivial knots. -/
theorem closure_one_eq_setOf_isotopic_unknot :
    (1 : BraidGroup 1).closure 1 = {K | K.IsotopicB Knot.unknot} :=
  Set.ext fun _ => isClosure_one_iff_isotopic_unknot

/-- Value. The unknot lies in the closure of the generator `σ₀` on two strands and in the
closure of its inverse: one crossing of either sign. -/
theorem unknot_mem_closure_σ :
    Knot.unknot ∈ (BraidGroup.σ 0 : BraidGroup 2).closure 1 ∧
      Knot.unknot ∈ ((BraidGroup.σ 0)⁻¹ : BraidGroup 2).closure 1 :=
  isClosure_σ_unknot

/-- Value, and the sign of the crossings. The closure of the braid `σ₀⁻³` on two strands is the
isotopy class of the left trefoil. -/
theorem closure_inv_cube_eq_setOf_isotopic_leftTrefoil :
    ((BraidGroup.σ 0)⁻¹ ^ 3 : BraidGroup 2).closure 1 = {K | K.IsotopicB Knot.leftTrefoil} :=
  Set.ext fun _ => isClosure_inv_cube_iff_isotopic_leftTrefoil

/-- Example. The right trefoil lies in the closure of the braid `σ₀³` on two strands. -/
theorem rightTrefoil_mem_closure_cube :
    Knot.rightTrefoil ∈ (BraidGroup.σ 0 ^ 3 : BraidGroup 2).closure 1 :=
  isClosure_cube_rightTrefoil

/-! ### Non-examples -/

/-- Non-example. The unknot does not lie in the closure of `σ₀⁻³`: the trefoil is knotted. -/
theorem unknot_notMem_closure_inv_cube :
    Knot.unknot ∉ ((BraidGroup.σ 0)⁻¹ ^ 3 : BraidGroup 2).closure 1 :=
  not_isClosure_inv_cube_unknot

/-- Non-example, the sign of the crossings. The right trefoil does not lie in the closure of
`σ₀⁻³`, which is the class of the left trefoil: the two trefoils are not isotopic. -/
theorem rightTrefoil_notMem_closure_inv_cube :
    Knot.rightTrefoil ∉ ((BraidGroup.σ 0)⁻¹ ^ 3 : BraidGroup 2).closure 1 := fun h =>
  Knot.not_isotopic_leftTrefoil_rightTrefoil
    (isClosure_inv_cube_iff_isotopic_leftTrefoil.1 h).symm

/-- Non-example. The left trefoil does not lie in the closure of the trivial braid on one
strand. -/
theorem leftTrefoil_notMem_closure_one : Knot.leftTrefoil ∉ (1 : BraidGroup 1).closure 1 :=
  not_isClosure_one_leftTrefoil

/-- Non-example. The trivial braid on two strands closes to two circles: its closure has no
member with one component. -/
theorem closure_one_two_strands_eq_empty : (1 : BraidGroup 2).closure 1 = ∅ :=
  Set.eq_empty_of_forall_notMem fun K => not_isClosure_one_of_knot K

/-- Non-example. The generator on two strands closes to a knot: its closure has no member with
two components. -/
theorem closure_σ_two_components_eq_empty : (BraidGroup.σ 0 : BraidGroup 2).closure 2 = ∅ :=
  Set.eq_empty_of_forall_notMem fun L => not_isClosure_σ_of_two_components L

/-! ### One link type -/

/-- Property. Every braid has a closure: for some number of components the set is not empty. -/
theorem exists_closure_nonempty (β : BraidGroup n) : ∃ m : ℕ, (β.closure m).Nonempty := by
  obtain ⟨m, L, h⟩ := exists_isClosure_of_braid β
  exact ⟨m, L, h⟩

/-- Property. A member of the closure of `β` has as many components as the permutation of `β`
has cycles, fixed strands included. -/
theorem card_cycles_eq_of_mem_closure {β : BraidGroup n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : L ∈ β.closure m) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (BraidGroup.toPerm n β))) = m :=
  card_components_eq_card_cycles h

/-- Property. With another number of components than the number of cycles of the permutation
the set is empty. -/
theorem closure_eq_empty_of_card_cycles_ne {β : BraidGroup n}
    (h : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (BraidGroup.toPerm n β))) ≠ m) :
    β.closure m = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hL => h (card_components_eq_card_cycles hL)

/-- Property. The closure is one class of oriented links: its members are the links equivalent
to any one of them, that is, isotopic to it after a renumbering of the components. -/
theorem mem_closure_iff_equivalent {β : BraidGroup n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : L ∈ β.closure m) : L' ∈ β.closure m ↔ L.Equivalent L' :=
  ⟨fun h' => equivalent_of_isClosure h h', fun h' => isClosure_of_equivalent h h'⟩

/-- Property. A closure with one component is an isotopy class of knots. -/
theorem closure_eq_setOf_isotopic_of_mem {β : BraidGroup n}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K ∈ β.closure 1) : β.closure 1 = {K' | K.IsotopicB K'} :=
  Set.ext fun _ => (mem_closure_iff_equivalent h).trans Knot.Link.equivalent_iff_isotopic

/-! ### The closed-up geometric braid -/

/-- Property. The closed braid of a word, the geometric braid of the word drawn once around an
axis, lies in the closure of the braid of the word. -/
theorem mem_closure_of_isClosedBraid {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) : L ∈ (BraidGroup.mk n (FreeGroup.mk w)).closure m :=
  isClosure_mk_of_isClosedBraid h

/-- Property, the source's picture. Every member of the closure of the braid of a word `w` is
isotopic to a link whose image is the geometric braid of `w`, drawn in a box of height `1`, with
the point `(x, y, h)` of the box put at distance `n - x` from a vertical axis, at the angle
`2π (1 - h)` and at height `-y`: the top of the box meets its bottom, every end on the top being
joined to the end below it.  All its components turn counterclockwise around the axis, so that
all strands of the braid are directed the same way. -/
theorem exists_isotopic_wrapped_geometricBraid_of_mem_closure {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : L ∈ (BraidGroup.mk n (FreeGroup.mk w)).closure m) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      L'.IsotopicB L ∧
      L'.carrier = (fun p : EuclideanSpace ℝ (Fin 3) =>
        (!₂[((n : ℝ) - p 0) * Real.cos (2 * Real.pi * (1 - p 2)),
          ((n : ℝ) - p 0) * Real.sin (2 * Real.pi * (1 - p 2)), -p 1] :
            EuclideanSpace ℝ (Fin 3))) '' geometricBraid w ∧
      ∀ c t, 0 < L' c t 0 * deriv (L' c) t 1 - L' c t 1 * deriv (L' c) t 0 := by
  obtain ⟨w', L', hw, hL', hiso⟩ := h
  have hL₀ : IsClosedBraid w' L' := hL'
  obtain ⟨L'', hL'', hiso'⟩ := hL₀.exists_isotopic_of_mk_eq hw
  exact ⟨L'', hiso'.symm.trans hiso, carrier_eq_wrapped_geometricBraid hL'',
    angular_velocity_pos_of_isClosedBraid hL''⟩

/-! ### Markov moves and mirror images -/

/-- Property (the first Markov move). Conjugate braids have the same closure. -/
theorem closure_conj (β γ : BraidGroup n) : (γ * β * γ⁻¹).closure m = β.closure m :=
  Set.ext fun _ => isClosure_conj_iff_isClosure β γ

/-- Property (the second Markov move). A braid `β` on `n` strands and its stabilisations
`β σₙ`, `β σₙ⁻¹` on `n + 1` strands have the same closure. -/
theorem closure_stabilisation (β : BraidGroup n) (i : Fin (n + 1 - 1)) (hi : i.val + 1 = n)
    (b : Bool) :
    (BraidGroup.inclSucc n β * (if b then BraidGroup.σ i else (BraidGroup.σ i)⁻¹)).closure m =
      β.closure m :=
  Set.ext fun _ => isClosure_stabilisation_iff_isClosure β i hi b

/-- Property. Inverting every letter of a word replaces the members of the closure of its braid
by their mirror images. -/
theorem mirror_mem_closure {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : L ∈ (BraidGroup.mk n (FreeGroup.mk w)).closure m) :
    L.mirror ∈ (BraidGroup.mk n (FreeGroup.mk (w.map fun a => (a.1, !a.2)))).closure m :=
  isClosure_map_not_mirror h

/-! ### No strand -/

/-- Value outside the source's range. The closure of the braid on no strand is the link without
components: every link with no component lies in it, and there is only one. -/
theorem closure_zero_strands :
    (1 : BraidGroup 0).closure 0 = Set.univ ∧
      Subsingleton (Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0) := by
  have hs : Subsingleton
      (Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0) :=
    ⟨fun L L' => Knot.Link.ext fun i => i.elim0⟩
  refine ⟨Set.eq_univ_of_forall fun L => ?_, hs⟩
  obtain ⟨m, L', h⟩ := exists_isClosure_of_braid (1 : BraidGroup 0)
  have hm := card_components_eq_card_cycles h
  have h0 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
      (BraidGroup.toPerm 0 (1 : BraidGroup 0)))) = 0 := by
    rw [Nat.card_eq_zero]
    exact Or.inl ⟨fun q => q.inductionOn fun k => k.elim0⟩
  rw [h0] at hm
  subst hm
  exact Subsingleton.elim L' L ▸ h

end ClosureClassSanity

end Braid
