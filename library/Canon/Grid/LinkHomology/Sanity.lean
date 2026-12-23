/-
Tests for the grid link homologies.
-/
import Canon.Grid.LinkHomology
import Canon.Grid.Homology.Sanity
import Canon.Lemmas.Grid.HopfFour

/-!
# Tests for the grid link homologies

The examples are the `2 × 2` grid diagram of the unknot, `Grid.Diagram.unknotTwo`, the
`5 × 5` grid diagram of a trefoil, `Grid.Diagram.trefoilFive`, and the `4 × 4` grid diagram of
the Hopf link, `Grid.Diagram.hopfFour`.  The first two are diagrams of knots, so a choice of one
`O` on every component is the choice of a column; the third is a diagram of a link with two
components.  The values are stated for every such choice.

* The three homologies are the grid homology groups with no variable, with the chosen variables
  and with all variables set to zero.
* The unknot: the hat version has dimension one in bidegree `(0, 0)` and vanishes elsewhere; the
  tilde version has dimension one in the bidegrees `(0, 0)` and `(-1, -1)` and vanishes
  elsewhere; the minus version has dimension one in every bidegree `(-2 j, -j)` and vanishes
  elsewhere, so it is not zero in infinitely many bidegrees.
* The trefoil: the hat version has dimension one in the bidegrees `(2, 1)`, `(1, 0)` and
  `(0, -1)`, and vanishes in the other Maslov gradings of these Alexander gradings and in the
  Alexander gradings above `1`.
* The Hopf link: each of the three versions has dimension one in Maslov grading `1` with both
  Alexander gradings `1/2`, and vanishes in every other bidegree whose two Alexander gradings
  add up to at least `1`; in particular for the Alexander gradings `3/2` on one component and
  `-1/2` on the other, whose sum is that of `1/2` and `1/2`.
* For a knot the hat version does not depend on the chosen `O`; the hat version is not zero in
  finitely many bidegrees only and is of finite dimension; the tilde version is the hat version
  tensored with two-dimensional spaces, one for every `O` that is not chosen; for a link with
  any number of components, two choices of the `O`s give isomorphic hat versions; the hat and
  the tilde version are the homologies of quotients of the complex of the minus version.
-/

namespace Grid

namespace Diagram

namespace LinkHomologySanity

variable {n : ℕ}

/-! ### The three versions -/

/-- The minus version is the grid homology with no variable set to zero. -/
theorem gridLinkHomology_fst (G : Diagram n) (u : G.Component → Fin n)
    (hu : ∀ c, G.comp (u c) = c) (d : ℤ) (s : G.Component → ℚ) :
    (G.gridLinkHomology u hu).1 d s = G.gridHomology (ZMod 2) (fun _ => 1) ∅ d s :=
  rfl

/-- The hat version is the grid homology with the variables of the chosen columns set to
zero. -/
theorem gridLinkHomology_snd_fst (G : Diagram n) (u : G.Component → Fin n)
    (hu : ∀ c, G.comp (u c) = c) (d : ℤ) (s : G.Component → ℚ) :
    (G.gridLinkHomology u hu).2.1 d s =
      G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) d s :=
  rfl

/-- The tilde version is the grid homology with all variables set to zero. -/
theorem gridLinkHomology_snd_snd (G : Diagram n) (u : G.Component → Fin n)
    (hu : ∀ c, G.comp (u c) = c) (d : ℤ) (s : G.Component → ℚ) :
    (G.gridLinkHomology u hu).2.2 d s = G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s :=
  rfl

/-- For a diagram of a knot, the chosen columns are one column. -/
theorem exists_image_eq_singleton (G : Diagram n) (h : Fintype.card G.Component = 1)
    (u : G.Component → Fin n) : ∃ i, Finset.univ.image u = {i} := by
  obtain ⟨c₀, hc₀⟩ := Fintype.card_eq_one_iff.1 h
  refine ⟨u c₀, ?_⟩
  ext j
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rw [hc₀ c]
  · rintro rfl
    exact ⟨c₀, rfl⟩

/-- For a diagram of a knot, the hat version for any choice of a column is the grid homology
with the variable of the column `j` set to zero, for any `j`. -/
theorem nonempty_hat_linearEquiv (G : Diagram n) (h : Fintype.card G.Component = 1)
    (u : G.Component → Fin n) (hu : ∀ c, G.comp (u c) = c) (j : Fin n) (d : ℤ)
    (s : G.Component → ℚ) :
    Nonempty ((G.gridLinkHomology u hu).2.1 d s ≃ₗ[ZMod 2]
      G.gridHomology (ZMod 2) (fun _ => 1) {j} d s) := by
  obtain ⟨i, hi⟩ := exists_image_eq_singleton G h u
  rw [gridLinkHomology_snd_fst, hi]
  exact HomologySanity.hat_knot_change_marking G h (fun _ => 1) i j d s

/-- For a diagram of a knot the hat version does not depend on the chosen `O`: two choices give
isomorphic groups in every bidegree. -/
theorem nonempty_hat_linearEquiv_hat (G : Diagram n) (h : Fintype.card G.Component = 1)
    (u u' : G.Component → Fin n) (hu : ∀ c, G.comp (u c) = c) (hu' : ∀ c, G.comp (u' c) = c)
    (d : ℤ) (s : G.Component → ℚ) :
    Nonempty ((G.gridLinkHomology u hu).2.1 d s ≃ₗ[ZMod 2]
      (G.gridLinkHomology u' hu').2.1 d s) := by
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨j⟩⟩
  · have hc : IsEmpty G.Component := ⟨fun c => hn.elim (u c)⟩
    have huu : u = u' := funext fun c => hc.elim c
    subst huu
    exact ⟨LinearEquiv.refl _ _⟩
  · obtain ⟨e⟩ := nonempty_hat_linearEquiv G h u hu j d s
    obtain ⟨e'⟩ := nonempty_hat_linearEquiv G h u' hu' j d s
    exact ⟨e.trans e'.symm⟩

/-! ### The unknot -/

/-- The hat version of the `2 × 2` diagram of the unknot has dimension one in bidegree
`(0, 0)`. -/
theorem hat_unknotTwo (u : unknotTwo.Component → Fin 2) (hu : ∀ c, unknotTwo.comp (u c) = c) :
    Nonempty ((unknotTwo.gridLinkHomology u hu).2.1 0 (fun _ => 0) ≃ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨e⟩ := nonempty_hat_linearEquiv unknotTwo unknotTwo_card_component u hu 0 0 fun _ => 0
  obtain ⟨e'⟩ := HomologySanity.hat_unknotTwo_zmod_two fun _ => 1
  exact ⟨e.trans e'⟩

/-- The hat version of the `2 × 2` diagram of the unknot vanishes in every bidegree other than
`(0, 0)`. -/
theorem hat_unknotTwo_subsingleton (u : unknotTwo.Component → Fin 2)
    (hu : ∀ c, unknotTwo.comp (u c) = c) (d : ℤ) (s : unknotTwo.Component → ℚ)
    (h : (d, s) ≠ (0, fun _ => 0)) :
    Subsingleton ((unknotTwo.gridLinkHomology u hu).2.1 d s) := by
  obtain ⟨e⟩ := nonempty_hat_linearEquiv unknotTwo unknotTwo_card_component u hu 0 d s
  have h' : Subsingleton (unknotTwo.gridHomology (ZMod 2) (fun _ => 1) {0} d s) :=
    HomologySanity.hat_unknotTwo_subsingleton_zmod_two (fun _ => 1) d s h
  exact e.toEquiv.subsingleton

/-- The tilde version of the `2 × 2` diagram of the unknot has dimension one in the bidegrees
`(0, 0)` and `(-1, -1)` and vanishes in every other bidegree: the hat version tensored with one
two-dimensional space, generated in the bidegrees `(0, 0)` and `(-1, -1)`. -/
theorem tilde_unknotTwo (u : unknotTwo.Component → Fin 2)
    (hu : ∀ c, unknotTwo.comp (u c) = c) :
    Nonempty ((unknotTwo.gridLinkHomology u hu).2.2 0 (fun _ => 0) ≃ₗ[ZMod 2] ZMod 2) ∧
      Nonempty ((unknotTwo.gridLinkHomology u hu).2.2 (-1) (fun _ => -1) ≃ₗ[ZMod 2] ZMod 2) ∧
      ∀ (d : ℤ) (s : unknotTwo.Component → ℚ), (d, s) ≠ (0, fun _ => 0) →
        (d, s) ≠ (-1, fun _ => -1) →
          Subsingleton ((unknotTwo.gridLinkHomology u hu).2.2 d s) := by
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB 2 => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero (by decide) _
  refine ⟨?_, ?_, fun d s h₀ h₁ => ?_⟩
  · rw [gridLinkHomology_snd_snd, gridHomology_eq _ (ZMod 2) _ _ hS]
    exact unknotTwo_blockedHomology_tilde_zero (ZMod 2) _
  · rw [gridLinkHomology_snd_snd, gridHomology_eq _ (ZMod 2) _ _ hS]
    exact unknotTwo_blockedHomology_tilde_negOne (ZMod 2) _
  · rw [gridLinkHomology_snd_snd, gridHomology_eq _ (ZMod 2) _ _ hS]
    exact unknotTwo_blockedHomology_tilde_subsingleton (ZMod 2) _ d s h₀ h₁

/-- The minus version of the `2 × 2` diagram of the unknot has dimension one in the bidegree
`(-2 j, -j)` for every natural number `j` and vanishes in every other bidegree, as the
polynomial ring in one variable of bidegree `(-2, -1)` does. -/
theorem minus_unknotTwo (u : unknotTwo.Component → Fin 2)
    (hu : ∀ c, unknotTwo.comp (u c) = c) :
    (∀ j : ℕ, Nonempty ((unknotTwo.gridLinkHomology u hu).1 (-2 * (j : ℤ))
        (fun _ => -(j : ℚ)) ≃ₗ[ZMod 2] ZMod 2)) ∧
      ∀ (d : ℤ) (s : unknotTwo.Component → ℚ),
        (∀ j : ℕ, (d, s) ≠ (-2 * (j : ℤ), fun _ => -(j : ℚ))) →
          Subsingleton ((unknotTwo.gridLinkHomology u hu).1 d s) := by
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB 2 => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero (by decide) _
  refine ⟨fun j => ?_, fun d s h => ?_⟩
  · rw [gridLinkHomology_fst, gridHomology_eq _ (ZMod 2) _ _ hS]
    exact unknotTwo_blockedHomology_minus (ZMod 2) _ j
  · rw [gridLinkHomology_fst, gridHomology_eq _ (ZMod 2) _ _ hS]
    exact unknotTwo_blockedHomology_minus_subsingleton (ZMod 2) _ d s h

/-- The minus version is not of finite dimension: for the `2 × 2` diagram of the unknot it is
not zero in infinitely many bidegrees. -/
theorem minus_unknotTwo_infinite_support (u : unknotTwo.Component → Fin 2)
    (hu : ∀ c, unknotTwo.comp (u c) = c) :
    {p : ℤ × (unknotTwo.Component → ℚ) |
      Nontrivial ((unknotTwo.gridLinkHomology u hu).1 p.1 p.2)}.Infinite :=
  HomologySanity.minus_unknotTwo_infinite_support fun _ => 1

/-! ### The trefoil -/

/-- The hat version of the `5 × 5` diagram of a trefoil has dimension one in the bidegrees
`(2, 1)`, `(1, 0)` and `(0, -1)`. -/
theorem hat_trefoilFive (u : trefoilFive.Component → Fin 5)
    (hu : ∀ c, trefoilFive.comp (u c) = c) :
    Nonempty ((trefoilFive.gridLinkHomology u hu).2.1 2 (fun _ => 1) ≃ₗ[ZMod 2] ZMod 2) ∧
      Nonempty ((trefoilFive.gridLinkHomology u hu).2.1 1 (fun _ => 0) ≃ₗ[ZMod 2] ZMod 2) ∧
      Nonempty ((trefoilFive.gridLinkHomology u hu).2.1 0 (fun _ => -1) ≃ₗ[ZMod 2] ZMod 2) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e⟩ := nonempty_hat_linearEquiv trefoilFive trefoilFive_card_component u hu 0 2
      fun _ => 1
    obtain ⟨e'⟩ := HomologySanity.hat_trefoilFive_two_one_zmod_two fun _ => 1
    exact ⟨e.trans e'⟩
  · obtain ⟨e⟩ := nonempty_hat_linearEquiv trefoilFive trefoilFive_card_component u hu 0 1
      fun _ => 0
    obtain ⟨e'⟩ := HomologySanity.hat_trefoilFive_one_zero fun _ => 1
    exact ⟨e.trans e'⟩
  · obtain ⟨e⟩ := nonempty_hat_linearEquiv trefoilFive trefoilFive_card_component u hu 0 0
      fun _ => -1
    obtain ⟨e'⟩ := HomologySanity.hat_trefoilFive_zero_negOne fun _ => 1
    exact ⟨e.trans e'⟩

/-- The hat version of the `5 × 5` diagram of a trefoil vanishes in Alexander grading `0`
outside the Maslov grading `1`, and in Alexander grading `-1` outside the Maslov grading `0`. -/
theorem hat_trefoilFive_subsingleton (u : trefoilFive.Component → Fin 5)
    (hu : ∀ c, trefoilFive.comp (u c) = c) (d : ℤ) :
    (d ≠ 1 → Subsingleton ((trefoilFive.gridLinkHomology u hu).2.1 d (fun _ => 0))) ∧
      (d ≠ 0 → Subsingleton ((trefoilFive.gridLinkHomology u hu).2.1 d (fun _ => -1))) := by
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · obtain ⟨e⟩ := nonempty_hat_linearEquiv trefoilFive trefoilFive_card_component u hu 0 d
      fun _ => 0
    have h' : Subsingleton (trefoilFive.gridHomology (ZMod 2) (fun _ => 1) {0} d fun _ => 0) :=
      HomologySanity.hat_trefoilFive_zero_subsingleton (fun _ => 1) d hd
    exact e.toEquiv.subsingleton
  · obtain ⟨e⟩ := nonempty_hat_linearEquiv trefoilFive trefoilFive_card_component u hu 0 d
      fun _ => -1
    have h' : Subsingleton (trefoilFive.gridHomology (ZMod 2) (fun _ => 1) {0} d fun _ => -1) :=
      HomologySanity.hat_trefoilFive_negOne_subsingleton (fun _ => 1) d hd
    exact e.toEquiv.subsingleton

/-! ### The Hopf link -/

/-- A link with two components.  For the `4 × 4` diagram of the Hopf link and every choice of one
`O` on each of its two components, each of the three versions has dimension one in Maslov
grading `1` with both Alexander gradings equal to `1/2`. -/
theorem hopfFour_top (u : hopfFour.Component → Fin 4) (hu : ∀ c, hopfFour.comp (u c) = c) :
    Nonempty ((hopfFour.gridLinkHomology u hu).1 1 (fun _ => 1 / 2) ≃ₗ[ZMod 2] ZMod 2) ∧
      Nonempty ((hopfFour.gridLinkHomology u hu).2.1 1 (fun _ => 1 / 2) ≃ₗ[ZMod 2] ZMod 2) ∧
      Nonempty ((hopfFour.gridLinkHomology u hu).2.2 1 (fun _ => 1 / 2) ≃ₗ[ZMod 2] ZMod 2) := by
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB 4 => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero (by decide) _
  refine ⟨?_, ?_, ?_⟩
  · rw [gridLinkHomology_fst, gridHomology_eq _ (ZMod 2) _ _ hS]
    exact hopfFour_blockedHomology_top (ZMod 2) _ _
  · rw [gridLinkHomology_snd_fst, gridHomology_eq _ (ZMod 2) _ _ hS]
    exact hopfFour_blockedHomology_top (ZMod 2) _ _
  · rw [gridLinkHomology_snd_snd, gridHomology_eq _ (ZMod 2) _ _ hS]
    exact hopfFour_blockedHomology_top (ZMod 2) _ _

/-- The three versions of the `4 × 4` diagram of the Hopf link vanish in every bidegree whose
two Alexander gradings add up to at least `1`, other than Maslov grading `1` with both Alexander
gradings equal to `1/2`. -/
theorem hopfFour_subsingleton (u : hopfFour.Component → Fin 4)
    (hu : ∀ c, hopfFour.comp (u c) = c) (d : ℤ) (s : hopfFour.Component → ℚ)
    (hs : 1 ≤ ∑ c, s c) (h : (d, s) ≠ (1, fun _ => 1 / 2)) :
    Subsingleton ((hopfFour.gridLinkHomology u hu).1 d s) ∧
      Subsingleton ((hopfFour.gridLinkHomology u hu).2.1 d s) ∧
      Subsingleton ((hopfFour.gridLinkHomology u hu).2.2 d s) := by
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB 4 => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero (by decide) _
  refine ⟨?_, ?_, ?_⟩
  · rw [gridLinkHomology_fst, gridHomology_eq _ (ZMod 2) _ _ hS]
    exact hopfFour_blockedHomology_subsingleton (ZMod 2) _ _ d s hs h
  · rw [gridLinkHomology_snd_fst, gridHomology_eq _ (ZMod 2) _ _ hS]
    exact hopfFour_blockedHomology_subsingleton (ZMod 2) _ _ d s hs h
  · rw [gridLinkHomology_snd_snd, gridHomology_eq _ (ZMod 2) _ _ hS]
    exact hopfFour_blockedHomology_subsingleton (ZMod 2) _ _ d s hs h

/-- The Alexander gradings are recorded component by component, not through their sum: in Maslov
grading `1` the hat version of the `4 × 4` diagram of the Hopf link vanishes for the Alexander
gradings `3/2` on one component and `-1/2` on the other, although their sum is that of `1/2` and
`1/2`, for which the dimension is one. -/
theorem hat_hopfFour_subsingleton_update (u : hopfFour.Component → Fin 4)
    (hu : ∀ c, hopfFour.comp (u c) = c) (c : hopfFour.Component) :
    Subsingleton
      ((hopfFour.gridLinkHomology u hu).2.1 1 (Function.update (fun _ => -1 / 2) c (3 / 2))) := by
  classical
  refine (hopfFour_subsingleton u hu 1 _ ?_ fun h => ?_).2.1
  · rw [Finset.sum_update_of_mem (Finset.mem_univ c), Finset.sum_const, Finset.card_sdiff_of_subset
      (Finset.subset_univ _), Finset.card_univ, hopfFour_card_component, Finset.card_singleton]
    norm_num
  · have h1 : Function.update (fun _ => (-1 / 2 : ℚ)) c (3 / 2) c = 1 / 2 :=
      congrFun (congrArg Prod.snd h) c
    rw [Function.update_self] at h1
    norm_num at h1

/-! ### First properties -/

/-- The hat version is not zero in finitely many bidegrees only. -/
theorem hat_finite_support (G : Diagram n) (u : G.Component → Fin n)
    (hu : ∀ c, G.comp (u c) = c) :
    {p : ℤ × (G.Component → ℚ) |
      Nontrivial ((G.gridLinkHomology u hu).2.1 p.1 p.2)}.Finite :=
  HomologySanity.hat_finite_support G (fun _ => 1) (Finset.univ.image u) fun c =>
    ⟨u c, Finset.mem_image_of_mem u (Finset.mem_univ c), hu c⟩

/-- The hat version is of finite dimension: the direct sum of its summands over all bidegrees is
a finitely generated module over the field with two elements. -/
theorem hat_finite (G : Diagram n) (u : G.Component → Fin n) (hu : ∀ c, G.comp (u c) = c) :
    Module.Finite (ZMod 2)
      (DirectSum (ℤ × (G.Component → ℚ)) fun p => (G.gridLinkHomology u hu).2.1 p.1 p.2) :=
  HomologySanity.hat_finite G (fun _ => 1) (Finset.univ.image u) fun c =>
    ⟨u c, Finset.mem_image_of_mem u (Finset.mem_univ c), hu c⟩

/-- The tilde version is determined by the hat version: its summand of bidegree `(d, s)` is the
product, over the sets `T` of columns that are not chosen, of the summands of the hat version of
bidegree `(d + |T|, s + ∑ i ∈ T, e_(comp i))`; that is, the hat version tensored, for every
column of a component `c` that is not chosen, with a two-dimensional space generated in the
bidegrees `(0, 0)` and `(-1, -e_c)`. -/
theorem tilde_eq_prod_hat (G : Diagram n) (u : G.Component → Fin n)
    (hu : ∀ c, G.comp (u c) = c) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty ((G.gridLinkHomology u hu).2.2 d s ≃ₗ[ZMod 2]
      ∀ T : {T : Finset (Fin n) // T ⊆ (Finset.univ.image u)ᶜ},
        (G.gridLinkHomology u hu).2.1 (d + T.1.card) (s + ∑ i ∈ T.1, Pi.single (G.comp i) 1)) :=
  HomologySanity.tilde_eq_prod_hat G (fun _ => 1) u hu d s

/-- For a diagram of a link with any number of components the hat version does not depend on the
chosen `O`s: two choices of one `O` on every component give isomorphic groups in every bidegree.
Indeed the tilde version is, for each choice, the hat version tensored with the same
two-dimensional spaces, and the hat version is not zero in finitely many bidegrees only, so the
dimensions of the hat version are determined by those of the tilde version, by induction from
the large Maslov gradings downwards. -/
theorem nonempty_hat_linearEquiv_hat_of_choice (G : Diagram n) (u u' : G.Component → Fin n)
    (hu : ∀ c, G.comp (u c) = c) (hu' : ∀ c, G.comp (u' c) = c) (d : ℤ)
    (s : G.Component → ℚ) :
    Nonempty ((G.gridLinkHomology u hu).2.1 d s ≃ₗ[ZMod 2]
      (G.gridLinkHomology u' hu').2.1 d s) := by
  classical
  have hfin : ∀ (v : G.Component → Fin n) (d : ℤ) (s : G.Component → ℚ),
      Module.Finite (ZMod 2)
        (G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image v) d s) :=
    fun v d s => G.finite_gridHomology (ZMod 2) _ _ d s
  -- the dimensions of the hat version for a choice `v`
  let Φ : (G.Component → Fin n) → ℤ → (G.Component → ℚ) → ℕ := fun v d s =>
    Module.finrank (ZMod 2) (G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image v) d s)
  suffices h : ∀ d s, Φ u d s = Φ u' d s by
    have h1 : Module.Finite (ZMod 2) ((G.gridLinkHomology u hu).2.1 d s) := hfin u d s
    have h2 : Module.Finite (ZMod 2) ((G.gridLinkHomology u' hu').2.1 d s) := hfin u' d s
    exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (h d s)
  -- the weight of a set of columns
  let e : Finset (Fin n) → (G.Component → ℚ) := fun T => ∑ i ∈ T, Pi.single (G.comp i) 1
  -- the dimensions of the tilde version in terms of those of the hat version
  have key : ∀ (v : G.Component → Fin n), (∀ c, G.comp (v c) = c) → ∀ (d : ℤ)
      (s : G.Component → ℚ),
      Module.finrank (ZMod 2) (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s) =
        ∑ T ∈ ((Finset.univ.image v)ᶜ).powerset, Φ v (d + T.card) (s + e T) := by
    intro v hv d s
    obtain ⟨f⟩ := HomologySanity.tilde_eq_prod_hat G (fun _ => 1) v hv d s
    have := fun T : {T : Finset (Fin n) // T ⊆ (Finset.univ.image v)ᶜ} =>
      hfin v (d + T.1.card) (s + ∑ i ∈ T.1, Pi.single (G.comp i) 1)
    rw [f.finrank_eq, Module.finrank_pi_fintype]
    exact (Finset.sum_subtype ((Finset.univ.image v)ᶜ).powerset
      (fun T => Finset.mem_powerset) fun T => Φ v (d + T.card) (s + e T)).symm
  -- the involution of the columns exchanging the two chosen columns of every component
  let σ : Fin n → Fin n := fun i =>
    if i = u (G.comp i) then u' (G.comp i) else if i = u' (G.comp i) then u (G.comp i) else i
  have hσc : ∀ i, G.comp (σ i) = G.comp i := by
    intro i
    simp only [σ]
    split_ifs
    · exact hu' _
    · exact hu _
    · rfl
  have hσσ : ∀ i, σ (σ i) = i := by
    intro i
    by_cases h1 : i = u (G.comp i)
    · have h2 : σ i = u' (G.comp i) := if_pos h1
      rw [h2]
      simp only [σ]
      rw [hu']
      by_cases h3 : u' (G.comp i) = u (G.comp i)
      · rw [if_pos h3]
        exact h3.trans h1.symm
      · rw [if_neg h3, if_pos rfl]
        exact h1.symm
    · by_cases h2 : i = u' (G.comp i)
      · have h3 : σ i = u (G.comp i) := by
          simp only [σ]
          rw [if_neg h1, if_pos h2]
        rw [h3]
        simp only [σ]
        rw [hu, if_pos rfl]
        exact h2.symm
      · have h3 : σ i = i := by
          simp only [σ]
          rw [if_neg h1, if_neg h2]
        rw [h3, h3]
  have hσinj : Function.Injective σ := fun i j h => by rw [← hσσ i, h, hσσ]
  have hσu : ∀ c, σ (u c) = u' c := by
    intro c
    simp only [σ]
    rw [hu, if_pos rfl]
  have hσu' : ∀ c, σ (u' c) = u c := fun c => by rw [← hσu, hσσ]
  -- the subsets of the columns that are not chosen, for the two choices
  have hmem : ∀ T : Finset (Fin n), T ∈ ((Finset.univ.image u)ᶜ).powerset →
      T.image σ ∈ ((Finset.univ.image u')ᶜ).powerset := by
    intro T hT
    rw [Finset.mem_powerset] at hT ⊢
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    have hi' := hT hi
    rw [Finset.mem_compl, Finset.mem_image] at hi' ⊢
    rintro ⟨c, -, hc⟩
    exact hi' ⟨c, Finset.mem_univ c, hσinj (by rw [hσu, hc])⟩
  have hmem' : ∀ T : Finset (Fin n), T ∈ ((Finset.univ.image u')ᶜ).powerset →
      T.image σ ∈ ((Finset.univ.image u)ᶜ).powerset := by
    intro T hT
    rw [Finset.mem_powerset] at hT ⊢
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    have hi' := hT hi
    rw [Finset.mem_compl, Finset.mem_image] at hi' ⊢
    rintro ⟨c, -, hc⟩
    exact hi' ⟨c, Finset.mem_univ c, hσinj (by rw [hσu', hc])⟩
  have himim : ∀ T : Finset (Fin n), (T.image σ).image σ = T := by
    intro T
    rw [Finset.image_image]
    have : σ ∘ σ = id := funext hσσ
    rw [this, Finset.image_id]
  have hcard : ∀ T : Finset (Fin n), (T.image σ).card = T.card := fun T =>
    Finset.card_image_of_injective T hσinj
  have he : ∀ T : Finset (Fin n), e (T.image σ) = e T := by
    intro T
    simp only [e]
    rw [Finset.sum_image fun i _ j _ h => hσinj h]
    exact Finset.sum_congr rfl fun i _ => by rw [hσc]
  have key' : ∀ (d : ℤ) (s : G.Component → ℚ),
      ∑ T ∈ ((Finset.univ.image u)ᶜ).powerset, Φ u (d + T.card) (s + e T) =
        ∑ T ∈ ((Finset.univ.image u)ᶜ).powerset, Φ u' (d + T.card) (s + e T) := by
    intro d s
    rw [← key u hu d s, key u' hu' d s]
    refine Finset.sum_bij' (fun T _ => T.image σ) (fun T _ => T.image σ) hmem' hmem
      (fun T _ => himim T) (fun T _ => himim T) fun T _ => ?_
    rw [hcard, he]
  -- the hat versions vanish in large Maslov gradings
  have hsupp : ∀ v : G.Component → Fin n, (∀ c, G.comp (v c) = c) →
      ∃ D : ℤ, ∀ (d : ℤ) (s : G.Component → ℚ), D ≤ d → Φ v d s = 0 := by
    intro v hv
    have hf := HomologySanity.hat_finite_support G (fun _ => 1) (Finset.univ.image v) fun c =>
      ⟨v c, Finset.mem_image_of_mem v (Finset.mem_univ c), hv c⟩
    obtain ⟨D, hD⟩ := (hf.image Prod.fst).bddAbove
    refine ⟨D + 1, fun d s hd => ?_⟩
    by_contra hne
    have hnt : Nontrivial (G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image v) d s) := by
      by_contra hnt
      rw [not_nontrivial_iff_subsingleton] at hnt
      exact hne (Module.finrank_zero_of_subsingleton)
    have := hD ⟨(d, s), hnt, rfl⟩
    change d ≤ D at this
    omega
  obtain ⟨D, hD⟩ := hsupp u hu
  obtain ⟨D', hD'⟩ := hsupp u' hu'
  have hind : ∀ (k : ℕ) (d : ℤ) (s : G.Component → ℚ), max D D' ≤ d + k → Φ u d s = Φ u' d s := by
    intro k
    induction k with
    | zero =>
      intro d s hd
      rw [Nat.cast_zero, add_zero] at hd
      rw [hD d s ((le_max_left _ _).trans hd), hD' d s ((le_max_right _ _).trans hd)]
    | succ k ih =>
      intro d s hd
      have h0 : (∅ : Finset (Fin n)) ∈ ((Finset.univ.image u)ᶜ).powerset :=
        Finset.empty_mem_powerset _
      have h1 := key' d s
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0] at h1
      have h2 : ∑ T ∈ (((Finset.univ.image u)ᶜ).powerset).erase ∅, Φ u (d + T.card) (s + e T) =
          ∑ T ∈ (((Finset.univ.image u)ᶜ).powerset).erase ∅, Φ u' (d + T.card) (s + e T) := by
        refine Finset.sum_congr rfl fun T hT => ih _ _ ?_
        have hTne : T ≠ ∅ := (Finset.mem_erase.1 hT).1
        have hpos : 1 ≤ T.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hTne)
        have hpos' : (1 : ℤ) ≤ (T.card : ℤ) := by exact_mod_cast hpos
        push_cast at hd
        omega
      rw [h2] at h1
      have h3 := Nat.add_right_cancel h1
      simpa [e] using h3
  intro d s
  refine hind (max D D' - d).toNat d s ?_
  have := Int.self_le_toNat (max D D' - d)
  omega

/-- Setting variables to zero, as a quotient.  Let `T` be a sign assignment, whose signs play no
role over the field with two elements, and let `U` be the span of the generators `U^m x` in
which the variable of a chosen column occurs.  It is stable under the differential of the complex
of the minus version, and the hat version is the homology of the quotient complex: in bidegree
`(d, s)`, the cycles of the induced differential among the classes of the combinations of
generators of bidegree `(d, s)`, modulo the boundaries of the classes of the combinations of
generators of bidegree `(d + 1, s)`. -/
theorem hat_eq_quotient (G : Diagram n) (u : G.Component → Fin n) (hu : ∀ c, G.comp (u c) = c)
    (T : SignAssignment n) (d : ℤ) (s : G.Component → ℚ) :
    let U := Finsupp.supported (ZMod 2) (ZMod 2)
      {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | ∃ i ∈ Finset.univ.image u, g.2 i ≠ 0}
    ∃ hU : U ≤ U.comap (G.blockedBoundary (ZMod 2) T.sign ∅),
      Nonempty ((G.gridLinkHomology u hu).2.1 d s ≃ₗ[ZMod 2]
        cyclesModBoundaries (U.mapQ U (G.blockedBoundary (ZMod 2) T.sign ∅) hU)
          ((G.gradedPiece (ZMod 2) ∅ d s).map U.mkQ)
          ((G.gradedPiece (ZMod 2) ∅ (d + 1) s).map U.mkQ)) := by
  have h := HomologySanity.gridHomology_eq_quotient G (ZMod 2) T (Finset.univ.image u) d s
  rw [HomologySanity.gridHomology_zmod_two G T.sign] at h
  exact h

/-- The tilde version in explicit form: its summand of bidegree `(d, s)` is the homology of the
free module on the grid states with the differential counting the empty rectangles that contain
no `X` and no `O`: the cycles among the combinations of the states `x` with `M(x) = d` and
`A(x) = s` modulo the boundaries of the combinations of the states with `M(x) = d + 1` and
`A(x) = s`.  The signs of a sign assignment `T` play no role over the field with two
elements. -/
theorem tilde_eq_states_complex (G : Diagram n) (u : G.Component → Fin n)
    (hu : ∀ c, G.comp (u c) = c) (T : SignAssignment n) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty ((G.gridLinkHomology u hu).2.2 d s ≃ₗ[ZMod 2]
      cyclesModBoundaries
        (Finsupp.linearCombination (ZMod 2) fun x : Equiv.Perm (Fin n) =>
          ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n =>
            r.src = x ∧ (∀ i, r.rect.chain (i, G.X i) = 0) ∧ ∀ i, r.rect.chain (i, G.O i) = 0),
            Finsupp.single r.tgt (((T.sign r : ℤ) : ZMod 2)))
        (Finsupp.supported (ZMod 2) (ZMod 2)
          {x : Equiv.Perm (Fin n) | G.maslov x = d ∧ G.alexander x = s})
        (Finsupp.supported (ZMod 2) (ZMod 2)
          {x : Equiv.Perm (Fin n) | G.maslov x = d + 1 ∧ G.alexander x = s})) := by
  have h := HomologySanity.tilde_eq_states_complex G (ZMod 2) T d s
  rw [HomologySanity.gridHomology_zmod_two G T.sign] at h
  exact h

end LinkHomologySanity

end Diagram

end Grid
