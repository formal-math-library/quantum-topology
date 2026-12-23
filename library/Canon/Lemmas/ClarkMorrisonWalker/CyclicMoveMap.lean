/-
A chain map of the cyclic closed third move.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveRelations
import Canon.Lemmas.ClarkMorrisonWalker.SpreadMatrix

/-!
# A chain map of the cyclic closed third move

If `ω ^ 2 = -1` the entries are unit multiples of the slides at the states of the retract and of the
surface from the state after the small circle, and on the state with the circle of the cap followed
by the slides; the coefficient at the first isotopy state is `ω ^ 2`.

## Main definitions and results

* `ClarkMorrisonWalker.CyclicClosure.moveMap`: the chain map.
* `ClarkMorrisonWalker.CyclicClosure.chainEntry_moveMap`: its entries.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure

open BarNatan CategoryTheory Sum Diagram Diagram.PD

set_option synthInstance.maxSize 32768

/-- The numbered states of the first side: low, circle, high, straight and the isotopy layer. -/
def num₀ : Fin 8 → frame₀.toCode.1.State :=
  ![low₀, circ₀, high₀, straight₀, iso₀, isoU₀, isoV₀, isoT₀]

/-- The numbered states of the second side, in the same order. -/
def num₁ : Fin 8 → frame₁.toCode.1.State :=
  ![low₁, circ₁, high₁, straight₁, iso₁, isoU₁, isoV₁, isoT₁]

/-- Every state of the first side has one number. -/
theorem num₀_bijective : Function.Bijective num₀ := by decide +kernel

/-- Every state of the second side has one number. -/
theorem num₁_bijective : Function.Bijective num₁ := by decide +kernel

/-- The edges of both cubes in these numbers. -/
def isEdge : Fin 8 → Fin 8 → Bool :=
  ![![false, true, false, true, true, false, false, false],
    ![false, false, true, false, false, true, false, false],
    ![false, false, false, false, false, false, false, true],
    ![false, false, true, false, false, false, true, false],
    ![false, false, false, false, false, true, true, false],
    ![false, false, false, false, false, false, false, true],
    ![false, false, false, false, false, false, false, true],
    ![false, false, false, false, false, false, false, false]]

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The edges whose saddle has the sign `-1`. -/
def negEdges : List (Fin 8 × Fin 8) := [(0, 3), (4, 5), (5, 7), (6, 7)]

/-- The sign of an edge in these numbers. -/
def edgeSign (i k : Fin 8) : R := if negEdges.contains (i, k) then -1 else 1

/-- The differential of the first cube in these numbers. -/
def diff₀ (i k : Fin 8) : stateObject R ω frame₀ (num₀ i) ⟶ stateObject R ω frame₀ (num₀ k) :=
  if isEdge i k then (edgeSign i k : R) • sad₀ (num₀ i) (num₀ k) else 0

/-- The differential of the second cube in these numbers. -/
def diff₁ (i k : Fin 8) : stateObject R ω frame₁ (num₁ i) ⟶ stateObject R ω frame₁ (num₁ k) :=
  if isEdge i k then (edgeSign i k : R) • sad₁ (num₁ i) (num₁ k) else 0

/-- A power of `-1` by the parity of the exponent. -/
theorem neg_one_pow_of_mod {n : ℕ} {p : Bool} (h : n % 2 = if p then 1 else 0) :
    (-1 : R) ^ n = if p then -1 else 1 := by
  rw [neg_one_pow_eq_pow_mod_two, h]
  cases p <;> simp

/-- The edges of the first cube are those of the table, with its signs. -/
theorem edgeMap₀ (i k : Fin 8) :
    frame₀.toCode.1.edgeMap frame₀.toCode.2 R ω (num₀ i) (num₀ k) = diff₀ i k := by
  have key : ∀ i k, (∃ c, num₀ i c = false ∧ num₀ k = Function.update (num₀ i) c true) ↔
      isEdge i k = true := by
    decide +kernel
  have sign : ∀ i k c, num₀ i c = false → num₀ k = Function.update (num₀ i) c true →
      frame₀.toCode.1.laterDisoriented frame₀.toCode.2 (num₀ i) c % 2 =
        if negEdges.contains (i, k) then 1 else 0 := by
    decide +kernel
  by_cases h : isEdge i k = true
  · rw [diff₀, if_pos h]
    obtain ⟨c, hc, hk⟩ := (key i k).2 h
    rw [edgeMap_edge hc hk, neg_one_pow_of_mod (sign i k c hc hk)]
    rfl
  · rw [diff₀, if_neg h]
    exact edgeMap_eq_zero fun he => h ((key i k).1 he)

/-- The edges of the second cube are those of the table, with its signs. -/
theorem edgeMap₁ (i k : Fin 8) :
    frame₁.toCode.1.edgeMap frame₁.toCode.2 R ω (num₁ i) (num₁ k) = diff₁ i k := by
  have key : ∀ i k, (∃ c, num₁ i c = false ∧ num₁ k = Function.update (num₁ i) c true) ↔
      isEdge i k = true := by
    decide +kernel
  have sign : ∀ i k c, num₁ i c = false → num₁ k = Function.update (num₁ i) c true →
      frame₁.toCode.1.laterDisoriented frame₁.toCode.2 (num₁ i) c % 2 =
        if negEdges.contains (i, k) then 1 else 0 := by
    decide +kernel
  by_cases h : isEdge i k = true
  · rw [diff₁, if_pos h]
    obtain ⟨c, hc, hk⟩ := (key i k).2 h
    rw [edgeMap_edge hc hk, neg_one_pow_of_mod (sign i k c hc hk)]
    rfl
  · rw [diff₁, if_neg h]
    exact edgeMap_eq_zero fun he => h ((key i k).1 he)

/-- The entries of the map at numbered states. -/
def moveEntry : ∀ i j : Fin 8,
    stateObject R ω frame₀ (num₀ i) ⟶ stateObject R ω frame₁ (num₁ j)
  | 1, 1 => -(ω : R) • (capHom ≫ sad₀ low₀ straight₀ ≫ homC)
  | 1, 3 => (ω : R) • (capHom ≫ sad₀ low₀ straight₀ ≫ homS)
  | 1, 4 => -(ω : R) • (capHom ≫ sad₀ low₀ iso₀ ≫ homP)
  | 2, 6 => (1 : R) • birth
  | 3, 1 => (1 : R) • homC
  | 3, 3 => (-1 : R) • homS
  | 4, 4 => (-1 : R) • homP
  | 5, 6 => (-1 : R) • homU
  | 6, 5 => (1 : R) • homV
  | 7, 7 => (-1 : R) • homT
  | _, _ => 0

/-- The pairs of numbers at which the map may have an entry. -/
def support : List (Fin 8 × Fin 8) :=
  [(1, 1), (1, 3), (1, 4), (2, 6), (3, 1), (3, 3), (4, 4), (5, 6), (6, 5), (7, 7)]

/-- Off its support the map vanishes. -/
theorem moveEntry_eq_zero : ∀ {i j : Fin 8}, support.contains (i, j) = false →
    (moveEntry i j : stateObject R ω frame₀ _ ⟶ _) = 0
    := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- The terms of the composite with the second differential at which neither factor vanishes. -/
theorem sum_left (i j : Fin 8) (S : Finset (Fin 8))
    (h : ∀ k, k ∉ S → (support.contains (i, k) && isEdge k j) = false) :
    ∑ k, (moveEntry i k : stateObject R ω frame₀ _ ⟶ _) ≫ diff₁ k j =
      ∑ k ∈ S, moveEntry i k ≫ diff₁ k j := by
  refine (Finset.sum_subset S.subset_univ fun k _ hk => ?_).symm
  rcases Bool.and_eq_false_iff.1 (h k hk) with h' | h'
  · rw [moveEntry_eq_zero h', Limits.zero_comp]
  · rw [diff₁, h', if_neg Bool.false_ne_true, Limits.comp_zero]

/-- The terms of the composite with the first differential at which neither factor vanishes. -/
theorem sum_right (i j : Fin 8) (S : Finset (Fin 8))
    (h : ∀ k, k ∉ S → (isEdge i k && support.contains (k, j)) = false) :
    ∑ k, (diff₀ i k : stateObject R ω frame₀ _ ⟶ _) ≫ moveEntry k j =
      ∑ k ∈ S, diff₀ i k ≫ moveEntry k j := by
  refine (Finset.sum_subset S.subset_univ fun k _ hk => ?_).symm
  rcases Bool.and_eq_false_iff.1 (h k hk) with h' | h'
  · rw [diff₀, h', if_neg Bool.false_ne_true, Limits.zero_comp]
  · rw [moveEntry_eq_zero h', Limits.comp_zero]

/-- The pairs between which a composite with a differential may be nonzero. -/
def meeting : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 3), (0, 4), (1, 2), (1, 5), (1, 6), (2, 7), (3, 2), (3, 5), (3, 6), (4, 5), (4, 6),
    (5, 7), (6, 7)]

/-- Outside these pairs every term of both composites vanishes. -/
theorem meeting_spec : ∀ i j : Fin 8, meeting.contains (i, j) = false → ∀ k,
    (support.contains (i, k) && isEdge k j) = false ∧
      (isEdge i k && support.contains (k, j)) = false := by
  decide +kernel

/-- Two paths with proportional composites and scalar factors agree. -/
theorem smul_path_eq {X Y Z W : DisCob R ω} {f : X ⟶ Y} {g : Y ⟶ W} {p : X ⟶ Z} {q : Z ⟶ W}
    {w a b c d : R} (h : f ≫ g = w • (p ≫ q)) (he : a * b * w = c * d) :
    (a • f) ≫ (b • g) = (c • p) ≫ (d • q) := by
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, h]
  exact congrArg (· • _) (by linear_combination he)

/-- Two paths with proportional composites and scalar factors cancel. -/
theorem smul_path_add_eq_zero {X Y Z W : DisCob R ω} {f : X ⟶ Y} {g : Y ⟶ W} {p : X ⟶ Z}
    {q : Z ⟶ W} {w a b c d : R} (h : f ≫ g = w • (p ≫ q)) (he : a * b * w + c * d = 0) :
    (a • f) ≫ (b • g) + (c • p) ≫ (d • q) = 0 := by
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, h, ← add_smul]
  exact (congrArg (· • _) (by linear_combination he)).trans (zero_smul R _)

/-- From the state with the circle the two ways onto the state after the circle agree. -/
theorem cap_SH :
    ((capHom : stateObject R ω frame₀ circ₀ ⟶ _) ≫ sad₀ low₀ straight₀ ≫ homC) ≫ sad₁ circ₁ high₁ =
      (capHom ≫ sad₀ low₀ straight₀ ≫ homS) ≫ sad₁ straight₁ high₁ := by
  simp only [Category.assoc]
  rw [square_SH]

/-- From the state with the circle the two ways into the isotopy layer on the straight side agree.
-/
theorem cap_SV :
    ((capHom : stateObject R ω frame₀ circ₀ ⟶ _) ≫ sad₀ low₀ straight₀ ≫ homC) ≫ sad₁ circ₁ isoU₁ =
      (capHom ≫ sad₀ low₀ iso₀ ≫ homP) ≫ sad₁ iso₁ isoU₁ := by
  simp only [Category.assoc]
  rw [← square_SV, ← square_PV, ← Category.assoc (sad₀ low₀ straight₀), square_low_isoV,
    Category.assoc]

/-- From the state with the circle the two ways into the isotopy layer on the side of the circle
agree. -/
theorem cap_SU (hω : (ω : R) ^ 2 = -1) :
    ((capHom : stateObject R ω frame₀ circ₀ ⟶ _) ≫ sad₀ low₀ straight₀ ≫ homS) ≫
      sad₁ straight₁ isoV₁ =
      (capHom ≫ sad₀ low₀ iso₀ ≫ homP) ≫ sad₁ iso₁ isoV₁ := by
  simp only [Category.assoc]
  rw [square_SU hω, square_PU hω]
  simp only [Preadditive.comp_neg]
  rw [← Category.assoc (sad₀ low₀ straight₀), square_low_high, ← Category.assoc (sad₀ low₀ iso₀),
    square_low_isoU, Category.assoc, Category.assoc, square_OU]

/-- **The map commutes with the differentials**, state by state. -/
theorem moveEntry_comm (hω : (ω : R) ^ 2 = -1) (i j : Fin 8) :
    ∑ k, (moveEntry i k : stateObject R ω frame₀ _ ⟶ _) ≫ diff₁ k j =
      ∑ k, diff₀ i k ≫ moveEntry k j := by
  have hc : ∀ {Z : DisCob R ω} (x : stateObject R ω frame₀ low₀ ⟶ Z),
      sad₀ low₀ circ₀ ≫ capHom ≫ x = (ω : R) • x := fun x => by
    rw [← Category.assoc, saddle_capCircle, Linear.smul_comp, Category.id_comp]
  have hω' : (ω : R) * ω = -1 := by rw [← sq, hω]
  by_cases h : meeting.contains (i, j) = false
  · rw [sum_left i j ∅ fun k _ => (meeting_spec i j h k).1,
      sum_right i j ∅ fun k _ => (meeting_spec i j h k).2, Finset.sum_empty, Finset.sum_empty]
  simp only [Bool.not_eq_false, meeting, List.contains_iff_mem, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl,
      rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl,
      rfl⟩
  · rw [sum_left _ _ ∅ (by decide +kernel), sum_right _ _ {1, 3} (by decide +kernel),
    Finset.sum_empty,
      Finset.sum_pair (by decide)]
    exact (smul_path_add_eq_zero (hc _) (by simp [edgeSign, negEdges, hω'])).symm
  · rw [sum_left _ _ ∅ (by decide +kernel), sum_right _ _ {1, 3} (by decide +kernel),
    Finset.sum_empty,
      Finset.sum_pair (by decide)]
    exact (smul_path_add_eq_zero (hc _) (by simp [edgeSign, negEdges, hω'])).symm
  · rw [sum_left _ _ ∅ (by decide +kernel), sum_right _ _ {1, 4} (by decide +kernel),
    Finset.sum_empty,
      Finset.sum_pair (by decide)]
    exact (smul_path_add_eq_zero (hc _) (by simp [edgeSign, negEdges, hω'])).symm
  · rw [sum_left _ _ {1, 3} (by decide +kernel), sum_right _ _ ∅ (by decide +kernel),
    Finset.sum_pair (by decide),
      Finset.sum_empty]
    exact smul_path_add_eq_zero (cap_SH.trans (one_smul R _).symm) (by simp [edgeSign, negEdges])
  · rw [sum_left _ _ {1, 4} (by decide +kernel), sum_right _ _ ∅ (by decide +kernel),
    Finset.sum_pair (by decide),
      Finset.sum_empty]
    exact smul_path_add_eq_zero (cap_SV.trans (one_smul R _).symm) (by simp [edgeSign, negEdges])
  · rw [sum_left _ _ {3, 4} (by decide +kernel), sum_right _ _ {2, 5} (by decide +kernel),
    Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]
    exact (smul_path_add_eq_zero ((cap_SU hω).trans (one_smul R _).symm) (by simp [edgeSign,
      negEdges])).trans
      (smul_path_add_eq_zero (square_OU.trans (one_smul R _).symm) (by simp [edgeSign,
        negEdges])).symm
  · rw [sum_left _ _ {6} (by decide +kernel), sum_right _ _ {7} (by decide +kernel),
    Finset.sum_singleton,
      Finset.sum_singleton]
    exact smul_path_eq (square_HT.trans (one_smul R _).symm) (by simp [edgeSign, negEdges])
  · rw [sum_left _ _ {1, 3} (by decide +kernel), sum_right _ _ ∅ (by decide +kernel),
    Finset.sum_pair (by decide),
      Finset.sum_empty]
    exact smul_path_add_eq_zero (square_SH.trans (one_smul R _).symm) (by simp [edgeSign, negEdges])
  · rw [sum_left _ _ {1} (by decide +kernel), sum_right _ _ {6} (by decide +kernel),
    Finset.sum_singleton,
      Finset.sum_singleton]
    exact smul_path_eq (square_SV.symm.trans (one_smul R _).symm) (by simp [edgeSign, negEdges])
  · rw [sum_left _ _ {3} (by decide +kernel), sum_right _ _ {2} (by decide +kernel),
    Finset.sum_singleton,
      Finset.sum_singleton]
    exact smul_path_eq ((square_SU hω).trans (neg_one_smul R _).symm) (by simp [edgeSign, negEdges])
  · rw [sum_left _ _ {4} (by decide +kernel), sum_right _ _ {6} (by decide +kernel),
    Finset.sum_singleton,
      Finset.sum_singleton]
    exact smul_path_eq (square_PV.symm.trans (one_smul R _).symm) (by simp [edgeSign, negEdges])
  · rw [sum_left _ _ {4} (by decide +kernel), sum_right _ _ {5} (by decide +kernel),
    Finset.sum_singleton,
      Finset.sum_singleton]
    exact smul_path_eq ((square_PU hω).trans (neg_one_smul R _).symm) (by simp [edgeSign, negEdges])
  · rw [sum_left _ _ {6} (by decide +kernel), sum_right _ _ {7} (by decide +kernel),
    Finset.sum_singleton,
      Finset.sum_singleton]
    exact smul_path_eq (square_UT.symm.trans (one_smul R _).symm) (by simp [edgeSign, negEdges])
  · rw [sum_left _ _ {5} (by decide +kernel), sum_right _ _ {7} (by decide +kernel),
    Finset.sum_singleton,
      Finset.sum_singleton]
    exact smul_path_eq ((square_VT hω).trans (neg_one_smul R _).symm) (by simp [edgeSign, negEdges])

/-- The entries of the map at all pairs of states. -/
def entry (a : frame₀.toCode.1.State) (b : frame₁.toCode.1.State) :
    stateObject R ω frame₀ a ⟶ stateObject R ω frame₁ b :=
  spread (X := stateObject R ω frame₀) (Y := stateObject R ω frame₁) num₀ num₁ moveEntry a b

/-- The entry between numbered states. -/
theorem entry_num (i j : Fin 8) :
    entry (num₀ i) (num₁ j) = (moveEntry i j : stateObject R ω frame₀ _ ⟶ _) :=
  spread_apply (X := stateObject R ω frame₀) (Y := stateObject R ω frame₁) num₀_bijective.1
    num₁_bijective.1
    moveEntry i j

/-- The entries join states of one height. -/
theorem entry_eq_zero_of_height {a : frame₀.toCode.1.State} {b : frame₁.toCode.1.State}
    (h : frame₁.toCode.1.stateHeight frame₁.toCode.2 b ≠
      frame₀.toCode.1.stateHeight frame₀.toCode.2 a) :
    (entry a b : stateObject R ω frame₀ a ⟶ _) = 0 := by
  obtain ⟨i, rfl⟩ := num₀_bijective.2 a
  obtain ⟨j, rfl⟩ := num₁_bijective.2 b
  have key : ∀ i j, support.contains (i, j) = true →
      frame₁.toCode.1.stateHeight frame₁.toCode.2 (num₁ j) =
        frame₀.toCode.1.stateHeight frame₀.toCode.2 (num₀ i) := by
    decide +kernel
  rw [entry_num]
  exact moveEntry_eq_zero (Bool.eq_false_iff.2 fun hs => h (key i j hs))

/-- An entry of a differential raises the height by one. -/
theorem edgeMap_eq_zero_of_height {D : PD} {o : D.Orientation} {s t : D.State}
    (h : D.stateHeight o t ≠ D.stateHeight o s + 1) :
    D.edgeMap o R ω s t = 0 :=
  edgeMap_eq_zero fun ⟨c, hc, e⟩ => h (e ▸ D.stateHeight_update o s c hc)

/-- The map commutes with the differentials at any two states. -/
theorem entry_comm (hω : (ω : R) ^ 2 = -1) (a : frame₀.toCode.1.State) (b : frame₁.toCode.1.State) :
    ∑ t, (entry a t : stateObject R ω frame₀ a ⟶ _) ≫
      frame₁.toCode.1.edgeMap frame₁.toCode.2 R ω t b =
      ∑ t, frame₀.toCode.1.edgeMap frame₀.toCode.2 R ω a t ≫ entry t b := by
  obtain ⟨i, rfl⟩ := num₀_bijective.2 a
  obtain ⟨j, rfl⟩ := num₁_bijective.2 b
  rw [sum_numbered num₁_bijective, sum_numbered num₀_bijective]
  simp only [entry_num, edgeMap₀, edgeMap₁]
  exact moveEntry_comm hω i j

/-- **The chain map of the cyclic closed third move.** -/
def moveMap (hω : (ω : R) ^ 2 = -1) : recordComplex R ω frame₀ ⟶ recordComplex R ω frame₁ where
  f _ := fun s t => entry s.1 t.1
  comm' r r' hr := by
    subst hr
    refine (congrArg (_ ≫ ·) (CochainComplex.of_d (frame₁.toCode.1.cubeObj frame₁.toCode.2 _ _)
      (frame₁.toCode.1.cubeDifferential frame₁.toCode.2 R ω) r)).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ _) (CochainComplex.of_d
      (frame₀.toCode.1.cubeObj frame₀.toCode.2 _ _)
      (frame₀.toCode.1.cubeDifferential frame₀.toCode.2 R ω) r)).symm
    funext s u
    refine (Mat_.comp_apply _ _ _ _).trans (Eq.trans ?_ (Mat_.comp_apply _ _ _ _).symm)
    refine (sum_layer (P := fun t => frame₁.toCode.1.stateHeight frame₁.toCode.2 t = r)
      (fun t => entry s.1 t ≫ frame₁.toCode.1.edgeMap frame₁.toCode.2 R ω t u.1)
      fun t ht => ?_).trans ((entry_comm hω s.1 u.1).trans (sum_layer
        (P := fun t => frame₀.toCode.1.stateHeight frame₀.toCode.2 t = r + 1)
        (fun t => frame₀.toCode.1.edgeMap frame₀.toCode.2 R ω s.1 t ≫ entry t u.1)
        fun t ht => ?_).symm)
    · rw [entry_eq_zero_of_height fun e => ht (e.trans s.2), Limits.zero_comp]
    · rw [edgeMap_eq_zero_of_height fun e => ht (e.trans (congrArg (· + 1) s.2)), Limits.zero_comp]

/-- The entries of the chain map. -/
theorem chainEntry_moveMap (hω : (ω : R) ^ 2 = -1) (a : frame₀.toCode.1.State) (b :
    frame₁.toCode.1.State) :
    chainEntry (moveMap hω) a b = entry a b := by
  by_cases h : frame₁.toCode.1.stateHeight frame₁.toCode.2 b =
      frame₀.toCode.1.stateHeight frame₀.toCode.2 a
  · exact dif_pos h
  · exact (dif_neg h).trans (entry_eq_zero_of_height h).symm

end ClarkMorrisonWalker.CyclicClosure

end
