import Canon.GarsideBaxter.CoxeterInterval
import Canon.Lemmas.GarsideBaxter.Artin.Hurwitz
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.FinCases

/-!
# Tests for reflection length, intervals and Coxeter elements

The infinite dihedral group, the affine Coxeter group of rank two, is the main example: all
rotations other than the identity have reflection length two, every reflection lies below the
Coxeter element `r 1`, and the Coxeter elements are the two generating rotations. The general
properties are the value one at reflections, the parity, the description of the interval by
prefixes of shortest words, its symmetry and balancedness, and the effect of conjugating the
simple reflections. A Coxeter element has both lengths equal to the
rank.
-/

namespace GarsideBaxter.CoxeterIntervalSanity

open DihedralGroup

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The Coxeter matrix of the infinite dihedral group. -/
def matrix : CoxeterMatrix (Fin 2) where
  M := !![1, 0; 0, 1]
  isSymm := by decide
  diagonal := by decide
  off_diagonal i i' h := by fin_cases i <;> fin_cases i' <;> simp_all

/-- The reflections `x ↦ -x` and `x ↦ 1 - x` as values of the two generators. -/
theorem isLiftable_sr : matrix.IsLiftable fun i : Fin 2 => DihedralGroup.sr ((i : ℕ) : ZMod 0) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [matrix]

/-- The map from the Coxeter group of the matrix to the dihedral group. -/
def toDihedral : matrix.Group →* DihedralGroup 0 :=
  matrix.toCoxeterSystem.lift ⟨_, isLiftable_sr⟩

theorem toDihedral_simple (i : Fin 2) :
    toDihedral (matrix.simple i) = sr ((i : ℕ) : ZMod 0) :=
  matrix.toCoxeterSystem.lift_apply_simple isLiftable_sr i

/-- A residue modulo zero, read as the integer that it is. -/
def toInt : ZMod 0 →+ ℤ :=
  AddMonoidHom.id ℤ

theorem toInt_injective : Function.Injective toInt :=
  fun _ _ h => h

theorem toInt_one : toInt 1 = 1 :=
  rfl

/-- The inverse map on elements. -/
def ofDihedral : DihedralGroup 0 → matrix.Group
  | .r i => (matrix.simple 0 * matrix.simple 1) ^ toInt i
  | .sr i => matrix.simple 0 * (matrix.simple 0 * matrix.simple 1) ^ toInt i

theorem toDihedral_ofDihedral (g : DihedralGroup 0) : toDihedral (ofDihedral g) = g := by
  rcases g with i | i <;> simp [ofDihedral, toDihedral_simple] <;> exact Int.cast_id

theorem simple_mul_ofDihedral (j : Fin 2) (g : DihedralGroup 0) :
    matrix.simple j * ofDihedral g = ofDihedral (sr ((j : ℕ) : ZMod 0) * g) := by
  have h : ∀ k : Fin 2, matrix.simple k * matrix.simple k = 1 :=
    matrix.toCoxeterSystem.simple_mul_simple_self
  have h1 : matrix.simple 1 = matrix.simple 0 * (matrix.simple 0 * matrix.simple 1) := by
    rw [← mul_assoc, h, one_mul]
  have h01 : (matrix.simple 0 * matrix.simple 1)⁻¹ = matrix.simple 1 * matrix.simple 0 :=
    inv_eq_of_mul_eq_one_right (by rw [mul_assoc, ← mul_assoc (matrix.simple 1), h, one_mul, h])
  rcases g with i | i <;> fin_cases j
  · simp [ofDihedral]
  · simp only [sr_mul_r, ofDihedral, Fin.reduceFinMk, Nat.cast_one, map_add, toInt_one]
    rw [zpow_add, zpow_one, ← mul_assoc, ← h1]
  · simp only [sr_mul_sr, ofDihedral, Fin.zero_eta, Nat.cast_zero, sub_zero]
    rw [← mul_assoc, h, one_mul]
  · simp only [sr_mul_sr, ofDihedral, Fin.reduceFinMk, Nat.cast_one, map_sub,
      toInt_one]
    rw [zpow_sub, zpow_one, ((Commute.refl _).zpow_left _).inv_right.eq, h01, mul_assoc]

theorem ofDihedral_toDihedral (g : matrix.Group) : ofDihedral (toDihedral g) = g := by
  induction g using matrix.toCoxeterSystem.simple_induction_left with
  | one => rw [map_one, DihedralGroup.one_def]; simp [ofDihedral, -r_zero]
  | mul_simple_left g j ih =>
    rw [CoxeterMatrix.toCoxeterSystem_simple, map_mul, toDihedral_simple, ← simple_mul_ofDihedral,
      ih]

/-- The infinite dihedral group with its two generating reflections. -/
def infiniteDihedral : CoxeterSystem matrix (DihedralGroup 0) :=
  ⟨({ toFun := toDihedral
      invFun := ofDihedral
      left_inv := ofDihedral_toDihedral
      right_inv := toDihedral_ofDihedral
      map_mul' := map_mul toDihedral } : matrix.Group ≃* DihedralGroup 0).symm⟩

theorem infiniteDihedral_simple (i : Fin 2) :
    infiniteDihedral.simple i = sr ((i : ℕ) : ZMod 0) :=
  toDihedral_simple i

/-- The reflections of the infinite dihedral group are exactly its orientation reversing
elements. -/
theorem isReflection_iff (g : DihedralGroup 0) :
    infiniteDihedral.IsReflection g ↔ ∃ i, g = sr i := by
  constructor
  · rintro ⟨g, j, rfl⟩
    rw [infiniteDihedral_simple]
    rcases g with i | i <;> simp
  · rintro ⟨i, rfl⟩
    obtain ⟨k, rfl | rfl⟩ : ∃ k : ZMod 0, i = k + k ∨ i = 1 + (k + k) :=
      ⟨((toInt i / 2 : ℤ) : ZMod 0), by
        show toInt i = toInt i / 2 + toInt i / 2 ∨ toInt i = 1 + (toInt i / 2 + toInt i / 2)
        omega⟩
    · refine ⟨r (-k), 0, ?_⟩
      simp only [infiniteDihedral_simple, inv_r, r_mul_sr, sr_mul_r, Fin.val_zero, Nat.cast_zero]
      exact congrArg sr (by ring)
    · refine ⟨r (-k), 1, ?_⟩
      simp only [infiniteDihedral_simple, inv_r, r_mul_sr, sr_mul_r, Fin.val_one, Nat.cast_one]
      exact congrArg sr (by ring)

/-- A reflection has reflection length one. -/
theorem reflectionLength_of_isReflection {t : W} (ht : cs.IsReflection t) :
    reflectionLength cs t = 1 := by
  refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 fun h => ?_)
  · simpa using reflectionLength_prod_le cs (l := [t]) (by simpa using ht)
  · have := ht.odd_length
    rw [eq_one_of_reflectionLength_eq_zero cs h] at this
    simp at this

/-- Reflection length one means being a reflection. -/
theorem reflectionLength_eq_one_iff (t : W) :
    reflectionLength cs t = 1 ↔ cs.IsReflection t := by
  refine ⟨fun h => ?_, reflectionLength_of_isReflection cs⟩
  obtain ⟨l, hl, hlr, rfl⟩ := exists_minimal_reflection_word cs t
  obtain ⟨r, rfl⟩ := List.length_eq_one_iff.1 (hl.trans h)
  simpa using hlr r (by simp)

/-- The reflection length is congruent to the Coxeter length modulo two. -/
theorem reflectionLength_mod_two (u : W) : reflectionLength cs u % 2 = cs.length u % 2 := by
  obtain ⟨l, hl, hlr, rfl⟩ := exists_minimal_reflection_word cs u
  rw [← hl]
  clear hl
  induction l with
  | nil => simp
  | cons t l ih =>
    have := ih fun r hr => hlr r (List.mem_cons_of_mem _ hr)
    have := (hlr t List.mem_cons_self).odd_length
    rw [List.prod_cons, List.length_cons, cs.length_mul_mod_two]
    rw [Nat.odd_iff] at this
    omega

/-- In the infinite dihedral group a rotation other than the identity has reflection length two,
whatever its Coxeter length. -/
theorem reflectionLength_r {i : ZMod 0} (hi : i ≠ 0) :
    reflectionLength infiniteDihedral (r i) = 2 := by
  have h : reflectionLength infiniteDihedral (r i) ≤ 2 := by
    have := reflectionLength_prod_le infiniteDihedral (l := [sr 0, sr i])
      (by simp [isReflection_iff])
    simpa using this
  have h1 : reflectionLength infiniteDihedral (r i) ≠ 1 := fun h1 => by
    obtain ⟨j, hj⟩ := (isReflection_iff _).1 ((reflectionLength_eq_one_iff _ _).1 h1)
    cases hj
  have h0 : reflectionLength infiniteDihedral (r i) ≠ 0 := fun h0 => by
    have := eq_one_of_reflectionLength_eq_zero _ h0
    rw [one_def] at this
    exact hi (r.inj this)
  omega

/-- In the infinite dihedral group every reflection has reflection length one. -/
theorem reflectionLength_sr (i : ZMod 0) : reflectionLength infiniteDihedral (sr i) = 1 :=
  reflectionLength_of_isReflection _ ((isReflection_iff _).2 ⟨i, rfl⟩)

/-- The interval below a Coxeter element of the infinite dihedral group consists of the
identity, the Coxeter element and all the infinitely many reflections. -/
theorem mem_interval_infiniteDihedral (g : DihedralGroup 0) :
    g ∈ reflectionInterval infiniteDihedral (r 1) ↔ g = 1 ∨ g = r 1 ∨ ∃ i, g = sr i := by
  rw [mem_reflectionInterval, reflectionLength_r (by decide)]
  rcases g with i | i
  · by_cases h0 : i = 0
    · subst h0
      simp [reflectionLength_r (show (1 : ZMod 0) ≠ 0 by decide)]
    rw [reflectionLength_r h0, inv_r, r_mul_r]
    by_cases h1 : i = 1
    · subst h1
      simp
    · have h : -i + 1 ≠ 0 := fun h => h1 (neg_add_eq_zero.1 h)
      rw [reflectionLength_r h]
      simp [DihedralGroup.one_def, h0, h1, -r_zero]
  · rw [reflectionLength_sr, inv_sr, sr_mul_r, reflectionLength_sr]
    exact iff_of_true rfl (Or.inr (Or.inr ⟨i, rfl⟩))

/-- The interval below a Coxeter element of the infinite dihedral group is infinite. -/
theorem infinite_interval_infiniteDihedral :
    (reflectionInterval infiniteDihedral (r 1)).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => sr (n : ZMod 0))
    (fun m n h => by simpa using h)
    fun n => (mem_interval_infiniteDihedral _).2 (Or.inr (Or.inr ⟨_, rfl⟩))

/-- The square of the Coxeter element is not in the interval. -/
theorem sq_not_mem_interval :
    r 2 ∉ reflectionInterval infiniteDihedral (r (1 : ZMod 0)) := by
  rw [mem_interval_infiniteDihedral]
  rintro (h | h | ⟨i, h⟩)
  · exact absurd (r.inj h) (by decide)
  · exact absurd (r.inj h) (by decide)
  · cases h

/-- An element lies in the interval exactly when some shortest reflection word for the top has a
shortest word for it as a prefix. -/
theorem mem_reflectionInterval_iff_prefix (w u : W) :
    u ∈ reflectionInterval cs w ↔ ∃ l l' : List W, (∀ t ∈ l ++ l', cs.IsReflection t) ∧
      (l ++ l').length = reflectionLength cs w ∧ (l ++ l').prod = w ∧ l.prod = u := by
  constructor
  · intro h
    obtain ⟨l, hl, hlr, rfl⟩ := exists_minimal_reflection_word cs u
    obtain ⟨l', hl', hlr', hp⟩ := exists_minimal_reflection_word cs (l.prod⁻¹ * w)
    refine ⟨l, l', fun t ht => (List.mem_append.1 ht).elim (hlr t) (hlr' t), ?_, ?_, rfl⟩
    · rw [List.length_append, hl, hl', h]
    · rw [List.prod_append, hp, mul_inv_cancel_left]
  · rintro ⟨l, l', hr, hlen, rfl, rfl⟩
    rw [mem_reflectionInterval]
    have h₁ := reflectionLength_prod_le cs (l := l) fun t ht => hr t (List.mem_append_left _ ht)
    have h₂ := reflectionLength_prod_le cs (l := l') fun t ht => hr t (List.mem_append_right _ ht)
    have h₃ := reflectionLength_mul_le cs l.prod l'.prod
    rw [List.prod_append, inv_mul_cancel_left]
    rw [List.length_append, List.prod_append] at hlen
    omega

/-- The complement of an element of the interval lies in the interval. -/
theorem complement_mem {w u : W} (h : u ∈ reflectionInterval cs w) :
    u⁻¹ * w ∈ reflectionInterval cs w := by
  rw [mem_reflectionInterval] at h ⊢
  have e : (u⁻¹ * w)⁻¹ * w = w⁻¹ * u * w⁻¹⁻¹ := by group
  rw [e, reflectionLength_conj]
  omega

/-- The interval is balanced: the left complement of an element has the same length as the
right one. -/
theorem reflectionLength_complement_left (u w : W) :
    reflectionLength cs (w * u⁻¹) = reflectionLength cs (u⁻¹ * w) := by
  rw [← reflectionLength_conj cs u (u⁻¹ * w)]
  simp

/-- So left complements define the same interval. -/
theorem mem_reflectionInterval_iff_left (w u : W) :
    u ∈ reflectionInterval cs w ↔
      reflectionLength cs (w * u⁻¹) + reflectionLength cs u = reflectionLength cs w := by
  rw [reflectionLength_complement_left, add_comm, mem_reflectionInterval]

/-- A conjugate set of simple reflections gives the same reflections. -/
theorem isReflection_map_conj (g t : W) :
    (cs.map (MulAut.conj g)).IsReflection t ↔ cs.IsReflection t := by
  constructor
  · rintro ⟨u, i, rfl⟩
    exact ⟨u * g, i, by simp [mul_assoc]⟩
  · rintro ⟨u, i, rfl⟩
    exact ⟨u * g⁻¹, i, by simp [mul_assoc]⟩

/-- A conjugate set of simple reflections gives the same reflection length. -/
theorem reflectionLength_map_conj (g u : W) :
    reflectionLength (cs.map (MulAut.conj g)) u = reflectionLength cs u := by
  simp only [reflectionLength, isReflection_map_conj]

/-- The Coxeter elements for a conjugate set of simple reflections are the conjugates. -/
theorem isCoxeterElement_map_conj (g w : W) :
    IsCoxeterElement (cs.map (MulAut.conj g)) (g * w * g⁻¹) ↔ IsCoxeterElement cs w := by
  have h : ∀ l : List B,
      (cs.map (MulAut.conj g)).wordProd l = g * cs.wordProd l * g⁻¹ := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, ih]; simp
  simp only [IsCoxeterElement, h, mul_left_inj, mul_right_inj]

/-- The interval below the identity is the identity alone. -/
theorem mem_interval_one (u : W) : u ∈ reflectionInterval cs 1 ↔ u = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ one_mem_reflectionInterval cs 1⟩
  rw [mem_reflectionInterval, reflectionLength_one] at h
  exact eq_one_of_reflectionLength_eq_zero cs (by omega)

/-- Below a reflection there are only the identity and that reflection. -/
theorem mem_interval_reflection {t : W} (ht : cs.IsReflection t) (u : W) :
    u ∈ reflectionInterval cs t ↔ u = 1 ∨ u = t := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [mem_reflectionInterval, reflectionLength_of_isReflection cs ht] at h
    by_cases h0 : reflectionLength cs u = 0
    · exact Or.inl (eq_one_of_reflectionLength_eq_zero cs h0)
    · exact Or.inr (inv_mul_eq_one.1
        (eq_one_of_reflectionLength_eq_zero cs (u := u⁻¹ * t) (by omega)))
  · rintro (rfl | rfl)
    · exact one_mem_reflectionInterval cs t
    · exact self_mem_reflectionInterval cs _

/-- The Coxeter elements of the infinite dihedral group are the two generating rotations. -/
theorem isCoxeterElement_infiniteDihedral (g : DihedralGroup 0) :
    IsCoxeterElement infiniteDihedral g ↔ g = r 1 ∨ g = r (-1) := by
  constructor
  · rintro ⟨l, hnd, hall, rfl⟩
    have hlen : l.length = 2 := by
      have := List.toFinset_card_of_nodup hnd
      rw [show l.toFinset = Finset.univ from Finset.eq_univ_of_forall fun i => by simp [hall i]]
        at this
      simpa using this.symm
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
    have hab : a ≠ b := by simpa using hnd
    fin_cases a <;> fin_cases b <;> simp_all [CoxeterSystem.wordProd, infiniteDihedral_simple]
  · rintro (rfl | rfl)
    · exact ⟨[0, 1], by simp, by decide,
        by simp [CoxeterSystem.wordProd, infiniteDihedral_simple]⟩
    · exact ⟨[1, 0], by simp, by decide,
        by simp [CoxeterSystem.wordProd, infiniteDihedral_simple]⟩

/-- Neither the identity nor a generator is a Coxeter element of the infinite dihedral group. -/
theorem not_isCoxeterElement_infiniteDihedral :
    ¬ IsCoxeterElement infiniteDihedral (1 : DihedralGroup 0) ∧
      ¬ IsCoxeterElement infiniteDihedral (sr 0) ∧
      ¬ IsCoxeterElement infiniteDihedral (r 2) := by
  simp only [isCoxeterElement_infiniteDihedral, DihedralGroup.one_def]
  decide

/-- A Coxeter element has the parity of the number of generators. -/
theorem length_mod_two_of_isCoxeterElement [Fintype B] {w : W} (hw : IsCoxeterElement cs w) :
    cs.length w % 2 = Fintype.card B % 2 := by
  classical
  obtain ⟨l, hnd, hall, rfl⟩ := hw
  rw [show Fintype.card B = l.length from by
    rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_univ]
    congr 1
    exact (Finset.eq_univ_of_forall fun i => by simp [hall i]).symm]
  clear hnd hall
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [cs.wordProd_cons, cs.length_mul_mod_two, cs.length_simple, List.length_cons]
    omega

/-- The inverse of a Coxeter element is a Coxeter element, for the reversed order. -/
theorem isCoxeterElement_inv {w : W} (hw : IsCoxeterElement cs w) : IsCoxeterElement cs w⁻¹ := by
  obtain ⟨l, hnd, hall, rfl⟩ := hw
  exact ⟨l.reverse, List.nodup_reverse.2 hnd, fun i => List.mem_reverse.2 (hall i),
    cs.wordProd_reverse l⟩

/-- With one generator the Coxeter element is the generator. -/
theorem isCoxeterElement_unique [Unique B] (w : W) :
    IsCoxeterElement cs w ↔ w = cs.simple default := by
  constructor
  · rintro ⟨_ | ⟨a, _ | ⟨b, l⟩⟩, hnd, hall, rfl⟩
    · exact absurd (hall default) (by simp)
    · rw [cs.wordProd_singleton, Subsingleton.elim a default]
    · exact absurd (Subsingleton.elim a b) fun hab => (List.nodup_cons.1 hnd).1 (by simp [hab])
  · rintro rfl
    exact ⟨[default], by simp, fun i => by simp [Subsingleton.elim i default],
      cs.wordProd_singleton _⟩

/-- A Coxeter element has the rank as its reflection length, so the interval below it has rank
the number of simple reflections. -/
theorem reflectionLength_coxeterElement [Fintype B] {w : W} (hw : IsCoxeterElement cs w) :
    reflectionLength cs w = Fintype.card B := by
  classical
  obtain ⟨l, hl, hmem, rfl⟩ := hw
  rw [reflectionLength_wordProd cs hl, ← List.toFinset_card_of_nodup hl,
    Finset.eq_univ_of_forall fun i => List.mem_toFinset.2 (hmem i), Finset.card_univ]

/-- A Coxeter element has the rank as its Coxeter length, whereas its conjugates may be longer. -/
theorem length_coxeterElement [Fintype B] {w : W} (hw : IsCoxeterElement cs w) :
    cs.length w = Fintype.card B := by
  refine le_antisymm ?_ ?_
  · obtain ⟨l, hl, -, rfl⟩ := hw
    exact (cs.length_wordProd_le l).trans hl.length_le_card
  · rw [← reflectionLength_coxeterElement cs hw]
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    have h := reflectionLength_prod_le cs (l := ω.map cs.simple) fun t ht => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
      exact cs.isReflection_simple i
    rwa [List.length_map, ← hω.eq] at h

/-- Moving the first letter to the end gives a Coxeter element again, so the simple reflection
conjugates one Coxeter element to another. -/
theorem isCoxeterElement_simple_conj {i : B} {l : List B} (hl : (i :: l).Nodup)
    (hmem : ∀ j, j ∈ i :: l) :
    IsCoxeterElement cs (cs.simple i * cs.wordProd (i :: l) * cs.simple i) :=
  ⟨l ++ [i], List.nodup_append_comm.1 hl,
    fun j => by simpa [or_comm] using hmem j, by simp [cs.wordProd_cons, cs.wordProd_append]⟩

/-- In type `A₃` the product of the generators along the diagram is a Coxeter element, although
neither of its splittings into two blocks has commuting blocks. -/
theorem isCoxeterElement_A_three :
    IsCoxeterElement (CoxeterMatrix.A 3).toCoxeterSystem
      ((CoxeterMatrix.A 3).toCoxeterSystem.wordProd [0, 1, 2]) :=
  ⟨[0, 1, 2], by decide, by decide, rfl⟩

end GarsideBaxter.CoxeterIntervalSanity
