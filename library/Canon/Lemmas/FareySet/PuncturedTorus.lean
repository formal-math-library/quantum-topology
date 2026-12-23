import Canon.Lemmas.FareySet.FareyTriangulation

/-!
# The Farey triangulation of the torus with one puncture

The commutator subgroup of the modular group is a free group on two generators that maps
isomorphically onto the fundamental group of the torus with one puncture, acting on the upper half
plane: the Farey triangulation is invariant under it and gives the ideal triangulation of the
torus with three edges and two faces. In this file the subgroup is described by congruences
modulo `3` and modulo `4`, the three edges of the torus are the three classes of edges of the
Farey triangulation read modulo `3`, and the numbers of corners between the edges are computed:
the two faces have the same cyclic order of their sides, so that the antisymmetric adjacency
matrix has the entries `2` and `-2` off the diagonal.

## Main definitions

* `FareySet.Modular.torusGroup`: the subgroup of the modular group, by congruences modulo `3`
  and `4`.
* `FareySet.Modular.torusLabel`: the labelling of the edges of the Farey triangulation by the
  three edges of the torus.
* `FareySet.Modular.puncturedTorus`: the Farey triangulation as an ideal triangulation of the
  torus with one puncture.

## Main results

* `FareySet.Modular.isFareyAction_torusGroup`: the subgroup has no element of finite order.
* `FareySet.Modular.isPretransitive_torusGroup`: the subgroup acts transitively on the cusps, so
  that the surface has one puncture.
* `FareySet.Modular.torusLabel_ne`: the three sides of a face are lifts of three different edges.
* `FareySet.Modular.cornerCount_puncturedTorus`, `FareySet.Modular.adjacency_puncturedTorus`:
  the numbers of corners and the adjacency matrix of the torus with one puncture.
* `FareySet.Modular.exists_isFlip_puncturedTorus`: a diagonal exchange of the torus.
-/

namespace FareySet

namespace Modular

open scoped MatrixGroups

/-! ### The fundamental group of the torus with one puncture -/

/-- The determinant of a matrix of the modular group, read in a quotient of the integers. -/
theorem det_intCast (g : SL(2, ℤ)) (n : ℕ) :
    ((g 0 0 : ℤ) : ZMod n) * (g 1 1 : ℤ) - (g 0 1 : ℤ) * (g 1 0 : ℤ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  have h' := congrArg (Int.cast : ℤ → ZMod n) h
  push_cast at h'
  exact h'

/-- The condition modulo `3`: the matrix with rows `(a, b)` and `(c, d)` has trace zero or is a
scalar matrix. Among the matrices of determinant one modulo `3` these form the quaternion
group. -/
def IsQuaternion (a b c d : ZMod 3) : Prop :=
  a + d = 0 ∨ (b = 0 ∧ c = 0 ∧ a = d)

instance (a b c d : ZMod 3) : Decidable (IsQuaternion a b c d) := by
  unfold IsQuaternion
  infer_instance

/-- The condition modulo `4`: the matrix with rows `(a, b)` and `(c, d)` has trace `-1`, or its
entries `b` and `c` are even and `a + b + c = 1`. Among the matrices of determinant one modulo
`4` these form the alternating group on four letters: eight elements of order `3` and a group
of four elements. -/
def IsAlternating (a b c d : ZMod 4) : Prop :=
  a + d = 3 ∨ (2 * b = 0 ∧ 2 * c = 0 ∧ a + b + c = 1)

instance (a b c d : ZMod 4) : Decidable (IsAlternating a b c d) := by
  unfold IsAlternating
  infer_instance

/-- The condition modulo `3` is stable under products. -/
theorem isQuaternion_mul : ∀ a b c d a' b' c' d' : ZMod 3, a * d - b * c = 1 →
    a' * d' - b' * c' = 1 → IsQuaternion a b c d → IsQuaternion a' b' c' d' →
    IsQuaternion (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  -- the conditions on the first matrix come first, so that few second matrices are tried
  have key : ∀ a b c d : ZMod 3, a * d - b * c = 1 → IsQuaternion a b c d →
      ∀ a' b' c' d' : ZMod 3, a' * d' - b' * c' = 1 → IsQuaternion a' b' c' d' →
      IsQuaternion (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
    decide
  exact fun a b c d a' b' c' d' h h' k k' => key a b c d h k a' b' c' d' h' k'

/-- The condition modulo `3` is stable under inverses. -/
theorem isQuaternion_inv {a b c d : ZMod 3} (h : IsQuaternion a b c d) :
    IsQuaternion d (-b) (-c) a := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact Or.inl (by rw [add_comm]; exact h)
  · exact Or.inr ⟨by rw [h1, neg_zero], by rw [h2, neg_zero], h3.symm⟩

/-- The condition modulo `4` is stable under products. -/
theorem isAlternating_mul : ∀ a b c d a' b' c' d' : ZMod 4, a * d - b * c = 1 →
    a' * d' - b' * c' = 1 → IsAlternating a b c d → IsAlternating a' b' c' d' →
    IsAlternating (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  have key : ∀ a b c d : ZMod 4, a * d - b * c = 1 → IsAlternating a b c d →
      ∀ a' b' c' d' : ZMod 4, a' * d' - b' * c' = 1 → IsAlternating a' b' c' d' →
      IsAlternating (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
    decide +kernel
  exact fun a b c d a' b' c' d' h h' k k' => key a b c d h k a' b' c' d' h' k'

/-- The condition modulo `4` is stable under inverses. -/
theorem isAlternating_inv : ∀ a b c d : ZMod 4, a * d - b * c = 1 → IsAlternating a b c d →
    IsAlternating d (-b) (-c) a := by
  decide

/-- A matrix of determinant one modulo `4` that satisfies the condition modulo `4` has a trace
other than `0` and `1`. -/
theorem isAlternating_trace : ∀ a b c d : ZMod 4, a * d - b * c = 1 → IsAlternating a b c d →
    a + d ≠ 0 ∧ a + d ≠ 1 := by
  decide

/-- An integer matrix of determinant one and of trace `-1` does not satisfy the condition modulo
`3`. -/
theorem not_isQuaternion_of_trace {a b c d : ℤ} (hdet : a * d - b * c = 1) (ht : a + d = -1) :
    ¬ IsQuaternion (a : ZMod 3) (b : ZMod 3) (c : ZMod 3) (d : ZMod 3) := by
  rintro (h | ⟨hb, hc, had⟩)
  · have h' : ((a + d : ℤ) : ZMod 3) = 0 := by push_cast; exact h
    rw [ht] at h'
    revert h'
    decide
  · obtain ⟨b', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp hb
    obtain ⟨c', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp hc
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a d 3).mp had
    have e : 9 * (k * k) + 36 * (b' * c') = -3 := by
      have e1 : (a + d) ^ 2 - (d - a) ^ 2 = 4 * (a * d) := by ring
      rw [ht, hk] at e1
      push_cast at e1 hdet
      linear_combination (-1 : ℤ) * e1 - 4 * hdet
    generalize k * k = K at e
    generalize b' * c' = P at e
    omega

/-- The subgroup of the modular group of the matrices that, modulo `3`, have trace zero or are
scalar and that, modulo `4`, have trace `-1` or have even off-diagonal entries whose sum with
the first entry is `1`. It is the commutator subgroup of the modular group, of index `12`; it
does not contain the opposite of the identity and maps isomorphically onto the commutator
subgroup of the projective modular group, which is the fundamental group of the torus with one
puncture. -/
def torusGroup : Subgroup SL(2, ℤ) where
  carrier := {g | IsQuaternion (g 0 0 : ℤ) (g 0 1 : ℤ) (g 1 0 : ℤ) (g 1 1 : ℤ) ∧
    IsAlternating (g 0 0 : ℤ) (g 0 1 : ℤ) (g 1 0 : ℤ) (g 1 1 : ℤ)}
  mul_mem' := by
    rintro g h ⟨hg3, hg4⟩ ⟨hh3, hh4⟩
    have e3 := isQuaternion_mul _ _ _ _ _ _ _ _ (det_intCast g 3) (det_intCast h 3) hg3 hh3
    have e4 := isAlternating_mul _ _ _ _ _ _ _ _ (det_intCast g 4) (det_intCast h 4) hg4 hh4
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    push_cast
    exact ⟨e3, e4⟩
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, Int.cast_one,
      Int.cast_zero]
    decide
  inv_mem' := by
    rintro g ⟨hg3, hg4⟩
    have e3 := isQuaternion_inv hg3
    have e4 := isAlternating_inv _ _ _ _ (det_intCast g 4) hg4
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    push_cast
    exact ⟨e3, e4⟩

/-- Membership in the subgroup. -/
theorem mem_torusGroup {g : SL(2, ℤ)} :
    g ∈ torusGroup ↔ IsQuaternion (g 0 0 : ℤ) (g 0 1 : ℤ) (g 1 0 : ℤ) (g 1 1 : ℤ) ∧
      IsAlternating (g 0 0 : ℤ) (g 0 1 : ℤ) (g 1 0 : ℤ) (g 1 1 : ℤ) :=
  Iff.rfl

/-- The cusps of the upper half plane, with the action of the fundamental group of the torus with
one puncture, form a Farey set: the group has no element of finite order other than the
identity. -/
instance isFareyAction_torusGroup : IsFareyAction torusGroup Cusp := by
  rw [isFareyAction_iff]
  intro g n hn hg
  have h' : (g : SL(2, ℤ)) ^ n = 1 := by
    rw [← Subgroup.coe_pow, hg, Subgroup.coe_one]
  obtain ⟨h3, h4⟩ := mem_torusGroup.mp g.2
  have hdet := (g : SL(2, ℤ)).det_coe
  rw [Matrix.det_fin_two] at hdet
  by_cases ht : 2 ≤ |(g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1|
  · obtain ⟨e01, e10⟩ := offDiag_eq_zero_of_pow_eq_one (g : SL(2, ℤ)) ht hn h'
    have hdet' := hdet
    rw [e01, zero_mul, sub_zero] at hdet'
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet' with ⟨e00, e11⟩ | ⟨e00, e11⟩
    · exact Subtype.ext (eq_one_of_apply e00 e01 e10 e11)
    · exfalso
      rw [e00, e01, e10, e11] at h4
      revert h4
      decide
  · exfalso
    rw [not_le, abs_lt] at ht
    obtain ⟨n0, n1⟩ := isAlternating_trace _ _ _ _ (det_intCast (g : SL(2, ℤ)) 4) h4
    have htr : (g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1 = -1 ∨
        (g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1 = 0 ∨
        (g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1 = 1 := by omega
    rcases htr with h | h | h
    · exact not_isQuaternion_of_trace hdet h h3
    · have e := congrArg (Int.cast : ℤ → ZMod 4) h
      push_cast at e
      exact n0 e
    · have e := congrArg (Int.cast : ℤ → ZMod 4) h
      push_cast at e
      exact n1 e

/-! ### The three edges of the torus -/

/-- The index modulo `3` of two vectors `(u₁, u₂)` and `(v₁, v₂)` modulo `3`. When the two
vectors have determinant `1` or `-1`, their slopes `u₁ / u₂` and `v₁ / v₂` are two different
points of the projective line over the field with three elements, and the index is the sum of
the two slopes if both are finite, and the opposite of the finite slope if the other one is
infinite. -/
def index (u₁ u₂ v₁ v₂ : ZMod 3) : ZMod 3 :=
  (u₁ * u₂ + v₁ * v₂) * (u₂ ^ 2 + v₂ ^ 2 - u₁ ^ 2 - v₁ ^ 2)

/-- The index of two vectors of determinant `1` or `-1` is invariant under the matrices of
determinant one that satisfy the condition modulo `3`. -/
theorem index_act : ∀ a b c d u₁ u₂ v₁ v₂ : ZMod 3, a * d - b * c = 1 → IsQuaternion a b c d →
    u₁ * v₂ - u₂ * v₁ = 1 ∨ u₁ * v₂ - u₂ * v₁ = -1 →
    index (a * u₁ + b * u₂) (c * u₁ + d * u₂) (a * v₁ + b * v₂) (c * v₁ + d * v₂) =
      index u₁ u₂ v₁ v₂ := by
  have key : ∀ a b c d : ZMod 3, a * d - b * c = 1 → IsQuaternion a b c d →
      ∀ u₁ u₂ v₁ v₂ : ZMod 3, u₁ * v₂ - u₂ * v₁ = 1 ∨ u₁ * v₂ - u₂ * v₁ = -1 →
      index (a * u₁ + b * u₂) (c * u₁ + d * u₂) (a * v₁ + b * v₂) (c * v₁ + d * v₂) =
        index u₁ u₂ v₁ v₂ := by
    decide
  exact fun a b c d u₁ u₂ v₁ v₂ h k h' => key a b c d h k u₁ u₂ v₁ v₂ h'

/-- The matrix that maps a basis of determinant `1` to another one of the same index satisfies
the condition modulo `3`. -/
theorem isQuaternion_of_index_eq : ∀ u₁ u₂ v₁ v₂ p₁ p₂ q₁ q₂ : ZMod 3, u₁ * v₂ - u₂ * v₁ = 1 →
    p₁ * q₂ - p₂ * q₁ = 1 → index u₁ u₂ v₁ v₂ = index p₁ p₂ q₁ q₂ →
    IsQuaternion (p₁ * v₂ - q₁ * u₂) (q₁ * u₁ - p₁ * v₁) (p₂ * v₂ - q₂ * u₂)
      (q₂ * u₁ - p₂ * v₁) := by
  have key : ∀ u₁ u₂ v₁ v₂ : ZMod 3, u₁ * v₂ - u₂ * v₁ = 1 → ∀ p₁ p₂ q₁ q₂ : ZMod 3,
      p₁ * q₂ - p₂ * q₁ = 1 → index u₁ u₂ v₁ v₂ = index p₁ p₂ q₁ q₂ →
      IsQuaternion (p₁ * v₂ - q₁ * u₂) (q₁ * u₁ - p₁ * v₁) (p₂ * v₂ - q₂ * u₂)
        (q₂ * u₁ - p₂ * v₁) := by
    decide
  exact fun u₁ u₂ v₁ v₂ p₁ p₂ q₁ q₂ h h' => key u₁ u₂ v₁ v₂ h p₁ p₂ q₁ q₂ h'

/-- Two sides of a triangle have different indices: if the vectors `u`, `v`, `w` modulo `3` have
determinants `1` or `-1` two by two, the index of `u` and `v` is not that of `v` and `w`. -/
theorem index_ne : ∀ u₁ u₂ v₁ v₂ w₁ w₂ : ZMod 3,
    u₁ * v₂ - u₂ * v₁ = 1 ∨ u₁ * v₂ - u₂ * v₁ = -1 →
    v₁ * w₂ - v₂ * w₁ = 1 ∨ v₁ * w₂ - v₂ * w₁ = -1 →
    w₁ * u₂ - w₂ * u₁ = 1 ∨ w₁ * u₂ - w₂ * u₁ = -1 →
    index u₁ u₂ v₁ v₂ ≠ index v₁ v₂ w₁ w₂ := by
  decide

/-- The condition modulo `4` for the matrix that maps the basis `(u, v)` to the basis
`(p, q)`. -/
def IsAlternatingMap (u₁ u₂ v₁ v₂ p₁ p₂ q₁ q₂ : ZMod 4) : Prop :=
  IsAlternating (p₁ * v₂ - q₁ * u₂) (q₁ * u₁ - p₁ * v₁) (p₂ * v₂ - q₂ * u₂) (q₂ * u₁ - p₂ * v₁)

instance (u₁ u₂ v₁ v₂ p₁ p₂ q₁ q₂ : ZMod 4) :
    Decidable (IsAlternatingMap u₁ u₂ v₁ v₂ p₁ p₂ q₁ q₂) := by
  unfold IsAlternatingMap
  infer_instance

/-- Given two bases `(u, v)` and `(p, q)` of determinant `1`, the matrix that maps `(u, v)` to
one of the four bases `(p, q)`, `(-p, -q)`, `(q, -p)`, `(-q, p)` with the same pair of opposite
directions satisfies the condition modulo `4`. -/
theorem isAlternatingMap_or : ∀ u₁ u₂ v₁ v₂ p₁ p₂ q₁ q₂ : ZMod 4, u₁ * v₂ - u₂ * v₁ = 1 →
    p₁ * q₂ - p₂ * q₁ = 1 →
    IsAlternatingMap u₁ u₂ v₁ v₂ p₁ p₂ q₁ q₂ ∨
      IsAlternatingMap u₁ u₂ v₁ v₂ (-p₁) (-p₂) (-q₁) (-q₂) ∨
      IsAlternatingMap u₁ u₂ v₁ v₂ q₁ q₂ (-p₁) (-p₂) ∨
      IsAlternatingMap u₁ u₂ v₁ v₂ (-q₁) (-q₂) p₁ p₂ := by
  have key : ∀ u₁ u₂ v₁ v₂ : ZMod 4, u₁ * v₂ - u₂ * v₁ = 1 → ∀ p₁ p₂ q₁ q₂ : ZMod 4,
      p₁ * q₂ - p₂ * q₁ = 1 → IsAlternatingMap u₁ u₂ v₁ v₂ p₁ p₂ q₁ q₂ ∨
        IsAlternatingMap u₁ u₂ v₁ v₂ (-p₁) (-p₂) (-q₁) (-q₂) ∨
        IsAlternatingMap u₁ u₂ v₁ v₂ q₁ q₂ (-p₁) (-p₂) ∨
        IsAlternatingMap u₁ u₂ v₁ v₂ (-q₁) (-q₂) p₁ p₂ := by
    decide +kernel
  exact fun u₁ u₂ v₁ v₂ p₁ p₂ q₁ q₂ h => key u₁ u₂ v₁ v₂ h p₁ p₂ q₁ q₂

/-- The index of two integer vectors: the index modulo `3` of their classes, as an element of
the index set of the three edges of the torus. -/
def torusIndex (u v : ℤ × ℤ) : Fin 3 :=
  index (u.1 : ℤ) (u.2 : ℤ) (v.1 : ℤ) (v.2 : ℤ)

/-- The index modulo `3` is symmetric. -/
theorem index_symm (u₁ u₂ v₁ v₂ : ZMod 3) : index u₁ u₂ v₁ v₂ = index v₁ v₂ u₁ u₂ := by
  unfold index
  ring

/-- The index modulo `3` does not change when the first vector is replaced by its opposite. -/
theorem index_neg_left (u₁ u₂ v₁ v₂ : ZMod 3) : index (-u₁) (-u₂) v₁ v₂ = index u₁ u₂ v₁ v₂ := by
  unfold index
  ring

/-- The index modulo `3` does not change when the second vector is replaced by its opposite. -/
theorem index_neg_right (u₁ u₂ v₁ v₂ : ZMod 3) :
    index u₁ u₂ (-v₁) (-v₂) = index u₁ u₂ v₁ v₂ := by
  unfold index
  ring

/-- The index is symmetric. -/
theorem torusIndex_symm (u v : ℤ × ℤ) : torusIndex u v = torusIndex v u :=
  index_symm _ _ _ _

/-- The index does not change when the first vector is replaced by its opposite. -/
theorem torusIndex_neg_left (u v : ℤ × ℤ) : torusIndex (-u) v = torusIndex u v := by
  simp only [torusIndex, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  exact index_neg_left _ _ _ _

/-- The index does not change when the second vector is replaced by its opposite. -/
theorem torusIndex_neg_right (u v : ℤ × ℤ) : torusIndex u (-v) = torusIndex u v := by
  simp only [torusIndex, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  exact index_neg_right _ _ _ _

/-- The determinant of two integer vectors, read modulo `n`. -/
theorem det_intCast_eq {u v : ℤ × ℤ} {k : ℤ} (h : det u v = k) (n : ℕ) :
    ((u.1 : ℤ) : ZMod n) * (v.2 : ℤ) - (u.2 : ℤ) * (v.1 : ℤ) = (k : ℤ) := by
  have h' := congrArg (Int.cast : ℤ → ZMod n) h
  simp only [det] at h'
  push_cast at h'
  exact h'

/-- The determinant of two integer vectors of determinant `1` or `-1`, read modulo `n`. -/
theorem det_intCast_eq_or {u v : ℤ × ℤ} (h : |det u v| = 1) (n : ℕ) :
    ((u.1 : ℤ) : ZMod n) * (v.2 : ℤ) - (u.2 : ℤ) * (v.1 : ℤ) = 1 ∨
      ((u.1 : ℤ) : ZMod n) * (v.2 : ℤ) - (u.2 : ℤ) * (v.1 : ℤ) = -1 := by
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h with h1 | h1
  · left
    simpa using det_intCast_eq h1 n
  · right
    simpa using det_intCast_eq h1 n

/-- The fundamental group of the torus with one puncture preserves the index of two vectors of
determinant `1` or `-1`. -/
theorem torusIndex_act {g : SL(2, ℤ)} (hg : g ∈ torusGroup) {u v : ℤ × ℤ} (h : |det u v| = 1) :
    torusIndex (act g u) (act g v) = torusIndex u v := by
  have key := index_act _ _ _ _ _ _ _ _ (det_intCast g 3) (mem_torusGroup.mp hg).1
    (det_intCast_eq_or h 3)
  simp only [torusIndex, act]
  push_cast
  exact key

/-- The labelling of the pairs of cusps by the edges of the Farey triangulation, seen from the
torus with one puncture: two cusps are joined by an edge when their primitive homogeneous
coordinates have determinant `1` or `-1`, and the index of the edge is the index of these
coordinates. -/
def torusLabel (x y : Cusp) : Option (Fin 3) :=
  if |det (vec x) (vec y)| = 1 then some (torusIndex (vec x) (vec y)) else none

/-- The pairs that are edges of the Farey triangulation. -/
theorem torusLabel_isSome {x y : Cusp} :
    (torusLabel x y).isSome ↔ |det (vec x) (vec y)| = 1 := by
  simp only [torusLabel]
  split_ifs with h <;> simp [h]

/-- The pairs of a given index. -/
theorem torusLabel_eq_some {x y : Cusp} {i : Fin 3} :
    torusLabel x y = some i ↔ |det (vec x) (vec y)| = 1 ∧ torusIndex (vec x) (vec y) = i := by
  simp only [torusLabel]
  split_ifs with h <;> simp [h]

/-- The labelling is symmetric. -/
theorem torusLabel_symm (x y : Cusp) : torusLabel x y = torusLabel y x := by
  simp only [torusLabel, det_swap (vec x) (vec y), abs_neg, torusIndex_symm (vec x) (vec y)]

/-- The labelling is invariant under the fundamental group of the torus with one puncture. -/
theorem torusLabel_smul (g : torusGroup) (x y : Cusp) :
    torusLabel (g • x) (g • y) = torusLabel x y := by
  have h1 := abs_det_vec_smul (g : SL(2, ℤ)) x y
  simp only [torusLabel, Subgroup.smul_def, h1]
  split_ifs with h
  · congr 1
    rcases vec_smul (g : SL(2, ℤ)) x with hx | hx <;>
      rcases vec_smul (g : SL(2, ℤ)) y with hy | hy <;>
      simp only [hx, hy, torusIndex_neg_left, torusIndex_neg_right, torusIndex_act g.2 h]
  · rfl

/-- The edge of the Farey triangulation joining the cusps `∞` and `0`. -/
theorem torusLabel_infty_zero : torusLabel infty (ofRat 0) = some 0 := by
  rw [torusLabel_eq_some, vec_infty, vec_ofRat]
  decide

/-- The edge of the Farey triangulation joining the cusps `∞` and `1`. -/
theorem torusLabel_infty_one : torusLabel infty (ofRat 1) = some 2 := by
  rw [torusLabel_eq_some, vec_infty, vec_ofRat]
  decide

/-- The edge of the Farey triangulation joining the cusps `0` and `1`. -/
theorem torusLabel_zero_one : torusLabel (ofRat 0) (ofRat 1) = some 1 := by
  rw [torusLabel_eq_some, vec_ofRat, vec_ofRat]
  decide

/-- Every index is the index of an edge. -/
theorem torusLabel_surj (i : Fin 3) : ∃ a b : Cusp, torusLabel a b = some i := by
  fin_cases i
  · exact ⟨_, _, torusLabel_infty_zero⟩
  · exact ⟨_, _, torusLabel_zero_one⟩
  · exact ⟨_, _, torusLabel_infty_one⟩

/-! ### Transitivity on the edges of a given index -/

/-- The matrix of determinant one that maps a basis of determinant `1` to another one. -/
theorem exists_act_eq {u v p q : ℤ × ℤ} (h : det u v = 1) (h' : det p q = 1) :
    ∃ g : SL(2, ℤ), act g u = p ∧ act g v = q ∧ g 0 0 = p.1 * v.2 - q.1 * u.2 ∧
      g 0 1 = q.1 * u.1 - p.1 * v.1 ∧ g 1 0 = p.2 * v.2 - q.2 * u.2 ∧
      g 1 1 = q.2 * u.1 - p.2 * v.1 := by
  simp only [det] at h h'
  have hdet : (p.1 * v.2 - q.1 * u.2) * (q.2 * u.1 - p.2 * v.1) -
      (q.1 * u.1 - p.1 * v.1) * (p.2 * v.2 - q.2 * u.2) = 1 := by
    linear_combination (p.1 * q.2 - p.2 * q.1) * h + h'
  refine ⟨mk _ _ _ _ hdet, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · simp only [act, mk_apply_zero_zero, mk_apply_zero_one, mk_apply_one_zero, mk_apply_one_one]
    ext
    · simp only
      linear_combination p.1 * h
    · simp only
      linear_combination p.2 * h
  · simp only [act, mk_apply_zero_zero, mk_apply_zero_one, mk_apply_one_zero, mk_apply_one_one]
    ext
    · simp only
      linear_combination q.1 * h
    · simp only
      linear_combination q.2 * h

/-- Two bases of determinant `1` with the same index are exchanged by an element of the
fundamental group of the torus with one puncture as soon as the matrix that maps the first to
the second satisfies the condition modulo `4`. -/
theorem exists_mem_torusGroup_act_eq {u v p q : ℤ × ℤ} (h : det u v = 1) (h' : det p q = 1)
    (hi : torusIndex u v = torusIndex p q)
    (h4 : IsAlternatingMap (u.1 : ℤ) (u.2 : ℤ) (v.1 : ℤ) (v.2 : ℤ) (p.1 : ℤ) (p.2 : ℤ)
      (q.1 : ℤ) (q.2 : ℤ)) :
    ∃ g ∈ torusGroup, act g u = p ∧ act g v = q := by
  obtain ⟨g, h1, h2, e00, e01, e10, e11⟩ := exists_act_eq h h'
  refine ⟨g, ?_, h1, h2⟩
  rw [mem_torusGroup, e00, e01, e10, e11]
  push_cast
  exact ⟨isQuaternion_of_index_eq _ _ _ _ _ _ _ _ (by simpa using det_intCast_eq h 3)
    (by simpa using det_intCast_eq h' 3) hi, h4⟩

/-- For an edge of the Farey triangulation, homogeneous coordinates of the second end that form
a basis of determinant `1` with the primitive coordinates of the first end, with the index of
the edge. -/
theorem exists_det_eq_one_torusIndex {a b : Cusp} (h : |det (vec a) (vec b)| = 1) :
    ∃ v : ℤ × ℤ, det (vec a) v = 1 ∧ ofVec v = b ∧
      torusIndex (vec a) v = torusIndex (vec a) (vec b) := by
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h with h1 | h1
  · exact ⟨vec b, h1, ofVec_vec b, rfl⟩
  · refine ⟨-vec b, ?_, ?_, torusIndex_neg_right _ _⟩
    · rw [det_neg_right, h1, neg_neg]
    · rw [ofVec_neg, ofVec_vec]

/-- Two edges of the Farey triangulation with the same index are translates of each other under
the fundamental group of the torus with one puncture. -/
theorem torusLabel_orbit (a b c d : Cusp) (i : Fin 3) (h1 : torusLabel a b = some i)
    (h2 : torusLabel c d = some i) : ∃ g : torusGroup, s(g • a, g • b) = s(c, d) := by
  rw [torusLabel_eq_some] at h1 h2
  obtain ⟨v, hv, hvb, hiv⟩ := exists_det_eq_one_torusIndex h1.1
  obtain ⟨w, hw, hwd, hiw⟩ := exists_det_eq_one_torusIndex h2.1
  have hi : torusIndex (vec a) v = torusIndex (vec c) w := by rw [hiv, hiw, h1.2, h2.2]
  have hv0 : v ≠ 0 := ne_zero_of_isCoprime (isCoprime_of_det_eq_one hv).2
  have key : ∀ p q : ℤ × ℤ, det p q = 1 → torusIndex (vec a) v = torusIndex p q →
      IsAlternatingMap ((vec a).1 : ℤ) ((vec a).2 : ℤ) (v.1 : ℤ) (v.2 : ℤ) (p.1 : ℤ) (p.2 : ℤ)
        (q.1 : ℤ) (q.2 : ℤ) → ∃ g : torusGroup, g • a = ofVec p ∧ g • b = ofVec q := by
    intro p q hpq hpi h4
    obtain ⟨g, hg, e1, e2⟩ := exists_mem_torusGroup_act_eq hv hpq hpi h4
    refine ⟨⟨g, hg⟩, ?_, ?_⟩
    · rw [Subgroup.mk_smul, smul_def, e1]
    · rw [Subgroup.mk_smul, ← hvb, smul_ofVec g hv0, e2]
  rcases isAlternatingMap_or _ _ _ _ _ _ _ _ (by simpa using det_intCast_eq hv 4)
    (by simpa using det_intCast_eq hw 4) with h4 | h4 | h4 | h4
  · obtain ⟨g, e1, e2⟩ := key (vec c) w hw hi h4
    exact ⟨g, by rw [e1, e2, ofVec_vec, hwd]⟩
  · obtain ⟨g, e1, e2⟩ := key (-vec c) (-w) (by rw [det_neg_left, det_neg_right, neg_neg, hw])
      (by rw [torusIndex_neg_left, torusIndex_neg_right, hi])
      (by simpa only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg] using h4)
    exact ⟨g, by rw [e1, e2, ofVec_neg, ofVec_neg, ofVec_vec, hwd]⟩
  · obtain ⟨g, e1, e2⟩ := key w (-vec c) (by rw [det_neg_right, det_swap (vec c) w, neg_neg, hw])
      (by rw [torusIndex_neg_right, torusIndex_symm w, hi])
      (by simpa only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg] using h4)
    exact ⟨g, by rw [e1, e2, ofVec_neg, ofVec_vec, hwd]; exact Sym2.eq_swap⟩
  · obtain ⟨g, e1, e2⟩ := key (-w) (vec c) (by rw [det_neg_left, det_swap (vec c) w, neg_neg, hw])
      (by rw [torusIndex_neg_left, torusIndex_symm w, hi])
      (by simpa only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg] using h4)
    exact ⟨g, by rw [e1, e2, ofVec_neg, ofVec_vec, hwd]; exact Sym2.eq_swap⟩

/-! ### The triangulation of the torus -/

/-- The Farey triangulation, as an ideal triangulation of the torus with one puncture with its
three edges indexed: the cusps are the rational numbers and the point at infinity, the group is
the fundamental group of the torus with one puncture, two cusps are joined by an edge when their
primitive homogeneous coordinates have determinant `1` or `-1`, and the three edges of the
surface are the three classes of such pairs. -/
noncomputable def puncturedTorus :
    ModelTriangulation torusGroup Cusp (Fin 3) :=
  ofFareyLabel torusLabel (fun _ _ => torusLabel_isSome) torusLabel_symm torusLabel_smul
    torusLabel_orbit torusLabel_surj

/-- The index of a pair of cusps in the Farey triangulation of the torus. -/
theorem puncturedTorus_label (x y : Cusp) : puncturedTorus.label s(x, y) = torusLabel x y :=
  rfl

/-- The lifted edges of the triangulation of the torus are the edges of the Farey
triangulation. -/
theorem isEdge_puncturedTorus (x y : Cusp) :
    puncturedTorus.IsEdge s(x, y) ↔ |det (vec x) (vec y)| = 1 :=
  torusLabel_isSome

/-- Two sides of a face of the Farey triangulation are lifts of different edges of the torus. -/
theorem torusLabel_ne {a b c : Cusp} (hab : |det (vec a) (vec b)| = 1)
    (hbc : |det (vec b) (vec c)| = 1) (hca : |det (vec c) (vec a)| = 1) :
    torusLabel a b ≠ torusLabel b c := by
  intro h
  simp only [torusLabel, if_pos hab, if_pos hbc, Option.some.injEq] at h
  exact index_ne _ _ _ _ _ _ (det_intCast_eq_or hab 3) (det_intCast_eq_or hbc 3)
    (det_intCast_eq_or hca 3) h

/-! ### Faces, corners and diagonal exchanges of the torus -/

/-- Three rational cusps in increasing order are in counterclockwise order. -/
theorem sbtw_ofRat {r s t : ℚ} (h : r < s) (h' : s < t) : sbtw (ofRat r) (ofRat s) (ofRat t) :=
  sbtw_iff.mpr (Or.inl ⟨ofRat_lt_ofRat.mpr h, ofRat_lt_ofRat.mpr h'⟩)

/-- Between two different cusps there is a third one: an edge of a triangulation of the cusps
has cusps on both sides. -/
theorem exists_sbtw_of_ne {a b : Cusp} (h : a ≠ b) : ∃ c : Cusp, sbtw a c b := by
  induction a using cusp_cases with
  | hp =>
    induction b using cusp_cases with
    | hp => exact absurd rfl h
    | hv s => exact ⟨ofRat (s - 1), sbtw_infty_ofRat (sub_one_lt s)⟩
  | hv r =>
    induction b using cusp_cases with
    | hp =>
      exact ⟨ofRat (r + 1), sbtw_iff.mpr (Or.inl
        ⟨ofRat_lt_ofRat.mpr (lt_add_one r), ofRat_lt_infty _⟩)⟩
    | hv s =>
      rcases lt_or_gt_of_ne (fun hrs : r = s => h (by rw [hrs])) with hrs | hrs
      · exact ⟨ofRat ((r + s) / 2), sbtw_ofRat (by linarith) (by linarith)⟩
      · exact ⟨infty, sbtw_iff.mpr (Or.inr (Or.inr
          ⟨ofRat_lt_ofRat.mpr hrs, ofRat_lt_infty r⟩))⟩

/-- The edge of the Farey triangulation joining the cusps `-1` and `0`. -/
theorem torusLabel_neg_one_zero : torusLabel (ofRat (-1)) (ofRat 0) = some 2 := by
  rw [torusLabel_eq_some, vec_ofRat, vec_ofRat]
  decide

/-- The edge of the Farey triangulation joining the cusps `∞` and `-1`. -/
theorem torusLabel_infty_neg_one : torusLabel infty (ofRat (-1)) = some 1 := by
  rw [torusLabel_eq_some, vec_infty, vec_ofRat]
  decide

/-- The edge of the Farey triangulation joining the cusps `1` and `2`. -/
theorem torusLabel_one_two : torusLabel (ofRat 1) (ofRat 2) = some 0 := by
  rw [torusLabel_eq_some, vec_ofRat, vec_ofRat]
  decide

/-- The edge of the Farey triangulation joining the cusps `∞` and `2`. -/
theorem torusLabel_infty_two : torusLabel infty (ofRat 2) = some 1 := by
  rw [torusLabel_eq_some, vec_infty, vec_ofRat]
  decide

/-- The edge of the Farey triangulation joining the cusps `0` and `1/2`. -/
theorem torusLabel_zero_half : torusLabel (ofRat 0) (ofRat (1 / 2)) = some 2 := by
  rw [torusLabel_eq_some, vec_half, vec_ofRat]
  decide

/-- The edge of the Farey triangulation joining the cusps `1/2` and `1`. -/
theorem torusLabel_half_one : torusLabel (ofRat (1 / 2)) (ofRat 1) = some 0 := by
  rw [torusLabel_eq_some, vec_half, vec_ofRat]
  decide

/-- A pair of cusps with an index is an edge of the Farey triangulation of the torus. -/
theorem isEdge_of_torusLabel {x y : Cusp} {i : Fin 3} (h : torusLabel x y = some i) :
    puncturedTorus.IsEdge s(x, y) :=
  puncturedTorus.isEdge_of_label_eq_some h

/-- The two faces of the Farey triangulation along the edge from `0` to `∞`, of index `0`, form
the square with vertices `-1`, `0`, `1`, `∞`. -/
theorem isLiftedSquare_puncturedTorus_zero :
    puncturedTorus.IsLiftedSquare (ofRat (-1)) (ofRat 0) (ofRat 1) infty :=
  ⟨sbtw_ofRat (by norm_num) (by norm_num), (sbtw_infty_ofRat (by norm_num)).cyclic_right,
    isEdge_of_torusLabel torusLabel_neg_one_zero, isEdge_of_torusLabel torusLabel_zero_one,
    isEdge_of_torusLabel ((torusLabel_symm _ _).trans torusLabel_infty_one),
    isEdge_of_torusLabel torusLabel_infty_neg_one,
    isEdge_of_torusLabel ((torusLabel_symm _ _).trans torusLabel_infty_zero)⟩

/-- The two faces of the Farey triangulation along the edge from `0` to `1`, of index `1`, form
the square with vertices `∞`, `0`, `1/2`, `1`. -/
theorem isLiftedSquare_puncturedTorus_one :
    puncturedTorus.IsLiftedSquare infty (ofRat 0) (ofRat (1 / 2)) (ofRat 1) :=
  ⟨sbtw_infty_ofRat (by norm_num), (sbtw_infty_ofRat (by norm_num)).cyclic_left,
    isEdge_of_torusLabel torusLabel_infty_zero, isEdge_of_torusLabel torusLabel_zero_half,
    isEdge_of_torusLabel torusLabel_half_one,
    isEdge_of_torusLabel ((torusLabel_symm _ _).trans torusLabel_infty_one),
    isEdge_of_torusLabel torusLabel_zero_one⟩

/-- The two faces of the Farey triangulation along the edge from `1` to `∞`, of index `2`, form
the square with vertices `0`, `1`, `2`, `∞`. -/
theorem isLiftedSquare_puncturedTorus_two :
    puncturedTorus.IsLiftedSquare (ofRat 0) (ofRat 1) (ofRat 2) infty :=
  ⟨sbtw_ofRat (by norm_num) (by norm_num), (sbtw_infty_ofRat (by norm_num)).cyclic_right,
    isEdge_of_torusLabel torusLabel_zero_one, isEdge_of_torusLabel torusLabel_one_two,
    isEdge_of_torusLabel ((torusLabel_symm _ _).trans torusLabel_infty_two),
    isEdge_of_torusLabel torusLabel_infty_zero,
    isEdge_of_torusLabel ((torusLabel_symm _ _).trans torusLabel_infty_one)⟩

/-- The torus with one puncture has two faces, and both have their sides `0`, `1`, `2` in this
order counterclockwise: the number of corners from the edge `i` to the edge `j` is `2` when `i`
follows `j` in the cyclic order of the indices, and `0` otherwise. -/
theorem cornerCount_puncturedTorus (i j : Fin 3) :
    puncturedTorus.cornerCount i j = if i = j + 1 then 2 else 0 := by
  have h0 := isLiftedSquare_puncturedTorus_zero.cornerCount_left
    ((torusLabel_symm _ _).trans torusLabel_infty_zero) torusLabel_neg_one_zero
    ((torusLabel_symm _ _).trans torusLabel_infty_one) j
  have h1 := isLiftedSquare_puncturedTorus_one.cornerCount_left torusLabel_zero_one
    torusLabel_infty_zero torusLabel_half_one j
  have h2 := isLiftedSquare_puncturedTorus_two.cornerCount_left
    ((torusLabel_symm _ _).trans torusLabel_infty_one) torusLabel_zero_one
    ((torusLabel_symm _ _).trans torusLabel_infty_two) j
  have key : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases key i with rfl | rfl | rfl
  · rw [h0]
    clear h0 h1 h2
    revert j
    decide
  · rw [h1]
    clear h0 h1 h2
    revert j
    decide
  · rw [h2]
    clear h0 h1 h2
    revert j
    decide

/-- The adjacency matrix of the Farey triangulation of the torus with one puncture: its entry
at the edges `i` and `j` is `2` when `i` follows `j` in the cyclic order of the indices, `-2`
when `j` follows `i`, and `0` on the diagonal. -/
theorem adjacency_puncturedTorus (i j : Fin 3) :
    puncturedTorus.adjacency i j = if i = j + 1 then 2 else if j = i + 1 then -2 else 0 := by
  unfold IdealTriangulation.adjacency
  rw [cornerCount_puncturedTorus, cornerCount_puncturedTorus]
  revert i j
  decide

/-- The Farey triangulation of the torus with one puncture has a diagonal exchange at the edge
of index `1`: in the new triangulation, the edge of index `1` joins the cusps `∞` and `1/2`. -/
theorem exists_isFlip_puncturedTorus :
    ∃ T' : ModelTriangulation torusGroup Cusp (Fin 3),
      puncturedTorus.IsFlip T' 1 ∧ T'.label s(infty, ofRat (1 / 2)) = some 1 := by
  refine isLiftedSquare_puncturedTorus_one.exists_isFlip ?_ ?_ ?_ ?_ ?_
  · exact torusLabel_zero_one
  · rw [puncturedTorus_label, torusLabel_infty_zero]; decide
  · rw [puncturedTorus_label, torusLabel_zero_half]; decide
  · rw [puncturedTorus_label, torusLabel_half_one]; decide
  · rw [puncturedTorus_label, torusLabel_symm, torusLabel_infty_one]; decide

/-! ### The puncture -/

/-- A vector of a basis of determinant `1` modulo `3` is the first vector of a basis of index
`0`: one of the three bases `(u, v)`, `(u, v + u)`, `(u, v - u)`. -/
theorem index_eq_zero_or : ∀ u₁ u₂ v₁ v₂ : ZMod 3, u₁ * v₂ - u₂ * v₁ = 1 →
    index u₁ u₂ v₁ v₂ = 0 ∨ index u₁ u₂ (v₁ + u₁) (v₂ + u₂) = 0 ∨
      index u₁ u₂ (v₁ - u₁) (v₂ - u₂) = 0 := by
  decide

/-- A vector with coprime coordinates is the first vector of a basis of determinant `1` and of
index `0`. -/
theorem exists_det_eq_one_torusIndex_eq_zero {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) :
    ∃ v : ℤ × ℤ, det u v = 1 ∧ torusIndex u v = 0 := by
  obtain ⟨r, s, hrs⟩ := hu
  have h1 : det u (-s, r) = 1 := by
    simp only [det]
    linear_combination hrs
  have h2 : det u (-s + u.1, r + u.2) = 1 := by
    simp only [det]
    linear_combination hrs
  have h3 : det u (-s - u.1, r - u.2) = 1 := by
    simp only [det]
    linear_combination hrs
  have hd : ((u.1 : ℤ) : ZMod 3) * (r : ℤ) - (u.2 : ℤ) * ((-s : ℤ) : ZMod 3) = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod 3) hrs
    push_cast at h ⊢
    linear_combination h
  rcases index_eq_zero_or _ _ _ _ hd with h | h | h
  · exact ⟨_, h1, h⟩
  · refine ⟨_, h2, ?_⟩
    rw [torusIndex]
    push_cast at h ⊢
    exact h
  · refine ⟨_, h3, ?_⟩
    rw [torusIndex]
    push_cast at h ⊢
    exact h

/-- The matrix with rows `(3, 1)` and `(-1, 0)`, which maps the cusp `0` to the cusp `∞`. -/
def torusTurn : SL(2, ℤ) :=
  mk 3 1 (-1) 0 (by norm_num)

/-- The matrix belongs to the fundamental group of the torus with one puncture. -/
theorem torusTurn_mem : torusTurn ∈ torusGroup := by
  rw [mem_torusGroup]
  simp only [torusTurn, mk_apply_zero_zero, mk_apply_zero_one, mk_apply_one_zero,
    mk_apply_one_one]
  decide

/-- Every cusp is mapped to the cusp `∞` by an element of the fundamental group of the torus
with one puncture. -/
theorem exists_smul_eq_infty (a : Cusp) : ∃ g : torusGroup, g • a = infty := by
  obtain ⟨v, hv, hi⟩ := exists_det_eq_one_torusIndex_eq_zero (isCoprime_vec a)
  have h0 : det ((1, 0) : ℤ × ℤ) (0, 1) = 1 := by decide
  have hi0 : torusIndex (vec a) v = torusIndex (1, 0) (0, 1) := by rw [hi]; decide
  have key : ∀ p q : ℤ × ℤ, det p q = 1 → torusIndex (vec a) v = torusIndex p q →
      IsAlternatingMap ((vec a).1 : ℤ) ((vec a).2 : ℤ) (v.1 : ℤ) (v.2 : ℤ) (p.1 : ℤ) (p.2 : ℤ)
        (q.1 : ℤ) (q.2 : ℤ) → ∃ g : torusGroup, g • a = ofVec p := by
    intro p q hpq hpi h4
    obtain ⟨g, hg, e1, -⟩ := exists_mem_torusGroup_act_eq hv hpq hpi h4
    exact ⟨⟨g, hg⟩, by rw [Subgroup.mk_smul, smul_def, e1]⟩
  have e1 : ofVec ((1, 0) : ℤ × ℤ) = infty := ofVec_of_eq_zero rfl
  have e2 : ∀ p : ℤ × ℤ, p = (0, 1) ∨ p = -(0, 1) →
      (⟨torusTurn, torusTurn_mem⟩ : torusGroup) • ofVec p = infty := by
    rintro p (rfl | rfl)
    · rw [Subgroup.mk_smul, smul_ofVec _ (by decide)]
      exact ofVec_of_eq_zero rfl
    · rw [Subgroup.mk_smul, smul_ofVec _ (by decide)]
      exact ofVec_of_eq_zero rfl
  rcases isAlternatingMap_or _ _ _ _ ((1 : ℤ) : ZMod 4) ((0 : ℤ) : ZMod 4) ((0 : ℤ) : ZMod 4)
    ((1 : ℤ) : ZMod 4) (by simpa using det_intCast_eq hv 4) (by decide) with h4 | h4 | h4 | h4
  · obtain ⟨g, hg⟩ := key (1, 0) (0, 1) h0 hi0 h4
    exact ⟨g, hg.trans e1⟩
  · obtain ⟨g, hg⟩ := key (-(1, 0)) (-(0, 1)) (by decide) (by rw [hi]; decide)
      (by simpa only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg] using h4)
    exact ⟨g, by rw [hg, ofVec_neg, e1]⟩
  · obtain ⟨g, hg⟩ := key (0, 1) (-(1, 0)) (by decide) (by rw [hi]; decide)
      (by simpa only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg] using h4)
    exact ⟨⟨torusTurn, torusTurn_mem⟩ * g, by rw [mul_smul, hg]; exact e2 _ (Or.inl rfl)⟩
  · obtain ⟨g, hg⟩ := key (-(0, 1)) (1, 0) (by decide) (by rw [hi]; decide)
      (by simpa only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg] using h4)
    exact ⟨⟨torusTurn, torusTurn_mem⟩ * g, by rw [mul_smul, hg]; exact e2 _ (Or.inr rfl)⟩

/-- The torus has one puncture: the fundamental group of the torus with one puncture acts
transitively on the cusps. -/
instance isPretransitive_torusGroup : MulAction.IsPretransitive torusGroup Cusp where
  exists_smul_eq a b := by
    obtain ⟨g, hg⟩ := exists_smul_eq_infty a
    obtain ⟨h, hh⟩ := exists_smul_eq_infty b
    exact ⟨h⁻¹ * g, by rw [mul_smul, hg, ← hh, inv_smul_smul]⟩

end Modular

end FareySet
