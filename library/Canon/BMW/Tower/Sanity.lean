import Canon.BMW.Tower
import Canon.Lemmas.BMW.Models
import Canon.Lemmas.BMW.TowerInjective

/-!
# Tests for the tower of Birman–Murakami–Wenzl algebras

* The standard map `BMWAlgebraB.incl` sends every generator to the generator with the same index,
  and it is the only algebra map which does so.
* The maps form a tower: the map for `n ≤ n` is the identity and the maps compose.  So the map
  for `m ≤ n` is the composite of the one-step maps of the tower.
* The maps are injective, over every commutative ring and for all invertible parameters: the
  algebras of the tower are included in one another.
* On at most one strand the algebra has no generator, every element is a scalar, and the map
  sends it to the same scalar.
* Goodman and Hauschild present the algebras with the skein relation `g - g⁻¹ = z (e - 1)`.
  Over a ring with an element `j` of square `-1`, the elements `minusG i = j • g i` and
  `minusE i = -e i` satisfy their relations (1) to (7) for the parameters `λ = -j * a`,
  `-j * z` and `δ = -delta a z` (`MinusFormRelations`, `minusFormRelations_minus`), and they have
  the universal property of that presentation (`minusFormLift`,
  `existsUnique_algHom_minusForm`).  The standard map is the map which this universal property
  gives from the generators with the same names in the larger algebra
  (`incl_eq_minusFormLift`), and the only algebra map which sends each `minusG i` and each
  `minusE i` to the element with the same name and index (`eq_incl_of_minusForm`).
* For `a = 2` and `z = 1` the map from two to three strands sends the crossing generator to the
  first crossing generator and not to the second one, its values are not zero, and it is not
  surjective.
-/

namespace BMWAlgebraB.TowerSanity

open BMWAlgebraB

section general

variable {R : Type*} [CommRing R] (a z : Rˣ) {l m n : ℕ}

/-- The standard map sends a crossing generator to the crossing generator with the same
index. -/
theorem incl_g (h : m ≤ n) (i : Fin (m - 1)) :
    incl a z h (g a z i) = g a z (⟨i.val, by have := i.2; omega⟩ : Fin (n - 1)) :=
  lift_g a z _ _ _ _ _ _ _ _ _ _ _ i

/-- The standard map sends the inverse of a crossing generator to the inverse of the crossing
generator with the same index. -/
theorem incl_g_inv (h : m ≤ n) (i : Fin (m - 1)) :
    incl a z h (((g a z i)⁻¹ : (BMWAlgebraB R a z m)ˣ) : BMWAlgebraB R a z m) =
      (((g a z (⟨i.val, by have := i.2; omega⟩ : Fin (n - 1)))⁻¹ : (BMWAlgebraB R a z n)ˣ) :
        BMWAlgebraB R a z n) :=
  lift_g_inv a z _ _ _ _ _ _ _ _ _ _ _ i

/-- The standard map sends a cup–cap generator to the cup–cap generator with the same index. -/
theorem incl_e (h : m ≤ n) (i : Fin (m - 1)) :
    incl a z h (e a z i) = e a z (⟨i.val, by have := i.2; omega⟩ : Fin (n - 1)) :=
  lift_e a z _ _ _ _ _ _ _ _ _ _ _ i

/-- The one-step map of the tower, from `n` strands to `n + 1` strands, on the generators. -/
theorem incl_succ (n : ℕ) (i : Fin (n - 1)) :
    incl a z (Nat.le_succ n) (g a z i) =
        g a z (⟨i.val, by have := i.2; omega⟩ : Fin (n + 1 - 1)) ∧
      incl a z (Nat.le_succ n) (e a z i) =
        e a z (⟨i.val, by have := i.2; omega⟩ : Fin (n + 1 - 1)) :=
  ⟨incl_g a z _ i, incl_e a z _ i⟩

/-- The standard map is a map of algebras: it fixes the scalars. -/
theorem incl_algebraMap (h : m ≤ n) (r : R) :
    incl a z h (algebraMap R (BMWAlgebraB R a z m) r) = algebraMap R (BMWAlgebraB R a z n) r :=
  (incl a z h).commutes r

/-- The standard map is the only algebra map which sends every generator to the generator with
the same index. -/
theorem existsUnique_incl (h : m ≤ n) :
    ∃! φ : BMWAlgebraB R a z m →ₐ[R] BMWAlgebraB R a z n,
      (∀ i : Fin (m - 1), φ (g a z i) =
          g a z (⟨i.val, by have := i.2; omega⟩ : Fin (n - 1))) ∧
        ∀ i : Fin (m - 1), φ (e a z i) =
          e a z (⟨i.val, by have := i.2; omega⟩ : Fin (n - 1)) := by
  refine ⟨incl a z h, ⟨fun i => incl_g a z h i, fun i => incl_e a z h i⟩, ?_⟩
  rintro φ ⟨hg, he⟩
  exact algHom_ext a z (fun i => (hg i).trans (incl_g a z h i).symm)
    fun i => (he i).trans (incl_e a z h i).symm

/-- An algebra map which sends every generator to the generator with the same index is the
standard map. -/
theorem eq_incl_of_generators (h : m ≤ n) (φ : BMWAlgebraB R a z m →ₐ[R] BMWAlgebraB R a z n)
    (hg : ∀ i : Fin (m - 1), φ (g a z i) =
      g a z (⟨i.val, by have := i.2; omega⟩ : Fin (n - 1)))
    (he : ∀ i : Fin (m - 1), φ (e a z i) =
      e a z (⟨i.val, by have := i.2; omega⟩ : Fin (n - 1))) :
    φ = incl a z h :=
  algHom_ext a z (fun i => (hg i).trans (incl_g a z h i).symm)
    fun i => (he i).trans (incl_e a z h i).symm

/-- The standard map from `n` strands to `n` strands is the identity. -/
theorem incl_refl (n : ℕ) : incl a z (le_refl n) = AlgHom.id R (BMWAlgebraB R a z n) :=
  algHom_ext a z (fun i => incl_g a z _ i) fun i => incl_e a z _ i

/-- The standard maps compose. -/
theorem incl_comp (h₁ : l ≤ m) (h₂ : m ≤ n) :
    (incl a z h₂).comp (incl a z h₁) = incl a z (h₁.trans h₂) :=
  algHom_ext a z
    (fun i => by
      rw [AlgHom.comp_apply, incl_g, incl_g, incl_g])
    fun i => by
      rw [AlgHom.comp_apply, incl_e, incl_e, incl_e]

/-- The standard map is injective, over every commutative ring and for all invertible
parameters: the algebra on `m` strands is included in the algebra on `n ≥ m` strands.  The
proof is in `Canon.Lemmas.BMW.TowerInjective`: the map carries the basis of the normal words
to a part of the basis of the normal words. -/
theorem incl_injective (h : m ≤ n) : Function.Injective (incl a z h) :=
  BMWAlgebraB.incl_injective a z h

/-- Two elements of the algebra on `n` strands with the same image on `n + 1` strands are
equal. -/
theorem incl_succ_eq_iff (n : ℕ) (x y : BMWAlgebraB R a z n) :
    incl a z (Nat.le_succ n) x = incl a z (Nat.le_succ n) y ↔ x = y :=
  (incl_injective a z (Nat.le_succ n)).eq_iff

/-- The standard map from `n` to `n + 2` strands is the composite of the two one-step maps of
the tower. -/
theorem incl_add_two (n : ℕ) (x : BMWAlgebraB R a z n) :
    incl a z (Nat.le_add_right n 2) x =
      incl a z (Nat.le_succ (n + 1)) (incl a z (Nat.le_succ n) x) := by
  rw [← AlgHom.comp_apply, incl_comp]

/-- The standard map commutes with products of generators: the image of `g 0 * e 1 * g 0` from
three strands in four strands. -/
theorem incl_word :
    incl a z (Nat.le_succ 3) ((g (n := 3) a z 0 : BMWAlgebraB R a z 3) * e (n := 3) a z 1 *
        g (n := 3) a z 0) =
      (g (n := 4) a z 0 : BMWAlgebraB R a z 4) * e (n := 4) a z 1 * g (n := 4) a z 0 := by
  rw [map_mul, map_mul, incl_g, incl_e]
  rfl

/-- The crossing generator on two strands goes to the first crossing generator on three
strands. -/
theorem incl_two_three_g :
    incl a z (Nat.le_succ 2) (g (n := 2) a z 0) = g (n := 3) a z 0 :=
  incl_g a z _ 0

/-- On at most one strand there is no generator: every element of the algebra is a scalar, and
the standard map sends it to the same scalar of the larger algebra. -/
theorem incl_of_le_one (hm : m ≤ 1) (h : m ≤ n) (x : BMWAlgebraB R a z m) :
    ∃ r : R, x = algebraMap R (BMWAlgebraB R a z m) r ∧
      incl a z h x = algebraMap R (BMWAlgebraB R a z n) r := by
  have hempty : ∀ i : Fin (m - 1), False := fun i => by have := i.2; omega
  refine BMWAlgebraB.induction a z
    (C := fun x => ∃ r : R, x = algebraMap R (BMWAlgebraB R a z m) r ∧
      incl a z h x = algebraMap R (BMWAlgebraB R a z n) r)
    (fun r => ⟨r, rfl, incl_algebraMap a z h r⟩) (fun i => (hempty i).elim)
    (fun i => (hempty i).elim) (fun i => (hempty i).elim) ?_ ?_ x
  · rintro _ _ ⟨r, rfl, hr⟩ ⟨s, rfl, hs⟩
    exact ⟨r + s, (map_add _ _ _).symm, by rw [map_add, hr, hs, map_add]⟩
  · rintro _ _ ⟨r, rfl, hr⟩ ⟨s, rfl, hs⟩
    exact ⟨r * s, (map_mul _ _ _).symm, by rw [map_mul, hr, hs, map_mul]⟩

end general

/-! ### The presentation with the skein relation `g - g⁻¹ = z (e - 1)`

Goodman and Hauschild's algebra `W_n` has parameters `λ`, `z`, `δ` with `λ⁻¹ - λ = z (δ - 1)`
and the relations (1) to (7) of their Definition 3.1.  Let `j` be an element of `R` of square
`-1`, for instance `Complex.I`.  The tests below show that `BMWAlgebraB R a z n`, with the
generators `j • g i` and `-e i`, is the algebra which these relations present for `λ = -j * a`,
for `-j * z` in the place of `z` and for `δ = -delta a z`, and that `incl` is their map `ι`.
The authors also ask that `δ` be invertible; the presentation does not use it. -/

section minusForm

variable {R : Type*} [CommRing R] (a z : Rˣ) {m n : ℕ} (j : R)

/-- The crossing generator of the presentation with `g - g⁻¹ = z (e - 1)`: the unit `j • g i`,
whose inverse is `-j • (g i)⁻¹`, where `j * j = -1`. -/
def minusG (hj : j * j = -1) (i : Fin (n - 1)) : (BMWAlgebraB R a z n)ˣ :=
  ⟨j • (g a z i : BMWAlgebraB R a z n),
    -j • (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n),
    by rw [smul_mul_smul_comm, Units.mul_inv, mul_neg, hj, neg_neg, one_smul],
    by rw [smul_mul_smul_comm, Units.inv_mul, neg_mul, hj, neg_neg, one_smul]⟩

/-- The cup–cap generator of the presentation with `g - g⁻¹ = z (e - 1)`: the element
`-e i`. -/
def minusE (i : Fin (n - 1)) : BMWAlgebraB R a z n :=
  -e a z i

/-- The parameters are admissible: `λ = -j * a` is invertible with inverse `j * a⁻¹`, and
`λ⁻¹ - λ = z' (δ - 1)` for `z' = -j * z` and `δ = -delta a z`. -/
theorem minusForm_parameters (hj : j * j = -1) :
    -j * (a : R) * (j * ((a⁻¹ : Rˣ) : R)) = 1 ∧
      j * ((a⁻¹ : Rˣ) : R) - -j * (a : R) = -j * (z : R) * (-delta a z - 1) := by
  refine ⟨?_, ?_⟩
  · linear_combination (-((a : R) * ((a⁻¹ : Rˣ) : R))) * hj + Units.mul_inv a
  · unfold delta
    linear_combination (-(j * ((a : R) + ((a⁻¹ : Rˣ) : R)))) * Units.mul_inv z

/-- The generator `minusG i` is `j • g i`. -/
theorem minusG_val (hj : j * j = -1) (i : Fin (n - 1)) :
    (minusG a z j hj i : BMWAlgebraB R a z n) = j • (g a z i : BMWAlgebraB R a z n) :=
  rfl

/-- Relation (1), inverses: the inverse of `minusG i` is `-j • (g i)⁻¹`. -/
theorem minusG_inv (hj : j * j = -1) (i : Fin (n - 1)) :
    (((minusG a z j hj i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) =
      -j • (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) :=
  rfl

/-- Relation (2): the square of `minusE i` is `δ` times `minusE i`, with `δ = -delta a z`. -/
theorem minusE_mul_self (i : Fin (n - 1)) :
    minusE a z i * minusE a z i = -delta a z • minusE a z i := by
  rw [minusE, neg_mul_neg, e_mul_e, neg_smul, smul_neg, neg_neg]

/-- Relation (3), the braid relation for neighbours. -/
theorem minusG_braid (hj : j * j = -1) (i k : Fin (n - 1)) (h : k.val = i.val + 1) :
    (minusG a z j hj i : BMWAlgebraB R a z n) * minusG a z j hj k * minusG a z j hj i =
      minusG a z j hj k * minusG a z j hj i * minusG a z j hj k := by
  simp only [minusG_val, smul_mul_smul_comm, g_braid a z i k h]

/-- Relation (3), crossing generators at distance at least two commute. -/
theorem minusG_comm (hj : j * j = -1) (i k : Fin (n - 1)) (h : i.val + 2 ≤ k.val) :
    (minusG a z j hj i : BMWAlgebraB R a z n) * minusG a z j hj k =
      minusG a z j hj k * minusG a z j hj i := by
  simp only [minusG_val, smul_mul_smul_comm, g_comm a z i k h]

/-- Relation (4): a crossing generator and a cup–cap generator at distance at least two
commute. -/
theorem minusG_minusE_comm (hj : j * j = -1) (i k : Fin (n - 1))
    (h : i.val + 2 ≤ k.val ∨ k.val + 2 ≤ i.val) :
    (minusG a z j hj i : BMWAlgebraB R a z n) * minusE a z k =
      minusE a z k * minusG a z j hj i := by
  have hc : (g a z i : BMWAlgebraB R a z n) * e a z k = e a z k * g a z i :=
    h.elim (g_e_comm a z i k) fun h' => (e_g_comm a z k i h').symm
  rw [minusG_val, minusE, smul_mul_assoc, mul_neg, hc, neg_mul, mul_smul_comm, smul_neg]

/-- Relation (4): cup–cap generators at distance at least two commute. -/
theorem minusE_comm (i k : Fin (n - 1)) (h : i.val + 2 ≤ k.val ∨ k.val + 2 ≤ i.val) :
    minusE a z i * minusE a z k = minusE a z k * minusE a z i := by
  have hc : e a z i * e a z k = e a z k * e a z i :=
    h.elim (e_comm a z i k) fun h' => (e_comm a z k i h').symm
  rw [minusE, minusE, neg_mul_neg, neg_mul_neg, hc]

/-- Relation (5), the first tangle relation. -/
theorem minusE_minusE_minusE (i k : Fin (n - 1)) (h : k.val = i.val + 1 ∨ i.val = k.val + 1) :
    minusE a z i * minusE a z k * minusE a z i = minusE a z i := by
  rw [minusE, minusE, neg_mul_neg, mul_neg, e_e_e a z i k h]

/-- Relation (5), the second tangle relation. -/
theorem minusG_minusG_minusE (hj : j * j = -1) (i k : Fin (n - 1))
    (h : k.val = i.val + 1 ∨ i.val = k.val + 1) :
    (minusG a z j hj i : BMWAlgebraB R a z n) * minusG a z j hj k * minusE a z i =
      minusE a z k * minusE a z i := by
  rw [minusG_val, minusG_val, minusE, minusE, smul_mul_smul_comm, hj, neg_mul_neg, mul_neg,
    smul_mul_assoc, g_g_e a z i k h, neg_smul, one_smul, neg_neg]

/-- Relation (5), the third tangle relation. -/
theorem minusE_minusG_minusG (hj : j * j = -1) (i k : Fin (n - 1))
    (h : k.val = i.val + 1 ∨ i.val = k.val + 1) :
    minusE a z i * (minusG a z j hj k : BMWAlgebraB R a z n) * minusG a z j hj i =
      minusE a z i * minusE a z k := by
  rw [minusG_val, minusG_val, minusE, minusE, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
    smul_smul, hj, neg_mul, neg_mul, e_g_g a z i k h, neg_mul_neg]
  module

/-- Relation (6), the skein relation in the form `g - g⁻¹ = z' (e - 1)`, with `z' = -j * z`. -/
theorem minusG_sub_inv (hj : j * j = -1) (i : Fin (n - 1)) :
    (minusG a z j hj i : BMWAlgebraB R a z n) -
        (((minusG a z j hj i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) =
      (-j * (z : R)) • (minusE a z i - 1) := by
  rw [minusG_val, minusG_inv, minusE, neg_smul, sub_neg_eq_add, ← smul_add, skein, smul_smul]
  module

/-- Relation (7), untwisting on the left: `g e = λ⁻¹ e` with `λ⁻¹ = j * a⁻¹`. -/
theorem minusG_mul_minusE (hj : j * j = -1) (i : Fin (n - 1)) :
    (minusG a z j hj i : BMWAlgebraB R a z n) * minusE a z i =
      (j * ((a⁻¹ : Rˣ) : R)) • minusE a z i := by
  rw [minusG_val, minusE, smul_mul_assoc, mul_neg, g_mul_e, smul_neg, smul_neg, smul_smul]

/-- Relation (7), untwisting on the right: `e g = λ⁻¹ e` with `λ⁻¹ = j * a⁻¹`. -/
theorem minusE_mul_minusG (hj : j * j = -1) (i : Fin (n - 1)) :
    minusE a z i * (minusG a z j hj i : BMWAlgebraB R a z n) =
      (j * ((a⁻¹ : Rˣ) : R)) • minusE a z i := by
  rw [minusG_val, minusE, mul_smul_comm, neg_mul, e_mul_g, smul_neg, smul_neg, smul_smul]

/-- Relation (7), untwisting between neighbours: `e g' e = λ e` with `λ = -j * a`. -/
theorem minusE_minusG_minusE (hj : j * j = -1) (i k : Fin (n - 1))
    (h : k.val = i.val + 1 ∨ i.val = k.val + 1) :
    minusE a z i * (minusG a z j hj k : BMWAlgebraB R a z n) * minusE a z i =
      (-j * (a : R)) • minusE a z i := by
  rw [minusG_val, minusE, mul_smul_comm, smul_mul_assoc, neg_mul, neg_mul_neg,
    e_g_e a z i k h]
  module

/-- The relations (2) to (7) of Goodman and Hauschild's Definition 3.1 for units `G i` and
elements `E i` of an `R`-algebra, with `lam`, `lamInv`, `zz`, `del` in the places of `λ`, `λ⁻¹`,
`z`, `δ`.  Their relation (1) says that the `G i` are units. -/
def MinusFormRelations {A : Type*} [Ring A] [Algebra R A] {k : ℕ} (lam lamInv zz del : R)
    (G : Fin k → Aˣ) (E : Fin k → A) : Prop :=
  (∀ i, E i * E i = del • E i) ∧
  (∀ i l : Fin k, l.val = i.val + 1 → (G i : A) * G l * G i = G l * G i * G l) ∧
  (∀ i l : Fin k, i.val + 2 ≤ l.val → (G i : A) * G l = G l * G i) ∧
  (∀ i l : Fin k, i.val + 2 ≤ l.val ∨ l.val + 2 ≤ i.val → (G i : A) * E l = E l * G i) ∧
  (∀ i l : Fin k, i.val + 2 ≤ l.val → E i * E l = E l * E i) ∧
  (∀ i l : Fin k, l.val = i.val + 1 ∨ i.val = l.val + 1 → E i * E l * E i = E i) ∧
  (∀ i l : Fin k, l.val = i.val + 1 ∨ i.val = l.val + 1 → (G i : A) * G l * E i = E l * E i) ∧
  (∀ i l : Fin k, l.val = i.val + 1 ∨ i.val = l.val + 1 → E i * (G l : A) * G i = E i * E l) ∧
  (∀ i, (G i : A) - ((G i)⁻¹ : Aˣ) = zz • (E i - 1)) ∧
  (∀ i, (G i : A) * E i = lamInv • E i) ∧
  (∀ i, E i * (G i : A) = lamInv • E i) ∧
  ∀ i l : Fin k, l.val = i.val + 1 ∨ i.val = l.val + 1 → E i * (G l : A) * E i = lam • E i

/-- The generators `minusG i` and `minusE i` satisfy the relations of Goodman and Hauschild
for `λ = -j * a`, `λ⁻¹ = j * a⁻¹`, for `-j * z` in the place of `z`, and for
`δ = -delta a z`. -/
theorem minusFormRelations_minus (hj : j * j = -1) :
    MinusFormRelations (-j * (a : R)) (j * ((a⁻¹ : Rˣ) : R)) (-j * (z : R)) (-delta a z)
      (minusG a z j hj (n := n)) (minusE a z) :=
  ⟨minusE_mul_self a z, minusG_braid a z j hj, minusG_comm a z j hj,
    minusG_minusE_comm a z j hj, fun i l h => minusE_comm a z i l (Or.inl h),
    minusE_minusE_minusE a z, minusG_minusG_minusE a z j hj, minusE_minusG_minusG a z j hj,
    minusG_sub_inv a z j hj, minusG_mul_minusE a z j hj, minusE_mul_minusG a z j hj,
    minusE_minusG_minusE a z j hj⟩

/-- An algebra map carries a family with the relations of Goodman and Hauschild to a family
with the same relations. -/
theorem MinusFormRelations.map {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    {k : ℕ} {lam lamInv zz del : R} {G : Fin k → Aˣ} {E : Fin k → A}
    (h : MinusFormRelations lam lamInv zz del G E) (φ : A →ₐ[R] B) :
    MinusFormRelations lam lamInv zz del (fun i => Units.map (φ : A →* B) (G i))
      fun i => φ (E i) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨fun i => ?_, fun i l hil => ?_, fun i l hil => ?_, fun i l hil => ?_,
    fun i l hil => ?_, fun i l hil => ?_, fun i l hil => ?_, fun i l hil => ?_, fun i => ?_,
    fun i => ?_, fun i => ?_, fun i l hil => ?_⟩
  · simpa only [map_mul, map_smul] using congrArg φ (h1 i)
  · simpa only [map_mul, Units.coe_map, MonoidHom.coe_coe] using congrArg φ (h2 i l hil)
  · simpa only [map_mul, Units.coe_map, MonoidHom.coe_coe] using congrArg φ (h3 i l hil)
  · simpa only [map_mul, Units.coe_map, MonoidHom.coe_coe] using congrArg φ (h4 i l hil)
  · simpa only [map_mul] using congrArg φ (h5 i l hil)
  · simpa only [map_mul] using congrArg φ (h6 i l hil)
  · simpa only [map_mul, Units.coe_map, MonoidHom.coe_coe] using congrArg φ (h7 i l hil)
  · simpa only [map_mul, Units.coe_map, MonoidHom.coe_coe] using congrArg φ (h8 i l hil)
  · simpa only [map_sub, map_smul, map_one, Units.coe_map, Units.coe_map_inv,
      MonoidHom.coe_coe] using congrArg φ (h9 i)
  · simpa only [map_mul, map_smul, Units.coe_map, MonoidHom.coe_coe] using congrArg φ (h10 i)
  · simpa only [map_mul, map_smul, Units.coe_map, MonoidHom.coe_coe] using congrArg φ (h11 i)
  · simpa only [map_mul, map_smul, Units.coe_map, MonoidHom.coe_coe] using
      congrArg φ (h12 i l hil)

/-- The first members of a family with the relations of Goodman and Hauschild form a family
with the same relations. -/
theorem MinusFormRelations.castLE {A : Type*} [Ring A] [Algebra R A] {k k' : ℕ}
    {lam lamInv zz del : R} {G : Fin k → Aˣ} {E : Fin k → A}
    (h : MinusFormRelations lam lamInv zz del G E) (hk : k' ≤ k) :
    MinusFormRelations lam lamInv zz del (fun i : Fin k' => G (Fin.castLE hk i))
      fun i => E (Fin.castLE hk i) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨fun i => h1 _, fun i l hil => h2 _ _ hil, fun i l hil => h3 _ _ hil,
    fun i l hil => h4 _ _ hil, fun i l hil => h5 _ _ hil, fun i l hil => h6 _ _ hil,
    fun i l hil => h7 _ _ hil, fun i l hil => h8 _ _ hil, fun i => h9 _, fun i => h10 _,
    fun i => h11 _, fun i l hil => h12 _ _ hil⟩

/-- The unit `-j • u` of an `R`-algebra, with inverse `j • u⁻¹`, for a unit `u`, where
`j * j = -1`. -/
def negSMulUnit (hj : j * j = -1) {A : Type*} [Ring A] [Algebra R A] (u : Aˣ) : Aˣ :=
  ⟨-j • (u : A), j • ((u⁻¹ : Aˣ) : A),
    by rw [smul_mul_smul_comm, Units.mul_inv, neg_mul, hj, neg_neg, one_smul],
    by rw [smul_mul_smul_comm, Units.inv_mul, mul_neg, hj, neg_neg, one_smul]⟩

/-- From a family `G`, `E` with the relations of Goodman and Hauschild for `λ = -j * a`,
`-j * z` and `δ = -delta a z`, the family `-j • G i`, `-E i` satisfies the relations which
`BMWAlgebraB.lift` asks for. -/
theorem plusForm_of_minusFormRelations (hj : j * j = -1) {A : Type*} [Ring A] [Algebra R A]
    (G : Fin (n - 1) → Aˣ) (E : Fin (n - 1) → A)
    (h : MinusFormRelations (-j * (a : R)) (j * ((a⁻¹ : Rˣ) : R)) (-j * (z : R)) (-delta a z)
      G E) :
    (∀ i, (negSMulUnit j hj (G i) : A) + ((negSMulUnit j hj (G i))⁻¹ : Aˣ) =
        (z : R) • (1 + -E i)) ∧
      (∀ i l : Fin (n - 1), l.val = i.val + 1 →
        (negSMulUnit j hj (G i) : A) * negSMulUnit j hj (G l) * negSMulUnit j hj (G i) =
          negSMulUnit j hj (G l) * negSMulUnit j hj (G i) * negSMulUnit j hj (G l)) ∧
      (∀ i l : Fin (n - 1), i.val + 2 ≤ l.val →
        (negSMulUnit j hj (G i) : A) * negSMulUnit j hj (G l) =
          negSMulUnit j hj (G l) * negSMulUnit j hj (G i)) ∧
      (∀ i l : Fin (n - 1), l.val = i.val + 1 ∨ i.val = l.val + 1 →
        -E i * -E l * -E i = -E i) ∧
      (∀ i l : Fin (n - 1), l.val = i.val + 1 ∨ i.val = l.val + 1 →
        (negSMulUnit j hj (G i) : A) * negSMulUnit j hj (G l) * -E i = -E l * -E i) ∧
      (∀ i l : Fin (n - 1), l.val = i.val + 1 ∨ i.val = l.val + 1 →
        -E i * (negSMulUnit j hj (G l) : A) * negSMulUnit j hj (G i) = -E i * -E l) ∧
      (∀ i, (negSMulUnit j hj (G i) : A) * -E i = ((a⁻¹ : Rˣ) : R) • -E i) ∧
      (∀ i, -E i * (negSMulUnit j hj (G i) : A) = ((a⁻¹ : Rˣ) : R) • -E i) ∧
      ∀ i l : Fin (n - 1), l.val = i.val + 1 ∨ i.val = l.val + 1 →
        -E i * (negSMulUnit j hj (G l) : A) * -E i = (a : R) • -E i := by
  obtain ⟨-, hbraid, hcomm, -, -, heee, hgge, hegg, hskein, hgE, hEg, hege⟩ := h
  have h1 : -j * j = 1 := by rw [neg_mul, hj, neg_neg]
  have h2 : j * -j = 1 := by rw [mul_neg, hj, neg_neg]
  have h3 : -j * -j = -1 := by rw [neg_mul_neg, hj]
  have hG' : ∀ i, (negSMulUnit j hj (G i) : A) = -j • (G i : A) := fun _ => rfl
  have hG'inv : ∀ i, (((negSMulUnit j hj (G i))⁻¹ : Aˣ) : A) = j • (((G i)⁻¹ : Aˣ) : A) :=
    fun _ => rfl
  refine ⟨fun i => ?_, fun i l hil => ?_, fun i l hil => ?_, fun i l hil => ?_,
    fun i l hil => ?_, fun i l hil => ?_, fun i => ?_, fun i => ?_, fun i l hil => ?_⟩
  · rw [hG', hG'inv, neg_smul, neg_add_eq_sub, ← neg_sub, ← smul_sub, hskein, smul_smul,
      ← mul_assoc, h2]
    module
  · simp only [hG', smul_mul_smul_comm, hbraid i l hil]
  · simp only [hG', smul_mul_smul_comm, hcomm i l hil]
  · rw [neg_mul_neg, mul_neg, heee i l hil]
  · rw [hG', hG', smul_mul_smul_comm, h3, smul_mul_assoc, mul_neg, hgge i l hil, neg_mul_neg]
    module
  · rw [hG', hG', mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul, h3, neg_mul, neg_mul,
      hegg i l hil, neg_mul_neg]
    module
  · rw [hG', smul_mul_assoc, mul_neg, hgE, smul_neg, smul_smul, ← mul_assoc, h1]
    module
  · rw [hG', mul_smul_comm, neg_mul, hEg, smul_neg, smul_smul, ← mul_assoc, h1]
    module
  · rw [hG', mul_smul_comm, smul_mul_assoc, neg_mul, neg_mul_neg, hege i l hil, smul_smul,
      ← mul_assoc, h3]
    module

/-- The universal property of the presentation with `g - g⁻¹ = z' (e - 1)`, as a construction:
units `G i` and elements `E i` of an `R`-algebra `A` with the relations of Goodman and Hauschild
for `λ = -j * a`, `z' = -j * z` and `δ = -delta a z` give the algebra map from
`BMWAlgebraB R a z n` to `A` which sends `g i` to `-j • G i` and `e i` to `-E i`, that is,
`minusG i` to `G i` and `minusE i` to `E i`. -/
def minusFormLift (hj : j * j = -1) {A : Type*} [Ring A] [Algebra R A] (G : Fin (n - 1) → Aˣ)
    (E : Fin (n - 1) → A)
    (h : MinusFormRelations (-j * (a : R)) (j * ((a⁻¹ : Rˣ) : R)) (-j * (z : R)) (-delta a z)
      G E) :
    BMWAlgebraB R a z n →ₐ[R] A :=
  have h' := plusForm_of_minusFormRelations a z j hj G E h
  lift a z (fun i => negSMulUnit j hj (G i)) (fun i => -E i) h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1
    h'.2.2.2.2.1 h'.2.2.2.2.2.1 h'.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.2

section minusFormLift

variable (hj : j * j = -1) {A : Type*} [Ring A] [Algebra R A] (G : Fin (n - 1) → Aˣ)
  (E : Fin (n - 1) → A)

/-- The map given by the universal property sends `minusG i` to `G i`. -/
theorem minusFormLift_minusG
    (h : MinusFormRelations (-j * (a : R)) (j * ((a⁻¹ : Rˣ) : R)) (-j * (z : R)) (-delta a z)
      G E) (i : Fin (n - 1)) :
    minusFormLift a z j hj G E h (minusG a z j hj i) = G i := by
  rw [minusG_val, map_smul]
  refine (congrArg (j • ·) (lift_g a z _ _ _ _ _ _ _ _ _ _ _ i)).trans ?_
  show j • -j • (G i : A) = G i
  rw [smul_smul, mul_neg, hj, neg_neg, one_smul]

/-- The map given by the universal property sends `minusE i` to `E i`. -/
theorem minusFormLift_minusE
    (h : MinusFormRelations (-j * (a : R)) (j * ((a⁻¹ : Rˣ) : R)) (-j * (z : R)) (-delta a z)
      G E) (i : Fin (n - 1)) :
    minusFormLift a z j hj G E h (minusE a z i) = E i := by
  rw [minusE, map_neg]
  refine (congrArg (-·) (lift_e a z _ (fun i => -E i) _ _ _ _ _ _ _ _ _ i)).trans ?_
  exact neg_neg _

/-- Two algebra maps out of `BMWAlgebraB R a z n` which agree on the generators `minusG i`
and `minusE i` are equal. -/
theorem algHom_ext_minusForm {f f' : BMWAlgebraB R a z n →ₐ[R] A}
    (hg : ∀ i : Fin (n - 1), f (minusG a z j hj i) = f' (minusG a z j hj i))
    (he : ∀ i, f (minusE a z i) = f' (minusE a z i)) : f = f' := by
  refine algHom_ext a z (fun i => ?_) fun i => ?_
  · have h1 : (g a z i : BMWAlgebraB R a z n) =
        -j • (minusG a z j hj i : BMWAlgebraB R a z n) := by
      rw [minusG_val, smul_smul, neg_mul, hj, neg_neg, one_smul]
    rw [h1, map_smul, map_smul, hg]
  · have h1 : e a z i = -minusE a z i := by rw [minusE, neg_neg]
    rw [h1, map_neg, map_neg, he]

/-- The universal property of the presentation with `g - g⁻¹ = z' (e - 1)`: units `G i` and
elements `E i` of an `R`-algebra with the relations of Goodman and Hauschild for `λ = -j * a`,
`z' = -j * z` and `δ = -delta a z` are the images of the `minusG i` and the `minusE i` under
exactly one algebra map.  With `minusFormRelations_minus`, the algebra with these generators is
the one that their relations present. -/
theorem existsUnique_algHom_minusForm
    (h : MinusFormRelations (-j * (a : R)) (j * ((a⁻¹ : Rˣ) : R)) (-j * (z : R)) (-delta a z)
      G E) :
    ∃! φ : BMWAlgebraB R a z n →ₐ[R] A,
      (∀ i, φ (minusG a z j hj i) = G i) ∧ ∀ i, φ (minusE a z i) = E i :=
  ⟨minusFormLift a z j hj G E h,
    ⟨minusFormLift_minusG a z j hj G E h, minusFormLift_minusE a z j hj G E h⟩,
    fun _ hφ => algHom_ext_minusForm a z j hj
      (fun i => (hφ.1 i).trans (minusFormLift_minusG a z j hj G E h i).symm)
      fun i => (hφ.2 i).trans (minusFormLift_minusE a z j hj G E h i).symm⟩

end minusFormLift

/-- The standard map sends `minusG i` to the generator `minusG i` of the larger algebra. -/
theorem incl_minusG (hj : j * j = -1) (h : m ≤ n) (i : Fin (m - 1)) :
    incl a z h (minusG a z j hj i) =
      minusG a z j hj (⟨i.val, by have := i.2; omega⟩ : Fin (n - 1)) := by
  rw [minusG_val, minusG_val, map_smul, incl_g]

/-- The standard map sends `minusE i` to the generator `minusE i` of the larger algebra. -/
theorem incl_minusE (h : m ≤ n) (i : Fin (m - 1)) :
    incl a z h (minusE a z i) = minusE a z (⟨i.val, by have := i.2; omega⟩ : Fin (n - 1)) := by
  rw [minusE, minusE, map_neg, incl_e]

/-- The relations are preserved: the images under the standard map of the generators
`minusG i` and `minusE i` satisfy the relations of Goodman and Hauschild in the larger algebra,
for the translated parameters. -/
theorem minusFormRelations_incl (hj : j * j = -1) (h : m ≤ n) :
    MinusFormRelations (-j * (a : R)) (j * ((a⁻¹ : Rˣ) : R)) (-j * (z : R)) (-delta a z)
      (fun i : Fin (m - 1) =>
        Units.map (incl a z h : BMWAlgebraB R a z m →* BMWAlgebraB R a z n) (minusG a z j hj i))
      fun i => incl a z h (minusE a z i) :=
  (minusFormRelations_minus a z j hj).map (incl a z h)

/-- Goodman and Hauschild's definition of `ι`: the standard map is the map which the universal
property of their presentation gives from the generators with the same names and indices in the
larger algebra. -/
theorem incl_eq_minusFormLift (hj : j * j = -1) (h : m ≤ n) :
    incl a z h =
      minusFormLift a z j hj
        (fun i : Fin (m - 1) => minusG a z j hj (Fin.castLE (Nat.sub_le_sub_right h 1) i))
        (fun i => minusE a z (Fin.castLE (Nat.sub_le_sub_right h 1) i))
        ((minusFormRelations_minus a z j hj).castLE (Nat.sub_le_sub_right h 1)) :=
  algHom_ext_minusForm a z j hj
    (fun i => (incl_minusG a z j hj h i).trans
      (minusFormLift_minusG a z j hj
        (fun i => minusG a z j hj (Fin.castLE (Nat.sub_le_sub_right h 1) i))
        (fun i => minusE a z (Fin.castLE (Nat.sub_le_sub_right h 1) i)) _ i).symm)
    fun i => (incl_minusE a z h i).trans
      (minusFormLift_minusE a z j hj
        (fun i => minusG a z j hj (Fin.castLE (Nat.sub_le_sub_right h 1) i))
        (fun i => minusE a z (Fin.castLE (Nat.sub_le_sub_right h 1) i)) _ i).symm

/-- The standard map is the only algebra map which sends every generator `minusG i` and every
generator `minusE i` of Goodman and Hauschild's presentation to the generator with the same
name and index. -/
theorem eq_incl_of_minusForm (hj : j * j = -1) (h : m ≤ n)
    (φ : BMWAlgebraB R a z m →ₐ[R] BMWAlgebraB R a z n)
    (hg : ∀ i : Fin (m - 1), φ (minusG a z j hj i) =
      minusG a z j hj (⟨i.val, by have := i.2; omega⟩ : Fin (n - 1)))
    (he : ∀ i : Fin (m - 1), φ (minusE a z i) =
      minusE a z (⟨i.val, by have := i.2; omega⟩ : Fin (n - 1))) :
    φ = incl a z h :=
  algHom_ext_minusForm a z j hj
    (fun i => (hg i).trans (incl_minusG a z j hj h i).symm)
    fun i => (he i).trans (incl_minusE a z h i).symm

/-- Under the universal property, composing with the standard map restricts a family of
generators to its first members: for a family `G`, `E` on `n` strands in an algebra `A`, the
map of the family followed after the standard map is the map of the restricted family. -/
theorem minusFormLift_comp_incl (hj : j * j = -1) (h : m ≤ n) {A : Type*} [Ring A]
    [Algebra R A] (G : Fin (n - 1) → Aˣ) (E : Fin (n - 1) → A)
    (hGE : MinusFormRelations (-j * (a : R)) (j * ((a⁻¹ : Rˣ) : R)) (-j * (z : R))
      (-delta a z) G E) :
    (minusFormLift a z j hj G E hGE).comp (incl a z h) =
      minusFormLift a z j hj (fun i : Fin (m - 1) => G (Fin.castLE (Nat.sub_le_sub_right h 1) i))
        (fun i => E (Fin.castLE (Nat.sub_le_sub_right h 1) i))
        (hGE.castLE (Nat.sub_le_sub_right h 1)) :=
  algHom_ext_minusForm a z j hj
    (fun i => by
      rw [AlgHom.comp_apply, incl_minusG, minusFormLift_minusG, minusFormLift_minusG]
      rfl)
    fun i => by
      rw [AlgHom.comp_apply, incl_minusE, minusFormLift_minusE, minusFormLift_minusE]
      rfl

end minusForm

/-! ### Two strands inside three strands, with `a = 2` and `z = 1` -/

section three

variable (a z : ℚˣ) (ha : (a : ℚ) = 2) (hz : (z : ℚ) = 1)

include ha hz

/-- A representation of dimension three of the algebra on three strands. -/
theorem exists_rep_three :
    ∃ ρ : BMWAlgebraB ℚ a z 3 →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ,
      (∀ i : Fin 2, ρ (g (n := 3) a z i) = Models.threeG i) ∧
        ∀ i : Fin 2, ρ (e (n := 3) a z i) = Models.threeE i := by
  have hne : ∀ i j : Fin 2, (j.val = i.val + 1 ∨ i.val = j.val + 1) → i ≠ j := by
    rintro i j h rfl
    omega
  have ha' : ((a⁻¹ : ℚˣ) : ℚ) = 1 / 2 := by
    rw [Units.val_inv_eq_inv_val, ha, one_div]
  refine ⟨lift a z
    (fun i => ⟨Models.threeG i, Models.threeGInv i, Models.threeG_mul_inv i,
      Models.threeGInv_mul i⟩) Models.threeE
    (fun i => ?_) (fun i j _ => Models.three_braid i j)
    (fun i j h => absurd h (by have := j.2; omega))
    (fun i j h => Models.three_e_e_e i j (hne i j h))
    (fun i j h => Models.three_g_g_e i j (hne i j h))
    (fun i j h => Models.three_e_g_g i j (hne i j h))
    (fun i => ?_) (fun i => ?_) (fun i j h => ?_),
    lift_g (n := 3) _ _ _ _ _ _ _ _ _ _ _ _ _, lift_e (n := 3) _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  · rw [hz, one_smul]
    exact Models.three_skein i
  · rw [ha']
    exact Models.three_g_mul_e i
  · rw [ha']
    exact Models.three_e_mul_g i
  · rw [ha]
    exact Models.three_e_g_e i j (hne i j h)

/-- The crossing generator on two strands does not go to the second crossing generator on three
strands: the standard map is not the map which shifts the indices. -/
theorem incl_two_three_g_ne :
    incl a z (Nat.le_succ 2) (g (n := 2) a z 0) ≠ g (n := 3) a z 1 := by
  obtain ⟨ρ, hg, -⟩ := exists_rep_three a z ha hz
  rw [incl_two_three_g a z]
  intro h
  have h1 := congrArg ρ h
  rw [hg 0, hg 1] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp [Models.threeG] at h2

/-- The image of the cup–cap generator on two strands is not zero. -/
theorem incl_two_three_e_ne_zero :
    incl a z (Nat.le_succ 2) (e (n := 2) a z 0) ≠ 0 := by
  obtain ⟨ρ, -, he⟩ := exists_rep_three a z ha hz
  rw [incl_e]
  intro h
  have h1 := congrArg ρ h
  have h0 : ρ (e (n := 3) a z 0) = Models.threeE 0 := he 0
  rw [map_zero] at h1
  exact Models.threeE_ne_zero 0 (h0.symm.trans h1)

/-- The standard map from two to three strands is not surjective: its range is commutative,
and the two crossing generators on three strands do not commute. -/
theorem incl_two_three_not_surjective :
    ¬ Function.Surjective (incl a z (Nat.le_succ 2) :
      BMWAlgebraB ℚ a z 2 → BMWAlgebraB ℚ a z 3) := by
  intro hsurj
  obtain ⟨ρ, hg, -⟩ := exists_rep_three a z ha hz
  have hcomm : ∀ x y : BMWAlgebraB ℚ a z 2, x * y = y * x := by
    have h0 : ∀ i : Fin (2 - 1), i = 0 := fun i => Subsingleton.elim (α := Fin 1) i 0
    have hge : Commute (g (n := 2) a z 0 : BMWAlgebraB ℚ a z 2) (e a z 0) :=
      (g_mul_e a z 0).trans (e_mul_g a z 0).symm
    have hgg' : Commute (g (n := 2) a z 0 : BMWAlgebraB ℚ a z 2)
        (((g (n := 2) a z 0)⁻¹ : (BMWAlgebraB ℚ a z 2)ˣ) : BMWAlgebraB ℚ a z 2) :=
      (Units.mul_inv _).trans (Units.inv_mul _).symm
    have hg'e : Commute (((g (n := 2) a z 0)⁻¹ : (BMWAlgebraB ℚ a z 2)ˣ) : BMWAlgebraB ℚ a z 2)
        (e a z 0) := hge.units_inv_left
    have key : ∀ y : BMWAlgebraB ℚ a z 2,
        Commute (g (n := 2) a z 0 : BMWAlgebraB ℚ a z 2) y ∧
          Commute (((g (n := 2) a z 0)⁻¹ : (BMWAlgebraB ℚ a z 2)ˣ) : BMWAlgebraB ℚ a z 2) y ∧
            Commute (e (n := 2) a z 0) y := by
      intro y
      refine BMWAlgebraB.induction a z (C := fun y =>
        Commute (g (n := 2) a z 0 : BMWAlgebraB ℚ a z 2) y ∧
          Commute (((g (n := 2) a z 0)⁻¹ : (BMWAlgebraB ℚ a z 2)ˣ) : BMWAlgebraB ℚ a z 2) y ∧
            Commute (e (n := 2) a z 0) y) ?_ ?_ ?_ ?_ ?_ ?_ y
      · exact fun r => ⟨Algebra.commute_algebraMap_right r _,
          Algebra.commute_algebraMap_right r _, Algebra.commute_algebraMap_right r _⟩
      · intro i
        rw [h0 i]
        exact ⟨Commute.refl _, hgg'.symm, hge.symm⟩
      · intro i
        rw [h0 i]
        exact ⟨hgg', Commute.refl _, hg'e.symm⟩
      · intro i
        rw [h0 i]
        exact ⟨hge, hg'e, Commute.refl _⟩
      · rintro x y ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
        exact ⟨h1.add_right h4, h2.add_right h5, h3.add_right h6⟩
      · rintro x y ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
        exact ⟨h1.mul_right h4, h2.mul_right h5, h3.mul_right h6⟩
    intro x y
    refine BMWAlgebraB.induction a z (C := fun x => ∀ y, x * y = y * x) ?_ ?_ ?_ ?_ ?_ ?_ x y
    · exact fun r y => Algebra.commutes r y
    · intro i y
      rw [h0 i]
      exact (key y).1
    · intro i y
      rw [h0 i]
      exact (key y).2.1
    · intro i y
      rw [h0 i]
      exact (key y).2.2
    · intro x x' hx hx' y
      rw [add_mul, mul_add, hx, hx']
    · intro x x' hx hx' y
      rw [mul_assoc, hx', ← mul_assoc, hx, mul_assoc]
  obtain ⟨x, hx⟩ := hsurj (g (n := 3) a z 1)
  have h1 : (g (n := 3) a z 0 : BMWAlgebraB ℚ a z 3) * g (n := 3) a z 1 =
      g (n := 3) a z 1 * g (n := 3) a z 0 := by
    rw [← hx, ← incl_two_three_g a z, ← map_mul, ← map_mul, hcomm]
  have h2 := congrArg ρ h1
  rw [map_mul, map_mul, hg 0, hg 1] at h2
  exact Models.threeG_not_comm h2

end three

end BMWAlgebraB.TowerSanity
