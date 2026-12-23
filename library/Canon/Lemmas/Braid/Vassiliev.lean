import Canon.Braid.Vassiliev
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.GroupAlgebra.FreeGroupMagnus

/-!
# Lemmas on Vassiliev invariants of braids

The values of the permutation, of the number of double points and of the desingularization map
on the generators of the singular braid monoid; the Vassiliev skein relation for the extension of
an invariant to singular braids; and the first properties of Vassiliev invariants of braids with
a given permutation: they only depend on the values on these braids, they correspond to
invariants of pure braids by translation, constants are of order `0` and additive functions,
such as the exponent sum, are of order at most `1`.
-/

namespace Braid

namespace SingularBraidMonoid

open BraidGroup

variable {n : ℕ}

/-! ### Resolutions into braids -/

/-- Resolving the double points does not change a braid. -/
@[simp]
theorem resolve_ofBraid (k : ℤ) (b : BraidGroup n) : resolve n k (ofBraid n b) = b := by
  simp [resolve]

/-- Resolving the double point `τ i` with exponent `k` gives `σ i ^ k`. -/
@[simp]
theorem resolve_τ (k : ℤ) (i : Fin (n - 1)) : resolve n k (τ i) = σ i ^ k := by
  simp [resolve]

/-- The braid group embeds in the singular braid monoid. -/
theorem ofBraid_injective (n : ℕ) : Function.Injective (ofBraid n) :=
  Function.LeftInverse.injective (g := resolve n 1) (resolve_ofBraid 1)

/-! ### The permutation -/

/-- The permutation of a braid, seen as a singular braid, is its permutation as a braid. -/
@[simp]
theorem toPerm_ofBraid (b : BraidGroup n) : toPerm n (ofBraid n b) = BraidGroup.toPerm n b := by
  simp [toPerm]

/-- The elementary singular braid `τ i` has the permutation of the crossing `σ i`. -/
@[simp]
theorem toPerm_τ (i : Fin (n - 1)) : toPerm n (τ i) = BraidGroup.toPerm n (σ i) := by
  simp [toPerm]

/-! ### Double points -/

/-- The trivial braid has no double points. -/
@[simp]
theorem doublePoints_one : doublePoints (1 : SingularBraidMonoid n) = 0 := by
  simp [doublePoints]

/-- The numbers of double points add up under multiplication. -/
@[simp]
theorem doublePoints_mul (x y : SingularBraidMonoid n) :
    doublePoints (x * y) = doublePoints x + doublePoints y := by
  simp [doublePoints]

/-- A braid has no double points. -/
@[simp]
theorem doublePoints_ofBraid (b : BraidGroup n) : doublePoints (ofBraid n b) = 0 := by
  simp [doublePoints, doublePointsHom]

/-- An elementary singular braid has one double point. -/
@[simp]
theorem doublePoints_τ (i : Fin (n - 1)) : doublePoints (τ i) = 1 := by
  simp [doublePoints, doublePointsHom]

/-! ### Desingularization -/

section desingularize

variable (R : Type*) [CommRing R]

/-- A resolution sends a braid to itself. -/
@[simp]
theorem resolution_ofBraid (a b : R) (g : BraidGroup n) :
    resolution R n a b (ofBraid n g) = MonoidAlgebra.single g 1 := by
  simp [resolution, MonoidAlgebra.of_apply]

/-- The resolution with coefficients `a`, `b` sends `τ i` to `a σ i + b (σ i)⁻¹`. -/
@[simp]
theorem resolution_τ (a b : R) (i : Fin (n - 1)) :
    resolution R n a b (τ i) = MonoidAlgebra.single (σ i) a + MonoidAlgebra.single (σ i)⁻¹ b := by
  simp [resolution]

/-- The desingularization map sends a braid to itself. -/
@[simp]
theorem desingularize_ofBraid (g : BraidGroup n) :
    desingularize R n (ofBraid n g) = MonoidAlgebra.single g 1 := by
  simp [desingularize]

/-- The desingularization map sends `τ i` to `σ i - (σ i)⁻¹`. -/
theorem desingularize_τ (i : Fin (n - 1)) :
    desingularize R n (τ i) = MonoidAlgebra.single (σ i) 1 - MonoidAlgebra.single (σ i)⁻¹ 1 := by
  simp [desingularize, sub_eq_add_neg, MonoidAlgebra.single_neg]

variable {R}

open scoped Pointwise in
/-- The resolution of a singular braid is supported on braids with the same permutation. -/
theorem toPerm_eq_of_mem_support_resolution (a b : R) (x : SingularBraidMonoid n)
    {g : BraidGroup n} (h : g ∈ (resolution R n a b x).coeff.support) :
    BraidGroup.toPerm n g = toPerm n x := by
  classical
  induction x using induction_on generalizing g with
  | one =>
    rw [map_one] at h
    have hg := MonoidAlgebra.support_coeff_one_subset h
    rw [Finset.mem_one] at hg
    rw [hg, map_one, map_one]
  | braid c x ih =>
    rw [map_mul, resolution_ofBraid] at h
    obtain ⟨g₁, h₁, g₂, h₂, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset _ _ h)
    rw [MonoidAlgebra.coeff_single] at h₁
    have hc : g₁ = c := Finset.mem_singleton.1 (Finsupp.support_single_subset h₁)
    rw [map_mul, map_mul, ih h₂, hc, toPerm_ofBraid]
  | tau i x ih =>
    rw [map_mul, resolution_τ] at h
    obtain ⟨g₁, h₁, g₂, h₂, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset _ _ h)
    rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single] at h₁
    have hc : BraidGroup.toPerm n g₁ = BraidGroup.toPerm n (σ i) := by
      rcases Finset.mem_union.1 (Finsupp.support_add h₁) with h' | h'
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h')]
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h'), toPerm_σ_inv, toPerm_σ]
    rw [map_mul, map_mul, ih h₂, hc, toPerm_τ]

/-- The desingularization of a singular braid is supported on braids with the same
permutation. -/
theorem toPerm_eq_of_mem_support_desingularize (x : SingularBraidMonoid n)
    {g : BraidGroup n} (h : g ∈ (desingularize R n x).coeff.support) :
    BraidGroup.toPerm n g = toPerm n x :=
  toPerm_eq_of_mem_support_resolution 1 (-1) x h

/-- The coefficients of the desingularization of a singular braid with at least one double point
add up to zero. -/
theorem aug_desingularize (x : SingularBraidMonoid n) (h : 0 < x.doublePoints) :
    GroupAlgebra.aug R (BraidGroup n) (desingularize R n x) = 0 := by
  induction x using induction_on with
  | one => simp at h
  | braid c x ih =>
    rw [doublePoints_mul, doublePoints_ofBraid, zero_add] at h
    rw [map_mul, map_mul, ih h, mul_zero]
  | tau i x ih =>
    rw [map_mul, map_mul, desingularize_τ, map_sub, GroupAlgebra.aug_single,
      GroupAlgebra.aug_single, sub_self, zero_mul]

end desingularize

end SingularBraidMonoid

open SingularBraidMonoid BraidGroup

variable {n : ℕ} {A : Type*} [AddCommGroup A]

/-! ### The extension by the skein relation -/

/-- The skein extension is the additive extension of the invariant, applied to the
desingularization. -/
theorem skeinExtension_eq_linExt (v : BraidGroup n → A) (x : SingularBraidMonoid n) :
    skeinExtension v x = GroupAlgebra.linExt v (desingularize ℤ n x) :=
  rfl

/-- On a braid the skein extension is the invariant itself. -/
@[simp]
theorem skeinExtension_ofBraid (v : BraidGroup n → A) (b : BraidGroup n) :
    skeinExtension v (ofBraid n b) = v b := by
  rw [skeinExtension_eq_linExt, desingularize_ofBraid, GroupAlgebra.linExt_single, one_smul]

/-- The additive extension of `v` applied to a left translate. -/
theorem linExt_single_mul (v : BraidGroup n → A) (b : BraidGroup n)
    (y : MonoidAlgebra ℤ (BraidGroup n)) :
    GroupAlgebra.linExt v (MonoidAlgebra.single b 1 * y) =
      GroupAlgebra.linExt (fun c => v (b * c)) y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [mul_add, map_add, map_add, hy, hz]
  | single c a =>
    rw [MonoidAlgebra.single_mul_single, one_mul, GroupAlgebra.linExt_single,
      GroupAlgebra.linExt_single]

/-- Multiplying a singular braid by a braid on the left translates the invariant. -/
theorem skeinExtension_ofBraid_mul (v : BraidGroup n → A) (b : BraidGroup n)
    (x : SingularBraidMonoid n) :
    skeinExtension v (ofBraid n b * x) = skeinExtension (fun y => v (b * y)) x := by
  rw [skeinExtension_eq_linExt, skeinExtension_eq_linExt, map_mul, desingularize_ofBraid,
    linExt_single_mul]

/-- **The Vassiliev skein relation**: the value of the extension on a singular braid with a
distinguished double point is the difference of its values on the two braids in which that
double point is replaced by the positive and by the negative crossing. -/
theorem skeinExtension_mul_τ_mul (v : BraidGroup n → A) (x y : SingularBraidMonoid n)
    (i : Fin (n - 1)) :
    skeinExtension v (x * τ i * y) =
      skeinExtension v (x * ofBraid n (σ i) * y) -
        skeinExtension v (x * ofBraid n (σ i)⁻¹ * y) := by
  simp only [skeinExtension_eq_linExt, map_mul, desingularize_τ, desingularize_ofBraid, mul_sub,
    sub_mul, map_sub]

/-- The skein extension of an invariant depends only on its values on the braids that have the
permutation of the singular braid. -/
theorem skeinExtension_congr {v w : BraidGroup n → A} (x : SingularBraidMonoid n)
    (h : ∀ b, BraidGroup.toPerm n b = toPerm n x → v b = w b) :
    skeinExtension v x = skeinExtension w x := by
  unfold skeinExtension
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun b hb => ?_
  rw [h b (toPerm_eq_of_mem_support_desingularize x hb)]

/-- The skein extension of a constant invariant vanishes on every singular braid with at least
one double point. -/
theorem skeinExtension_const (a : A) (x : SingularBraidMonoid n) (h : 0 < x.doublePoints) :
    skeinExtension (fun _ => a) x = 0 := by
  have key : ∀ y : MonoidAlgebra ℤ (BraidGroup n),
      GroupAlgebra.linExt (fun _ : BraidGroup n => a) y =
        GroupAlgebra.aug ℤ (BraidGroup n) y • a := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, hy, hz, add_smul]
    | single c m => rw [GroupAlgebra.linExt_single, GroupAlgebra.aug_single]
  rw [skeinExtension_eq_linExt, key, aug_desingularize x h, zero_smul]

/-! ### Vassiliev invariants -/

/-- Vassiliev invariants of order at most `k` are of order at most `l` for every `l ≥ k`. -/
theorem IsVassilievOn.mono {s : Equiv.Perm (Fin n)} {k l : ℕ} {v : BraidGroup n → A}
    (h : IsVassilievOn s k v) (hkl : k ≤ l) : IsVassilievOn s l v :=
  fun x hx hl => h x hx (lt_of_le_of_lt hkl hl)

/-- Being a Vassiliev invariant of the braids with permutation `s` only depends on the values
on these braids. -/
theorem isVassilievOn_congr {s : Equiv.Perm (Fin n)} {k : ℕ} {v w : BraidGroup n → A}
    (h : ∀ b, BraidGroup.toPerm n b = s → v b = w b) :
    IsVassilievOn s k v ↔ IsVassilievOn s k w := by
  constructor
  · intro hv x hx hk
    rw [← skeinExtension_congr x fun b hb => h b (hb.trans hx)]
    exact hv x hx hk
  · intro hw x hx hk
    rw [skeinExtension_congr x fun b hb => h b (hb.trans hx)]
    exact hw x hx hk

/-- Invariants of the braids with permutation `toPerm b` correspond to invariants of pure braids
by translation by `b`, and the correspondence respects the order. -/
theorem isVassilievOn_toPerm_iff (b : BraidGroup n) (k : ℕ) (v : BraidGroup n → A) :
    IsVassilievOn (BraidGroup.toPerm n b) k v ↔ IsVassilievOn 1 k (fun p => v (b * p)) := by
  constructor
  · intro h x hx hk
    rw [← skeinExtension_ofBraid_mul]
    refine h _ ?_ ?_
    · rw [map_mul, hx, mul_one, toPerm_ofBraid]
    · rwa [doublePoints_mul, doublePoints_ofBraid, zero_add]
  · intro h x hx hk
    have hx' : x = ofBraid n b * (ofBraid n b⁻¹ * x) := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    rw [hx', skeinExtension_ofBraid_mul]
    refine h _ ?_ ?_
    · rw [map_mul, hx, toPerm_ofBraid, map_inv, inv_mul_cancel]
    · rwa [doublePoints_mul, doublePoints_ofBraid, zero_add]

/-- A constant function is a Vassiliev invariant of order `0`. -/
theorem isVassilievOn_const (s : Equiv.Perm (Fin n)) (k : ℕ) (a : A) :
    IsVassilievOn s k (fun _ => a) :=
  fun x _ hk => skeinExtension_const a x (lt_of_le_of_lt (Nat.zero_le k) hk)

/-- A function that is constant on the braids with permutation `s` is a Vassiliev invariant of
order `0` of these braids. -/
theorem isVassilievOn_of_const_on {s : Equiv.Perm (Fin n)} (k : ℕ) {v : BraidGroup n → A} (a : A)
    (h : ∀ b, BraidGroup.toPerm n b = s → v b = a) : IsVassilievOn s k v :=
  (isVassilievOn_congr h).2 (isVassilievOn_const s k a)

/-- The additive extension of an additive function is a derivation over the augmentation. -/
theorem linExt_mul_of_map_mul {e : BraidGroup n → A} (he : ∀ b c, e (b * c) = e b + e c)
    (y z : MonoidAlgebra ℤ (BraidGroup n)) :
    GroupAlgebra.linExt e (y * z) =
      GroupAlgebra.aug ℤ (BraidGroup n) y • GroupAlgebra.linExt e z +
        GroupAlgebra.aug ℤ (BraidGroup n) z • GroupAlgebra.linExt e y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y y' hy hy' => rw [add_mul, map_add, map_add, map_add, hy, hy', add_smul, smul_add]; abel
  | single c a =>
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add z z' hz hz' => rw [mul_add, map_add, map_add, map_add, hz, hz', add_smul, smul_add]; abel
    | single d b =>
      rw [MonoidAlgebra.single_mul_single, GroupAlgebra.linExt_single, GroupAlgebra.linExt_single,
        GroupAlgebra.linExt_single, GroupAlgebra.aug_single, GroupAlgebra.aug_single, he, smul_add,
        smul_smul, smul_smul, mul_comm b a, add_comm]

/-- The skein extension of an additive function on the braid group vanishes on every singular
braid with at least two double points. -/
theorem skeinExtension_of_map_mul {e : BraidGroup n → A} (he : ∀ b c, e (b * c) = e b + e c)
    (x : SingularBraidMonoid n) (hk : 1 < x.doublePoints) : skeinExtension e x = 0 := by
  rw [skeinExtension_eq_linExt]
  induction x using SingularBraidMonoid.induction_on with
  | one => simp at hk
  | braid c x ih =>
    rw [doublePoints_mul, doublePoints_ofBraid, zero_add] at hk
    rw [map_mul, linExt_mul_of_map_mul he, ih hk, smul_zero, zero_add,
      aug_desingularize x (by omega), zero_smul]
  | tau i x _ =>
    rw [doublePoints_mul, doublePoints_τ] at hk
    rw [map_mul, linExt_mul_of_map_mul he, aug_desingularize x (by omega), zero_smul, add_zero,
      desingularize_τ, map_sub, GroupAlgebra.aug_single, GroupAlgebra.aug_single, sub_self,
      zero_smul]

/-- An additive function on the braid group is a Vassiliev invariant of order at most `1` of
the braids with any given permutation. -/
theorem isVassilievOn_of_map_mul {e : BraidGroup n → A} (he : ∀ b c, e (b * c) = e b + e c)
    (s : Equiv.Perm (Fin n)) : IsVassilievOn s 1 e :=
  fun x _ hk => skeinExtension_of_map_mul he x hk

/-- The exponent sum is a Vassiliev invariant of order at most `1`. -/
theorem isVassilievOn_exponentSum (s : Equiv.Perm (Fin n)) :
    IsVassilievOn s 1 fun b : BraidGroup n => Multiplicative.toAdd (exponentSum n b) :=
  isVassilievOn_of_map_mul toAdd_exponentSum_mul s

/-- On at least two strands the exponent sum is not a Vassiliev invariant of order `0`, whatever
the permutation. -/
theorem not_isVassilievOn_zero_exponentSum (hn : 2 ≤ n) (s : Equiv.Perm (Fin n)) :
    ¬ IsVassilievOn s 0 fun b : BraidGroup n => Multiplicative.toAdd (exponentSum n b) := by
  intro h
  obtain ⟨b, hb⟩ := toPerm_surjective n ((BraidGroup.toPerm n (σ ⟨0, by omega⟩))⁻¹ * s)
  have h1 := h (τ ⟨0, by omega⟩ * ofBraid n b)
    (by rw [map_mul, toPerm_τ, toPerm_ofBraid, hb, mul_inv_cancel_left])
    (by rw [doublePoints_mul, doublePoints_τ, doublePoints_ofBraid]; omega)
  have h2 := skeinExtension_mul_τ_mul
    (fun b : BraidGroup n => Multiplicative.toAdd (exponentSum n b)) 1 (ofBraid n b) ⟨0, by omega⟩
  rw [one_mul, h1, one_mul, one_mul, ← map_mul, ← map_mul, skeinExtension_ofBraid,
    skeinExtension_ofBraid, toAdd_exponentSum_mul, toAdd_exponentSum_mul, toAdd_exponentSum_σ,
    toAdd_exponentSum_σ_inv] at h2
  omega

end Braid
