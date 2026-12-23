import Canon.Braid.Vassiliev
import Canon.Lemmas.Braid.VassilievExamples

/-!
# Tests for Vassiliev invariants of braids

* The permutation of a singular braid restricts to the permutation of braids, sends `τ i` to
  the transposition of `i` and `i + 1`, is determined by these values, does not depend on the
  sign with which double points are resolved, and is the permutation of every braid that
  occurs in the desingularization.
* The number of double points vanishes exactly on braids, is `1` on each `τ i`, is additive,
  and a singular braid with `k ≥ 1` double points is a product of `k` singular braids with one
  double point each.
* The desingularization map sends a braid to itself and `τ i` to `σ i - (σ i)⁻¹`, and is
  determined by these values; with any coefficients it is the image of the integral one; its
  coefficients add up to `1` on a braid and to `0` on a singular braid with a double point; the
  desingularizations of the singular pure braids with `d` double points span the `d`-th power
  of the augmentation ideal of the group ring of the pure braid group.
* The extension of an invariant to singular braids is the only one that satisfies the
  Vassiliev skein relation. Invariants of order `0` are the functions that are constant on the
  braids with the given permutation; the exponent sum is of order `1` and not `0`, its square of
  order `2` and not `1`, and `2` to the power of the exponent sum is of no finite order. The
  order is monotone, sums and additive images of invariants of order at most `k` are of order
  at most `k`, the invariants of the braids with the permutation of `b` correspond to those of
  pure braids by translation by `b`, and those of pure braids of order at most `k` are the
  functions whose additive extension kills the `(k + 1)`-st power of the augmentation ideal.
-/

namespace Braid.VassilievSanity

open BraidGroup SingularBraidMonoid

/-! ### The permutation of a singular braid -/

/-- On braids the permutation is the permutation of braids. -/
theorem toPerm_braid (n : ℕ) (b : BraidGroup n) :
    SingularBraidMonoid.toPerm n (ofBraid n b) = BraidGroup.toPerm n b :=
  toPerm_ofBraid b

/-- The double point `τ i` exchanges the points `i` and `i + 1`. -/
theorem toPerm_τ_eq_swap (n : ℕ) (i : Fin (n - 1)) :
    SingularBraidMonoid.toPerm n (τ i) = Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
  rw [toPerm_τ, toPerm_σ_eq_swap]

/-- On two strands the double point exchanges the two points. -/
theorem two_toPerm_τ : SingularBraidMonoid.toPerm 2 (τ 0) = Equiv.swap 0 1 := by
  rw [toPerm_τ, toPerm_σ_eq_swap]
  rfl

/-- The permutation of a double point is not the identity. -/
theorem toPerm_τ_ne_one (n : ℕ) (i : Fin (n - 1)) : SingularBraidMonoid.toPerm n (τ i) ≠ 1 := by
  rw [toPerm_τ]
  exact toPerm_σ_ne_one i

/-- Permutations multiply by composition: on three strands `τ 0 * τ 1` sends the last point to
the first. -/
theorem three_toPerm_τ_mul_τ : SingularBraidMonoid.toPerm 3 (τ 0 * τ 1) 2 = 0 := by
  rw [map_mul, toPerm_τ, toPerm_τ, Equiv.Perm.mul_apply, toPerm_σ_eq_swap, toPerm_σ_eq_swap]
  simp

/-- The permutation is determined by its values on braids and on the double points. -/
theorem toPerm_eq_of_values (n : ℕ) (φ : SingularBraidMonoid n →* Equiv.Perm (Fin n))
    (h₁ : ∀ b, φ (ofBraid n b) = BraidGroup.toPerm n b)
    (h₂ : ∀ i, φ (τ i) = BraidGroup.toPerm n (σ i)) : φ = SingularBraidMonoid.toPerm n :=
  toPerm_unique φ h₁ h₂

/-- The permutation does not depend on the sign with which the double points are resolved: it
is the permutation of the braid in which each `τ i` is replaced by `(σ i)⁻¹`. -/
theorem toPerm_resolve_neg (n : ℕ) (x : SingularBraidMonoid n) :
    BraidGroup.toPerm n (resolve n (-1) x) = SingularBraidMonoid.toPerm n x := by
  have h : (2 : ℤ) * (-1) + 1 = -1 := by norm_num
  rw [← h]
  exact toPerm_resolve_odd (-1) x

/-- Every braid that occurs in the desingularization of a singular braid has its
permutation. -/
theorem toPerm_of_mem_support (n : ℕ) (x : SingularBraidMonoid n) (g : BraidGroup n)
    (h : g ∈ (desingularize ℤ n x).coeff.support) :
    BraidGroup.toPerm n g = SingularBraidMonoid.toPerm n x :=
  toPerm_eq_of_mem_support_desingularize x h

/-- Every permutation is the permutation of a singular braid. -/
theorem toPerm_onto (n : ℕ) : Function.Surjective (SingularBraidMonoid.toPerm n) :=
  SingularBraidMonoid.toPerm_surjective n

/-! ### The number of double points -/

/-- A braid has no double points. -/
theorem doublePoints_braid (n : ℕ) (b : BraidGroup n) : (ofBraid n b).doublePoints = 0 :=
  doublePoints_ofBraid b

/-- An elementary singular braid has one double point. -/
theorem doublePoints_tau (n : ℕ) (i : Fin (n - 1)) :
    (τ i : SingularBraidMonoid n).doublePoints = 1 :=
  doublePoints_τ i

/-- On two strands the elementary singular braid has one double point. -/
theorem two_doublePoints_τ : (τ 0 : SingularBraidMonoid 2).doublePoints = 1 :=
  doublePoints_τ 0

/-- The numbers of double points add up under multiplication. -/
theorem doublePoints_mul_eq (n : ℕ) (x y : SingularBraidMonoid n) :
    (x * y).doublePoints = x.doublePoints + y.doublePoints :=
  doublePoints_mul x y

/-- A word in the elementary singular braids has as many double points as letters. -/
theorem doublePoints_word (n : ℕ) (l : List (Fin (n - 1))) :
    (l.map τ).prod.doublePoints = l.length :=
  doublePoints_prod_map_τ l

/-- A singular braid on three strands with three double points. -/
theorem three_doublePoints_example :
    (ofBraid 3 (σ 0) * τ 1 * τ 0 * ofBraid 3 (σ 1)⁻¹ * τ 1).doublePoints = 3 := by
  simp

/-- The singular braids without double points are the braids. -/
theorem doublePoints_eq_zero (n : ℕ) (x : SingularBraidMonoid n) :
    x.doublePoints = 0 ↔ ∃ b, x = ofBraid n b :=
  doublePoints_eq_zero_iff x

/-- The number of double points is determined by its values on braids and on the double
points, and by being additive. -/
theorem doublePoints_eq_of_values (n : ℕ) (φ : SingularBraidMonoid n →* Multiplicative ℕ)
    (h₁ : ∀ b, φ (ofBraid n b) = 1) (h₂ : ∀ i, φ (τ i) = Multiplicative.ofAdd 1)
    (x : SingularBraidMonoid n) : Multiplicative.toAdd (φ x) = x.doublePoints :=
  doublePoints_unique φ h₁ h₂ x

/-- A singular braid with `k ≥ 1` double points is a product of `k` singular braids with one
double point each. -/
theorem exists_prod_of_doublePoints (n : ℕ) (x : SingularBraidMonoid n)
    (hx : x.doublePoints ≠ 0) :
    ∃ l : List (SingularBraidMonoid n), l.length = x.doublePoints ∧
      (∀ y ∈ l, y.doublePoints = 1) ∧ l.prod = x :=
  exists_prod_eq_of_doublePoints_ne_zero x hx

/-! ### The desingularization map -/

/-- The desingularization map sends a braid to itself. -/
theorem desingularize_braid (n : ℕ) (b : BraidGroup n) :
    desingularize ℤ n (ofBraid n b) = MonoidAlgebra.single b 1 :=
  desingularize_ofBraid ℤ b

/-- The desingularization map sends `τ i` to `σ i - (σ i)⁻¹`. -/
theorem desingularize_tau (n : ℕ) (i : Fin (n - 1)) :
    desingularize ℤ n (τ i) = MonoidAlgebra.single (σ i) 1 - MonoidAlgebra.single (σ i)⁻¹ 1 :=
  desingularize_τ ℤ i

/-- On two strands the double point goes to the positive crossing minus the negative one. -/
theorem two_desingularize_τ :
    desingularize ℤ 2 (τ 0) =
      MonoidAlgebra.single (σ 0) 1 - MonoidAlgebra.single (σ 0 : BraidGroup 2)⁻¹ 1 :=
  desingularize_τ ℤ 0

/-- The desingularization map is the only multiplicative map to the integral group ring with
these values. -/
theorem desingularize_eq_of_values (n : ℕ)
    (ψ : SingularBraidMonoid n →* MonoidAlgebra ℤ (BraidGroup n))
    (h₁ : ∀ b, ψ (ofBraid n b) = MonoidAlgebra.single b 1)
    (h₂ : ∀ i, ψ (τ i) = MonoidAlgebra.single (σ i) 1 - MonoidAlgebra.single (σ i)⁻¹ 1) :
    ψ = desingularize ℤ n :=
  desingularize_unique ℤ ψ h₁ h₂

/-- With coefficients in any commutative ring the desingularization is the image of the
integral one. -/
theorem desingularize_of_int (R : Type) [CommRing R] (n : ℕ) (x : SingularBraidMonoid n) :
    MonoidAlgebra.mapRingHom (BraidGroup n) (Int.castRingHom R) (desingularize ℤ n x) =
      desingularize R n x :=
  mapRingHom_desingularize R x

/-- Two double points are resolved into the alternating sum of four braids. -/
theorem desingularize_two_double_points (n : ℕ) (i j : Fin (n - 1)) :
    desingularize ℤ n (τ i * τ j) =
      MonoidAlgebra.single (σ i * σ j) 1 - MonoidAlgebra.single (σ i * (σ j)⁻¹) 1 -
        MonoidAlgebra.single ((σ i)⁻¹ * σ j) 1 + MonoidAlgebra.single ((σ i)⁻¹ * (σ j)⁻¹) 1 :=
  desingularize_τ_mul_τ ℤ i j

/-- The coefficients of the desingularization of a singular braid with a double point add up
to zero. -/
theorem sum_coeff_desingularize (n : ℕ) (x : SingularBraidMonoid n) (h : 0 < x.doublePoints) :
    (desingularize ℤ n x).coeff.sum (fun _ c => c) = 0 := by
  have h1 := aug_desingularize (R := ℤ) x h
  rw [GroupAlgebra.aug, MonoidAlgebra.lift_apply] at h1
  simpa using h1

/-- The coefficients of the desingularization of a braid add up to `1`. -/
theorem sum_coeff_desingularize_braid (n : ℕ) (b : BraidGroup n) :
    (desingularize ℤ n (ofBraid n b)).coeff.sum (fun _ c => c) = 1 := by
  simp

/-- The desingularizations of the singular braids with trivial permutation and `d` double points
span the `d`-th power of the augmentation ideal of the integral group ring of the pure braid
group. -/
theorem span_desingularize_pure (n d : ℕ) :
    Submodule.span ℤ {x : MonoidAlgebra ℤ ↥(PureBraidGroup n) |
        ∃ s : SingularBraidMonoid n, SingularBraidMonoid.toPerm n s = 1 ∧ s.doublePoints = d ∧
          MonoidAlgebra.mapDomain Subtype.val x = desingularize ℤ n s} =
      GroupAlgebra.augPow ℤ ↥(PureBraidGroup n) d :=
  span_singular_eq_augPow ℤ n d

/-! ### The extension by the skein relation -/

/-- The extension of an invariant to singular braids, its combination with the coefficients of
the desingularization, is the invariant on braids. -/
theorem skeinExtension_braid (n : ℕ) (v : BraidGroup n → ℤ) (b : BraidGroup n) :
    Finsupp.linearCombination ℤ v (desingularize ℤ n (ofBraid n b)).coeff = v b :=
  skeinExtension_ofBraid v b

/-- The Vassiliev skein relation: the value of the extension at a double point is the value with
the positive crossing minus the value with the negative crossing. -/
theorem skein_relation (n : ℕ) (v : BraidGroup n → ℤ) (x y : SingularBraidMonoid n)
    (i : Fin (n - 1)) :
    Finsupp.linearCombination ℤ v (desingularize ℤ n (x * τ i * y)).coeff =
      Finsupp.linearCombination ℤ v (desingularize ℤ n (x * ofBraid n (σ i) * y)).coeff -
        Finsupp.linearCombination ℤ v (desingularize ℤ n (x * ofBraid n (σ i)⁻¹ * y)).coeff :=
  skeinExtension_mul_τ_mul v x y i

/-- The extension is the only function on singular braids that is the invariant on braids and
satisfies the skein relation. -/
theorem skeinExtension_eq_of_skein (n : ℕ) (v : BraidGroup n → ℤ) (w : SingularBraidMonoid n → ℤ)
    (h₁ : ∀ b, w (ofBraid n b) = v b)
    (h₂ : ∀ x y i, w (x * τ i * y) = w (x * ofBraid n (σ i) * y) - w (x * ofBraid n (σ i)⁻¹ * y))
    (x : SingularBraidMonoid n) :
    w x = Finsupp.linearCombination ℤ v (desingularize ℤ n x).coeff :=
  skeinExtension_unique v w h₁ h₂ x

/-- The exponent sum, extended to the double point on two strands, takes the value `2`. -/
theorem two_skeinExtension_exponentSum_τ :
    Finsupp.linearCombination ℤ (fun b : BraidGroup 2 => Multiplicative.toAdd (exponentSum 2 b))
      (desingularize ℤ 2 (τ 0)).coeff = 2 := by
  have h := skeinExtension_mul_τ_mul
    (fun b : BraidGroup 2 => Multiplicative.toAdd (exponentSum 2 b)) 1 1 0
  rw [one_mul, mul_one, one_mul, mul_one, one_mul, mul_one, skeinExtension_ofBraid,
    skeinExtension_ofBraid, toAdd_exponentSum_σ, toAdd_exponentSum_σ_inv] at h
  exact h.trans rfl

/-- An invariant is of order at most `k` on the braids with permutation `s` exactly when every
function on singular braids that agrees with it on braids and satisfies the Vassiliev skein
relation vanishes on the singular braids with permutation `s` and more than `k` double points. -/
theorem isVassilievOn_iff_forall_skein (n : ℕ) (s : Equiv.Perm (Fin n)) (k : ℕ)
    (v : BraidGroup n → ℤ) :
    IsVassilievOn s k v ↔ ∀ w : SingularBraidMonoid n → ℤ, (∀ b, w (ofBraid n b) = v b) →
      (∀ x y i, w (x * τ i * y) =
        w (x * ofBraid n (σ i) * y) - w (x * ofBraid n (σ i)⁻¹ * y)) →
      ∀ x, SingularBraidMonoid.toPerm n x = s → k < x.doublePoints → w x = 0 := by
  constructor
  · intro h w h₁ h₂ x hx hk
    rw [skeinExtension_unique v w h₁ h₂ x]
    exact h x hx hk
  · intro h x hx hk
    exact h (skeinExtension v) (skeinExtension_ofBraid v) (skeinExtension_mul_τ_mul v) x hx hk

/-! ### Vassiliev invariants -/

/-- A constant is a Vassiliev invariant of order `0` of pure braids on two strands. -/
theorem const_isVassilievOn_zero :
    IsVassilievOn (1 : Equiv.Perm (Fin 2)) 0 (fun _ : BraidGroup 2 => (1 : ℤ)) :=
  isVassilievOn_const 1 0 1

/-- A constant is a Vassiliev invariant of order at most `1` of pure braids on two strands. -/
theorem const_isVassilievOn_one :
    IsVassilievOn (1 : Equiv.Perm (Fin 2)) 1 (fun _ : BraidGroup 2 => (1 : ℤ)) :=
  isVassilievOn_const 1 1 1

/-- The invariants of order `0` are the functions that are constant on the braids with the
given permutation. -/
theorem isVassilievOn_zero_iff_const (n : ℕ) (s : Equiv.Perm (Fin n)) (v : BraidGroup n → ℤ) :
    IsVassilievOn s 0 v ↔
      ∀ b c, BraidGroup.toPerm n b = s → BraidGroup.toPerm n c = s → v b = v c :=
  isVassilievOn_zero_iff

/-- Only the values on the braids with the given permutation matter: a function that vanishes
on pure braids is of order `0` on them, whatever its other values. -/
theorem zero_on_pure_isVassilievOn_zero :
    IsVassilievOn (1 : Equiv.Perm (Fin 2)) 0 (fun b : BraidGroup 2 =>
      if BraidGroup.toPerm 2 b = 1 then (0 : ℤ) else Multiplicative.toAdd (exponentSum 2 b)) :=
  isVassilievOn_of_const_on 0 0 fun _ hb => if_pos hb

/-- Two functions that agree on the braids with permutation `s` are of the same order on
them. -/
theorem isVassilievOn_of_agree (n : ℕ) (s : Equiv.Perm (Fin n)) (k : ℕ) (v w : BraidGroup n → ℤ)
    (h : ∀ b, BraidGroup.toPerm n b = s → v b = w b) :
    IsVassilievOn s k v ↔ IsVassilievOn s k w :=
  isVassilievOn_congr h

/-- An invariant of order at most `k` is of order at most `l` for `l ≥ k`. -/
theorem isVassilievOn_mono (n : ℕ) (s : Equiv.Perm (Fin n)) (k l : ℕ) (v : BraidGroup n → ℤ)
    (h : IsVassilievOn s k v) (hkl : k ≤ l) : IsVassilievOn s l v :=
  h.mono hkl

/-- The exponent sum is a Vassiliev invariant of order at most `1`. -/
theorem exponentSum_isVassilievOn_one (n : ℕ) (s : Equiv.Perm (Fin n)) :
    IsVassilievOn s 1 fun b : BraidGroup n => Multiplicative.toAdd (exponentSum n b) :=
  isVassilievOn_exponentSum s

/-- The exponent sum is not a Vassiliev invariant of order `0`. -/
theorem exponentSum_not_isVassilievOn_zero (n : ℕ) (hn : 2 ≤ n) (s : Equiv.Perm (Fin n)) :
    ¬ IsVassilievOn s 0 fun b : BraidGroup n => Multiplicative.toAdd (exponentSum n b) :=
  not_isVassilievOn_zero_exponentSum hn s

/-- The square of the exponent sum is a Vassiliev invariant of order at most `2`. -/
theorem exponentSum_sq_isVassilievOn_two (n : ℕ) (s : Equiv.Perm (Fin n)) :
    IsVassilievOn s 2 fun b : BraidGroup n =>
      Multiplicative.toAdd (exponentSum n b) * Multiplicative.toAdd (exponentSum n b) :=
  isVassilievOn_exponentSum_sq s

/-- The square of the exponent sum is not a Vassiliev invariant of order at most `1`. -/
theorem exponentSum_sq_not_isVassilievOn_one (n : ℕ) (hn : 2 ≤ n) (s : Equiv.Perm (Fin n)) :
    ¬ IsVassilievOn s 1 fun b : BraidGroup n =>
      Multiplicative.toAdd (exponentSum n b) * Multiplicative.toAdd (exponentSum n b) :=
  not_isVassilievOn_one_exponentSum_sq hn s

/-- The function `2 ^ e`, where `e` is the exponent sum, is not a Vassiliev invariant of any
order. -/
theorem two_pow_exponentSum_not_isVassilievOn (n : ℕ) (hn : 2 ≤ n) (s : Equiv.Perm (Fin n))
    (k : ℕ) :
    ¬ IsVassilievOn s k fun b : BraidGroup n =>
      (2 : ℚ) ^ Multiplicative.toAdd (exponentSum n b) :=
  not_isVassilievOn_twoPowExponentSum hn s k

/-- The sum of two invariants of order at most `k` is of order at most `k`. -/
theorem isVassilievOn_add (n : ℕ) (s : Equiv.Perm (Fin n)) (k : ℕ) (v w : BraidGroup n → ℤ)
    (hv : IsVassilievOn s k v) (hw : IsVassilievOn s k w) :
    IsVassilievOn s k fun b => v b + w b :=
  hv.add hw

/-- The image of an invariant of order at most `k` under an additive map is of order at most
`k`. -/
theorem isVassilievOn_comp (n : ℕ) (s : Equiv.Perm (Fin n)) (k : ℕ) (v : BraidGroup n → ℤ)
    (f : ℤ →+ ℚ) (hv : IsVassilievOn s k v) : IsVassilievOn s k fun b => f (v b) :=
  hv.comp f

/-- The invariants of the braids with the permutation of `b` correspond to the invariants of
pure braids by translation by `b`, with the same order. -/
theorem isVassilievOn_translate (n : ℕ) (b : BraidGroup n) (k : ℕ) (v : BraidGroup n → ℤ) :
    IsVassilievOn (BraidGroup.toPerm n b) k v ↔ IsVassilievOn 1 k (fun p => v (b * p)) :=
  isVassilievOn_toPerm_iff b k v

/-- The invariants of pure braids of order at most `k` are the functions whose additive
extension vanishes on the `(k + 1)`-st power of the augmentation ideal of the integral group
ring of the pure braid group. -/
theorem isVassilievOn_one_iff_kills_augPow (n k : ℕ) (v : BraidGroup n → ℤ) :
    IsVassilievOn (1 : Equiv.Perm (Fin n)) k v ↔
      ∀ y ∈ GroupAlgebra.augPow ℤ ↥(PureBraidGroup n) (k + 1),
        Finsupp.linearCombination ℤ v
          (MonoidAlgebra.mapDomain Subtype.val y).coeff = 0 :=
  isVassilievOn_one_iff_augPow k v

end Braid.VassilievSanity
