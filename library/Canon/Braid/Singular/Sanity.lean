import Canon.Braid.Singular
import Canon.Lemmas.Braid.Vassiliev
import Canon.Lemmas.Braid.Generators

/-!
# Tests for the singular braid monoid

The defining relations hold and the presentation has the expected universal property. The braid
group embeds, the elementary singular braids are pairwise distinct, none of them is invertible
or a braid, and each generates a free monoid on one generator. With at most one strand there is
only the trivial singular braid, with two strands the monoid is commutative, and with three it is
not: neighbouring double points do not commute, a crossing does not commute with a neighbouring
double point, and the last relation, as we formalise it, fails in Lean when the same `τ i` is written on both sides, which looks like a misprint in one
printing of it. On two strands the exponent sum and the number of double points identify the
monoid with the product of the integers and the natural numbers. The desingularization map to
the integral group ring of the braid group exists and is unique.
-/

namespace Braid.SingularSanity

open BraidGroup SingularBraidMonoid

/-! ### The defining relations and the universal property -/

/-- Double points on disjoint pairs of strands commute. -/
theorem τ_far_comm (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    (τ i : SingularBraidMonoid n) * τ j = τ j * τ i :=
  τ_comm (by omega)

/-- On four strands the first and the third double point commute. -/
theorem four_τ_far_comm : (τ 0 : SingularBraidMonoid 4) * τ 2 = τ 2 * τ 0 :=
  τ_comm (by decide)

/-- A crossing and a double point on disjoint pairs of strands commute. -/
theorem σ_τ_far_comm (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    ofBraid n (σ i) * τ j = τ j * ofBraid n (σ i) :=
  ofBraid_σ_mul_τ (by omega)

/-- On four strands the third crossing commutes with the first double point. -/
theorem four_σ_τ_far_comm : ofBraid 4 (σ 2) * τ 0 = τ 0 * ofBraid 4 (σ 2) :=
  ofBraid_σ_mul_τ (by decide)

/-- A crossing commutes with the double point of the same two strands. -/
theorem σ_τ_self_comm (n : ℕ) (i : Fin (n - 1)) :
    ofBraid n (σ i) * τ i = τ i * ofBraid n (σ i) :=
  ofBraid_σ_mul_τ_self i

/-- For neighbours `i`, `j` the braid `σ i * σ j` moves the double point `τ i` to `τ j`. -/
theorem σ_σ_τ (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    ofBraid n (σ i * σ j) * τ i = τ j * ofBraid n (σ i * σ j) :=
  ofBraid_σ_mul_σ_mul_τ h

/-- On three strands: `σ_0 σ_1 τ_0 = τ_1 σ_0 σ_1`. -/
theorem three_σ_σ_τ : ofBraid 3 (σ 0 * σ 1) * τ 0 = τ 1 * ofBraid 3 (σ 0 * σ 1) :=
  ofBraid_σ_mul_σ_mul_τ (Or.inl (by decide))

/-- On three strands: `σ_1 σ_0 τ_1 = τ_0 σ_1 σ_0`. -/
theorem three_σ_σ_τ' : ofBraid 3 (σ 1 * σ 0) * τ 1 = τ 0 * ofBraid 3 (σ 1 * σ 0) :=
  ofBraid_σ_mul_σ_mul_τ (Or.inr (by decide))

/-- The universal property of the presentation: a homomorphism `f` on braids and elements `t i`
of a monoid that satisfy the four families of relations come from exactly one homomorphism on
singular braids. -/
theorem existsUnique_hom (n : ℕ) (M : Type) [Monoid M] (f : BraidGroup n →* M)
    (t : Fin (n - 1) → M)
    (h₁ : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → t i * t j = t j * t i)
    (h₂ : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val →
      f (σ i) * t j = t j * f (σ i))
    (h₃ : ∀ i : Fin (n - 1), f (σ i) * t i = t i * f (σ i))
    (h₄ : ∀ i j : Fin (n - 1), i.val + 1 = j.val ∨ j.val + 1 = i.val →
      f (σ i * σ j) * t i = t j * f (σ i * σ j)) :
    ∃! φ : SingularBraidMonoid n →* M, (∀ b, φ (ofBraid n b) = f b) ∧ ∀ i, φ (τ i) = t i := by
  have h := rel_of_explicit f t (fun i j hij => h₁ i j (by omega))
    (fun i j hij => h₂ i j (by omega)) h₃ h₄
  refine ⟨lift f t h, ⟨lift_ofBraid f t h, lift_τ f t h⟩, ?_⟩
  rintro φ ⟨hφ₁, hφ₂⟩
  refine hom_ext (MonoidHom.ext fun b => ?_) fun i => ?_
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hφ₁, lift_ofBraid]
  · rw [hφ₂, lift_τ]

/-! ### Braids and double points -/

/-- Distinct braids are distinct singular braids. -/
theorem ofBraid_inj (n : ℕ) (a b : BraidGroup n) (h : ofBraid n a = ofBraid n b) : a = b :=
  ofBraid_injective n h

/-- An elementary singular braid is not invertible: singular braids form a monoid and not a
group. -/
theorem τ_not_isUnit (n : ℕ) (i : Fin (n - 1)) : ¬ IsUnit (τ i : SingularBraidMonoid n) := by
  rintro ⟨u, hu⟩
  have h := congrArg doublePoints u.mul_inv
  rw [doublePoints_mul, hu, doublePoints_τ, doublePoints_one] at h
  omega

/-- An elementary singular braid is not a braid. -/
theorem τ_ne_ofBraid (n : ℕ) (i : Fin (n - 1)) (b : BraidGroup n) : τ i ≠ ofBraid n b := by
  intro h
  have h1 := congrArg doublePoints h
  rw [doublePoints_τ, doublePoints_ofBraid] at h1
  omega

/-- The powers of an elementary singular braid are pairwise distinct. -/
theorem τ_pow_injective (n : ℕ) (i : Fin (n - 1)) :
    Function.Injective fun k : ℕ => (τ i : SingularBraidMonoid n) ^ k := by
  intro k l h
  have h1 := congrArg (fun x => Multiplicative.toAdd (doublePointsHom n x)) h
  simp only [map_pow, toAdd_pow] at h1
  have h2 : Multiplicative.toAdd (doublePointsHom n (τ i)) = 1 := doublePoints_τ i
  rw [h2] at h1
  simpa using h1

/-- The elementary singular braids are pairwise distinct. -/
theorem τ_injective (n : ℕ) : Function.Injective (τ : Fin (n - 1) → SingularBraidMonoid n) := by
  intro i j h
  have h1 : BraidGroup.toPerm n (σ i) = BraidGroup.toPerm n (σ j) := by
    rw [← toPerm_τ, ← toPerm_τ, h]
  have h2 := toPerm_σ_apply_left i
  rw [h1] at h2
  by_contra hij
  by_cases h3 : i.val = j.val + 1
  · have h4 := toPerm_σ_apply_right j
    have h5 : (⟨i.val, by omega⟩ : Fin n) = ⟨j.val + 1, by omega⟩ := Fin.ext h3
    rw [h5, h4, Fin.ext_iff] at h2
    simp only at h2
    omega
  · have h4 := toPerm_σ_apply_of_ne j ⟨i.val, by omega⟩ (fun h => hij (Fin.ext h)) h3
    rw [h4, Fin.ext_iff] at h2
    simp only at h2
    omega

/-! ### Small cases -/

/-- With one strand there is only the trivial singular braid. -/
theorem subsingleton_one : Subsingleton (SingularBraidMonoid 1) := by
  have hb : Subsingleton (BraidGroup 1) := subsingleton_of_le_one le_rfl
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : SingularBraidMonoid 1, z = 1 := by
    intro z
    induction z using SingularBraidMonoid.induction_on with
    | one => rfl
    | braid b x ih => rw [ih, mul_one, Subsingleton.elim b 1, map_one]
    | tau i x ih => exact absurd i.isLt (by omega)
  rw [key x, key y]

/-- Two singular braids on two strands commute. -/
theorem two_comm (a b : SingularBraidMonoid 2) : a * b = b * a := by
  have h0 : ∀ i : Fin (2 - 1), i = 0 := fun i => Fin.ext (by have := i.isLt; omega)
  have hσ : ∀ c : BraidGroup 2, Commute (ofBraid 2 c) (τ (0 : Fin (2 - 1))) := by
    intro c
    have hc : c ∈ Subgroup.closure (Set.range (σ : Fin (2 - 1) → BraidGroup 2)) := by
      rw [closure_range_σ]
      trivial
    induction hc using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [h0 i]
      exact ofBraid_σ_mul_τ_self 0
    | one => rw [map_one]; exact Commute.one_left _
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul_left hy
    | inv x _ hx =>
      have h1 : ofBraid 2 x⁻¹ * ofBraid 2 x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      have h2 : ofBraid 2 x * ofBraid 2 x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      change ofBraid 2 x⁻¹ * τ 0 = τ 0 * ofBraid 2 x⁻¹
      calc ofBraid 2 x⁻¹ * τ 0
          = ofBraid 2 x⁻¹ * (τ 0 * ofBraid 2 x) * ofBraid 2 x⁻¹ := by
            rw [mul_assoc, mul_assoc, h2, mul_one]
        _ = τ 0 * ofBraid 2 x⁻¹ := by rw [← hx.eq, ← mul_assoc, h1, one_mul]
  have hbb : ∀ c d : BraidGroup 2, Commute (ofBraid 2 c) (ofBraid 2 d) := by
    intro c d
    have hcd : c * d = d * c := twoEquivInt.injective (by rw [map_mul, map_mul, mul_comm])
    change ofBraid 2 c * ofBraid 2 d = ofBraid 2 d * ofBraid 2 c
    rw [← map_mul, hcd, map_mul]
  have key : ∀ x : SingularBraidMonoid 2,
      (∀ c, Commute x (ofBraid 2 c)) ∧ Commute x (τ (0 : Fin (2 - 1))) := by
    intro x
    induction x using SingularBraidMonoid.induction_on with
    | one => exact ⟨fun c => Commute.one_left _, Commute.one_left _⟩
    | braid c x ih => exact ⟨fun d => (hbb c d).mul_left (ih.1 d), (hσ c).mul_left ih.2⟩
    | tau i x ih =>
      rw [h0 i]
      exact ⟨fun d => (hσ d).symm.mul_left (ih.1 d), (Commute.refl _).mul_left ih.2⟩
  induction b using SingularBraidMonoid.induction_on with
  | one => rw [mul_one, one_mul]
  | braid c y ih => rw [← mul_assoc, (key a).1 c, mul_assoc, ih, mul_assoc]
  | tau i y ih => rw [h0 i, ← mul_assoc, (key a).2, mul_assoc, ih, mul_assoc]

/-- On three strands the two double points do not commute. -/
theorem three_τ_not_comm : (τ 0 : SingularBraidMonoid 3) * τ 1 ≠ τ 1 * τ 0 := by
  intro h
  have h1 := congrArg (fun x => (SingularBraidMonoid.toPerm 3 x 0).val) h
  simp only [map_mul, toPerm_τ, Equiv.Perm.mul_apply, toPerm_σ_eq_swap, Equiv.swap_apply_def,
    Fin.ext_iff] at h1
  simp at h1

/-- On three strands the second crossing does not commute with the first double point. -/
theorem three_σ_τ_not_comm : ofBraid 3 (σ 1) * τ 0 ≠ τ 0 * ofBraid 3 (σ 1) := by
  intro h
  have h1 := congrArg (fun x => (SingularBraidMonoid.toPerm 3 x 0).val) h
  simp only [map_mul, toPerm_τ, toPerm_ofBraid, Equiv.Perm.mul_apply, toPerm_σ_eq_swap,
    Equiv.swap_apply_def, Fin.ext_iff] at h1
  simp at h1

/-- On three strands the first crossing does not commute with the second double point. -/
theorem three_σ_τ_not_comm' : ofBraid 3 (σ 0) * τ 1 ≠ τ 1 * ofBraid 3 (σ 0) := by
  intro h
  have h1 := congrArg (fun x => (SingularBraidMonoid.toPerm 3 x 0).val) h
  simp only [map_mul, toPerm_τ, toPerm_ofBraid, Equiv.Perm.mul_apply, toPerm_σ_eq_swap,
    Equiv.swap_apply_def, Fin.ext_iff] at h1
  simp at h1

/-- The last relation does not hold with the same double point on both sides:
`σ_0 σ_1 τ_0 ≠ τ_0 σ_0 σ_1` on three strands. -/
theorem three_σ_σ_τ_same_ne : ofBraid 3 (σ 0 * σ 1) * τ 0 ≠ τ 0 * ofBraid 3 (σ 0 * σ 1) := by
  intro h
  have h1 := congrArg (fun x => (SingularBraidMonoid.toPerm 3 x 0).val) h
  simp only [map_mul, toPerm_τ, toPerm_ofBraid, Equiv.Perm.mul_apply, toPerm_σ_eq_swap,
    Equiv.swap_apply_def, Fin.ext_iff] at h1
  simp at h1

/-! ### Two strands: the product of the integers and the natural numbers -/

/-- The exponent sum and the number of double points together: the homomorphism from singular
braids to `ℤ × ℕ`, written multiplicatively, that sends each crossing to `(1, 0)` and each
double point to `(0, 1)`. -/
def expDouble (n : ℕ) : SingularBraidMonoid n →* Multiplicative ℤ × Multiplicative ℕ :=
  SingularBraidMonoid.lift ((exponentSum n).prod 1) (fun _ => (1, Multiplicative.ofAdd 1))
    (rel_of_explicit _ _ (fun _ _ _ => mul_comm _ _) (fun _ _ _ => mul_comm _ _)
      (fun _ => mul_comm _ _) (fun _ _ _ => mul_comm _ _))

/-- The value of `expDouble` on a crossing. -/
theorem expDouble_σ (n : ℕ) (i : Fin (n - 1)) :
    expDouble n (ofBraid n (σ i)) = (Multiplicative.ofAdd 1, 1) := by
  simp [expDouble]

/-- The value of `expDouble` on a double point. -/
theorem expDouble_τ (n : ℕ) (i : Fin (n - 1)) :
    expDouble n (τ i) = (1, Multiplicative.ofAdd 1) := by
  simp [expDouble]

/-- Every singular braid on two strands is a power of the crossing times a power of the double
point. -/
theorem two_normal_form (x : SingularBraidMonoid 2) :
    ∃ (a : ℤ) (k : ℕ), x = ofBraid 2 (σ 0 ^ a) * τ 0 ^ k := by
  have h0 : ∀ i : Fin (2 - 1), i = 0 := fun i => Fin.ext (by have := i.isLt; omega)
  induction x using SingularBraidMonoid.induction_on with
  | one => exact ⟨0, 0, by simp⟩
  | braid c x ih =>
    obtain ⟨a, k, rfl⟩ := ih
    have hc : c = σ 0 ^ Multiplicative.toAdd (exponentSum 2 c) :=
      (twoEquivInt.symm_apply_apply c).symm
    refine ⟨Multiplicative.toAdd (exponentSum 2 c) + a, k, ?_⟩
    rw [← mul_assoc, ← map_mul, zpow_add, ← hc]
  | tau i x ih =>
    obtain ⟨a, k, rfl⟩ := ih
    refine ⟨a, k + 1, ?_⟩
    rw [h0 i, two_comm (τ 0), mul_assoc, ← pow_succ]

/-- The singular braid monoid on two strands is the product of the integers and the natural
numbers: a singular braid is determined by its exponent sum and its number of double points,
and all pairs occur. -/
noncomputable def twoStrands : SingularBraidMonoid 2 ≃* Multiplicative ℤ × Multiplicative ℕ :=
  MulEquiv.ofBijective (expDouble 2) (by
    have key : ∀ (a : ℤ) (k : ℕ), expDouble 2 (ofBraid 2 (σ 0 ^ a) * τ 0 ^ k) =
        (Multiplicative.ofAdd a, Multiplicative.ofAdd k) := by
      intro a k
      rw [map_mul, map_pow, expDouble_τ]
      simp [expDouble, ← ofAdd_zsmul, ← ofAdd_nsmul]
    constructor
    · intro x y h
      obtain ⟨a, k, rfl⟩ := two_normal_form x
      obtain ⟨b, l, rfl⟩ := two_normal_form y
      rw [key, key, Prod.mk.injEq] at h
      rw [Multiplicative.ofAdd.injective h.1, Multiplicative.ofAdd.injective h.2]
    · rintro ⟨a, k⟩
      exact ⟨ofBraid 2 (σ 0 ^ Multiplicative.toAdd a) * τ 0 ^ Multiplicative.toAdd k, key _ _⟩)

/-- The isomorphism sends the crossing to `(1, 0)`. -/
theorem twoStrands_σ : twoStrands (ofBraid 2 (σ 0)) = (Multiplicative.ofAdd 1, 1) :=
  expDouble_σ 2 0

/-- The isomorphism sends the double point to `(0, 1)`. -/
theorem twoStrands_τ : twoStrands (τ 0) = (1, Multiplicative.ofAdd 1) :=
  expDouble_τ 2 0

/-! ### The desingularization map -/

/-- There is exactly one homomorphism from singular braids to the integral group ring of the
braid group that sends a braid to itself and each double point `τ i` to `σ i - (σ i)⁻¹`. -/
theorem existsUnique_desingularization (n : ℕ) :
    ∃! ψ : SingularBraidMonoid n →* MonoidAlgebra ℤ (BraidGroup n),
      (∀ b, ψ (ofBraid n b) = MonoidAlgebra.single b 1) ∧
        ∀ i, ψ (τ i) = MonoidAlgebra.single (σ i) 1 - MonoidAlgebra.single (σ i)⁻¹ 1 := by
  refine ⟨desingularize ℤ n, ⟨desingularize_ofBraid ℤ, desingularize_τ ℤ⟩, ?_⟩
  rintro ψ ⟨h₁, h₂⟩
  refine hom_ext (MonoidHom.ext fun b => ?_) fun i => ?_
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h₁, desingularize_ofBraid]
  · rw [h₂, desingularize_τ]

end Braid.SingularSanity
