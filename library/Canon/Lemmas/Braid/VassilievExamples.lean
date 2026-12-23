import Canon.Lemmas.Braid.Vassiliev
import Canon.Lemmas.Braid.VassilievAugmentation

/-!
# Values and examples for Vassiliev invariants of braids

Further properties of the permutation, the number of double points and the desingularization of
singular braids, each of which is characterised by its values on the generators, and of the
extension of invariants by the Vassiliev skein relation, which is the only extension that
satisfies it.

For invariants of the braids with a given permutation: those of order `0` are the functions that
are constant on these braids (`Braid.isVassilievOn_zero_iff`); sums and additive images of
invariants of order at most `k` are of order at most `k`; the square of an additive function is
of order at most `2`, and the square of the exponent sum is not of order at most `1`; a
multiplicative function with values in a domain that tells a crossing from its inverse, such as
`2` to the power of the exponent sum, is not a Vassiliev invariant of any order.
-/

namespace Braid

namespace SingularBraidMonoid

open BraidGroup

variable {n : ℕ}

/-! ### The permutation -/

/-- The permutation of a singular braid is the permutation of the braid in which every double
point is replaced by an odd power of the crossing. -/
theorem toPerm_resolve_odd (m : ℤ) (x : SingularBraidMonoid n) :
    BraidGroup.toPerm n (resolve n (2 * m + 1) x) = toPerm n x := by
  have h : (BraidGroup.toPerm n).comp (resolve n (2 * m + 1)) = toPerm n := by
    refine hom_ext (MonoidHom.ext fun b => ?_) fun i => ?_
    · simp
    · rw [MonoidHom.comp_apply, resolve_τ, toPerm_τ, zpow_add, zpow_mul, zpow_one, map_mul,
        map_zpow, zpow_ofNat, toPerm_σ_sq, one_zpow, one_mul]
  exact DFunLike.congr_fun h x

/-- The permutation is the only homomorphism on singular braids that is the permutation on
braids and sends each `τ i` to the transposition of `σ i`. -/
theorem toPerm_unique (φ : SingularBraidMonoid n →* Equiv.Perm (Fin n))
    (h₁ : ∀ b, φ (ofBraid n b) = BraidGroup.toPerm n b)
    (h₂ : ∀ i, φ (τ i) = BraidGroup.toPerm n (σ i)) : φ = toPerm n :=
  hom_ext (MonoidHom.ext fun b => by simp [h₁]) fun i => by rw [h₂, toPerm_τ]

/-- Every permutation is the permutation of a singular braid. -/
theorem toPerm_surjective (n : ℕ) : Function.Surjective (toPerm n) := fun s => by
  obtain ⟨b, hb⟩ := BraidGroup.toPerm_surjective n s
  exact ⟨ofBraid n b, by rw [toPerm_ofBraid, hb]⟩

/-! ### Double points -/

/-- The product of a word in the elementary singular braids has as many double points as the
word has letters. -/
theorem doublePoints_prod_map_τ (l : List (Fin (n - 1))) :
    doublePoints (l.map τ).prod = l.length := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih, add_comm]

/-- The singular braids without double points are the braids. -/
theorem doublePoints_eq_zero_iff (x : SingularBraidMonoid n) :
    x.doublePoints = 0 ↔ ∃ b, x = ofBraid n b := by
  constructor
  · intro h
    induction x using induction_on with
    | one => exact ⟨1, (map_one _).symm⟩
    | braid c x ih =>
      rw [doublePoints_mul, doublePoints_ofBraid, zero_add] at h
      obtain ⟨b, rfl⟩ := ih h
      exact ⟨c * b, (map_mul _ _ _).symm⟩
    | tau i x _ =>
      rw [doublePoints_mul, doublePoints_τ] at h
      omega
  · rintro ⟨b, rfl⟩
    exact doublePoints_ofBraid b

/-- The number of double points is the only additive function on singular braids that vanishes
on braids and is `1` on each `τ i`. -/
theorem doublePoints_unique (φ : SingularBraidMonoid n →* Multiplicative ℕ)
    (h₁ : ∀ b, φ (ofBraid n b) = 1) (h₂ : ∀ i, φ (τ i) = Multiplicative.ofAdd 1)
    (x : SingularBraidMonoid n) : Multiplicative.toAdd (φ x) = x.doublePoints := by
  have h : φ = doublePointsHom n :=
    hom_ext (MonoidHom.ext fun b => by simp [h₁, doublePointsHom]) fun i => by
      simp [h₂, doublePointsHom]
  rw [h]
  rfl

/-- A singular braid with at least one double point is a product of singular braids with one
double point each, as many as it has double points. -/
theorem exists_prod_eq_of_doublePoints_ne_zero (x : SingularBraidMonoid n)
    (hx : x.doublePoints ≠ 0) :
    ∃ l : List (SingularBraidMonoid n), l.length = x.doublePoints ∧
      (∀ y ∈ l, doublePoints y = 1) ∧ l.prod = x := by
  induction x using induction_on with
  | one => simp at hx
  | braid c x ih =>
    rw [doublePoints_mul, doublePoints_ofBraid, zero_add] at hx ⊢
    obtain ⟨l, hl, hl1, rfl⟩ := ih hx
    cases l with
    | nil => exact absurd hl.symm hx
    | cons y l =>
      refine ⟨(ofBraid n c * y) :: l, by simpa using hl, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · rw [doublePoints_mul, doublePoints_ofBraid, zero_add]
          exact hl1 y List.mem_cons_self
        · exact hl1 z (List.mem_cons_of_mem _ hz)
      · rw [List.prod_cons, List.prod_cons, mul_assoc]
  | tau i x ih =>
    by_cases h0 : x.doublePoints = 0
    · obtain ⟨b, rfl⟩ := (doublePoints_eq_zero_iff x).1 h0
      refine ⟨[τ i * ofBraid n b], by simp, ?_, by simp⟩
      intro z hz
      rw [List.mem_singleton.1 hz]
      simp
    · obtain ⟨l, hl, hl1, rfl⟩ := ih h0
      refine ⟨τ i :: l, by simp [hl, add_comm], ?_, by simp⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact doublePoints_τ i
      · exact hl1 z hz

/-! ### Desingularization -/

section desingularize

variable (R : Type*) [CommRing R]

/-- The desingularization map is the only multiplicative map from singular braids to the group
ring that sends a braid to itself and each `τ i` to `σ i - (σ i)⁻¹`. -/
theorem desingularize_unique (ψ : SingularBraidMonoid n →* MonoidAlgebra R (BraidGroup n))
    (h₁ : ∀ b, ψ (ofBraid n b) = MonoidAlgebra.single b 1)
    (h₂ : ∀ i, ψ (τ i) = MonoidAlgebra.single (σ i) 1 - MonoidAlgebra.single (σ i)⁻¹ 1) :
    ψ = desingularize R n :=
  hom_ext (MonoidHom.ext fun b => by simp [h₁]) fun i => by rw [h₂, desingularize_τ]

/-- The desingularization of two double points is the alternating sum of the four braids in
which each of them is replaced by a positive or a negative crossing. -/
theorem desingularize_τ_mul_τ (i j : Fin (n - 1)) :
    desingularize R n (τ i * τ j) =
      MonoidAlgebra.single (σ i * σ j) 1 - MonoidAlgebra.single (σ i * (σ j)⁻¹) 1 -
        MonoidAlgebra.single ((σ i)⁻¹ * σ j) 1 + MonoidAlgebra.single ((σ i)⁻¹ * (σ j)⁻¹) 1 := by
  rw [map_mul, desingularize_τ, desingularize_τ, mul_sub, sub_mul, sub_mul,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one]
  abel

/-- The desingularization with coefficients in a ring `R` is the image of the integral one. -/
theorem mapRingHom_desingularize (x : SingularBraidMonoid n) :
    MonoidAlgebra.mapRingHom (BraidGroup n) (Int.castRingHom R) (desingularize ℤ n x) =
      desingularize R n x := by
  have h : ((MonoidAlgebra.mapRingHom (BraidGroup n) (Int.castRingHom R)) :
      MonoidAlgebra ℤ (BraidGroup n) →* MonoidAlgebra R (BraidGroup n)).comp (desingularize ℤ n) =
        desingularize R n := by
    refine desingularize_unique R _ (fun b => ?_) fun i => ?_
    · simp
    · simp [desingularize_τ]
  exact DFunLike.congr_fun h x

end desingularize

end SingularBraidMonoid

open SingularBraidMonoid BraidGroup

variable {n : ℕ} {A : Type*} [AddCommGroup A]

/-! ### The skein extension -/

/-- A singular braid with at least one double point has a double point that can be singled
out: it is a product `a * τ i * y`. -/
theorem SingularBraidMonoid.exists_eq_mul_τ_mul (x : SingularBraidMonoid n)
    (hx : x.doublePoints ≠ 0) :
    ∃ (a : SingularBraidMonoid n) (i : Fin (n - 1)) (y : SingularBraidMonoid n),
      a.doublePoints = 0 ∧ x = a * τ i * y := by
  induction x using SingularBraidMonoid.induction_on with
  | one => simp at hx
  | braid c x ih =>
    rw [doublePoints_mul, doublePoints_ofBraid, zero_add] at hx
    obtain ⟨a, i, y, ha, rfl⟩ := ih hx
    exact ⟨ofBraid n c * a, i, y, by simp [ha], by simp only [mul_assoc]⟩
  | tau i x _ => exact ⟨1, i, x, by simp, by rw [one_mul]⟩

/-- The skein extension is the only function on singular braids that restricts to the given
invariant on braids and satisfies the Vassiliev skein relation. -/
theorem skeinExtension_unique (v : BraidGroup n → A) (w : SingularBraidMonoid n → A)
    (h₁ : ∀ b, w (ofBraid n b) = v b)
    (h₂ : ∀ x y i, w (x * τ i * y) = w (x * ofBraid n (σ i) * y) - w (x * ofBraid n (σ i)⁻¹ * y))
    (x : SingularBraidMonoid n) : w x = skeinExtension v x := by
  have key : ∀ k : ℕ, ∀ x : SingularBraidMonoid n, x.doublePoints = k →
      w x = skeinExtension v x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      obtain ⟨b, rfl⟩ := (doublePoints_eq_zero_iff x).1 hx
      rw [h₁, skeinExtension_ofBraid]
    | succ k ih =>
      intro x hx
      obtain ⟨a, i, y, ha, rfl⟩ := exists_eq_mul_τ_mul x (by omega)
      have hy : y.doublePoints = k := by
        rw [doublePoints_mul, doublePoints_mul, doublePoints_τ, ha] at hx
        omega
      rw [h₂, skeinExtension_mul_τ_mul, ih _ (by simp [ha, hy]), ih _ (by simp [ha, hy])]
  exact key _ x rfl

/-! ### Invariants of order zero -/

/-- The pure braids that can be inserted anywhere in a braid with permutation `s` without
changing the value of an invariant of order `0` of the braids with permutation `s`. -/
def insertSubgroup {s : Equiv.Perm (Fin n)} {v : BraidGroup n → A} (_h : IsVassilievOn s 0 v) :
    Subgroup (BraidGroup n) where
  carrier := {p | BraidGroup.toPerm n p = 1 ∧
    ∀ a c, BraidGroup.toPerm n (a * c) = s → v (a * p * c) = v (a * c)}
  one_mem' := ⟨map_one _, fun a c _ => by rw [mul_one]⟩
  mul_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    refine ⟨by rw [map_mul, hp, hq, mul_one], fun a c hac => ?_⟩
    have h1 : BraidGroup.toPerm n (a * (q * c)) = s := by
      rw [← hac, map_mul, map_mul, map_mul, hq, one_mul]
    rw [← mul_assoc a p q, mul_assoc (a * p) q c, hp' a (q * c) h1, ← mul_assoc, hq' a c hac]
  inv_mem' := by
    rintro p ⟨hp, hp'⟩
    refine ⟨by rw [map_inv, hp, inv_one], fun a c hac => ?_⟩
    have h1 : BraidGroup.toPerm n (a * p⁻¹ * c) = s := by
      rw [← hac, map_mul, map_mul, map_mul, map_inv, hp, inv_one, mul_one]
    have h2 := hp' (a * p⁻¹) c h1
    rw [inv_mul_cancel_right] at h2
    exact h2.symm

/-- The subgroup of insertable pure braids is normal. -/
theorem insertSubgroup_normal {s : Equiv.Perm (Fin n)} {v : BraidGroup n → A}
    (h : IsVassilievOn s 0 v) : (insertSubgroup h).Normal := by
  refine ⟨fun p hp g => ?_⟩
  obtain ⟨hp, hp'⟩ := hp
  refine ⟨by rw [map_mul, map_mul, hp, mul_one, map_inv, mul_inv_cancel], fun a c hac => ?_⟩
  have h1 : BraidGroup.toPerm n (a * g * (g⁻¹ * c)) = s := by
    rw [← hac, mul_assoc, mul_inv_cancel_left]
  have h2 := hp' (a * g) (g⁻¹ * c) h1
  have e1 : a * (g * p * g⁻¹) * c = a * g * p * (g⁻¹ * c) := by group
  have e2 : a * g * (g⁻¹ * c) = a * c := by group
  rw [e1, h2, e2]

/-- The square of a generator can be inserted: this is the skein relation at one double
point. -/
theorem σ_sq_mem_insertSubgroup {s : Equiv.Perm (Fin n)} {v : BraidGroup n → A}
    (h : IsVassilievOn s 0 v) (i : Fin (n - 1)) : σ i ^ 2 ∈ insertSubgroup h := by
  refine ⟨toPerm_σ_sq i, fun a c hac => ?_⟩
  have hsq : BraidGroup.toPerm n (σ i) * BraidGroup.toPerm n (σ i) = 1 := by
    rw [← map_mul, ← pow_two, toPerm_σ_sq]
  have h1 := h (ofBraid n a * τ i * ofBraid n (σ i * c))
    (by
      rw [← hac, map_mul, map_mul, toPerm_ofBraid, toPerm_τ, toPerm_ofBraid, map_mul, map_mul,
        mul_assoc, ← mul_assoc (BraidGroup.toPerm n (σ i)), hsq, one_mul])
    (by simp)
  rw [skeinExtension_mul_τ_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    skeinExtension_ofBraid, skeinExtension_ofBraid, sub_eq_zero] at h1
  rw [pow_two, ← mul_assoc a, mul_assoc (a * σ i) (σ i) c, h1, mul_assoc a (σ i)⁻¹,
    inv_mul_cancel_left]

/-- An invariant of order `0` of the braids with permutation `s` takes the same value on any two
braids with permutation `s`. -/
theorem IsVassilievOn.eq_of_toPerm_eq {s : Equiv.Perm (Fin n)} {v : BraidGroup n → A}
    (h : IsVassilievOn s 0 v) {b c : BraidGroup n} (hb : BraidGroup.toPerm n b = s)
    (hc : BraidGroup.toPerm n c = s) : v b = v c := by
  have hn := insertSubgroup_normal h
  have hle : PureBraidGroup n ≤ insertSubgroup h := by
    rw [PureBraidGroup.eq_normalClosure]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    exact σ_sq_mem_insertSubgroup h i
  have hp : b⁻¹ * c ∈ PureBraidGroup n := by
    rw [PureBraidGroup.mem_iff, map_mul, map_inv, hb, hc, inv_mul_cancel]
  have h1 := (hle hp).2 b 1 (by rw [mul_one, hb])
  rw [mul_one, mul_one, mul_inv_cancel_left] at h1
  exact h1.symm

/-- The invariants of order `0` of the braids with permutation `s` are the functions that are
constant on these braids. -/
theorem isVassilievOn_zero_iff {s : Equiv.Perm (Fin n)} {v : BraidGroup n → A} :
    IsVassilievOn s 0 v ↔
      ∀ b c, BraidGroup.toPerm n b = s → BraidGroup.toPerm n c = s → v b = v c := by
  constructor
  · intro h b c hb hc
    exact h.eq_of_toPerm_eq hb hc
  · intro h
    obtain ⟨b, hb⟩ := BraidGroup.toPerm_surjective n s
    exact isVassilievOn_of_const_on 0 (v b) fun c hc => h c b hc hb

/-! ### Sums and images -/

/-- The skein extension commutes with additive maps of the values. -/
theorem skeinExtension_comp {B : Type*} [AddCommGroup B] (f : A →+ B) (v : BraidGroup n → A)
    (x : SingularBraidMonoid n) : skeinExtension (fun b => f (v b)) x = f (skeinExtension v x) := by
  unfold skeinExtension
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [map_zsmul]

/-- The skein extension is additive in the invariant. -/
theorem skeinExtension_add (v w : BraidGroup n → A) (x : SingularBraidMonoid n) :
    skeinExtension (fun b => v b + w b) x = skeinExtension v x + skeinExtension w x := by
  unfold skeinExtension
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [smul_add]

/-- The sum of two Vassiliev invariants of order at most `k` is one. -/
theorem IsVassilievOn.add {s : Equiv.Perm (Fin n)} {k : ℕ} {v w : BraidGroup n → A}
    (hv : IsVassilievOn s k v) (hw : IsVassilievOn s k w) :
    IsVassilievOn s k fun b => v b + w b := fun x hx hk => by
  rw [skeinExtension_add, hv x hx hk, hw x hx hk, add_zero]

/-- The image of a Vassiliev invariant of order at most `k` under an additive map is one. -/
theorem IsVassilievOn.comp {B : Type*} [AddCommGroup B] {s : Equiv.Perm (Fin n)} {k : ℕ}
    {v : BraidGroup n → A} (hv : IsVassilievOn s k v) (f : A →+ B) :
    IsVassilievOn s k fun b => f (v b) := fun x hx hk => by
  rw [skeinExtension_comp, hv x hx hk, map_zero]

/-! ### Multiplicative functions are not of finite type -/

section multiplicative

variable {K : Type*} [CommRing K]

/-- The skein extension of a multiplicative function with values in a commutative ring is
multiplicative: it is the composition of the desingularization with a homomorphism of rings. -/
theorem skeinExtension_of_monoidHom (χ : BraidGroup n →* K) (x : SingularBraidMonoid n) :
    skeinExtension χ x = MonoidAlgebra.lift ℤ K (BraidGroup n) χ (desingularize ℤ n x) := by
  rw [skeinExtension_eq_linExt]
  generalize desingularize ℤ n x = y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, hy, hz]
  | single c a => rw [GroupAlgebra.linExt_single, MonoidAlgebra.lift_single]

/-- The skein extension of a multiplicative function with values in a domain that tells each
crossing from its inverse does not vanish anywhere. -/
theorem skeinExtension_ne_zero_of_monoidHom [IsDomain K] (χ : BraidGroup n →* K)
    (hχ : ∀ i, χ (σ i) ≠ χ (σ i)⁻¹) (x : SingularBraidMonoid n) : skeinExtension χ x ≠ 0 := by
  rw [skeinExtension_of_monoidHom]
  induction x using SingularBraidMonoid.induction_on with
  | one => simp
  | braid c x ih =>
    rw [map_mul, map_mul, desingularize_ofBraid, MonoidAlgebra.lift_single, one_smul]
    refine mul_ne_zero (fun h0 => ?_) ih
    have h1 : χ c * χ c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  | tau i x ih =>
    rw [map_mul, map_mul, desingularize_τ, map_sub, MonoidAlgebra.lift_single,
      MonoidAlgebra.lift_single, one_smul, one_smul]
    exact mul_ne_zero (sub_ne_zero.2 (hχ i)) ih

/-- On at least two strands, a multiplicative function with values in a domain that tells each
crossing from its inverse is not a Vassiliev invariant of any order of the braids with any
permutation. -/
theorem not_isVassilievOn_of_monoidHom [IsDomain K] (hn : 2 ≤ n) (χ : BraidGroup n →* K)
    (hχ : ∀ i, χ (σ i) ≠ χ (σ i)⁻¹) (s : Equiv.Perm (Fin n)) (k : ℕ) :
    ¬ IsVassilievOn s k χ := by
  intro h
  obtain ⟨b, hb⟩ := BraidGroup.toPerm_surjective n
    ((SingularBraidMonoid.toPerm n (τ ⟨0, by omega⟩ ^ (k + 1)))⁻¹ * s)
  refine skeinExtension_ne_zero_of_monoidHom χ hχ _
    (h (τ ⟨0, by omega⟩ ^ (k + 1) * ofBraid n b) ?_ ?_)
  · rw [map_mul, toPerm_ofBraid, hb, mul_inv_cancel_left]
  · have h1 : ∀ m : ℕ, ((τ ⟨0, by omega⟩ : SingularBraidMonoid n) ^ m).doublePoints = m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, doublePoints_mul, ih, doublePoints_τ]
    rw [doublePoints_mul, h1, doublePoints_ofBraid]
    omega

end multiplicative

/-- The homomorphism from the braid group to the rationals that sends a braid with exponent
sum `e` to `2 ^ e`. -/
noncomputable def twoPowExponentSum (n : ℕ) : BraidGroup n →* ℚ where
  toFun b := (2 : ℚ) ^ Multiplicative.toAdd (exponentSum n b)
  map_one' := by simp
  map_mul' a b := by rw [toAdd_exponentSum_mul, zpow_add₀ two_ne_zero]

/-- On at least two strands, the function `2 ^ e`, where `e` is the exponent sum, is not a
Vassiliev invariant of any order. -/
theorem not_isVassilievOn_twoPowExponentSum (hn : 2 ≤ n) (s : Equiv.Perm (Fin n)) (k : ℕ) :
    ¬ IsVassilievOn s k fun b : BraidGroup n =>
      (2 : ℚ) ^ Multiplicative.toAdd (exponentSum n b) := by
  refine not_isVassilievOn_of_monoidHom hn (twoPowExponentSum n) (fun i => ?_) s k
  change (2 : ℚ) ^ Multiplicative.toAdd (exponentSum n (σ i)) =
    (2 : ℚ) ^ Multiplicative.toAdd (exponentSum n (σ i)⁻¹) → False
  rw [toAdd_exponentSum_σ, toAdd_exponentSum_σ_inv]
  norm_num

/-! ### The square of an additive function is of order two -/

section square

variable {R : Type*} [CommRing R]

/-- The additive extension of the square of an additive function satisfies a Leibniz rule of
the second order over the augmentation. -/
theorem linExt_sq_mul_of_map_mul {e : BraidGroup n → R} (he : ∀ b c, e (b * c) = e b + e c)
    (y z : MonoidAlgebra ℤ (BraidGroup n)) :
    GroupAlgebra.linExt (fun b => e b * e b) (y * z) =
      GroupAlgebra.aug ℤ (BraidGroup n) z • GroupAlgebra.linExt (fun b => e b * e b) y +
        2 * (GroupAlgebra.linExt e y * GroupAlgebra.linExt e z) +
          GroupAlgebra.aug ℤ (BraidGroup n) y • GroupAlgebra.linExt (fun b => e b * e b) z := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y y' hy hy' =>
    rw [add_mul, map_add, hy, hy', map_add, map_add, map_add]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  | single c a =>
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add z z' hz hz' =>
      rw [mul_add, map_add, hz, hz', map_add, map_add, map_add]
      simp only [zsmul_eq_mul]
      push_cast
      ring
    | single d b =>
      rw [MonoidAlgebra.single_mul_single, GroupAlgebra.linExt_single, GroupAlgebra.linExt_single,
        GroupAlgebra.linExt_single, GroupAlgebra.linExt_single, GroupAlgebra.linExt_single,
        GroupAlgebra.aug_single, GroupAlgebra.aug_single, he]
      simp only [zsmul_eq_mul]
      push_cast
      ring

/-- The skein extension of the square of an additive function vanishes on every singular braid
with at least three double points. -/
theorem skeinExtension_sq_of_map_mul {e : BraidGroup n → R} (he : ∀ b c, e (b * c) = e b + e c)
    (x : SingularBraidMonoid n) (hk : 2 < x.doublePoints) :
    skeinExtension (fun b => e b * e b) x = 0 := by
  rw [skeinExtension_eq_linExt]
  induction x using SingularBraidMonoid.induction_on with
  | one => simp at hk
  | braid c x ih =>
    rw [doublePoints_mul, doublePoints_ofBraid, zero_add] at hk
    have h1 : GroupAlgebra.linExt e (desingularize ℤ n x) = 0 :=
      skeinExtension_of_map_mul he x (by omega)
    rw [map_mul, linExt_sq_mul_of_map_mul he, ih hk, h1, aug_desingularize x (by omega)]
    simp
  | tau i x _ =>
    rw [doublePoints_mul, doublePoints_τ] at hk
    have h1 : GroupAlgebra.linExt e (desingularize ℤ n x) = 0 :=
      skeinExtension_of_map_mul he x (by omega)
    rw [map_mul, linExt_sq_mul_of_map_mul he, h1, aug_desingularize x (by omega),
      desingularize_τ, map_sub (GroupAlgebra.aug ℤ (BraidGroup n)), GroupAlgebra.aug_single,
      GroupAlgebra.aug_single]
    simp

/-- The square of an additive function on the braid group is a Vassiliev invariant of order at
most `2` of the braids with any given permutation. -/
theorem isVassilievOn_sq_of_map_mul {e : BraidGroup n → R} (he : ∀ b c, e (b * c) = e b + e c)
    (s : Equiv.Perm (Fin n)) : IsVassilievOn s 2 fun b => e b * e b :=
  fun x _ hk => skeinExtension_sq_of_map_mul he x hk

end square

/-- The square of the exponent sum is a Vassiliev invariant of order at most `2`. -/
theorem isVassilievOn_exponentSum_sq (s : Equiv.Perm (Fin n)) :
    IsVassilievOn s 2 fun b : BraidGroup n =>
      Multiplicative.toAdd (exponentSum n b) * Multiplicative.toAdd (exponentSum n b) :=
  isVassilievOn_sq_of_map_mul toAdd_exponentSum_mul s

/-- On at least two strands the square of the exponent sum is not a Vassiliev invariant of
order at most `1`, whatever the permutation. -/
theorem not_isVassilievOn_one_exponentSum_sq (hn : 2 ≤ n) (s : Equiv.Perm (Fin n)) :
    ¬ IsVassilievOn s 1 fun b : BraidGroup n =>
      Multiplicative.toAdd (exponentSum n b) * Multiplicative.toAdd (exponentSum n b) := by
  intro h
  obtain ⟨b, hb⟩ := BraidGroup.toPerm_surjective n s
  have hsq : BraidGroup.toPerm n (σ ⟨0, by omega⟩) * BraidGroup.toPerm n (σ ⟨0, by omega⟩) = 1 := by
    rw [← map_mul, ← pow_two, toPerm_σ_sq]
  have h1 := h (τ ⟨0, by omega⟩ * τ ⟨0, by omega⟩ * ofBraid n b)
    (by rw [map_mul, map_mul, toPerm_τ, toPerm_ofBraid, hsq, one_mul, hb])
    (by simp)
  have h2 := skeinExtension_mul_τ_mul
    (fun b : BraidGroup n =>
      Multiplicative.toAdd (exponentSum n b) * Multiplicative.toAdd (exponentSum n b))
    1 (τ ⟨0, by omega⟩ * ofBraid n b) ⟨0, by omega⟩
  rw [one_mul, one_mul, one_mul, ← mul_assoc, h1, ← mul_assoc, ← mul_assoc,
    skeinExtension_mul_τ_mul, skeinExtension_mul_τ_mul] at h2
  simp only [← map_mul, skeinExtension_ofBraid, toAdd_exponentSum_mul, toAdd_exponentSum_σ,
    toAdd_exponentSum_σ_inv] at h2
  have h3 : ∀ E : ℤ, (1 + 1 + E) * (1 + 1 + E) - (1 + -1 + E) * (1 + -1 + E) -
      ((-1 + 1 + E) * (-1 + 1 + E) - (-1 + -1 + E) * (-1 + -1 + E)) = 8 := fun E => by ring
  rw [h3] at h2
  omega

end Braid
