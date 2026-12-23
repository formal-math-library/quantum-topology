/-
Cherednik's presentation of the double affine Hecke algebra of type A.
-/
import Canon.Lemmas.DAHA.TypeA.Evaluation

/-!
# Cherednik's relations for the root system `A_n`

Cherednik defines the double affine Hecke algebra of a root system by generators `T_i` for the
simple affine roots, `X_b` for the weights `b` and the group `Π`.  This file writes his relations
out for the root system `A_n` and shows that `DAHA.TypeA.WeightAlgebra`, which has the fewer
generators `T_1, …, T_n`, `X_1` and `π`, is the algebra with these generators and relations.

## Main results

* `DAHA.TypeA.CherednikRelations`: his relations for `A_n`.
* `DAHA.TypeA.weightRelation_iff_cherednikRelations`: an algebra map from the algebra with
  `e^N = q` respects the relations of the weight lattice exactly if its values satisfy his.
* `DAHA.TypeA.weightAlgebra_cherednikRelations`: the algebra on the weight lattice has such
  generators, and it is universal with this property.
-/

noncomputable section

namespace DAHA.TypeA

universe w

variable {K : Type*} [Field K] {n : ℕ} {u v : Kˣ}

/-- **Cherednik's relations** of the double affine Hecke algebra, for the root system `A_n` with
`N = n + 1`, `u = q^(1/(2N))` and `v = t^(1/2)`.

The weight lattice `P` is the quotient of `ℤ^N` by `(1, …, 1)`, so the `X_b`, `b ∈ P`, are a
homomorphism `X` on `ℤ^N` that sends `(1, …, 1)` to `1`.  The coordinates and the simple affine
roots are numbered by the integers modulo `N`: the root `α_i` is `ε_(i-1) - ε_i`, and
`α_0 = [ε_(N-1) - ε_0, 1]`, so that `(b, α_i^∨) = b (i - 1) - b i` for every `i`.  The group `Π` is
cyclic of order `N`; its generator `π = π_1` moves `α_i` to `α_(i+1)` and the weight `b` to
`[b', -(b', ω_1)]`, where `b' j = b (j - 1)`.  Finally `X_[b, j] = q^j X_b`.

See more: cherednik-jones-polynomials-torus p.6
See more: cherednik-jones-polynomials-torus p.7 -/
structure CherednikRelations (u v : Kˣ) {B : Type*} [Ring B] [_root_.Algebra K B]
    (T : Fin (n + 1) → Bˣ) (X : Multiplicative (Fin (n + 1) → ℤ) →* Bˣ) (π : Bˣ) : Prop where
  /-- The `X_b` depend on the class of `b` in the weight lattice only. -/
  X_one : X (.ofAdd fun _ => 1) = 1
  /-- The group `Π` has order `N`. -/
  pi_pow : π ^ (n + 1) = 1
  /-- Relation (o). -/
  quadratic (i : Fin (n + 1)) :
    ((T i : B) - algebraMap K B v) * ((T i : B) + algebraMap K B ↑v⁻¹) = 0
  /-- Relation (i) for neighbours in the affine Dynkin diagram, which is a cycle if `n ≥ 2`. -/
  braid (i : Fin (n + 1)) : 2 ≤ n → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1)
  /-- Relation (i) for the others. -/
  far (i j : Fin (n + 1)) : j ≠ i + 1 → i ≠ j + 1 → T i * T j = T j * T i
  /-- Relation (ii). -/
  pi_T (i : Fin (n + 1)) : π * T i * π⁻¹ = T (i + 1)
  /-- Relation (iii). -/
  T_X (i : Fin (n + 1)) (b : Fin (n + 1) → ℤ) : b (i - 1) - b i = 1 →
    T i * X (.ofAdd b) = X (.ofAdd b) *
      (scalar B (if i = 0 then u ^ (2 * (n + 1)) else 1) *
        X (.ofAdd (Pi.single (i - 1) 1 - Pi.single i 1)))⁻¹ * (T i)⁻¹
  /-- Relation (iv). -/
  T_X_comm (i : Fin (n + 1)) (b : Fin (n + 1) → ℤ) : b (i - 1) - b i = 0 →
    T i * X (.ofAdd b) = X (.ofAdd b) * T i
  /-- Relation (v). -/
  pi_X (b : Fin (n + 1) → ℤ) : π * X (.ofAdd b) * π⁻¹ =
    scalar B (u ^ (2 * (∑ j, b j - (n + 1) * b (Fin.last n)))) * X (.ofAdd fun j => b (j - 1))

/-- A subgroup of `ℤ^N` with the coordinate vectors is everything. -/
theorem mem_of_single (S : AddSubgroup (Fin (n + 1) → ℤ)) (h : ∀ k, Pi.single k 1 ∈ S)
    (b : Fin (n + 1) → ℤ) : b ∈ S := by
  rw [← Finset.univ_sum_single b]
  refine S.sum_mem fun k _ => ?_
  have := S.zsmul_mem (h k) (b k)
  rwa [← Pi.single_smul, smul_eq_mul, mul_one] at this

open Fin.NatCast Fin.CommRing in
/-- A property that is inherited by the next index, cyclically, and holds once holds always. -/
theorem forall_of_next {P : Fin (n + 1) → Prop} {a : Fin (n + 1)} (ha : P a)
    (h : ∀ i, P i → P (i + 1)) (i : Fin (n + 1)) : P i := by
  have key : ∀ k : ℕ, P (a + k) := fun k => by
    induction k with
    | zero => simpa using ha
    | succ k ih => simpa [add_assoc] using h _ ih
  simpa using key (i - a).val

/-- The coordinate vectors are moved to the next ones. -/
theorem single_sub_one (k : Fin (n + 1)) :
    (fun j => (Pi.single k 1 : Fin (n + 1) → ℤ) (j - 1)) = Pi.single (k + 1) 1 := by
  funext j
  simp only [Pi.single_apply, sub_eq_iff_eq_add]

/-- The scalar of the last coordinate vector. -/
theorem last_scalar (n : ℕ) (u : Kˣ) :
    u ^ (2 * (1 - (n + 1) * 1) : ℤ) = u ^ 2 * (u ^ (2 * (n + 1)))⁻¹ := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
  congr 1
  push_cast
  ring

/-- The index before `k + 1`. -/
theorem succ_sub_one {k : ℕ} (hk : k + 1 < n + 1) :
    (⟨k + 1, hk⟩ : Fin (n + 1)) - 1 = ⟨k, by omega⟩ := by
  have h : (⟨k, by omega⟩ : Fin (n + 1)) < Fin.last n := by simp [Fin.lt_def]; omega
  exact sub_eq_iff_eq_add.2 (Fin.ext (Fin.val_add_one_of_lt h).symm)

/-- The product `X_1 ⋯ X_N` is the value at `(1, …, 1)`. -/
theorem liftProd_eq {G : Type*} [Group G] {t : ℕ → G} {x : G}
    {X : Multiplicative (Fin (n + 1) → ℤ) →* G}
    (hX : ∀ k : Fin (n + 1), X (.ofAdd (Pi.single k 1)) = Words.lift t x k) :
    Words.liftProd t x (n + 1) = X (.ofAdd fun _ => 1) := by
  have key : ∀ k ≤ n + 1, Words.liftProd t x k =
      X (.ofAdd fun j : Fin (n + 1) => if (j : ℕ) < k then 1 else 0) := fun k hk => by
    induction k with
    | zero =>
      simp only [Words.liftProd, Nat.not_lt_zero, if_false]
      exact (map_one X).symm
    | succ k ih =>
      rw [Words.liftProd, ih (by omega), ← hX ⟨k, hk⟩, ← map_mul, ← ofAdd_add]
      congr 2
      funext j
      simp only [Pi.add_apply, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> omega
  rw [key _ le_rfl]
  exact congrArg (fun b => X (.ofAdd b)) (funext fun j => if_pos j.2)

namespace CherednikRelations

variable {B : Type*} [Ring B] [_root_.Algebra K B] {T : Fin (n + 1) → Bˣ}
  {X : Multiplicative (Fin (n + 1) → ℤ) →* Bˣ} {π : Bˣ} (R : CherednikRelations u v T X π)

/-- The letters `T_1, …, T_n` of the words. -/
def letter (T : Fin (n + 1) → Bˣ) (k : ℕ) : Bˣ := if h : k < n then T ⟨k + 1, by omega⟩ else 1

include R in
/-- `X_(i+1) = T_i X_i T_i`. -/
theorem lift_letter {k : ℕ} (hk : k ≤ n) :
    Words.lift (letter T) (X (.ofAdd (Pi.single 0 1))) k =
      X (.ofAdd (Pi.single ⟨k, by omega⟩ 1)) := by
  induction k with
  | zero => exact Words.lift_zero _ _
  | succ k ih =>
    have h0 : (⟨k + 1, by omega⟩ : Fin (n + 1)) ≠ 0 := by simp [Fin.ext_iff]
    have h1 := succ_sub_one (show k + 1 < n + 1 by omega)
    have h := R.T_X ⟨k + 1, by omega⟩ (Pi.single ⟨k, by omega⟩ 1) (by simp [h1])
    rw [Words.lift_succ, ih (by omega), letter, dif_pos (by omega), h, if_neg h0, h1]
    rw [show scalar B (1 : Kˣ) = 1 from map_one _, one_mul, inv_mul_cancel_right, ← map_inv,
      ← map_mul]
    congr 1
    rw [← ofAdd_neg, ← ofAdd_add]
    congr 1
    abel

include R in
/-- The relation `T_i X_b = X_b T_i` for the letters. -/
theorem commute_letter {k : ℕ} (hk : k < n) {b : Fin (n + 1) → ℤ}
    (hb : b ⟨k, by omega⟩ = b ⟨k + 1, by omega⟩) : Commute (X (.ofAdd b)) (letter T k) := by
  rw [letter, dif_pos hk]
  exact (R.T_X_comm ⟨k + 1, by omega⟩ b (by rw [succ_sub_one, hb, sub_self])).symm

include R in
/-- The generators `T_i`, `X_1` and `π` satisfy the relations of the words. -/
theorem rels (hn : 0 < n) : Words.Rels n (letter T) (X (.ofAdd (Pi.single 0 1))) π
    (scalar B (u ^ 2)) (scalar B (u ^ 2 * (u ^ (2 * (n + 1)))⁻¹)) := by
  have hT : ∀ k (h : k < n), letter T k = T ⟨k + 1, by omega⟩ := fun k h => dif_pos h
  have hs : ∀ k (h : k + 1 < n + 1), (⟨k, by omega⟩ : Fin (n + 1)) + 1 = ⟨k + 1, h⟩ := fun k h =>
    Fin.ext (Fin.val_add_one_of_lt (by simp [Fin.lt_def]; omega))
  have hp : ∀ i, π * T i = T (i + 1) * π := fun i => by rw [← R.pi_T i, inv_mul_cancel_right]
  have hlast : Fin.last n + 1 = 0 := Fin.last_add_one n
  have hx : ∀ b, π * X (.ofAdd b) = scalar B (u ^ (2 * (∑ j, b j - (n + 1) * b (Fin.last n)))) *
      X (.ofAdd fun j => b (j - 1)) * π := fun b => by rw [← R.pi_X b, inv_mul_cancel_right]
  refine Words.Rels.mk
    (e_central := scalar_central _)
    (z_central := scalar_central _)
    (braid := fun i h => ?_)
    (far := fun i j h hj => ?_)
    (x_far := fun j h hj => ?_)
    (x_braid := fun h => ?_)
    (p_shift := fun i h => ?_)
    (p_sq := fun m h => ?_)
    (p_x := fun h => ?_)
    (p_last := ?_)
  · have := R.braid ⟨i + 1, by omega⟩ (by omega)
    rwa [hs (i + 1) (by omega), ← hT i (by omega), ← hT (i + 1) h] at this
  · rw [hT i (by omega), hT j hj]
    refine R.far _ _ ?_ ?_
    · rw [hs (i + 1) (by omega)]
      simp [Fin.ext_iff]
      omega
    · rcases Nat.lt_or_ge (j + 2) (n + 1) with h' | h'
      · rw [hs (j + 1) h']
        simp [Fin.ext_iff]
        omega
      · have hj : (⟨j + 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
        rw [hj, hlast]
        simp [Fin.ext_iff]
  · refine R.commute_letter hj ?_
    rw [Pi.single_eq_of_ne, Pi.single_eq_of_ne] <;> simp [Fin.ext_iff]
    omega
  · have := R.lift_letter (k := 1) (by omega)
    rw [Words.lift_succ, Words.lift_zero] at this
    rw [this]
    exact (Commute.all _ _).map X
  · rw [hT i (by omega), hT (i + 1) h, hp, hs (i + 1) (by omega)]
  · subst h
    rw [hT m (by omega), hT 0 (by omega), mul_assoc, hp, ← mul_assoc,
      show (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from rfl, hlast, hp, mul_assoc,
      zero_add]
    rfl
  · have := R.lift_letter (k := 1) (by omega)
    rw [Words.lift_succ, Words.lift_zero] at this
    rw [this, hx, single_sub_one, show (0 : Fin (n + 1)) + 1 = ⟨1, by omega⟩ from hs 0 (by omega),
      Finset.sum_pi_single', Pi.single_eq_of_ne (by simp [Fin.ext_iff]; omega)]
    simp
  · rw [R.lift_letter le_rfl, hx, show (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n from rfl,
      single_sub_one, hlast, Finset.sum_pi_single', Pi.single_eq_same]
    rw [if_pos (Finset.mem_univ _), last_scalar]

include R in
/-- The algebra map from the algebra on the weight lattice with the given values. -/
theorem exists_hom (hn : 0 < n) : ∃ f : WeightAlgebra n u v →ₐ[K] B,
    (∀ i, f (toWeight n u v (tUnit i : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ)) =
      letter T i) ∧
    f (toWeight n u v (xUnit : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ)) =
      X (.ofAdd (Pi.single 0 1)) ∧
    f (toWeight n u v (piUnit : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ)) = π := by
  have h1 : ∀ i, n ≤ i → letter T i = 1 := fun i h => dif_neg (by omega)
  have h2 : ∀ i < n, ((letter T i : B) - algebraMap K B (v : K)) *
      ((letter T i : B) + algebraMap K B (↑v⁻¹ : K)) = 0 := fun i h => by
    rw [letter, dif_pos h]
    exact R.quadratic _
  let g := liftHom (n := n) (q := u ^ (2 * (n + 1))) (e := u ^ 2) _ _ _ h1 h2 (R.rels hn)
  obtain ⟨gx, gp, gt⟩ := liftHom_unit (n := n) (q := u ^ (2 * (n + 1))) (e := u ^ 2) _ _ _ h1 h2
    (R.rels hn)
  have hg : ∀ a b, WeightRelation n u v a b → g a = g b := fun a b hab => by
    cases hab with
    | prod_x =>
      have h := Words.map_liftProd
        (Units.map (g : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →* B)) tUnit xUnit (n + 1)
      rw [gx, show _ ∘ tUnit = letter T from funext gt,
        liftProd_eq fun k => (R.lift_letter (Nat.le_of_lt_succ k.2)).symm, R.X_one] at h
      exact (congrArg Units.val h).trans (map_one g).symm
    | pi_pow =>
      have h := map_pow (Units.map (g : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →* B))
        piUnit (n + 1)
      rw [gp, R.pi_pow] at h
      exact (congrArg Units.val h).trans (map_one g).symm
  refine ⟨RingQuot.liftAlgHom K ⟨g, fun {a b} h => hg a b h⟩, fun i => ?_, ?_, ?_⟩
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (congrArg Units.val (gt i))
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (congrArg Units.val gx)
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (congrArg Units.val gp)

end CherednikRelations

/-- Homomorphisms on `ℤ^N` with the same values at the coordinate vectors are equal. -/
theorem eq_of_single {G : Type*} [Group G] {f g : Multiplicative (Fin (n + 1) → ℤ) →* G}
    (h : ∀ k, f (.ofAdd (Pi.single k 1)) = g (.ofAdd (Pi.single k 1))) : f = g :=
  MonoidHom.ext fun b => mem_of_single (Subgroup.toAddSubgroup' (f.eqLocus g)) h b.toAdd

section Words

variable {B : Type*} [Ring B] [_root_.Algebra K B] {t : ℕ → Bˣ} {x p : Bˣ}
  {X : Multiplicative (Fin (n + 1) → ℤ) →* Bˣ}

/-- The generators `T_0, …, T_n`, where `T_0 = π T_n π⁻¹`. -/
def affineLetter (n : ℕ) (t : ℕ → Bˣ) (p : Bˣ) : Fin (n + 1) → Bˣ :=
  Fin.cases (p * t (n - 1) * p⁻¹) fun i => t i

/-- The element `π` moves every `T_i` to the next one. -/
theorem pi_affineLetter {e z : Bˣ} (R : Words.Rels n t x p e z) (hn : 0 < n) (i : Fin (n + 1)) :
    p * affineLetter n t p i * p⁻¹ = affineLetter n t p (i + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction i using Fin.lastCases with
  | last => rw [Fin.last_add_one]; rfl
  | cast j =>
    rw [Fin.coeSucc_eq_succ]
    induction j using Fin.cases with
    | zero =>
      show p * (p * t m * p⁻¹) * p⁻¹ = t 0
      have h := R.p_sq m rfl
      calc p * (p * t m * p⁻¹) * p⁻¹ = (p * p * t m) * (p⁻¹ * p⁻¹) := by group
        _ = t 0 := by rw [h]; group
    | succ k =>
      show p * t k * p⁻¹ = t (k + 1)
      rw [R.p_shift k (by omega), mul_inv_cancel_right]

/-- The element `π` moves the `X_b` as it moves the weights. -/
theorem pi_mul_weight (R : Words.Rels n t x p (scalar B (u ^ 2))
      (scalar B (u ^ 2 * (u ^ (2 * (n + 1)))⁻¹)))
    (hX : ∀ k : Fin (n + 1), X (.ofAdd (Pi.single k 1)) = Words.lift t x k)
    (b : Fin (n + 1) → ℤ) : p * X (.ofAdd b) * p⁻¹ =
      scalar B (u ^ (2 * (∑ j, b j - (n + 1) * b (Fin.last n)))) *
        X (.ofAdd fun j => b (j - 1)) := by
  let f : Multiplicative (Fin (n + 1) → ℤ) →* Bˣ :=
    { toFun := fun b => scalar B (u ^ (2 * (∑ j, b.toAdd j - (n + 1) * b.toAdd (Fin.last n)))) *
        X (.ofAdd fun j => b.toAdd (j - 1))
      map_one' := by
        simp only [toAdd_one, Pi.zero_apply, Finset.sum_const_zero, mul_zero, sub_zero, zpow_zero]
        exact (congrArg₂ _ (map_one _) (map_one X)).trans (one_mul 1)
      map_mul' := fun a b => by
        have h1 : (.ofAdd fun j => (a * b).toAdd (j - 1) : Multiplicative (Fin (n + 1) → ℤ)) =
            (.ofAdd fun j => a.toAdd (j - 1)) * .ofAdd fun j => b.toAdd (j - 1) := rfl
        have h2 : (2 * (∑ j, (a * b).toAdd j - (n + 1) * (a * b).toAdd (Fin.last n)) : ℤ) =
            2 * (∑ j, a.toAdd j - (n + 1) * a.toAdd (Fin.last n)) +
              2 * (∑ j, b.toAdd j - (n + 1) * b.toAdd (Fin.last n)) := by
          simp only [toAdd_mul, Pi.add_apply, Finset.sum_add_distrib]
          ring
        rw [h1, h2, map_mul, zpow_add, show ∀ c d : Kˣ, scalar B (c * d) = scalar B c * scalar B d
          from map_mul _, mul_assoc, mul_assoc, ← mul_assoc (X _) (scalar B _),
          ← (scalar_central _ (X _)).eq, mul_assoc] }
  refine DFunLike.congr_fun (eq_of_single (f := (MulAut.conj p).toMonoidHom.comp X) (g := f)
    fun k => ?_) (.ofAdd b)
  show p * X (.ofAdd (Pi.single k 1)) * p⁻¹ = scalar B (u ^ (2 * (∑ j, Pi.single k 1 j -
    (n + 1) * (Pi.single k 1 : Fin (n + 1) → ℤ) (Fin.last n)))) *
      X (.ofAdd fun j => (Pi.single k 1 : Fin (n + 1) → ℤ) (j - 1))
  rw [single_sub_one, Finset.sum_pi_single', if_pos (Finset.mem_univ _), hX, hX]
  induction k using Fin.lastCases with
  | last =>
    have h := R.p_last
    rw [Fin.last_add_one, Pi.single_eq_same, Fin.val_last, h, Fin.val_zero, Words.lift_zero,
      mul_inv_cancel_right, last_scalar]
  | cast j =>
    rw [Fin.coeSucc_eq_succ, Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne']
    have h := R.p_lift j.2
    rw [Fin.val_castSucc, h, Fin.val_succ, mul_inv_cancel_right]
    simp

/-- The element `T_1` commutes with the `X_b` for `b` orthogonal to `α_1`. -/
theorem commute_weight {e z : Bˣ} (R : Words.Rels n t x p e z) (hn : 0 < n)
    (hX : ∀ k : Fin (n + 1), X (.ofAdd (Pi.single k 1)) = Words.lift t x k)
    {b : Fin (n + 1) → ℤ} (hb : b 0 = b 1) : Commute (t 0) (X (.ofAdd b)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let φ : (Fin (m + 2) → ℤ) →+ (Fin (m + 2) → ℤ) :=
    AddMonoidHom.mk' (fun b => b + Pi.single 1 (b 0 - b 1)) fun a b => by
      rw [show (a + b) 0 - (a + b) 1 = (a 0 - a 1) + (b 0 - b 1) by simp; ring, Pi.single_add]
      abel
  have hφ : φ b = b := by simp [φ, hb]
  let f := X.comp (AddMonoidHom.toMultiplicative φ)
  have key : (MulAut.conj (t 0)).toMonoidHom.comp f = f := eq_of_single fun k => by
    show t 0 * X (.ofAdd (φ (Pi.single k 1))) * (t 0)⁻¹ = X (.ofAdd (φ (Pi.single k 1)))
    refine mul_inv_eq_iff_eq_mul.2 ?_
    induction k using Fin.cases with
    | zero =>
      have h : φ (Pi.single 0 1) = Pi.single 0 1 + Pi.single 1 1 := by simp [φ]
      rw [h, ofAdd_add, map_mul, hX, hX, Fin.val_zero, Fin.val_one, Words.lift_succ,
        Words.lift_zero]
      exact (R.x_pair hn).symm.eq
    | succ j =>
      induction j using Fin.cases with
      | zero =>
        have h : φ (Pi.single 1 1) = 0 := by simp [φ, ← Pi.single_add]
        rw [show (0 : Fin (m + 1)).succ = 1 from rfl, h, ofAdd_zero, map_one, mul_one, one_mul]
      | succ i =>
        have h : φ (Pi.single i.succ.succ 1) = Pi.single i.succ.succ 1 := by
          simp [φ, Fin.ext_iff]
        rw [h, hX]
        exact (R.t_lift hn (by simp) (by simp) (by simp)).eq
  have h := DFunLike.congr_fun key (.ofAdd b)
  change t 0 * X (.ofAdd (φ b)) * (t 0)⁻¹ = X (.ofAdd (φ b)) at h
  rw [hφ] at h
  exact mul_inv_eq_iff_eq_mul.1 h

/-- Cherednik's relations follow from those of the words. -/
theorem cherednikRelations_of_words (hn : 0 < n)
    (R : Words.Rels n t x p (scalar B (u ^ 2)) (scalar B (u ^ 2 * (u ^ (2 * (n + 1)))⁻¹)))
    (hq : ∀ i < n, ((t i : B) - algebraMap K B v) * ((t i : B) + algebraMap K B ↑v⁻¹) = 0)
    (hX : ∀ k : Fin (n + 1), X (.ofAdd (Pi.single k 1)) = Words.lift t x k)
    (hX1 : X (.ofAdd fun _ => 1) = 1) (hp : p ^ (n + 1) = 1) :
    CherednikRelations u v (affineLetter n t p) X p := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hT := pi_affineLetter R hn
  have hv := pi_mul_weight R hX
  have hconj : ∀ {a b : Bˣ}, Commute a b → Commute (p * a * p⁻¹) (p * b * p⁻¹) := fun h =>
    h.map (MulAut.conj p)
  have hw : ∀ b : Fin (m + 2) → ℤ, ∃ c : Kˣ,
      X (.ofAdd b) = scalar B c * (p * X (.ofAdd fun j => b (j + 1)) * p⁻¹) := fun b => by
    refine ⟨(u ^ (2 * (∑ j, b (j + 1) - ((m + 1 : ℕ) + 1) * b (Fin.last (m + 1) + 1))))⁻¹, ?_⟩
    rw [hv fun j => b (j + 1)]
    simp only [sub_add_cancel]
    exact (inv_mul_cancel_left (scalar B _) _).symm
  have hc : ∀ i, ∀ b : Fin (m + 2) → ℤ, b (i - 1) - b i = 0 →
      Commute (affineLetter (m + 1) t p i) (X (.ofAdd b)) := by
    refine forall_of_next (a := 1) (fun b hb => ?_) (fun i h b hb => ?_)
    · exact commute_weight R hn hX (by simpa [sub_eq_zero] using hb)
    · obtain ⟨c, hc⟩ := hw b
      rw [hc, ← hT i]
      exact (scalar_central c _).symm.mul_right (hconj (h _ (by simpa using hb)))
  refine ⟨hX1, hp, ?_, fun i h2 => ?_, ?_, hT, ?_, fun i b h => (hc i b h).eq, hv⟩
  · refine forall_of_next (a := 1) (hq 0 hn) fun i h => ?_
    rw [← hT i]
    have hs : ∀ c : K, (p : B) * algebraMap K B c * ↑p⁻¹ = algebraMap K B c := fun c => by
      rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]
    rw [Units.val_mul, Units.val_mul, ← hs v, ← hs ↑v⁻¹, ← sub_mul, ← mul_sub, ← add_mul, ← mul_add,
      ← mul_assoc, ← mul_assoc, Units.inv_mul_cancel_right, mul_assoc (p : B), h, mul_zero,
      zero_mul]
  · refine forall_of_next (P := fun i => affineLetter (m + 1) t p i *
      affineLetter (m + 1) t p (i + 1) * affineLetter (m + 1) t p i =
      affineLetter (m + 1) t p (i + 1) * affineLetter (m + 1) t p i *
      affineLetter (m + 1) t p (i + 1)) (a := 1) ?_ (fun i h => ?_) i
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact R.braid 0 (by omega)
    · simpa only [map_mul, MulAut.conj_apply, hT] using congrArg (MulAut.conj p) h
  · refine forall_of_next (a := 1) (fun j h1 h2 => ?_) (fun i h j h1 h2 => ?_)
    · induction j using Fin.cases with
      | zero => exact absurd (zero_add 1).symm h2
      | succ k =>
        show t 0 * t k = t k * t 0
        rcases Nat.lt_or_ge 1 (k : ℕ) with hk | hk
        · exact (R.far 0 k hk k.2).eq
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with hk | hk
          · rw [hk]
          · refine absurd ?_ h1
            obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
            rw [show k = 1 from Fin.ext hk]
            rfl
    · have := hconj (h (j - 1) (by simpa [sub_eq_iff_eq_add] using h1) (by simpa using h2))
      rwa [hT, hT, sub_add_cancel] at this
  · refine forall_of_next (a := 1) (fun b hb => ?_) (fun i h b hb => ?_)
    · rw [if_neg (by simp), show scalar B (1 : Kˣ) = 1 from map_one _, one_mul, sub_self]
      have h : Commute (t 0) (X (.ofAdd (b - Pi.single 0 1))) :=
        hc 1 _ (by simp at hb ⊢; omega)
      show t 0 * X (.ofAdd b) = X (.ofAdd b) * _ * (t 0)⁻¹
      have h0 : t 0 * X (.ofAdd (Pi.single 0 1)) = X (.ofAdd (Pi.single 1 1)) * (t 0)⁻¹ := by
        rw [hX, hX, Fin.val_zero, Fin.val_one, Words.lift_succ, mul_inv_cancel_right]
      have h2 : X (.ofAdd b) = X (.ofAdd (Pi.single 0 1)) * X (.ofAdd (b - Pi.single 0 1)) := by
        rw [← map_mul, ← ofAdd_add, add_sub_cancel]
      have h3 : X (.ofAdd b) * (X (.ofAdd (Pi.single 0 1 - Pi.single 1 1)))⁻¹ =
          X (.ofAdd (Pi.single 1 1)) * X (.ofAdd (b - Pi.single 0 1)) := by
        rw [← map_inv, ← map_mul, ← map_mul, ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add]
        congr 2
        abel
      rw [h3, h2, ← mul_assoc, h0, mul_assoc, mul_assoc, h.inv_left.eq]
    · have hA : p * (scalar B (if i = 0 then u ^ (2 * (m + 1 + 1)) else 1) *
            X (.ofAdd (Pi.single (i - 1) 1 - Pi.single i 1))) * p⁻¹ =
          scalar B (if i + 1 = 0 then u ^ (2 * (m + 1 + 1)) else 1) *
            X (.ofAdd (Pi.single (i + 1 - 1) 1 - Pi.single (i + 1) 1)) := by
        have h1 : (fun j => (Pi.single (i - 1) 1 - Pi.single i 1 : Fin (m + 2) → ℤ) (j - 1)) =
            Pi.single (i + 1 - 1) 1 - Pi.single (i + 1) 1 := by
          funext j
          simp only [Pi.sub_apply, Pi.single_apply, sub_eq_iff_eq_add, sub_add_cancel,
            add_sub_cancel_right]
        have h2 : ∑ j, (Pi.single (i - 1) 1 - Pi.single i 1 : Fin (m + 2) → ℤ) j = 0 := by
          simp
        have h3 : Fin.last (m + 1) = i - 1 ↔ i = 0 := by
          rw [eq_sub_iff_add_eq, Fin.last_add_one, eq_comm]
        have h4 : Fin.last (m + 1) = i ↔ i + 1 = 0 := by
          rw [← Fin.last_add_one, add_left_inj, eq_comm]
        rw [← mul_assoc p, ← (scalar_central _ p).eq, mul_assoc _ p, mul_assoc, hv, h1, h2,
          ← mul_assoc, ← show ∀ c d : Kˣ, scalar B (c * d) = scalar B c * scalar B d from map_mul _]
        congr 2
        simp only [Pi.sub_apply, Pi.single_apply, h3, h4]
        split_ifs with h5 h6 h6
        · simp [h5] at h6
        · rw [← zpow_natCast, ← zpow_add, ← zpow_zero u]
          congr 1
          push_cast
          ring
        · rw [one_mul, ← zpow_natCast]
          congr 1
          push_cast
          ring
        · simp
      obtain ⟨c, hc⟩ := hw b
      have h1 := h (fun j => b (j + 1)) (by simpa using hb)
      rw [← hA, ← hT i, hc]
      generalize scalar B (if i = 0 then u ^ (2 * (m + 1 + 1)) else 1) *
        X (.ofAdd (Pi.single (i - 1) 1 - Pi.single i 1)) = A at h1 ⊢
      generalize affineLetter (m + 1) t p i = a at h1 ⊢
      generalize X (.ofAdd fun j => b (j + 1)) = y at h1 ⊢
      calc p * a * p⁻¹ * (scalar B c * (p * y * p⁻¹)) = scalar B c * (p * (a * y) * p⁻¹) := by
            rw [← mul_assoc, ← (scalar_central c _).eq]
            group
        _ = _ := by
            rw [h1]
            group

end Words

/-- An algebra map sends the generators to elements with the relations of the words. -/
theorem map_words_rels {q e : Kˣ} {B : Type*} [Ring B] [_root_.Algebra K B]
    (f : ScaledAlgebra n q e v →ₐ[K] B) :
    let W := Units.map (f : ScaledAlgebra n q e v →* B)
    Words.Rels n (fun i => W (tUnit i)) (W xUnit) (W piUnit) (scalar B e)
      (scalar B (e * q⁻¹)) := by
  intro W
  have hs : ∀ c, scalar B c = W (scalar _ c) := fun c => (map_scalar f c).symm
  have R := rels (n := n) (q := q) (e := e) (v := v)
  refine Words.Rels.mk
    (e_central := scalar_central _)
    (z_central := scalar_central _)
    (braid := fun i h => ?_)
    (far := fun i j h hj => (R.far i j h hj).map W)
    (x_far := fun j h hj => (R.x_far j h hj).map W)
    (x_braid := fun h => ?_)
    (p_shift := fun i h => ?_)
    (p_sq := fun m h => ?_)
    (p_x := fun h => ?_)
    (p_last := ?_)
  · simpa only [map_mul] using congrArg W (R.braid i h)
  · simpa only [map_mul] using (R.x_braid h).map W
  · simpa only [map_mul] using congrArg W (R.p_shift i h)
  · simpa only [map_mul] using congrArg W (R.p_sq m h)
  · simpa only [map_mul, hs] using congrArg W (R.p_x h)
  · have h := congrArg W R.p_last
    rwa [map_mul, map_mul, map_mul, Words.map_lift, ← hs] at h

/-- The element `X_b` of a coordinate vector. -/
theorem xMonomial_single {q e : Kˣ} (k : Fin (n + 1)) :
    (xMonomial (.ofAdd (Pi.single k 1)) : (ScaledAlgebra n q e v)ˣ) = Words.lift tUnit xUnit k := by
  have h := ofLaurent_mon_eps (q := q) (e := e) (v := v) k
  simp only [scaledOfLaurent, mon, AddMonoidAlgebra.lift_single, one_smul] at h
  exact Units.ext h

/-- Cherednik's relations hold in a representation that respects those of the weight lattice. -/
theorem cherednikRelations_of_weightRelation (hn : 0 < n) {B : Type*} [Ring B] [_root_.Algebra K B]
    (f : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →ₐ[K] B)
    (hf : ∀ a b, WeightRelation n u v a b → f a = f b) :
    let W := Units.map (f : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →* B)
    CherednikRelations u v (affineLetter n (fun i => W (tUnit i)) (W piUnit)) (W.comp xMonomial)
      (W piUnit) := by
  intro W
  refine cherednikRelations_of_words hn (x := W xUnit) (map_words_rels f) (fun i h => ?_)
    (fun k => ?_) ?_ ((map_pow W _ _).symm.trans
      (Units.ext ((hf _ _ .pi_pow).trans (map_one f))))
  · have := congrArg f (mk_rel (n := n) (q := u ^ (2 * (n + 1))) (e := u ^ 2) (v := v)
      (.quadratic i h))
    simpa [val_tUnit, W] using this
  · rw [MonoidHom.comp_apply, xMonomial_single, Words.map_lift]
    rfl
  · rw [MonoidHom.comp_apply, ← liftProd_eq xMonomial_single]
    exact Units.ext ((hf _ _ .prod_x).trans (map_one f))

/-- **The relations of the weight lattice** complete those of the algebra with `e^N = q` to
Cherednik's: an algebra map respects them exactly if its values at `T_1, …, T_n`, `X_b` and `π`,
with some `T_0`, satisfy his relations. -/
theorem weightRelation_iff_cherednikRelations (hn : 0 < n) {B : Type*} [Ring B]
    [_root_.Algebra K B] (f : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →ₐ[K] B) :
    (∀ a b, WeightRelation n u v a b → f a = f b) ↔
      ∃ (T : Fin (n + 1) → Bˣ) (X : Multiplicative (Fin (n + 1) → ℤ) →* Bˣ) (π : Bˣ),
        CherednikRelations u v T X π ∧ (∀ i : Fin n, (T i.succ).val = f (tUnit i).val) ∧
          (∀ b, (X b).val = f (xMonomial b).val) ∧ π.val = f piUnit.val := by
  refine ⟨fun hf => ⟨_, _, _, cherednikRelations_of_weightRelation hn f hf, fun _ => rfl,
    fun _ => rfl, rfl⟩, ?_⟩
  rintro ⟨T, X, π, R, -, hX, hπ⟩ a b (_ | _)
  · rw [liftProd_eq xMonomial_single, ← hX, R.X_one, Units.val_one, map_one]
  · rw [Units.val_pow_eq_pow_val, map_pow, ← hπ, ← Units.val_pow_eq_pow_val, R.pi_pow,
      Units.val_one, map_one]

/-- **The algebra on the weight lattice is Cherednik's double affine Hecke algebra of type `A_n`.**
It has elements `T_0, …, T_n`, `X_b` and `π` that satisfy his relations, and an algebra with such
elements receives exactly one algebra map that respects them.  Among them `T_1, …, T_n`, `X_b` and
`π` are the elements of these names in `DAHA.TypeA.ScaledAlgebra`. -/
theorem weightAlgebra_cherednikRelations (hn : 0 < n) (u v : Kˣ) :
    ∃ (T : Fin (n + 1) → (WeightAlgebra n u v)ˣ)
      (X : Multiplicative (Fin (n + 1) → ℤ) →* (WeightAlgebra n u v)ˣ)
      (π : (WeightAlgebra n u v)ˣ), CherednikRelations u v T X π ∧
      ((∀ i : Fin n, (T i.succ).val = toWeight n u v (tUnit i).val) ∧
        (∀ b, (X b).val = toWeight n u v (xMonomial b).val) ∧
        π.val = toWeight n u v piUnit.val) ∧
      ∀ (B : Type w) [Ring B] [_root_.Algebra K B] (T' : Fin (n + 1) → Bˣ)
        (X' : Multiplicative (Fin (n + 1) → ℤ) →* Bˣ) (π' : Bˣ), CherednikRelations u v T' X' π' →
        ∃! f : WeightAlgebra n u v →ₐ[K] B,
          (∀ i, f (T i) = T' i) ∧ (∀ b, f (X b) = X' b) ∧ f π = π' := by
  let W := Units.map (toWeight n u v :
    ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →* WeightAlgebra n u v)
  have R := cherednikRelations_of_weightRelation hn (toWeight n u v) fun _ _ h =>
    RingQuot.mkAlgHom_rel K h
  refine ⟨_, _, _, R, ⟨fun _ => rfl, fun _ => rfl, rfl⟩, fun B _ _ T' X' π' R' => ?_⟩
  obtain ⟨f, ft, fx, fp⟩ := R'.exists_hom hn
  let F := Units.map (f : WeightAlgebra n u v →* B)
  have Ft : ∀ i : Fin n, F (W (tUnit i)) = T' i.succ := fun i =>
    Units.ext ((ft i).trans (congrArg Units.val (dif_pos i.2)))
  have Fp : F (W piUnit) = π' := Units.ext fp
  have FX : F.comp (W.comp xMonomial) = X' := eq_of_single fun k => by
    rw [← R'.lift_letter (Nat.le_of_lt_succ k.2), MonoidHom.comp_apply, MonoidHom.comp_apply,
      xMonomial_single, Words.map_lift, Words.map_lift]
    exact congrArg₂ (fun t x => Words.lift t x (k : ℕ)) (funext fun i => Units.ext (ft i))
      (Units.ext fx)
  refine ⟨f, ⟨fun i => ?_, fun b => congrArg Units.val (DFunLike.congr_fun FX b), fp⟩,
    fun g ⟨gt, gx, gp⟩ => ?_⟩
  · refine congrArg Units.val (?_ : F (affineLetter n (fun i => W (tUnit i)) (W piUnit) i) = T' i)
    induction i using Fin.cases with
    | zero =>
      have h : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := Fin.ext (by simp; omega)
      have h3 := R'.pi_T (Fin.last n)
      rw [Fin.last_add_one, ← h, ← Ft, ← Fp] at h3
      exact (map_mul F _ _).trans ((congrArg₂ _ (map_mul F _ _) (map_inv F _)).trans h3)
    | succ i => exact Ft i
  · refine RingQuot.ringQuot_ext' K _ _ (hom_ext ?_ ?_ fun i hi => ?_)
    · refine Eq.trans ?_ fx.symm
      have := gx (.ofAdd (Pi.single 0 1))
      rwa [MonoidHom.comp_apply, xMonomial_single, Fin.val_zero, Words.lift_zero] at this
    · exact gp.trans fp.symm
    · refine Eq.trans ?_ (ft i).symm
      rw [CherednikRelations.letter, dif_pos hi]
      exact gt (⟨i, hi⟩ : Fin n).succ

end DAHA.TypeA
