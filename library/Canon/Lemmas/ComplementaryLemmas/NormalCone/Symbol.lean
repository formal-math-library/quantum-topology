/-
The operators induced on the associated graded ring by operators that shift the powers of an ideal.
-/
import Canon.AlgebraicGeometry.DModule.Transfer
import Canon.RingTheory.AdicCompletion.AssociatedGraded

/-!
# Symbols of differential operators along an ideal

Let `I` be an ideal of the `k`-algebra `A`.  An operator `P` with `P (I ^ i) ⊆ I ^ (i + j)` for all
`i`, for a fixed integer `j` and with `I ^ n = A` for `n ≤ 0`, takes the class of `a` in
`I ^ i / I ^ (i + 1)` to the class of `P a` in `I ^ (i + j) / I ^ (i + j + 1)`.

## Main results

* `ComplementaryLemmas.symbol`: the operator `[a]_i ↦ [P a]_(i + j)` on the associated graded ring, which
  is a differential operator.
* `ComplementaryLemmas.symbol_eq_zero_iff`: the operators with symbol zero are those that shift by `j + 1`.
* `ComplementaryLemmas.symbol_mul`: the symbol of a product is the product of the symbols.
-/

noncomputable section

open Ideal.AssociatedGradedRing

namespace ComplementaryLemmas

/-- Linear maps out of a graded module are given by maps on presentations of its pieces. -/
theorem exists_linearMap_of_pieces {k A M N : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [AddCommGroup N] [Module k N]
    {L : ℕ → Type*} [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)] [∀ i, Module A (L i)]
    [∀ i, IsScalarTower k A (L i)] (c : ∀ i, L i →ₗ[A] M)
    [DirectSum.Decomposition fun i => LinearMap.range (c i)] (φ : ∀ i, L i →ₗ[k] N)
    (h : ∀ i a, c i a = 0 → φ i a = 0) : ∃ ψ : M →ₗ[k] N, ∀ i a, ψ (c i a) = φ i a := by
  have hs (i : ℕ) (x : LinearMap.range (c i)) : ∃ a, c i a = x := x.2
  choose s hs using hs
  have hφ (i : ℕ) {a b : L i} (hab : c i a = c i b) : φ i a = φ i b := by
    rw [← sub_eq_zero, ← map_sub] at hab ⊢
    exact h i _ hab
  let ψ : M →ₗ[k] N := DirectSum.toModule k ℕ N (fun i =>
    { toFun := fun x : LinearMap.range (c i) => φ i (s i x)
      map_add' := fun x y => by
        rw [← map_add]
        exact hφ i (by rw [map_add, hs, hs, hs]; rfl)
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← map_smul]
        exact hφ i (by rw [LinearMap.map_smul_of_tower, hs, hs]; rfl) }) ∘ₗ
    (DirectSum.decomposeLinearEquiv fun i => LinearMap.range (c i)).toLinearMap.restrictScalars k
  refine ⟨ψ, fun i a => ?_⟩
  have h : DirectSum.decompose (fun i => LinearMap.range (c i)) (c i a) =
      DirectSum.lof k ℕ (fun i => LinearMap.range (c i)) i ⟨c i a, LinearMap.mem_range_self _ a⟩ :=
    DirectSum.decompose_of_mem (fun i => LinearMap.range (c i)) (LinearMap.mem_range_self _ a)
  change DirectSum.toModule k ℕ N _ (DirectSum.decompose _ (c i a)) = _
  rw [h, DirectSum.toModule_lof]
  exact hφ i (hs i _)

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {I : Ideal A}

section Classes

open Polynomial

/-- The class of `a` in degree `n` of the associated graded ring vanishes if and only if `a` lies in
the next power of the ideal. -/
theorem class_eq_zero_iff (n : ℕ) (a : ↥(I ^ n)) : mk I n a = 0 ↔ (a : A) ∈ I ^ (n + 1) := by
  constructor
  · intro h
    have hJ : ∀ p ∈ I.map (algebraMap A (reesAlgebra I)), ∀ m,
        (p : A[X]).coeff m ∈ I ^ (m + 1) := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨r, hr, rfl⟩ := hx
        intro m
        change (C r : A[X]).coeff m ∈ _
        rw [coeff_C]
        split_ifs with hm
        · simpa [hm] using hr
        · exact zero_mem _
      | zero => intro m; rw [ZeroMemClass.coe_zero, coeff_zero]; exact zero_mem _
      | add x y _ _ hx hy =>
        intro m; rw [AddMemClass.coe_add, coeff_add]; exact add_mem (hx m) (hy m)
      | smul c x _ hx =>
        intro m
        rw [smul_eq_mul, Subalgebra.coe_mul, coeff_mul]
        refine sum_mem fun ij hij => ?_
        rw [Finset.mem_antidiagonal] at hij
        have h := Ideal.mul_mem_mul ((mem_reesAlgebra_iff I _).1 c.2 ij.1) (hx ij.2)
        rwa [← pow_add, ← add_assoc, hij] at h
    have h' := hJ _ (Ideal.Quotient.eq_zero_iff_mem.1 h) n
    change (monomial n (a : A)).coeff n ∈ _ at h'
    rwa [coeff_monomial_same] at h'
  · intro h
    have hI : ∀ y ∈ I, ∀ g : I.AssociatedGradedRing, y • g = 0 := by
      intro y hy g
      refine (Algebra.smul_def y g).trans ?_
      rw [← Ideal.Quotient.mk_algebraMap,
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hy), zero_mul]
    have hle : I ^ (n + 1) ≤ (LinearMap.ker (mk I n)).map (I ^ n).subtype := by
      rw [pow_succ, Ideal.mul_le]
      intro x hx y hy
      exact ⟨y • ⟨x, hx⟩, by rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, hI y hy],
        mul_comm y x⟩
    obtain ⟨b, hb, hba⟩ := hle h
    rwa [← Subtype.ext hba]

/-- The associated graded ring is spanned by the classes of elements. -/
theorem class_induction {p : I.AssociatedGradedRing → Prop} (x : I.AssociatedGradedRing)
    (h0 : p 0) (hmk : ∀ (i : ℕ) (a : ↥(I ^ i)), p (mk I i a))
    (hadd : ∀ x y, p x → p y → p (x + y)) : p x := by
  refine DirectSum.Decomposition.inductionOn (gradedPiece I) h0 ?_ hadd x
  rintro i ⟨_, a, rfl⟩
  exact hmk i a

/-- The class of an element depends on the element and on the degree alone. -/
theorem class_congr {m n : ℕ} (h : m = n) {a : ↥(I ^ m)} {b : ↥(I ^ n)} (hab : (a : A) = b) :
    mk I m a = mk I n b := by
  subst h
  rw [Subtype.ext hab]

/-- The product of two classes is the class of the product. -/
theorem class_mul_class (m n : ℕ) (a : ↥(I ^ m)) (b : ↥(I ^ n)) :
    mk I m a * mk I n b = mk I (m + n) ⟨a * b, pow_add I m n ▸ Ideal.mul_mem_mul a.2 b.2⟩ := by
  refine (map_mul (Ideal.Quotient.mk _) _ _).symm.trans (congrArg _ (Subtype.ext ?_))
  exact monomial_mul_monomial m n (a : A) b

end Classes

section Symbol

variable (j : ℤ) (P : Module.End k A)
  (hP : ∀ i : ℕ, ∀ a ∈ I ^ i, P a ∈ I ^ ((i : ℤ) + j).toNat)

include hP in
/-- The classes `[P a]_(i + j)` come from one operator. -/
theorem exists_symbol : ∃ Q : Module.End k I.AssociatedGradedRing, ∀ (i : ℕ) (a : ↥(I ^ i)),
    Q (mk I i a) = if 0 ≤ (i : ℤ) + j then mk I ((i : ℤ) + j).toNat ⟨P a, hP i a a.2⟩ else 0 := by
  have : DirectSum.Decomposition fun i => LinearMap.range (mk I i) :=
    inferInstanceAs (DirectSum.Decomposition (gradedPiece I))
  refine exists_linearMap_of_pieces (k := k) (N := I.AssociatedGradedRing) (mk I)
    (fun i =>
    { toFun := fun a => if 0 ≤ (i : ℤ) + j then mk I ((i : ℤ) + j).toNat ⟨P a, hP i a a.2⟩ else 0
      map_add' := fun a b => ?_
      map_smul' := fun c a => ?_ }) fun i a ha => ?_
  · split_ifs
    · rw [← map_add]
      exact congrArg _ (Subtype.ext (map_add P _ _))
    · rw [add_zero]
  · split_ifs
    · rw [RingHom.id_apply, ← LinearMap.map_smul_of_tower]
      exact congrArg _ (Subtype.ext (map_smul P _ _))
    · rw [smul_zero]
  · change (if _ then _ else _) = _
    split_ifs with hi
    · rw [class_eq_zero_iff] at ha ⊢
      convert hP (i + 1) _ ha using 2
      omega
    · rfl

end Symbol

section DiffOp

open Algebra

/-- A differential operator has some order. -/
theorem mem_diffOp_iff {P : Module.End k A} :
    P ∈ diffOp k A ↔ ∃ n, P ∈ diffOpOrderLT (AlgHom.id k A) n := by
  have hmono : Monotone (diffOpOrderLT (AlgHom.id k A)) := by
    refine monotone_nat_of_le_succ fun n => ?_
    induction n with
    | zero => exact bot_le
    | succ n ih => exact fun Q hQ b => ih (hQ b)
  exact Submodule.mem_iSup_of_directed _ hmono.directed_le

/-- The commutator of `P` with `b ∈ I ^ m` shifts the powers of `I` by `m` more than `P`. -/
theorem diffOpCommutator_mem {j : ℤ} {P : Module.End k A}
    (hP : ∀ i : ℕ, ∀ a ∈ I ^ i, P a ∈ I ^ ((i : ℤ) + j).toNat) {m : ℕ} {b : A} (hb : b ∈ I ^ m)
    (i : ℕ) (a : A) (ha : a ∈ I ^ i) :
    diffOpCommutator (AlgHom.id k A) P b a ∈ I ^ ((i : ℤ) + (j + m)).toNat := by
  change P (b * a) - b * P a ∈ _
  refine sub_mem ?_ ?_
  · convert hP (m + i) (b * a) (pow_add I m i ▸ Ideal.mul_mem_mul hb ha) using 2
    push_cast
    congr 1
    ring
  · refine Ideal.pow_le_pow_right ?_
      (pow_add I m _ ▸ Ideal.mul_mem_mul hb (hP i a ha) : b * P a ∈ I ^ (m + _))
    omega

/-- The operator that differential operators induce on classes is a differential operator. -/
theorem mem_diffOpOrderLT_of_classes {G : Type*} [CommRing G] [Algebra k G]
    (c : ∀ i : ℕ, ↥(I ^ i) → G) (hadd : ∀ i a b, c i (a + b) = c i a + c i b)
    (hc : ∀ p : G → Prop, p 0 → (∀ i a, p (c i a)) → (∀ x y, p x → p y → p (x + y)) → ∀ x, p x)
    (h0 : ∀ (i : ℕ) (a : ↥(I ^ i)), (a : A) ∈ I ^ (i + 1) → c i a = 0)
    (hmul : ∀ (m n : ℕ) (a : ↥(I ^ m)) (b : ↥(I ^ n)) (ab : ↥(I ^ (m + n))), (a * b : A) = ab →
      c m a * c n b = c (m + n) ab)
    (n : ℕ) (j : ℤ) (P : Module.End k A) (hP : ∀ i : ℕ, ∀ a ∈ I ^ i, P a ∈ I ^ ((i : ℤ) + j).toNat)
    (Q : Module.End k G) (hQ : ∀ (i : ℕ) (a : ↥(I ^ i)), Q (c i a) =
      if 0 ≤ (i : ℤ) + j then c ((i : ℤ) + j).toNat ⟨P a, hP i a a.2⟩ else 0)
    (hn : P ∈ diffOpOrderLT (AlgHom.id k A) n) : Q ∈ diffOpOrderLT (AlgHom.id k G) n := by
  have hcongr {m n : ℕ} (h : m = n) {a : ↥(I ^ m)} {b : ↥(I ^ n)} (hab : (a : A) = b) :
      c m a = c n b := by
    subst h
    rw [Subtype.ext hab]
  have hsub (i : ℕ) (a b : ↥(I ^ i)) : c i a - c i b = c i (a - b) := by
    rw [sub_eq_iff_eq_add, ← hadd, sub_add_cancel]
  induction n generalizing j P Q with
  | zero =>
    rw [diffOpOrderLT_zero, Submodule.mem_bot] at hn ⊢
    subst hn
    refine LinearMap.ext (hc _ (map_zero Q) (fun i a => (hQ i a).trans ?_) fun x y hx hy => ?_)
    · split_ifs
      · exact h0 _ _ (zero_mem _)
      · rfl
    · rw [map_add, map_add, hx, hy]
  | succ n ih =>
    rw [mem_diffOpOrderLT_succ] at hn ⊢
    refine hc _ ?_ (fun m b => ?_) fun x y hx hy => ?_
    · convert zero_mem (diffOpOrderLT (AlgHom.id k G) n)
      ext y
      change Q (0 * y) - 0 * Q y = 0
      rw [zero_mul, zero_mul, map_zero, sub_zero]
    · refine ih (j + m) _ (diffOpCommutator_mem hP b.2) _ (fun i a => ?_) (hn b)
      have hba : (b * a : A) ∈ I ^ (m + i) := pow_add I m i ▸ Ideal.mul_mem_mul b.2 a.2
      change Q (c m b * c i a) - c m b * Q (c i a) = _
      rw [hmul m i b a ⟨_, hba⟩ rfl, hQ, hQ]
      have hbP : (b * P a : A) ∈ I ^ (m + ((i : ℤ) + j).toNat) :=
        pow_add I m _ ▸ Ideal.mul_mem_mul b.2 (hP i a a.2)
      by_cases hi : 0 ≤ (i : ℤ) + j
      · rw [if_pos (by omega), if_pos hi, if_pos (by omega), hmul _ _ _ _ ⟨_, hbP⟩ rfl,
          sub_eq_iff_eq_add]
        have h1 : ((m + i : ℕ) : ℤ) + j = (i : ℤ) + (j + m) := by omega
        have h2 : m + ((i : ℤ) + j).toNat = ((i : ℤ) + (j + m)).toNat := by omega
        rw [hcongr h2 (b := ⟨b * P a, h2 ▸ hbP⟩) rfl, ← hadd]
        refine hcongr (congrArg _ h1) ?_
        exact (sub_add_cancel (P (b * a)) (b * P a)).symm
      · rw [if_neg hi, mul_zero, sub_zero]
        by_cases hmi : 0 ≤ (i : ℤ) + (j + m)
        · rw [if_pos (by omega), if_pos hmi, ← sub_eq_zero]
          have h1 : (((m + i : ℕ) : ℤ) + j).toNat = ((i : ℤ) + (j + m)).toNat := by omega
          have h2 : (P (b * a) : A) ∈ I ^ ((i : ℤ) + (j + m)).toNat := h1 ▸ hP _ _ hba
          rw [hcongr h1 (b := ⟨P (b * a), h2⟩) rfl, hsub]
          refine h0 _ _ ?_
          change P (b * a) - (P (b * a) - b * P a) ∈ _
          rw [sub_sub_cancel]
          exact Ideal.pow_le_pow_right (by omega) hbP
        · rw [if_neg (by omega), if_neg hmi]
    · convert add_mem hx hy
      ext z
      change Q ((x + y) * z) - (x + y) * Q z = Q (x * z) - x * Q z + (Q (y * z) - y * Q z)
      rw [add_mul, add_mul, map_add]
      abel

/-- The operator `[a]_i ↦ [P a]_(i + j)` that a differential operator `P` induces on the associated
graded ring is a differential operator. -/
theorem exists_diffOp_symbol (j : ℤ) (P : diffOp k A)
    (hP : ∀ i : ℕ, ∀ a ∈ I ^ i, P.1 a ∈ I ^ ((i : ℤ) + j).toNat) :
    ∃ Q : diffOp k I.AssociatedGradedRing, ∀ (i : ℕ) (a : ↥(I ^ i)), Q.1 (mk I i a) =
      if 0 ≤ (i : ℤ) + j then mk I ((i : ℤ) + j).toNat ⟨P.1 a, hP i a a.2⟩ else 0 := by
  obtain ⟨Q, hQ⟩ := exists_symbol j P.1 hP
  obtain ⟨n, hn⟩ := mem_diffOp_iff.1 P.2
  exact ⟨⟨{ toFun := Q, map_add' := Q.map_add, map_smul' := Q.map_smul },
    mem_diffOp_iff.2 ⟨n, mem_diffOpOrderLT_of_classes (fun i => mk I i)
      (fun i => map_add (mk I i))
      (fun _ h h' h'' x => class_induction x h h' h'')
      (fun i a => (class_eq_zero_iff i a).2)
      (fun m n a b ab hab => (class_mul_class m n a b).trans (class_congr rfl hab))
      n j P.1 hP _ hQ hn⟩⟩, hQ⟩

/-- **The symbol** along the ideal `I` of a differential operator `P` with
`P (I ^ i) ⊆ I ^ (i + j)` for all `i`, where `I ^ n = A` for `n ≤ 0`: the differential operator on
the associated graded ring that takes the class of `a ∈ I ^ i` to the class of `P a` in degree
`i + j`, and to zero if `i + j` is negative (`symbol_mk`). -/
def symbol (j : ℤ) (P : diffOp k A) (hP : ∀ i : ℕ, ∀ a ∈ I ^ i, P.1 a ∈ I ^ ((i : ℤ) + j).toNat) :
    diffOp k I.AssociatedGradedRing :=
  (exists_diffOp_symbol j P hP).choose

variable {j : ℤ} {P : diffOp k A} (hP : ∀ i : ℕ, ∀ a ∈ I ^ i, P.1 a ∈ I ^ ((i : ℤ) + j).toNat)

/-- The symbol takes the class of `a` in degree `i` to the class of `P a` in degree `i + j`. -/
theorem symbol_mk (i : ℕ) (a : ↥(I ^ i)) : (symbol j P hP).1 (mk I i a) =
    if 0 ≤ (i : ℤ) + j then mk I ((i : ℤ) + j).toNat ⟨P.1 a, hP i a a.2⟩ else 0 :=
  (exists_diffOp_symbol j P hP).choose_spec i a

/-- Differential operators on the associated graded ring that agree on the classes are equal. -/
theorem diffOp_ext {Q R : diffOp k I.AssociatedGradedRing}
    (h : ∀ (i : ℕ) (a : ↥(I ^ i)), Q.1 (mk I i a) = R.1 (mk I i a)) : Q = R :=
  Subtype.ext (LinearMap.ext fun x => class_induction (p := fun x => Q.1 x = R.1 x) x
    ((map_zero Q.1).trans (map_zero R.1).symm) h fun x y hx hy =>
      (map_add Q.1 x y).trans ((congrArg₂ _ hx hy).trans (map_add R.1 x y).symm))

/-- The symbol of `P` for the shift `j` vanishes if and only if `P` shifts by `j + 1`. -/
theorem symbol_eq_zero_iff : symbol j P hP = 0 ↔
    ∀ i : ℕ, ∀ a ∈ I ^ i, P.1 a ∈ I ^ ((i : ℤ) + (j + 1)).toNat := by
  constructor
  · intro h i a ha
    have h' := symbol_mk hP i ⟨a, ha⟩
    rw [h] at h'
    by_cases hi : 0 ≤ (i : ℤ) + j
    · rw [if_pos hi] at h'
      convert (class_eq_zero_iff _ _).1 h'.symm using 2
      omega
    · rw [Int.toNat_eq_zero.2 (by omega), pow_zero, Ideal.one_eq_top]
      trivial
  · intro h
    refine diffOp_ext fun i a => (symbol_mk hP i a).trans ?_
    split_ifs with hi
    · refine (class_eq_zero_iff _ _).2 ?_
      convert h i a a.2 using 2
      omega
    · rfl

/-- The symbol of a sum. -/
theorem symbol_add {Q : diffOp k A} (hQ : ∀ i : ℕ, ∀ a ∈ I ^ i, Q.1 a ∈ I ^ ((i : ℤ) + j).toNat) :
    symbol j (P + Q) (fun i a ha => add_mem (hP i a ha) (hQ i a ha)) =
      symbol j P hP + symbol j Q hQ := by
  refine diffOp_ext fun i a => (symbol_mk _ i a).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· + ·) (symbol_mk hP i a) (symbol_mk hQ i a)).symm
  split_ifs with hi
  · exact map_add (mk I _) ⟨P.1 a, hP i a a.2⟩ ⟨Q.1 a, hQ i a a.2⟩
  · exact (add_zero _).symm

/-- The product of the symbols is the symbol of the product. -/
theorem symbol_mul {l : ℤ} {Q : diffOp k A}
    (hQ : ∀ i : ℕ, ∀ a ∈ I ^ i, Q.1 a ∈ I ^ ((i : ℤ) + l).toNat)
    (hPQ : ∀ i : ℕ, ∀ a ∈ I ^ i, (P * Q).1 a ∈ I ^ ((i : ℤ) + (j + l)).toNat) :
    symbol (j + l) (P * Q) hPQ = symbol j P hP * symbol l Q hQ := by
  refine diffOp_ext fun i a => (symbol_mk hPQ i a).trans ?_
  refine Eq.trans ?_ (congrArg (symbol j P hP).1 (symbol_mk hQ i a)).symm
  by_cases hi : 0 ≤ (i : ℤ) + l
  · rw [if_pos hi, symbol_mk]
    have h : ((((i : ℤ) + l).toNat : ℕ) : ℤ) + j = (i : ℤ) + (j + l) := by omega
    by_cases hj : 0 ≤ (i : ℤ) + (j + l)
    · rw [if_pos hj, if_pos (by omega)]
      exact class_congr (by omega) rfl
    · rw [if_neg hj, if_neg (by omega)]
  · rw [if_neg hi]
    refine Eq.trans ?_ (map_zero _).symm
    split_ifs with hj
    · refine (class_eq_zero_iff _ _).2 (Ideal.pow_le_pow_right ?_ (hP 0 (Q.1 a) ?_))
      · omega
      · rw [pow_zero, Ideal.one_eq_top]
        trivial
    · rfl

end DiffOp

end ComplementaryLemmas
