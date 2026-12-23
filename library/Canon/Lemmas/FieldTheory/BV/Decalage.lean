/-
Local L∞ algebras with alternating brackets of degree `2 - k`.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Basic

/-!
# Local L∞ algebras with alternating brackets

`BVTheory.LInfinityTheory` records a local L∞ algebra `ℒ` with an invariant pairing on the fields
`ℰ = ℒ[1]`, after décalage.  Costello and Gwilliam define it on `ℒ`: by alternating polydifferential
operators `ℓ k` of degree `2 - k` with the Jacobi rules, and by a symmetric pairing of degree `-3`
for which they are invariant.  This file writes their definition out and proves that it is the
same.

## Main definitions

* `BVTheory.IsAlternatingTheory`: the definition of Costello and Gwilliam.

## Main results

* `BVTheory.isAlternatingTheory_iff`: it is `BVTheory.LInfinityTheory` after décalage.
* `BVTheory.isSymmetric_liePairing_iff`: symmetric pairings of degree `-3` on `ℒ` are antisymmetric
  pairings of degree `-1` on `ℰ`.
-/

open scoped Manifold ContDiff
open MeasureTheory Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l : ℕ}

/-! ### The definition of Costello and Gwilliam -/

/-- The degree in `ℒ = ℰ[-1]` of a basis vector of the fields `ℰ`. -/
def lieDegree (E : FieldBundle n M) (a : Fin E.size) : ℤ :=
  E.degree a + 1

/-- The sign of a permutation of the factors of a product in the exterior algebra of `ℒ`: two
elements of degrees `p` and `q` change places with the sign `-(-1)^(p q)`. -/
def alternatingSign (π : Equiv.Perm (Fin k)) (α : Fin k → Fin E.size) : ℝ :=
  ∏ i : Fin k, ∏ j : Fin k,
    if i < j ∧ π j < π i then -(-1 : ℝ) ^ (lieDegree E (α (π i)) * lieDegree E (α (π j))) else 1

/-- The permutation of the factors of an array on `ℒ` with the signs of the exterior algebra: the
`j`-th factor goes to place `π j`. -/
def alternate (π : Equiv.Perm (Fin k)) (s : Kernel E k) : Kernel E k :=
  fun x α => alternatingSign π α * s (x ∘ π) (α ∘ π)

/-- The left hand side of the `m`-th Jacobi rule of the operators `ℓ`: the sum of
`(-1)^k ± ℓ (ℓ (x_{i_1}, …, x_{i_k}), x_{j_1}, …, x_{j_l})` over the ways to choose `k` of the `m`
arguments. -/
def jacobiator (ℓ : (k : ℕ) → MultiOp E k) (m : ℕ) : MultiOp E m :=
  fun s => ∑ p : antidiagonal m, (-1 : ℝ) ^ p.1.1 • ∑ π ∈ shuffles p.1.1 p.1.2, ℓ (1 + p.1.2)
    (applyFirst (ℓ p.1.1) (alternate π (castKernel (Finset.mem_antidiagonal.mp p.2).symm s)))

/-- The pairing `⟨x, y⟩ = (-1)^|x| ω(x, y)` on `ℒ` that belongs to a pairing `ω` on `ℰ`. -/
def liePairing (E : FieldBundle n M) (om : M → Matrix (Fin E.size) (Fin E.size) ℝ) (x : M) :
    Matrix (Fin E.size) (Fin E.size) ℝ :=
  .of fun a b => (-1 : ℝ) ^ lieDegree E a * om x a b

/-- The operators `ℓ` make `ℒ = ℰ[-1]` an elliptic local L∞ algebra with an invariant pairing, in
the words of Costello and Gwilliam: they are alternating polydifferential operators of degree
`2 - k` that satisfy the Jacobi rules, `ℓ 1` makes an elliptic complex, and
`⟨ℓ k (x_1, …, x_k), x_{k+1}⟩` is graded antisymmetric on compactly supported sections. -/
structure IsAlternatingTheory [MeasurableSpace M] (P : PairedBundle n M)
    (ℓ : (k : ℕ) → MultiOp P.bundle k) : Prop where
  op_zero : ℓ 0 = 0
  isPolyDifferentialOperator k : IsPolyDifferentialOperator (ℓ k)
  /-- The arguments are sections of `ℒ`. -/
  op_projectKernel k s (hs : IsSmoothKernel s) : ℓ k (P.bundle.projectKernel s) = ℓ k s
  /-- The values are sections of `ℒ`. -/
  projectField_op k s (hs : IsSmoothKernel s) : P.bundle.projectField (ℓ k s) = ℓ k s
  /-- The degree is `2 - k`. -/
  op_eq_zero k (s : Kernel P.bundle k) (hs : IsSmoothKernel s) x a
    (h : ∀ y α, ∑ i, lieDegree P.bundle (α i) + (2 - k) = lieDegree P.bundle a → s y α = 0) :
    ℓ k s x a = 0
  op_alternate k (π : Equiv.Perm (Fin k)) s (hs : IsSmoothKernel s) : ℓ k (alternate π s) = ℓ k s
  jacobiator_eq_zero m s (hs : IsSmoothKernel s) : jacobiator ℓ m s = 0
  isEllipticComplex : IsEllipticComplex (ℓ 1).toFieldOp
  pairing_alternate k (π : Equiv.Perm (Fin (k + 1))) s (hs : IsTestKernel s) :
    pairingFunctional P.density (liePairing _ P.pairing) (ℓ k) (alternate π s) =
      pairingFunctional P.density (liePairing _ P.pairing) (ℓ k) s

/-! ### Signs -/

/-- A letter takes part in as many inversions as it moves by, up to an even number. -/
theorem prod_inversions (π : Equiv.Perm (Fin k)) (μ : Fin k → ℤ) :
    (∏ i, ∏ j, if i < j ∧ π j < π i then (-1 : ℝ) ^ (μ i + μ j) else 1) =
      (-1) ^ ∑ i : Fin k, (((i : ℕ) : ℤ) + (π i : ℕ)) * μ i := by
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  have h1 : (∏ i, ∏ j, if i < j ∧ π j < π i then (-1 : ℝ) ^ (μ i + μ j) else 1) =
      ∏ i, ∏ j, (if i < j ∧ π j < π i then (-1 : ℝ) ^ μ i else 1) *
        if j < i ∧ π i < π j then (-1 : ℝ) ^ μ i else 1 := by
    simp only [prod_mul_distrib]
    rw [prod_comm (f := fun i j => if j < i ∧ π i < π j then (-1 : ℝ) ^ μ i else 1),
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    split_ifs <;> simp [zpow_add₀ hne]
  have h2 (i : Fin k) : #{j | i < j ∧ π j < π i} + #{j | j < i ∧ π i < π j} +
      2 * #{j | j < i ∧ π j < π i} = (i : ℕ) + π i := by
    have ha : #{j | j < i ∧ π j < π i} + #{j | j < i ∧ π i < π j} = (i : ℕ) := by
      rw [← card_union_of_disjoint (disjoint_filter.2 fun j _ h h' => h.2.asymm h'.2)]
      refine Eq.trans (congrArg card (ext fun j => ?_)) (Fin.card_Iio i)
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_Iio, ← and_or_left,
        and_iff_left_iff_imp]
      exact fun h => lt_or_gt_of_ne (π.injective.ne h.ne)
    have hb : #{j | j < i ∧ π j < π i} + #{j | i < j ∧ π j < π i} = (π i : ℕ) := by
      rw [← card_union_of_disjoint (disjoint_filter.2 fun j _ h h' => h.1.asymm h'.1)]
      refine Eq.trans (card_equiv π fun j => ?_) (Fin.card_Iio (π i))
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_Iio, ← or_and_right,
        and_iff_right_iff_imp]
      exact fun h => lt_or_gt_of_ne (ne_of_apply_ne π h.ne)
    omega
  rw [h1, neg_one_zpow_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_mul_distrib, prod_ite, prod_ite, prod_const_one, prod_const_one, prod_const, prod_const,
    mul_one, mul_one, ← pow_add, ← Nat.cast_add, ← h2 i, Nat.cast_add, add_mul, zpow_add₀ hne,
    mul_comm (Nat.cast _) (μ i), zpow_mul, zpow_natCast, Nat.cast_mul, mul_assoc, zpow_mul]
  simp

/-- The sign of the décalage: every factor passes the later shifts. -/
def shiftSign (α : Fin k → Fin E.size) : ℝ :=
  (-1) ^ ∑ i : Fin k, ((k : ℤ) - 1 - (i : ℕ)) * E.degree (α i)

/-- The signs of the exterior algebra of `ℒ` and of the symmetric algebra of `ℰ` differ by the
décalage. -/
theorem shiftSign_mul_koszulSign (π : Equiv.Perm (Fin k)) (α : Fin k → Fin E.size) :
    shiftSign α * koszulSign π α = alternatingSign π α * shiftSign (α ∘ π) := by
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h1 : alternatingSign π α * koszulSign π α = shiftSign α * shiftSign (α ∘ π) := by
    rw [shiftSign, shiftSign, ← Equiv.sum_comp π fun i => ((k : ℤ) - 1 - (i : ℕ)) * E.degree (α i),
      neg_one_zpow_mul, ← sum_add_distrib]
    refine Eq.trans ?_ ((prod_inversions π fun i => E.degree (α (π i))).trans
      (neg_one_zpow_congr ?_))
    · simp only [alternatingSign, koszulSign, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
      split_ifs
      · rw [neg_mul, neg_one_zpow_mul, ← neg_one_mul, ← zpow_one_add₀ hne]
        refine neg_one_zpow_congr ?_
        simp only [lieDegree]
        push_cast
        linear_combination (E.degree (α (π i)) * E.degree (α (π j)) + 1 : ZMod 2) * h2
      · rw [mul_one]
    · push_cast
      refine sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply]
      linear_combination ((i : ℕ) + (π i : ℕ) - k + 1 : ZMod 2) * E.degree (α (π i)) * h2
  have h3 : koszulSign π α * koszulSign π α = 1 := by
    simp only [koszulSign, ← prod_mul_distrib]
    refine prod_eq_one fun i _ => prod_eq_one fun j _ => ?_
    split_ifs
    exacts [neg_one_zpow_mul_self _, mul_one 1]
  have h4 : shiftSign (α ∘ π) * shiftSign (α ∘ π) = 1 := neg_one_zpow_mul_self _
  linear_combination -koszulSign π α * shiftSign (α ∘ π) * h1 +
    alternatingSign π α * shiftSign (α ∘ π) * h3 - shiftSign α * koszulSign π α * h4

/-- The sign of the décalage for two blocks. -/
theorem shiftSign_append (α : Fin k → Fin E.size) (β : Fin l → Fin E.size) :
    shiftSign (Fin.append α β) = shiftSign β * ((-1) ^ (l * E.wordDegree α) * shiftSign α) := by
  rw [shiftSign, shiftSign, shiftSign, neg_one_zpow_mul, neg_one_zpow_mul, Fin.sum_univ_add,
    FieldBundle.wordDegree, mul_sum, ← sum_add_distrib, add_comm]
  congr 2
  · refine sum_congr rfl fun i _ => ?_
    rw [Fin.append_right, Fin.val_natAdd]
    push_cast
    ring
  · refine sum_congr rfl fun i _ => ?_
    rw [Fin.append_left, Fin.val_castAdd]
    push_cast
    ring

/-- Symmetric pairings of degree `-3` on `ℒ` are antisymmetric pairings of degree `-1` on `ℰ`. -/
theorem isSymmetric_liePairing_iff (om : M → Matrix (Fin E.size) (Fin E.size) ℝ) (x : M) :
    ((∀ a b, lieDegree E a + lieDegree E b ≠ 3 → liePairing E om x a b = 0) ∧
        ∀ a b, liePairing E om x b a =
          (-1 : ℝ) ^ (lieDegree E a * lieDegree E b) * liePairing E om x a b) ↔
      (∀ a b, E.degree a + E.degree b ≠ 1 → om x a b = 0) ∧
        ∀ a b, om x b a = -((-1 : ℝ) ^ (E.degree a * E.degree b) * om x a b) := by
  have hne (a : ℤ) : (-1 : ℝ) ^ a ≠ 0 := zpow_ne_zero _ (by norm_num)
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp only [liePairing, Matrix.of_apply, mul_eq_zero, hne, false_or]
  refine and_congr (forall₂_congr fun a b => imp_congr_left (not_congr ?_))
    (forall₂_congr fun a b => ?_)
  · simp only [lieDegree]
    omega
  · have h3 : (-1 : ℝ) ^ lieDegree E b * ((-1) ^ (lieDegree E a * lieDegree E b) *
        (-1) ^ lieDegree E a) = -(-1) ^ (E.degree a * E.degree b) := by
      rw [neg_one_zpow_mul, neg_one_zpow_mul, ← neg_one_mul ((-1 : ℝ) ^ (_ : ℤ)),
        ← zpow_one_add₀ (by norm_num)]
      refine neg_one_zpow_congr ?_
      simp only [lieDegree]
      push_cast
      linear_combination (E.degree a + E.degree b + 1 : ZMod 2) * h2
    have h4 := neg_one_zpow_mul_self (lieDegree E b)
    constructor <;> intro h
    · linear_combination (-1 : ℝ) ^ lieDegree E b * h + om x a b * h3 - om x b a * h4
    · linear_combination (-1 : ℝ) ^ lieDegree E b * h - (-1 : ℝ) ^ lieDegree E b * om x a b * h3 +
        (-1) ^ (lieDegree E a * lieDegree E b) * (-1) ^ lieDegree E a * om x a b * h4

/-! ### Décalage -/

/-- The décalage of arrays, from `ℒ = ℰ[-1]` to `ℰ` and back. -/
def decalage (s : Kernel E k) : Kernel E k :=
  fun x α => shiftSign α * s x α

/-- The décalage is an involution. -/
theorem decalage_decalage (s : Kernel E k) : decalage (decalage s) = s :=
  funext fun x => funext fun α => by
    rw [decalage, decalage, ← mul_assoc, shiftSign, neg_one_zpow_mul_self, one_mul]

/-- The décalage turns graded symmetric into graded antisymmetric. -/
theorem decalage_reindex (π : Equiv.Perm (Fin k)) (s : Kernel E k) :
    decalage (reindex π s) = alternate π (decalage s) :=
  funext fun x => funext fun α => by
    rw [decalage, reindex, alternate, decalage, ← mul_assoc, shiftSign_mul_koszulSign, mul_assoc]

/-- The décalage commutes with changing the length. -/
theorem decalage_castKernel (h : k = l) (s : Kernel E k) :
    decalage (castKernel h s) = castKernel h (decalage s) := by
  subst h
  rfl

/-- The décalage commutes with the projection to the sections of the bundle. -/
theorem decalage_projectKernel (s : Kernel E k) :
    decalage (E.projectKernel s) = E.projectKernel (decalage s) := by
  funext x α
  simp only [decalage, FieldBundle.projectKernel, mul_sum]
  refine sum_congr rfl fun β _ => ?_
  by_cases h : ∀ i, E.degree (α i) = E.degree (β i)
  · simp only [shiftSign, h]
    ring
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [prod_eq_zero (mem_univ i) (E.proj_eq_zero _ _ _ hi)]
    ring

/-- The décalage keeps smoothness. -/
theorem IsSmoothKernel.decalage {s : Kernel E k} (hs : IsSmoothKernel s) :
    IsSmoothKernel (decalage s) :=
  contMDiff_pi_space.2 fun α => contMDiff_const.mul (contMDiff_pi_space.1 hs α)

/-- The décalage keeps test kernels. -/
theorem IsTestKernel.decalage {s : Kernel E k} (hs : IsTestKernel s) : IsTestKernel (decalage s) :=
  ⟨hs.1.decalage, hs.2.mono fun x hx h => hx (funext fun α => by simp [BVTheory.decalage, h])⟩

/-- The operator has degree one on `ℰ`: a component of its value depends only on the words of the
degree before. -/
def HasDegreeOne (B : MultiOp E k) : Prop :=
  ∀ s, IsSmoothKernel s → ∀ x a, (∀ y α, E.wordDegree α + 1 = E.degree a → s y α = 0) → B s x a = 0

namespace IsPolyDifferentialOperator

variable {B : MultiOp E k} (hB : IsPolyDifferentialOperator B)
include hB

/-- The décalage of a polydifferential operator is one. -/
theorem comp_decalage : IsPolyDifferentialOperator fun s : Kernel E k => B (decalage s) := by
  intro x
  obtain ⟨D, ⟨r, hD⟩, hBD⟩ := hB x
  have hadd (u v : Kernel E k) : decalage (u + v) = decalage u + decalage v :=
    funext fun x => funext fun α => mul_add ..
  have hsmul (f : (Fin k → M) → ℝ) (u : Kernel E k) : decalage (f • u) = f • decalage u :=
    funext fun x => funext fun α => mul_left_comm ..
  have hcomm (fs : List ((Fin k → M) → ℝ)) (u : Kernel E k) :
      iteratedCommutator fs (fun s => D (decalage s)) u =
        iteratedCommutator fs D (decalage u) := by
    induction fs generalizing u with
    | nil => rfl
    | cons f fs ih => exact congrArg₂ (· - f • ·) ((ih _).trans (by rw [hsmul]; rfl)) (ih u)
  exact ⟨fun s => D (decalage s), ⟨r,
    { contMDiff_apply := fun u hu => hD.contMDiff_apply _ (IsSmoothKernel.decalage hu)
      map_add := fun u v hu hv => by
        rw [hadd, hD.map_add _ _ (IsSmoothKernel.decalage hu) (IsSmoothKernel.decalage hv)]
      map_smul := fun c u hu =>
        (congrArg D (hsmul (fun _ => c) u)).trans (hD.map_smul c _ (IsSmoothKernel.decalage hu))
      iteratedCommutator_eq_zero := fun fs h hf u hu => (hcomm fs u).trans
        (hD.iteratedCommutator_eq_zero fs h hf _ (IsSmoothKernel.decalage hu)) }⟩,
    hBD.mono fun z hz s hs => hz _ hs.decalage⟩

/-- An operator of degree one passes a twist. -/
theorem apply_degreeTwist (hdeg : HasDegreeOne B) (e : ℤ) {s : Kernel E k} (hs : IsSmoothKernel s)
    (x : M) (a : Fin E.size) :
    B (degreeTwist e s) x a = (-1) ^ (e * (E.degree a - 1)) * B s x a := by
  set c : ℝ := (-1) ^ (e * (E.degree a - 1))
  have h := congrFun (congrFun (hB.map_add ((hs.degreeTwist e).add (hs.const_smul (-c)))
    (hs.const_smul c)) x) a
  rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero] at h
  rw [h, Pi.add_apply, Pi.add_apply, hB.map_smul c hs, hdeg _ ((hs.degreeTwist e).add
    (hs.const_smul (-c))) x a fun y α hα => ?_, zero_add]
  · rfl
  · simp [degreeTwist, c, show E.wordDegree α = E.degree a - 1 by omega]

/-- The décalage of an operator in the first places. -/
theorem decalage_applyFirst (hdeg : HasDegreeOne B) {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    decalage (applyFirst (fun v => B (decalage v)) s) =
      (-1 : ℝ) ^ l • applyFirst B (decalage s) := by
  funext y γ
  have h1 : firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) (decalage s) =
      shiftSign (γ ∘ Fin.natAdd 1) • degreeTwist l
        (decalage (firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) s)) := by
    funext x α
    simp only [firstSlice, decalage, degreeTwist, Pi.smul_apply, smul_eq_mul, shiftSign_append]
    ring
  have h2 : shiftSign γ = (-1) ^ l * (shiftSign (γ ∘ Fin.natAdd 1) *
      (-1) ^ (l * (E.degree (γ (Fin.castAdd l 0)) - 1))) := by
    conv_lhs => rw [← Fin.append_castAdd_natAdd (f := γ)]
    rw [shiftSign_append, show E.wordDegree (fun i => γ (Fin.castAdd l i)) =
      E.degree (γ (Fin.castAdd l 0)) from Fin.sum_univ_one _,
      show shiftSign (fun i => γ (Fin.castAdd l i)) = 1 by simp [shiftSign], mul_one,
      mul_left_comm, ← zpow_natCast, neg_one_zpow_mul]
    congr 2
    ring
  have hs' := (hs.firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1)).decalage
  rw [decalage, Pi.smul_apply, Pi.smul_apply, applyFirst_eq, applyFirst_eq, h1,
    hB.map_smul _ (hs'.degreeTwist l), Pi.smul_apply, Pi.smul_apply,
    hB.apply_degreeTwist hdeg l hs', smul_eq_mul, smul_eq_mul, h2]
  ring

end IsPolyDifferentialOperator

/-- The square of the coderivation of the décalages is the Jacobi rule. -/
theorem coderivationSquare_comp_decalage [T2Space M] [IsManifold (𝓡 n) ∞ M]
    {ℓ : (k : ℕ) → MultiOp E k} (hℓ : ∀ k, IsPolyDifferentialOperator (ℓ k))
    (hdeg : ∀ k, HasDegreeOne (ℓ k)) {m : ℕ} {s : Kernel E m} (hs : IsSmoothKernel s) :
    coderivationSquare (fun k v => ℓ k (decalage v)) m s =
      (-1 : ℝ) ^ m • jacobiator ℓ m (decalage s) := by
  rw [coderivationSquare, jacobiator, smul_sum]
  refine sum_congr rfl fun p _ => ?_
  have hp := Finset.mem_antidiagonal.mp p.2
  rw [smul_smul, ← pow_add, show m + p.1.1 = p.1.2 + 2 * p.1.1 by omega, pow_add, pow_mul,
    neg_one_sq, one_pow, mul_one, smul_sum]
  refine sum_congr rfl fun π _ => ?_
  have hs' := (hs.castKernel hp.symm).reindex π
  rw [(hℓ _).decalage_applyFirst (hdeg _) hs', (hℓ _).map_smul _
    ((hℓ _).isSmoothKernel_applyFirst hs'.decalage), decalage_reindex, decalage_castKernel]

/-- The functional of a décalage and a pairing on `ℰ` is that of the operator and the pairing on
`ℒ`. -/
theorem pairingFunctional_comp_decalage [MeasurableSpace M] (μ : Measure M)
    (om : M → Matrix (Fin E.size) (Fin E.size) ℝ) {B : MultiOp E k}
    (hB : IsPolyDifferentialOperator B) (hdeg : HasDegreeOne B) {s : Kernel E (k + 1)}
    (hs : IsSmoothKernel s) :
    pairingFunctional μ om (fun v => B (decalage v)) s =
      pairingFunctional μ (liePairing E om) B (decalage s) := by
  refine integral_congr_ae (.of_forall fun x => sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => ?_)
  have h := congrFun (congrFun (hB.decalage_applyFirst hdeg hs) fun _ => x) (Fin.append ![a] ![b])
  have h1 : shiftSign (Fin.append ![a] ![b]) = (-1 : ℝ) ^ E.degree a := by
    rw [shiftSign_append]
    simp [shiftSign, FieldBundle.wordDegree]
  rw [decalage, h1, pow_one, Pi.smul_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [liePairing, Matrix.of_apply, lieDegree, zpow_add_one₀ (by norm_num)]
  linear_combination (-1 : ℝ) ^ E.degree a * om x a b * h - om x a b *
    applyFirst (fun v => B (decalage v)) s (fun _ => x) (Fin.append ![a] ![b]) *
      neg_one_zpow_mul_self (E.degree a)

/-- **The definition of Costello and Gwilliam is `BVTheory.LInfinityTheory`**: the operators `ℓ`
make `ℒ` a local L∞ algebra with an invariant pairing if and only if their décalages are the
brackets of a theory. -/
theorem isAlternatingTheory_iff [MeasurableSpace M] {P : PairedBundle n M}
    {ℓ : (k : ℕ) → MultiOp P.bundle k} :
    IsAlternatingTheory P ℓ ↔ ∃ T : LInfinityTheory n M, T.toPairedBundle = P ∧
      HEq T.bracket fun k (s : Kernel P.bundle k) => ℓ k (decalage s) := by
  have := P.isManifold
  have := P.t2Space
  have h1 (f : MultiOp P.bundle 1) : (fun s : Kernel P.bundle 1 => f (decalage s)) = f :=
    funext fun s => congrArg f (funext fun x => funext fun α => by simp [decalage, shiftSign])
  have h2 {k : ℕ} (α : Fin k → Fin P.bundle.size) (a : Fin P.bundle.size) :
      ∑ i, lieDegree P.bundle (α i) + (2 - k) = lieDegree P.bundle a ↔
        P.bundle.wordDegree α + 1 = P.bundle.degree a := by
    simp only [lieDegree, FieldBundle.wordDegree, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have hdeg (k : ℕ) : HasDegreeOne (ℓ k) := fun s hs x a h0 =>
      h.op_eq_zero k s hs x a fun y α hα => h0 y α ((h2 α a).1 hα)
    exact ⟨{
      toPairedBundle := P
      bracket := fun k s => ℓ k (decalage s)
      bracket_zero := funext fun s => congrFun h.op_zero _
      isPolyDifferentialOperator := fun k => (h.isPolyDifferentialOperator k).comp_decalage
      bracket_projectKernel := fun k s hs => by
        rw [decalage_projectKernel, h.op_projectKernel k _ hs.decalage]
      projectField_bracket := fun k s hs => h.projectField_op k _ hs.decalage
      bracket_eq_zero := fun k s hs x a h0 => hdeg k _ hs.decalage x a fun y α hα => by
        rw [decalage, h0 y α hα, mul_zero]
      bracket_reindex := fun k π s hs => by
        rw [decalage_reindex, h.op_alternate k π _ hs.decalage]
      coderivationSquare_eq_zero := fun m s hs => by
        rw [coderivationSquare_comp_decalage h.isPolyDifferentialOperator hdeg hs,
          h.jacobiator_eq_zero m _ hs.decalage, smul_zero]
      isEllipticComplex := (h1 (ℓ 1)).symm ▸ h.isEllipticComplex
      isSymmetric_pairing := fun k π s hs => by
        rw [pairingFunctional_comp_decalage _ _ (h.isPolyDifferentialOperator k) (hdeg k)
          (hs.1.reindex π), decalage_reindex, h.pairing_alternate k π _ hs.decalage,
          pairingFunctional_comp_decalage _ _ (h.isPolyDifferentialOperator k) (hdeg k) hs.1] },
      rfl, HEq.rfl⟩
  · rintro ⟨T, rfl, hT⟩
    obtain rfl : ℓ = fun k s => T.bracket k (decalage s) := funext fun k => funext fun s => by
      rw [eq_of_heq hT]
      exact congrArg (ℓ k) (decalage_decalage s).symm
    have hpoly (k : ℕ) := (T.isPolyDifferentialOperator k).comp_decalage
    have hdeg (k : ℕ) : HasDegreeOne fun s : Kernel T.bundle k => T.bracket k (decalage s) :=
      fun s hs x a h0 => T.bracket_eq_zero k _ hs.decalage x a fun y α hα => by
        rw [decalage, h0 y α hα, mul_zero]
    have h3 {k : ℕ} (π : Equiv.Perm (Fin k)) (s : Kernel T.bundle k) :
        decalage (alternate π s) = reindex π (decalage s) := by
      rw [← decalage_decalage (reindex π (decalage s)), decalage_reindex, decalage_decalage]
    have h4 (k : ℕ) {s : Kernel T.bundle (k + 1)} (hs : IsSmoothKernel s) :=
      pairingFunctional_comp_decalage T.density T.pairing (hpoly k) (hdeg k) hs.decalage
    simp only [decalage_decalage] at h4
    exact {
      op_zero := funext fun s => congrFun T.bracket_zero _
      isPolyDifferentialOperator := hpoly
      op_projectKernel := fun k s hs => by
        rw [decalage_projectKernel, T.bracket_projectKernel k _ hs.decalage]
      projectField_op := fun k s hs => T.projectField_bracket k _ hs.decalage
      op_eq_zero := fun k s hs x a h0 => hdeg k s hs x a fun y α hα => h0 y α ((h2 α a).2 hα)
      op_alternate := fun k π s hs => by rw [h3, T.bracket_reindex k π _ hs.decalage]
      jacobiator_eq_zero := fun m s hs => by
        have h := coderivationSquare_comp_decalage hpoly hdeg hs.decalage
        simp only [decalage_decalage] at h
        exact (smul_eq_zero_iff_right (by simp)).1
          (h.symm.trans (T.coderivationSquare_eq_zero m _ hs.decalage))
      isEllipticComplex := (h1 (T.bracket 1)).symm ▸ T.isEllipticComplex
      pairing_alternate := fun k π s hs => by
        have hs' : IsSmoothKernel (alternate π s) := by
          rw [← decalage_decalage s, ← decalage_reindex]
          exact (hs.1.decalage.reindex π).decalage
        rw [← h4 k hs', ← h4 k hs.1, h3]
        exact T.isSymmetric_pairing k π _ hs.decalage }

end BVTheory
