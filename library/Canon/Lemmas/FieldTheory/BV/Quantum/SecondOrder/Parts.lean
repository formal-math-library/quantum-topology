/-
The parts by blocks of contractions of products.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Blocks

/-!
# The parts of a contraction of a product

In a contraction of a product the two arguments of the kernel go both to the first factor, both
to the second or one to each.  In a cross contraction of a product with a third functional one
goes to the third and the other to one of the first two.  These are the parts of a sum over all
permutations, which are here expressed by products, contractions and cross contractions.

## Main results

* `BVTheory.contract_mulTerm`, `BVTheory.leftPart_eq`, `BVTheory.rightPart_eq`,
  `BVTheory.crossPart_eq`: the contraction of a product.
* `BVTheory.crossContract_mulTerm`, `BVTheory.lastPart_eq`, `BVTheory.outerPart_eq`: the cross
  contraction of a product.
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {a b c k l m : ℕ} {U V W : Set M} {f g g' e : ℤ} {K : Kernel E 2}

/-- The sum of the parts of the pairs inside a block. -/
def innerSum {N r : ℕ} (h : 2 + m = N) (φ : Equiv.Perm (Fin N) → ℝ) (ι : Fin r → Fin N) : ℝ :=
  ∑ i, ∑ j, pairPart h φ (ι i) (ι j)

/-- The sum of the parts of the pairs with one place in each of two blocks. -/
def betweenSum {N r s : ℕ} (h : 2 + m = N) (φ : Equiv.Perm (Fin N) → ℝ) (ι : Fin r → Fin N)
    (κ : Fin s → Fin N) : ℝ :=
  ∑ i, ∑ j, (pairPart h φ (ι i) (κ j) + pairPart h φ (κ j) (ι i))

/-- The part of the pairs inside the first factor. -/
def leftPart (K : Kernel E 2) (F : Functional E a) (G : Functional E b) (w : Kernel E m) : ℝ :=
  if h : 2 + m = a + b then (2 * ((a.factorial * b.factorial : ℕ) : ℝ))⁻¹ *
    innerSum h (pairTerm h K (tensor F G) w) (Fin.castAdd b) else 0

/-- The part of the pairs inside the second factor. -/
def rightPart (K : Kernel E 2) (F : Functional E a) (G : Functional E b) (w : Kernel E m) : ℝ :=
  if h : 2 + m = a + b then (2 * ((a.factorial * b.factorial : ℕ) : ℝ))⁻¹ *
    innerSum h (pairTerm h K (tensor F G) w) (Fin.natAdd a) else 0

/-- The part of the pairs with one place in each factor. -/
def crossPart (K : Kernel E 2) (F : Functional E a) (G : Functional E b) (w : Kernel E m) : ℝ :=
  if h : 2 + m = a + b then (2 * ((a.factorial * b.factorial : ℕ) : ℝ))⁻¹ *
    betweenSum h (pairTerm h K (tensor F G) w) (Fin.castAdd b) (Fin.natAdd a) else 0

/-- The part of the pairs with one place in each of the last two of three factors. -/
def lastPart (K : Kernel E 2) (F : Functional E a) (G : Functional E b) (H : Functional E c)
    (w : Kernel E m) : ℝ :=
  if h : 2 + m = a + b + c then (2 * ((a.factorial * b.factorial * c.factorial : ℕ) : ℝ))⁻¹ *
    betweenSum h (pairTerm h K (tensor (tensor F G) H) w)
      (fun i => Fin.castAdd c (Fin.natAdd a i)) (Fin.natAdd (a + b)) else 0

/-- The part of the pairs with one place in each of the outer two of three factors. -/
def outerPart (K : Kernel E 2) (F : Functional E a) (G : Functional E b) (H : Functional E c)
    (w : Kernel E m) : ℝ :=
  if h : 2 + m = a + b + c then (2 * ((a.factorial * b.factorial * c.factorial : ℕ) : ℝ))⁻¹ *
    betweenSum h (pairTerm h K (tensor (tensor F G) H) w)
      (fun i => Fin.castAdd c (Fin.castAdd b i)) (Fin.natAdd (a + b)) else 0

/-- A single place holds no pair. -/
theorem innerSum_eq_zero {N r : ℕ} (h : 2 + m = N) (φ : Equiv.Perm (Fin N) → ℝ)
    (ι : Fin r → Fin N) (hr : r < 2) : innerSum h φ ι = 0 :=
  Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    rw [show i = j from Fin.ext (by omega), pairPart_self]

/-- An empty block holds no pair. -/
theorem betweenSum_eq_zero {N r s : ℕ} (h : 2 + m = N) (φ : Equiv.Perm (Fin N) → ℝ)
    (ι : Fin r → Fin N) (κ : Fin s → Fin N) (hrs : r = 0 ∨ s = 0) : betweenSum h φ ι κ = 0 := by
  rcases hrs with rfl | rfl <;> simp [betweenSum]

/-- The left part needs two places in the first factor. -/
theorem leftPart_eq_zero (F : Functional E a) (G : Functional E b) (w : Kernel E m) (ha : a < 2) :
    leftPart K F G w = 0 := by
  simp only [leftPart, innerSum_eq_zero _ _ _ ha, mul_zero, dite_eq_ite, ite_self]

/-- The right part needs two places in the second factor. -/
theorem rightPart_eq_zero (F : Functional E a) (G : Functional E b) (w : Kernel E m) (hb : b < 2) :
    rightPart K F G w = 0 := by
  simp only [rightPart, innerSum_eq_zero _ _ _ hb, mul_zero, dite_eq_ite, ite_self]

/-- The cross part needs a place in each factor. -/
theorem crossPart_eq_zero (F : Functional E a) (G : Functional E b) (w : Kernel E m)
    (h : a = 0 ∨ b = 0) : crossPart K F G w = 0 := by
  simp only [crossPart, betweenSum_eq_zero _ _ _ _ h, mul_zero, dite_eq_ite, ite_self]

/-- The last part needs a place in each of the last two factors. -/
theorem lastPart_eq_zero (F : Functional E a) (G : Functional E b) (H : Functional E c)
    (w : Kernel E m) (h : b = 0 ∨ c = 0) : lastPart K F G H w = 0 := by
  simp only [lastPart, betweenSum_eq_zero _ _ _ _ h, mul_zero, dite_eq_ite, ite_self]

/-- The outer part needs a place in each of the outer factors. -/
theorem outerPart_eq_zero (F : Functional E a) (G : Functional E b) (H : Functional E c)
    (w : Kernel E m) (h : a = 0 ∨ c = 0) : outerPart K F G H w = 0 := by
  simp only [outerPart, betweenSum_eq_zero _ _ _ _ h, mul_zero, dite_eq_ite, ite_self]

variable [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- **The contraction of a product of coefficients** is the sum of its three parts. -/
theorem contract_mulTerm (hK : IsSmoothKernel K) {F : Functional E a} {G : Functional E b}
    (hF : F ∈ observableTerms E a U f) (hG : G ∈ observableTerms E b V g) {w : Kernel E m}
    (hw : IsSmoothKernel w) (h : 2 + m = a + b) :
    contract K (mulTerm (2 + m) F G) w =
      leftPart K F G w + rightPart K F G w + crossPart K F G w := by
  have hsum : mulTerm (2 + m) F G (insertKernel K w) = ((a.factorial * b.factorial : ℕ) : ℝ)⁻¹ *
      ∑ i, ∑ j, pairPart h (pairTerm h K (tensor F G) w) i j := by
    rw [mulTerm, dif_pos h.symm, onSmooth_apply _ (hK.insertKernel hw)]
    show shuffleProduct F G (castKernel h (insertKernel K w)) = _
    rw [shuffleProduct, sum_shuffles_eq_inv_mul
      (fun ρ => tensor F G (reindex ρ (castKernel h (insertKernel K w)))) fun σ τ ρ => by
        rw [← reindex_reindex]
        exact tensor_reindex_blockPerm hF.1 hF.2.1.isCompact_distSupport hG.1
          hG.2.1.isCompact_distSupport hF.2.2.1 hG.2.2.1 σ τ ((hK.insertCast hw h).reindex ρ)]
    have h1 := sum_pairPart h (pairTerm h K (tensor F G) w) fun _ _ => 1
    simp only [one_mul] at h1
    rw [← h1]
    rfl
  simp only [contract, hsum, leftPart, rightPart, crossPart, dif_pos h, innerSum, betweenSum,
    Fin.sum_univ_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin a))) (t := (Finset.univ : Finset (Fin b)))
    (f := fun i j => pairPart h (pairTerm h K (tensor F G) w) (Fin.natAdd a j) (Fin.castAdd b i))]
  field_simp
  ring

/-- **The left part** is the product of the contraction of the first factor with the second. -/
theorem leftPart_eq (hK : IsSmoothKernel K) (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0)
    {F : Functional E (2 + k)} {G : Functional E l} (hF : F ∈ observableTerms E (2 + k) U f)
    (hG : G ∈ observableTerms E l V g) {w : Kernel E m} (hw : IsSmoothKernel w) (hm : k + l = m) :
    leftPart K F G w = (-1 : ℝ) ^ (e * g) * mulTerm m (onSmooth (contract K F)) G w := by
  subst hm
  have h : 2 + (k + l) = 2 + k + l := by omega
  have hinv : ∀ (π : Equiv.Perm (Fin (2 + k))) i j,
      pairPart h (pairTerm h K (tensor F G) w) (Fin.castAdd l (π i)) (Fin.castAdd l (π j)) =
        pairPart h (pairTerm h K (tensor F G) w) (Fin.castAdd l i) (Fin.castAdd l j) := by
    intro π i j
    rw [← blockPerm_castAdd π (1 : Equiv.Perm (Fin l)) i,
      ← blockPerm_castAdd π (1 : Equiv.Perm (Fin l)) j]
    refine pairPart_apply h (fun ρ => ?_) _ _
    rw [pairTerm, ← reindex_reindex]
    exact tensor_reindex_blockPerm hF.1 hF.2.1.isCompact_distSupport hG.1
      hG.2.1.isCompact_distSupport hF.2.2.1 hG.2.2.1 π 1 ((hK.insertCast hw h).reindex ρ)
  have hS := sum_pairPart_of_invariant h rfl _ (Fin.castAdd l) hinv
  have hP := contractShuffle_eq_pairPart h hK hKe hF hG hw
  have e0 : ∀ a : Fin 2, Fin.castAdd l (frontPlace (rfl : 2 + k = 2 + k) a) = frontPlace h a :=
    fun a => Fin.ext rfl
  rw [e0, e0, hP] at hS
  simp only [leftPart, dif_pos h, innerSum]
  rw [mulTerm_add, onSmooth_apply _ hw]
  set S := ∑ i, ∑ j, pairPart h (pairTerm h K (tensor F G) w) (Fin.castAdd l i) (Fin.castAdd l j)
  set X := shuffleProduct (onSmooth (contract K F)) G w
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hS' : S = ((2 + k).factorial : ℝ) * (2 * ((l.factorial : ℝ) * X)) * (-1 : ℝ) ^ (e * g) := by
    apply mul_left_cancel₀ hk
    rw [hS]
    push_cast
    ring
  rw [hS']
  push_cast
  field_simp

/-- **The right part** is the product of the first factor with the contraction of the second. -/
theorem rightPart_eq (hK : IsSmoothKernel K) {F : Functional E k} {G : Functional E (2 + l)}
    (hF : F ∈ observableTerms E k U f) (hG : G ∈ observableTerms E (2 + l) V g)
    {w : Kernel E m} (hw : IsSmoothKernel w) (hm : k + l = m) :
    rightPart K F G w = mulTerm m F (onSmooth (contract K G)) w := by
  subst hm
  have h : 2 + (k + l) = k + (2 + l) := by omega
  have hinv : ∀ (π : Equiv.Perm (Fin (2 + l))) i j,
      pairPart h (pairTerm h K (tensor F G) w) (Fin.natAdd k (π i)) (Fin.natAdd k (π j)) =
        pairPart h (pairTerm h K (tensor F G) w) (Fin.natAdd k i) (Fin.natAdd k j) := by
    intro π i j
    rw [← blockPerm_natAdd (1 : Equiv.Perm (Fin k)) π i,
      ← blockPerm_natAdd (1 : Equiv.Perm (Fin k)) π j]
    refine pairPart_apply h (fun ρ => ?_) _ _
    rw [pairTerm, ← reindex_reindex]
    exact tensor_reindex_blockPerm hF.1 hF.2.1.isCompact_distSupport hG.1
      hG.2.1.isCompact_distSupport hF.2.2.1 hG.2.2.1 1 π ((hK.insertCast hw h).reindex ρ)
  have hS := sum_pairPart_of_invariant h rfl _ (Fin.natAdd k) hinv
  have hP := shuffleContract_eq_pairPart h hK hF hG hw
  have e0 : ∀ a : Fin 2, Fin.natAdd k (frontPlace (rfl : 2 + l = 2 + l) a) =
      Fin.natAdd k (Fin.castAdd l a) := fun a => rfl
  rw [e0, e0, hP] at hS
  simp only [rightPart, dif_pos h, innerSum]
  rw [mulTerm_add, onSmooth_apply _ hw]
  set S := ∑ i, ∑ j, pairPart h (pairTerm h K (tensor F G) w) (Fin.natAdd k i) (Fin.natAdd k j)
  set X := shuffleProduct F (onSmooth (contract K G)) w
  have hl : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 l.factorial_ne_zero
  have hS' : S = ((2 + l).factorial : ℝ) * (2 * ((k.factorial : ℝ) * X)) := by
    apply mul_left_cancel₀ hl
    rw [hS]
    push_cast
    ring
  rw [hS']
  push_cast
  field_simp

/-- **The cross part** is the cross contraction. -/
theorem crossPart_eq (hK : IsSmoothKernel K) {F : Functional E (1 + k)}
    {G : Functional E (1 + l)} (hF : F ∈ observableTerms E (1 + k) U f)
    (hG : G ∈ observableTerms E (1 + l) V g) {w : Kernel E m} (hw : IsSmoothKernel w)
    (hm : k + l = m) :
    crossPart K F G w = castFunctional hm (crossContract K F G) w := by
  subst hm
  show _ = crossContract K F G w
  rw [crossContract_eq_inv_mul_sum hK hF hG hw, sum_pairPart, sum_crossWeight,
    crossPart, dif_pos (two_add_add_eq k l)]
  rfl

omit [T2Space M] in
/-- The tensor product of a product term with a third functional. -/
theorem tensor_mulTerm_left {r : ℕ} (hab : a + b = r) (F : Functional E a) (G : Functional E b)
    {H : Functional E c} (hH : IsDistribution H) (hHc : IsCompact (distSupport H))
    {v : Kernel E (r + c)} (hv : IsSmoothKernel v) :
    tensor (mulTerm r F G) H v = ∑ σ ∈ shuffles a b, tensor (tensor F G) H
      (reindex (blockPerm σ 1) (castKernel (congrArg (· + c) hab.symm) v)) := by
  subst hab
  rw [tensor_apply, mulTerm_add, onSmooth_apply _ (isSmoothKernel_apply_tensorSlice hH hHc hv),
    shuffleProduct]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [castKernel_rfl, tensor_apply (tensor F G)]
  refine congrArg (tensor F G) (funext fun x => funext fun α => ?_)
  rw [tensorSlice_reindex_blockPerm, reindex_one,
    hH.map_smul _ _ ((isAdmissible_iff hHc).2 (hv.tensorSlice _ _))]
  rfl

/-- The number of shuffles. -/
theorem card_shuffles_mul (a b : ℕ) :
    (a.factorial * b.factorial : ℕ) * (shuffles a b).card = (a + b).factorial := by
  have h := sum_perm_eq_smul_sum_shuffles (k := a) (l := b) (fun _ => (1 : ℕ)) fun _ _ _ => rfl
  simpa [Fintype.card_perm] using h.symm

/-- **The cross contraction of a product of coefficients with a third** is the sum of its two
parts. -/
theorem crossContract_mulTerm (hK : IsSmoothKernel K) {F : Functional E a} {G : Functional E b}
    {H : Functional E (1 + l)} (hF : F ∈ observableTerms E a U f)
    (hG : G ∈ observableTerms E b V g) (hH : H ∈ observableTerms E (1 + l) W g')
    (hab : a + b = 1 + k) {w : Kernel E m} (hw : IsSmoothKernel w) (hm : k + l = m) :
    castFunctional hm (crossContract K (mulTerm (1 + k) F G) H) w =
      outerPart K F G H w + lastPart K F G H w := by
  classical
  subst hm
  show crossContract K (mulTerm (1 + k) F G) H w = _
  have hFG : mulTerm (1 + k) F G ∈ observableTerms E (1 + k) (U ∪ V) (f + g) :=
    mulTerm_mem (observableTerms_mono Set.subset_union_left hF)
      (observableTerms_mono Set.subset_union_right hG)
  have h := two_add_add_eq k l
  have h3 : 2 + (k + l) = a + b + (1 + l) := by omega
  set T := pairTerm h3 K (tensor (tensor F G) H) w
  set cw : Fin (a + b + (1 + l)) → Fin (a + b + (1 + l)) → ℝ := crossWeight (a + b)
  have key : ∑ ρ : Equiv.Perm (Fin (1 + k + (1 + l))),
      crossWeight (1 + k) (ρ (frontPlace h 0)) (ρ (frontPlace h 1)) *
        pairTerm h K (tensor (mulTerm (1 + k) F G) H) w ρ =
      ((shuffles a b).card : ℝ) *
        ∑ ρ, cw (ρ (frontPlace h3 0)) (ρ (frontPlace h3 1)) * T ρ := by
    rw [sum_perm_cast (show a + b + (1 + l) = 1 + k + (1 + l) by omega) _]
    set e : Equiv.Perm (Fin (a + b + (1 + l))) ≃ Equiv.Perm (Fin (1 + k + (1 + l))) :=
      (finCongr (show a + b + (1 + l) = 1 + k + (1 + l) by omega)).permCongr
    have hterm : ∀ ρ : Equiv.Perm (Fin (a + b + (1 + l))),
        crossWeight (1 + k) (e ρ (frontPlace h 0)) (e ρ (frontPlace h 1)) *
          pairTerm h K (tensor (mulTerm (1 + k) F G) H) w (e ρ) =
        ∑ σ ∈ shuffles a b, (fun ρ' : Equiv.Perm (Fin (a + b + (1 + l))) =>
          cw (ρ' (frontPlace h3 0)) (ρ' (frontPlace h3 1)) * T ρ') (blockPerm σ 1 * ρ) := by
      intro ρ
      rw [pairTerm, tensor_mulTerm_left hab F G hH.1 hH.2.1.isCompact_distSupport
        ((hK.insertCast hw h).reindex _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      show _ = cw _ _ * T _
      congr 1
      · simp only [cw, crossWeight, Equiv.Perm.mul_apply, val_blockPerm_lt, e,
          Equiv.permCongr_apply, finCongr_apply, Fin.val_cast, ← hab]
        rfl
      · rw [show T (blockPerm σ 1 * ρ) = tensor (tensor F G) H (reindex (blockPerm σ 1)
          (reindex ρ (castKernel h3 (insertKernel K w)))) by rw [reindex_reindex]; rfl]
        refine congrArg (fun v => tensor (tensor F G) H (reindex (blockPerm σ 1) v)) ?_
        have hc : ∀ {N N' : ℕ} (hN : 2 + (k + l) = N) (hN' : 2 + (k + l) = N') (hNN : N' = N)
            (ρ : Equiv.Perm (Fin N')),
            castKernel hNN.symm (reindex ((finCongr hNN).permCongr ρ)
              (castKernel hN (insertKernel K w))) =
              reindex ρ (castKernel hN' (insertKernel K w)) := by
          intro N N' hN hN' hNN ρ
          subst hNN
          rfl
        exact hc h h3 _ ρ
    rw [Finset.sum_congr rfl fun ρ _ => hterm ρ, Finset.sum_comm]
    refine (Finset.sum_congr rfl fun σ _ => Equiv.sum_comp (Equiv.mulLeft (blockPerm σ 1))
      fun ρ => cw (ρ (frontPlace h3 0)) (ρ (frontPlace h3 1)) * T ρ).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [crossContract_eq_inv_mul_sum hK hFG hH hw, key, sum_pairPart, sum_crossWeight,
    outerPart, lastPart, dif_pos h3, dif_pos h3, betweenSum, betweenSum,
    Fin.sum_univ_add (a := a)]
  have hcard : ((a.factorial * b.factorial : ℕ) : ℝ) * (shuffles a b).card =
      ((1 + k).factorial : ℝ) := by
    rw [← hab, ← card_shuffles_mul a b]
    push_cast
    rfl
  push_cast at hcard ⊢
  rw [← hcard]
  have hne : ((shuffles a b).card : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcard
    exact Nat.cast_ne_zero.2 (1 + k).factorial_ne_zero hcard.symm
  field_simp
  rfl

/-- **The last part** is the product of the first with the cross contraction of the others. -/
theorem lastPart_eq (hK : IsSmoothKernel K) {F : Functional E a} {G : Functional E (1 + k)}
    {H : Functional E (1 + l)} (hF : F ∈ observableTerms E a U f)
    (hG : G ∈ observableTerms E (1 + k) V g) (hH : H ∈ observableTerms E (1 + l) W g')
    {w : Kernel E m} (hw : IsSmoothKernel w) (hm : a + (k + l) = m) :
    lastPart K F G H w = mulTerm m F (onSmooth (crossContract K G H)) w := by
  subst hm
  have h : 2 + (a + (k + l)) = a + (1 + k) + (1 + l) := by omega
  have h' : 2 + (a + (k + l)) = a + (1 + k + (1 + l)) := by omega
  rw [mulTerm_add, onSmooth_apply _ hw,
    shuffleCrossContract_eq_sum_pairPart h' hK hF hG hH hw, lastPart, dif_pos h, betweenSum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  have hT : ∀ v, IsSmoothKernel v →
      tensor F (tensor G H) (reindex 1 (castKernel (Nat.add_assoc a (1 + k) (1 + l)) v)) =
        1 * tensor (tensor F G) H v := fun v hv => by
    rw [one_mul, reindex_one, tensor_tensor F G hH.1 hH.2.1.isCompact_distSupport hv]
  have e1 : (1 : Equiv.Perm (Fin (a + (1 + k + (1 + l)))))
      (Fin.cast (Nat.add_assoc a (1 + k) (1 + l)) (Fin.castAdd (1 + l) (Fin.natAdd a i))) =
      Fin.natAdd a (Fin.castAdd (1 + l) i) := Fin.ext rfl
  have e2 : (1 : Equiv.Perm (Fin (a + (1 + k + (1 + l)))))
      (Fin.cast (Nat.add_assoc a (1 + k) (1 + l)) (Fin.natAdd (a + (1 + k)) j)) =
      Fin.natAdd a (Fin.natAdd (1 + k) j) := Fin.ext (by simp; omega)
  rw [← e1, ← e2, pairPart_pairTerm_translate h h' _ hT hK hw,
    pairPart_pairTerm_translate h h' _ hT hK hw, one_mul, one_mul]

/-- The tensor product of exchanged first two of three functionals. -/
theorem tensor_swap_first {F : Functional E a} {G : Functional E b} {H : Functional E c}
    (hF : F ∈ observableTerms E a U f) (hG : G ∈ observableTerms E b V g)
    (hH : IsDistribution H) (hHc : IsCompact (distSupport H)) {v : Kernel E (a + b + c)}
    (hv : IsSmoothKernel v) :
    tensor (tensor G F) H (reindex (blockPerm (flipPerm a b) 1)
        (castKernel (congrArg (· + c) (Nat.add_comm a b)) v)) =
      (-1 : ℝ) ^ (f * g) * tensor (tensor F G) H v := by
  have hX : IsSmoothKernel (fun x α => H (tensorSlice x α v) : Kernel E (a + b)) :=
    isSmoothKernel_apply_tensorSlice hH hHc hv
  have hv' := hv.castKernel (congrArg (· + c) (Nat.add_comm a b))
  rw [tensor_apply (tensor G F), tensor_apply (tensor F G),
    ← tensor_comm hF.2.2.2 hG.2.2.2 hF.1 hF.2.1.isCompact_distSupport hG.1
      hG.2.1.isCompact_distSupport hX]
  refine congrArg (tensor G F) (funext fun x => funext fun α => ?_)
  rw [tensorSlice_reindex_blockPerm, reindex_one,
    hH.map_smul _ _ ((isAdmissible_iff hHc).2 (hv'.tensorSlice _ _))]
  show _ = _ * _
  refine congrArg (_ * H ·) ?_
  have hcast : ∀ {r : ℕ} (hr : a + b = r) (x : Fin r → M) (α : Fin r → Fin E.size),
      tensorSlice x α (castKernel (congrArg (· + c) hr) v) =
        tensorSlice (x ∘ Fin.cast hr) (α ∘ Fin.cast hr) v := by
    intro r hr x α
    subst hr
    rfl
  exact hcast _ _ _

/-- **The outer part** is the last part with the first two factors exchanged. -/
theorem outerPart_eq (hK : IsSmoothKernel K) {F : Functional E a} {G : Functional E b}
    {H : Functional E c} (hF : F ∈ observableTerms E a U f) (hG : G ∈ observableTerms E b V g)
    (hH : H ∈ observableTerms E c W g') {w : Kernel E m} (hw : IsSmoothKernel w) :
    outerPart K F G H w = (-1 : ℝ) ^ (f * g) * lastPart K G F H w := by
  by_cases h : 2 + m = a + b + c
  swap
  · rw [outerPart, dif_neg h, lastPart, dif_neg (by omega), mul_zero]
  have h' : 2 + m = b + a + c := by omega
  rw [outerPart, dif_pos h, lastPart, dif_pos h', betweenSum, betweenSum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hT := fun v => tensor_swap_first (v := v) hF hG hH.1 hH.2.1.isCompact_distSupport
  have hsq : (-1 : ℝ) ^ (f * g) * (-1 : ℝ) ^ (f * g) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, (even_two_mul _).neg_one_zpow]
  have e1 : (blockPerm (flipPerm a b) 1 : Equiv.Perm (Fin (b + a + c)))
      (Fin.cast (congrArg (· + c) (Nat.add_comm a b)) (Fin.castAdd c (Fin.castAdd b i))) =
      Fin.castAdd c (Fin.natAdd b i) := by
    rw [show Fin.cast (congrArg (· + c) (Nat.add_comm a b)) (Fin.castAdd c (Fin.castAdd b i)) =
      Fin.castAdd c (Fin.cast (Nat.add_comm a b) (Fin.castAdd b i)) from Fin.ext rfl,
      blockPerm_castAdd, flipPerm_cast_castAdd]
  have e2 : ∀ j, (blockPerm (flipPerm a b) 1 : Equiv.Perm (Fin (b + a + c)))
      (Fin.cast (congrArg (· + c) (Nat.add_comm a b)) (Fin.natAdd (a + b) j)) =
      Fin.natAdd (b + a) j := fun j => by
    rw [show Fin.cast (congrArg (· + c) (Nat.add_comm a b)) (Fin.natAdd (a + b) j) =
      Fin.natAdd (b + a) j from Fin.ext (by simp), blockPerm_natAdd]
    rfl
  simp only [← e2, ← e1, pairPart_pairTerm_translate h h' _ hT hK hw, ← mul_add,
    ← Finset.mul_sum]
  push_cast
  rw [mul_comm (b.factorial : ℝ) (a.factorial : ℝ)]
  rw [show ∀ A B : ℝ, (-1 : ℝ) ^ (f * g) * (A * ((-1 : ℝ) ^ (f * g) * B)) =
    A * ((-1 : ℝ) ^ (f * g) * (-1 : ℝ) ^ (f * g) * B) from fun A B => by ring, hsq, one_mul]

/-- The cross part with the factors exchanged. -/
theorem crossPart_comm (hK : IsSmoothKernel K) {F : Functional E a} {G : Functional E b}
    (hF : F ∈ observableTerms E a U f) (hG : G ∈ observableTerms E b V g) {w : Kernel E m}
    (hw : IsSmoothKernel w) :
    crossPart K G F w = (-1 : ℝ) ^ (f * g) * crossPart K F G w := by
  by_cases h : 2 + m = a + b
  swap
  · rw [crossPart, dif_neg (by omega), crossPart, dif_neg h, mul_zero]
  have h' : 2 + m = b + a := by omega
  rw [crossPart, dif_pos h', crossPart, dif_pos h, betweenSum, betweenSum, Finset.sum_comm,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : flipPerm a b (Fin.cast (Nat.add_comm a b) (Fin.castAdd b i)) = Fin.natAdd b i :=
    flipPerm_cast_castAdd i
  have e2 : ∀ j, flipPerm a b (Fin.cast (Nat.add_comm a b) (Fin.natAdd a j)) = Fin.castAdd a j :=
    fun j => flipPerm_cast_natAdd j
  have hT := fun v (hv : IsSmoothKernel v) => tensor_comm (s := v) hF.2.2.2 hG.2.2.2 hF.1
    hF.2.1.isCompact_distSupport hG.1 hG.2.1.isCompact_distSupport hv
  simp only [← e1, ← e2,
    pairPart_pairTerm_translate h h' _ hT hK hw, ← mul_add, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j _ => add_comm _ _]
  push_cast
  rw [mul_comm (b.factorial : ℝ) (a.factorial : ℝ)]
  ring

end BVTheory
