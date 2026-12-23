import Canon.Lemmas.QuantumGroup.HadicHighestGeneration
import Canon.Lemmas.QuantumGroup.Triangular.SerreCommute

/-!
# The function space of a highest weight

For a weight `μ` with integral values `m i` on the coroots, the functions on the words in the
simple roots carry operators `E i`, `F i`, `H x`, `K ν` with all relations of the h-adic quantum
group except the quantum Serre relations of the `E i`; a function is read as the family of the
coefficients of the highest vector in the images of a vector under the products of the `E i`. The
span of the products of the `F i` applied to the function that is `1` on the empty word is the
quotient of the Verma module by the radical of its Shapovalov form, and there all relations hold.

## Main definitions

* `DefectTQFT.FockRosly.Shapovalov.opE`, `opF`, `opH`, `opK`: the operators on functions.
* `DefectTQFT.FockRosly.Shapovalov.wordVec`: a product of the `F i` applied to the highest vector.
* `DefectTQFT.FockRosly.Shapovalov.cyclic`: the span of the `wordVec`.

## Main results

* `DefectTQFT.FockRosly.Shapovalov.qSerre_opF`: the Serre relations of the `F i`.
* `DefectTQFT.FockRosly.Shapovalov.qSerre_opE_apply`: those of the `E i` on `cyclic`.
-/

open PowerSeries QuantumGroup QuantumGroup.HadicWeightRep

noncomputable section

namespace DefectTQFT.FockRosly.Shapovalov

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (α : ι → Module.Dual ℂ 𝔥) [IsCartanForm B α]
  (Λ : AddSubgroup (Module.Dual ℂ 𝔥)) [Fact (∀ i, α i ∈ Λ)]
  (μ : Module.Dual ℂ 𝔥) (m : ι → ℕ)

/-- The Cartan number `2 (α i, α j) / (α i, α i)`. -/
def cartanInt (i j : ι) : ℤ :=
  if h : i = j then 2 else -(Classical.choose (IsCartanForm.cartan_nonpos (B := B) (α := α) i j h))

omit [DecidableEq ι] [Fact (∀ i, α i ∈ Λ)] in
include Λ in
theorem corootForm_self_or (i j : ι) :
    corootForm B α i (α j) = 2 * B (α i) (α j) / B (α i) (α i) := by
  rw [corootForm_apply (Λ := Λ), pairing, (IsCartanForm.isSymm (α := α)).eq (α j) (α i)]
  ring

include Λ in
theorem corootForm_cartanInt (i j : ι) : corootForm B α i (α j) = (cartanInt B α i j : ℂ) := by
  by_cases h : i = j
  · subst h
    rw [corootForm_root (Λ := Λ), cartanInt, dif_pos rfl, Int.cast_ofNat]
  · rw [corootForm_self_or B α Λ, cartanInt, dif_neg h, Int.cast_neg, Int.cast_natCast]
    exact Classical.choose_spec (IsCartanForm.cartan_nonpos (B := B) (α := α) i j h)

theorem cartanInt_of_ne {i j : ι} (h : i ≠ j) : cartanInt B α i j ≤ 0 := by
  rw [cartanInt, dif_neg h]
  omega

include Λ in
theorem pairing_root (i j : ι) :
    pairing B (α i) (α j) = (cartanInt B α i j : ℂ) * (B (α i) (α i) / 2) := by
  rw [← corootForm_cartanInt B α Λ i j, corootForm_apply (Λ := Λ), pairing_comm]
  field_simp [IsCartanForm.root_self_ne_zero (B := B) i]

/-- The unit `q_i = q ^ ((α i, α i) / 2)`. -/
abbrev qi (i : ι) : ℂ⟦X⟧ˣ := hadicPow (B (α i) (α i) / 2)

/-- The weight at a word: the letters of the word are lowered from `μ`. -/
def wt (u : List ι) : Module.Dual ℂ 𝔥 := μ - (u.map α).sum

omit [DecidableEq ι] in
theorem wt_cons (i : ι) (u : List ι) : wt α μ (i :: u) = wt α μ u - α i := by
  simp [wt, List.sum_cons]
  abel

omit [DecidableEq ι] in
theorem wt_nil : wt α μ [] = μ := by
  simp [wt]

/-- The value of the weight at a word on the coroot of `α i`. -/
def wtInt (i : ι) (u : List ι) : ℤ := (m i : ℤ) - (u.map (cartanInt B α i)).sum

variable {μ m}

include Λ in
theorem corootForm_wt (hm : ∀ i, corootForm B α i μ = m i) (i : ι) (u : List ι) :
    corootForm B α i (wt α μ u) = (wtInt B α m i u : ℂ) := by
  rw [wt, map_sub, hm, map_list_sum, List.map_map, wtInt, Int.cast_sub, Int.cast_natCast]
  congr 1
  induction u with
  | nil => simp
  | cons j u ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, Int.cast_add, ih,
      corootForm_cartanInt B α Λ]

include Λ in
theorem pairing_wt (hm : ∀ i, corootForm B α i μ = m i) (i : ι) (u : List ι) :
    pairing B (wt α μ u) (α i) = (wtInt B α m i u : ℂ) * (B (α i) (α i) / 2) := by
  rw [← corootForm_wt B α Λ hm i u, corootForm_apply (Λ := Λ)]
  field_simp [IsCartanForm.root_self_ne_zero (B := B) i]

variable (μ m)

/-- The scalar `[z]` of the commutator of `E i` and `F i` at a word. -/
def comScalar (i : ι) (u : List ι) : ℂ⟦X⟧ := qInt (qi B α i) (wtInt B α m i u)

/-- Reading a word with the raising operator `E i`. -/
def opE (i : ι) : Module.End ℂ⟦X⟧ (List ι → ℂ⟦X⟧) where
  toFun f := fun u => f (i :: u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The lowering operator on functions of words, by recursion on the word. -/
def lowerAux (j : ι) : List ι → ((List ι → ℂ⟦X⟧) →ₗ[ℂ⟦X⟧] ℂ⟦X⟧)
  | [] => 0
  | i :: u => lowerAux j u ∘ₗ opE i + if i = j then comScalar B α m i u • LinearMap.proj u else 0

/-- The lowering operator `F j`. -/
def opF (j : ι) : Module.End ℂ⟦X⟧ (List ι → ℂ⟦X⟧) := LinearMap.pi (lowerAux B α m j)

/-- Multiplication of a function of words by a function of the weight. -/
def opDiag (g : Module.Dual ℂ 𝔥 → ℂ⟦X⟧) : Module.End ℂ⟦X⟧ (List ι → ℂ⟦X⟧) :=
  LinearMap.pi fun u => g (wt α μ u) • LinearMap.proj u

/-- The action of an element of the Cartan subalgebra. -/
def opH : 𝔥 →ₛₗ[(C : ℂ →+* ℂ⟦X⟧)] Module.End ℂ⟦X⟧ (List ι → ℂ⟦X⟧) where
  toFun x := opDiag α μ fun l => C (l x)
  map_add' x y := LinearMap.ext fun f => funext fun u => by
    simp [opDiag, add_mul]
  map_smul' a x := LinearMap.ext fun f => funext fun u => by
    simp [opDiag, mul_assoc]

/-- The action of `K ν`. -/
def opK (ν : Module.Dual ℂ 𝔥) : Module.End ℂ⟦X⟧ (List ι → ℂ⟦X⟧) :=
  opDiag α μ fun l => (hadicPow (pairing B l ν) : ℂ⟦X⟧)

omit [DecidableEq ι] in
theorem opE_apply (i : ι) (f : List ι → ℂ⟦X⟧) (u : List ι) : opE i f u = f (i :: u) := rfl

theorem opF_nil (j : ι) (f : List ι → ℂ⟦X⟧) : opF B α m j f [] = 0 := rfl

theorem opF_cons (i j : ι) (f : List ι → ℂ⟦X⟧) (u : List ι) :
    opF B α m j f (i :: u) =
      opF B α m j (opE i f) u + if i = j then comScalar B α m i u * f u else 0 := by
  change (lowerAux B α m j u ∘ₗ opE i + _) f = _
  rw [LinearMap.add_apply]
  split <;> rfl

omit [DecidableEq ι] in
theorem opDiag_apply (g : Module.Dual ℂ 𝔥 → ℂ⟦X⟧) (f : List ι → ℂ⟦X⟧) (u : List ι) :
    opDiag α μ g f u = g (wt α μ u) * f u := rfl

/-- The lowering operator moves a function of the weight by its root. -/
theorem opF_opDiag (j : ι) (g : Module.Dual ℂ 𝔥 → ℂ⟦X⟧) (f : List ι → ℂ⟦X⟧) (u : List ι) :
    opF B α m j (opDiag α μ g f) u = g (wt α μ u + α j) * opF B α m j f u := by
  induction u generalizing g f with
  | nil => simp [opF_nil]
  | cons i u ih =>
    have h : opE i (opDiag α μ g f) = opDiag α μ (fun l => g (l - α i)) (opE i f) :=
      funext fun w => by simp [opE_apply, opDiag_apply, wt_cons]
    rw [opF_cons, h, ih, opF_cons, opDiag_apply, mul_add, wt_cons,
      show wt α μ u + α j - α i = wt α μ u - α i + α j from add_sub_right_comm _ _ _]
    congr 1
    split
    · next hij => subst hij; rw [sub_add_cancel]; ring
    · rw [mul_zero]

omit [DecidableEq ι] in
theorem opDiag_mul_opE (g : Module.Dual ℂ 𝔥 → ℂ⟦X⟧) (i : ι) :
    opDiag α μ g * opE i = opE i * opDiag α μ fun l => g (l + α i) := by
  refine LinearMap.ext fun f => funext fun u => ?_
  simp only [Module.End.mul_apply, opE_apply, opDiag_apply, wt_cons, sub_add_cancel]

theorem opDiag_mul_opF (g : Module.Dual ℂ 𝔥 → ℂ⟦X⟧) (j : ι) :
    opDiag α μ g * opF B α m j = opF B α m j * opDiag α μ fun l => g (l - α j) := by
  refine LinearMap.ext fun f => funext fun u => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, opF_opDiag, opDiag_apply, add_sub_cancel_right]

omit [DecidableEq ι] in
theorem opH_commutator_opE (x : 𝔥) (i : ι) :
    opH α μ x * opE i - opE i * opH α μ x = C (α i x) • opE i := by
  refine LinearMap.ext fun f => funext fun u => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, opE_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  change C (wt α μ u x) * f (i :: u) - C (wt α μ (i :: u) x) * f (i :: u) = _
  rw [wt_cons, LinearMap.sub_apply, map_sub]
  ring

theorem opH_commutator_opF (x : 𝔥) (j : ι) :
    opH α μ x * opF B α m j - opF B α m j * opH α μ x = -(C (α j x) • opF B α m j) := by
  refine LinearMap.ext fun f => funext fun u => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, LinearMap.neg_apply,
    Pi.neg_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : opH α μ x = opDiag α μ fun l => C (l x) := rfl
  rw [h1, opDiag_apply, opF_opDiag, LinearMap.add_apply, map_add]
  ring

/-- The commutator of `E i` and `F j`. -/
theorem opE_opF (i j : ι) (f : List ι → ℂ⟦X⟧) (u : List ι) :
    opE i (opF B α m j f) u =
      opF B α m j (opE i f) u + if i = j then comScalar B α m i u * f u else 0 :=
  opF_cons B α m i j f u

variable {μ m} (hm : ∀ i, corootForm B α i μ = m i)

include Λ hm in
theorem qDiff_mul_comScalar (i : ι) (u : List ι) :
    qDiff B α i * comScalar B α m i u = (hadicPow (pairing B (wt α μ u) (α i)) : ℂ⟦X⟧) -
      (hadicPow (pairing B (wt α μ u) (-α i)) : ℂ⟦X⟧) := by
  rw [qDiff, comScalar, qi, hadicPow_neg, sub_inv_mul_qInt, pairing_neg_right,
    pairing_wt B α Λ hm, ← hadicPow_int_mul, ← hadicPow_int_mul, Int.cast_neg, neg_mul]

include Λ hm in
theorem lie_opE_opF (i j : ι) :
    qDiff B α i • (opE i * opF B α m j - opF B α m j * opE i) =
      if i = j then opK B α μ (α i) - opK B α μ (-α i) else 0 := by
  refine LinearMap.ext fun f => funext fun u => ?_
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, opE_opF, add_sub_cancel_left]
  split
  · rw [← mul_assoc, qDiff_mul_comScalar B α Λ hm]
    simp [opK, opDiag_apply, sub_mul]
  · simp

omit [DecidableEq ι] [IsCartanForm B α] in
theorem opK_mul_opE (ν : Module.Dual ℂ 𝔥) (i : ι) :
    opK B α μ ν * opE i = (hadicPow (pairing B (α i) ν) : ℂ⟦X⟧) • (opE i * opK B α μ ν) := by
  rw [opK, opDiag_mul_opE]
  refine LinearMap.ext fun f => funext fun u => ?_
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Module.End.mul_apply, opE_apply,
    opDiag_apply]
  rw [pairing_add_left, hadicPow_add, Units.val_mul]
  ring

theorem opK_mul_opF (ν : Module.Dual ℂ 𝔥) (j : ι) :
    opK B α μ ν * opF B α m j =
      (hadicPow (-pairing B (α j) ν) : ℂ⟦X⟧) • (opF B α m j * opK B α μ ν) := by
  rw [opK, opDiag_mul_opF, ← mul_smul_comm]
  congr 1
  refine LinearMap.ext fun f => funext fun u => ?_
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, opDiag_apply]
  rw [sub_eq_add_neg, pairing_add_left, pairing_neg_left, hadicPow_add, Units.val_mul]
  ring

omit [DecidableEq ι] [Fact (∀ i, α i ∈ Λ)] in
include Λ in
theorem qDiff_smul_injective (i : ι) {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
    [Module.IsTorsionFree ℂ⟦X⟧ M] : Function.Injective fun x : M => qDiff B α i • x :=
  smul_right_injective M (qDiff_ne_zero (Λ := Λ) (B := B) (α := α) i)

section Serre

variable {i j : ι} (hij : i ≠ j)

/-- The exponent of the Serre relation. -/
def serreExp (i j : ι) : ℕ := (1 - cartanInt B α i j).toNat

include hij in
theorem serreExp_cast : (serreExp B α i j : ℤ) = 1 - cartanInt B α i j := by
  have := cartanInt_of_ne B α hij
  rw [serreExp, Int.toNat_of_nonneg]
  omega

include Λ hij in
/-- The natural number of the Serre relation is the exponent. -/
theorem eq_serreExp {n : ℕ} (hn : (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i)) :
    n = serreExp B α i j := by
  have h : ((n : ℤ) : ℂ) = ((serreExp B α i j : ℤ) : ℂ) := by
    rw [serreExp_cast B α hij, Int.cast_sub, Int.cast_one, ← corootForm_cartanInt B α Λ,
      corootForm_apply (Λ := Λ), pairing_comm, Int.cast_natCast, hn]
  exact_mod_cast h

omit [DecidableEq ι] [IsCartanForm B α] in
theorem hadicPow_pairing_self (i : ι) :
    (hadicPow (pairing B (α i) (α i)) : ℂ⟦X⟧) = ((qi B α i ^ (2 : ℤ) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) := by
  rw [qi, ← hadicPow_int_mul, pairing_self]
  congr 2
  push_cast
  ring

include Λ hij in
theorem hadicPow_pairing_ne :
    (hadicPow (pairing B (α i) (α j)) : ℂ⟦X⟧) =
      ((qi B α i ^ (1 - (serreExp B α i j : ℤ)) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) := by
  rw [qi, ← hadicPow_int_mul, serreExp_cast B α hij, pairing_root B α Λ, sub_sub_cancel]

omit [DecidableEq ι] [IsCartanForm B α] in
/-- The twists of the two commutators: their differences sum to zero. -/
theorem sum_twists (v : ℂ⟦X⟧ˣ) (n : ℕ) :
    ∑ s ∈ Finset.range n, (((v ^ (1 - (n : ℤ)) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) *
        ((v ^ (2 : ℤ) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) ^ s -
      ((v ^ ((n : ℤ) - 1) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) * ((v ^ (-2 : ℤ) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) ^ s) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s < n := Finset.mem_range.1 hs
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul,
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
  congr 2
  have : ((n - 1 - s : ℕ) : ℤ) = (n : ℤ) - 1 - s := by omega
  rw [this]
  ring

omit [DecidableEq ι] [IsCartanForm B α] in
theorem prod_twists (v : ℂ⟦X⟧ˣ) {n : ℕ} (hn : 0 < n) (e : ℤ)
    (he : e = 1 - (n : ℤ) ∨ e = (n : ℤ) - 1) :
    ∏ s ∈ Finset.range n, (1 - ((v ^ (1 - (n : ℤ)) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) *
        ((v ^ (2 : ℤ) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) ^ s * ((v ^ e : ℂ⟦X⟧ˣ) : ℂ⟦X⟧)) = 0 := by
  have key : ∀ s : ℕ, ((v ^ (1 - (n : ℤ)) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) *
      ((v ^ (2 : ℤ) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) ^ s * ((v ^ e : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) =
        ((v ^ (1 - (n : ℤ) + 2 * s + e) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) := fun s => by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ← zpow_natCast, ← zpow_mul,
      ← zpow_add, ← zpow_add]
  obtain rfl | rfl := he
  · refine Finset.prod_eq_zero (i := n - 1) (Finset.mem_range.2 (by omega)) ?_
    rw [key, show (1 - (n : ℤ)) + 2 * ((n - 1 : ℕ) : ℤ) + (1 - (n : ℤ)) = 0 by omega, zpow_zero,
      Units.val_one, sub_self]
  · refine Finset.prod_eq_zero (i := 0) (Finset.mem_range.2 hn) ?_
    rw [key, show (1 - (n : ℤ)) + 2 * ((0 : ℕ) : ℤ) + ((n : ℤ) - 1) = 0 by omega, zpow_zero,
      Units.val_one, sub_self]

include Λ hij in
/-- A Serre element of one family commutes with each operator of the other family; `s` is the
sign of the weights of the first family. -/
theorem serre_mul_comm {x : ι → Module.End ℂ⟦X⟧ (List ι → ℂ⟦X⟧)} (s : ℤˣ)
    (hK : ∀ a ν, opK B α μ ((s : ℂ) • ν) * x a =
      (hadicPow (pairing B (α a) ν) : ℂ⟦X⟧) • (x a * opK B α μ ((s : ℂ) • ν)))
    {f : ι → Module.End ℂ⟦X⟧ (List ι → ℂ⟦X⟧)}
    (hxf : ∀ a, x a * f a = f a * x a +
      (opK B α μ ((s : ℂ) • α a) - opK B α μ ((s : ℂ) • -α a)))
    (hne : ∀ a b, a ≠ b → x a * f b = f b * x a) (l : ι) :
    twAd (x i) (serreTwists ((qi B α i ^ (1 - (serreExp B α i j : ℤ)) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧)
        ((qi B α i ^ (2 : ℤ) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) (serreExp B α i j)) (x j) * f l =
      f l * twAd (x i) (serreTwists ((qi B α i ^ (1 - (serreExp B α i j : ℤ)) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧)
        ((qi B α i ^ (2 : ℤ) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) (serreExp B α i j)) (x j) := by
  have hpos : 0 < serreExp B α i j := by
    have := serreExp_cast B α hij
    have := cartanInt_of_ne B α hij
    omega
  by_cases hli : l = i
  · subst hli
    have h1 : opK B α μ ((s : ℂ) • -α l) * x l =
        ((qi B α l ^ (-2 : ℤ) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) • (x l * opK B α μ ((s : ℂ) • -α l)) := by
      rw [hK, pairing_neg_right, hadicPow_neg]
      congr 1
      rw [qi, ← hadicPow_int_mul, ← hadicPow_neg, pairing_self]
      congr 2
      push_cast
      ring
    have h2 : opK B α μ ((s : ℂ) • -α l) * x j =
        ((qi B α l ^ ((serreExp B α l j : ℤ) - 1) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) •
          (x j * opK B α μ ((s : ℂ) • -α l)) := by
      rw [hK, pairing_comm, pairing_neg_left]
      congr 1
      rw [qi, ← hadicPow_int_mul, serreExp_cast B α hij, pairing_root B α Λ]
      congr 2
      push_cast
      ring
    refine twAd_serreTwists_mul_same_comm (c := 1) (p' := ((qi B α l ^ (-2 : ℤ) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧))
      (K := opK B α μ ((s : ℂ) • α l)) (Kinv := opK B α μ ((s : ℂ) • -α l))
      (r' := ((qi B α l ^ ((serreExp B α l j : ℤ) - 1) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧)) ?_ ?_ h1 ?_ h2 ?_ ?_ _ ?_
    · rw [← Units.val_mul, ← zpow_add]; simp
    · rw [hK, hadicPow_pairing_self B α]
    · rw [hK, pairing_comm, hadicPow_pairing_ne B α Λ hij]
    · rw [one_smul]; exact hxf l
    · exact hne j l (Ne.symm hij)
    · exact sum_twists _ _
  · by_cases hlj : l = j
    · subst hlj
      have hs' : opK B α μ ((s : ℂ) • -α l) * x i =
          ((qi B α i ^ ((serreExp B α i l : ℤ) - 1) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) •
            (x i * opK B α μ ((s : ℂ) • -α l)) := by
        rw [hK, pairing_neg_right]
        congr 1
        rw [qi, ← hadicPow_int_mul, serreExp_cast B α hij, pairing_root B α Λ]
        congr 2
        push_cast
        ring
      refine twAd_serreTwists_mul_other_comm (c := 1) (K := opK B α μ ((s : ℂ) • α l))
        (Kinv := opK B α μ ((s : ℂ) • -α l)) ?_ hs' (hne i l hij) ?_ _
        (prod_twists _ hpos _ (Or.inl rfl)) (prod_twists _ hpos _ (Or.inr rfl))
      · rw [hK, hadicPow_pairing_ne B α Λ hij]
      · rw [one_smul]; exact hxf l
    · exact twAd_mul_comm (hne i l (Ne.symm hli)) (hne j l (Ne.symm hlj)) _

include Λ hm hij in
/-- **The Serre relations of the `F i`** hold on all functions. -/
theorem qSerre_opF :
    qSerre ℂ⟦X⟧ (qi B α i) (serreExp B α i j) (opF B α m i) (opF B α m j) = 0 := by
  have hcomm : ∀ l, qSerre ℂ⟦X⟧ (qi B α i) (serreExp B α i j) (opF B α m i) (opF B α m j) *
      opE l = opE l * qSerre ℂ⟦X⟧ (qi B α i) (serreExp B α i j) (opF B α m i) (opF B α m j) := by
    intro l
    apply qDiff_smul_injective B α Λ l
    simp only
    rw [← mul_smul_comm, ← smul_mul_assoc, qSerre_eq_twAd]
    refine serre_mul_comm B α Λ (μ := μ) hij (x := opF B α m) (-1) (fun a ν => ?_)
      (f := fun a => qDiff B α a • opE a) (fun a => ?_) (fun a b hab => ?_) l
    · rw [opK_mul_opF]
      congr 2
      simp [pairing_neg_right]
    · have h := lie_opE_opF B α Λ hm a a
      rw [if_pos rfl, smul_sub, ← mul_smul_comm, ← smul_mul_assoc] at h
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
        neg_neg, mul_smul_comm, smul_mul_assoc] at h ⊢
      rw [← neg_sub (opK B α μ (α a)), ← h]
      abel
    · have h := lie_opE_opF B α Λ hm b a
      rw [if_neg (Ne.symm hab), smul_sub, sub_eq_zero] at h
      rw [mul_smul_comm, smul_mul_assoc, h]
  refine LinearMap.ext fun g => funext fun u => ?_
  induction u generalizing g with
  | nil =>
    simp only [qSerre, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
      Pi.smul_apply, Module.End.mul_apply, LinearMap.zero_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun l hl => ?_
    rcases Nat.eq_zero_or_pos (serreExp B α i j - l) with h0 | h0
    · rw [h0, pow_zero, Module.End.one_apply, opF_nil, smul_zero]
    · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h0
      rw [he, add_comm, pow_succ', Module.End.mul_apply, opF_nil, smul_zero]
  | cons a u ih =>
    calc _ = opE a (qSerre ℂ⟦X⟧ (qi B α i) (serreExp B α i j) (opF B α m i) (opF B α m j) g) u :=
          rfl
      _ = 0 := by rw [← Module.End.mul_apply, ← hcomm a, Module.End.mul_apply, ih]; rfl
      _ = _ := rfl

include Λ hm hij in
/-- A Serre element of the `E i` commutes with every `F l`. -/
theorem qSerre_opE_mul_opF (l : ι) :
    qSerre ℂ⟦X⟧ (qi B α i) (serreExp B α i j) (opE (ι := ι) i) (opE j) * opF B α m l =
      opF B α m l * qSerre ℂ⟦X⟧ (qi B α i) (serreExp B α i j) (opE i) (opE j) := by
  apply qDiff_smul_injective B α Λ l
  simp only
  rw [← mul_smul_comm, ← smul_mul_assoc, qSerre_eq_twAd]
  refine serre_mul_comm B α Λ (μ := μ) hij (x := opE) 1 (fun a ν => ?_)
    (f := fun a => qDiff B α a • opF B α m a) (fun a => ?_) (fun a b hab => ?_) l
  · simp only [Units.val_one, Int.cast_one, one_smul]
    exact opK_mul_opE B α ν a
  · have h := lie_opE_opF B α Λ hm a a
    rw [if_pos rfl, smul_sub] at h
    simp only [Units.val_one, Int.cast_one, one_smul, mul_smul_comm, smul_mul_assoc]
    rw [← h]
    abel
  · have h := lie_opE_opF B α Λ hm a b
    rw [if_neg hab, smul_eq_zero] at h
    rw [mul_smul_comm, smul_mul_assoc,
      sub_eq_zero.1 (h.resolve_left (qDiff_ne_zero (Λ := Λ) (B := B) (α := α) a))]

end Serre

/-- The highest vector. -/
def vac : List ι → ℂ⟦X⟧ := fun u => if u = [] then 1 else 0

omit [DecidableEq ι] in
theorem opE_vac (i : ι) : opE i (vac (ι := ι)) = 0 := funext fun u => by simp [opE_apply, vac]

variable (m)

/-- A product of the lowering operators applied to the highest vector. -/
def wordVec : List ι → (List ι → ℂ⟦X⟧)
  | [] => vac
  | j :: w => opF B α m j (wordVec w)

/-- The span of the products of the lowering operators applied to the highest vector. -/
def cyclic : Submodule ℂ⟦X⟧ (List ι → ℂ⟦X⟧) :=
  Submodule.span ℂ⟦X⟧ (Set.range (wordVec B α m))

theorem opF_mem_cyclic (j : ι) {f : List ι → ℂ⟦X⟧} (hf : f ∈ cyclic B α m) :
    opF B α m j f ∈ cyclic B α m := by
  induction hf using Submodule.span_induction with
  | mem u hu => obtain ⟨w, rfl⟩ := hu; exact Submodule.subset_span ⟨j :: w, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

variable (μ)

/-- A product of lowering operators on the highest vector is a weight vector. -/
theorem opDiag_wordVec (g : Module.Dual ℂ 𝔥 → ℂ⟦X⟧) (w : List ι) :
    opDiag α μ g (wordVec B α m w) = g (wt α μ w) • wordVec B α m w := by
  induction w generalizing g with
  | nil =>
    funext u
    rw [opDiag_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hu : u = []
    · rw [hu]
    · simp [wordVec, vac, hu]
  | cons j w ih =>
    rw [wordVec, ← Module.End.mul_apply, opDiag_mul_opF, Module.End.mul_apply, ih, map_smul,
      wt_cons]

variable {μ}

include Λ hm in
/-- On a product of lowering operators the scalar of the commutator is that of its weight. -/
theorem comScalar_mul_wordVec (i : ι) (w u : List ι) :
    comScalar B α m i u * wordVec B α m w u = comScalar B α m i w * wordVec B α m w u := by
  apply mul_left_cancel₀ (qDiff_ne_zero (Λ := Λ) (B := B) (α := α) i)
  rw [← mul_assoc, ← mul_assoc, qDiff_mul_comScalar B α Λ hm, qDiff_mul_comScalar B α Λ hm]
  exact congrFun (opDiag_wordVec B α μ m (fun l => (hadicPow (pairing B l (α i)) : ℂ⟦X⟧) -
    (hadicPow (pairing B l (-α i)) : ℂ⟦X⟧)) w) u

include Λ hm in
/-- The span is stable under the raising operators. -/
theorem opE_mem_cyclic (i : ι) {f : List ι → ℂ⟦X⟧} (hf : f ∈ cyclic B α m) :
    opE i f ∈ cyclic B α m := by
  suffices ∀ w, opE i (wordVec B α m w) ∈ cyclic B α m by
    induction hf using Submodule.span_induction with
    | mem u hu => obtain ⟨w, rfl⟩ := hu; exact this w
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  intro w
  induction w with
  | nil => rw [wordVec, opE_vac]; exact zero_mem _
  | cons j w ih =>
    have h : opE i (wordVec B α m (j :: w)) = opF B α m j (opE i (wordVec B α m w)) +
        if i = j then comScalar B α m i w • wordVec B α m w else 0 := by
      funext u
      rw [wordVec, opE_opF, Pi.add_apply]
      congr 1
      split
      · next hij =>
        rw [Pi.smul_apply, smul_eq_mul]
        exact comScalar_mul_wordVec B α Λ m hm i w u
      · rfl
    rw [h]
    refine add_mem (opF_mem_cyclic B α m j ih) ?_
    split
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
    · exact zero_mem _

include Λ hm in
/-- **The Serre relations of the `E i`** hold on the span. -/
theorem qSerre_opE_apply {i j : ι} (hij : i ≠ j) {f : List ι → ℂ⟦X⟧} (hf : f ∈ cyclic B α m) :
    qSerre ℂ⟦X⟧ (qi B α i) (serreExp B α i j) (opE i) (opE j) f = 0 := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, rfl⟩ := hu
    induction w with
    | nil =>
      simp only [qSerre, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
      refine Finset.sum_eq_zero fun l hl => ?_
      rcases Nat.eq_zero_or_pos l with h0 | h0
      · have : (opE (ι := ι) i ^ l) vac = vac := by rw [h0, pow_zero]; rfl
        rw [wordVec, this, opE_vac, map_zero, smul_zero]
      · obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        have : (opE (ι := ι) i ^ l) vac = 0 := by
          rw [he, pow_succ, Module.End.mul_apply, opE_vac, map_zero]
        rw [wordVec, this, map_zero, map_zero, smul_zero]
    | cons a w ih =>
      rw [wordVec, ← Module.End.mul_apply, qSerre_opE_mul_opF B α Λ hm hij, Module.End.mul_apply,
        ih, map_zero]
  | zero => rw [map_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

end DefectTQFT.FockRosly.Shapovalov
