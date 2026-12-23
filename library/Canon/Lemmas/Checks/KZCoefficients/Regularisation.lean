import Canon.Lemmas.KZAssociator.Shift
import Canon.Lemmas.StrandChord.Cabling
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# The associator through its coefficients at the convergent words

The value of the Knizhnik–Zamolodchikov associator at two elements of an algebra does not change
when elements that commute with both are added to them.  Applied to left and right multiplications
of the free algebra, this writes the associator through its coefficients at the words that begin
with `A` and end in `B`: the left and the right action of the free algebra on itself send every
word that begins with `B` or ends in `A` to zero, and a product of blocks `A ⋯ A B ⋯ B` to a sum
with products of binomial coefficients.
-/

namespace Checks.KZCoefficients

section Blocks

open Finset

/-- A product of finite sums is a sum of products. -/
theorem prod_ofFn_sum {E : Type*} [Semiring E] {l : ℕ} (t : Fin l → Finset ℕ)
    (f : Fin l → ℕ → E) :
    (List.ofFn fun i => ∑ j ∈ t i, f i j).prod =
      ∑ r ∈ Fintype.piFinset t, (List.ofFn fun i => f i (r i)).prod := by
  induction l with
  | zero =>
    rw [Fintype.piFinset_of_isEmpty, sum_eq_single (default : Fin 0 → ℕ)]
    · simp
    · exact fun r _ hr => absurd (Subsingleton.elim r default) hr
    · exact fun h => absurd (mem_univ _) h
  | succ l ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, sum_mul_sum, ← sum_product']
    refine sum_nbij' (fun x => Fin.cons x.1 x.2) (fun r => (r 0, Fin.tail r)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hx' := mem_product.1 hx
      exact (Fin.mem_piFinset_iff_zero_tail (n := l)).2 hx'
    · intro r hr
      exact mem_product.2 ((Fin.mem_piFinset_iff_zero_tail (n := l)).1 hr)
    · intro x _
      rfl
    · intro r _
      exact Fin.cons_self_tail r
    · intro x _
      rw [List.ofFn_succ, List.prod_cons]
      rfl

variable {K E : Type*} [CommRing K] [Ring E] [Algebra K E]

/-- Powers of an element that commutes with the other factors are collected at the end of a
product. -/
theorem prod_ofFn_mul_pow {l : ℕ} (x : Fin l → E) (k : Fin l → K) (r : Fin l → ℕ) (c : E)
    (hc : ∀ i, Commute c (x i)) :
    (List.ofFn fun i => k i • (x i * c ^ r i)).prod =
      (∏ i, k i) • ((List.ofFn x).prod * c ^ ∑ i, r i) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => x i.succ) (fun i => k i.succ)
      (fun i => r i.succ) fun i => hc i.succ, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      Fin.sum_univ_succ, pow_add, smul_mul_smul_comm]
    have h1 : Commute (c ^ r 0) (List.ofFn fun i : Fin l => x i.succ).prod := by
      refine Commute.pow_left (Commute.list_prod_right _ _ fun y hy => ?_) _
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      exact hc i.succ
    congr 1
    rw [mul_assoc, mul_assoc, ← mul_assoc (c ^ r 0), h1.eq, mul_assoc]

/-- The expansion of a power of a difference of commuting elements. -/
theorem sub_pow_eq_sum {a c : E} (h : Commute c a) (p : ℕ) :
    (a - c) ^ p = ∑ r ∈ range (p + 1), ((-1) ^ r * (p.choose r : K)) • (a ^ (p - r) * c ^ r) := by
  rw [sub_eq_neg_add, h.neg_left.add_pow]
  refine sum_congr rfl fun r _ => ?_
  rw [neg_pow, Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast, mul_assoc,
    mul_assoc, mul_assoc, ← mul_assoc (c ^ r), (h.pow_pow r (p - r)).eq]
  congr 1
  exact ((Nat.cast_commute _ _).eq).symm

/-- A product of blocks `(a - c) ^ p b ^ q`. -/
theorem prod_blocks_sub_left {a b c : E} (ha : Commute c a) (hb : Commute c b) {l : ℕ}
    (p q : Fin l → ℕ) :
    (List.ofFn fun i => (a - c) ^ p i * b ^ q i).prod =
      ∑ r ∈ Fintype.piFinset fun i => range (p i + 1),
        (∏ i, ((-1) ^ r i * ((p i).choose (r i) : K))) •
          ((List.ofFn fun i => a ^ (p i - r i) * b ^ q i).prod * c ^ ∑ i, r i) := by
  have h1 : ∀ i, (a - c) ^ p i * b ^ q i = ∑ r ∈ range (p i + 1),
      ((-1) ^ r * ((p i).choose r : K)) • (a ^ (p i - r) * b ^ q i * c ^ r) := by
    intro i
    rw [sub_pow_eq_sum (K := K) ha, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [smul_mul_assoc, mul_assoc, mul_assoc, (hb.pow_pow r (q i)).eq]
  simp only [h1]
  rw [prod_ofFn_sum]
  refine sum_congr rfl fun r _ => ?_
  exact prod_ofFn_mul_pow (fun i => a ^ (p i - r i) * b ^ q i) _ r c fun i =>
    (ha.pow_right _).mul_right (hb.pow_right _)

/-- A product of blocks `a ^ p (b - c) ^ q`. -/
theorem prod_blocks_sub_right {a b c : E} (ha : Commute c a) (hb : Commute c b) {l : ℕ}
    (p q : Fin l → ℕ) :
    (List.ofFn fun i => a ^ p i * (b - c) ^ q i).prod =
      ∑ s ∈ Fintype.piFinset fun i => range (q i + 1),
        (∏ i, ((-1) ^ s i * ((q i).choose (s i) : K))) •
          ((List.ofFn fun i => a ^ p i * b ^ (q i - s i)).prod * c ^ ∑ i, s i) := by
  have h1 : ∀ i, a ^ p i * (b - c) ^ q i = ∑ s ∈ range (q i + 1),
      ((-1) ^ s * ((q i).choose s : K)) • (a ^ p i * b ^ (q i - s) * c ^ s) := by
    intro i
    rw [sub_pow_eq_sum (K := K) hb, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_smul_comm, mul_assoc]
  simp only [h1]
  rw [prod_ofFn_sum]
  refine sum_congr rfl fun s _ => ?_
  exact prod_ofFn_mul_pow (fun i => a ^ p i * b ^ (q i - s i)) _ s c fun i =>
    (ha.pow_right _).mul_right (hb.pow_right _)

end Blocks

section Shift

open Finset KZAssociator MulOpposite

section Algebra

variable {E : Type*} [Ring E] [Algebra ℂ E]

/-- The value of the associator at `a + g` and `b + h` is that at `a` and `b`, when `g` and `h`
commute with `a`, with `b` and with each other. -/
theorem lift_kzPhi_add (a b g h : E) (hga : g * a = a * g) (hgb : g * b = b * g)
    (hha : h * a = a * h) (hhb : h * b = b * h) (hhg : h * g = g * h) (d : ℕ) :
    FreeAlgebra.lift ℂ ![a + g, b + h]
      (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d
        (kzPhi (letter 0) (letter 1))) =
    FreeAlgebra.lift ℂ ![a, b] (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d
      (kzPhi (letter 0) (letter 1))) := by
  set Ψ := FreeAlgebra.lift ℂ ![a, b, g, h] with hΨ
  have hmem : ∀ i : Fin 4, ![a, b, g, h] i ∈ imageFamily Ψ (FreeAlgebra.gradedPart ℂ (Fin 4)) 1 :=
    fun i => ⟨FreeAlgebra.ι ℂ i, (letter i).2, FreeAlgebra.lift_ι_apply _ _⟩
  have h1 : ∀ d, ∀ x ∈ FreeAlgebra.gradedPart ℂ (Fin 2) d,
      FreeAlgebra.lift ℂ ![a + g, b + h] x ∈
        imageFamily Ψ (FreeAlgebra.gradedPart ℂ (Fin 4)) d :=
    FreeAlgebra.lift_mem_of_mem_gradedPart fun i => by
      fin_cases i
      · exact Submodule.add_mem _ (hmem 0) (hmem 2)
      · exact Submodule.add_mem _ (hmem 1) (hmem 3)
  have h2 : ∀ d, ∀ x ∈ FreeAlgebra.gradedPart ℂ (Fin 2) d, FreeAlgebra.lift ℂ ![a, b] x ∈
      imageFamily Ψ (FreeAlgebra.gradedPart ℂ (Fin 4)) d :=
    FreeAlgebra.lift_mem_of_mem_gradedPart fun i => by
      fin_cases i
      · exact hmem 0
      · exact hmem 1
  have h3 := map_kzPhi (FreeAlgebra.lift ℂ ![a + g, b + h]) h1 (letter 0) (letter 1)
  have h4 := map_kzPhi (FreeAlgebra.lift ℂ ![a, b]) h2 (letter 0) (letter 1)
  have ha : ((mapPart _ h2 1 (letter 0) : imageFamily Ψ (FreeAlgebra.gradedPart ℂ (Fin 4)) 1) :
      E) = a := FreeAlgebra.lift_ι_apply _ _
  have hb : ((mapPart _ h2 1 (letter 1) : imageFamily Ψ (FreeAlgebra.gradedPart ℂ (Fin 4)) 1) :
      E) = b := FreeAlgebra.lift_ι_apply _ _
  have e1 : mapPart _ h1 1 (letter 0) = mapPart _ h2 1 (letter 0) + ⟨g, hmem 2⟩ := by
    refine Subtype.ext ?_
    rw [Submodule.coe_add, ha]
    exact FreeAlgebra.lift_ι_apply _ _
  have e2 : mapPart _ h1 1 (letter 1) = mapPart _ h2 1 (letter 1) + ⟨h, hmem 3⟩ := by
    refine Subtype.ext ?_
    rw [Submodule.coe_add, hb]
    exact FreeAlgebra.lift_ι_apply _ _
  rw [e1, e2, kzPhi_add_right _ _ _ (by rw [Submodule.coe_add, ha, mul_add, add_mul, hha, hhg])
    (by rw [hb, hhb]), kzPhi_add_left _ _ _ (by rw [ha, hga]) (by rw [hb, hgb]), ← h4] at h3
  have h5 := congr(GradedCompletion.component (imageFamily Ψ
    (FreeAlgebra.gradedPart ℂ (Fin 4))) d $h3)
  rwa [GradedCompletion.component_map, GradedCompletion.component_map] at h5

end Algebra

/-- The action of the free algebra on itself in which `A` acts as the commutator with `A` and `B` as
the multiplication by `B` on the left. -/
noncomputable def leftAction :
    FreeAlgebra ℂ (Fin 2) →ₐ[ℂ] Module.End ℂ (FreeAlgebra ℂ (Fin 2)) :=
  FreeAlgebra.lift ℂ ![LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ 0) -
    LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ 0), LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ 1)]

/-- The action of the free algebra on itself from the right in which `A` acts as the multiplication
by `A` on the right and `B` as the commutator with `B`. -/
noncomputable def rightAction :
    FreeAlgebra ℂ (Fin 2) →ₐ[ℂ] (Module.End ℂ (FreeAlgebra ℂ (Fin 2)))ᵐᵒᵖ :=
  FreeAlgebra.lift ℂ ![op (LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ 0)),
    op (LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ 1)) - op (LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ 1))]

/-- Left multiplications, from those by the letters. -/
theorem lift_mulLeft (x : FreeAlgebra ℂ (Fin 2)) :
    FreeAlgebra.lift ℂ ![LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ (0 : Fin 2)),
      LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ 1)] x = LinearMap.mulLeft ℂ x := by
  have h : FreeAlgebra.lift ℂ ![LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ (0 : Fin 2)),
      LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ 1)] = Algebra.lmul ℂ (FreeAlgebra ℂ (Fin 2)) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    rw [Function.comp_apply, FreeAlgebra.lift_ι_apply]
    fin_cases i <;> rfl
  exact DFunLike.congr_fun h x

/-- Right multiplications, from those by the letters. -/
theorem lift_mulRight (x : FreeAlgebra ℂ (Fin 2)) :
    FreeAlgebra.lift ℂ ![op (LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ (0 : Fin 2))),
      op (LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ 1))] x = op (LinearMap.mulRight ℂ x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, ← unop_inj, MulOpposite.algebraMap_apply, unop_op, unop_op]
    refine LinearMap.ext fun y => ?_
    rw [Module.algebraMap_end_apply, LinearMap.mulRight_apply, Algebra.smul_def, Algebra.commutes]
  | grade1 i =>
    rw [FreeAlgebra.lift_ι_apply]
    fin_cases i <;> rfl
  | mul x y hx hy =>
    rw [map_mul, hx, hy, ← op_mul, LinearMap.mulRight_mul]
    rfl
  | add x y hx hy =>
    rw [map_add, hx, hy, ← op_add]
    refine congrArg op (LinearMap.ext fun z => ?_)
    rw [LinearMap.add_apply, LinearMap.mulRight_apply, LinearMap.mulRight_apply,
      LinearMap.mulRight_apply, mul_add]

/-- The left action of the associator on `1` gives the associator. -/
theorem leftAction_kzPhi (d : ℕ) :
    leftAction (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d
      (kzPhi (letter 0) (letter 1))) 1 =
    GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d
      (kzPhi (letter 0) (letter 1)) := by
  have h := lift_kzPhi_add (LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ (0 : Fin 2)))
    (LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ 1)) (-LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ 0)) 0
    (by
      refine LinearMap.ext fun x => ?_
      simp [mul_assoc]) (by
      refine LinearMap.ext fun x => ?_
      simp [mul_assoc]) (by simp) (by simp) (by simp) d
  rw [add_zero, ← sub_eq_add_neg, lift_mulLeft] at h
  rw [leftAction, h, LinearMap.mulLeft_apply, mul_one]

/-- The right action of the associator on `1` gives the associator. -/
theorem rightAction_kzPhi (d : ℕ) :
    unop (rightAction (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d
      (kzPhi (letter 0) (letter 1)))) 1 =
    GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d
      (kzPhi (letter 0) (letter 1)) := by
  have h := lift_kzPhi_add (op (LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ (0 : Fin 2))))
    (op (LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ 1))) 0
    (-op (LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ 1))) (by simp) (by simp)
    (by
      rw [← op_neg, ← op_mul, ← op_mul]
      refine congrArg op (LinearMap.ext fun x => ?_)
      simp [mul_assoc]) (by
      rw [← op_neg, ← op_mul, ← op_mul]
      refine congrArg op (LinearMap.ext fun x => ?_)
      simp [mul_assoc]) (by simp) d
  rw [add_zero, ← sub_eq_add_neg, lift_mulRight] at h
  rw [rightAction, h, unop_op, LinearMap.mulRight_apply, one_mul]

end Shift

section Regularisation

open Finset MulOpposite

/-- The product of blocks `A ⋯ A B ⋯ B` of the given lengths. -/
noncomputable def blockProd {l : ℕ} (p q : Fin l → ℕ) : FreeAlgebra ℂ (Fin 2) :=
  (List.ofFn fun i => FreeAlgebra.ι ℂ 0 ^ p i * FreeAlgebra.ι ℂ 1 ^ q i).prod

/-- The left action of a product of blocks on `1`. -/
theorem leftAction_blockProd {l : ℕ} (p q : Fin l → ℕ) :
    leftAction (blockProd p q) 1 = ∑ r ∈ Fintype.piFinset fun i => range (p i + 1),
      (∏ i, ((-1) ^ r i * ((p i).choose (r i) : ℂ))) •
        (blockProd (fun i => p i - r i) q * FreeAlgebra.ι ℂ 0 ^ ∑ i, r i) := by
  have h1 : leftAction (blockProd p q) =
      (List.ofFn fun i => (LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ (0 : Fin 2)) -
        LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ 0)) ^ p i *
          LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ 1) ^ q i).prod := by
    rw [blockProd, map_list_prod, List.map_ofFn]
    congr 2
    funext i
    rw [Function.comp_apply, map_mul, map_pow, map_pow, leftAction, FreeAlgebra.lift_ι_apply,
      FreeAlgebra.lift_ι_apply]
    rfl
  rw [h1, prod_blocks_sub_left (K := ℂ) (LinearMap.commute_mulLeft_right _ _).symm
    (LinearMap.commute_mulLeft_right _ _).symm, LinearMap.sum_apply]
  refine sum_congr rfl fun r _ => ?_
  have h2 : (List.ofFn fun i => LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ (0 : Fin 2)) ^ (p i - r i) *
      LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ 1) ^ q i).prod =
      Algebra.lmul ℂ (FreeAlgebra ℂ (Fin 2)) (blockProd (fun i => p i - r i) q) := by
    rw [blockProd, map_list_prod, List.map_ofFn]
    congr 2
    funext i
    rw [Function.comp_apply, map_mul, map_pow, map_pow]
    rfl
  rw [h2, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.pow_mulRight,
    LinearMap.mulRight_apply, one_mul]
  rfl

/-- The right action of a product of blocks and a power of `A` on `1`. -/
theorem rightAction_blockProd_mul {l : ℕ} (p q : Fin l → ℕ) (t : ℕ) :
    unop (rightAction (blockProd p q * FreeAlgebra.ι ℂ 0 ^ t)) 1 =
      ∑ s ∈ Fintype.piFinset fun i => range (q i + 1),
        (∏ i, ((-1) ^ s i * ((q i).choose (s i) : ℂ))) •
          (FreeAlgebra.ι ℂ 1 ^ (∑ i, s i) * blockProd p (fun i => q i - s i) *
            FreeAlgebra.ι ℂ 0 ^ t) := by
  have h1 : rightAction (blockProd p q) =
      (List.ofFn fun i => op (LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ (0 : Fin 2))) ^ p i *
        (op (LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ 1)) -
          op (LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ 1))) ^ q i).prod := by
    rw [blockProd, map_list_prod, List.map_ofFn]
    congr 2
    funext i
    rw [Function.comp_apply, map_mul, map_pow, map_pow, rightAction, FreeAlgebra.lift_ι_apply,
      FreeAlgebra.lift_ι_apply]
    rfl
  have h0 : rightAction (FreeAlgebra.ι ℂ 0) =
      op (LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ (0 : Fin 2))) := FreeAlgebra.lift_ι_apply _ _
  rw [map_mul, map_pow, h0, h1, prod_blocks_sub_right (K := ℂ)
    (LinearMap.commute_mulLeft_right _ _).op (LinearMap.commute_mulLeft_right _ _).op,
    sum_mul, unop_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  have h2 : (List.ofFn fun i => op (LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ (0 : Fin 2))) ^ p i *
      op (LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ 1)) ^ (q i - s i)).prod =
      op (LinearMap.mulRight ℂ (blockProd p fun i => q i - s i)) := by
    refine Eq.trans ?_ (lift_mulRight (blockProd p fun i => q i - s i))
    rw [blockProd, map_list_prod, List.map_ofFn]
    congr 2
    funext i
    rw [Function.comp_apply, map_mul, map_pow, map_pow, FreeAlgebra.lift_ι_apply,
      FreeAlgebra.lift_ι_apply]
    rfl
  rw [h2, smul_mul_assoc, unop_smul, unop_mul, unop_mul, unop_pow, unop_pow, unop_op, unop_op,
    unop_op, LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply,
    LinearMap.pow_mulRight, LinearMap.pow_mulLeft, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, one_mul]

/-- The left action of a word that ends in `A` kills `1`. -/
theorem leftAction_mul_zero (x : FreeAlgebra ℂ (Fin 2)) :
    leftAction (x * FreeAlgebra.ι ℂ 0) 1 = 0 := by
  have h0 : leftAction (FreeAlgebra.ι ℂ 0) = LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ (0 : Fin 2)) -
      LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ 0) := FreeAlgebra.lift_ι_apply _ _
  rw [map_mul, h0, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, mul_one, one_mul, sub_self, map_zero]

/-- The two actions of a word that begins with `B` kill `1`. -/
theorem rightAction_leftAction_one_mul (x : FreeAlgebra ℂ (Fin 2)) :
    unop (rightAction (leftAction (FreeAlgebra.ι ℂ 1 * x) 1)) 1 = 0 := by
  have h0 : leftAction (FreeAlgebra.ι ℂ 1) = LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ (1 : Fin 2)) :=
    FreeAlgebra.lift_ι_apply _ _
  have h1 : rightAction (FreeAlgebra.ι ℂ 1) =
      op (LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ (1 : Fin 2))) -
        op (LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ 1)) := FreeAlgebra.lift_ι_apply _ _
  rw [map_mul, h0, Module.End.mul_apply, LinearMap.mulLeft_apply, map_mul, h1, unop_mul,
    unop_sub, unop_op, unop_op, Module.End.mul_apply, LinearMap.sub_apply,
    LinearMap.mulRight_apply, LinearMap.mulLeft_apply, mul_one, one_mul, sub_self, map_zero]

end Regularisation

end Checks.KZCoefficients
