import Canon.FoamCategories.Webster.Proofs.RedKLR.CrossingTriangle

/-!
# The value of the triangle modulo red dots

A triangle of two diagrams and an element of `B̃_w` has a value in the KLR algebra of the extended
datum modulo red dots, the sum of the three values. It is multiplicative as the two orders of the
red colours are orthogonal. The idempotent of a colour sequence, read in the triangle, meets the
crossings and their cycle words in zero or in the same word of the extended datum.

## Main definitions

* `FloerLinks.Webster.RedKLR.triValue`: the value of a triangle.
* `FloerLinks.Webster.RedKLR.triIdem`: the idempotent of a colour sequence in the triangle.

## Main results

* `FloerLinks.Webster.RedKLR.triValue_triEnd`: the value is multiplicative.
* `FloerLinks.Webster.RedKLR.cycleProd_triTau_realises`: the values of the cycle words.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.Stendhal (Triple redCount colours colourOf RedAlgebra redQuotientMap redUnit redIdeal
  redEmbedding)
open Canon.StendhalAlgebra (e x tau)
open Canon.IsCrossingFamily (cycleProd strandSpan)
open KLR KLR.StendhalTriple
open KLRAlgebra (lo hi)
open FoamCat.Webster (crossingPerm)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq
attribute [-simp] Equiv.swap_inv Equiv.Perm.coe_inv

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  {lam : Fin l → I → ℕ} {i : Fin (l - 1)} {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)

include hν in
/-- The two orders of the red colours have no sequence in common. -/
theorem orderSeq_ne_toSeq (z w : Triple μ l) :
    orderSeq μ (crossingPerm i) z ≠ w.toSeq := by
  intro h
  have key : ∀ (f : I ⊕ ℕ → Option I), (∀ j, f (.inl j) = some j) →
      (∀ m, f (.inr m) = none) →
      ∀ (L : List (Option I)) (m : ℕ), (colours m L).map f = L := fun f hl hr L => by
    induction L with
    | nil => intro m; rfl
    | cons p L ih => intro m; rcases p with - | j <;> simp [colours, hl, hr, ih]
  have hzw : z = w := by
    refine Triple.ext ?_
    have h1 := key (Sum.elim some fun _ => none) (fun _ => rfl) (fun _ => rfl)
    have h2 := key (Sum.elim some (fun _ => none) ∘ orderColour I (crossingPerm i))
      (fun _ => rfl) (fun _ => rfl)
    have h3 := congrArg (fun s => List.map (Sum.elim some fun _ => none) s.1) h
    simp only [orderSeq_val, List.map_map] at h3
    rw [h2] at h3
    exact h3.trans (h1 _ _)
  obtain ⟨s, rfl⟩ : ∃ s : StendhalTriple (fun _ : Fin l => fun _ : I => 0) ν,
      s.toTriple hν = z :=
    ⟨(tripleEquiv hν).symm z, (tripleEquiv hν).apply_symm_apply z⟩
  subst hzw
  have h1 := getElem?_orderSeq_redPos hν (crossingPerm i) s (lo i)
  rw [h, getElem?_toSeq_redPos] at h1
  have h2 := Fin.val_injective (Sum.inr_injective (Option.some_injective _ h1))
  have h3 : crossingPerm i (lo i) = lo i := by
    conv_lhs => rw [h2]
    exact (crossingPerm i).apply_symm_apply _
  rw [crossingPerm, Equiv.swap_apply_left] at h3
  exact absurd (congrArg Fin.val h3) (by simp [KLRAlgebra.lo_val, KLRAlgebra.hi_val])

variable (lam i) in
include hν in
/-- The units of the two orders are orthogonal. -/
theorem redUnit_orderUnit_eq_zero :
    redQuotientMap hQ.toOther lam μ (redUnit hQ.toOther lam μ) *
        orderUnit hQ.toOther lam μ (crossingPerm i) = 0 ∧
      orderUnit hQ.toOther lam μ (crossingPerm i) *
        redQuotientMap hQ.toOther lam μ (redUnit hQ.toOther lam μ) = 0 := by
  rw [orderUnit, redUnit, ← map_mul, ← map_mul, Finset.sum_mul_sum, Finset.sum_mul_sum]
  constructor <;> refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun z _ => ?_) <;>
    refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun w _ => ?_)
  · rw [Canon.KLR.e_mul_of_ne _ (orderSeq_ne_toSeq hν w z).symm, map_zero]
  · rw [Canon.KLR.e_mul_of_ne _ (orderSeq_ne_toSeq hν z w), map_zero]

/-- The map respects the action at the top, by positions. -/
theorem crossingMap_posTop (a : Canon.StendhalAlgebra hQ.toOther lam μ)
    (y : LocalWQuotient Q lam (crossingPerm i) ν) :
    (crossingMap hQ lam i hν (posTop hQ lam i hν a y)).1 =
      (redEmbedding hQ.toOther lam μ a).val * (crossingMap hQ lam i hν y).1 := by
  rw [posTop, AlgHom.comp_apply, crossingMap_top, topEmbedding_apply,
    ← AlgHom.comp_apply (StendhalAlgebra.toOther hQ lam hν),
    StendhalAlgebra.toOther_comp_ofOther, AlgHom.id_apply]

/-- The map respects the action at the bottom, by positions. -/
theorem crossingMap_posBot
    (b : Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ)
    (y : LocalWQuotient Q lam (crossingPerm i) ν) :
    (crossingMap hQ lam i hν ((posBot hQ lam i hν b).unop y)).1 =
      (crossingMap hQ lam i hν y).1 * orderEmbedding hQ.toOther lam μ (crossingPerm i) b := by
  rw [posBot, AlgHom.comp_apply, crossingMap_bottom, bottomEmbedding, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, ← AlgHom.comp_apply (StendhalAlgebra.toOther hQ _ hν),
    StendhalAlgebra.toOther_comp_ofOther, AlgHom.id_apply]

variable (lam i)

/-- The value of a triangle: the sum of the values of its parts. -/
def triValue : (Canon.StendhalAlgebra hQ.toOther lam μ ×
    LocalWQuotient Q lam (crossingPerm i) ν ×
    Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ) →ₗ[k]
    RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ :=
  LinearMap.coprod
    ((IsIdempotentElem.Corner.inclusion k
        (Canon.Stendhal.isIdempotentElem_quotient_redUnit hQ.toOther lam μ) :
        Canon.Stendhal.RedCorner hQ.toOther lam μ →ₗ[k] _) ∘ₗ
      (redEmbedding hQ.toOther lam μ).toLinearMap)
    (LinearMap.coprod ((crossingSpace hQ lam i μ).subtype ∘ₗ crossingMap hQ lam i hν)
      (orderEmbedding hQ.toOther lam μ (crossingPerm i)))

/-- The value of a multiplication operator: that of its triangle. -/
def triVal : Module.End k (Canon.StendhalAlgebra hQ.toOther lam μ ×
    LocalWQuotient Q lam (crossingPerm i) ν ×
    Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ) →ₗ[k]
    RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ :=
  triValue hQ lam i hν ∘ₗ LinearMap.applyₗ (1, 0, 1)

/-- The idempotent of a colour sequence in the triangle: that of the triple of the sequence at the
top or at the bottom, or zero. -/
def triIdem (σ : Canon.KLR.Seq (Canon.Stendhal.redContent μ l)) :
    Module.End k (Canon.StendhalAlgebra hQ.toOther lam μ ×
      LocalWQuotient Q lam (crossingPerm i) ν ×
      Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ) :=
  (∑ w : Triple μ l, if w.toSeq = σ then triTop hQ lam i μ hν w else 0) +
    ∑ z : Triple μ l, if orderSeq μ (crossingPerm i) z = σ then triBot hQ lam i μ hν z else 0

variable {lam i}

/-- The value of a triangle, spelt out. -/
theorem triValue_apply
    (p : Canon.StendhalAlgebra hQ.toOther lam μ × LocalWQuotient Q lam (crossingPerm i) ν ×
      Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ) :
    triValue hQ lam i hν p = (redEmbedding hQ.toOther lam μ p.1).val +
      ((crossingMap hQ lam i hν p.2.1).1 +
        orderEmbedding hQ.toOther lam μ (crossingPerm i) p.2.2) :=
  rfl

/-- The value is multiplicative. -/
theorem triValue_triEnd
    (p q : Canon.StendhalAlgebra hQ.toOther lam μ × LocalWQuotient Q lam (crossingPerm i) ν ×
      Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ) :
    triValue hQ lam i hν (triEnd hQ lam i hν p q) =
      triValue hQ lam i hν p * triValue hQ lam i hν q := by
  set E := redQuotientMap hQ.toOther lam μ (redUnit hQ.toOther lam μ)
  set F := orderUnit hQ.toOther lam μ (crossingPerm i)
  obtain ⟨hEF, hFE⟩ := redUnit_orderUnit_eq_zero hQ lam i hν (μ := μ)
  have hEl : ∀ a : Canon.StendhalAlgebra hQ.toOther lam μ,
      (redEmbedding hQ.toOther lam μ a).val * E = (redEmbedding hQ.toOther lam μ a).val :=
    fun a => IsIdempotentElem.Corner.val_mul_self _
  have hEr : ∀ a : Canon.StendhalAlgebra hQ.toOther lam μ,
      E * (redEmbedding hQ.toOther lam μ a).val = (redEmbedding hQ.toOther lam μ a).val :=
    fun a => IsIdempotentElem.Corner.mul_val _
  have hFl : ∀ b, orderEmbedding hQ.toOther lam μ (crossingPerm i) b * F =
      orderEmbedding hQ.toOther lam μ (crossingPerm i) b := fun b => by
    rw [show F = orderEmbedding hQ.toOther lam μ (crossingPerm i) 1 from
      (orderEmbedding_one _).symm, ← orderEmbedding_mul, mul_one]
  have hFr : ∀ b, F * orderEmbedding hQ.toOther lam μ (crossingPerm i) b =
      orderEmbedding hQ.toOther lam μ (crossingPerm i) b := fun b => by
    rw [show F = orderEmbedding hQ.toOther lam μ (crossingPerm i) 1 from
      (orderEmbedding_one _).symm, ← orderEmbedding_mul, one_mul]
  have z1 : ∀ a b, (redEmbedding hQ.toOther lam μ a).val *
      orderEmbedding hQ.toOther lam μ (crossingPerm i) b = 0 := fun a b => by
    rw [← hEl a, ← hFr b, mul_assoc, ← mul_assoc E, hEF, zero_mul, mul_zero]
  have z2 : ∀ b a, orderEmbedding hQ.toOther lam μ (crossingPerm i) b *
      (redEmbedding hQ.toOther lam μ a).val = 0 := fun b a => by
    rw [← hFl b, ← hEr a, mul_assoc, ← mul_assoc F, hFE, zero_mul, mul_zero]
  have z3 : ∀ y a, (crossingMap hQ lam i hν y).1 * (redEmbedding hQ.toOther lam μ a).val = 0 :=
    fun y a => by
      rw [← (crossingMap hQ lam i hν y).2.2, ← hEr a, mul_assoc, ← mul_assoc F, hFE,
        zero_mul, mul_zero]
  have z4 : ∀ b y, orderEmbedding hQ.toOther lam μ (crossingPerm i) b *
      (crossingMap hQ lam i hν y).1 = 0 := fun b y => by
    rw [← (crossingMap hQ lam i hν y).2.1, ← hFl b, mul_assoc, ← mul_assoc F, hFE, zero_mul,
      mul_zero]
  have z5 : ∀ y y', (crossingMap hQ lam i hν y).1 * (crossingMap hQ lam i hν y').1 = 0 :=
    fun y y' => by
      rw [← (crossingMap hQ lam i hν y).2.2, ← (crossingMap hQ lam i hν y').2.1, mul_assoc,
        ← mul_assoc F, hFE, zero_mul, mul_zero]
  simp only [triValue_apply, triEnd_apply, map_add, Submodule.coe_add, crossingMap_posTop,
    crossingMap_posBot, map_mul, IsIdempotentElem.Corner.val_mul, orderEmbedding_mul, add_mul,
    mul_add, z1, z2, z3, z4, z5, add_zero, zero_add]
  abel

/-- An operator of the triangle is that of a triangle times the value. -/
theorem triVal_mul {y y' : Module.End k (Canon.StendhalAlgebra hQ.toOther lam μ ×
      LocalWQuotient Q lam (crossingPerm i) ν ×
      Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ)}
    (hy : y ∈ LinearMap.range (triEnd hQ lam i hν)) :
    triVal hQ lam i hν (y * y') = triVal hQ lam i hν y * triVal hQ lam i hν y' := by
  obtain ⟨p, rfl⟩ := hy
  show triValue hQ lam i hν (triEnd hQ lam i hν p (y' (1, 0, 1))) =
    triValue hQ lam i hν (triEnd hQ lam i hν p (1, 0, 1)) * _
  rw [triValue_triEnd, triEnd_apply_one]
  rfl

/-- The value of the operator of a triangle. -/
theorem triVal_triEnd
    (p : Canon.StendhalAlgebra hQ.toOther lam μ × LocalWQuotient Q lam (crossingPerm i) ν ×
      Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ) :
    triVal hQ lam i hν (triEnd hQ lam i hν p) = triValue hQ lam i hν p :=
  congrArg (triValue hQ lam i hν) (triEnd_apply_one hQ hν p)

/-- A product of operators of triangles is one. -/
theorem mul_mem_range_triEnd {y y' : Module.End k (Canon.StendhalAlgebra hQ.toOther lam μ ×
      LocalWQuotient Q lam (crossingPerm i) ν ×
      Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ)}
    (hy : y ∈ LinearMap.range (triEnd hQ lam i hν))
    (hy' : y' ∈ LinearMap.range (triEnd hQ lam i hν)) :
    y * y' ∈ LinearMap.range (triEnd hQ lam i hν) := by
  obtain ⟨p, rfl⟩ := hy
  obtain ⟨q, rfl⟩ := hy'
  exact ⟨_, (triEnd_mul hQ hν p q).symm⟩

/-- Everything made of dots and crossings is the operator of a triangle. -/
theorem strandSpan_le_range {n : ℕ} {y : Module.End k (Canon.StendhalAlgebra hQ.toOther lam μ ×
      LocalWQuotient Q lam (crossingPerm i) ν ×
      Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ)}
    (hy : y ∈ strandSpan (triDots hQ lam i μ hν) (triTau hQ lam i μ hν) n) :
    y ∈ LinearMap.range (triEnd hQ lam i hν) := by
  have h1 : ∀ c : k, algebraMap k (Module.End k _) c ∈ LinearMap.range (triEnd hQ lam i hν) :=
    fun c => ⟨c • (1, 0, 1), by rw [map_smul, triEnd_one, Algebra.algebraMap_eq_smul_one]⟩
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨j, -, rfl⟩
    · induction hy using Algebra.adjoin_induction with
      | mem y hy => rcases hy with ⟨a, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> exact ⟨_, rfl⟩
      | algebraMap c => exact h1 c
      | add p q _ _ hp hq => exact add_mem hp hq
      | mul p q _ _ hp hq => exact mul_mem_range_triEnd hQ hν hp hq
    · exact ⟨_, rfl⟩
  | algebraMap c => exact h1 c
  | add p q _ _ hp hq => exact add_mem hp hq
  | mul p q _ _ hp hq => exact mul_mem_range_triEnd hQ hν hp hq

/-- The idempotent of the sequence of a triple at the top. -/
theorem triIdem_toSeq (w : Triple μ l) :
    triIdem hQ lam i hν w.toSeq = triTop hQ lam i μ hν w := by
  rw [triIdem, Finset.sum_eq_single w, if_pos rfl, Finset.sum_eq_zero, add_zero]
  · exact fun z _ => if_neg (orderSeq_ne_toSeq hν z w)
  · exact fun z _ hz => if_neg fun h => hz (Triple.toSeq_injective h)
  · simp

/-- The idempotent of the sequence of a triple at the bottom. -/
theorem triIdem_orderSeq (z : Triple μ l) :
    triIdem hQ lam i hν (orderSeq μ (crossingPerm i) z) = triBot hQ lam i μ hν z := by
  rw [triIdem, Finset.sum_eq_zero, zero_add, Finset.sum_eq_single z, if_pos rfl]
  · exact fun w _ hw => if_neg fun h => hw (orderSeq_injective _ _ h)
  · simp
  · exact fun w _ => if_neg fun h => orderSeq_ne_toSeq hν z w h.symm

/-- Other sequences have the idempotent zero. -/
theorem triIdem_eq_zero {σ : Canon.KLR.Seq (Canon.Stendhal.redContent μ l)}
    (h : ∀ w : Triple μ l, w.toSeq ≠ σ)
    (h' : ∀ z : Triple μ l, orderSeq μ (crossingPerm i) z ≠ σ) :
    triIdem hQ lam i hν σ = 0 := by
  rw [triIdem, Finset.sum_eq_zero fun w _ => if_neg (h w),
    Finset.sum_eq_zero fun z _ => if_neg (h' z), add_zero]

/-- The idempotent of a sequence is idempotent. -/
theorem triIdem_mul_self (σ : Canon.KLR.Seq (Canon.Stendhal.redContent μ l)) :
    triIdem hQ lam i hν σ * triIdem hQ lam i hν σ = triIdem hQ lam i hν σ := by
  by_cases hw : ∃ w : Triple μ l, w.toSeq = σ
  · obtain ⟨w, rfl⟩ := hw
    simp [triIdem_toSeq, triTop, triEnd_mul, triEnd_apply, Canon.StendhalAlgebra.e_mul_self]
  by_cases hz : ∃ z : Triple μ l, orderSeq μ (crossingPerm i) z = σ
  · obtain ⟨z, rfl⟩ := hz
    simp [triIdem_orderSeq, triBot, triEnd_mul, triEnd_apply, Canon.StendhalAlgebra.e_mul_self]
  rw [triIdem_eq_zero hQ hν (fun w h' => hw ⟨w, h'⟩) fun z h' => hz ⟨z, h'⟩, mul_zero]

/-- The idempotents are those of a triangle. -/
theorem triIdem_mem (σ : Canon.KLR.Seq (Canon.Stendhal.redContent μ l)) :
    triIdem hQ lam i hν σ ∈ triDots hQ lam i μ hν := by
  refine add_mem (sum_mem fun w _ => ?_) (sum_mem fun z _ => ?_) <;> split_ifs
  exacts [Algebra.subset_adjoin (.inr (.inl ⟨_, rfl⟩)), zero_mem _,
    Algebra.subset_adjoin (.inr (.inr ⟨_, rfl⟩)), zero_mem _]

/-- The idempotents of all sequences add up to one. -/
theorem sum_triIdem :
    ∑ σ : Canon.KLR.Seq (Canon.Stendhal.redContent μ l), triIdem hQ lam i hν σ = 1 := by
  simp only [triIdem, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun σ z => if orderSeq μ (crossingPerm i) z = σ
    then triBot hQ lam i μ hν z else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, triTop, triBot, ← map_sum, ← map_add]
  rw [← triEnd_one]
  refine congrArg (triEnd hQ lam i hν) ?_
  simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Canon.StendhalAlgebra.sum_e]

/-- The value of the idempotent of a sequence, where it is not zero. -/
theorem triVal_triIdem (σ : Canon.KLR.Seq (Canon.Stendhal.redContent μ l)) :
    triIdem hQ lam i hν σ = 0 ∨
      triVal hQ lam i hν (triIdem hQ lam i hν σ) = eE hQ lam σ := by
  by_cases h : ∃ w : Triple μ l, w.toSeq = σ
  · obtain ⟨w, rfl⟩ := h
    refine .inr ?_
    rw [triIdem_toSeq, triTop, triVal_triEnd, triValue_apply, map_zero, map_zero,
      Submodule.coe_zero, add_zero, add_zero, Canon.Stendhal.redEmbedding_e,
      Canon.Stendhal.val_redGen_e]
    rfl
  by_cases h' : ∃ z : Triple μ l, orderSeq μ (crossingPerm i) z = σ
  · obtain ⟨z, rfl⟩ := h'
    refine .inr ?_
    rw [triIdem_orderSeq, triBot, triVal_triEnd, triValue_apply, map_zero, map_zero,
      Submodule.coe_zero, IsIdempotentElem.Corner.val_zero, zero_add, zero_add, orderEmbedding_e]
    rfl
  exact .inl (triIdem_eq_zero hQ hν (fun w hw => h ⟨w, hw⟩) fun z hz => h' ⟨z, hz⟩)

/-- The value of a dot on a sequence. -/
theorem triVal_triX_mul_triIdem (a : ℕ) (σ : Canon.KLR.Seq (Canon.Stendhal.redContent μ l)) :
    triVal hQ lam i hν (triX hQ lam i μ hν a * triIdem hQ lam i hν σ) = 0 ∨
      triVal hQ lam i hν (triX hQ lam i μ hν a * triIdem hQ lam i hν σ) = xE hQ lam a σ := by
  by_cases h : ∃ w : Triple μ l, w.toSeq = σ
  · obtain ⟨w, rfl⟩ := h
    refine .inr ?_
    rw [triIdem_toSeq, triX, triTop, triEnd_mul, triVal_triEnd, triEnd_apply]
    simp only [map_zero, MulOpposite.unop_zero, add_zero, mul_zero,
      triValue_apply, Submodule.coe_zero]
    rw [map_mul, Canon.Stendhal.redEmbedding_x, Canon.Stendhal.redEmbedding_e,
      (Canon.Stendhal.Realises.dot a).1]
    rfl
  by_cases h' : ∃ z : Triple μ l, orderSeq μ (crossingPerm i) z = σ
  · obtain ⟨z, rfl⟩ := h'
    refine .inr ?_
    rw [triIdem_orderSeq, triX, triBot, triEnd_mul, triVal_triEnd, triEnd_apply]
    simp only [map_zero, add_zero, mul_zero, triValue_apply, Submodule.coe_zero, zero_add,
      IsIdempotentElem.Corner.val_zero]
    rw [orderEmbedding_x_mul_e]
    rfl
  left
  rw [triIdem_eq_zero hQ hν (fun w hw => h ⟨w, hw⟩) fun z hz => h' ⟨z, hz⟩, mul_zero,
    map_zero]

/-- A crossing on a sequence is zero or the crossing of the extended datum. -/
theorem triTau_realises (a : ℕ) (σ : Canon.KLR.Seq (Canon.Stendhal.redContent μ l)) :
    triTau hQ lam i μ hν a * triIdem hQ lam i hν σ = 0 ∨
      triTau hQ lam i μ hν a * triIdem hQ lam i hν σ =
          triIdem hQ lam i hν (σ.swap a) *
            (triTau hQ lam i μ hν a * triIdem hQ lam i hν σ) ∧
        triVal hQ lam i hν (triTau hQ lam i μ hν a * triIdem hQ lam i hν σ) =
          tauE hQ lam a σ := by
  rcases Nat.lt_or_ge (a + 1) (Canon.KLR.size μ + l) with hlt | hge
  swap
  · left
    have hjoin : joinSum (Q := Q) lam i hν a = 0 :=
      Finset.sum_eq_zero fun z _ => if_neg fun hj => by
      obtain ⟨l₁, l₂, hz, ha, -⟩ := hj
      have := z.length_eq
      rw [hz] at this
      simp at this
      omega
    rw [triTau, Canon.StendhalAlgebra.tau_out _ _ hge, Canon.StendhalAlgebra.tau_out _ _ hge,
      hjoin, Prod.mk_zero_zero, Prod.mk_zero_zero, map_zero, zero_mul]
  by_cases h : ∃ w : Triple μ l, w.toSeq = σ
  · obtain ⟨w, rfl⟩ := h
    obtain ⟨l₁, l₂, p, q, hw, ha⟩ := w.exists_split₂ hlt
    rw [triIdem_toSeq, triTau, triTop, triEnd_mul, triEnd_apply]
    simp only [map_zero, MulOpposite.unop_zero, LinearMap.zero_apply, add_zero, mul_zero]
    by_cases hpq : p = none ∧ q = none
    · obtain ⟨rfl, rfl⟩ := hpq
      left
      rw [Canon.StendhalAlgebra.tau_red _ _ hw ha, Prod.mk_zero_zero, Prod.mk_zero_zero, map_zero]
    have hne := not_and_or.1 hpq
    refine .inr ⟨?_, ?_⟩
    · rw [← Canon.Stendhal.Triple.toSeq_swap hw ha hne, triIdem_toSeq, triTop, triEnd_mul,
        triEnd_apply]
      simp only [map_zero, MulOpposite.unop_zero, add_zero, mul_zero]
      rw [← mul_assoc, ← Canon.StendhalAlgebra.tau_mul_e, mul_assoc,
        Canon.StendhalAlgebra.e_mul_self]
    · rw [triVal_triEnd, triValue_apply, map_zero, map_zero, Submodule.coe_zero, add_zero,
        add_zero, map_mul, Canon.Stendhal.redEmbedding_tau, Canon.Stendhal.redEmbedding_e,
        (Canon.Stendhal.Realises.crossing hw ha hne).1]
      rfl
  by_cases h' : ∃ z : Triple μ l, orderSeq μ (crossingPerm i) z = σ
  swap
  · left
    rw [triIdem_eq_zero hQ hν (fun w hw => h ⟨w, hw⟩) fun z hz => h' ⟨z, hz⟩, mul_zero]
  obtain ⟨z, rfl⟩ := h'
  obtain ⟨l₁, l₂, p, q, hz, ha⟩ := z.exists_split₂ hlt
  rw [triIdem_orderSeq, triTau, triBot, triEnd_mul, triEnd_apply]
  simp only [map_zero, zero_add, mul_zero, posBot_e_joinSum]
  by_cases hpq : p = none ∧ q = none
  · obtain ⟨rfl, rfl⟩ := hpq
    rw [Canon.StendhalAlgebra.tau_red _ _ hz ha]
    by_cases hj : JoinedAt (i : ℕ) a z
    swap
    · left
      rw [if_neg hj, Prod.mk_zero_zero, Prod.mk_zero_zero, map_zero]
    rw [if_pos hj]
    obtain ⟨s, rfl⟩ : ∃ s : StendhalTriple lam ν, s.toTriple hν = z :=
      ⟨(tripleEquiv hν).symm z, (tripleEquiv hν).apply_symm_apply z⟩
    obtain ⟨l₁', l₂', hz', ha', hm⟩ := id hj
    have hjs := (isJoined_iff_exists_split (lam := lam) hν (s.toTriple hν)).2
      ⟨l₁', l₂', hz', hm⟩
    rw [tripleEquiv_symm_toTriple] at hjs
    have hq : redPos s.kappa (lo i) = a := redPos_eq_of_redCount s
      (by rw [show s.word = l₁' ++ none :: none :: l₂' from hz', ← ha',
        List.getElem?_append_right le_rfl]; simp)
      (by rw [show s.word = l₁' ++ none :: none :: l₂' from hz', ← ha']; simpa using hm)
    have hsw : (orderSeq μ (crossingPerm i) (s.toTriple hν)).swap a = (s.toTriple hν).toSeq := by
      rw [← hq]
      exact orderSeq_crossing_swap hν hjs
    refine .inr ⟨?_, ?_⟩
    · rw [hsw, triIdem_toSeq, triTop, triEnd_mul, triEnd_apply]
      simp only [mul_zero, map_zero, MulOpposite.unop_zero, add_zero,
        posTop_e_posClass, if_true]
    · rw [triVal_triEnd, triValue_apply, map_zero, map_zero, IsIdempotentElem.Corner.val_zero,
        zero_add, add_zero]
      subst hq
      rw [posClass, tripleEquiv_symm_toTriple]
      exact crossingMap_crossingClass hν hjs
  have hne := not_and_or.1 hpq
  have hj : ¬ JoinedAt (i : ℕ) a z := fun ⟨l₁', l₂', hz', ha', _⟩ => by
    obtain ⟨rfl, h2⟩ := List.append_inj (hz.symm.trans hz') (by omega)
    simp only [List.cons.injEq] at h2
    exact hpq ⟨h2.1, h2.2.1⟩
  rw [if_neg hj]
  refine .inr ⟨?_, ?_⟩
  · rw [← orderSeq_swap _ hz ha hne, triIdem_orderSeq, triBot, triEnd_mul, triEnd_apply]
    simp only [map_zero, mul_zero, add_zero]
    rw [← mul_assoc, ← Canon.StendhalAlgebra.tau_mul_e, mul_assoc,
      Canon.StendhalAlgebra.e_mul_self]
  · rw [triVal_triEnd, triValue_apply, map_zero, map_zero, Submodule.coe_zero,
      IsIdempotentElem.Corner.val_zero, zero_add, zero_add,
      orderEmbedding_tau_mul_e _ hz ha hne]
    rfl

/-- A cycle word on a sequence is zero or the cycle word of the extended datum. -/
theorem cycleProd_triTau_realises (n : ℕ) :
    ∀ (d : ℕ) (σ : Canon.KLR.Seq (Canon.Stendhal.redContent μ l)),
      cycleProd (triTau hQ lam i μ hν) n d * triIdem hQ lam i hν σ = 0 ∨
        cycleProd (triTau hQ lam i μ hν) n d * triIdem hQ lam i hν σ =
            triIdem hQ lam i hν (Canon.KLR.wordSeq (Canon.KLR.cycleLetters n d) σ) *
              (cycleProd (triTau hQ lam i μ hν) n d * triIdem hQ lam i hν σ) ∧
          triVal hQ lam i hν (cycleProd (triTau hQ lam i μ hν) n d * triIdem hQ lam i hν σ) =
            redQuotientMap hQ.toOther lam μ
              (Canon.KLR.cycleWord (Canon.Stendhal.extParams hQ.toOther lam) _ n d *
                Canon.KLR.e (Canon.Stendhal.extParams hQ.toOther lam) σ) := by
  intro d
  induction d with
  | zero =>
    intro σ
    simp only [cycleProd, one_mul, Canon.KLR.cycleWord, Canon.KLR.cycleLetters, List.range_zero,
      List.map_nil, Canon.KLR.wordSeq]
    rcases triVal_triIdem hQ hν (lam := lam) (i := i) σ with h | h
    · exact .inl h
    · exact .inr ⟨(triIdem_mul_self hQ hν σ).symm, h⟩
  | succ d ih =>
    intro σ
    have hT : triTau hQ lam i μ hν (n - 1 - d) ∈ LinearMap.range (triEnd hQ lam i hν) :=
      ⟨_, rfl⟩
    rw [cycleProd, mul_assoc]
    rcases triTau_realises hQ hν (lam := lam) (i := i) (n - 1 - d) σ with h | ⟨hR, hV⟩
    · exact .inl (by rw [h, mul_zero])
    rw [hR, ← mul_assoc]
    rcases ih (σ.swap (n - 1 - d)) with h | ⟨hR', hV'⟩
    · exact .inl (by rw [h, zero_mul])
    have hlet : Canon.KLR.wordSeq (Canon.KLR.cycleLetters n (d + 1)) σ =
        Canon.KLR.wordSeq (Canon.KLR.cycleLetters n d) (σ.swap (n - 1 - d)) := by
      rw [Canon.KLR.cycleLetters_succ, Canon.KLR.wordSeq_append]
      rfl
    refine .inr ⟨?_, ?_⟩
    · rw [hlet, ← mul_assoc (triIdem hQ lam i hν (Canon.KLR.wordSeq _ _)), ← hR']
    · have hC : cycleProd (triTau hQ lam i μ hν) n d *
          triIdem hQ lam i hν (σ.swap (n - 1 - d)) ∈
          LinearMap.range (triEnd hQ lam i hν) := by
        refine mul_mem_range_triEnd hQ hν ?_ (strandSpan_le_range hQ hν (n := 0)
          (Canon.IsCrossingFamily.le_strandSpan _ (triIdem_mem hQ hν _)))
        clear ih hR hV hR' hV' hlet hT
        induction d with
        | zero => exact ⟨_, triEnd_one hQ hν⟩
        | succ d ihd => exact mul_mem_range_triEnd hQ hν ihd ⟨_, rfl⟩
      rw [triVal_mul hQ hν hC, hV', hV, tauE, ← map_mul]
      refine congrArg _ ?_
      conv_rhs => rw [Canon.KLR.cycleWord, mul_assoc]
      rw [mul_assoc, ← mul_assoc (Canon.KLR.e _ _), ← Canon.KLR.tau_mul_e, mul_assoc,
        Canon.KLR.e_mul_self]

end FloerLinks.Webster.RedKLR

end
