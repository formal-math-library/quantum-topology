/-
What a module induced from a block at the back kills.
-/
import Canon.FoamCategories.Webster.Proofs.OrderStrips.CyclicInduced
import Canon.FoamCategories.Webster.Proofs.OrderStrips.EndBlockLast
import Canon.FoamCategories.Webster.Proofs.RedCut.Strands

/-!
# The kernel of a module induced from a block at the back

A cyclic module over two parts is induced along their juxtaposition. If the diagrams into a
sequence are free over the parts, what kills a generator in one part kills the induced class
after any further diagram. So if both parts factor through their cut ideals, the induced module
factors through the cut ideal of all strands: a black first strand is the first strand of one of
the parts, and a dot on a red strand is a dot in the part of its colour.

## Main results

* `FloerLinks.Webster.inducedClass_lastBlock_mul_eq_zero`: one part kills.
* `FloerLinks.Webster.inducedClass_lastBlock_eq_zero_of_mem_cutIdeal`: the cut ideal is
  killed.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct Canon.KLR Canon.KLR.SizeAlgebra
open scoped TensorProduct Classical

namespace FloerLinks.Webster

attribute [local instance] IsIdempotentElem.Corner.instModule tensorLeftModule tensorRightModule

section General

variable {k : Type v} [Field k] {A₀ A₁ R : Type u} [Ring A₀] [Algebra k A₀] [Ring A₁]
  [Algebra k A₁] [Ring R] {f₀ : A₀} {f₁ : A₁} {hf₀ : IsIdempotentElem f₀}
  {hf₁ : IsIdempotentElem f₁} {hf : IsIdempotentElem (f₀ ⊗ₜ[k] f₁)}
  {L : Type u} [AddCommGroup L] [Module k L] [Module hf₀.Cornerᵐᵒᵖ L]
  [SMulCommClass hf₀.Cornerᵐᵒᵖ k L] [IsScalarTower k hf₀.Cornerᵐᵒᵖ L]
  {Y : Type u} [AddCommGroup Y] [Module k Y] [Module hf₁.Cornerᵐᵒᵖ Y]
  [SMulCommClass hf₁.Cornerᵐᵒᵖ k Y] [IsScalarTower k hf₁.Cornerᵐᵒᵖ Y]
  {j : A₀ ⊗[k] A₁ →ₙ+* R} {e : R} {he : IsIdempotentElem e}

/-- An element whose action kills a generator in one factor kills it in the induced module, in
front of any element into an idempotent over which the strip is free on the two factors. -/
theorem inducedClass_mul_mul_eq_zero {e' : R} (he' : IsIdempotentElem e')
    {ι : Type*} {x : ι → A₀ ⊗[k] A₁} {w : ι → R} (hfree : IsLeftFree j e' x w)
    (hx : ∀ m, x m * (f₀ ⊗ₜ[k] f₁) = x m) (a : A₀) (b : A₁) (l₀ : L) (y₀ : Y)
    (h : (∀ d, cornerAct (k := k) hf₀ L (a * d) l₀ = 0) ∨
      ∀ d, cornerAct (k := k) hf₁ Y (b * d) y₀ = 0) (z : R) :
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := hf₁) hf L Y
    inducedClass (hf := hf) (j := j) (he := he) (l₀ ⊗ₜ[k] y₀) (j (a ⊗ₜ[k] b) * z * e') = 0 := by
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := hf₁) hf L Y
  obtain ⟨c, hc, hs⟩ := hfree.exists_coeff (j 1 * z * e')
    (by rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_one]) (by rw [mul_assoc, he'.eq])
  have hzero : ∀ q, blockAct hf₀ hf₁ L Y ((f₀ ⊗ₜ[k] f₁) * ((a ⊗ₜ[k] b) * q))
      (l₀ ⊗ₜ[k] y₀) = 0 := fun q => by
    have h1 : blockAct hf₀ hf₁ L Y (f₀ ⊗ₜ[k] f₁) = 1 := by
      rw [blockAct_tmul, cornerAct_unit, cornerAct_unit, TensorProduct.map_one]
    rw [← hf.eq, blockAct_mul, Module.End.mul_apply, h1, Module.End.one_apply]
    induction q using TensorProduct.induction_on with
    | zero => simp
    | add q q' hq hq' => rw [mul_add, map_add, LinearMap.add_apply, hq, hq', add_zero]
    | tmul d d' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, blockAct_tmul, TensorProduct.map_tmul]
      rcases h with h | h <;> rw [h] <;> simp
  have hexp : j (a ⊗ₜ[k] b) * z * e' = c.sum fun m q => j ((a ⊗ₜ[k] b) * q) * w m := by
    conv_lhs => rw [← mul_one (a ⊗ₜ[k] b), map_mul, mul_assoc (j _), mul_assoc (j _), ← hs,
      Finsupp.mul_sum]
    exact Finsupp.sum_congr fun m _ => by rw [← mul_assoc, ← map_mul]
  rw [hexp, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  let X : A₀ ⊗[k] A₁ := (f₀ ⊗ₜ[k] f₁) * ((a ⊗ₜ[k] b) * c m)
  have hXr : X * (f₀ ⊗ₜ[k] f₁) = X := by
    simp only [X, mul_assoc]
    rw [← hc m, mul_assoc, hx]
  let d : hf.Corner := toCorner hf X
    (show _ * ((f₀ ⊗ₜ[k] f₁) * _) = _ by rw [← mul_assoc, hf.eq]) hXr
  let v : Strip j hf (NonUnitalRingHom.id R) he := stripBelow j hf he (w m)
  show tmulHom hf.Corner _ _ (l₀ ⊗ₜ[k] y₀)
    (stripBelow j hf he (j ((a ⊗ₜ[k] b) * c m) * w m)) = 0
  rw [show stripBelow j hf he (j ((a ⊗ₜ[k] b) * c m) * w m) = d • v from Strip.ext (by
      show j (f₀ ⊗ₜ[k] f₁) * (j ((a ⊗ₜ[k] b) * c m) * w m) * e =
        j X * (j (f₀ ⊗ₜ[k] f₁) * w m * e)
      rw [← mul_assoc, ← map_mul, ← mul_assoc (j X), ← mul_assoc (j X), ← map_mul, hXr]),
    ← tmulHom_balanced]
  rw [show op d • (l₀ ⊗ₜ[k] y₀) = (0 : L ⊗[k] Y) from hzero (c m), map_zero,
    AddMonoidHom.zero_apply]

end General

/-- A sequence with a black first strand lies in the cut ideal. -/
theorem E_mem_cutIdeal_of_head {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v}
    [Field k] {P : Canon.KLRParameters D k} {S : Set I} {n : ℕ} {l : List I} {i : I}
    (hl : l[0]? = some i) (hi : i ∉ S) : E (n := n) P l ∈ RedCut.cutIdeal P S n := by
  rw [← show colour (n := n) P 0 i * E P l = E P l by
    rw [colour_eq_cornerIdem, cornerIdem_mul_E]
    exact if_pos hl]
  exact Ideal.mul_mem_right _ _
    (RedCut.cyclotomicIdeal_le_cutIdeal (RedCut.colour_zero_mem_cyclotomicIdeal hi))

section LastBlock

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {ν ν' : I →₀ ℕ} {S : Set I} {σ₀ σ : List I}
  {L : Type (max u v)} [AddCommGroup L] [Module k L]
  [Module (isIdempotentElem_blockOrder P ν S σ₀).Cornerᵐᵒᵖ L]
  [SMulCommClass (isIdempotentElem_blockOrder P ν S σ₀).Cornerᵐᵒᵖ k L]
  [IsScalarTower k (isIdempotentElem_blockOrder P ν S σ₀).Cornerᵐᵒᵖ L]
  {Y : Type (max u v)} [AddCommGroup Y] [Module k Y]
  [Module (isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)).Cornerᵐᵒᵖ Y]
  [SMulCommClass (isIdempotentElem_cornerIdem (P := P) (n := size ν')
    (orderLists S σ)).Cornerᵐᵒᵖ k Y]
  [IsScalarTower k (isIdempotentElem_cornerIdem (P := P) (n := size ν')
    (orderLists S σ)).Cornerᵐᵒᵖ Y]
  {hf : IsIdempotentElem (blockOrder P ν S σ₀ ⊗ₜ[k] orderIdem P (size ν') S σ)}

/-- A diagram after the juxtaposition is the sum of its parts into the sequences. -/
theorem sum_lastBlock_mul_E (c : KLRAlgebra P ν ⊗[k] SizeAlgebra P (size ν'))
    (z : SizeAlgebra P (size (ν' + ν))) :
    ∑ l : Seq (ν' + ν), lastBlock P ν ν' c * z * E P l.1 = lastBlock P ν ν' c * z := by
  let μ : SizeWeight I (size (ν' + ν)) := ⟨ν' + ν, rfl⟩
  rw [← single_lastBlock_apply c, single_mul_apply]
  calc _ = ∑ l : Seq μ.1, Pi.single (M := fun μ : SizeWeight I (size (ν' + ν)) => KLRAlgebra P μ.1)
        μ (lastBlock P ν ν' c μ * z μ * e P l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [single_mul_apply, E_apply μ l]
    _ = _ := (map_sum (AddMonoidHom.single
        (fun μ : SizeWeight I (size (ν' + ν)) => KLRAlgebra P μ.1) μ) _ _).symm.trans
      (congrArg (Pi.single μ) (by rw [← Finset.mul_sum, sum_e, mul_one]))

/-- The dot on a red strand is the dot on it in the part of its colour. -/
theorem lastBlock_mul_redDots {i : I} (hi : (ν' + ν) i ≤ 1)
    (c : KLRAlgebra P ν ⊗[k] SizeAlgebra P (size ν')) :
    lastBlock P ν ν' c * RedCut.redDots P (size (ν' + ν)) i =
      lastBlock P ν ν' (c * (1 ⊗ₜ[k] RedCut.redDots P (size ν') i +
        RedCut.redDots P (size ν) i ⟨ν, rfl⟩ ⊗ₜ[k] 1)) := by
  let μ : SizeWeight I (size (ν' + ν)) := ⟨ν' + ν, rfl⟩
  have hdot : ∀ {n : ℕ} (w : SizeWeight I n) (t : Seq w.1),
      RedCut.redDots P n i w * e P t = x P w.1 (t.1.idxOf i) * e P t := fun {n} w t => by
    rw [RedCut.redDots, Finset.sum_mul, Finset.sum_eq_single t
      (fun q _ hq => by rw [mul_assoc, e_mul_of_ne P hq, mul_zero]) (by simp), mul_assoc,
      e_mul_self]
  -- at a pair of sequences
  have hpair : ∀ (t : Seq ν') (q : Seq ν),
      RedCut.redDots P (size (ν' + ν)) i μ * juxtapose P ν' ν (e P t ⊗ₜ[k] e P q) =
        juxtapose P ν' ν ((RedCut.redDots P (size ν') i ⟨ν', rfl⟩ * e P t) ⊗ₜ[k] e P q) +
          juxtapose P ν' ν (e P t ⊗ₜ[k] (RedCut.redDots P (size ν) i ⟨ν, rfl⟩ * e P q)) := by
    intro t q
    rw [hdot ⟨ν', rfl⟩ t, hdot ⟨ν, rfl⟩ q, juxtapose_e]
    refine (hdot μ (t.append q)).trans ?_
    show x P (ν' + ν) ((t.1 ++ q.1).idxOf i) * _ = _
    by_cases ht : i ∈ t.1
    · have hq : i ∉ q.1 := fun hq => by
        have h1 := List.count_pos_iff.2 ht
        have h2 := List.count_pos_iff.2 hq
        have h3 := congrArg (Multiset.count i) (t.append q).2
        rw [Finsupp.count_toMultiset, Multiset.coe_count] at h3
        simp only [Seq.append_val, List.count_append] at h3
        omega
      rw [List.idxOf_append_of_mem ht, List.idxOf_eq_length_iff.2 hq,
        x_out P (le_of_eq q.length_eq.symm),
        zero_mul, TensorProduct.tmul_zero, map_zero, add_zero,
        juxtapose_x_mul P ((List.idxOf_lt_length_of_mem ht).trans_eq t.length_eq), juxtapose_e]
    · rw [List.idxOf_append_of_notMem ht, List.idxOf_eq_length_iff.2 ht,
        x_out P (le_of_eq t.length_eq.symm), zero_mul, TensorProduct.zero_tmul, map_zero, zero_add,
        juxtapose_mul_x, juxtapose_e, t.length_eq]
  have hone : RedCut.redDots P (size (ν' + ν)) i μ * juxtapose P ν' ν (1 ⊗ₜ[k] 1) =
      juxtapose P ν' ν (RedCut.redDots P (size ν') i ⟨ν', rfl⟩ ⊗ₜ[k] 1) +
        juxtapose P ν' ν (1 ⊗ₜ[k] RedCut.redDots P (size ν) i ⟨ν, rfl⟩) := by
    conv_lhs => rw [← sum_e P (ν := ν'), ← sum_e P (ν := ν)]
    conv_rhs =>
      rw [← mul_one (RedCut.redDots P (size ν') i ⟨ν', rfl⟩),
        ← mul_one (RedCut.redDots P (size ν) i ⟨ν, rfl⟩), ← sum_e P (ν := ν'), ← sum_e P (ν := ν)]
    simp only [Finset.mul_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum (R := k), map_sum,
      ← Finset.sum_add_distrib, hpair]
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [map_add, add_mul, add_mul, map_add, hp, hq]
  | tmul a b =>
    rw [mul_add, map_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, mul_one, lastBlock_apply_tmul, lastBlock_apply_tmul, lastBlock_apply_tmul,
      single_mul_apply, ← Pi.single_add]
    refine congrArg (Pi.single μ) ?_
    conv_lhs => rw [← mul_one (b ⟨ν', rfl⟩), ← mul_one a, ← Algebra.TensorProduct.tmul_mul_tmul,
      map_mul, mul_assoc, ← (RedCut.redDots_comm (ν := μ) hi _).eq, hone, mul_add, ← map_mul,
      ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, mul_one]
    rfl

variable (hν : ((Finsupp.toMultiset ν).filter (· ∈ S)) = (σ₀ : Multiset I))
  (hν' : ((Finsupp.toMultiset ν').filter (· ∈ S)) = (σ : Multiset I)) (hnd : (σ ++ σ₀).Nodup)
include hν hν' hnd

/-- What kills a generator in one part kills the induced class after any diagram. -/
theorem inducedClass_lastBlock_mul_eq_zero (a : KLRAlgebra P ν) (b : SizeAlgebra P (size ν'))
    (l₀ : L) (y₀ : Y)
    (h : (∀ d, cornerAct (k := k) (isIdempotentElem_blockOrder P ν S σ₀) L (a * d) l₀ = 0) ∨
      ∀ d, cornerAct (k := k) (isIdempotentElem_cornerIdem (P := P) (n := size ν')
        (orderLists S σ)) Y (b * d) y₀ = 0) (z : SizeAlgebra P (size (ν' + ν))) :
    letI := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
      (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
    inducedClass (hf := hf) (j := lastBlock P ν ν')
      (he := isIdempotentElem_cornerIdem (P := P) (n := size (ν' + ν)) (orderLists S (σ ++ σ₀)))
      (l₀ ⊗ₜ[k] y₀) (lastBlock P ν ν' (a ⊗ₜ[k] b) * z) = 0 := by
  let := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
    (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
  let he := isIdempotentElem_cornerIdem (P := P) (n := size (ν' + ν)) (orderLists S (σ ++ σ₀))
  let w := lastBlock P ν ν' (a ⊗ₜ[k] b) * z
  have hlast : inducedClass (hf := hf) (j := lastBlock P ν ν') (he := he) (l₀ ⊗ₜ[k] y₀) w =
      inducedClass (hf := hf) (j := lastBlock P ν ν') (he := he) (l₀ ⊗ₜ[k] y₀)
        (w * orderIdem P (size (ν' + ν)) S (σ ++ σ₀)) :=
    congrArg (tmulHom _ _ _ _) (Strip.ext (by simp [mul_assoc, he.eq]))
  rw [hlast, mul_assoc, ← sum_lastBlock_mul_E, map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← mul_assoc (lastBlock P ν ν' (a ⊗ₜ[k] b)) z, mul_assoc (_ * z), cornerIdem_mul_E]
  split_ifs with hl
  · refine inducedClass_mul_mul_eq_zero (isIdempotentElem_E (P := P) l.1)
      (isLeftFree_lastBlock l) (fun m => ?_) a b l₀ y₀ h z
    obtain ⟨h₁, h₂⟩ := parts_mem_orderLists_of_sublist hν' hν hnd
      (List.sublist_append_left σ σ₀) (List.sublist_append_right σ σ₀) hl m
    rw [lastSection_e, Algebra.TensorProduct.tmul_mul_tmul, E_mul_cornerIdem, if_pos h₁]
    refine congrArg (· ⊗ₜ[k] _) ?_
    rw [← E_apply (⟨ν, rfl⟩ : SizeWeight I (size ν)) m.rightSeq, blockOrder, ← Pi.mul_apply,
      E_mul_cornerIdem, if_pos h₂]
  · rw [mul_zero, map_zero]

/-- What kills a generator from both sides in one part kills the induced class from both sides. -/
theorem inducedClass_lastBlock_mul_mul_eq_zero
    (c : KLRAlgebra P ν ⊗[k] SizeAlgebra P (size ν')) (a : KLRAlgebra P ν)
    (b : SizeAlgebra P (size ν')) (l₀ : L) (y₀ : Y)
    (h : (∀ p d, cornerAct (k := k) (isIdempotentElem_blockOrder P ν S σ₀) L (p * a * d) l₀ = 0) ∨
      ∀ p d, cornerAct (k := k) (isIdempotentElem_cornerIdem (P := P) (n := size ν')
        (orderLists S σ)) Y (p * b * d) y₀ = 0) (z : SizeAlgebra P (size (ν' + ν))) :
    letI := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
      (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
    inducedClass (hf := hf) (j := lastBlock P ν ν')
      (he := isIdempotentElem_cornerIdem (P := P) (n := size (ν' + ν)) (orderLists S (σ ++ σ₀)))
      (l₀ ⊗ₜ[k] y₀) (lastBlock P ν ν' (c * a ⊗ₜ[k] b) * z) = 0 := by
  induction c using TensorProduct.induction_on with
  | zero => simp only [zero_mul, map_zero]
  | add p q hp hq => rw [add_mul, map_add, add_mul, map_add, hp, hq, add_zero]
  | tmul p q =>
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact inducedClass_lastBlock_mul_eq_zero hν hν' hnd _ _ l₀ y₀
      (h.imp (fun h d => h p d) fun h d => h q d) z

/-- Before a black first strand the induced class vanishes. -/
theorem inducedClass_lastBlock_mul_colour_eq_zero [Fintype I] (l₀ : L) (y₀ : Y)
    (hL : ∀ z ∈ RedCut.cutIdeal P S (size ν),
      cornerAct (k := k) (isIdempotentElem_blockOrder P ν S σ₀) L (z ⟨ν, rfl⟩) l₀ = 0)
    (hY : ∀ z ∈ RedCut.cutIdeal P S (size ν'),
      cornerAct (k := k) (isIdempotentElem_cornerIdem (P := P) (n := size ν')
        (orderLists S σ)) Y z y₀ = 0)
    {i : I} (hi : i ∉ S) (u s : SizeAlgebra P (size (ν' + ν))) :
    letI := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
      (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
    inducedClass (hf := hf) (j := lastBlock P ν ν')
      (he := isIdempotentElem_cornerIdem (P := P) (n := size (ν' + ν)) (orderLists S (σ ++ σ₀)))
      (l₀ ⊗ₜ[k] y₀) (u * colour P 0 i * s) = 0 := by
  let := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
    (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
  let he := isIdempotentElem_cornerIdem (P := P) (n := size (ν' + ν)) (orderLists S (σ ++ σ₀))
  let μ : SizeWeight I (size (ν' + ν)) := ⟨ν' + ν, rfl⟩
  let μ₀ : SizeWeight I (size ν) := ⟨ν, rfl⟩
  let f := blockOrder P ν S σ₀ ⊗ₜ[k] orderIdem P (size ν') S σ
  have hfirst : ∀ w, inducedClass (hf := hf) (j := lastBlock P ν ν') (he := he) (l₀ ⊗ₜ[k] y₀) w =
      inducedClass (hf := hf) (j := lastBlock P ν ν') (he := he) (l₀ ⊗ₜ[k] y₀)
        (lastBlock P ν ν' f * w) :=
    fun w => congrArg (tmulHom _ _ _ _) (Strip.ext (by
      rw [val_stripBelow, val_stripBelow, ← mul_assoc, ← map_mul, hf.eq]))
  have hmemL : ∀ p q x, x ∈ RedCut.cutIdeal P S (size ν) →
      cornerAct (k := k) (isIdempotentElem_blockOrder P ν S σ₀) L (p * x μ₀ * q) l₀ = 0 :=
    fun p q x hx => by
      have := hL _ (Ideal.mul_mem_right
        (Pi.single (M := fun μ : SizeWeight I (size ν) => KLRAlgebra P μ.1) μ₀ q) _
        (Ideal.mul_mem_left _
          (Pi.single (M := fun μ : SizeWeight I (size ν) => KLRAlgebra P μ.1) μ₀ p) hx))
      simpa [Pi.mul_apply, μ₀] using this
  have hmemY : ∀ p q x, x ∈ RedCut.cutIdeal P S (size ν') →
      cornerAct (k := k) (isIdempotentElem_cornerIdem (P := P) (n := size ν')
        (orderLists S σ)) Y (p * x * q) y₀ = 0 :=
    fun p q x hx => hY _ (Ideal.mul_mem_right q _ (Ideal.mul_mem_left _ p hx))
  rw [hfirst, ← mul_assoc, ← mul_assoc, mul_assoc (lastBlock P ν ν' f) u,
    ← sum_lastBlock_mul_E, Finset.sum_mul,
    map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← mul_assoc (lastBlock P ν ν' f) u, mul_assoc (lastBlock P ν ν' f * u),
    colour_eq_cornerIdem, cornerIdem_mul_E]
  split_ifs with hl
  swap
  · rw [mul_zero, zero_mul, map_zero]
  obtain ⟨c, hc, hs⟩ := (isLeftFree_lastBlock (P := P) l).exists_coeff
    (lastBlock P ν ν' 1 * u * E P l.1)
    (by rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_one])
    (by rw [mul_assoc, (isIdempotentElem_E (P := P) l.1).eq])
  rw [show lastBlock P ν ν' f * u = lastBlock P ν ν' f * (lastBlock P ν ν' 1 * u) by
      rw [← mul_assoc, ← map_mul, mul_one],
    mul_assoc (lastBlock P ν ν' f), ← hs, Finsupp.mul_sum, Finsupp.sum_mul, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← mul_assoc, ← map_mul, ← hc m, lastSection_e, ← mul_assoc f,
    mul_assoc (lastBlock P ν ν' _)]
  have hhead : m.leftSeq.1[0]? = some i ∨ m.rightSeq.1[0]? = some i := by
    have key : ∀ (g : List Bool) (q : List I), g.length = q.length → q[0]? = some i →
        (leftPart g q)[0]? = some i ∨ (rightPart g q)[0]? = some i
      | true :: _, _ :: _, _, h => Or.inl (by simpa [leftPart] using h)
      | false :: _, _ :: _, _, h => Or.inr (by simpa [rightPart] using h)
      | [], [], _, h => by simp at h
    exact key m.1 l.1 m.length_eq hl
  refine inducedClass_lastBlock_mul_mul_eq_zero hν hν' hnd _ _ _ l₀ y₀ ?_ _
  rcases hhead with h | h
  · exact Or.inr fun p d => hmemY p d _ (E_mem_cutIdeal_of_head h hi)
  · refine Or.inl fun p d => ?_
    rw [← E_apply μ₀ m.rightSeq]
    exact hmemL p d _ (E_mem_cutIdeal_of_head h hi)

/-- Before a dot on a red strand the induced class vanishes. -/
theorem inducedClass_lastBlock_mul_redDots_eq_zero [Fintype I] (l₀ : L) (y₀ : Y)
    (hL : ∀ z ∈ RedCut.cutIdeal P S (size ν),
      cornerAct (k := k) (isIdempotentElem_blockOrder P ν S σ₀) L (z ⟨ν, rfl⟩) l₀ = 0)
    (hY : ∀ z ∈ RedCut.cutIdeal P S (size ν'),
      cornerAct (k := k) (isIdempotentElem_cornerIdem (P := P) (n := size ν')
        (orderLists S σ)) Y z y₀ = 0)
    {i : I} (hi : i ∈ S) (u s : SizeAlgebra P (size (ν' + ν))) :
    letI := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
      (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
    inducedClass (hf := hf) (j := lastBlock P ν ν')
      (he := isIdempotentElem_cornerIdem (P := P) (n := size (ν' + ν)) (orderLists S (σ ++ σ₀)))
      (l₀ ⊗ₜ[k] y₀) (u * RedCut.redDots P (size (ν' + ν)) i * s) = 0 := by
  let := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
    (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
  let he := isIdempotentElem_cornerIdem (P := P) (n := size (ν' + ν)) (orderLists S (σ ++ σ₀))
  let μ : SizeWeight I (size (ν' + ν)) := ⟨ν' + ν, rfl⟩
  let μ₀ : SizeWeight I (size ν) := ⟨ν, rfl⟩
  let f := blockOrder P ν S σ₀ ⊗ₜ[k] orderIdem P (size ν') S σ
  have hfirst : ∀ w, inducedClass (hf := hf) (j := lastBlock P ν ν') (he := he) (l₀ ⊗ₜ[k] y₀) w =
      inducedClass (hf := hf) (j := lastBlock P ν ν') (he := he) (l₀ ⊗ₜ[k] y₀)
        (lastBlock P ν ν' f * w) :=
    fun w => congrArg (tmulHom _ _ _ _) (Strip.ext (by
      rw [val_stripBelow, val_stripBelow, ← mul_assoc, ← map_mul, hf.eq]))
  have hmemL : ∀ p q x, x ∈ RedCut.cutIdeal P S (size ν) →
      cornerAct (k := k) (isIdempotentElem_blockOrder P ν S σ₀) L (p * x μ₀ * q) l₀ = 0 :=
    fun p q x hx => by
      have := hL _ (Ideal.mul_mem_right
        (Pi.single (M := fun μ : SizeWeight I (size ν) => KLRAlgebra P μ.1) μ₀ q) _
        (Ideal.mul_mem_left _
          (Pi.single (M := fun μ : SizeWeight I (size ν) => KLRAlgebra P μ.1) μ₀ p) hx))
      simpa [Pi.mul_apply, μ₀] using this
  have hmemY : ∀ p q x, x ∈ RedCut.cutIdeal P S (size ν') →
      cornerAct (k := k) (isIdempotentElem_cornerIdem (P := P) (n := size ν')
        (orderLists S σ)) Y (p * x * q) y₀ = 0 :=
    fun p q x hx => hY _ (Ideal.mul_mem_right q _ (Ideal.mul_mem_left _ p hx))
  have hcount : μ.1 i ≤ 1 := by
    show (ν' + ν) i ≤ 1
    rw [Finsupp.add_apply, ← Finsupp.count_toMultiset, ← Finsupp.count_toMultiset,
      ← Multiset.count_filter_of_pos (p := (· ∈ S)) (s := Finsupp.toMultiset ν') hi,
      ← Multiset.count_filter_of_pos (p := (· ∈ S)) (s := Finsupp.toMultiset ν) hi, hν, hν',
      Multiset.coe_count, Multiset.coe_count, ← List.count_append]
    exact List.nodup_iff_count_le_one.1 hnd i
  have hmove : lastBlock P ν ν' f * (u * RedCut.redDots P (size (ν' + ν)) i * s) =
      lastBlock P ν ν' f * RedCut.redDots P (size (ν' + ν)) i * (u * s) := by
    rw [← single_lastBlock_apply f, single_mul_apply, single_mul_apply, single_mul_apply]
    refine congrArg (Pi.single μ) ?_
    simp only [Pi.mul_apply]
    rw [mul_assoc (lastBlock P ν ν' f μ), mul_assoc (u μ),
      ← mul_assoc (RedCut.redDots P _ i μ) (u μ),
      (RedCut.redDots_comm hcount (u μ)).eq, mul_assoc]
  rw [hfirst, hmove, lastBlock_mul_redDots hcount, mul_add, map_add, add_mul, map_add,
    inducedClass_lastBlock_mul_mul_eq_zero hν hν' hnd _ _ _ l₀ y₀ (Or.inr fun p d =>
      hmemY p d _ (RedCut.mem_cutIdeal_of_generator (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩))),
    inducedClass_lastBlock_mul_mul_eq_zero hν hν' hnd _ _ _ l₀ y₀ (Or.inl fun p d =>
      hmemL p d _ (RedCut.mem_cutIdeal_of_generator (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩))),
    add_zero]

/-- **A module induced from parts that factor through their cut ideals factors through that of all
strands.** -/
theorem inducedClass_lastBlock_eq_zero_of_mem_cutIdeal [Fintype I] (l₀ : L) (y₀ : Y)
    (hL : ∀ z ∈ RedCut.cutIdeal P S (size ν),
      cornerAct (k := k) (isIdempotentElem_blockOrder P ν S σ₀) L (z ⟨ν, rfl⟩) l₀ = 0)
    (hY : ∀ z ∈ RedCut.cutIdeal P S (size ν'),
      cornerAct (k := k) (isIdempotentElem_cornerIdem (P := P) (n := size ν')
        (orderLists S σ)) Y z y₀ = 0)
    {r : SizeAlgebra P (size (ν' + ν))} (hr : r ∈ RedCut.cutIdeal P S (size (ν' + ν))) :
    letI := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
      (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
    inducedClass (hf := hf) (j := lastBlock P ν ν')
      (he := isIdempotentElem_cornerIdem (P := P) (n := size (ν' + ν)) (orderLists S (σ ++ σ₀)))
      (l₀ ⊗ₜ[k] y₀) r = 0 := by
  let := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
    (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
  exact RedCut.cutIdeal_induction' (motive := fun r => inducedClass (hf := hf)
      (j := lastBlock P ν ν')
      (he := isIdempotentElem_cornerIdem (P := P) (n := size (ν' + ν)) (orderLists S (σ ++ σ₀)))
      (l₀ ⊗ₜ[k] y₀) r = 0) (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
    (fun _ hi => inducedClass_lastBlock_mul_colour_eq_zero hν hν' hnd l₀ y₀ hL hY hi)
    (fun _ hi => inducedClass_lastBlock_mul_redDots_eq_zero hν hν' hnd l₀ y₀ hL hY hi) hr

end LastBlock

end FloerLinks.Webster

end
