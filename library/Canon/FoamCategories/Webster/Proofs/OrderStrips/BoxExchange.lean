/-
The exchange of two orders inside a box with strands appended on the right.
-/
import Canon.FoamCategories.Webster.Proofs.OrderStrips.FirstBlock
import Canon.FoamCategories.Webster.Proofs.RedCut.Corner
import Canon.FoamCategories.Webster.Proofs.RedCut.CutKernel
import Canon.Lemmas.FloerLinks.Webster.Moves.LeftFactorFree
import Canon.Lemmas.FloerLinks.Webster.Moves.QuotientExchange

/-!
# Appending strands commutes with the exchange inside a box

A box of weight `ν` gets the strands of a sequence `t` appended on the right. The diagrams from
that into the order `σ ++ τ` of the red colours, `σ` in the box and `τ` among the appended
strands, are projective on the left over the box, free on its pieces in the order `σ`. So the
diagrams from any idempotent of the box into that order are the diagrams inside the box into `σ`
followed by those, and this passes to the quotients by the cut.

## Main definitions

* `FloerLinks.Webster.appendStrands`: the box with the sequence appended.
* `FloerLinks.Webster.cutAppendStrands`: the same modulo the cut.

## Main results

* `FloerLinks.Webster.appendStrands_push_bijective`,
  `FloerLinks.Webster.cutAppendStrands_push_bijective`: the exchange.
* `FloerLinks.Webster.projective_appendStrands`: projectivity over the box.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct Canon.KLR Canon.KLR.SizeAlgebra
open scoped TensorProduct Classical

namespace FloerLinks.Webster

attribute [local instance] tensorLeftModule tensorRightModule

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  (P : Canon.KLRParameters D k) (ν : I →₀ ℕ) {ν' : I →₀ ℕ} (t : Seq ν')

/-- A box of weight `ν` with the strands of a sequence appended on the right. -/
def appendStrands : SizeAlgebra P (size ν) →ₙ+* SizeAlgebra P (size (ν + ν')) :=
  ((blockJuxtapose P ν ν').comp
    (boxFactor (k := k) (A := KLRAlgebra P ν) (f₂ := e P t) (e_mul_self P t))).comp
    (Pi.evalRingHom (fun μ : SizeWeight I (size ν) => KLRAlgebra P μ.1)
      ⟨ν, rfl⟩).toNonUnitalRingHom

theorem appendStrands_apply (r : SizeAlgebra P (size ν)) :
    appendStrands P ν t r = Pi.single ⟨ν + ν', rfl⟩
      (juxtapose P ν ν' (r ⟨ν, rfl⟩ ⊗ₜ[k] e P t)) :=
  rfl

variable {P ν t} {S : Set I} {σ τ : List I}

/-- The parts of a shuffle of a sequence in an order lie in the parts of the order. -/
theorem shuffle_mem_orderLists {s : Seq (ν + ν')} (f : Shuffle ν ν' s)
    (hν : ((Finsupp.toMultiset ν).filter (· ∈ S)) = (σ : Multiset I))
    (hnd : (σ ++ τ).Nodup) (hs : s.1 ∈ orderLists S (σ ++ τ)) :
    f.leftSeq.1 ∈ orderLists S σ := by
  rw [mem_orderLists] at hs ⊢
  refine eq_left_of_sublist (hs ▸ (leftPart_sublist f.1 s.1).filter _) hnd
    (Multiset.coe_eq_coe.1 ?_)
  rw [← hν, ← f.leftSeq.2, Multiset.filter_coe]

/-- The diagrams from a box with strands appended into an order are free over the box, on pieces
in the order of the box. -/
theorem exists_isLeftFree_appendStrands
    (hν : ((Finsupp.toMultiset ν).filter (· ∈ S)) = (σ : Multiset I)) (hnd : (σ ++ τ).Nodup) :
    ∃ (κ : Type (max u v)) (x : κ → SizeAlgebra P (size ν))
      (y : κ → SizeAlgebra P (size (ν + ν'))),
      IsLeftFree (appendStrands P ν t) (orderIdem P (size (ν + ν')) S (σ ++ τ)) x y ∧
      ∀ m, orderIdem P (size ν) S σ * x m = x m ∧ x m * orderIdem P (size ν) S σ = x m := by
  let g := orderIdem P (size (ν + ν')) S (σ ++ τ)
  let μ : SizeWeight I (size (ν + ν')) := ⟨ν + ν', rfl⟩
  let U := {s : Seq (ν + ν') // s.1 ∈ orderLists S (σ ++ τ)}
  let G := ∑ s : U, E (n := size (ν + ν')) P s.1.1
  have hort : Pairwise fun s s' : U =>
      E (n := size (ν + ν')) P s.1.1 * E P s'.1.1 = 0 := fun s s' hne => by
    show E (n := size (ν + ν')) P s.1.1 * E P s'.1.1 = 0
    rw [E_mul_E]
    exact if_neg fun h => hne (Subtype.ext (Seq.ext h))
  choose κ place y hfree using fun s : U =>
    (isLeftFree_blockJuxtapose (P := P) s.1).exists_boxFactor (fun f => e_mul_self P f.leftSeq)
      (fun f => e_mul_self P f.rightSeq) (f₂ := e P t) (e_mul_self P t)
  let sect : KLRAlgebra P ν →ₙ+* SizeAlgebra P (size ν) :=
    { toFun := Pi.single (M := fun μ : SizeWeight I (size ν) => KLRAlgebra P μ.1) ⟨ν, rfl⟩
      map_zero' := Pi.single_zero _
      map_add' := fun x y =>
        Pi.single_add (f := fun μ : SizeWeight I (size ν) => KLRAlgebra P μ.1) ⟨ν, rfl⟩ x y
      map_mul' := fun x y =>
        Pi.single_mul (α := fun μ : SizeWeight I (size ν) => KLRAlgebra P μ.1) ⟨ν, rfl⟩ x y }
  have hfree' : ∀ s, IsLeftFree (appendStrands P ν t) (E (n := size (ν + ν')) P s.1.1)
      (fun m => sect (e P (place s m).leftSeq)) (y s) := fun s =>
    (hfree s).comp (Pi.evalRingHom (fun μ : SizeWeight I (size ν) => KLRAlgebra P μ.1) ⟨ν, rfl⟩)
      sect (fun r => Pi.single_eq_same (M := fun μ : SizeWeight I (size ν) => KLRAlgebra P μ.1)
        ⟨ν, rfl⟩ r) fun a r => mul_single_apply (⟨ν, rfl⟩ : SizeWeight I (size ν)) r a
  have hsum := IsLeftFree.sum hfree' (fun s => isIdempotentElem_E (P := P) s.1.1) hort
    (rfl : _ = G)
  have hG : G * g = G := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [E_mul_cornerIdem, if_pos s.2]
  have hgG : ∀ z, appendStrands P ν t 1 * z = z → z * g = z * G := fun z hz => by
    rw [← hz, appendStrands_apply, single_mul_apply, single_mul_apply, single_mul_apply,
      show G ⟨ν + ν', rfl⟩ = ∑ s : U, E P s.1.1 ⟨ν + ν', rfl⟩ from Finset.sum_apply _ _ _]
    refine congrArg (fun r => Pi.single (M := fun μ : SizeWeight I (size (ν + ν')) =>
      KLRAlgebra P μ.1) μ (_ * r)) ?_
    show (∑ s : Seq μ.1, if s.1 ∈ orderLists S (σ ++ τ) then e P s else 0) = _
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    exact Finset.sum_congr rfl fun s _ => (E_apply μ s.1).symm
  refine ⟨_, _, _, ⟨hsum.idem, fun m => ?_, hsum.left_mul, fun z h₁ h₂ => ?_, hsum.eq_zero⟩,
    fun m => ?_⟩
  · rw [← hsum.mul_right m, mul_assoc, hG]
  · exact hsum.exists_coeff z h₁ (by rw [← hgG z h₁, h₂])
  · have hm := shuffle_mem_orderLists (place m.1 m.2) hν hnd m.1.2
    refine ⟨?_, ?_⟩
    · show cornerIdem P (size ν) (orderLists S σ) * Pi.single _ _ = Pi.single _ _
      rw [mul_single_apply]
      exact congrArg _ ((cornerIdem_mul_e (⟨ν, rfl⟩ : SizeWeight I (size ν)) _).trans (if_pos hm))
    · show Pi.single _ _ * cornerIdem P (size ν) (orderLists S σ) = Pi.single _ _
      rw [single_mul_apply]
      refine congrArg _ ?_
      have h1 := congrFun (E_mul_cornerIdem (P := P) (n := size ν) (place m.1 m.2).leftSeq.1
        (orderLists S σ)) ⟨ν, rfl⟩
      have hE : E (n := size ν) P (place m.1 m.2).leftSeq.1 ⟨ν, rfl⟩ =
          e P (place m.1 m.2).leftSeq := E_apply (⟨ν, rfl⟩ : SizeWeight I (size ν)) _
      rwa [if_pos hm, Pi.mul_apply, hE] at h1

/-- The diagrams from the box with strands appended into an order are projective over the box. -/
theorem projective_appendStrands
    (hν : ((Finsupp.toMultiset ν).filter (· ∈ S)) = (σ : Multiset I)) (hnd : (σ ++ τ).Nodup) :
    Module.Projective (isIdempotentElem_cornerIdem (P := P) (n := size ν) (orderLists S σ)).Corner
      (Strip (appendStrands P ν t)
        (isIdempotentElem_cornerIdem (P := P) (n := size ν) (orderLists S σ))
        (NonUnitalRingHom.id _)
        (isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν')) (orderLists S (σ ++ τ)))) :=
  let ⟨_, _, _, h, hu⟩ := exists_isLeftFree_appendStrands hν hnd
  h.projective hu

/-- **The exchange in the box with strands appended.** -/
theorem appendStrands_push_bijective
    (hν : ((Finsupp.toMultiset ν).filter (· ∈ S)) = (σ : Multiset I)) (hnd : (σ ++ τ).Nodup)
    {f : SizeAlgebra P (size ν)} (hf : IsIdempotentElem f) :
    Function.Bijective (Strip.pushHom :
      BalancedTensorProduct
        (isIdempotentElem_cornerIdem (P := P) (n := size ν) (orderLists S σ)).Corner
        (Strip (NonUnitalRingHom.id _) hf (NonUnitalRingHom.id _)
          (isIdempotentElem_cornerIdem (P := P) (n := size ν) (orderLists S σ)))
        (Strip (appendStrands P ν t)
          (isIdempotentElem_cornerIdem (P := P) (n := size ν) (orderLists S σ))
          (NonUnitalRingHom.id _)
          (isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν')) (orderLists S (σ ++ τ)))) →+
      Strip (appendStrands P ν t) hf (NonUnitalRingHom.id _)
        (isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν')) (orderLists S (σ ++ τ)))) :=
  let ⟨_, _, _, h, hu⟩ := exists_isLeftFree_appendStrands hν hnd
  h.pushHom_bijective hu

/-! ### Modulo the cut -/

variable [Fintype I] {red : Set I}

omit [Fintype I] in
/-- A dot in the box stays where it is. -/
theorem juxtapose_x_mul_e {a : ℕ} (ha : a < size ν) (s : Seq ν) :
    juxtapose P ν ν' ((x P ν a * e P s) ⊗ₜ[k] e P t) =
      x P (ν + ν') a * e P (s.append t) := by
  conv_lhs => rw [← one_mul (e P t), ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, juxtapose_e,
    juxtapose_tmul, map_one]
  rw [show (leftPlacement P ν ν' (x P ν a)).val = x P (ν + ν') a * concatUnit P ν ν' by
      simp [leftPlacement, x, leftGen, ha],
    show ((1 : Canon.KLR.Corner P ν ν')).val = concatUnit P ν ν' by simp]
  rw [mul_assoc (x P (ν + ν') a), concatUnit_mul_self, mul_assoc, ← juxtapose_one, ← juxtapose_e,
    ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]

/-- Appending strands keeps the cut ideal. -/
theorem appendStrands_mem_cutIdeal {r : SizeAlgebra P (size ν)}
    (hr : r ∈ RedCut.cutIdeal P red (size ν)) :
    appendStrands P ν t r ∈ RedCut.cutIdeal P red (size (ν + ν')) := by
  let J := RedCut.cutIdeal P red (size (ν + ν'))
  let μ : SizeWeight I (size (ν + ν')) := ⟨ν + ν', rfl⟩
  -- the image of an element given sequence by sequence
  have key : ∀ (g : SizeAlgebra P (size ν)) (G : SizeAlgebra P (size (ν + ν'))), G ∈ J →
      (∀ s : Seq ν, juxtapose P ν ν' ((g ⟨ν, rfl⟩ * e P s) ⊗ₜ[k] e P t) = 0 ∨
        juxtapose P ν ν' ((g ⟨ν, rfl⟩ * e P s) ⊗ₜ[k] e P t) = G μ * e P (s.append t)) →
      appendStrands P ν t g ∈ J := fun g G hG h => by
    have h1 : g ⟨ν, rfl⟩ = ∑ s : Seq ν, g ⟨ν, rfl⟩ * e P s := by
      rw [← Finset.mul_sum, sum_e, mul_one]
    rw [appendStrands_apply, h1, TensorProduct.sum_tmul, map_sum]
    refine (congrArg (· ∈ J) (map_sum (AddMonoidHom.single
      (fun μ : SizeWeight I (size (ν + ν')) => KLRAlgebra P μ.1) μ) _ _)).mpr (sum_mem fun s _ => ?_)
    show Pi.single μ _ ∈ J
    rcases h s with h0 | h0
    · rw [h0, Pi.single_zero]; exact zero_mem _
    · rw [h0, ← mul_single_apply]
      exact Ideal.mul_mem_right _ _ hG
  refine RedCut.cutIdeal_induction' (motive := fun r => appendStrands P ν t r ∈ J)
    ?_ ?_ ?_ ?_ hr
  · rw [map_zero]; exact zero_mem _
  · intro a b ha hb
    rw [map_add]; exact add_mem ha hb
  · intro i hi a b
    rw [map_mul, map_mul]
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (key _ (colour P 0 i)
      (RedCut.cyclotomicIdeal_le_cutIdeal (RedCut.colour_zero_mem_cyclotomicIdeal hi))
      fun s => ?_))
    rw [colour_mul_e, colour_mul_e]
    by_cases h : s.1[0]? = some i
    · refine .inr ?_
      have h' : (s.append t).1[0]? = some i := by
        obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 h
        show (s.1 ++ t.1)[0]? = _
        rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
      rw [if_pos h, if_pos h', juxtapose_e]
    · exact .inl (by rw [if_neg h, TensorProduct.zero_tmul, map_zero])
  · intro i hi a b
    rw [map_mul, map_mul]
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (key _ (RedCut.redDots P _ i)
      (RedCut.mem_cutIdeal_of_generator (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩)) fun s => ?_))
    have hdots : ∀ {n : ℕ} (μ' : SizeWeight I n) (s : Seq μ'.1),
        RedCut.redDots P n i μ' * e P s = x P μ'.1 (s.1.idxOf i) * e P s := fun μ' s => by
      have h1 := congrFun (RedCut.redDots_mul_E (P := P) i s.1) μ'
      simp only [Pi.mul_apply, E_apply] at h1
      exact h1
    rw [hdots, hdots]
    rcases lt_or_ge (s.1.idxOf i) (size ν) with h | h
    · refine .inr ?_
      rw [juxtapose_x_mul_e h]
      have hmem : i ∈ s.1 := List.idxOf_lt_length_iff.1 (by rwa [s.length_eq])
      show _ = x P (ν + ν') ((s.1 ++ t.1).idxOf i) * _
      rw [List.idxOf_append_of_mem hmem]
    · refine .inl ?_
      have h0 : x P ν (s.1.idxOf i) = 0 := congrFun (RedCut.X_eq_zero (P := P) h) ⟨ν, rfl⟩
      rw [h0, zero_mul, TensorProduct.zero_tmul, map_zero]

variable (P ν red t) in
/-- The box with strands appended, modulo the cut. -/
def cutAppendStrands :
    RedCut.CutAlgebra P red (size ν) →ₙ+* RedCut.CutAlgebra P red (size (ν + ν')) :=
  let lifted : RedCut.CutAlgebra P red (size ν) →+ RedCut.CutAlgebra P red (size (ν + ν')) :=
    QuotientAddGroup.lift (RedCut.cutIdeal P red (size ν)).toAddSubgroup
      ((RedCut.cutMap P red _).comp (appendStrands P ν t)).toAddMonoidHom
      fun _ hr => RedCut.cutMap_eq_zero.2 (appendStrands_mem_cutIdeal hr)
  { lifted with
    map_mul' := fun a b => by
      obtain ⟨a, rfl⟩ := RedCut.cutMap_surjective a
      obtain ⟨b, rfl⟩ := RedCut.cutMap_surjective b
      show RedCut.cutMap P red _ (appendStrands P ν t (a * b)) =
        RedCut.cutMap P red _ (appendStrands P ν t a) * RedCut.cutMap P red _ (appendStrands P ν t b)
      rw [map_mul, map_mul] }

theorem cutAppendStrands_cutMap (r : SizeAlgebra P (size ν)) :
    cutAppendStrands P ν t red (RedCut.cutMap P red _ r) =
      RedCut.cutMap P red _ (appendStrands P ν t r) :=
  rfl

omit [Fintype I] in
/-- The image of the idempotent of a set of lists is that of the lists with `t` appended. -/
theorem appendStrands_cornerIdem (O : Set (List I)) :
    appendStrands P ν t (cornerIdem P (size ν) O) =
      cornerIdem P (size (ν + ν')) {L | ∃ s : Seq ν, s.1 ∈ O ∧ L = s.1 ++ t.1} := by
  rw [appendStrands_apply]
  refine funext fun μ' => ?_
  show Pi.single (M := fun μ : SizeWeight I (size (ν + ν')) => KLRAlgebra P μ.1) ⟨ν + ν', rfl⟩
      (juxtapose P ν ν' ((∑ s : Seq ν, if s.1 ∈ O then e P s else 0) ⊗ₜ[k] e P t)) μ' = _
  rw [TensorProduct.sum_tmul, map_sum, cornerIdem]
  by_cases hμ : μ' = ⟨ν + ν', rfl⟩
  · subst hμ
    rw [Pi.single_eq_same]
    refine (Finset.sum_bij_ne_zero (fun (s : Seq ν) _ _ => s.append t) (fun _ _ _ => by simp)
      ?_
      (fun q _ hq => ?_) fun s _ hs => ?_)
    · intro s _ _ s' _ _ h
      exact Seq.ext (List.append_cancel_right (bs := t.1)
        (by simpa [Seq.append] using congrArg (fun q : Seq (ν + ν') => q.1) h))
    · obtain ⟨⟨s, hs, hL⟩, -⟩ : (∃ s : Seq ν, s.1 ∈ O ∧ q.1 = s.1 ++ t.1) ∧ e P q ≠ 0 := by
        split_ifs at hq with h
        exacts [⟨h, hq⟩, absurd rfl hq]
      refine ⟨s, Finset.mem_univ _, ?_, Seq.ext hL.symm⟩
      rw [if_pos hs, juxtapose_e, Seq.ext (show (s.append t).1 = q.1 from hL.symm)]
      rwa [if_pos ⟨s, hs, hL⟩] at hq
    · by_cases h : s.1 ∈ O
      · rw [if_pos h, juxtapose_e]
        exact (if_pos (show (s.append t).1 ∈ {L | ∃ s : Seq ν, s.1 ∈ O ∧ L = s.1 ++ t.1} from
          ⟨s, h, rfl⟩)).symm
      · exact absurd (by rw [if_neg h, TensorProduct.zero_tmul, map_zero]) hs
  · rw [Pi.single_eq_of_ne hμ]
    refine (Finset.sum_eq_zero fun q _ => if_neg ?_).symm
    rintro ⟨s, -, hL⟩
    refine hμ (Subtype.ext (Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp ?_))
    rw [← q.2, map_add, ← s.2, ← t.2, hL]
    simp

/-- **The exchange in the box with strands appended, modulo the cut.** -/
theorem cutAppendStrands_push_bijective
    (hν : ((Finsupp.toMultiset ν).filter (· ∈ red)) = (σ : Multiset I)) (hnd : (σ ++ τ).Nodup)
    (O : Set (List I)) :
    Function.Bijective (Strip.pushHom :
      BalancedTensorProduct
        ((isIdempotentElem_cornerIdem (P := P) (n := size ν) (orderLists red σ)).map
          (RedCut.cutMap P red _)).Corner
        (Strip (NonUnitalRingHom.id _)
          ((isIdempotentElem_cornerIdem (P := P) (n := size ν) O).map (RedCut.cutMap P red _))
          (NonUnitalRingHom.id _)
          ((isIdempotentElem_cornerIdem (P := P) (n := size ν) (orderLists red σ)).map
            (RedCut.cutMap P red _)))
        (Strip (cutAppendStrands P ν t red)
          ((isIdempotentElem_cornerIdem (P := P) (n := size ν) (orderLists red σ)).map
            (RedCut.cutMap P red _))
          (NonUnitalRingHom.id _)
          ((isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν'))
            (orderLists red (σ ++ τ))).map (RedCut.cutMap P red _))) →+
      Strip (cutAppendStrands P ν t red)
        ((isIdempotentElem_cornerIdem (P := P) (n := size ν) O).map (RedCut.cutMap P red _))
        (NonUnitalRingHom.id _)
        ((isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν'))
          (orderLists red (σ ++ τ))).map (RedCut.cutMap P red _))) :=
  Strip.pushHom_bijective_map cutAppendStrands_cutMap RedCut.cutMap_surjective
    RedCut.cutMap_surjective
    (appendStrands_push_bijective hν hnd (isIdempotentElem_cornerIdem O))
    fun y hy => RedCut.mem_closure_of_cutMap_eq_zero (RedCut.hasExactPull_cutMap hnd _ _)
      (appendStrands_cornerIdem O) y hy

end FloerLinks.Webster

end
