/-
The frame of a cup at the last place among all orders of the red strands.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.RestCorner
import Canon.FoamCategories.Webster.Proofs.CupLast.Colours
import Canon.FoamCategories.Webster.Proofs.OrderStrips.CyclicInduced
import Canon.FoamCategories.Webster.Proofs.OrderStrips.InducedKill
import Canon.FoamCategories.Webster.Proofs.OrderStrips.StripScalars

/-!
# The frame of a cup at the last place

With a colour for each red strand the ends of a cup at the last place form a block behind the
other strands. Its corner modulo what the box kills and the other strands in the cut quotient are
two cyclic modules. The module induced from them kills whatever vanishes in the block of all
orders.

## Main definitions

* `FloerLinks.Webster.CupLast.BoxModule`: the module of the box.
* `FloerLinks.Webster.CupLast.RestStrip`: the other strands modulo the cut, as a right module.

## Main statements

* `FloerLinks.Webster.CupLast.inducedClass_eq_zero_of_toBlock`: what vanishes in the block
  vanishes in the induced module.
-/

noncomputable section

universe u v

open MulOpposite
open scoped TensorProduct Classical

namespace FloerLinks.Webster.CupLast

open FoamCat.Webster KLR KLR.CupCap
open Canon.Stendhal (finP finColour finContent extParams redUnit redIdeal redDot redQuotientMap)
open FloerLinks.Webster.Stendhal (boxLabels)
open Canon.KLR.SizeAlgebra (cornerIdem)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open FloerLinks.Webster.RedCut (redColours orderList cutMap cutIdeal CutAlgebra)

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra

variable {I : Type u} {l : ℕ} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q)
  (lam : Fin (l + 2) → I → ℕ) (μ g : I →₀ ℕ)

/-- The diagrams on all strands. -/
abbrev WholeAlgebra : Type (max u v) :=
  Canon.KLR.SizeAlgebra (finP hQ.toOther lam)
    (Canon.KLR.size (restWeight l μ + endsWeight l g))

/-- The idempotent of all strands in their order. -/
abbrev wholeIdem : WholeAlgebra hQ lam μ g :=
  orderIdem (finP hQ.toOther lam) _ (redColours I (l + 2))
    (orderList (restEmb l) ++ endsOrder I l)

/-- The idempotent of the order of the ends. -/
abbrev endsIdem : Canon.KLR.KLRAlgebra (finP hQ.toOther lam) (endsWeight l g) :=
  blockOrder (finP hQ.toOther lam) (endsWeight l g) (redColours I (l + 2)) (endsOrder I l)

/-- The idempotent of the order of the other strands. -/
abbrev restIdem : Canon.KLR.SizeAlgebra (finP hQ.toOther lam)
    (Canon.KLR.size (restWeight l μ)) :=
  orderIdem (finP hQ.toOther lam) _ (redColours I (l + 2)) (orderList (restEmb l))

/-- It is idempotent. -/
theorem isIdempotentElem_endsIdem : IsIdempotentElem (endsIdem hQ lam g) :=
  isIdempotentElem_blockOrder _ _ _ _

/-- It is idempotent. -/
theorem isIdempotentElem_restIdem : IsIdempotentElem (restIdem hQ lam μ) :=
  isIdempotentElem_cornerIdem _

/-- It is idempotent. -/
theorem isIdempotentElem_wholeIdem : IsIdempotentElem (wholeIdem hQ lam μ g) :=
  isIdempotentElem_cornerIdem _

/-- The idempotent of the ends and of the others. -/
abbrev pairIdem : Canon.KLR.KLRAlgebra (finP hQ.toOther lam) (endsWeight l g) ⊗[k]
    Canon.KLR.SizeAlgebra (finP hQ.toOther lam) (Canon.KLR.size (restWeight l μ)) :=
  endsIdem hQ lam g ⊗ₜ restIdem hQ lam μ

/-- It is idempotent. -/
theorem isIdempotentElem_pairIdem : IsIdempotentElem (pairIdem hQ lam μ g) := by
  rw [IsIdempotentElem, Algebra.TensorProduct.tmul_mul_tmul,
    (isIdempotentElem_endsIdem hQ lam g).eq, (isIdempotentElem_restIdem hQ lam μ).eq]

/-- The order of the labels is that of the row. -/
theorem eq_comp_one : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹ := by simp

variable [Fintype I]

/-- The corner of the other strands in the cut quotient, as a right module over theirs. -/
abbrev RestStrip : Type (max u v) :=
  Strip (NonUnitalRingHom.id (CutAlgebra (finP hQ.toOther lam) (redColours I (l + 2))
      (Canon.KLR.size (restWeight l μ))))
    ((isIdempotentElem_restIdem hQ lam μ).map
      (cutMap (finP hQ.toOther lam) (redColours I (l + 2)) (Canon.KLR.size (restWeight l μ))))
    (cutMap (finP hQ.toOther lam) (redColours I (l + 2)) (Canon.KLR.size (restWeight l μ)))
    (isIdempotentElem_restIdem hQ lam μ)

/-- The scalars pass the action. -/
instance isScalarTower_restStrip :
    IsScalarTower k (isIdempotentElem_restIdem hQ lam μ).Cornerᵐᵒᵖ (RestStrip hQ lam μ) :=
  Strip.isScalarTower_right RedCut.cutMap_smul

/-- The generator of that module. -/
def restGen : RestStrip hQ lam μ :=
  Strip.mk (cutMap _ _ _ (restIdem hQ lam μ))
    ((isIdempotentElem_restIdem hQ lam μ).map (cutMap _ _ _)).eq
    ((isIdempotentElem_restIdem hQ lam μ).map (cutMap _ _ _)).eq

/-- The diagrams that kill that generator. -/
theorem cornerAct_restGen_eq_zero_iff (z : Canon.KLR.SizeAlgebra (finP hQ.toOther lam)
    (Canon.KLR.size (restWeight l μ))) :
    cornerAct (k := k) (isIdempotentElem_restIdem hQ lam μ) (RestStrip hQ lam μ) z
        (restGen hQ lam μ) = 0 ↔
      cutMap (finP hQ.toOther lam) (redColours I (l + 2)) _
        (restIdem hQ lam μ * z * restIdem hQ lam μ) = 0 := by
  rw [cornerAct_apply]
  refine Iff.trans ⟨fun h => congrArg Strip.val h, fun h => Strip.ext h⟩ ?_
  show cutMap (finP hQ.toOther lam) (redColours I (l + 2)) _ (restIdem hQ lam μ) *
    cutMap (finP hQ.toOther lam) (redColours I (l + 2)) _
      (IsIdempotentElem.Corner.mk' (isIdempotentElem_restIdem hQ lam μ) z).val = 0 ↔ _
  rw [IsIdempotentElem.Corner.val_mk', ← map_mul, ← mul_assoc, ← mul_assoc,
    (isIdempotentElem_restIdem hQ lam μ).eq]

variable [Fact (IsParameterPolynomials C Q)] (C Q) (D : ℕ) (w₀ : List I)
  (hg : Finsupp.toMultiset g = capContent C w₀ lam (Fin.last l))

/-- What the box kills, in the corner of the two ends. -/
def boxKilledBlock :
    Submodule (isIdempotentElem_endsIdem hQ lam g).Cornerᵐᵒᵖ
      (isIdempotentElem_endsIdem hQ lam g).Corner where
  carrier := {c | boxColours hQ.toOther lam g (cornerVal c) ∈
    CupMiddle.pairKilled C Q D w₀ lam 1 hg hQ (eq_comp_one lam)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, cornerVal_zero, map_zero]
    exact zero_mem _
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, cornerVal_add, map_add] at ha hb ⊢
    exact add_mem ha hb
  smul_mem' a c hc := by
    simp only [Set.mem_ofPred_eq] at hc ⊢
    show boxColours hQ.toOther lam g (cornerVal c * cornerVal a.unop) ∈ _
    rw [map_mul (boxColours hQ.toOther lam g)]
    exact CupMiddle.mul_mem_pairKilled hg hQ (eq_comp_one lam) hc _

/-- The module of the box. -/
abbrev BoxModule : Type (max u v) := _ ⧸ boxKilledBlock C Q hQ lam g D w₀ hg

/-- Its generator. -/
def boxGen : BoxModule C Q hQ lam g D w₀ hg := Submodule.Quotient.mk 1

omit [Fintype I] in
/-- The diagrams that kill that generator. -/
theorem cornerAct_boxGen_eq_zero_iff
    (r : Canon.KLR.KLRAlgebra (finP hQ.toOther lam) (endsWeight l g)) :
    cornerAct (k := k) (isIdempotentElem_endsIdem hQ lam g) (BoxModule C Q hQ lam g D w₀ hg) r
        (boxGen C Q hQ lam g D w₀ hg) = 0 ↔
      boxColours hQ.toOther lam g (endsIdem hQ lam g * r * endsIdem hQ lam g) ∈
        CupMiddle.pairKilled C Q D w₀ lam 1 hg hQ (eq_comp_one lam) := by
  rw [cornerAct_apply, boxGen, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  show boxColours hQ.toOther lam g
    (cornerVal (1 * IsIdempotentElem.Corner.mk' (isIdempotentElem_endsIdem hQ lam g) r)) ∈
      CupMiddle.pairKilled C Q D w₀ lam 1 hg hQ (eq_comp_one lam) ↔ _
  rw [one_mul]
  exact Iff.rfl

variable {C Q D w₀}

omit [Fintype I] in
/-- The ends in their order keep what the box kills. -/
theorem boxColours_endsIdem_mul_mem
    {a : Canon.KLR.KLRAlgebra (finP hQ.toOther lam) (endsWeight l g)}
    (ha : boxColours hQ.toOther lam g a ∈
      CupMiddle.pairKilled C Q D w₀ lam 1 hg hQ (eq_comp_one lam)) :
    boxColours hQ.toOther lam g (endsIdem hQ lam g * a) ∈
      CupMiddle.pairKilled C Q D w₀ lam 1 hg hQ (eq_comp_one lam) := by
  obtain ⟨r, hr⟩ := (CupMiddle.pairEquiv (1 : Equiv.Perm (Fin (l + 2))) g hQ.toOther
    (eq_comp_one lam)).surjective (boxColours hQ.toOther lam g a)
  rw [← hr, CupMiddle.pairEquiv_mem_pairKilled] at ha
  rw [map_mul (boxColours hQ.toOther lam g), boxColours_blockOrder lam g (eq_comp_one lam), ← hr,
    ← map_mul (CupMiddle.pairEquiv _ g hQ.toOther (eq_comp_one lam)),
    CupMiddle.pairEquiv_mem_pairKilled]
  refine CupFirst.mem_boxKilledColours.2 fun b => ?_
  rw [mul_assoc, cornerValue_redUnit_mul]
  exact CupFirst.mem_boxKilledColours.1 ha b

omit [Fintype I] in
/-- What is killed in the box kills the generator. -/
theorem cornerAct_boxGen_eq_zero
    {a : Canon.KLR.KLRAlgebra (finP hQ.toOther lam) (endsWeight l g)}
    (ha : boxColours hQ.toOther lam g a ∈
      CupMiddle.pairKilled C Q D w₀ lam 1 hg hQ (eq_comp_one lam))
    (d : Canon.KLR.KLRAlgebra (finP hQ.toOther lam) (endsWeight l g)) :
    cornerAct (k := k) (isIdempotentElem_endsIdem hQ lam g) (BoxModule C Q hQ lam g D w₀ hg)
      (a * d) (boxGen C Q hQ lam g D w₀ hg) = 0 := by
  rw [cornerAct_boxGen_eq_zero_iff, ← mul_assoc, mul_assoc _ d, map_mul (boxColours _ lam g)]
  exact CupMiddle.mul_mem_pairKilled hg hQ (eq_comp_one lam)
    (boxColours_endsIdem_mul_mem hQ lam g hg ha) _

omit [Fintype I] in
/-- A black first strand in the box is killed. -/
theorem boxColours_mul_e_mem
    (u : Canon.KLR.KLRAlgebra (finP hQ.toOther lam) (endsWeight l g))
    {t : Canon.KLR.Seq (endsWeight l g)} {i : I ⊕ Fin (l + 2)} (ht : t.1[0]? = some i)
    (hi : i ∉ redColours I (l + 2)) :
    boxColours hQ.toOther lam g (u * Canon.KLR.e _ t) ∈
      CupMiddle.pairKilled C Q D w₀ lam 1 hg hQ (eq_comp_one lam) := by
  rcases i with i | m
  swap
  · exact absurd ⟨m, rfl⟩ hi
  obtain ⟨c, L, hL⟩ : ∃ c L, t.1 = c :: L := by
    rcases h : t.1 with _ | ⟨c, L⟩
    · simp [h] at ht
    · exact ⟨c, L, rfl⟩
  obtain rfl : c = Sum.inl i := by simpa [hL] using ht
  rw [map_mul (boxColours hQ.toOther lam g),
    show boxColours hQ.toOther lam g (Canon.KLR.e _ t) = Canon.KLR.e _
      (Canon.KLR.seqEquiv (finColour I (l + 2)) (mapDomain_endsWeight g) t) from
      CupFirst.colourIso_e _ _ t]
  refine CupMiddle.mul_e_mem_pairKilled_of_head hg hQ (eq_comp_one lam) _ (i := i)
    (L := L.map (finColour I (l + 2))) ?_
  rw [Canon.KLR.seqEquiv_val, hL]
  rfl

omit [Fintype I] in
/-- A dot on a red end is killed. -/
theorem boxColours_redDots_mem {r : I ⊕ Fin (l + 2)} (hr : r ∈ redColours I (l + 2))
    (u : Canon.KLR.KLRAlgebra (finP hQ.toOther lam) (endsWeight l g)) :
    boxColours hQ.toOther lam g (RedCut.redDots (finP hQ.toOther lam)
        (Canon.KLR.size (endsWeight l g)) r ⟨endsWeight l g, rfl⟩ * u) ∈
      CupMiddle.pairKilled C Q D w₀ lam 1 hg hQ (eq_comp_one lam) := by
  rw [← one_mul u, ← Canon.KLR.sum_e, Finset.sum_mul, Finset.mul_sum,
    map_sum (boxColours hQ.toOther lam g)]
  refine sum_mem fun t _ => ?_
  rw [← mul_assoc, map_mul (boxColours hQ.toOther lam g)]
  refine CupMiddle.mul_mem_pairKilled hg hQ (eq_comp_one lam) ?_ _
  obtain ⟨m, rfl⟩ := hr
  rw [RedCut.redDots, Finset.sum_mul, Finset.sum_eq_single t
    (fun q _ hq => by rw [mul_assoc, Canon.KLR.e_mul_of_ne _ hq, mul_zero]) (by simp), mul_assoc,
    Canon.KLR.e_mul_self]
  obtain ⟨a, ha⟩ := (Canon.KLR.seqEquiv (strandColour I (CupMiddle.pairColour
    (1 : Equiv.Perm (Fin (l + 2))) (Fin.last l))) rfl).surjective
    (Canon.KLR.seqEquiv (finColour I (l + 2)) (mapDomain_endsWeight g) t)
  have hval : t.1.map (finColour I (l + 2)) =
      a.1.map (strandColour I (CupMiddle.pairColour (1 : Equiv.Perm (Fin (l + 2))) (Fin.last l))) :=
    by rw [← Canon.KLR.seqEquiv_val _ rfl a, ha, Canon.KLR.seqEquiv_val]
  have hidx : t.1.idxOf (Sum.inr m) = (t.1.map (finColour I (l + 2))).idxOf (Sum.inr (m : ℕ)) := by
    induction t.1 with
    | nil => rfl
    | cons c L ih =>
      rw [List.map_cons, show (Sum.inr (m : ℕ) : I ⊕ ℕ) = finColour I (l + 2) (Sum.inr m) from rfl]
      by_cases h : c = Sum.inr m
      · simp [h]
      · rw [List.idxOf_cons_ne _ h, List.idxOf_cons_ne _ ((finColour I (l + 2)).injective.ne h), ih]
        rfl
  have hx : ∀ a, boxColours hQ.toOther lam g (Canon.KLR.x _ (endsWeight l g) a) =
      Canon.KLR.x _ _ a := CupFirst.colourIso_x _ _
  rw [map_mul (boxColours hQ.toOther lam g), hx,
    show boxColours hQ.toOther lam g (Canon.KLR.e _ t) = Canon.KLR.e _
      (Canon.KLR.seqEquiv (finColour I (l + 2)) (mapDomain_endsWeight g) t) from
      CupFirst.colourIso_e _ _ t, ← ha]
  rw [hval] at hidx
  suffices h : Canon.KLR.x (extParams hQ.toOther lam) _ ((a.1.map (strandColour I
      (CupMiddle.pairColour (1 : Equiv.Perm (Fin (l + 2))) (Fin.last l)))).idxOf
        (Sum.inr (m : ℕ))) * Canon.KLR.e _ (Canon.KLR.seqEquiv (strandColour I
      (CupMiddle.pairColour (1 : Equiv.Perm (Fin (l + 2))) (Fin.last l))) rfl a) ∈
      CupMiddle.pairKilled C Q D w₀ lam 1 hg hQ (eq_comp_one lam) by
    convert h using 4
    convert hidx
  by_cases hm : ∃ d < 2, CupMiddle.pairColour (1 : Equiv.Perm (Fin (l + 2))) (Fin.last l) d = m
  · obtain ⟨d, hd, hdm⟩ := hm
    rw [← hdm, CupFirst.idxOf_map_strandColour,
      ← embedIso_e hQ.toOther g (CupMiddle.redValue_pairColour _ (eq_comp_one lam)),
      ← embedIso_x hQ.toOther g (CupMiddle.redValue_pairColour _ (eq_comp_one lam)), ← map_mul,
      ← CupFirst.redDot_mul_e]
    exact (CupMiddle.pairEquiv_mem_pairKilled hg hQ (eq_comp_one lam)).2
      (CupFirst.mem_boxKilledColours_of_mem_redIdeal
        (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨⟨d, hd⟩, rfl⟩)))
  · have hnot : Sum.inr (m : ℕ) ∉ a.1.map (strandColour I (CupMiddle.pairColour
        (1 : Equiv.Perm (Fin (l + 2))) (Fin.last l))) := fun h => by
      obtain ⟨c, hc, hcm⟩ := List.mem_map.1 h
      rcases c with i | d
      · simp at hcm
      · exact hm ⟨d, (CupFirst.mem_inr_iff a d).1 hc, Sum.inr_injective hcm⟩
    rw [List.idxOf_eq_length_iff.2 hnot, Canon.KLR.x_out _ (le_of_eq (by
      rw [← Canon.KLR.seqEquiv_val _ rfl a, Canon.KLR.Seq.length_eq])), zero_mul]
    exact zero_mem _

/-- The cut ideal of the ends kills the generator. -/
theorem cornerAct_boxGen_of_mem_cutIdeal
    {z : Canon.KLR.SizeAlgebra (finP hQ.toOther lam) (Canon.KLR.size (endsWeight l g))}
    (hz : z ∈ cutIdeal (finP hQ.toOther lam) (redColours I (l + 2)) _) :
    cornerAct (k := k) (isIdempotentElem_endsIdem hQ lam g) (BoxModule C Q hQ lam g D w₀ hg)
      (z ⟨endsWeight l g, rfl⟩) (boxGen C Q hQ lam g D w₀ hg) = 0 := by
  refine RedCut.cutIdeal_induction' (motive := fun z =>
    cornerAct (k := k) (isIdempotentElem_endsIdem hQ lam g) (BoxModule C Q hQ lam g D w₀ hg)
      (z ⟨endsWeight l g, rfl⟩) (boxGen C Q hQ lam g D w₀ hg) = 0) ?_ (fun x y hx hy => ?_)
    (fun i hi u s => ?_) (fun i hi u s => ?_) hz
  · rw [Pi.zero_apply, map_zero]; rfl
  · rw [Pi.add_apply, map_add, LinearMap.add_apply, hx, hy, add_zero]
  · rw [Pi.mul_apply, Pi.mul_apply]
    refine cornerAct_boxGen_eq_zero hQ lam g hg ?_ _
    rw [← mul_one (Canon.KLR.SizeAlgebra.colour (finP hQ.toOther lam) 0 i ⟨endsWeight l g, rfl⟩),
      ← Canon.KLR.sum_e, Finset.mul_sum, Finset.mul_sum,
      map_sum (boxColours hQ.toOther lam g)]
    refine sum_mem fun t _ => ?_
    rw [Canon.KLR.SizeAlgebra.colour_mul_e]
    split_ifs with ht
    · exact boxColours_mul_e_mem hQ lam g hg _ ht hi
    · rw [mul_zero, map_zero (boxColours hQ.toOther lam g)]
      exact zero_mem _
  · rw [Pi.mul_apply, Pi.mul_apply]
    refine cornerAct_boxGen_eq_zero hQ lam g hg ?_ _
    rw [← (RedCut.redDots_comm ?_ _).eq]
    · exact boxColours_redDots_mem hQ lam g hg hi _
    · obtain ⟨m, rfl⟩ := hi
      show endsWeight l g (Sum.inr m) ≤ 1
      rw [← Finsupp.count_toMultiset, ← Multiset.count_filter_of_pos
        (p := (· ∈ redColours I (l + 2))) ⟨m, rfl⟩,
        show Multiset.filter (· ∈ redColours I (l + 2)) (Finsupp.toMultiset (endsWeight l g)) =
          ((endsOrder I l : List (I ⊕ Fin (l + 2))) : Multiset (I ⊕ Fin (l + 2))) by
            convert filter_endsWeight g,
        Multiset.coe_count]
      exact List.nodup_iff_count_le_one.1 (by simp [Fin.ext_iff]) _

/-- Every element of the tensor product of the two modules is a multiple of the generator. -/
theorem exists_op_smul_generator {hf : IsIdempotentElem (pairIdem hQ lam μ g)}
    (m : BoxModule C Q hQ lam g D w₀ hg ⊗[k] RestStrip hQ lam μ) :
    letI := twoBlockModule (hf₀ := isIdempotentElem_endsIdem hQ lam g)
      (hf₁ := isIdempotentElem_restIdem hQ lam μ) hf (BoxModule C Q hQ lam g D w₀ hg)
      (RestStrip hQ lam μ)
    ∃ a : hf.Corner, op a • (boxGen C Q hQ lam g D w₀ hg ⊗ₜ[k] restGen hQ lam μ) = m := by
  let := twoBlockModule (hf₀ := isIdempotentElem_endsIdem hQ lam g)
    (hf₁ := isIdempotentElem_restIdem hQ lam μ) hf (BoxModule C Q hQ lam g D w₀ hg)
    (RestStrip hQ lam μ)
  induction m using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [op_zero, zero_smul]⟩
  | add m m' hm hm' =>
    obtain ⟨a, rfl⟩ := hm
    obtain ⟨a', rfl⟩ := hm'
    exact ⟨a + a', (congrArg (· • _) (op_add a a')).trans (add_smul (op a) (op a') _)⟩
  | tmul x y =>
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v, hv⟩ := RedCut.cutMap_surjective y.val
    let v' := restIdem hQ lam μ * v * restIdem hQ lam μ
    have hv₁ : restIdem hQ lam μ * v' = v' := by
      simp only [v', ← mul_assoc, (isIdempotentElem_restIdem hQ lam μ).eq]
    have hv₂ : v' * restIdem hQ lam μ = v' := by
      simp only [v', mul_assoc, (isIdempotentElem_restIdem hQ lam μ).eq]
    refine ⟨toCorner hf (cornerVal u ⊗ₜ[k] v')
      (by rw [Algebra.TensorProduct.tmul_mul_tmul, hv₁, mul_cornerVal])
      (by rw [Algebra.TensorProduct.tmul_mul_tmul, hv₂, cornerVal_mul_self]), ?_⟩
    show blockAct (isIdempotentElem_endsIdem hQ lam g) (isIdempotentElem_restIdem hQ lam μ)
      (BoxModule C Q hQ lam g D w₀ hg) (RestStrip hQ lam μ) (cornerVal u ⊗ₜ[k] v')
      (boxGen C Q hQ lam g D w₀ hg ⊗ₜ[k] restGen hQ lam μ) = _
    rw [blockAct_tmul, TensorProduct.map_tmul, cornerAct_corner]
    refine congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_
    · rw [boxGen, ← Submodule.Quotient.mk_smul]
      exact congrArg _ (one_mul u)
    · rw [cornerAct_apply]
      refine Strip.ext ?_
      show cutMap (finP hQ.toOther lam) (redColours I (l + 2)) _ (restIdem hQ lam μ) *
        cutMap (finP hQ.toOther lam) (redColours I (l + 2)) _
          (IsIdempotentElem.Corner.mk' (isIdempotentElem_restIdem hQ lam μ) v').val = y.val
      rw [IsIdempotentElem.Corner.val_mk', hv₁, hv₂, ← map_mul, hv₁]
      show cutMap _ _ _ (restIdem hQ lam μ * v * restIdem hQ lam μ) = _
      rw [map_mul, map_mul, hv]
      exact (congrArg (· * _) y.left_val).trans y.val_right

variable {μ} {hf : IsIdempotentElem (pairIdem hQ lam μ g)}

/-- **What vanishes in the block vanishes in the induced module.** -/
theorem inducedClass_eq_zero_of_toBlock {z : WholeAlgebra hQ lam μ g}
    (hz : toBlock hQ.toOther lam (size_add μ g) z = 0) :
    letI := twoBlockModule (hf₀ := isIdempotentElem_endsIdem hQ lam g)
      (hf₁ := isIdempotentElem_restIdem hQ lam μ) hf (BoxModule C Q hQ lam g D w₀ hg)
      (RestStrip hQ lam μ)
    inducedClass (hf := hf)
      (j := lastBlock (finP hQ.toOther lam) (endsWeight l g) (restWeight l μ))
      (he := isIdempotentElem_wholeIdem hQ lam μ g)
      (boxGen C Q hQ lam g D w₀ hg ⊗ₜ[k] restGen hQ lam μ) z = 0 := by
  let := twoBlockModule (hf₀ := isIdempotentElem_endsIdem hQ lam g)
    (hf₁ := isIdempotentElem_restIdem hQ lam μ) hf (BoxModule C Q hQ lam g D w₀ hg)
    (RestStrip hQ lam μ)
  let μ' : Canon.KLR.SizeWeight (I ⊕ Fin (l + 2))
      (Canon.KLR.size (restWeight l μ + endsWeight l g)) :=
    ⟨restWeight l μ + endsWeight l g, rfl⟩
  let P' := finP hQ.toOther lam
  have hfc : finContent (μ + g) (size_add μ g) = μ' := Subtype.ext (finContent_eq μ g)
  have hcut : Pi.single (M := fun W : Canon.KLR.SizeWeight (I ⊕ Fin (l + 2))
      (Canon.KLR.size (restWeight l μ + endsWeight l g)) => Canon.KLR.KLRAlgebra P' W.1) μ' 1 * z ∈
        cutIdeal P' (redColours I (l + 2)) _ := by
    rw [← RedCut.cutMap_eq_zero, map_mul,
      show cutMap P' (redColours I (l + 2)) _ (Pi.single μ' 1) =
        RedCut.cutValue hQ.toOther lam (size_add μ g) 1 by
        rw [← map_one (redQuotientMap hQ.toOther lam (μ + g)), RedCut.cutValue_mk, map_one, hfc],
      ← RedCut.blockValue_cutProj]
    exact (congrArg (RedCut.blockValue hQ.toOther lam (size_add μ g)) hz).trans (map_zero _)
  have hnd : (orderList (restEmb l) ++ endsOrder I l : List (I ⊕ Fin (l + 2))).Nodup := by
    rw [← orderList_one]
    exact (List.nodup_finRange (l + 2)).map fun a b h => by simpa using Sum.inr_injective h
  refine Eq.trans ?_ (inducedClass_lastBlock_eq_zero_of_mem_cutIdeal (hf := hf)
    (by convert filter_endsWeight g) (by convert filter_restWeight μ) hnd
    (boxGen C Q hQ lam g D w₀ hg)
    (restGen hQ lam μ) (fun x hx => cornerAct_boxGen_of_mem_cutIdeal hQ lam g hg hx)
    (fun x hx => (cornerAct_restGen_eq_zero_iff hQ lam μ x).2 (RedCut.cutMap_eq_zero.2
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hx)))) hcut)
  refine congrArg (BalancedTensorProduct.tmulHom _ _ _ _) (Strip.ext ?_)
  rw [val_stripBelow, val_stripBelow, ← single_lastBlock_apply]
  funext W
  rcases eq_or_ne W μ' with rfl | hW
  · simp [Pi.mul_apply, μ']
  · have h0 : W ≠ ⟨restWeight l μ + endsWeight l g, rfl⟩ := hW
    simp [Pi.mul_apply, Pi.single, Function.update, h0]

end FloerLinks.Webster.CupLast

end
