/-
The values of diagrams with crossing red strands, with actions and products.
-/
import Canon.FoamCategories.Webster.Proofs.RedKLR.StackQuotient

/-!
# Diagrams with crossing red strands between the orders of the red colours

For every order `π` the diagrams of `B̃_σ` of the labels read in that order have values between
the orders `π` and `σ * π` in the KLR algebra of the extended datum modulo red dots. The algebras
at the two ends act by their values in the corners of these orders, a diagram over a diagram has
the product of the values, a change of the order of the colours moves `π`, and for one crossing in
the order of the labels the values are those of `crossingMap`.

## Main definitions

* `FloerLinks.Webster.RedKLR.quotientVal`: the values on `B̃_σ`.

## Main statements

* `FloerLinks.Webster.RedKLR.quotientVal_top`, `FloerLinks.Webster.RedKLR.quotientVal_bottom`:
  the two actions.
* `FloerLinks.Webster.RedKLR.spanVal_composeSpan`: the product.
* `FloerLinks.Webster.RedKLR.orderQuotientIso_spanVal`: the change of the order.
* `FloerLinks.Webster.RedKLR.quotientVal_eq_crossingMap`: one crossing.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.Stendhal (Triple RedAlgebra redIdeal redQuotientMap redUnit redEmbedding Realises
  extParams redContent)
open KLR KLR.StendhalTriple
open KLR.WStendhalDiagram (IsStack IsReducedFor Raw redPerm redCross genPieces isStack_genPieces
  rawWord rawGen rawGenBottom rawWordBottom prepend toSpan)
open KLR.StendhalAlgebra (Gen genTop genBottom)
open KLRAlgebra (lo hi)
open FoamCat.Webster (crossingPerm)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {l : ℕ} {k : Type v} [Field k] {lam' : Fin l → I → ℕ} {ν : Multiset I}
  {w : Equiv.Perm (Fin l)}

/-- Every combination of diagrams is that of a combination of lists. -/
theorem toSpan_surjective :
    Function.Surjective (toSpan (k := k) (lam := lam') (ν := ν) w) := fun x => by
  induction x using WStendhalModule.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add _ _ _⟩
  | smul i c =>
    obtain ⟨D, -, -, hi⟩ := exists_of_eq_toSpan (k := k) i
    exact ⟨c • Finsupp.single (i.1.relabel lam', D, i.2.1) 1, by rw [map_smul, hi]⟩

variable {C : QuantumGroup.CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  (hQ : IsParameterPolynomials C Q) (lam : Fin l → I → ℕ) {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) (π σ τ : Equiv.Perm (Fin l))

/-- The value of the pieces of a generating diagram. -/
theorem stackVal_genPieces (g : Gen (lam ∘ ⇑π⁻¹) ν) :
    stackVal hν hQ.toOther lam π ((genPieces lam' g).map Sum.inl) ((genTop g).relabel lam') =
      orderEmbedding hQ.toOther lam μ π (StendhalAlgebra.toOther hQ (lam ∘ ⇑π⁻¹) hν
        (StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g))) := by
  have hg := isStack_genPieces lam' g
  rw [stackVal_black hν lam hQ π hg, ← idem_mul_listVal_genPieces Q (lam := lam') g]
  exact congrArg (orderEmbedding _ _ _ _ <| StendhalAlgebra.toOther _ _ _ ·)
    (idem_mul_listVal_mul_idem Q (μ := lam ∘ ⇑π⁻¹) hg).symm

/-- Pieces of Stendhal diagrams attached below lists multiply the values by theirs. -/
theorem rawVal_rawWordBottom {π' : Equiv.Perm (Fin l)} (hπ : π' = σ * π)
    (p : FreeAlgebra k (Gen (lam ∘ ⇑π'⁻¹) ν)) (y : Raw lam' ν →₀ k) :
    rawVal hQ lam hν π (reducedPart σ [] ((rawWordBottom p).unop y)) =
      rawVal hQ lam hν π (reducedPart σ [] y) * orderEmbedding hQ.toOther lam μ π'
        (StendhalAlgebra.toOther hQ (lam ∘ ⇑π'⁻¹) hν (StendhalAlgebra.mk Q _ p)) := by
  have hend : ∀ {L : List (WStendhalDiagram.Piece lam' ν)}, IsReducedFor σ L →
      (redPerm L)⁻¹ * π = π' := fun h => by rw [h.1, inv_inv, hπ]
  induction p using FreeAlgebra.induction generalizing y with
  | grade0 r =>
    rw [AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
      Module.algebraMap_end_apply, map_smul, map_smul, AlgHom.commutes, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, map_smul, orderEmbedding_one, mul_smul_comm]
    congr 1
    refine LinearMap.congr_fun (WStendhalDiagram.raw_ext
      (f := rawVal hQ lam hν π ∘ₗ reducedPart σ [])
      (g := LinearMap.mulRight k (orderUnit hQ.toOther lam μ π') ∘ₗ
        rawVal hQ lam hν π ∘ₗ reducedPart σ []) fun ⟨a, L, b⟩ => ?_) y
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, reducedPart_single, List.nil_append]
    split_ifs with hr
    swap
    · simp
    rw [rawVal_single]
    split_ifs with hL
    swap
    · rw [zero_mul]
    rw [stackVal, orderUnit, ← map_mul, Finset.mul_sum,
      e_mul_stackWord hν hQ.toOther lam π hL, hend hr,
      Finset.sum_eq_single (a.toTriple hν), mul_assoc, Canon.KLR.e_mul_self]
    · intro z _ hz
      rw [mul_assoc, Canon.KLR.e_mul_of_ne _ fun e => hz (orderSeq_injective μ _ e).symm,
        mul_zero]
    · simp
  | grade1 g =>
    refine LinearMap.congr_fun (WStendhalDiagram.raw_ext
      (f := rawVal hQ lam hν π ∘ₗ reducedPart σ [] ∘ₗ
        (rawWordBottom (lam := lam') (FreeAlgebra.ι k g)).unop)
      (g := LinearMap.mulRight k _ ∘ₗ rawVal hQ lam hν π ∘ₗ reducedPart σ [])
      fun ⟨a, L, b⟩ => ?_) y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, ← stackVal_genPieces (lam' := lam') hQ lam hν π' g, rawWordBottom,
      FreeAlgebra.lift_ι_apply, MulOpposite.unop_op, rawGenBottom,
      Finsupp.linearCombination_single, one_smul, reducedPart_single, List.nil_append]
    have hg := isStack_genPieces lam' g
    have hb : IsReducedFor σ (L ++ (genPieces lam' g).map Sum.inl) ↔ IsReducedFor σ L := by
      simpa using isReducedFor_append_black (w := σ) (U := L) (genPieces lam' g) []
    by_cases ha : a = (genTop g).relabel lam'
    · subst ha
      rw [if_pos rfl, reducedPart_single, List.nil_append, if_congr hb rfl rfl]
      by_cases hr : IsReducedFor σ L
      swap
      · simp [hr]
      rw [if_pos hr, if_pos hr, rawVal_single, rawVal_single]
      by_cases hL : IsStack L ((genTop g).relabel lam') b
      · rw [if_pos (hL.append hg), if_pos hL, stackVal_append hν _ _ π hL, hend hr]
      · rw [if_neg hL, zero_mul, if_neg fun h => hL ?_]
        obtain ⟨c, h1, h2⟩ := IsStack.split h
        exact (hg.top_unique h2) ▸ h1
    · rw [if_neg ha, map_zero, map_zero]
      split_ifs with hr
      swap
      · simp
      rw [rawVal_single]
      split_ifs with hL
      swap
      · rw [zero_mul]
      rw [stackVal, e_mul_stackWord hν hQ.toOther lam π hL, hend hr, map_mul, mul_assoc,
        orderIdem_mul_stackVal_of_ne hν _ _ _ ha, mul_zero]
  | mul p q hp hq =>
    rw [map_mul, MulOpposite.unop_mul, Module.End.mul_apply, hq, hp, map_mul, map_mul,
      orderEmbedding_mul, mul_assoc]
  | add p q hp hq =>
    rw [map_add, MulOpposite.unop_add, LinearMap.add_apply, map_add, map_add, hp, hq, map_add,
      map_add, map_add, mul_add]

/-- The values on `B̃_σ` of labels that are `lam` in the order `π`. -/
def quotientVal (h : lam' = lam ∘ ⇑π⁻¹) : LocalWQuotient Q lam' σ ν →ₗ[k]
    RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ :=
  (WStendhalDiagram.localRelationSpan Q lam' σ ν).liftQ
    (spanVal hQ lam lam' hν π σ) fun x hx => by
      subst h
      exact LinearMap.mem_ker.2 (spanVal_localRelationSpan hQ lam hν π hx)

variable (h : lam' = lam ∘ ⇑π⁻¹)

/-- The value of a class. -/
theorem quotientVal_mk (x : WStendhalModule k lam' σ ν) :
    quotientVal hQ lam hν π σ h (LocalWQuotient.mk x) = spanVal hQ lam lam' hν π σ x :=
  rfl

/-- The algebra at the top acts by its values in the order `π`. -/
theorem quotientVal_top (p : FreeAlgebra k (Gen lam' ν))
    (x : LocalWQuotient Q lam' σ ν) :
    quotientVal hQ lam hν π σ h
        (LocalWQuotient.topAction Q lam' σ ν (StendhalAlgebra.mk Q lam' p) x) =
      orderEmbedding hQ.toOther lam μ π (StendhalAlgebra.toOther hQ _ hν
          (h ▸ StendhalAlgebra.mk Q lam' p)) * quotientVal hQ lam hν π σ h x := by
  subst h
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨y, rfl⟩ := toSpan_surjective x
  show quotientVal hQ lam hν π σ rfl (LocalWQuotient.topAction Q _ σ ν
    (StendhalAlgebra.mk Q _ p) (LocalWQuotient.mk _)) = _ * quotientVal hQ lam hν π σ rfl
      (LocalWQuotient.mk _)
  rw [LocalWQuotient.topAction_mk, WStendhalDiagram.top_toSpan, quotientVal_mk, quotientVal_mk,
    spanVal_toSpan, spanVal_toSpan, reducedPart_rawWord, rawVal_rawWord]

/-- The algebra at the bottom acts by its values in the order `σ * π`. -/
theorem quotientVal_bottom {π' : Equiv.Perm (Fin l)} (hπ : π' = σ * π)
    (h' : lam' ∘ ⇑σ⁻¹ = lam ∘ ⇑π'⁻¹) (p : FreeAlgebra k (Gen (lam' ∘ ⇑σ⁻¹) ν))
    (x : LocalWQuotient Q lam' σ ν) :
    quotientVal hQ lam hν π σ h ((LocalWQuotient.bottomAction Q lam' σ ν
        (StendhalAlgebra.mk Q _ p)).unop x) =
      quotientVal hQ lam hν π σ h x * orderEmbedding hQ.toOther lam μ π'
        (StendhalAlgebra.toOther hQ _ hν (h' ▸ StendhalAlgebra.mk Q _ p)) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨y, rfl⟩ := toSpan_surjective x
  show quotientVal hQ lam hν π σ h ((LocalWQuotient.bottomAction Q _ σ ν
    (StendhalAlgebra.mk Q _ p)).unop (LocalWQuotient.mk _)) = quotientVal hQ lam hν π σ h
      (LocalWQuotient.mk _) * _
  rw [LocalWQuotient.bottomAction_mk, WStendhalDiagram.bottom_toSpan, quotientVal_mk,
    quotientVal_mk, spanVal_toSpan, spanVal_toSpan]
  generalize hlam : lam' ∘ ⇑σ⁻¹ = lam'' at p h'
  subst h'
  exact rawVal_rawWordBottom hQ lam hν π σ hπ p y

/-- Reading pieces for other labels keeps their values. -/
theorem stackVal_relabel {lam'' : Fin l → I → ℕ} (L : List (WStendhalDiagram.Piece lam' ν))
    (b : StendhalTriple lam' ν) :
    stackVal hν hQ.toOther lam π (L.map (relabelPiece lam'')) (b.relabel lam'') =
      stackVal hν hQ.toOther lam π L b := by
  rw [stackVal, stackVal, stackWord, stackWord, List.map_map]
  congr 3
  refine List.map_congr_left fun p _ => ?_
  rcases p with (⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | ⟨m, s⟩ <;> rfl

/-- **A diagram over a diagram has the product of the values.** -/
theorem spanVal_composeSpan
    (hlen : WStendhalDiagram.inversions (τ * σ) =
      WStendhalDiagram.inversions σ + WStendhalDiagram.inversions τ)
    (x : WStendhalModule k lam' σ ν) (y : WStendhalModule k (lam' ∘ ⇑σ⁻¹) τ ν) :
    spanVal hQ lam lam' hν π (τ * σ) (composeSpan hlen x y) =
      spanVal hQ lam lam' hν π σ x * spanVal hQ lam (lam' ∘ ⇑σ⁻¹) hν (σ * π) τ y := by
  obtain ⟨z, rfl⟩ := toSpan_surjective y
  induction x using WStendhalModule.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_mul]
  | smul i c =>
    simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc]
    congr 1
    obtain ⟨b, t, d⟩ := i
    induction d using Quot.ind with
    | mk D =>
      have hD := D.2.1
      refine (congrArg (spanVal hQ lam lam' hν π (τ * σ))
        (composeSpan_toSpan_right hlen b t D.1 D.2.1 D.2.2 z)).trans ?_
      rw [spanVal_toSpan, spanVal_toSpan,
        show (WStendhalModule.of ⟨b, t, Quot.mk _ D⟩ : WStendhalModule k lam' σ ν) =
          toSpan (k := k) σ (Finsupp.single (b.relabel lam', D.1, t) 1) from
            (WStendhalDiagram.toSpan_of D.2.1 D.2.2).symm,
        spanVal_toSpan, reducedPart_single, List.nil_append, if_pos D.2.2, rawVal_single,
        if_pos D.2.1, overRaw, LinearMap.comp_apply]
      refine LinearMap.congr_fun (WStendhalDiagram.raw_ext
        (f := rawVal hQ lam hν π ∘ₗ reducedPart (τ * σ) [] ∘ₗ prepend D.1 t ∘ₗ relabelRaw lam')
        (g := LinearMap.mulLeft k (stackVal hν hQ.toOther lam π D.1 t) ∘ₗ
          rawVal hQ lam hν (σ * π) ∘ₗ reducedPart τ [])
        fun ⟨a, L, c⟩ => ?_) z
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, relabelRaw_single, prepend,
        Finsupp.linearCombination_single, one_smul, reducedPart_single, List.nil_append]
      by_cases hs : IsStack D.1 (c.relabel lam') t
      · rw [if_pos hs, reducedPart_single, List.nil_append,
          if_congr ((isReducedFor_append_iff_right hlen D.2.2).trans isReducedFor_relabel) rfl rfl]
        split_ifs with hr
        swap
        · simp
        rw [rawVal_single, rawVal_single]
        by_cases hL : IsStack L a c
        · rw [if_pos (hs.append (isStack_relabel.2 hL)), if_pos hL, stackVal_append hν _ _ π hs,
            stackVal_relabel, D.2.2.1, inv_inv]
        · rw [if_neg hL, mul_zero, if_neg fun h => hL (isStack_relabel.1
            ((isStack_append_iff_right hs).1 h))]
      · rw [if_neg hs, map_zero, map_zero]
        split_ifs
        swap
        · simp
        rw [rawVal_single]
        split_ifs
        swap
        · rw [mul_zero]
        rw [stackVal, e_mul_stackWord hν hQ.toOther lam π hD, D.2.2.1, inv_inv, map_mul,
          mul_assoc]
        have hne : (b : StendhalTriple (lam' ∘ ⇑σ⁻¹) ν) ≠ c := fun e => hs (by rw [← e]; exact hD)
        have h0 := orderIdem_mul_stackVal_of_ne hν hQ.toOther lam (σ * π) (L := L) hne
        rw [show ((b.relabel lam').toTriple hν) = b.toTriple hν from rfl, h0, mul_zero]

/-- The change of the order of the colours on the words of pieces. -/
theorem orderIso_stackWord (L : List (WStendhalDiagram.Piece lam' ν)) :
    orderIso hQ.toOther lam μ π (stackWord μ hQ.toOther (lam ∘ ⇑π⁻¹) L) =
      stackWord μ hQ.toOther lam L := by
  rw [stackWord, stackWord, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  rcases p with (⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | ⟨m, s⟩ <;>
    first | exact orderIso_x .. | exact orderIso_tau ..

/-- The change of the order of the colours on the idempotents. -/
theorem orderIso_e_orderSeq (z : Triple μ l) :
    orderIso hQ.toOther lam μ π (Canon.KLR.e _ (orderSeq μ σ z)) =
      Canon.KLR.e (extParams hQ.toOther lam) (orderSeq μ (σ * π) z) := by
  rw [orderIso_e]
  exact congrArg _ (Canon.KLR.Seq.ext (orderSeq_mul_val σ π z).symm)

/-- **The change of the order of the colours moves the order of the values.** -/
theorem orderQuotientIso_spanVal (x : WStendhalModule k lam' τ ν) :
    orderQuotientIso hQ.toOther lam μ π (spanVal hQ (lam ∘ ⇑π⁻¹) lam' hν σ τ x) =
      spanVal hQ lam lam' hν (σ * π) τ x := by
  obtain ⟨y, rfl⟩ := toSpan_surjective x
  rw [spanVal_toSpan, spanVal_toSpan]
  refine LinearMap.congr_fun (WStendhalDiagram.raw_ext
    (f := (orderQuotientIso hQ.toOther lam μ π).toLinearMap ∘ₗ rawVal hQ (lam ∘ ⇑π⁻¹) hν σ)
    (g := rawVal hQ lam hν (σ * π)) fun z => ?_) (reducedPart τ [] y)
  rw [LinearMap.comp_apply, rawVal_single, rawVal_single]
  split_ifs
  · rw [AlgEquiv.toLinearMap_apply, stackVal, stackVal, orderQuotientIso_mk, map_mul,
      orderIso_e_orderSeq, orderIso_stackWord]
  · exact map_zero _

/-- The trivial change of the order of the colours changes nothing. -/
theorem orderIso_one (r : RedAlgebra hQ.toOther lam μ) :
    orderIso hQ.toOther lam μ 1 r = r := by
  refine AlgHom.congr_fun (Canon.KLR.algHom_ext (fun s => ?_) (fun a => orderIso_x _ _ _ _ a)
    fun a => orderIso_tau _ _ _ _ a :
    (orderIso hQ.toOther lam μ 1).toAlgHom = AlgHom.id k (RedAlgebra hQ.toOther lam μ)) r
  refine (orderIso_e hQ.toOther lam μ 1 s).trans (congrArg _ (Canon.KLR.Seq.ext ?_))
  show s.1.map (orderColour I (1 : Equiv.Perm (Fin l))) = s.1
  refine List.map_id'' (fun c => ?_) _
  rcases c with c | m
  · rfl
  · show Sum.inr (labelPerm (1 : Equiv.Perm (Fin l)) m) = Sum.inr m
    congr 1
    by_cases hm : m < l
    · exact labelPerm_val 1 ⟨m, hm⟩
    · exact labelPerm_of_le _ (not_lt.1 hm)

/-- In the order of the labels the map from their algebra is that onto the corner. -/
theorem orderEmbedding_one_perm (t : Canon.StendhalAlgebra hQ.toOther lam μ) :
    orderEmbedding hQ.toOther lam μ 1 t = (redEmbedding hQ.toOther lam μ t).val := by
  refine (orderEmbedding_apply (P := hQ.toOther) (lam := lam) (μ := μ) 1 t).trans ?_
  obtain ⟨r, hr⟩ := Ideal.Quotient.mkₐ_surjective k (redIdeal hQ.toOther lam μ)
    (redEmbedding hQ.toOther lam μ t).val
  exact (congrArg (orderQuotientIso hQ.toOther lam μ 1) hr.symm).trans
    ((orderQuotientIso_mk hQ.toOther lam μ 1 r).trans
      ((congrArg _ (orderIso_one hQ lam r)).trans hr))

/-- **For one crossing the values are those of `crossingMap`.** -/
theorem quotientVal_eq_crossingMap (i : Fin (l - 1))
    (y : LocalWQuotient Q lam (crossingPerm i) ν) :
    quotientVal (lam' := lam) hQ lam hν 1 (crossingPerm i) rfl y =
      (crossingMap hQ lam i hν y).1 := by
  induction y using induction_crossing with
  | zero => rw [map_zero, map_zero, ZeroMemClass.coe_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, Submodule.coe_add]
  | smul c a ha => rw [map_smul, map_smul, ha, Submodule.coe_smul]
  | crossing s hs =>
    rw [crossingMap_crossingClass hν hs]
    show quotientVal (lam' := lam) hQ lam hν 1 (crossingPerm i) rfl (LocalWQuotient.mk
      (toSpan (crossingPerm i) (Finsupp.single (s, [redCross i s], s) 1))) = _
    refine (quotientVal_mk (lam' := lam) hQ lam hν 1 _ rfl _).trans ?_
    rw [spanVal_toSpan]
    have hr : IsReducedFor (crossingPerm i) [redCross i s] := by
      refine ⟨by simp [redPerm, redCross, WStendhalDiagram.Piece.redPerm, crossingPerm], ?_⟩
      simp [redCross, WStendhalDiagram.Piece.redCount, crossingPerm,
        FoamCat.Webster.inversions_swap_lo_hi]
    rw [reducedPart_single, List.nil_append, if_pos hr, rawVal_single,
      if_pos (show IsStack [redCross i s] s s from ⟨hs, rfl, rfl⟩), stackVal, tauE,
      stackWord_cons, stackWord_nil, mul_one]
    refine congrArg _ ?_
    refine (e_mul_pieceWord hν hQ.toOther lam (1 : Equiv.Perm (Fin l)) (p := redCross i s) hs).trans ?_
    simp [pieceWord, redCross, WStendhalDiagram.Piece.redPerm, WStendhalDiagram.Piece.bottom,
      crossingPerm, bottomSeq]
  | top g y hy =>
    rw [crossingMap_top, ← hy, topEmbedding_apply, ← orderEmbedding_one_perm]
    exact quotientVal_top (lam' := lam) hQ lam hν 1 _ rfl (FreeAlgebra.ι k g) y
  | bot g y hy =>
    rw [crossingMap_bottom, ← hy, bottomEmbedding, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    exact quotientVal_bottom (lam' := lam) hQ lam hν 1 _ rfl (mul_one _).symm rfl (FreeAlgebra.ι k g) y

end FloerLinks.Webster.RedKLR

end
