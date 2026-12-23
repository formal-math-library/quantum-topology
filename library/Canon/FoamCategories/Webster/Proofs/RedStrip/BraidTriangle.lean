/-
The two splittings of three crossings of neighbouring red strands.
-/
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidValue
import Canon.FoamCategories.Webster.Proofs.RedStrip.BlockProduct
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Triple
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Pair
import Canon.FoamCategories.Webster.Proofs.RedKLR.Surjective
import Canon.Lemmas.FurtherTheory.Webster.FirstCrossings
import Canon.Lemmas.FloerLinks.Webster.BraidingSplit

/-!
# Three neighbouring red strands reversed

The strip from an order to the one with three neighbours reversed is spanned by diagrams with the
three next to each other, crossed thrice. The bare triangle splits below either of its first
crossings, by the braid move, so the common part of the two spans of products takes all values in
the strip.

## Main statements

* `FloerLinks.Webster.RedStrip.exists_mem_inf_mulRange`: the values on the common part.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedStrip

universe u v

open Canon.Stendhal (Triple redQuotientMap redCount finP finContent finColour finRelabel
  mapDomain_finContent)
open Canon.KLR (SizeAlgebra seqEquiv)
open Canon.KLR.SizeAlgebra (E T cornerIdem T_mul_E)
open KLR KLR.StendhalTriple RedKLR RedCut MulOpposite
open KLR.WStendhalDiagram (inversions IsStack IsReducedFor toSpan redCross CrossingMove
  localRelationSpan)
open KLRAlgebra (lo hi)
open FurtherTheory.Webster (smul_mem_mulRange op_smul_mem_mulRange
  braidingClass_append_mem_mulRange)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

section Lists

variable {I : Type u} {l : ℕ}

/-- Three neighbours in the list of all places. -/
theorem exists_finRange_split {a b : Fin (l - 1)} (hab : hi a = lo b) :
    ∃ L₁ L₂, List.finRange l = L₁ ++ lo a :: hi a :: hi b :: L₂ ∧ L₁.length = a := by
  have hb : (b : ℕ) = a + 1 := (congrArg Fin.val hab).symm
  have hlt : (a : ℕ) + 2 < (List.finRange l).length := by
    rw [List.length_finRange]; omega
  refine ⟨(List.finRange l).take a, (List.finRange l).drop (a + 2 + 1), ?_, by
    rw [List.length_take]; omega⟩
  conv_lhs => rw [← List.take_append_drop a (List.finRange l),
    List.drop_eq_getElem_cons (by omega : (a : ℕ) < _),
    List.drop_eq_getElem_cons (by omega : (a : ℕ) + 1 < _), List.drop_eq_getElem_cons hlt]
  simp only [List.getElem_finRange]
  refine congrArg _ (congr (congrArg List.cons (Fin.ext rfl))
    (congr (congrArg List.cons (Fin.ext rfl)) (congr (congrArg List.cons (Fin.ext ?_)) rfl)))
  change (a : ℕ) + 2 = b + 1
  omega

/-- The red strands of a list in an order are as many as the order is long. -/
theorem redCount_map_getLeft? {u : List (I ⊕ Fin l)} {L : List (I ⊕ Fin l)}
    (hu : u ∈ orderLists (redColours I l) L) : redCount (u.map Sum.getLeft?) = L.length := by
  subst hu
  induction u with
  | nil => rfl
  | cons c u ih => rcases c with c | c <;> simpa [redColours] using ih

/-- A red colour that is not in an order is not in its lists. -/
theorem not_mem_of_orderLists {u L : List (I ⊕ Fin l)}
    (hu : u ∈ orderLists (redColours I l) L) {x : Fin l} (hx : Sum.inr x ∉ L) :
    Sum.inr x ∉ u := fun hm => hx <| by
  rw [← hu]
  exact List.mem_filter.2 ⟨hm, by simp [redColours]⟩

variable (I) in
/-- The order of three neighbours reversed, and its own order. -/
theorem exists_orderList_split {a b : Fin (l - 1)} (hab : hi a = lo b) {ρ : Equiv.Perm (Fin l)}
    (ea : redSwap a * redSwap b * redSwap a = ρ) :
    ∃ l₁ l₂ : List (I ⊕ Fin l), l₁.length = a ∧
      (l₁ ++ Sum.inr (lo a) :: Sum.inr (hi a) :: Sum.inr (hi b) :: l₂).Nodup ∧
      orderList (I := I) ((1 : Equiv.Perm (Fin l))⁻¹).toEmbedding =
        l₁ ++ Sum.inr (lo a) :: Sum.inr (hi a) :: Sum.inr (hi b) :: l₂ ∧
      orderList (I := I) (ρ⁻¹).toEmbedding =
        l₁ ++ Sum.inr (hi b) :: Sum.inr (hi a) :: Sum.inr (lo a) :: l₂ := by
  obtain ⟨L₁, L₂, hL, hL₁⟩ := exists_finRange_split hab
  have hnd : (L₁ ++ lo a :: hi a :: hi b :: L₂).Nodup := hL ▸ List.nodup_finRange l
  have hb : (b : ℕ) = a + 1 := (congrArg Fin.val hab).symm
  refine ⟨L₁.map Sum.inr, L₂.map Sum.inr, by rw [List.length_map, hL₁],
    by simpa using hnd.map (Sum.inr_injective (α := I)), by simp [orderList, hL], ?_⟩
  have hinv : ρ⁻¹ = ρ := by
    rw [← ea, mul_inv_rev, mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv, ← mul_assoc]
  have hfix : ∀ x : Fin l, x ∈ L₁ ∨ x ∈ L₂ → ρ x = x := by
    intro x hx
    have h0 : x ≠ lo a ∧ x ≠ hi a ∧ x ≠ hi b := by
      rcases hx with hx | hx
      · exact ⟨(List.nodup_append.1 hnd).2.2 x hx _ (by simp),
          (List.nodup_append.1 hnd).2.2 x hx _ (by simp),
          (List.nodup_append.1 hnd).2.2 x hx _ (by simp)⟩
      · have h := (List.nodup_append.1 hnd).2.1
        simp only [List.nodup_cons, List.mem_cons, not_or] at h
        exact ⟨fun e => h.1.2.2 (e ▸ hx), fun e => h.2.1.2 (e ▸ hx), fun e => h.2.2.1 (e ▸ hx)⟩
    rw [← ea, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h0.1 h0.2.1,
      Equiv.swap_apply_of_ne_of_ne (hab ▸ h0.2.1) h0.2.2,
      Equiv.swap_apply_of_ne_of_ne h0.1 h0.2.1]
  have e0 : ρ (lo a) = hi b ∧ ρ (hi a) = hi a ∧ ρ (hi b) = lo a := by
    simp only [← ea, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
      KLRAlgebra.lo_val, KLRAlgebra.hi_val]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at * <;>
      omega
  rw [hinv, orderList, hL]
  simp only [List.map_append, List.map_cons, Equiv.coe_toEmbedding, e0.1, e0.2.1, e0.2.2]
  rw [List.map_congr_left fun x hx => congrArg (Sum.inr (α := I)) (hfix x (.inl hx)),
    List.map_congr_left fun x hx => congrArg (Sum.inr (α := I)) (hfix x (.inr hx))]

end Lists

section Pair

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {n : ℕ} {u₁ u₂ t : List I} {a b : I}

/-- Two neighbours that a diagram exchanges are crossed above a diagram with them exchanged. -/
theorem exists_eq_T_mul (hab : a ≠ b) (hzl : (u₁ ++ a :: b :: u₂).length = n) (htl : t.length = n)
    (ha₁ : a ∉ u₁) (ha₂ : a ∉ u₂) (hb₁ : b ∉ u₁) (hb₂ : b ∉ u₂) (hsub : [b, a].Sublist t)
    (x : SizeAlgebra P n) : ∃ x', E P (u₁ ++ a :: b :: u₂) * x * E P t =
      T P u₁.length * (E P (u₁ ++ b :: a :: u₂) * x' * E P t) := by
  obtain ⟨x', hx⟩ := mul_mul_mem_range_T hab hzl htl ha₁ ha₂ hb₁ hb₂ hsub x
  refine ⟨x', ?_⟩
  rw [AddMonoidHom.coe_mulLeft] at hx
  have hE := congrArg (fun y => E P (u₁ ++ a :: b :: u₂) * y * E P t) hx
  simp only [← mul_assoc, (isIdempotentElem_E _).eq] at hE
  rw [mul_assoc (E P (u₁ ++ a :: b :: u₂) * x), (isIdempotentElem_E _).eq] at hE
  rw [← hE, ← mul_assoc, ← mul_assoc, T_mul_E, Canon.KLR.swapAt_append]

/-- Three neighbours that a diagram reverses are crossed thrice at its top. -/
theorem exists_eq_triangle_mul {c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hzl : (u₁ ++ a :: b :: c :: u₂).length = n) (htl : t.length = n)
    (h₁ : a ∉ u₁ ∧ b ∉ u₁ ∧ c ∉ u₁) (h₂ : a ∉ u₂ ∧ b ∉ u₂ ∧ c ∉ u₂)
    (hsub : ∀ p : List I, p.Sublist [c, b, a] → p.Sublist t) (x : SizeAlgebra P n) :
    ∃ x', E P (u₁ ++ a :: b :: c :: u₂) * x * E P t =
      E P (u₁ ++ a :: b :: c :: u₂) * (T P u₁.length * (T P (u₁.length + 1) * T P u₁.length)) *
        (E P (u₁ ++ c :: b :: a :: u₂) * x' * E P t) := by
  obtain ⟨x₁, hx₁⟩ := exists_eq_T_mul hab hzl htl h₁.1 (by simp [hac, h₂.1]) h₁.2.1
    (by simp [hbc, h₂.2.1]) (hsub _ (List.sublist_cons_self _ _)) x
  obtain ⟨x₂, hx₂⟩ := exists_eq_T_mul (u₁ := u₁ ++ [b]) (u₂ := u₂) hac (by simpa using hzl) htl
    (by simp [h₁.1, hab]) h₂.1 (by simp [h₁.2.2, hbc.symm]) h₂.2.2
    (hsub _ ((List.sublist_cons_self _ _).cons_cons _)) x₁
  simp only [List.append_assoc, List.singleton_append, List.length_append,
    List.length_singleton] at hx₂
  obtain ⟨x₃, hx₃⟩ := exists_eq_T_mul (u₁ := u₁) (u₂ := a :: u₂) hbc (by simpa using hzl) htl
    h₁.2.1 (by simp [hab.symm, h₂.2.1]) h₁.2.2 (by simp [hac.symm, h₂.2.2])
    (hsub _ (((List.nil_sublist _).cons_cons _).cons_cons _)) x₂
  refine ⟨x₃, ?_⟩
  have h0 := congrArg (E P (u₁ ++ a :: b :: c :: u₂) * ·) hx₁
  simp only [← mul_assoc, (isIdempotentElem_E _).eq] at h0
  simp only [mul_assoc] at h0 hx₂ hx₃ ⊢
  rw [h0, hx₂, hx₃]

end Pair

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

variable [Fintype I] (hQ : IsParameterPolynomials C Q) {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) {a b : Fin (l - 1)} (hab : hi a = lo b)
  {ρ : Equiv.Perm (Fin l)} (ea : redSwap a * redSwap b * redSwap a = ρ)
  (eb : redSwap b * redSwap a * redSwap b = ρ)
  (hla : inversions ρ = inversions (redSwap a) + inversions (redSwap a * redSwap b))
  (hlb : inversions ρ = inversions (redSwap b) + inversions (redSwap b * redSwap a))
  (hρ : inversions ρ = 3) (h : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹)

omit [Fintype I] in
include hab ea eb hρ in
/-- **The bare triangle**: three joined crossings are a value on both spans of products. -/
theorem blockMap_triangle_mem (zz : Triple μ l) {u₁ u₂ : List (Option I)}
    (hz : zz.1 = u₁ ++ none :: none :: none :: u₂) (hu : redCount u₁ = a) :
    blockMap hQ.toOther lam μ (redQuotientMap hQ.toOther lam μ
        (Canon.KLR.e _ (orderSeq μ 1 zz) * (Canon.KLR.tau _ _ u₁.length *
          (Canon.KLR.tau _ _ (u₁.length + 1) * Canon.KLR.tau _ _ u₁.length)))) ∈
      (mulRange Q ν ea lam hla ⊓ mulRange Q ν eb lam hlb).map
        (braidingValue hQ lam hν 1 ρ h) := by
  set s := (tripleEquiv (lam := lam) hν).symm zz with hs
  have hb : (b : ℕ) = a + 1 := (congrArg Fin.val hab).symm
  have hja : IsJoined a s :=
    (isJoined_iff_exists_split hν zz).2 ⟨u₁, none :: u₂, hz, hu⟩
  have hz' : zz.1 = (u₁ ++ [none]) ++ none :: none :: u₂ := by simp [hz]
  have hu' : redCount (u₁ ++ [none]) = b := by
    simp [Canon.Stendhal.redCount_append, redCount, hu, hb]
  have hjb : IsJoined b s := (isJoined_iff_exists_split hν zz).2 ⟨u₁ ++ [none], u₂, hz', hu'⟩
  have hpa : redPos s.kappa (lo a) = u₁.length := redPos_eq_of_redCount s
    (getElem?_of_split_zero hν hz) (by
      rw [hs, word_tripleEquiv_symm, hz]; simp [hu])
  have hpb : redPos s.kappa (lo b) = u₁.length + 1 := by
    have h' : redPos s.kappa (lo b) = (u₁ ++ [none]).length :=
      redPos_eq_of_redCount s (getElem?_of_split_zero hν hz') (by
        rw [hs, word_tripleEquiv_symm, hz', List.take_left, hu', KLRAlgebra.lo_val])
    simpa using h'
  let p := [redCross a s, redCross b s, redCross a s]
  let q := [redCross b s, redCross a s, redCross b s]
  have hpq : CrossingMove p q :=
    Or.inr (Or.inr (Or.inr ⟨a, b, s, hab, hja, hjb, rfl, rfl⟩))
  have hp : IsStack p s s := ⟨hja, rfl, hjb, rfl, hja, rfl, rfl⟩
  have hinv : ρ⁻¹ = ρ := by
    rw [← ea, mul_inv_rev, mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv, ← mul_assoc]
  have hr : IsReducedFor ρ p := ⟨by
    rw [hinv, ← ea]; simp [p, WStendhalDiagram.redPerm, redCross, WStendhalDiagram.Piece.redPerm,
      mul_assoc], by rw [hρ]; rfl⟩
  have hsingle : ∀ m, IsJoined m s → IsStack [redCross m s] s s ∧
      IsReducedFor (redSwap m) [redCross m s] := fun m hm => ⟨⟨hm, rfl, rfl⟩, by
    simp [WStendhalDiagram.redPerm, redCross, WStendhalDiagram.Piece.redPerm], by
    simp [WStendhalDiagram.Piece.redCount, redCross, inversions_redSwap]⟩
  have hmove : braidingClass Q lam ρ ν (toSpan ρ (Finsupp.single (s, p, s) 1)) =
      braidingClass Q lam ρ ν (toSpan ρ (Finsupp.single (s, q, s) 1)) := by
    refine sub_eq_zero.1 ?_
    rw [← map_sub, ← map_sub]
    exact LinearMap.mem_ker.1 (le_ker_braidingClass Q (Submodule.mem_sup_left
      (Submodule.subset_span (.inr ⟨[], [], p, q, s, s, hpq, by simp⟩))))
  have ma := braidingClass_append_mem_mulRange (Q := Q) (s := s) ea hla
    (D' := [redCross b s, redCross a s]) (hsingle a hja).1 (hsingle a hja).2
  have mb := braidingClass_append_mem_mulRange (Q := Q) (s := s) eb hlb
    (D' := [redCross a s, redCross b s]) (hsingle b hjb).1 (hsingle b hjb).2
  rw [List.singleton_append] at ma mb
  refine ⟨_, ⟨ma, ?_⟩, ?_⟩
  · rw [hmove]
    exact mb
  rw [braidingValue_class, quotientVal_mk, spanVal_toSpan_single, if_pos hr, rawVal_single,
    if_pos hp, stackVal, show s.toTriple hν = zz from (tripleEquiv hν).apply_symm_apply zz]
  simp only [stackWord_cons, stackWord_nil, mul_one, pieceWord, redCross, Sum.elim_inr, hpa,
    hpb]

omit [Fintype I] in
include hab ea eb hρ in
/-- The bare triangle of a list with the three next to each other. -/
theorem weightProj_triangle_mem {n : ℕ} (hn : Canon.KLR.size μ + l = n)
    {u₁ u₂ l₁ : List (I ⊕ Fin l)} {A B C' : Fin l}
    (hl₁ : l₁.length = a) (hu : u₁ ∈ orderLists (redColours I l) l₁)
    (hO : u₁ ++ Sum.inr A :: Sum.inr B :: Sum.inr C' :: u₂ ∈
      orderLists (redColours I l) (orderList (I := I) ((1 : Equiv.Perm (Fin l))⁻¹).toEmbedding)) :
    weightProj hQ.toOther lam hn
        (E _ (u₁ ++ Sum.inr A :: Sum.inr B :: Sum.inr C' :: u₂) *
          (T _ u₁.length * (T _ (u₁.length + 1) * T _ u₁.length))) ∈
      (mulRange Q ν ea lam hla ⊓ mulRange Q ν eb lam hlb).map
        (braidingValue hQ lam hν 1 ρ h) := by
  set z := u₁ ++ Sum.inr A :: Sum.inr B :: Sum.inr C' :: u₂ with hz
  change blockMap _ _ _ (redQuotientMap _ _ _ (finRelabel _ _ _ hn (E _ z (finContent μ hn) *
    (Canon.KLR.tau _ _ _ * (Canon.KLR.tau _ _ _ * Canon.KLR.tau _ _ _))))) ∈ _
  by_cases hw : (z : Multiset (I ⊕ Fin l)) = Finsupp.toMultiset (finContent μ hn).1
  swap
  · rw [Canon.KLR.SizeAlgebra.E_apply_of_ne _ hw, zero_mul, map_zero, map_zero, map_zero]
    exact zero_mem _
  obtain ⟨zz, hzz⟩ := (exists_orderSeq_eq_iff hn 1 ⟨z, hw⟩).2 hO
  have hval : zz.1 = z.map Sum.getLeft? := by
    have := congrArg (fun q => q.1.map Sum.getLeft?) hzz
    simp only [orderSeq_val, Canon.KLR.seqEquiv_val, List.map_map] at this
    rw [show Sum.getLeft? ∘ ⇑(orderColour I (1 : Equiv.Perm (Fin l))) =
        (Sum.getLeft? : I ⊕ ℕ → Option I) from funext fun c => by rcases c with c | c <;> rfl,
      map_getLeft?_colours] at this
    exact this.trans (List.map_congr_left fun c _ => by rcases c with c | c <;> rfl)
  have hsplit : zz.1 = u₁.map Sum.getLeft? ++ none :: none :: none :: u₂.map Sum.getLeft? := by
    rw [hval, hz]; simp
  have key := blockMap_triangle_mem hQ hν hab ea eb hla hlb hρ h zz hsplit
    (by rw [redCount_map_getLeft? hu, hl₁])
  rw [List.length_map, hzz] at key
  have e : finRelabel hQ.toOther lam μ hn (E _ z (finContent μ hn) *
      (Canon.KLR.tau _ _ u₁.length * (Canon.KLR.tau _ _ (u₁.length + 1) *
        Canon.KLR.tau _ _ u₁.length))) =
      Canon.KLR.e _ (seqEquiv (finColour I l) (mapDomain_finContent μ hn) ⟨z, hw⟩) *
        (Canon.KLR.tau _ _ u₁.length * (Canon.KLR.tau _ _ (u₁.length + 1) *
          Canon.KLR.tau _ _ u₁.length)) := by
    rw [show E (finP hQ.toOther lam) z (finContent μ hn) = Canon.KLR.e _ ⟨z, hw⟩ from dif_pos hw,
      map_mul, map_mul, map_mul]
    exact congr (congrArg _ (Canon.KLR.relabel_e ..)) (congr (congrArg _ (Canon.KLR.relabel_tau ..))
      (congr (congrArg _ (Canon.KLR.relabel_tau ..)) (Canon.KLR.relabel_tau ..)))
  rw [e]
  exact key

omit [Fintype I] in
/-- The common part of the spans is closed under the corners of both orders. -/
theorem mul_mul_mem_map_inf {x : CutBlock hQ.toOther lam μ}
    (hx : x ∈ (mulRange Q ν ea lam hla ⊓ mulRange Q ν eb lam hlb).map
      (braidingValue hQ lam hν 1 ρ h)) (v v' : CutBlock hQ.toOther lam μ) :
    blockUnit hQ.toOther lam μ 1 * v * blockUnit hQ.toOther lam μ 1 * x *
        (blockUnit hQ.toOther lam μ ρ * v' * blockUnit hQ.toOther lam μ ρ) ∈
      (mulRange Q ν ea lam hla ⊓ mulRange Q ν eb lam hlb).map
        (braidingValue hQ lam hν 1 ρ h) := by
  obtain ⟨w, hw, rfl⟩ := hx
  obtain ⟨c, hc⟩ := (algebraValue hQ lam hν 1 h).surjective (IsIdempotentElem.Corner.mk' _ v)
  obtain ⟨d, hd⟩ := (algebraValue hQ lam hν ρ (lam' := lam ∘ ⇑ρ⁻¹) rfl).surjective
    (IsIdempotentElem.Corner.mk' _ v')
  refine ⟨op d • (c • w),
    ⟨op_smul_mem_mulRange ea hla d (smul_mem_mulRange ea hla c hw.1),
      op_smul_mem_mulRange eb hlb d (smul_mem_mulRange eb hlb c hw.2)⟩, ?_⟩
  rw [braidingValue_op_smul hQ lam hν 1 ρ h (mul_one ρ).symm rfl, braidingValue_smul, hc, hd,
    IsIdempotentElem.Corner.val_mk', IsIdempotentElem.Corner.val_mk']

include hab ea eb hρ in
/-- A diagram through a list with the three next to each other has its value in the common part. -/
theorem weightProj_mul_triangle_mem {n : ℕ} (hn : Canon.KLR.size μ + l = n)
    {l₁ l₂ s t u₁ u₂ : List (I ⊕ Fin l)} (hl₁ : l₁.length = a)
    (hnd : (l₁ ++ Sum.inr (lo a) :: Sum.inr (hi a) :: Sum.inr (hi b) :: l₂).Nodup)
    (h1 : orderList (I := I) ((1 : Equiv.Perm (Fin l))⁻¹).toEmbedding =
      l₁ ++ Sum.inr (lo a) :: Sum.inr (hi a) :: Sum.inr (hi b) :: l₂)
    (h3 : orderList (I := I) (ρ⁻¹).toEmbedding =
      l₁ ++ Sum.inr (hi b) :: Sum.inr (hi a) :: Sum.inr (lo a) :: l₂)
    (hs : s ∈ orderLists (redColours I l)
      (orderList (I := I) ((1 : Equiv.Perm (Fin l))⁻¹).toEmbedding))
    (ht : t ∈ orderLists (redColours I l) (orderList (I := I) (ρ⁻¹).toEmbedding))
    (htl : t.length = n) (hu₁ : u₁ ∈ orderLists (redColours I l) l₁)
    (hu₂ : u₂ ∈ orderLists (redColours I l) l₂)
    (hzl : (u₁ ++ Sum.inr (lo a) :: Sum.inr (hi a) :: Sum.inr (hi b) :: u₂).length = n)
    (u v : SizeAlgebra (finP hQ.toOther lam) n) :
    weightProj hQ.toOther lam hn (E _ s *
        (u * E _ (u₁ ++ Sum.inr (lo a) :: Sum.inr (hi a) :: Sum.inr (hi b) :: u₂) * v) * E _ t) ∈
      (mulRange Q ν ea lam hla ⊓ mulRange Q ν eb lam hlb).map
        (braidingValue hQ lam hν 1 ρ h) := by
  obtain ⟨-, hnd₂, hd⟩ := List.nodup_append.1 hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd₂
  obtain ⟨⟨h01, h02, h0₂⟩, ⟨h12, h1₂⟩, h2₂, -⟩ := hnd₂
  have hnot : ∀ x : Fin l, Sum.inr x ∉ l₁ → Sum.inr x ∉ l₂ →
      (Sum.inr x : I ⊕ Fin l) ∉ u₁ ∧ Sum.inr x ∉ u₂ :=
    fun x hx hx' => ⟨not_mem_of_orderLists hu₁ hx, not_mem_of_orderLists hu₂ hx'⟩
  obtain ⟨ha₁, ha₂⟩ := hnot (lo a) (fun hm => hd _ hm _ (by simp) rfl) h0₂
  obtain ⟨hb₁, hb₂⟩ := hnot (hi a) (fun hm => hd _ hm _ (by simp) rfl) h1₂
  obtain ⟨hc₁, hc₂⟩ := hnot (hi b) (fun hm => hd _ hm _ (by simp) rfl) h2₂
  obtain ⟨x, hx⟩ := exists_eq_triangle_mul (P := finP hQ.toOther lam) h01 h02 h12 hzl htl
    ⟨ha₁, hb₁, hc₁⟩ ⟨ha₂, hb₂, hc₂⟩ (fun p hp => (hp.trans ((List.sublist_append_left [_, _, _]
      l₂).trans (List.sublist_append_right l₁ _))).trans ((ht.trans h3) ▸ List.filter_sublist)) v
  set z := u₁ ++ Sum.inr (lo a) :: Sum.inr (hi a) :: Sum.inr (hi b) :: u₂ with hz
  set z₃ := u₁ ++ Sum.inr (hi b) :: Sum.inr (hi a) :: Sum.inr (lo a) :: u₂ with hz₃
  have hzO : z ∈ orderLists (redColours I l)
      (orderList (I := I) ((1 : Equiv.Perm (Fin l))⁻¹).toEmbedding) := by
    rw [h1, mem_orderLists] at *
    simp [hz, redColours] at hu₁ hu₂ ⊢
    simp [hu₁, hu₂]
  have hz₃O : z₃ ∈ orderLists (redColours I l) (orderList (I := I) (ρ⁻¹).toEmbedding) := by
    rw [h3, mem_orderLists] at *
    simp [hz₃, redColours] at hu₁ hu₂ ⊢
    simp [hu₁, hu₂]
  have key : E _ s * (u * E _ z * v) * E _ t = E _ s * u * E _ z *
      (E _ z * v * E _ t) := by
    conv_lhs => rw [← (isIdempotentElem_E z).eq]
    simp only [mul_assoc]
  set Φ := weightProj hQ.toOther lam hn
  have hu : ∀ w : Equiv.Perm (Fin l), blockUnit hQ.toOther lam μ w = Φ (cornerIdem _ _
      (orderLists (redColours I l) (orderList (I := I) (w⁻¹).toEmbedding))) := fun w =>
    (cutProj_cornerIdem hn w).symm
  rw [key, hx, map_mul Φ (E _ s * u * E _ z),
    map_mul Φ (E _ z * (T _ u₁.length * (T _ (u₁.length + 1) * T _ u₁.length))), ← mul_assoc]
  have hl : Φ (E _ s * u * E _ z) = blockUnit hQ.toOther lam μ 1 * Φ (E _ s * u * E _ z) *
      blockUnit hQ.toOther lam μ 1 := by
    rw [hu, ← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, cornerIdem_mul_E, if_pos hs,
      mul_assoc (E _ s * u), E_mul_cornerIdem, if_pos hzO]
  have hr : Φ (E _ z₃ * x * E _ t) = blockUnit hQ.toOther lam μ ρ * Φ (E _ z₃ * x * E _ t) *
      blockUnit hQ.toOther lam μ ρ := by
    rw [hu, ← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, cornerIdem_mul_E, if_pos hz₃O,
      mul_assoc (E _ z₃ * x), E_mul_cornerIdem, if_pos ht]
  rw [hl, hr]
  exact mul_mul_mem_map_inf hQ hν ea eb hla hlb h
    (weightProj_triangle_mem hQ hν hab ea eb hla hlb hρ h hn hl₁ hu₁ hzO) _ _

include hab ea eb hρ in
/-- **The common part of the two spans of products takes all values** in the strip. -/
theorem exists_mem_inf_mulRange {π' : Equiv.Perm (Fin l)} (hπ : π' = ρ * 1)
    (y : Strip (NonUnitalRingHom.id (CutBlock hQ.toOther lam μ))
      (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) 1)
      (NonUnitalRingHom.id (CutBlock hQ.toOther lam μ))
      (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) π')) :
    ∃ w ∈ mulRange Q ν ea lam hla ⊓ mulRange Q ν eb lam hlb,
      braidingStrip hQ lam hν 1 ρ h hπ w = y := by
  obtain rfl : π' = ρ := by rw [hπ, mul_one]
  set W := (mulRange Q ν ea lam hla ⊓ mulRange Q ν eb lam hlb).map
    (braidingValue hQ lam hν 1 π' h) with hW
  suffices hy : y.val ∈ W by
    obtain ⟨w, hw, e⟩ := hy
    exact ⟨w, hw, Strip.ext e⟩
  have hn : Canon.KLR.size μ + l = Canon.KLR.size μ + l := rfl
  set Φ := weightProj hQ.toOther lam hn with hΦ
  obtain ⟨l₁, l₂, hl₁, hnd, h1, h3⟩ := exists_orderList_split I hab ea
  obtain ⟨r', hr'⟩ : ∃ r, cutProj hQ.toOther lam hn r = y.val := ⟨_, cutProj_blockValue hn y.val⟩
  obtain ⟨r, rfl⟩ := cutMap_surjective r'
  have hu : ∀ w : Equiv.Perm (Fin l), blockUnit hQ.toOther lam μ w = Φ (cornerIdem _ _
      (orderLists (redColours I l) (orderList (I := I) (w⁻¹).toEmbedding))) := fun w =>
    (cutProj_cornerIdem hn w).symm
  have hy : y.val = Φ (cornerIdem _ _ (orderLists (redColours I l)
      (orderList (I := I) ((1 : Equiv.Perm (Fin l))⁻¹).toEmbedding)) * r *
      cornerIdem _ _ (orderLists (redColours I l) (orderList (I := I) (π'⁻¹).toEmbedding))) := by
    rw [map_mul, map_mul, ← hu, ← hu, show Φ r = y.val from hr',
      show blockUnit hQ.toOther lam μ 1 * y.val = y.val from y.left_val]
    exact y.val_right.symm
  rw [hy, cornerIdem_eq_sum, cornerIdem_eq_sum, Finset.sum_mul, Finset.sum_mul, map_sum]
  refine sum_mem fun s hs => ?_
  rw [Finset.mul_sum, map_sum]
  refine sum_mem fun t ht => ?_
  obtain ⟨hsl, hs⟩ := mem_listsOfLength.1 hs
  obtain ⟨htl, ht⟩ := mem_listsOfLength.1 ht
  let g : SizeAlgebra (finP hQ.toOther lam) (Canon.KLR.size μ + l) →+
      CutBlock hQ.toOther lam μ :=
    AddMonoidHom.mk' (fun x => Φ (E _ s * x * E _ t)) fun x y => by
      rw [mul_add, add_mul, map_add]
  have hg : Φ (E _ s * r * E _ t) = g (E _ s * r * E _ t) := by
    rw [AddMonoidHom.mk'_apply, ← mul_assoc, ← mul_assoc, (isIdempotentElem_E s).eq,
      mul_assoc (E _ s * r), (isIdempotentElem_E t).eq]
  rw [hg]
  refine (AddSubgroup.closure_le (W.toAddSubgroup.comap g)).2 ?_
    (mul_mul_mem_throughTriple hnd (h1 ▸ hs) (h3 ▸ ht) hsl htl r)
  rintro _ ⟨u, v, z, ⟨hzl, u₁, u₂, rfl, hu₁, hu₂⟩, rfl⟩
  rw [SetLike.mem_coe, AddSubgroup.mem_comap, AddMonoidHom.mk'_apply]
  exact weightProj_mul_triangle_mem hQ hν hab ea eb hla hlb hρ h hn hl₁ hnd h1 h3 hs ht htl hu₁ hu₂
    hzl u v

end FloerLinks.Webster.RedStrip

end
