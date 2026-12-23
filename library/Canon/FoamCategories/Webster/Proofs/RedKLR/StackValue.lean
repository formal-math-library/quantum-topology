/-
Diagrams with crossing red strands as elements of the KLR algebra of the extended datum.
-/
import Canon.FoamCategories.Webster.Proofs.RedKLR.StackWord

/-!
# Diagrams with crossing red strands modulo red dots

The words of two stacks that differ by heights agree modulo red dots. So every `w`-Stendhal
diagram has a value, and lists put below pieces or words of generating diagrams have the products
of the values.

## Main definitions

* `FloerLinks.Webster.RedKLR.spanVal`: the values of diagrams.

## Main statements

* `FloerLinks.Webster.RedKLR.stackVal_exchange`: heights of pieces do not count.
* `FloerLinks.Webster.RedKLR.rawVal_prepend`, `FloerLinks.Webster.RedKLR.rawVal_rawWord`:
  lists below pieces and words over lists.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.Stendhal (Triple RedAlgebra redIdeal redQuotientMap redUnit redEmbedding Realises)
open KLR KLR.StendhalTriple
open KLR.WStendhalDiagram (IsStack IsReducedFor Raw redPerm redCross Exchange Slide genPieces
  isStack_genPieces rawWord rawGen prepend toSpan CrossingMove)
open KLR.StendhalAlgebra (Gen genTop genBottom)
open KLRAlgebra (lo hi)
open FoamCat.Webster (crossingPerm)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  (lam : Fin l → I → ℕ) {lam' : Fin l → I → ℕ} {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)

variable (μ) in
/-- A dot and a crossing away from it. -/
theorem x_mul_tau_of_far {a b : ℕ} (h : b ≠ a) (h' : b ≠ a + 1) :
    Canon.KLR.x (Canon.Stendhal.extParams hQ.toOther lam) (Canon.Stendhal.redContent μ l) b *
        Canon.KLR.tau (Canon.Stendhal.extParams hQ.toOther lam) _ a =
      Canon.KLR.tau (Canon.Stendhal.extParams hQ.toOther lam) _ a *
        Canon.KLR.x (Canon.Stendhal.extParams hQ.toOther lam) _ b :=
  (Canon.KLR.tau_mul_x _ h h').symm

variable (μ) in
/-- Two crossings away from each other. -/
theorem tau_mul_tau_of_far {a b : ℕ} (h : a + 1 < b ∨ b + 1 < a) :
    Canon.KLR.tau (Canon.Stendhal.extParams hQ.toOther lam) (Canon.Stendhal.redContent μ l) a *
        Canon.KLR.tau (Canon.Stendhal.extParams hQ.toOther lam) _ b =
      Canon.KLR.tau (Canon.Stendhal.extParams hQ.toOther lam) _ b *
        Canon.KLR.tau (Canon.Stendhal.extParams hQ.toOther lam) _ a := by
  rcases h with h | h
  · exact Canon.KLR.tau_mul_tau _ h
  · exact (Canon.KLR.tau_mul_tau _ h).symm

/-- **Exchanging the heights** of two pieces keeps the value. -/
theorem stackVal_exchange (π : Equiv.Perm (Fin l))
    {p q : List (WStendhalDiagram.Piece lam' ν)} (he : Exchange p q)
    {a b : StendhalTriple lam' ν} (hp : IsStack p a b) (hq : IsStack q a b) :
    stackVal hν hQ.toOther lam π p b = stackVal hν hQ.toOther lam π q b := by
  rcases he with ⟨p', q', he, rfl, rfl⟩ | ⟨m, x, s, rfl, rfl⟩ | ⟨m, x, s, rfl, rfl⟩ |
    ⟨m, m', s, t, h1, h2, rfl, rfl⟩ | ⟨m, m', s, t, h1, h2, rfl, rfl⟩ |
    ⟨m, m', s, hm, hm1, hm2, rfl, rfl⟩
  · rw [stackVal_black hν lam hQ π hp, stackVal_black hν lam hQ π hq, listVal_exchange Q he hp hq]
  all_goals
    rw [stackVal, stackVal]
    refine congrArg (fun z => redQuotientMap hQ.toOther lam μ (_ * z)) ?_
    simp only [stackWord_cons, stackWord_nil, mul_one, pieceWord, redCross, StendhalDiagram.dot,
      StendhalDiagram.cross, StendhalDiagram.left, StendhalDiagram.right, Sum.elim_inl,
      Sum.elim_inr]
  · have hj : IsJoined m s := hq.2.2.1
    exact (x_mul_tau_of_far hQ lam μ (blackPos_ne_redPos s.kappa x (lo m))
      (redPos_hi_of_isJoined hj ▸ blackPos_ne_redPos s.kappa x (hi m))).symm
  · have hj : IsJoined m s := hq.2.2.1
    have ha : s.Adjacent x := StendhalTriple.adjacent_of_neighbours hq.1
    exact (tau_mul_tau_of_far hQ lam μ (far_of_adjacent ha hj)).symm
  · have hj : IsJoined m s := hq.2.2.1
    obtain ⟨e, hf⟩ := far_of_step (show s.Step m' t from hq.1) h1 h2 hj
    rw [e]
    exact (tau_mul_tau_of_far hQ lam μ hf).symm
  · have hj : IsJoined m s := hp.1
    obtain ⟨e, hf⟩ := far_of_step (show s.Step m' t from hq.1) h1 h2 hj
    rw [e]
    exact (tau_mul_tau_of_far hQ lam μ hf).symm
  · have hj : IsJoined m s := hp.1
    have hj' : IsJoined m' s := hq.1
    refine tau_mul_tau_of_far hQ lam μ ?_
    have := (redPos_strictMono s.kappa).injective.ne
      (show lo m ≠ lo m' from fun e => hm (Fin.ext (by simpa using congrArg Fin.val e)))
    have := redPos_hi_of_isJoined hj ▸ (redPos_strictMono s.kappa).injective.ne hm1
    have := redPos_hi_of_isJoined hj' ▸ (redPos_strictMono s.kappa).injective.ne hm2
    omega

/-- The value of a list read between two triples. -/
def rawVal (π : Equiv.Perm (Fin l)) :
    (Raw lam' ν →₀ k) →ₗ[k] RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ :=
  Finsupp.linearCombination k fun x =>
    if IsStack x.2.1 x.1 x.2.2 then stackVal hν hQ.toOther lam π x.2.1 x.2.2 else 0

/-- The value of one list. -/
theorem rawVal_single (π : Equiv.Perm (Fin l)) (x : Raw lam' ν) :
    rawVal hQ lam hν π (Finsupp.single x 1) =
      if IsStack x.2.1 x.1 x.2.2 then stackVal hν hQ.toOther lam π x.2.1 x.2.2 else 0 :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

/-- Exchanging heights inside a stack keeps the value. -/
theorem stackVal_slide (π : Equiv.Perm (Fin l)) {L L' : List (WStendhalDiagram.Piece lam' ν)}
    (h : Slide L L') {a b : StendhalTriple lam' ν} (hL : IsStack L a b) (hL' : IsStack L' a b) :
    stackVal hν hQ.toOther lam π L b = stackVal hν hQ.toOther lam π L' b := by
  obtain ⟨u, v, p, q, he, rfl, rfl⟩ := h
  obtain ⟨c, hup, hv⟩ := IsStack.split hL
  obtain ⟨d, hu, hp⟩ := IsStack.split hup
  obtain ⟨c', huq, hv'⟩ := IsStack.split hL'
  obtain ⟨d', hu', hq⟩ := IsStack.split huq
  obtain rfl := hu.bottom_unique hu'
  obtain rfl : c = c' := by
    cases v with
    | nil => exact (show a = c from hv).symm.trans hv'
    | cons z v => exact hv.2.1.symm.trans hv'.2.1
  rw [stackVal_append hν _ _ π hup, stackVal_append hν _ _ π huq,
    stackVal_append hν _ _ π hu, stackVal_append hν _ _ π hu,
    stackVal_exchange hQ lam hν _ he hp hq]
  have hperm : redPerm p = redPerm q :=
    (WStendhalDiagram.stackDegree_exchange C (fun _ _ => (0 : ℂ)) 1 he
      (fun _ hx => hp.isValid hx) fun _ hx => hq.isValid hx).2
  rw [WStendhalDiagram.redPerm_append, WStendhalDiagram.redPerm_append, hperm]

variable (lam') in
/-- The values of the diagrams of a permutation. -/
def spanVal (π w : Equiv.Perm (Fin l)) :
    WStendhalModule k lam' w ν →ₗ[k] RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ :=
  Finsupp.linearCombination k fun z =>
    Quot.lift (fun L : {L : List (WStendhalDiagram.Piece lam' ν) //
        IsStack L (z.1.relabel lam') z.2.1 ∧ IsReducedFor w L} => stackVal hν hQ.toOther lam π L.1 z.2.1)
      (fun L L' h => stackVal_slide hQ lam hν π h L.2.1 L'.2.1) z.2.2

/-- The value of the diagram of a list. -/
theorem spanVal_toSpan_single (π w : Equiv.Perm (Fin l)) (x : Raw lam' ν) :
    spanVal hQ lam lam' hν π w (toSpan w (Finsupp.single x 1)) =
      if IsReducedFor w x.2.1 then rawVal hQ lam hν π (Finsupp.single x 1) else 0 := by
  obtain ⟨a, L, b⟩ := x
  rw [rawVal_single]
  by_cases h : IsStack L a b ∧ IsReducedFor w L
  · rw [WStendhalDiagram.toSpan_of h.1 h.2, if_pos h.2, if_pos h.1]
    exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  · rw [WStendhalDiagram.toSpan_of_not h, map_zero]
    split_ifs with h1 h2
    · exact absurd ⟨h2, h1⟩ h
    all_goals rfl

/-- The value of lists put below pieces. -/
theorem rawVal_prepend (π : Equiv.Perm (Fin l)) (u : List (WStendhalDiagram.Piece lam' ν))
    (t : StendhalTriple lam' ν) (y : Raw lam' ν →₀ k) :
    rawVal hQ lam hν π (prepend u t y) =
      (if h : ∃ c, IsStack u c t then
        stackVal hν hQ.toOther lam π u t * redQuotientMap hQ.toOther lam μ
          (Canon.KLR.e (Canon.Stendhal.extParams hQ.toOther lam)
            (orderSeq μ ((redPerm u)⁻¹ * π) (h.choose.toTriple hν)))
      else 0) * rawVal hQ lam hν ((redPerm u)⁻¹ * π) y := by
  refine LinearMap.congr_fun (WStendhalDiagram.raw_ext (f := rawVal hQ lam hν π ∘ₗ prepend u t)
    (g := LinearMap.mulLeft k _ ∘ₗ rawVal hQ lam hν ((redPerm u)⁻¹ * π)) fun ⟨a, L, b⟩ => ?_) y
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, prepend,
    Finsupp.linearCombination_single, one_smul, rawVal_single]
  by_cases hu : ∃ c, IsStack u c t
  swap
  · rw [dif_neg hu, zero_mul, if_neg fun h => hu ⟨b, h⟩, map_zero]
  rw [dif_pos hu]
  by_cases hb : IsStack u b t
  · have hc : hu.choose = b := hu.choose_spec.bottom_unique hb
    rw [if_pos hb, rawVal_single, hc]
    by_cases hL : IsStack L a b
    · rw [if_pos (hb.append hL), if_pos hL, stackVal_append hν _ _ π hb, mul_assoc]
      refine congrArg (_ * ·) ?_
      rw [stackVal, ← map_mul, ← mul_assoc, Canon.KLR.e_mul_self]
    · rw [if_neg hL, mul_zero, if_neg fun h => hL ?_]
      obtain ⟨c, h1, h2⟩ := IsStack.split h
      exact hb.bottom_unique h1 ▸ h2
  · rw [if_neg hb, map_zero]
    split_ifs with hL
    · rw [mul_assoc, orderIdem_mul_stackVal_of_ne hν hQ.toOther lam _
        (fun e => hb (by rw [← e]; exact hu.choose_spec)), mul_zero]
    · rw [mul_zero]

/-- Words of generating diagrams over lists act by their values in the corner of the order. -/
theorem rawVal_rawWord (π : Equiv.Perm (Fin l)) (p : FreeAlgebra k (Gen (lam ∘ ⇑π⁻¹) ν))
    (y : Raw lam' ν →₀ k) :
    rawVal hQ lam hν π (rawWord p y) =
      orderEmbedding hQ.toOther lam μ π
          (StendhalAlgebra.toOther hQ (lam ∘ ⇑π⁻¹) hν (StendhalAlgebra.mk Q _ p)) *
        rawVal hQ lam hν π y := by
  induction p using FreeAlgebra.induction generalizing y with
  | grade0 r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply, map_smul, AlgHom.commutes, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, map_smul, orderEmbedding_one, smul_mul_assoc]
    congr 1
    refine LinearMap.congr_fun (WStendhalDiagram.raw_ext (f := rawVal hQ lam hν π)
      (g := LinearMap.mulLeft k (orderUnit hQ.toOther lam μ π) ∘ₗ rawVal hQ lam hν π)
      fun x => ?_) y
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, rawVal_single]
    split_ifs
    · rw [orderUnit, stackVal, ← map_mul, Finset.sum_mul,
        Finset.sum_eq_single (x.2.2.toTriple hν), ← mul_assoc, Canon.KLR.e_mul_self]
      · intro z _ hz
        rw [← mul_assoc, Canon.KLR.e_mul_of_ne _ fun e => hz (orderSeq_injective μ π e), zero_mul]
      · simp
    · rw [mul_zero]
  | grade1 g =>
    refine LinearMap.congr_fun (WStendhalDiagram.raw_ext
      (f := rawVal hQ lam hν π ∘ₗ rawWord (FreeAlgebra.ι k g))
      (g := LinearMap.mulLeft k _ ∘ₗ rawVal hQ lam hν π) fun ⟨a, L, b⟩ => ?_) y
    have hg := isStack_genPieces lam' g
    have hval : orderEmbedding hQ.toOther lam μ π (StendhalAlgebra.toOther hQ (lam ∘ ⇑π⁻¹) hν
        (StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g))) =
          stackVal hν hQ.toOther lam π ((genPieces lam' g).map Sum.inl)
            ((genTop g).relabel lam') := by
      rw [stackVal_black hν lam hQ π hg, ← idem_mul_listVal_genPieces Q (lam := lam') g]
      congr 2
      exact idem_mul_listVal_mul_idem Q (μ := lam ∘ ⇑π⁻¹) hg
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, hval, rawWord,
      FreeAlgebra.lift_ι_apply, rawGen, Finsupp.linearCombination_single, one_smul]
    have hperm : (redPerm ((genPieces lam' g).map Sum.inl))⁻¹ * π = π := by
      rw [WStendhalDiagram.redPerm_map_inl, inv_one, one_mul]
    by_cases hb : b = (genBottom g).relabel lam'
    · subst hb
      rw [if_pos rfl, rawVal_single, rawVal_single]
      by_cases hL : IsStack L a ((genBottom g).relabel lam')
      · rw [if_pos (hg.append hL), if_pos hL, stackVal_append hν _ _ π hg, hperm]
      · rw [if_neg hL, mul_zero, if_neg fun h => hL ?_]
        obtain ⟨c, h1, h2⟩ := IsStack.split h
        exact hg.bottom_unique h1 ▸ h2
    · rw [if_neg hb, map_zero, rawVal_single]
      split_ifs
      · rw [stackVal, e_mul_stackWord hν _ _ π hg, hperm, map_mul, mul_assoc,
          orderIdem_mul_stackVal_of_ne hν _ _ π (Ne.symm hb), mul_zero]
      · rw [mul_zero]
  | mul a b ha hb =>
    rw [map_mul, Module.End.mul_apply, ha, hb, map_mul, map_mul, orderEmbedding_mul, mul_assoc]
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, map_add, map_add, add_mul]

end FloerLinks.Webster.RedKLR

end
