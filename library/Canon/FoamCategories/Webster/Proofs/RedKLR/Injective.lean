import Canon.FoamCategories.Webster.Proofs.RedKLR.TriangleValue
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Faithful

/-!
# The bimodule of one crossing embeds in the KLR algebra of the extended datum

Modulo red dots the decomposition along the cycle words of the last strand is unique in the KLR
algebra of the extended datum. The triangle of the two algebras and `B̃_w` has the same
decomposition, so its value is one to one, by induction on the number of strands, and so is the
map out of `B̃_w`.

## Main results

* `FloerLinks.Webster.RedKLR.mul_e_mem_redIdeal_of_sum`: the decomposition is unique.
* `FloerLinks.Webster.RedKLR.crossingMap_injective`: the map out of `B̃_w` is one to one.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.Stendhal (Triple RedAlgebra redQuotientMap redIdeal redDot redEmbedding extParams
  redContent)
open Canon.StendhalAlgebra (e x tau)
open Canon.IsCrossingFamily (cycleProd strandSpan)
open Canon.KLR (cycleWord cycleLetters wordSeq)
open KLR
open FoamCat.Webster (crossingPerm)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq
attribute [-simp] Equiv.swap_inv Equiv.Perm.coe_inv

section Uniqueness

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {l : ℕ} {lam : Fin l → I → ℕ} {μ : I →₀ ℕ}

/-- The decomposition along the cycle words of the last strand is unique modulo red dots. -/
theorem mul_e_mem_redIdeal_of_sum {n : ℕ} (hn : n + 1 ≤ Canon.KLR.size (redContent μ l))
    (σ : Canon.KLR.Seq (redContent μ l)) (a : ℕ → RedAlgebra P lam μ)
    (ha : ∀ d, a d ∈ Canon.KLR.strandAlgebra (extParams P lam) (redContent μ l) n)
    (h : (∑ d ∈ Finset.range (n + 1), a d * cycleWord (extParams P lam) (redContent μ l) n d) *
      Canon.KLR.e (extParams P lam) σ ∈ redIdeal P lam μ) :
    ∀ d ≤ n, a d * Canon.KLR.e (extParams P lam) (wordSeq (cycleLetters n d) σ) ∈
      redIdeal P lam μ := by
  let S := Canon.KLR.strandAlgebra (extParams P lam) (redContent μ l) n
  have hmono : S ≤ Canon.KLR.strandAlgebra (extParams P lam) (redContent μ l) (n + 1) :=
    Algebra.adjoin_mono (Set.union_subset_union_right _
      (Set.image_mono fun j (hj : j + 1 < n) => (by omega : j + 1 < n + 1)))
  have hstrand : ∀ d ≤ n, cycleWord (extParams P lam) (redContent μ l) n d ∈
      Canon.KLR.strandAlgebra (extParams P lam) (redContent μ l) (n + 1) := by
    intro d hd
    induction d with
    | zero => exact one_mem _
    | succ d ihd =>
      exact mul_mem (ihd (by omega))
        (Canon.KLR.tau_mem_strandAlgebra (extParams P lam) (by omega))
  obtain ⟨b, hb, hab⟩ := Canon.Stendhal.exists_eq_sum_redDot hn (mul_mem (sum_mem fun d hd =>
    mul_mem (hmono (ha d)) (hstrand d (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd))))
    (Canon.KLR.dotAlgebra_le_strandAlgebra (extParams P lam) _
      (Canon.KLR.e_mem_dotAlgebra _ _))) h
  choose c hc hcb using fun m => Canon.Stendhal.exists_eq_sum_cycleWord (hb m)
  let A : ℕ → RedAlgebra P lam μ := fun d => a d - ∑ m : Fin l, redDot P lam μ m * c m d
  have hA : (∑ d ∈ Finset.range (n + 1), A d * cycleWord (extParams P lam) (redContent μ l) n d) *
      Canon.KLR.e (extParams P lam) σ = 0 := by
    have e2 : ∑ d ∈ Finset.range (n + 1), (∑ m : Fin l, redDot P lam μ m * c m d) *
        cycleWord (extParams P lam) (redContent μ l) n d =
        ∑ m : Fin l, redDot P lam μ m * b m := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ← hcb]
    simp only [A, sub_mul _ _ (cycleWord _ _ n _), Finset.sum_sub_distrib]
    rw [e2, ← hab, sub_mul, mul_assoc _ _ (Canon.KLR.e _ _), Canon.KLR.e_mul_self, sub_self]
  intro d hd
  have hAd := Canon.KLR.mul_e_eq_zero_of_sum_cycleWord_eq_zero (extParams P lam) (by omega) σ A
    (fun d => sub_mem (ha d) (sum_mem fun m _ => mul_mem
      (Canon.KLR.dotAlgebra_le_strandAlgebra (extParams P lam) n
        (Canon.Stendhal.redDot_mem_dotAlgebra _)) (hc m d))) hA d hd
  rw [sub_mul, sub_eq_zero] at hAd
  rw [hAd, Finset.sum_mul]
  refine sum_mem fun m _ => ?_
  rw [(Canon.Stendhal.commute_redDot (m : ℕ) _).eq, mul_assoc,
    (Canon.Stendhal.commute_redDot (m : ℕ) _).eq, ← mul_assoc]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, rfl⟩)

end Uniqueness

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  {lam : Fin l → I → ℕ} {i : Fin (l - 1)} {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)

/-- The value of what is made on the first strands is made on the first strands. -/
theorem exists_triVal_eq {n : ℕ} {y : Module.End k (Canon.StendhalAlgebra hQ.toOther lam μ ×
      LocalWQuotient Q lam (crossingPerm i) ν ×
      Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ)}
    (hy : y ∈ strandSpan (triDots hQ lam i μ hν) (triTau hQ lam i μ hν) n) :
    ∃ r ∈ Canon.KLR.strandAlgebra (extParams hQ.toOther lam) (redContent μ l) n,
      triVal hQ lam i hν y = redQuotientMap hQ.toOther lam μ r := by
  let S := Canon.KLR.strandAlgebra (extParams hQ.toOther lam) (redContent μ l) n
  let M : Submodule k (RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ) :=
    (Subalgebra.toSubmodule S).map (redQuotientMap hQ.toOther lam μ).toLinearMap
  suffices h : triVal hQ lam i hν y ∈ M by
    obtain ⟨r, hr, he⟩ := h
    exact ⟨r, hr, he.symm⟩
  have he : ∀ σ, Canon.KLR.e (extParams hQ.toOther lam) σ ∈ S := fun σ =>
    Canon.KLR.dotAlgebra_le_strandAlgebra _ n (Canon.KLR.e_mem_dotAlgebra _ σ)
  have hgen : ∀ g, (∀ σ, triVal hQ lam i hν (g * triIdem hQ lam i hν σ) ∈ M) →
      triVal hQ lam i hν g ∈ M := fun g hg => by
    rw [← mul_one g, ← sum_triIdem hQ hν, Finset.mul_sum, map_sum]
    exact sum_mem fun σ _ => hg σ
  have hone : triVal hQ lam i hν 1 ∈ M := hgen 1 fun σ => by
    rw [one_mul]
    rcases triVal_triIdem hQ hν (lam := lam) (i := i) σ with h | h
    · rw [h, map_zero]; exact zero_mem _
    · rw [h]; exact ⟨_, he σ, rfl⟩
  have hmul : ∀ p q, p ∈ LinearMap.range (triEnd hQ lam i hν) → triVal hQ lam i hν p ∈ M →
      triVal hQ lam i hν q ∈ M → triVal hQ lam i hν (p * q) ∈ M := by
    rintro p q hp ⟨r, hr, hr'⟩ ⟨r', hr₁, hr₁'⟩
    rw [triVal_mul hQ hν hp, ← hr', ← hr₁']
    exact ⟨r * r', S.mul_mem hr hr₁, map_mul (redQuotientMap hQ.toOther lam μ) _ _⟩
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨j, hj, rfl⟩
    · induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨a, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
        · refine hgen _ fun σ => ?_
          rcases triVal_triX_mul_triIdem hQ hν (lam := lam) (i := i) a σ with h | h
          · rw [h]; exact zero_mem _
          · rw [h]
            exact ⟨_, S.mul_mem (Canon.KLR.dotAlgebra_le_strandAlgebra _ n
              (Canon.KLR.x_mem_dotAlgebra _ a)) (he σ), rfl⟩
        · rw [← triIdem_toSeq hQ hν]
          rcases triVal_triIdem hQ hν (lam := lam) (i := i) w.toSeq with h | h
          · rw [h, map_zero]; exact zero_mem _
          · rw [h]; exact ⟨_, he _, rfl⟩
        · rw [← triIdem_orderSeq hQ hν]
          rcases triVal_triIdem hQ hν (lam := lam) (i := i) (orderSeq μ (crossingPerm i) w)
            with h | h
          · rw [h, map_zero]; exact zero_mem _
          · rw [h]; exact ⟨_, he _, rfl⟩
      | algebraMap c =>
        rw [Algebra.algebraMap_eq_smul_one, map_smul]
        exact Submodule.smul_mem _ c hone
      | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
      | mul p q hp' _ hp hq =>
        exact hmul p q (strandSpan_le_range hQ hν (n := n)
          (Canon.IsCrossingFamily.le_strandSpan _ hp')) hp hq
    · refine hgen _ fun σ => ?_
      rcases triTau_realises hQ hν (lam := lam) (i := i) j σ with h | ⟨-, h⟩
      · rw [h, map_zero]; exact zero_mem _
      · rw [h]
        exact ⟨_, S.mul_mem (Canon.KLR.tau_mem_strandAlgebra _ hj) (he σ), rfl⟩
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    exact Submodule.smul_mem _ c hone
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | mul p q hp' _ hp hq => exact hmul p q (strandSpan_le_range hQ hν hp') hp hq

/-- The value is one to one on what is made on the first strands. -/
theorem eq_zero_of_triVal_eq_zero {n : ℕ} (hn : n ≤ Canon.KLR.size (redContent μ l))
    {y : Module.End k (Canon.StendhalAlgebra hQ.toOther lam μ ×
      LocalWQuotient Q lam (crossingPerm i) ν ×
      Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ)}
    (hy : y ∈ strandSpan (triDots hQ lam i μ hν) (triTau hQ lam i μ hν) n)
    (h : triVal hQ lam i hν y = 0) : y = 0 := by
  induction n generalizing y with
  | zero =>
    have hdiag : ∀ y ∈ triDots hQ lam i μ hν, ∃ a b, y = triEnd hQ lam i hν (a, 0, b) := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem y hy => rcases hy with ⟨a, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> exact ⟨_, _, rfl⟩
      | algebraMap c => exact ⟨c • 1, c • 1, by
          rw [Algebra.algebraMap_eq_smul_one, ← triEnd_one hQ hν, ← map_smul]
          simp [Prod.smul_mk]⟩
      | add p q _ _ hp hq =>
        obtain ⟨⟨a, b, rfl⟩, ⟨a', b', rfl⟩⟩ := And.intro hp hq
        exact ⟨a + a', b + b', by rw [← map_add]; simp⟩
      | mul p q _ _ hp hq =>
        obtain ⟨⟨a, b, rfl⟩, ⟨a', b', rfl⟩⟩ := And.intro hp hq
        exact ⟨a * a', b * b', by simp [triEnd_mul, triEnd_apply]⟩
    obtain ⟨a, b, rfl⟩ := hdiag y (Algebra.adjoin_le (by
      rintro z (hz | ⟨j, hj, -⟩)
      · exact hz
      · simp at hj) hy)
    rw [triVal_triEnd, triValue_apply, map_zero, Submodule.coe_zero, zero_add] at h
    obtain ⟨hEF, -⟩ := redUnit_orderUnit_eq_zero hQ lam i hν (μ := μ)
    have hb : redQuotientMap hQ.toOther lam μ (Canon.Stendhal.redUnit hQ.toOther lam μ) *
        orderEmbedding hQ.toOther lam μ (crossingPerm i) b = 0 := by
      rw [← one_mul b, orderEmbedding_mul, orderEmbedding_one, ← mul_assoc, hEF, zero_mul]
    have ha : a = 0 := by
      refine Canon.Stendhal.redEmbedding_injective ?_
      refine IsIdempotentElem.Corner.val_injective ?_
      have h' := congrArg
        (redQuotientMap hQ.toOther lam μ (Canon.Stendhal.redUnit hQ.toOther lam μ) * ·) h
      simp only [mul_add, hb, add_zero, mul_zero, IsIdempotentElem.Corner.mul_val] at h'
      rw [h', map_zero, IsIdempotentElem.Corner.val_zero]
    subst ha
    rw [map_zero, IsIdempotentElem.Corner.val_zero, zero_add] at h
    dsimp only at h
    rw [(orderEmbedding_injective (crossingPerm i)) (h.trans (map_zero _).symm)]
    exact map_zero (triEnd hQ lam i hν)
  | succ n ih =>
    have hsucc : n + 1 ≤ Canon.KLR.size (redContent μ l) := hn
    obtain ⟨c, hc, rfl⟩ := Canon.Stendhal.exists_eq_sum_of_mem_cycleSpan
      (Canon.IsCrossingFamily.span_succ_le (isCrossingFamily_triTau hQ hν) n hy)
    rw [← mul_one (∑ d ∈ _, _), ← sum_triIdem hQ hν, Finset.mul_sum]
    refine Finset.sum_eq_zero fun σ _ => ?_
    let cyc := fun d => cycleProd (triTau hQ lam i μ hν) n d * triIdem hQ lam i hν σ
    let mid := fun d => c d * triIdem hQ lam i hν (wordSeq (cycleLetters n d) σ)
    have hmid : ∀ d, mid d ∈ strandSpan (triDots hQ lam i μ hν) (triTau hQ lam i μ hν) n :=
      fun d => mul_mem (hc d) (Canon.IsCrossingFamily.le_strandSpan _ (triIdem_mem hQ hν _))
    choose r hr hrv using fun d => exists_triVal_eq hQ hν (hmid d)
    let A : ℕ → RedAlgebra hQ.toOther lam μ := fun d => if cyc d = 0 then 0 else r d
    have hprod : ∀ d, c d * cycleProd (triTau hQ lam i μ hν) n d * triIdem hQ lam i hν σ =
        mid d * cyc d := fun d => by
      rcases cycleProd_triTau_realises hQ hν (lam := lam) (i := i) n d σ with h0 | ⟨h0, -⟩
      · simp only [cyc, h0, mul_zero, mul_assoc]
      · simp only [cyc, mid]
        rw [mul_assoc (c d), mul_assoc (c d), ← h0]
    have hval : ∀ d, triVal hQ lam i hν (mid d * cyc d) = redQuotientMap hQ.toOther lam μ
        (A d * cycleWord (extParams hQ.toOther lam) _ n d *
          Canon.KLR.e (extParams hQ.toOther lam) σ) := fun d => by
      by_cases h0 : cyc d = 0
      · simp only [A, if_pos h0, h0, mul_zero, map_zero, zero_mul]
      · obtain ⟨-, hv⟩ := (cycleProd_triTau_realises hQ hν (lam := lam) (i := i) n d
          σ).resolve_left h0
        simp only [A, if_neg h0, cyc]
        rw [triVal_mul hQ hν (strandSpan_le_range hQ hν (hmid d)), hv, hrv, ← map_mul, mul_assoc]
    have hsum : (∑ d ∈ Finset.range (n + 1),
        A d * cycleWord (extParams hQ.toOther lam) (redContent μ l) n d) *
        Canon.KLR.e (extParams hQ.toOther lam) σ ∈ redIdeal hQ.toOther lam μ := by
      refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
      rw [Finset.sum_mul]
      refine (map_sum (redQuotientMap hQ.toOther lam μ) _ _).trans ?_
      simp only [← hval, ← hprod, ← map_sum, ← Finset.sum_mul]
      rw [triVal_mul hQ hν (strandSpan_le_range hQ hν hy), h, zero_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [hprod]
    by_cases h0 : cyc d = 0
    · rw [h0, mul_zero]
    have hmem := mul_e_mem_redIdeal_of_sum hsucc σ A (fun d => by
      simp only [A]
      split_ifs
      exacts [zero_mem _, hr d]) hsum d (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd))
    suffices hm : mid d = 0 by rw [hm, zero_mul]
    refine ih (by omega) (hmid d) ?_
    have hidem : mid d * triIdem hQ lam i hν (wordSeq (cycleLetters n d) σ) = mid d := by
      simp only [mid, mul_assoc]
      rcases triVal_triIdem hQ hν (lam := lam) (i := i) (wordSeq (cycleLetters n d) σ) with
        h1 | -
      · rw [h1, mul_zero]
      · rw [triIdem_mul_self]
    rcases triVal_triIdem hQ hν (lam := lam) (i := i) (wordSeq (cycleLetters n d) σ) with h1 | h1
    · rw [← hidem, h1, mul_zero, map_zero]
    · rw [← hidem, triVal_mul hQ hν (strandSpan_le_range hQ hν (hmid d)), h1, hrv, eE, ← map_mul]
      refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
      simpa only [A, if_neg h0] using hmem

/-- The triangles of bimodule elements are made of dots and crossings. -/
theorem triEnd_mid_mem (y : LocalWQuotient Q lam (crossingPerm i) ν) :
    triEnd hQ lam i hν (0, y, 0) ∈
      strandSpan (triDots hQ lam i μ hν) (triTau hQ lam i μ hν) (Canon.KLR.size μ + l) := by
  let T := strandSpan (triDots hQ lam i μ hν) (triTau hQ lam i μ hν) (Canon.KLR.size μ + l)
  have hdot : ∀ {p}, p ∈ triDots hQ lam i μ hν → p ∈ T := fun hp =>
    Canon.IsCrossingFamily.le_strandSpan _ hp
  have htau : ∀ a, a + 1 < Canon.KLR.size μ + l → triTau hQ lam i μ hν a ∈ T := fun a ha =>
    Canon.IsCrossingFamily.mem_strandSpan ha
  have top : ∀ b : Canon.StendhalAlgebra hQ.toOther lam μ,
      triEnd hQ lam i hν (b, 0, 0) ∈ T := by
    intro b
    induction b using Canon.StendhalAlgebra.induction with
    | algebraMap c =>
      exact hdot (triEnd_top_mem hQ hν (Subalgebra.algebraMap_mem _ c))
    | e w => exact hdot (triEnd_top_mem hQ hν (Canon.Stendhal.e_mem_dotAlgebra w))
    | x a => exact hdot (triEnd_top_mem hQ hν (Canon.Stendhal.x_mem_dotAlgebra a))
    | tau a =>
      rcases Nat.lt_or_ge (a + 1) (Canon.KLR.size μ + l) with ha | ha
      swap
      · rw [Canon.StendhalAlgebra.tau_out _ _ ha, Prod.mk_zero_zero, Prod.mk_zero_zero, map_zero]
        exact zero_mem _
      have he : triEnd hQ lam i hν (tau _ lam μ a, 0, 0) =
          ∑ w : Triple μ l, triTau hQ lam i μ hν a * triTop hQ lam i μ hν w := by
        simp only [triTau, triTop, triEnd_mul, triEnd_apply, map_zero, MulOpposite.unop_zero,
          LinearMap.zero_apply, add_zero, mul_zero]
        rw [← map_sum]
        refine congrArg (triEnd hQ lam i hν) ?_
        simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, ← Finset.mul_sum,
          Canon.StendhalAlgebra.sum_e]
      rw [he]
      exact sum_mem fun w _ => mul_mem (htau a ha)
        (hdot (triEnd_top_mem hQ hν (Canon.Stendhal.e_mem_dotAlgebra w)))
    | add p q hp hq => simpa [← map_add] using add_mem hp hq
    | mul p q hp hq => simpa [triEnd_mul, triEnd_apply] using mul_mem hp hq
  have bot : ∀ b : Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ,
      triEnd hQ lam i hν (0, 0, b) ∈ T := by
    intro b
    induction b using Canon.StendhalAlgebra.induction with
    | algebraMap c =>
      exact hdot (triEnd_bot_mem hQ hν (Subalgebra.algebraMap_mem _ c))
    | e w => exact hdot (triEnd_bot_mem hQ hν (Canon.Stendhal.e_mem_dotAlgebra w))
    | x a => exact hdot (triEnd_bot_mem hQ hν (Canon.Stendhal.x_mem_dotAlgebra a))
    | tau a =>
      rcases Nat.lt_or_ge (a + 1) (Canon.KLR.size μ + l) with ha | ha
      swap
      · rw [Canon.StendhalAlgebra.tau_out _ _ ha, Prod.mk_zero_zero, Prod.mk_zero_zero, map_zero]
        exact zero_mem _
      have he : triEnd hQ lam i hν (0, 0, tau _ _ μ a) = ∑ w : Triple μ l,
          if JoinedAt (i : ℕ) a w then 0 else triTau hQ lam i μ hν a * triBot hQ lam i μ hν w := by
        have hw : ∀ w : Triple μ l,
            (if JoinedAt (i : ℕ) a w then 0 else
              triTau hQ lam i μ hν a * triBot hQ lam i μ hν w) =
            triEnd hQ lam i hν (0, 0,
              tau _ (lam ∘ ⇑(crossingPerm i)⁻¹) μ a * e hQ.toOther _ w) := fun w => by
          split_ifs with hj
          · obtain ⟨l₁, l₂, hw, ha', -⟩ := hj
            rw [Canon.StendhalAlgebra.tau_red _ _ hw ha'.symm, Prod.mk_zero_zero,
              Prod.mk_zero_zero, map_zero]
          · simp [triTau, triBot, triEnd_mul, triEnd_apply, posBot_e_joinSum, hj]
        simp only [hw, ← map_sum]
        refine congrArg (triEnd hQ lam i hν) ?_
        simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, ← Finset.mul_sum,
          Canon.StendhalAlgebra.sum_e]
      rw [he]
      exact sum_mem fun w _ => by
        split_ifs
        exacts [zero_mem _, mul_mem (htau a ha)
          (hdot (triEnd_bot_mem hQ hν (Canon.Stendhal.e_mem_dotAlgebra w)))]
    | add p q hp hq => simpa [← map_add] using add_mem hp hq
    | mul p q hp hq => simpa [triEnd_mul, triEnd_apply] using mul_mem hp hq
  induction y using induction_crossing with
  | zero => rw [Prod.mk_zero_zero, Prod.mk_zero_zero, map_zero]; exact zero_mem _
  | add p q hp hq => simpa [← map_add] using add_mem hp hq
  | smul c p hp => simpa [← map_smul] using Subalgebra.smul_mem _ hp c
  | crossing s hs =>
    obtain ⟨l₁, l₂, hz, hm⟩ := (isJoined_iff_exists_split (lam := lam) hν (s.toTriple hν)).1
      (by rwa [StendhalTriple.tripleEquiv_symm_toTriple])
    have hj : JoinedAt (i : ℕ) l₁.length (s.toTriple hν) := ⟨l₁, l₂, hz, rfl, hm⟩
    have he : triEnd hQ lam i hν (0, crossingClass Q i s, 0) =
        triTop hQ lam i μ hν (s.toTriple hν) * triTau hQ lam i μ hν l₁.length -
          triEnd hQ lam i hν (e _ lam (s.toTriple hν) * tau _ lam μ l₁.length, 0, 0) := by
      rw [triTop, triTau, triEnd_mul, ← map_sub]
      simp [triEnd_apply, posTop_e_joinSum, hj, posClass]
    have hlt : l₁.length + 1 < Canon.KLR.size μ + l := by
      rw [← (s.toTriple hν).length_eq, hz]; simp
    rw [he]
    exact sub_mem (mul_mem (hdot (triEnd_top_mem hQ hν (Canon.Stendhal.e_mem_dotAlgebra _)))
      (htau _ hlt)) (top _)
  | top g p hp =>
    have h' : triEnd hQ lam i hν (0,
        LocalWQuotient.topAction Q lam (crossingPerm i) ν
          (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g)) p, 0) =
        triEnd hQ lam i hν (StendhalAlgebra.toOther hQ lam hν
          (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g)), 0, 0) *
          triEnd hQ lam i hν (0, p, 0) := by
      rw [triEnd_mul]
      simp [triEnd_apply, posTop, ← AlgHom.comp_apply (StendhalAlgebra.ofOther hQ lam hν),
        StendhalAlgebra.ofOther_comp_toOther]
    rw [h']
    exact mul_mem (top _) hp
  | bot g p hp =>
    have h' : triEnd hQ lam i hν (0,
        (LocalWQuotient.bottomAction Q lam (crossingPerm i) ν
          (StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g))).unop p, 0) =
        triEnd hQ lam i hν (0, p, 0) * triEnd hQ lam i hν (0, 0,
          StendhalAlgebra.toOther hQ _ hν (StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g))) := by
      rw [triEnd_mul]
      simp [triEnd_apply, posBot, ← AlgHom.comp_apply (StendhalAlgebra.ofOther hQ _ hν),
        StendhalAlgebra.ofOther_comp_toOther]
    rw [h']
    exact mul_mem hp (bot _)

/-- The map out of `B̃_w` is one to one. -/
theorem crossingMap_injective : Function.Injective (crossingMap hQ lam i hν) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  have h := eq_zero_of_triVal_eq_zero hQ hν (n := Canon.KLR.size μ + l)
    (by rw [Canon.Stendhal.size_redContent]) (triEnd_mid_mem hQ hν y)
    (by rw [triVal_triEnd, triValue_apply, hy, map_zero, map_zero, Submodule.coe_zero,
      IsIdempotentElem.Corner.val_zero, zero_add, zero_add])
  have h' := congrArg (fun f => (f (1, 0, 1)).2.1) h
  simpa [triEnd_apply_one] using h'

end FloerLinks.Webster.RedKLR

end
