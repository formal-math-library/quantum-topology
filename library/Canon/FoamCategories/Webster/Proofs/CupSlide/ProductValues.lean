import Canon.FoamCategories.Webster.Proofs.CupMiddle.Span
import Canon.FoamCategories.Webster.Proofs.CupSlide.CupMaps
import Canon.FoamCategories.Webster.Proofs.RedKLR.EdgeMiddle
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidBijective
import Canon.Lemmas.FloerLinks.Webster.Moves.BraidingProductIso

/-!
# The product of a cup with crossed red strands, in the block

Where the order at the bottom keeps the two ends of the box in their order, a class of the cup
times a diagram of crossed red strands is zero exactly when the value of the diagram below the
maximum is killed in the middle. So two diagrams agree below the class when their values differ
by what is killed in the middle.

## Main statements

* `FloerLinks.Webster.CupMiddle.prodTmul_gapClass_eq_zero_iff_value`: the zeros.
* `FloerLinks.Webster.CupMiddle.prodTmul_gapClass_congr_of_mem`: agreement modulo what is
  killed.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

universe u v

namespace FloerLinks.Webster.CupMiddle

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (extParams redUnit)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w : List I}
  {l : ℕ} {lam lam' : Fin (l + 2) → I → ℕ} {π π' σ : Equiv.Perm (Fin (l + 2))}
  {j : Fin (l + 1)} {ν : Multiset I} {g N : I →₀ ℕ}
  (hg : Finsupp.toMultiset g = capContent C w lam' j)
  (hN : Finsupp.toMultiset N = ν + capContent C w lam' j)
  (hQ : IsParameterPolynomials C Q) (h : lam' = lam ∘ ⇑π⁻¹)
  (x : CapPlace lam' j ν)

omit [Fintype I] [DecidableEq I] in
/-- The strands of the box. -/
theorem size_pairBox :
    Canon.KLR.size (embedContent (pairColour π j) g 2) = Canon.KLR.size g + 2 := by
  rw [← Canon.Stendhal.size_redContent]
  rw [Canon.KLR.size, Canon.KLR.size, embedContent, ← Finsupp.toMultiset_map, Multiset.card_map]

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The middle arrangements below the maximum are idempotent. -/
theorem val_capIdem_mul_val_capIdem :
    (algebraValue hQ lam hN π h (capIdem C Q w x)).val *
        (algebraValue hQ lam hN π h (capIdem C Q w x)).val =
      (algebraValue hQ lam hN π h (capIdem C Q w x)).val := by
  rw [← IsIdempotentElem.Corner.val_mul, ← map_mul, ← gapIdem_eq_capIdem,
    gapIdem_mul_self (by have := pos_le_card x; have := j.isLt; simp; omega)]

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- A multiple of what is killed below the maximum has its value among what is killed. -/
theorem val_capIdem_mul_mem_map (x : CapPlace lam' j ν)
    {z : TensorProductAlgebra Q lam' (ν + capContent C w lam' j)}
    (hz : z ∈ boxKilled C Q D w x) (q : CutBlock hQ.toOther lam N) :
    (algebraValue hQ lam hN π h (capIdem C Q w x)).val *
        (algebraValue hQ lam hN π h z).val * q ∈
      (middleKilled (gapLeft π x) (gapRight π x) (pairKilled C Q D w lam π hg hQ h)).map
        (gapMap lam π hQ.toOther x hg hN).toLinearMap := by
  obtain ⟨y, hy, he⟩ := val_capIdem_mul_mem hg hN hQ h x hz
  obtain ⟨r, rfl⟩ := gapMap_surjective π x hg hN q
  refine ⟨y * r, mul_mem_middleKilled hy r, ?_⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← IsIdempotentElem.Corner.val_mul,
    ← map_mul (algebraValue hQ lam hN π h)]
  exact congrArg (· * gapMap lam π hQ.toOther x hg hN r) he

variable (hcap : HasCapModules C Q D w lam' j ν) (hπ : π' = σ * π)

include hcap hπ

/-- **A class of the cup times crossed red strands is zero exactly when their value below the
maximum is killed in the middle.** -/
theorem prodTmul_gapClass_eq_zero_iff_value
    (hord : π' (π⁻¹ j.castSucc) < π' (π⁻¹ j.succ))
    (b : BraidingBimodule Q lam' σ (ν + capContent C w lam' j)) :
    prodTmul (cupBimodule C Q D w lam' j ν)
        (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
        (gapClass C Q D w lam' j x.triple (x.pos + j)) b = 0 ↔
      (algebraValue hQ lam hN π h (capIdem C Q w x)).val * braidingValue hQ lam hN π σ h b ∈
        (middleKilled (gapLeft π x) (gapRight π x) (pairKilled C Q D w lam π hg hQ h)).map
          (gapMap lam π hQ.toOther x hg hN).toLinearMap := by
  refine (prodTmul_gapClass_eq_zero_iff hcap
    (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j)) x b).trans ?_
  set F := (algebraValue hQ lam hN π h (capIdem C Q w x)).val
  constructor
  · intro hb
    replace hb : b ∈ AddSubgroup.closure {y | ∃ z ∈ boxKilled C Q D w x,
      ∃ b' : BraidingBimodule Q lam' σ (ν + capContent C w lam' j), y = z • b'} := hb
    induction hb using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨z, hz, b', rfl⟩ := hy
      rw [show braidingValue hQ lam hN π σ h (z • b') = _ from
          braidingValue_smul hQ lam hN π σ h z b',
        ← mul_assoc]
      exact val_capIdem_mul_mem_map hg hN hQ h x hz _
    | zero =>
      rw [map_zero, mul_zero]
      exact zero_mem _
    | add y y' _ _ hy hy' =>
      rw [map_add, mul_add]
      exact add_mem hy hy'
    | neg y _ hy =>
      rw [map_neg, mul_neg]
      exact neg_mem hy
  rintro ⟨y, hy, he⟩
  rw [AlgHom.toLinearMap_apply] at he
  have hU : braidingValue hQ lam hN π σ h b * blockUnit hQ.toOther lam N π' =
      braidingValue hQ lam hN π σ h b :=
    (braidingStrip hQ lam hN π σ h hπ b).2.2
  have hmem := mul_gapMap_mul_blockUnit_mem hg hN hQ h x hord hy
  rw [he, ← mul_assoc, val_capIdem_mul_val_capIdem hN hQ h x, mul_assoc, hU] at hmem
  set T := AddSubgroup.closure {y | ∃ z ∈ boxKilled C Q D w x,
    ∃ b' : BraidingBimodule Q lam' σ (ν + capContent C w lam' j), y = z • b'}
  have hc : capIdem C Q w x • b ∈ T := by
    suffices hs : ∀ q ∈ AddSubgroup.closure {q | ∃ z ∈ boxKilled C Q D w x, ∃ y',
        blockUnit hQ.toOther lam N π * y' * blockUnit hQ.toOther lam N π' = y' ∧
          q = (algebraValue hQ lam hN π h (capIdem C Q w x * z)).val * y'},
        ∃ t ∈ T, braidingValue hQ lam hN π σ h t = q by
      obtain ⟨t, ht, hte⟩ := hs _ hmem
      rw [← braidingValue_smul] at hte
      rwa [← (braidingStrip_bijective hQ lam hN π σ h hπ).1 (Strip.ext hte)]
    intro q hq
    induction hq using AddSubgroup.closure_induction with
    | mem q hq =>
      obtain ⟨z, hz, y', hy', rfl⟩ := hq
      have h₁ : blockUnit hQ.toOther lam N π * y' = y' := by
        conv_lhs => rw [← hy']
        rw [← mul_assoc, ← mul_assoc, (isIdempotentElem_blockUnit π).eq, hy']
      have h₂ : y' * blockUnit hQ.toOther lam N π' = y' := by
        conv_lhs => rw [← hy']
        rw [mul_assoc, (isIdempotentElem_blockUnit π').eq, hy']
      obtain ⟨b', hb'⟩ := (braidingStrip_bijective hQ lam hN π σ h hπ).2 (Strip.mk y' h₁ h₂)
      refine ⟨(capIdem C Q w x * z) • b', AddSubgroup.subset_closure ⟨_, ?_, b', rfl⟩, ?_⟩
      · rw [show capIdem C Q w x * z = z - (1 - capIdem C Q w x) * z by
          rw [sub_mul, one_mul, sub_sub_cancel]]
        exact Submodule.sub_mem _ hz (Submodule.smul_mem _ (op z)
          (Submodule.subset_span (Set.mem_insert _ _)))
      · rw [braidingValue_smul, ← val_braidingStrip hQ lam hN π σ h hπ b', hb']
        rfl
    | zero => exact ⟨0, zero_mem T, map_zero _⟩
    | add p q _ _ hp hq =>
      obtain ⟨t, ht, rfl⟩ := hp
      obtain ⟨t', ht', rfl⟩ := hq
      exact ⟨t + t', add_mem ht ht', map_add _ _ _⟩
    | neg p _ hp =>
      obtain ⟨t, ht, rfl⟩ := hp
      exact ⟨-t, neg_mem ht, map_neg _ _⟩
  have hd : (1 - capIdem C Q w x) • b ∈ T :=
    AddSubgroup.subset_closure ⟨_, Submodule.subset_span (Set.mem_insert _ _), b, rfl⟩
  have hb : b ∈ T := by simpa [sub_smul] using add_mem hc hd
  exact hb

/-- Diagrams whose values differ by what is killed in the middle of the box agree below a
class. -/
theorem prodTmul_gapClass_congr_of_mem (hord : π' (π⁻¹ j.castSucc) < π' (π⁻¹ j.succ))
    {b b' : BraidingBimodule Q lam' σ (ν + capContent C w lam' j)}
    {y : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (gapLeft π x + (embedContent (pairColour π j) g 2 + gapRight π x))}
    (hy : inMiddle (gapLeft π x) (gapRight π x)
        (pairEquiv π g hQ.toOther h (middleUnit C Q w lam' j hg hQ)) * y ∈
      middleKilled _ _ (pairKilled C Q D w lam π hg hQ h))
    (he : (algebraValue hQ lam hN π h (capIdem C Q w x)).val *
        (braidingValue hQ lam hN π σ h b - braidingValue hQ lam hN π σ h b') =
      (algebraValue hQ lam hN π h (capIdem C Q w x)).val * gapMap lam π hQ.toOther x hg hN y) :
    prodTmul (cupBimodule C Q D w lam' j ν)
        (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
        (gapClass C Q D w lam' j x.triple (x.pos + j)) b =
      prodTmul (cupBimodule C Q D w lam' j ν)
        (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
        (gapClass C Q D w lam' j x.triple (x.pos + j)) b' := by
  refine sub_eq_zero.1 ((map_sub _ b b').symm.trans
    ((prodTmul_gapClass_eq_zero_iff_value hg hN hQ h x hcap hπ hord (b - b')).2 ?_))
  rw [map_sub, he]
  set a := pairEquiv π g hQ.toOther h (middleUnit C Q w lam' j hg hQ)
  set E := Canon.KLR.juxtapose (extParams hQ.toOther lam) (gapLeft π x) _
    (Canon.KLR.e _ (leftColours π x) ⊗ₜ
      Canon.KLR.juxtapose _ (embedContent (pairColour π j) g 2) (gapRight π x)
        (1 ⊗ₜ Canon.KLR.e _ (rightColours π x))) with hE
  have hF : (algebraValue hQ lam hN π h (capIdem C Q w x)).val =
      gapMap lam π hQ.toOther x hg hN (E * inMiddle (gapLeft π x) (gapRight π x) a) := by
    rw [val_algebraValue_capIdem hg hN hQ h x, placedBox_apply, hE, inMiddle,
      ← Canon.KLR.juxtapose_mul_mul, ← Canon.KLR.juxtapose_mul_mul, mul_one, mul_one, one_mul]
  refine ⟨E * (inMiddle (gapLeft π x) (gapRight π x) a * y), ?_, by
    rw [AlgHom.toLinearMap_apply, hF, ← map_mul, mul_assoc]⟩
  refine (show middleKilled _ _ (pairKilled C Q D w lam π hg hQ h) ≤
    (middleKilled _ _ (pairKilled C Q D w lam π hg hQ h)).comap (LinearMap.mulLeft k E) from
      middleKilled_le fun c hc r => ?_)
    hy
  simp only [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
  rw [show E * inMiddle (gapLeft π x) (gapRight π x) c =
        inMiddle (gapLeft π x) (gapRight π x) c * E by
      simp only [hE, inMiddle, ← Canon.KLR.juxtapose_mul_mul, mul_one, one_mul]]
  exact mul_mem_middleKilled (mul_mem_middleKilled (inMiddle_mem_middleKilled hc) E) r

end FloerLinks.Webster.CupMiddle

end
