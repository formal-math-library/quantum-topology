import Canon.FoamCategories.Webster.Proofs.CapSpan
import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxShuffle
import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxSubmodule
import Canon.FoamCategories.Webster.Proofs.CupMiddle.Values

/-!
# What the box of a cup at a gap kills on coloured strands

With the colours of the two ends those of an order, what the box kills is a right ideal that
contains the diagrams from sequences with a black strand first or last, the two ends in either
order. What the box kills below the maximum has its value among what is killed in the middle.

## Main definitions

* `FloerLinks.Webster.CupMiddle.pairKilled`: what the box kills.

## Main statements

* `FloerLinks.Webster.CupMiddle.mul_e_mem_pairKilled_of_head`,
  `FloerLinks.Webster.CupMiddle.mul_e_mem_pairKilled_of_last`: a black strand at an edge.
* `FloerLinks.Webster.CupMiddle.val_capIdem_mul_mem`: what is killed below the maximum.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

universe u v

namespace FloerLinks.Webster.CupMiddle

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (extParams RedAlgebra redUnit colours colours_append Triple
  isIdempotentElem_redUnit toSeq_mul_redUnit redUnit_mul_toSeq)
open FloerLinks.Webster.Stendhal (boxLabels IsBlackAt)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open scoped TensorProduct

section Last

variable {J : Type u} {D : Canon.CartanDatum J} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {μ : J →₀ ℕ}

open scoped Classical in
/-- A strand at the right end may be taken with the other colours of the bottom in their order. -/
theorem e_mul_mul_e_mem_span_of_last {v s : Canon.KLR.Seq μ} {a : J} {L : List J}
    (hv : v.1 = L ++ [a]) (z : Canon.KLR.KLRAlgebra P μ) :
    Canon.KLR.e P v * z * Canon.KLR.e P s ∈ Submodule.span k {y | ∃ r r' v',
      (∃ L', v'.1 = L' ++ [a] ∧ L'.Sublist s.1) ∧ y = r * Canon.KLR.e P v' * r'} := by
  obtain ⟨ν', hν'⟩ : ∃ ν' : J →₀ ℕ, Finsupp.toMultiset ν' = (L : Multiset J) :=
    ⟨Multiset.toFinsupp (L : Multiset J), Multiset.toFinsupp_toMultiset _⟩
  have hμ : μ = ν' + Finsupp.single a 1 := (Function.LeftInverse.injective
      (g := Multiset.toFinsupp) Finsupp.toMultiset_toFinsupp) (by
    rw [map_add, hν', ← v.2, hv, Finsupp.toMultiset_single, one_smul, ← Multiset.coe_singleton,
      Multiset.coe_add])
  subst hμ
  obtain ⟨F, hF⟩ := exists_juxtapose_mul_eq_sum (s := s)
    (Canon.KLR.e P (⟨L, hν'.symm⟩ : Canon.KLR.Seq ν') ⊗ₜ
      Canon.KLR.e P (Canon.KLR.Seq.const a 1)) z
  have hve : Canon.KLR.juxtapose P ν' (Finsupp.single a 1)
      (Canon.KLR.e P (⟨L, hν'.symm⟩ : Canon.KLR.Seq ν') ⊗ₜ
        Canon.KLR.e P (Canon.KLR.Seq.const a 1)) = Canon.KLR.e P v := by
    rw [Canon.KLR.juxtapose_e]
    exact congrArg _ (Canon.KLR.Seq.ext (by
      rw [Canon.KLR.Seq.append_val, Canon.KLR.Seq.const_val, hv]; rfl))
  rw [← hve, hF]
  refine Submodule.sum_mem _ fun f _ => Submodule.subset_span
    ⟨Canon.KLR.juxtapose P _ _ (Canon.KLR.e P (⟨L, hν'.symm⟩ : Canon.KLR.Seq ν') ⊗ₜ
      Canon.KLR.e P (Canon.KLR.Seq.const a 1) * F f),
      Canon.KLR.crossingWord P _ (Canon.KLR.shuffleLetters 0 f.1) * Canon.KLR.e P s,
      f.leftSeq.append f.rightSeq, ⟨f.leftSeq.1, ?_, leftPart_sublist f.1 s.1⟩, ?_⟩
  · rw [Canon.KLR.Seq.append_val, Canon.KLR.Seq.eq_const f.rightSeq, Canon.KLR.Seq.const_val]
    rfl
  · rw [map_mul (Canon.KLR.juxtapose P ν' (Finsupp.single a 1)) _
      (Canon.KLR.e P f.leftSeq ⊗ₜ Canon.KLR.e P f.rightSeq), Canon.KLR.juxtapose_e]

end Last

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (D : ℕ) (w : List I)
  {l : ℕ} (lam : Fin (l + 2) → I → ℕ) {lam' : Fin (l + 2) → I → ℕ} (π : Equiv.Perm (Fin (l + 2)))
  {j : Fin (l + 1)} {ν : Multiset I} {g N : I →₀ ℕ}
  (hg : Finsupp.toMultiset g = capContent C w lam' j)
  (hN : Finsupp.toMultiset N = ν + capContent C w lam' j)
  (hQ : IsParameterPolynomials C Q) (h : lam' = lam ∘ ⇑π⁻¹)

/-- What the box kills, with the colours of the two ends those of an order. -/
def pairKilled : Submodule k (Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
    (embedContent (pairColour π j) g 2)) :=
  (CupFirst.boxKilledColours hQ.toOther lam' j g (CupFirst.boxSubmodule C Q D w lam' hg hQ)).map
    (pairEquiv π g hQ.toOther h).toLinearMap

variable {C Q D w lam π}

omit [Fintype I] [DecidableEq I] in
/-- Membership. -/
theorem pairEquiv_mem_pairKilled {r : RedAlgebra hQ.toOther (boxLabels lam' j) g} :
    pairEquiv π g hQ.toOther h r ∈ pairKilled C Q D w lam π hg hQ h ↔
      r ∈ CupFirst.boxKilledColours hQ.toOther lam' j g
        (CupFirst.boxSubmodule C Q D w lam' hg hQ) :=
  ⟨fun ⟨_, hr', he⟩ => (pairEquiv π g hQ.toOther h).injective he ▸ hr',
    fun hr => Submodule.mem_map_of_mem hr⟩

omit [Fintype I] [DecidableEq I] in
/-- **It is a right ideal.** -/
theorem mul_mem_pairKilled {a} (ha : a ∈ pairKilled C Q D w lam π hg hQ h)
    (b : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) (embedContent (pairColour π j) g 2)) :
    a * b ∈ pairKilled C Q D w lam π hg hQ h := by
  obtain ⟨a, rfl⟩ := (pairEquiv π g hQ.toOther h).surjective a
  obtain ⟨b, rfl⟩ := (pairEquiv π g hQ.toOther h).surjective b
  rw [← map_mul, pairEquiv_mem_pairKilled]
  exact CupFirst.mul_mem_boxKilledColours ((pairEquiv_mem_pairKilled hg hQ h).1 ha) b

omit [Fintype I] [DecidableEq I] in
/-- **A black strand first is killed.** -/
theorem mul_e_mem_pairKilled_of_head
    (u : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) (embedContent (pairColour π j) g 2))
    {t : Canon.KLR.Seq (embedContent (pairColour π j) g 2)} {i : I} {L : List (I ⊕ ℕ)}
    (ht : t.1 = Sum.inl i :: L) :
    u * Canon.KLR.e (extParams hQ.toOther lam) t ∈ pairKilled C Q D w lam π hg hQ h := by
  classical
  obtain ⟨u, rfl⟩ := (pairEquiv π g hQ.toOther h).surjective u
  obtain ⟨t, rfl⟩ := (Canon.KLR.seqEquiv (strandColour I (pairColour π j)) rfl).surjective t
  rw [Canon.KLR.seqEquiv_val, List.map_eq_cons_iff] at ht
  obtain ⟨d, T, ht, hd, -⟩ := ht
  rcases d with d | d
  · rw [pairEquiv, ← embedIso_e hQ.toOther g (redValue_pairColour π h), ← map_mul]
    exact Submodule.mem_map_of_mem (CupFirst.blackFirst_le_boxKilledColours
      (fun v hv => CupFirst.mem_boxSubmodule_of_ofStendhal_eq_zero hg hQ hv)
      (CupFirst.e_mem_blackFirst ht u))
  · simp at hd

omit [Fintype I] [DecidableEq I] in
/-- **A black strand last is killed.** -/
theorem mul_e_mem_pairKilled_of_last
    (u : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) (embedContent (pairColour π j) g 2))
    {t : Canon.KLR.Seq (embedContent (pairColour π j) g 2)} {i : I} {L : List (I ⊕ ℕ)}
    (ht : t.1 = L ++ [Sum.inl i]) :
    u * Canon.KLR.e (extParams hQ.toOther lam) t ∈ pairKilled C Q D w lam π hg hQ h := by
  classical
  obtain ⟨u, rfl⟩ := (pairEquiv π g hQ.toOther h).surjective u
  obtain ⟨t, rfl⟩ := (Canon.KLR.seqEquiv (strandColour I (pairColour π j)) rfl).surjective t
  rw [Canon.KLR.seqEquiv_val, List.map_eq_append_iff] at ht
  obtain ⟨T, T', ht, -, hT'⟩ := ht
  obtain ⟨d, rfl, hd⟩ := List.map_eq_singleton_iff.1 hT'
  rcases d with d | d
  swap
  · simp at hd
  rw [pairEquiv, ← embedIso_e hQ.toOther g (redValue_pairColour π h), ← map_mul]
  refine Submodule.mem_map_of_mem (CupFirst.mem_boxKilledColours.2 fun b => ?_)
  set R := CupFirst.boxSubmodule C Q D w lam' hg hQ
  rw [← cornerValue_redUnit_mul_mul]
  have hu : redUnit hQ.toOther (boxLabels lam' j) g = ∑ z : Triple g 2,
      Canon.KLR.e (extParams hQ.toOther (boxLabels lam' j)) z.toSeq := rfl
  rw [mul_assoc (redUnit hQ.toOther (boxLabels lam' j) g), mul_assoc (u * _) b,
    mul_assoc u (Canon.KLR.e _ t), ← mul_assoc (Canon.KLR.e _ t) b, hu, Finset.mul_sum,
    ← hu, Finset.mul_sum, Finset.mul_sum, map_sum]
  refine sum_mem fun z _ => ?_
  rw [← mul_assoc]
  have key := e_mul_mul_e_mem_span_of_last (P := extParams hQ.toOther (boxLabels lam' j))
    (v := t) (s := z.toSeq) ht b
  generalize redUnit hQ.toOther (boxLabels lam' j) g * u = u'
  generalize Canon.KLR.e (extParams hQ.toOther (boxLabels lam' j)) t * b *
    Canon.KLR.e (extParams hQ.toOther (boxLabels lam' j)) z.toSeq = q at key ⊢
  induction key using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨r, r', v', ⟨L', hv', hsub⟩, rfl⟩ := hy
    obtain ⟨z', hz'⟩ := exists_toSeq_eq v' (by
      rw [hv', List.filterMap_append, List.filterMap_cons_none rfl, List.filterMap_nil,
        List.append_nil]
      exact pairwise_getRight_of_sublist z hsub)
    have hblack : IsBlackAt (Canon.KLR.size g + 2 - 1) z' := by
      have hlen := z'.length_eq
      have hz'' : colours 0 z'.1 = L' ++ [Sum.inl d] :=
        (congrArg Canon.KLR.Seq.val hz').trans hv'
      obtain h0 | ⟨M, o, hM⟩ := z'.1.eq_nil_or_concat'
      · rw [h0] at hlen; simp at hlen
      rw [hM, List.length_append, List.length_singleton] at hlen
      rw [hM, colours_append] at hz''
      have h1 := congrArg List.getLast? hz''
      rcases o with _ | o
      · simp [colours] at h1
      · exact ⟨o, by
          rw [hM, show Canon.KLR.size g + 2 - 1 = M.length by omega]
          simp⟩
    rw [← hz', show u' * (r * Canon.KLR.e _ z'.toSeq * r') =
      u' * r * Canon.KLR.e _ z'.toSeq * r' by simp only [mul_assoc]]
    exact CupFirst.mem_boxKilledColours.1 (CupFirst.mul_e_mem_boxKilledColours
      (fun r hr a => CupFirst.mul_mem_boxSubmodule hg hQ hr a)
      (by rw [CupFirst.coe_boxSubmodule]; exact hasBlackEdges_boxRelations hg hQ)
      (Or.inr hblack) (u' * r)) r'
  | zero => rw [mul_zero, map_zero]; exact zero_mem R
  | add a a' _ _ ha ha' => rw [mul_add, map_add]; exact add_mem ha ha'
  | smul c a _ ha => rw [mul_smul_comm, map_smul]; exact R.smul_mem c ha

omit [Fintype I] [DecidableEq I] in
/-- The arrangements that are not in the middle are killed. -/
theorem redUnit_sub_middleUnit_mem :
    redUnit hQ.toOther (boxLabels lam' j) g - middleUnit C Q w lam' j hg hQ ∈
      CupFirst.boxKilledColours hQ.toOther lam' j g (CupFirst.boxSubmodule C Q D w lam' hg hQ) := by
  classical
  refine CupFirst.mem_boxKilledColours.2 fun b => ?_
  set R := CupFirst.boxSubmodule C Q D w lam' hg hQ with hR
  let S : Finset (StendhalTriple (capPair lam' j) (capContent C w lam' j)) :=
    Finset.univ.filter fun s =>
      (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card (capContent C w lam' j)
  have hu : redUnit hQ.toOther (boxLabels lam' j) g =
      ∑ s : StendhalTriple (capPair lam' j) (capContent C w lam' j),
        Canon.KLR.e (extParams hQ.toOther (boxLabels lam' j)) (s.toTriple hg).toSeq :=
    ((tripleEquiv (lam := capPair lam' j) hg).sum_comp fun z : Triple g 2 =>
      Canon.KLR.e (extParams hQ.toOther (boxLabels lam' j)) z.toSeq).symm
  have hm : redUnit hQ.toOther (boxLabels lam' j) g - middleUnit C Q w lam' j hg hQ =
      ∑ s ∈ Sᶜ, Canon.KLR.e (extParams hQ.toOther (boxLabels lam' j)) (s.toTriple hg).toSeq := by
    rw [middleUnit, finsum_eq_sum_of_fintype, hu, sub_eq_iff_eq_add,
      ← Finset.sum_compl_add_sum S]
    exact congrArg _ (Finset.sum_subtype S (fun s => by simp [S])
      (fun s => Canon.KLR.e (extParams hQ.toOther (boxLabels lam' j)) (s.toTriple hg).toSeq))
  rw [hm, Finset.sum_mul, map_sum]
  refine sum_mem fun s hs => ?_
  rw [← toSeq_mul_redUnit, cornerValue_mul, cornerValue_e]
  refine CupFirst.mul_mem_boxSubmodule hg hQ ?_ _
  show _ ∈ boxRelations C Q D w lam' j hg hQ
  rw [← StendhalAlgebra.toOther_idem hQ hg, toOther_mem_boxRelations_iff,
    TensorProductAlgebra.mk_idem, TensorProductAlgebra.flip_idem,
    ← mul_one (TensorProductAlgebra.idem Q (capPair lam' j) s)]
  exact idem_mul_mem_span_killed_of_not_middle (by simpa [S] using hs) 1

omit [Fintype I] [DecidableEq I] in
/-- The middle arrangements keep what is killed in the box. -/
theorem middleUnit_mul_mem {r : RedAlgebra hQ.toOther (boxLabels lam' j) g}
    (hr : r ∈ CupFirst.boxKilledColours hQ.toOther lam' j g
      (CupFirst.boxSubmodule C Q D w lam' hg hQ)) :
    middleUnit C Q w lam' j hg hQ * r ∈ CupFirst.boxKilledColours hQ.toOther lam' j g
      (CupFirst.boxSubmodule C Q D w lam' hg hQ) := by
  refine CupFirst.mem_boxKilledColours.2 fun b => ?_
  set u := redUnit hQ.toOther (boxLabels lam' j) g
  have h₁ : cornerValue hQ.toOther (boxLabels lam' j) g (u * (r * b)) ∈
      CupFirst.boxSubmodule C Q D w lam' hg hQ := by
    rw [cornerValue_redUnit_mul]
    exact CupFirst.mem_boxKilledColours.1 hr b
  have h₂ := CupFirst.mem_boxKilledColours.1 (redUnit_sub_middleUnit_mem (D := D) hg hQ) (r * b)
  rw [sub_mul, map_sub] at h₂
  have h₃ := sub_mem h₁ h₂
  rwa [sub_sub_cancel, ← mul_assoc] at h₃

omit [Fintype I] [DecidableEq I] in
/-- A killed diagram of the box between straight strands is killed in the middle. -/
theorem placedBox_mem_map_middleKilled (x : CapPlace lam' j ν) {a}
    (ha : a ∈ pairKilled C Q D w lam π hg hQ h) :
    placedBox hQ.toOther lam π x hg hN a ∈
      (middleKilled (gapLeft π x) (gapRight π x) (pairKilled C Q D w lam π hg hQ h)).map
        (gapMap lam π hQ.toOther x hg hN).toLinearMap := by
  refine ⟨_, mul_mem_middleKilled (inMiddle_mem_middleKilled ha) (Canon.KLR.juxtapose _ _ _
    (Canon.KLR.e _ (leftColours π x) ⊗ₜ Canon.KLR.juxtapose _ _ _
      (1 ⊗ₜ Canon.KLR.e _ (rightColours π x)))), ?_⟩
  rw [AlgHom.toLinearMap_apply, placedBox_apply, inMiddle, ← Canon.KLR.juxtapose_mul_mul,
    ← Canon.KLR.juxtapose_mul_mul, one_mul, one_mul, mul_one]

omit [Fintype I] [DecidableEq I] in
/-- **What is killed below the maximum has its value among what is killed in the middle.** -/
theorem val_capIdem_mul_mem (x : CapPlace lam' j ν)
    {z : TensorProductAlgebra Q lam' (ν + capContent C w lam' j)}
    (hz : z ∈ boxKilled C Q D w x) :
    (algebraValue hQ lam hN π h (capIdem C Q w x * z)).val ∈
      (middleKilled (gapLeft π x) (gapRight π x) (pairKilled C Q D w lam π hg hQ h)).map
        (gapMap lam π hQ.toOther x hg hN).toLinearMap := by
  classical
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | ⟨v, hv, rfl⟩
    · rw [mul_sub, mul_one, capIdem_mul_self, sub_self, map_zero,
        IsIdempotentElem.Corner.val_zero]
      exact zero_mem _
    · obtain ⟨r, hr⟩ := cornerValue_surjective
        (StendhalAlgebra.toOther hQ (capPair lam' j) hg (StendhalAlgebra.mk Q _ v))
      rw [val_capIdem_mul_insertDiagram hg hN hQ h x v hr, val_capIdem_mul_gapMap_inMiddle]
      refine placedBox_mem_map_middleKilled hg hN hQ h x ((pairEquiv_mem_pairKilled hg hQ h).2
        (middleUnit_mul_mem hg hQ (CupFirst.mem_boxKilledColours.2 fun b => ?_)))
      set u := redUnit hQ.toOther (boxLabels lam' j) g with hu
      rw [show u * r * u * b = (u * r * u) * u * b by
          rw [mul_assoc (u * r) u u, hu, (isIdempotentElem_redUnit _ _ g).eq],
        cornerValue_mul, cornerValue_redUnit_mul_mul, hr]
      exact CupFirst.mul_mem_boxSubmodule hg hQ ((toOther_mem_boxRelations_iff hg hQ _).2 hv) _
  | zero => rw [mul_zero, map_zero, IsIdempotentElem.Corner.val_zero]; exact zero_mem _
  | add a b _ _ ha hb =>
    rw [mul_add, map_add, IsIdempotentElem.Corner.val_add]
    exact add_mem ha hb
  | smul c a _ ha =>
    rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc, map_mul, IsIdempotentElem.Corner.val_mul]
    obtain ⟨y, hy, he⟩ := ha
    obtain ⟨r, hr⟩ := gapMap_surjective π x hg hN (P := hQ.toOther)
      ((algebraValue hQ lam hN π h c.unop).val)
    refine ⟨y * r, mul_mem_middleKilled hy r, ?_⟩
    rw [AlgHom.toLinearMap_apply] at he ⊢
    rw [map_mul, he, hr]

end FloerLinks.Webster.CupMiddle

end
