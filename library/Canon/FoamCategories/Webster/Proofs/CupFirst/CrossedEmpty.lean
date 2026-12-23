import Canon.FoamCategories.Webster.Proofs.CupFirst.FrontPairFrame

/-!
# The strands behind a pair that cannot hold the box of the cup

Let `τ` carry the red strands `j`, `j + 1`, which are not the ends of the cup, to the first two
places. If the black strands behind the box of this pair below do not hold those of the box of the
cup, every diagram to such an arrangement brings a strand of the pair into the cup first, so a
black one. So the part of the product at these arrangements is zero.

## Main statements

* `FloerLinks.Webster.CupFirst.eq_zero_of_op_placedBox_one_smul`: it is zero.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit Triple extParams toMultiset_redContent)
open FloerLinks.Webster.Stendhal (boxLabels insertBox)
open Canon.KLR (Seq Shuffle leftPart crossingWord shuffleLetters)
open FloerLinks.Webster.RedKLR
open FloerLinks.Webster.RedStrip (algebraValue colourValue)
open scoped TensorProduct Classical

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

attribute [local instance high] instBEqOfDecidableEq

attribute [local instance] instModuleCrossedCup

/-- The black colours of a renamed sequence are the content. -/
theorem filterMap_getLeft_embedContent {I : Type u} {f : ℕ ↪ ℕ} {g : I →₀ ℕ} {n : ℕ}
    (s : Seq (embedContent f g n)) :
    Multiset.filterMap Sum.getLeft? (s.1 : Multiset (I ⊕ ℕ)) = Finsupp.toMultiset g := by
  rw [s.2, embedContent, ← Finsupp.toMultiset_map, toMultiset_redContent, Multiset.map_add,
    Multiset.map_map, Multiset.map_map, Multiset.filterMap_add, Multiset.filterMap_map,
    Multiset.filterMap_map]
  refine (congrArg₂ (· + ·) (Multiset.filterMap_some _)
    (Multiset.eq_zero_of_forall_notMem fun b hb => ?_)).trans (add_zero _)
  simp [Multiset.mem_filterMap, strandColour_inr] at hb

/-- The part taken out of two lists begins in the first one or lies in the second. -/
theorem head?_leftPart_append_or_sublist {J : Type u} (f : List Bool) (A B : List J)
    (h : f.length = (A ++ B).length) :
    (∃ i ∈ A, (leftPart f (A ++ B)).head? = some i) ∨ (leftPart f (A ++ B)).Sublist B := by
  by_cases ht : true ∈ f.take A.length
  · obtain ⟨i, hi, hi'⟩ := exists_mem_take_head?_leftPart _ f (A ++ B) h ht
    exact Or.inl ⟨i, by simpa using hi, hi'⟩
  · refine Or.inr ?_
    have htake : f.take A.length = List.replicate A.length false := List.eq_replicate_iff.2
      ⟨by simp at h ⊢; omega, fun b hb => by cases b <;> simp_all⟩
    rw [← List.take_append_drop A.length f, htake, (leftPart_rightPart_rotateShuffle _ _ _).1]
    exact leftPart_sublist _ _

/-- Coefficients that end in what is killed on the left vanish in the quotients. -/
theorem map_mkQ_mul_tmul_eq_zero {R A B : Type*} [Field R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] {X : Submodule R A} {Y : Submodule R B} {a : A}
    (ha : ∀ r, r * a ∈ X) (b : B) (d : A ⊗[R] B) :
    TensorProduct.map X.mkQ Y.mkQ (d * a ⊗ₜ b) = 0 := by
  induction d using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
  | tmul p q =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 (ha p), TensorProduct.zero_tmul]

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] {w : List I} {l : ℕ}
  {lam : Fin (l + 2) → I → ℕ} {ν ν' : Multiset I} {j : Fin (l + 1)}
  {τ : Equiv.Perm (Fin (l + 2))} [Fact (IsParameterPolynomials C Q)]

/-- **If the strands behind the pair cannot hold the box of the cup, the part at each of their
arrangements is zero.** -/
theorem eq_zero_of_op_placedBox_one_smul (hmod : HasCapModules C Q D w lam 0 ν)
    (hbox : τ 0 < τ 1) (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (l + 1)) c))
    (hτb : τ⁻¹ 0 = j.castSucc) (hτb' : τ⁻¹ 1 = j.succ)
    (hτr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (l + 1)) c) = gapSkip j c) (hj : 2 ≤ (j : ℕ))
    (hN : ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1)) = ν + capContent C w lam 0)
    (hlt : ¬capContent C w lam (0 : Fin (l + 1)) ≤ ν')
    (t : StendhalTriple ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (l + 1))) ν')
    {m : (crossedCup C Q D w lam ν τ).carrier}
    (hm : op (hN ▸ placedBox C Q w (lam ∘ ⇑τ⁻¹) t 1 :
      TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam 0)) • m = m) :
    m = 0 := by
  have hQ : IsParameterPolynomials C Q := Fact.out
  obtain ⟨μ, hν⟩ : ∃ μ : I →₀ ℕ, Finsupp.toMultiset μ = ν := ⟨_, Multiset.toFinsupp_toMultiset ν⟩
  obtain ⟨g, hg⟩ : ∃ g : I →₀ ℕ, Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)) :=
    ⟨_, Multiset.toFinsupp_toMultiset _⟩
  set μ' := Multiset.toFinsupp ν'
  set g' := Multiset.toFinsupp (capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1)))
  have hν' : Finsupp.toMultiset μ' = ν' := Multiset.toFinsupp_toMultiset ν'
  have hg' : Finsupp.toMultiset g' = capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1)) :=
    Multiset.toFinsupp_toMultiset _
  have hN' := contents_eq hν hg hg' hν' hN
  set t₀ := t.toTriple hν'
  set φ := Canon.KLR.weightCast (extParams hQ.toOther lam)
    (embedContent_add (0 : Fin (l + 1)) μ g) with hφ
  set X := (boxKilledColours hQ.toOther lam 0 g (boxSubmodule C Q D w lam hg hQ)).map
    (embedIso hQ.toOther g (redValue_boxColour 0 lam)).toLinearMap
  set Y := (restKilled hQ.toOther lam 0 μ).map
    (embedIso hQ.toOther μ (redValue_restColour 0 lam)).toLinearMap
  -- the sequences below
  have hseq : ∀ z : Triple g' 2, ∃ z' : Triple (μ + g) (l + 2),
      (orderSeq (μ + g) τ z').1 = (embedSeq (boxColour j) g' z).1 ++
        (embedSeq (restColour j) μ' t₀).1 ∧
      Canon.KLR.weightCast (extParams hQ.toOther lam) (congrArg
        (Canon.Stendhal.redContent · (l + 2)) hN') (orderIso hQ.toOther lam (μ' + g') τ
          (Canon.KLR.e _ (insertBox t₀ 0 z).toSeq)) = Canon.KLR.e _ (orderSeq (μ + g) τ z') := by
    intro z
    generalize μ + g = N at hN'
    subst hN'
    refine ⟨insertBox t₀ 0 z, ?_, orderIso_e _ _ _ _ (insertBox t₀ 0 z).toSeq⟩
    show (insertBox t₀ 0 z).toSeq.1.map (orderColour I τ) = _
    rw [toSeq_insertBox (j := (0 : Fin (l + 1))) rfl, List.map_append, embedSeq_val, embedSeq_val,
      embedSeq_val, embedSeq_val, List.map_map, List.map_map]
    exact congrArg₂ (· ++ ·) (List.map_congr_left fun c _ => orderColour_boxColour_front hτb hτb' c)
      (List.map_congr_left fun c _ => orderColour_restColour_front hτr c)
  choose z' hz' hcast using hseq
  obtain ⟨x, rfl⟩ := crossedClass_surjective (τ := τ) hν hg hQ hmod m
  have hval : (algebraValue hQ lam (toMultiset_add_capContent C w lam 0 hν hg) τ rfl
      (hN ▸ placedBox C Q w (lam ∘ ⇑τ⁻¹) t 1 :
        TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam 0))).val =
      colourValue hQ.toOther lam (μ + g)
        (∑ z, Canon.KLR.e (extParams hQ.toOther lam) (orderSeq (μ + g) τ (z' z))) := by
    rw [placedBox_one, show frontUnit hν' hg' hQ t = toBelow C Q w (lam ∘ ⇑τ⁻¹) 0 hν' hg' hQ
      (cornerValue hQ.toOther (lam ∘ ⇑τ⁻¹) _ (boxJoin 0 (lam ∘ ⇑τ⁻¹) hQ.toOther μ' g'
        (redUnit hQ.toOther _ g' ⊗ₜ Canon.KLR.e _ t₀.toSeq))) from
      congrArg (toBelow C Q w (lam ∘ ⇑τ⁻¹) 0 hν' hg' hQ)
        (cornerValue_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl t₀).symm]
    refine (val_algebraValue_cast_toBelow hQ hg' hν' hN hN' _ _).trans (congrArg _ ?_)
    rw [redUnit_mul_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl,
      boxJoin_redUnit_mul_redUnit (j := (0 : Fin (l + 1))) rfl,
      boxJoin_redUnit_eq (j := (0 : Fin (l + 1))) rfl, map_sum, map_sum]
    exact Finset.sum_congr rfl fun z _ => hcast z
  rw [← hm, op_smul_crossedClass hν hg hQ _ x _ hval.symm, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun z _ => ?_
  let s : Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
      embedContent (restColour (0 : Fin (l + 1))) μ l) :=
    ⟨(orderSeq (μ + g) τ (z' z)).1, (orderSeq (μ + g) τ (z' z)).2.trans
      (congrArg _ (embedContent_add (0 : Fin (l + 1)) μ g).symm)⟩
  have hs : φ (Canon.KLR.e _ s) = Canon.KLR.e _ (orderSeq (μ + g) τ (z' z)) := by
    rw [hφ, Canon.KLR.weightCast_e]
  set y := Canon.KLR.concatUnit (extParams hQ.toOther lam) _ _ * φ.symm x * Canon.KLR.e _ s with hy
  have h0 : crossedClass (D := D) hν hg hQ τ (φ y) =
      crossedClass (D := D) hν hg hQ τ (x * Canon.KLR.e _ (orderSeq (μ + g) τ (z' z))) := by
    rw [← crossedClass_boxJoin_redUnit_mul, ← crossedClass_boxJoin_redUnit_mul hν hg hQ (x * _),
      hy, map_mul φ, map_mul φ, AlgEquiv.apply_symm_apply, hs, boxJoin_tmul, ← mul_assoc,
      ← mul_assoc, ← map_mul φ, Canon.KLR.juxtapose_mul_concatUnit, mul_assoc]
  rw [← h0, ← crossedClass_weightCast_restTop_mul]
  refine (crossedClass_eq_zero_iff hν hg hQ hmod hbox hrest y {z' z} ?_).2 ?_
  · rw [Finset.sum_singleton, ← hs, AlgEquiv.symm_apply_apply, hy, mul_assoc (_ * φ.symm x),
      Canon.KLR.e_mul_self]
  obtain ⟨c, hc⟩ := Canon.KLR.exists_shuffle_sum (P := extParams hQ.toOther lam) s (φ.symm x)
  rw [hy, hc, Finset.mul_sum]
  refine sum_mem fun f _ => ?_
  rw [restTop, ← mul_assoc (Canon.KLR.juxtapose _ _ _ _), ← map_mul, ← mul_assoc (1 ⊗ₜ _)]
  -- the first strand of the cup is one of the pair, so black
  have hleft : ∀ r, r * Canon.KLR.e _ f.leftSeq ∈ X := by
    have hs' : s.1 = (embedSeq (boxColour j) g' z).1 ++ (embedSeq (restColour j) μ' t₀).1 := hz' z
    rcases head?_leftPart_append_or_sublist f.1 _ _ (f.length_eq.trans (congrArg _ hs')) with
      ⟨i, hi, hi'⟩ | hsub
    · rw [← Multiset.mem_coe, (embedSeq (boxColour j) g' z).2] at hi
      rw [← hs'] at hi'
      exact mul_e_mem_boxKilledColours_of_head (g' := g') hg hQ f.leftSeq i hj
        (Finsupp.mem_support_iff.1 ((Finsupp.mem_toMultiset _ _).1 hi)) hi'
    · refine absurd ?_ hlt
      rw [← hs'] at hsub
      rw [← hg, ← hν', ← filterMap_getLeft_embedContent f.leftSeq,
        ← filterMap_getLeft_embedContent (embedSeq (restColour j) μ' t₀)]
      exact Multiset.filterMap_le_filterMap _ (Multiset.coe_le.2 hsub.subperm)
  exact Submodule.subset_span ⟨_, _, map_mkQ_mul_tmul_eq_zero hleft _ _, rfl⟩

end FloerLinks.Webster.CupFirst

end
