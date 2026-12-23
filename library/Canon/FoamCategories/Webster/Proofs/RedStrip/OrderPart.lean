/-
Orders of some of the red colours in one weight of the cut quotient, read in their block.
-/
import Canon.FoamCategories.Webster.Proofs.RedKLR.CornerValue
import Canon.FoamCategories.Webster.Proofs.RedStrip.BlockPull
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidValue

/-!
# A weight of the cut quotient read in a block

Let `f` list some of the red colours and let a map cut out the weight of these colours, with black
ones, in the cut quotient. Between orders of the listed colours its strips are those of the block
of the triples of the listed labels.

## Main definitions

* `FloerLinks.Webster.RedStrip.partValue`: the diagrams read in the block.

## Main statements

* `FloerLinks.Webster.RedStrip.eq_of_partValue`: the reading is one to one between orders.
* `FloerLinks.Webster.RedStrip.partValue_algebra`: the reading of `T^lam`.
* `FloerLinks.Webster.RedStrip.exists_partStrip`: the strips.
-/

noncomputable section

universe u v

open Canon.Stendhal (finP finColour finContent mapDomain_finContent finRelabel redQuotientMap
  redUnit cornerMap sizeCornerMap)
open Canon.KLR (SizeAlgebra SizeWeight seqEquiv)
open Canon.KLR.SizeAlgebra (cornerIdem weightIdem commute_weightIdem)
open scoped Classical

attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra
attribute [local instance high] instBEqOfDecidableEq

namespace FloerLinks.Webster.RedStrip

open RedKLR RedCut

variable {I : Type u} [Fintype I] {k : Type v} [Field k] {D : Canon.CartanDatum I} {L ℓ : ℕ}
  (P : Canon.KLRParameters D k) (Lam : Fin L → I → ℕ) (f : Fin ℓ ↪ Fin L) {μ : I →₀ ℕ} {n : ℕ}
  (h : Canon.KLR.size μ + ℓ = n)

/-- The diagrams on all colours read in the block of the listed ones. -/
def partValue : SizeAlgebra (finP P Lam) n →ₙ+* CutBlock P (Lam ∘ f) μ :=
  (toBlock P (Lam ∘ f) h).comp
    (rangeMap (finP_Q_orderColours P Lam f) n).toRingHom.toNonUnitalRingHom

variable {P Lam f}

/-- The value. -/
theorem partValue_apply (r : SizeAlgebra (finP P Lam) n) :
    partValue P Lam f h r = blockMap P _ μ (redQuotientMap P _ μ (finRelabel P _ μ h
      (rangeMap (finP_Q_orderColours P Lam f) n r (finContent μ h)))) :=
  rfl

omit [Fintype I] in
/-- A permuted list of an order is the order of the permuted embedding. -/
theorem map_mem_orderLists_trans (p : Equiv.Perm (Fin ℓ)) (l : List (I ⊕ Fin ℓ)) :
    l.map (orderColours I f) ∈ orderLists (redColours I L)
        (orderList ((p⁻¹).toEmbedding.trans f)) ↔
      l ∈ orderLists (redColours I ℓ) (orderList (I := I) (p⁻¹).toEmbedding) := by
  show redPart _ _ = _ ↔ redPart _ _ = _
  have hl : redPart (redColours I L) (l.map (orderColours I f)) =
      (redPart (redColours I ℓ) l).map (orderColours I f) := by
    induction l with
    | nil => rfl
    | cons c l ih =>
      rcases c with i | m <;> simp [redPart, orderColours, redColours] at ih ⊢ <;> exact ih
  have ho : orderList (I := I) ((p⁻¹).toEmbedding.trans f) =
      (orderList (I := I) (p⁻¹).toEmbedding).map (orderColours I f) := by
    rw [orderList, orderList, List.map_map]
    rfl
  rw [hl, ho, (List.map_injective_iff.2 (orderColours I f).injective).eq_iff]

/-- The idempotent of an order goes to that of the block. -/
theorem partValue_orderIdem (p : Equiv.Perm (Fin ℓ)) :
    partValue P Lam f h (cornerIdem (finP P Lam) n
      (orderLists (redColours I L) (orderList ((p⁻¹).toEmbedding.trans f)))) =
      blockUnit P (Lam ∘ f) μ p := by
  refine Eq.trans ?_ (toBlock_orderIdem h p)
  refine congrArg (toBlock P (Lam ∘ f) h) ?_
  show rangeMap (finP_Q_orderColours P Lam f) n _ = _
  rw [rangeMap_cornerIdem]
  exact cornerIdem_congr fun l _ => map_mem_orderLists_trans p l

variable {W : SizeWeight (I ⊕ Fin L) n} (hW : rangeWeight (orderColours I f) (finContent μ h) = W)

include hW in
omit [Fintype I] in
/-- The weight goes to that of the triples. -/
theorem rangeMap_weightIdem :
    rangeMap (finP_Q_orderColours P Lam f) n (weightIdem (finP P Lam) n W) =
      weightIdem (finP P (Lam ∘ f)) n (finContent μ h) := by
  subst hW
  funext V
  refine (weightEquiv (finP_Q_orderColours P Lam f) V).injective ?_
  rw [weightEquiv_rangeMap, Canon.KLR.SizeAlgebra.weightIdem_apply,
    Canon.KLR.SizeAlgebra.weightIdem_apply]
  by_cases hV : V = finContent μ h
  · rw [if_pos hV, if_pos (congrArg (rangeWeight _) hV), map_one]
  · rw [if_neg hV, if_neg fun e => hV (rangeWeight_injective e), map_zero]

/-- The unit of the block in the cut quotient is the weight of the triples. -/
theorem cutValue_one :
    cutValue P (Lam ∘ f) h 1 = cutMap (finP P (Lam ∘ f)) (redColours I ℓ) n
      (weightIdem (finP P (Lam ∘ f)) n (finContent μ h)) := by
  rw [← map_one (redQuotientMap P (Lam ∘ f) μ), cutValue_mk, map_one]
  refine congrArg _ (funext fun V => ?_)
  rw [Canon.KLR.SizeAlgebra.weightIdem_apply]
  rcases eq_or_ne V (finContent μ h) with rfl | hne <;> simp [*]

variable {S : Type (max u v)} [Ring S] {π : SizeAlgebra (finP P Lam) n →ₙ+* S}
  (hπ : ∀ r, π r = 0 ↔
    cutMap (finP P Lam) (redColours I L) n (weightIdem (finP P Lam) n W * r) = 0)

include hπ hW in
/-- What the map kills is killed in the block. -/
theorem partValue_eq_of_eq {r r' : SizeAlgebra (finP P Lam) n} (hr : π r = π r') :
    partValue P Lam f h r = partValue P Lam f h r' := by
  rw [← sub_eq_zero, ← map_sub] at hr ⊢
  rw [hπ, cutMap_eq_zero] at hr
  have h0 : cutMap (finP P (Lam ∘ f)) (redColours I ℓ) n
      (rangeMap (finP_Q_orderColours P Lam f) n (weightIdem (finP P Lam) n W * (r - r'))) = 0 :=
    cutMap_eq_zero.2 (preimage_redColours (I := I) (f := f) ▸
      rangeMap_mem_cutIdeal (finP_Q_orderColours P Lam f) hr)
  rw [map_mul, rangeMap_weightIdem h hW, map_mul, ← cutValue_one] at h0
  have h1 := congrArg (cutProj P (Lam ∘ f) h) h0
  rwa [map_mul, cutProj_cutValue, map_one, one_mul, map_zero] at h1

include hπ hW in
/-- Between orders of the listed colours the reading is one to one. -/
theorem eq_of_partValue {g : Fin ℓ ↪ Fin L} (hg : ∀ m, g m ∈ Set.range f)
    {r r' : SizeAlgebra (finP P Lam) n}
    (hl : π (cornerIdem (finP P Lam) n (orderLists (redColours I L) (orderList g))) * π r = π r)
    (hl' : π (cornerIdem (finP P Lam) n (orderLists (redColours I L) (orderList g))) * π r' = π r')
    (hv : partValue P Lam f h r = partValue P Lam f h r') : π r = π r' := by
  set e := cornerIdem (finP P Lam) n (orderLists (redColours I L) (orderList (I := I) g)) with he
  set d := e * (r - r')
  have hd : π d = π r - π r' := by
    rw [map_mul, map_sub, mul_sub, hl, hl']
  rw [← sub_eq_zero, ← hd, hπ, cutMap_eq_zero]
  refine mem_cutIdeal_of_rangeMap (finP_Q_orderColours P Lam f)
    (O := orderLists (redColours I L) (orderList (I := I) g)) (fun l hl c hc => ?_) ?_ ?_
  · obtain ⟨c', rfl⟩ := mem_range_of_mem_orderLists hl hc
    rcases c' with i | m
    · exact ⟨Sum.inl i, rfl⟩
    · obtain ⟨m', hm'⟩ := hg m
      exact ⟨Sum.inr m', congrArg Sum.inr hm'⟩
  · rw [← mul_assoc, ← he, ← (commute_weightIdem W e).eq, mul_assoc, ← mul_assoc e e,
      show e * e = e from Canon.KLR.SizeAlgebra.cornerIdem_mul_self]
  · rw [preimage_redColours, ← cutMap_eq_zero, map_mul, rangeMap_weightIdem h hW, map_mul,
      ← cutValue_one, ← blockValue_cutProj]
    have h0 : partValue P Lam f h d = 0 := by
      rw [map_mul, map_sub, hv, sub_self, mul_zero]
    exact (congrArg (blockValue P (Lam ∘ f) h) h0).trans (map_zero _)

omit [Fintype I] in
/-- A permutation of the listed colours keeps their content. -/
theorem toMultiset_map_finContent (p : Equiv.Perm (Fin ℓ)) :
    (Finsupp.toMultiset (finContent μ h).1).map (Sum.map id ⇑p) =
      Finsupp.toMultiset (finContent μ h).1 := by
  rw [Finsupp.toMultiset_map]
  refine congrArg _ ?_
  simp only [finContent, Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp]
  refine congrArg₂ (· + ·) rfl ?_
  exact Equiv.sum_comp p fun m => Finsupp.single (Sum.inr m : I ⊕ Fin ℓ) 1

/-- The reading along a permuted embedding, read in the order of the labels. -/
theorem orderIso_rangeMap (p : Equiv.Perm (Fin ℓ)) (r : SizeAlgebra (finP P Lam) n) :
    orderIso P (Lam ∘ f) μ p (finRelabel P _ μ h
        (rangeMap (finP_Q_orderColours P Lam ((p⁻¹).toEmbedding.trans f)) n r (finContent μ h))) =
      finRelabel P _ μ h (rangeMap (finP_Q_orderColours P Lam f) n r (finContent μ h)) := by
  induction r using SizeAlgebra.induction with
  | algebraMap c =>
    simp only [AlgHom.commutes, Pi.algebraMap_apply]
    exact ((congrArg _ (AlgEquiv.commutes _ c)).trans ((orderIso P (Lam ∘ f) μ p).commutes c)).trans
      (AlgEquiv.commutes _ c).symm
  | E l =>
    rw [rangeMap_E, rangeMap_E, cornerIdem, cornerIdem]
    refine ((congrArg _ (map_sum _ _ _)).trans (map_sum _ _ _)).trans
      (Eq.trans ?_ (map_sum _ _ _).symm)
    let σ : Canon.KLR.Seq (finContent μ h).1 ≃ Canon.KLR.Seq (finContent μ h).1 :=
      { toFun := fun s => ⟨s.1.map (Sum.map id ⇑p⁻¹), by
          rw [← Multiset.map_coe, s.2, toMultiset_map_finContent h]⟩
        invFun := fun s => ⟨s.1.map (Sum.map id ⇑p), by
          rw [← Multiset.map_coe, s.2, toMultiset_map_finContent h]⟩
        left_inv := fun s => Canon.KLR.Seq.ext (by
          show List.map _ (List.map _ s.1) = s.1
          rw [List.map_map, Sum.map_comp_map]
          simp)
        right_inv := fun s => Canon.KLR.Seq.ext (by
          show List.map _ (List.map _ s.1) = s.1
          rw [List.map_map, Sum.map_comp_map]
          simp) }
    conv_rhs => rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs : (σ s).1.map (orderColours I f) =
        s.1.map (orderColours I ((p⁻¹).toEmbedding.trans f)) := by
      show (s.1.map _).map _ = _
      rw [List.map_map]
      exact List.map_congr_left fun c _ => by rcases c with c | c <;> rfl
    simp only [Set.mem_ofPred_eq, hs]
    split_ifs
    · refine ((congrArg _ (Canon.KLR.relabel_e _ _ _ s)).trans (orderIso_e P _ μ p _)).trans
        ((congrArg _ (Canon.KLR.Seq.ext ?_)).trans (Canon.KLR.relabel_e _ _ _ (σ s)).symm)
      show (seqEquiv (finColour I ℓ) (mapDomain_finContent μ h) s).1.map _ = _
      rw [Canon.KLR.seqEquiv_val, Canon.KLR.seqEquiv_val, List.map_map]
      show _ = (s.1.map _).map _
      rw [List.map_map]
      refine List.map_congr_left fun c _ => ?_
      rcases c with c | c
      · rfl
      · exact congrArg Sum.inr (labelPerm_val p c)
    · exact ((congrArg _ (map_zero _)).trans (map_zero _)).trans (map_zero _).symm
  | X a ha =>
    rw [rangeMap_X, rangeMap_X]
    exact ((congrArg _ (Canon.KLR.relabel_x _ _ _ a)).trans (orderIso_x P _ μ p a)).trans
      (Canon.KLR.relabel_x _ _ _ a).symm
  | T a ha =>
    rw [rangeMap_T, rangeMap_T]
    exact ((congrArg _ (Canon.KLR.relabel_tau _ _ _ a)).trans (orderIso_tau P _ μ p a)).trans
      (Canon.KLR.relabel_tau _ _ _ a).symm
  | add a b ha hb =>
    rw [map_add, map_add]
    exact ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)).trans
      ((congrArg₂ (· + ·) ha hb).trans (map_add _ _ _).symm)
  | mul a b ha hb =>
    rw [map_mul, map_mul]
    exact ((congrArg _ (map_mul _ _ _)).trans (map_mul _ _ _)).trans
      ((congrArg₂ (· * ·) ha hb).trans (map_mul _ _ _).symm)

variable {C : QuantumGroup.CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  (hQ : KLR.IsParameterPolynomials C Q) {ν : Multiset I} (hν : Finsupp.toMultiset μ = ν)

/-- **The reading of `T^lam`.** -/
theorem partValue_algebra (Lam : Fin L → I → ℕ) (p : Equiv.Perm (Fin ℓ)) {f' : Fin ℓ ↪ Fin L}
    (hf' : f' = (p⁻¹).toEmbedding.trans f) (hlam : Lam ∘ f' = (Lam ∘ f) ∘ ⇑p⁻¹)
    (r : SizeAlgebra (finP hQ.toOther Lam) n) :
    (algebraValue hQ (Lam ∘ f) hν p hlam ((KLR.TensorProductAlgebra.otherEquiv hQ _ hν).symm
      (sizeCornerMap hQ.toOther (Lam ∘ f') μ n
        (rangeMap (finP_Q_orderColours hQ.toOther Lam f') n r)))).val =
      blockUnit hQ.toOther (Lam ∘ f) μ p * partValue hQ.toOther Lam f h r *
        blockUnit hQ.toOther (Lam ∘ f) μ p := by
  subst hf'
  show (blockCornerEquiv hQ.toOther (Lam ∘ f) μ p (KLR.TensorProductAlgebra.otherEquiv hQ _ hν
    ((KLR.TensorProductAlgebra.otherEquiv hQ _ hν).symm _))).val = _
  refine (congrArg (fun z => (blockCornerEquiv hQ.toOther (Lam ∘ f) μ p z).val)
    (AlgEquiv.apply_symm_apply (KLR.TensorProductAlgebra.otherEquiv hQ _ hν) _)).trans ?_
  refine (congrArg (fun z => (blockCornerEquiv hQ.toOther (Lam ∘ f) μ p z).val)
    ((Canon.Stendhal.sizeCornerMap_apply h _).trans (ofStendhal_cornerValue _).symm)).trans ?_
  refine (val_blockCornerEquiv p _).trans ?_
  rw [orderEmbedding_apply]
  have hc : ∀ r', (Canon.Stendhal.redEmbedding hQ.toOther ((Lam ∘ f) ∘ ⇑p⁻¹) μ
      (cornerValue hQ.toOther _ μ r')).val = redQuotientMap hQ.toOther _ μ
        (redUnit hQ.toOther _ μ * r' * redUnit hQ.toOther _ μ) := fun r' =>
    (congrArg IsIdempotentElem.Corner.val
      ((Canon.Stendhal.redEquiv hQ.toOther ((Lam ∘ f) ∘ ⇑p⁻¹) μ).apply_symm_apply _)).trans
      (Canon.Stendhal.val_cornerProj r')
  have key : ∀ x, blockMap hQ.toOther (Lam ∘ f) μ (orderQuotientIso hQ.toOther (Lam ∘ f) μ p
      (redQuotientMap hQ.toOther _ μ (redUnit hQ.toOther _ μ * x * redUnit hQ.toOther _ μ))) =
      blockUnit hQ.toOther (Lam ∘ f) μ p * blockMap _ _ μ (redQuotientMap _ _ μ
        (orderIso hQ.toOther (Lam ∘ f) μ p x)) * blockUnit hQ.toOther (Lam ∘ f) μ p := fun x => by
    simp only [map_mul]
    rw [← orderUnit_eq, orderQuotientIso_mk]
    rfl
  refine ((congrArg (fun z => blockMap hQ.toOther (Lam ∘ f) μ
    (orderQuotientIso hQ.toOther (Lam ∘ f) μ p z)) (hc _)).trans (key _)).trans ?_
  exact congrArg (fun z => blockUnit hQ.toOther (Lam ∘ f) μ p *
    blockMap hQ.toOther (Lam ∘ f) μ (redQuotientMap hQ.toOther (Lam ∘ f) μ z) *
    blockUnit hQ.toOther (Lam ∘ f) μ p) (orderIso_rangeMap h p r)

variable (hs : Function.Surjective π)

include hW hπ hs in
/-- **The strips of the map between orders of the listed colours are those of the block.** -/
theorem exists_partStrip (p p' : Equiv.Perm (Fin ℓ)) {g g' : Fin ℓ ↪ Fin L}
    (hg : g = (p⁻¹).toEmbedding.trans f) (hg' : g' = (p'⁻¹).toEmbedding.trans f) :
    ∃ Γ : Strip (NonUnitalRingHom.id S)
        ((isIdempotentElem_cornerIdem (P := finP P Lam) (n := n)
          (orderLists (redColours I L) (orderList g))).map π)
        (NonUnitalRingHom.id S)
        ((isIdempotentElem_cornerIdem (P := finP P Lam) (n := n)
          (orderLists (redColours I L) (orderList g'))).map π) ≃+
      Strip (NonUnitalRingHom.id (CutBlock P (Lam ∘ f) μ))
        (isIdempotentElem_blockUnit (P := P) (lam := Lam ∘ f) (μ := μ) p)
        (NonUnitalRingHom.id (CutBlock P (Lam ∘ f) μ))
        (isIdempotentElem_blockUnit (P := P) (lam := Lam ∘ f) (μ := μ) p'),
      ∀ z r, z.val = π r → (Γ z).val = partValue P Lam f h r := by
  set e := cornerIdem (finP P Lam) n (orderLists (redColours I L) (orderList (I := I) g))
  set e' := cornerIdem (finP P Lam) n (orderLists (redColours I L) (orderList (I := I) g'))
  have he : partValue P Lam f h e = blockUnit P (Lam ∘ f) μ p := by
    subst hg; exact partValue_orderIdem h p
  have he' : partValue P Lam f h e' = blockUnit P (Lam ∘ f) μ p' := by
    subst hg'; exact partValue_orderIdem h p'
  have hmk : ∀ z : Strip (NonUnitalRingHom.id S)
      ((isIdempotentElem_cornerIdem (P := finP P Lam) (n := n) _).map π)
      (NonUnitalRingHom.id S)
      ((isIdempotentElem_cornerIdem (P := finP P Lam) (n := n) _).map π),
      ∃ r, z.val = π r ∧ e * r = r ∧ r * e' = r := fun z => by
    obtain ⟨r, hr⟩ := hs z.val
    refine ⟨e * r * e', ?_, by simp only [← mul_assoc, Canon.KLR.SizeAlgebra.cornerIdem_mul_self,
      e], by simp only [mul_assoc, Canon.KLR.SizeAlgebra.cornerIdem_mul_self, e']⟩
    rw [map_mul, map_mul, hr]
    exact ((congrArg (· * π e') z.left_val).trans z.val_right).symm
  have hval : ∀ z r, z.val = π r → partValue P Lam f h (hmk z).choose = partValue P Lam f h r :=
    fun z r hr => partValue_eq_of_eq h hW hπ ((hmk z).choose_spec.1.symm.trans hr)
  let F : _ → Strip (NonUnitalRingHom.id (CutBlock P (Lam ∘ f) μ))
      (isIdempotentElem_blockUnit (P := P) (lam := Lam ∘ f) (μ := μ) p)
      (NonUnitalRingHom.id (CutBlock P (Lam ∘ f) μ))
      (isIdempotentElem_blockUnit (P := P) (lam := Lam ∘ f) (μ := μ) p') :=
    fun z => Strip.mk (partValue P Lam f h (hmk z).choose)
    (show blockUnit P (Lam ∘ f) μ p * _ = _ by
      rw [← he, ← map_mul, (hmk z).choose_spec.2.1])
    (show _ * blockUnit P (Lam ∘ f) μ p' = _ by
      rw [← he', ← map_mul, (hmk z).choose_spec.2.2])
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' F fun z z' => Strip.ext ?_) ⟨fun z z' hzz => ?_,
    fun y => ?_⟩, fun z r hr => hval z r hr⟩
  · show _ = partValue P Lam f h (hmk z).choose + partValue P Lam f h (hmk z').choose
    rw [← map_add]
    exact hval _ _ (by rw [map_add, ← (hmk z).choose_spec.1, ← (hmk z').choose_spec.1]; rfl)
  · refine Strip.ext ?_
    rw [(hmk z).choose_spec.1, (hmk z').choose_spec.1]
    refine eq_of_partValue h hW hπ (g := g) (fun m => ?_) ?_ ?_ (congrArg Strip.val hzz)
    · exact ⟨_, (DFunLike.congr_fun hg m).symm⟩
    · rw [← map_mul, (hmk z).choose_spec.2.1]
    · rw [← map_mul, (hmk z').choose_spec.2.1]
  · obtain ⟨u, hu⟩ := blockMap_surjective y.val
    obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ u
    obtain ⟨r, hr⟩ := rangeMap_surjective (finP_Q_orderColours P Lam f) (n := n)
      (Pi.single (finContent μ h) ((finRelabel P _ μ h).symm r₀))
    refine ⟨Strip.mk (π (e * r * e'))
      (show π e * π (e * r * e') = _ by
        rw [← map_mul]; simp only [← mul_assoc, Canon.KLR.SizeAlgebra.cornerIdem_mul_self, e])
      (show π (e * r * e') * π e' = _ by
        rw [← map_mul]; simp only [mul_assoc, Canon.KLR.SizeAlgebra.cornerIdem_mul_self, e']),
      Strip.ext ?_⟩
    show partValue P Lam f h _ = y.val
    rw [hval _ (e * r * e') rfl, map_mul, map_mul, he, he',
      show partValue P Lam f h r = y.val by
        rw [partValue_apply, hr, Pi.single_eq_same, AlgEquiv.apply_symm_apply]
        exact hu]
    exact (congrArg (· * _) y.left_val).trans y.val_right

end FloerLinks.Webster.RedStrip

end
