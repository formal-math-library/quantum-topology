/-
The box in front of all arrangements, read in the block of the row.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxBelow
import Canon.FoamCategories.Webster.Proofs.CupFirst.PairBlock
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidValue

/-!
# The box in front in the block of the row

For labels read in an order that keeps the two ends of a box at the first place among themselves
and the other red strands in their places, the change of order carries the box juxtaposed with
the other strands to the box in its own order juxtaposed with them. So the box in front of all
arrangements has, in the block of the row, the value of the box in the block of the box.

## Main statements

* `FloerLinks.Webster.CupFirst.orderIso_boxJoin`: juxtaposition commutes with the change of
  order.
* `FloerLinks.Webster.CupFirst.algebraValue_boxBelow`: the value of the box in front.
-/

noncomputable section

universe u v

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.CupFirst

open Canon.Stendhal (Triple RedAlgebra redUnit redContent redQuotientMap redEmbedding
  isIdempotentElem_redUnit)
open FloerLinks.Webster.Stendhal (boxLabels)
open FoamCat.Webster KLR KLR.CupCap KLR.StendhalTriple QuantumGroup RedKLR
open RedStrip (colourValue algebraValue)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k]

section Juxtaposed

variable {D : Canon.CartanDatum I} {P : Canon.KLRParameters D k} {l : ℕ}
  {Lam : Fin (l + 2) → I → ℕ} {μ g : I →₀ ℕ} {π : Equiv.Perm (Fin (l + 2))}
  {π₂ : Equiv.Perm (Fin 2)}

/-- The colours of the box follow its change of order. -/
theorem orderColour_boxColour
    (hπ : ∀ c : Fin 2, π (Fin.castLE (Nat.le_add_left 2 l) c) =
      Fin.castLE (Nat.le_add_left 2 l) (π₂ c)) (c : I ⊕ ℕ) :
    orderColour I π (strandColour I (boxColour (0 : Fin (l + 1))) c) =
      strandColour I (boxColour (0 : Fin (l + 1))) (orderColour I π₂ c) := by
  rcases c with c | c
  · rfl
  show (Sum.inr (labelPerm π (boxColour (0 : Fin (l + 1)) c)) : I ⊕ ℕ) =
    Sum.inr (boxColour (0 : Fin (l + 1)) (labelPerm π₂ c))
  refine congrArg Sum.inr ?_
  have hb : ∀ d : ℕ, d < 2 → boxColour (0 : Fin (l + 1)) d = d := fun d hd =>
    (if_pos hd).trans (Nat.zero_add d)
  rcases lt_or_ge c 2 with hc | hc
  · rw [hb c hc, show labelPerm π₂ c = (π₂⁻¹ ⟨c, hc⟩ : ℕ) from labelPerm_val π₂ ⟨c, hc⟩,
      hb _ (π₂⁻¹ ⟨c, hc⟩).isLt]
    refine (labelPerm_val π ⟨c, by omega⟩).trans ?_
    have hi : π⁻¹ (Fin.castLE (Nat.le_add_left 2 l) ⟨c, hc⟩) =
        Fin.castLE (Nat.le_add_left 2 l) (π₂⁻¹ ⟨c, hc⟩) :=
      Equiv.Perm.inv_eq_iff_eq.2 (by rw [hπ, Equiv.Perm.coe_inv, Equiv.apply_symm_apply])
    exact congrArg Fin.val hi
  · rw [labelPerm_of_le π₂ hc,
      show boxColour (0 : Fin (l + 1)) c = l + 2 + c from if_neg (by omega),
      labelPerm_of_le π (by omega)]

/-- The colours of the other strands stay. -/
theorem orderColour_restColour (hrest : ∀ m : Fin (l + 2), 2 ≤ (m : ℕ) → π m = m) (c : I ⊕ ℕ) :
    orderColour I π (strandColour I (restColour (0 : Fin (l + 1))) c) =
      strandColour I (restColour (0 : Fin (l + 1))) c := by
  rcases c with c | c
  · rfl
  show (Sum.inr (labelPerm π (restColour (0 : Fin (l + 1)) c)) : I ⊕ ℕ) =
    Sum.inr (restColour (0 : Fin (l + 1)) c)
  refine congrArg Sum.inr ?_
  have hc' : restColour (0 : Fin (l + 1)) c = c + 2 := by
    show (if c < ((0 : Fin (l + 1)) : ℕ) then c else c + 2) = c + 2
    simp
  rw [hc']
  rcases lt_or_ge (c + 2) (l + 2) with hc | hc
  · refine (labelPerm_val π ⟨c + 2, hc⟩).trans ?_
    exact congrArg Fin.val (Equiv.Perm.inv_eq_iff_eq.2 (hrest ⟨c + 2, hc⟩ (by simp)).symm)
  · exact labelPerm_of_le π hc

variable (hπ : ∀ c : Fin 2, π (Fin.castLE (Nat.le_add_left 2 l) c) =
    Fin.castLE (Nat.le_add_left 2 l) (π₂ c))
  (hrest : ∀ m : Fin (l + 2), 2 ≤ (m : ℕ) → π m = m)
  (O : RedAlgebra P (boxLabels (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1))) g ≃ₐ[k]
    RedAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g)
  (he : ∀ s, O (Canon.KLR.e _ s) =
    Canon.KLR.e _ (Canon.KLR.seqMap (orderColour I π₂) (mapDomain_redContent g π₂) s))
  (hx : ∀ a, O (Canon.KLR.x _ _ a) = Canon.KLR.x _ _ a)
  (ht : ∀ a, O (Canon.KLR.tau _ _ a) = Canon.KLR.tau _ _ a)

include hπ hrest he in
/-- The change of order on two idempotents side by side. -/
theorem orderIso_boxJoin_e (s : Canon.KLR.Seq (redContent g 2)) (t : Triple μ l) :
    orderIso P Lam (μ + g) π (boxJoin 0 (Lam ∘ ⇑π⁻¹) P μ g
        (Canon.KLR.e _ s ⊗ₜ Canon.KLR.e _ t.toSeq)) =
      boxJoin 0 Lam P μ g (O (Canon.KLR.e _ s) ⊗ₜ Canon.KLR.e _ t.toSeq) := by
  rw [he, boxJoin_tmul, boxJoin_tmul, embedIso_e, embedIso_e, embedIso_e, embedIso_e,
    Canon.KLR.juxtapose_e, Canon.KLR.juxtapose_e, Canon.KLR.weightCast_e,
    Canon.KLR.weightCast_e, orderIso_e]
  refine congrArg _ (Canon.KLR.Seq.ext ?_)
  show (s.1.map _ ++ t.toSeq.1.map _).map _ = (s.1.map _).map _ ++ _
  rw [List.map_append, List.map_map, List.map_map, List.map_map]
  exact congrArg₂ (· ++ ·) (List.map_congr_left fun c _ => orderColour_boxColour hπ c)
    (List.map_congr_left fun c _ => orderColour_restColour hrest c)

include hπ hrest he hx ht in
/-- The change of order on the box beside one arrangement. -/
theorem orderIso_boxJoin_idem (t : Triple μ l)
    (z : RedAlgebra P (boxLabels (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1))) g) :
    orderIso P Lam (μ + g) π (boxJoin 0 (Lam ∘ ⇑π⁻¹) P μ g (z ⊗ₜ Canon.KLR.e _ t.toSeq)) =
      boxJoin 0 Lam P μ g (O z ⊗ₜ Canon.KLR.e _ t.toSeq) := by
  have h1 : orderIso P Lam (μ + g) π
        (boxJoin 0 (Lam ∘ ⇑π⁻¹) P μ g (1 ⊗ₜ Canon.KLR.e _ t.toSeq)) =
      boxJoin 0 Lam P μ g (O 1 ⊗ₜ Canon.KLR.e _ t.toSeq) := by
    rw [← Canon.KLR.sum_e (Canon.Stendhal.extParams P (boxLabels (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1)))),
      TensorProduct.sum_tmul, map_sum, map_sum, map_sum, TensorProduct.sum_tmul, map_sum]
    exact Finset.sum_congr rfl fun s _ => orderIso_boxJoin_e hπ hrest O he s t
  have hsize : Canon.KLR.size (redContent g 2) =
      Canon.KLR.size (embedContent (boxColour (0 : Fin (l + 1))) g 2) :=
    Canon.KLR.size_eq_of_mapDomain_eq (strandColour I (boxColour (0 : Fin (l + 1)))) rfl
  induction z using Canon.KLR.induction with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul O,
      ← TensorProduct.smul_tmul', map_smul, h1]
  | e s => exact orderIso_boxJoin_e hπ hrest O he s t
  | x p =>
    rcases lt_or_ge p (Canon.KLR.size (redContent g 2)) with hp | hp
    · rw [← mul_one (Canon.KLR.x _ _ p), map_mul O, hx, boxJoin_x_mul (hp.trans_eq hsize),
        boxJoin_x_mul (hp.trans_eq hsize), map_mul, orderIso_x, h1]
    · simp only [Canon.KLR.x_out _ hp, map_zero, TensorProduct.zero_tmul]
  | tau p =>
    rcases lt_or_ge (p + 1) (Canon.KLR.size (redContent g 2)) with hp | hp
    · rw [← mul_one (Canon.KLR.tau _ _ p), map_mul O, ht, boxJoin_tau_mul (hp.trans_eq hsize),
        boxJoin_tau_mul (hp.trans_eq hsize), map_mul, orderIso_tau, h1]
    · simp only [Canon.KLR.tau_out _ hp, map_zero, TensorProduct.zero_tmul]
  | add a b ha hb =>
    rw [TensorProduct.add_tmul, map_add, map_add, ha, hb, map_add O, TensorProduct.add_tmul,
      map_add]
  | mul a b ha hb =>
    rw [← Canon.KLR.e_mul_self _ t.toSeq, boxJoin_mul_tmul, map_mul, ha, hb, ← boxJoin_mul_tmul,
      map_mul O, Canon.KLR.e_mul_self]

include hπ hrest he hx ht in
/-- **Juxtaposition commutes with the change of order.** -/
theorem orderIso_boxJoin (z : RedAlgebra P (boxLabels (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1))) g) :
    orderIso P Lam (μ + g) π (boxJoin 0 (Lam ∘ ⇑π⁻¹) P μ g
        (z ⊗ₜ redUnit P ((Lam ∘ ⇑π⁻¹) ∘ gapSkip (0 : Fin (l + 1))) μ)) =
      boxJoin 0 Lam P μ g (O z ⊗ₜ redUnit P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ) := by
  rw [redUnit, redUnit, TensorProduct.tmul_sum, TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun t _ => orderIso_boxJoin_idem hπ hrest O he hx ht t z

end Juxtaposed

section Values

variable {C : CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  (hQ : IsParameterPolynomials C Q)

/-- The value in an order of a diagram of coloured strands. -/
theorem val_algebraValue_cornerValue {n : ℕ} (lam : Fin n → I → ℕ) {ν : Multiset I} {μ : I →₀ ℕ}
    (hν : Finsupp.toMultiset μ = ν) (π : Equiv.Perm (Fin n))
    {r : StendhalAlgebra Q (lam ∘ ⇑π⁻¹) ν} {x : RedAlgebra hQ.toOther (lam ∘ ⇑π⁻¹) μ}
    (hx : cornerValue hQ.toOther (lam ∘ ⇑π⁻¹) μ x = StendhalAlgebra.toOther hQ _ hν r) :
    (algebraValue hQ lam hν π rfl (TensorProductAlgebra.mk Q _ r)).val =
      colourValue hQ.toOther lam μ (orderIso hQ.toOther lam μ π
        (redUnit hQ.toOther (lam ∘ ⇑π⁻¹) μ * x * redUnit hQ.toOther (lam ∘ ⇑π⁻¹) μ)) := by
  rw [RedStrip.val_algebraValue_mk, orderEmbedding_apply, ← hx,
    show (redEmbedding hQ.toOther (lam ∘ ⇑π⁻¹) μ (cornerValue hQ.toOther (lam ∘ ⇑π⁻¹) μ x)) =
      Canon.Stendhal.cornerProj hQ.toOther (lam ∘ ⇑π⁻¹) μ x from
      (Canon.Stendhal.redEquiv hQ.toOther (lam ∘ ⇑π⁻¹) μ).apply_symm_apply _,
    Canon.Stendhal.val_cornerProj, orderQuotientIso_mk]
  rfl

/-- The value in an order, read off coloured strands. -/
theorem exists_orderEquiv_algebraValue {n : ℕ} (lam : Fin n → I → ℕ) {lam' : Fin n → I → ℕ}
    {ν : Multiset I} {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν) (π : Equiv.Perm (Fin n))
    (h : lam' = lam ∘ ⇑π⁻¹) :
    ∃ O : RedAlgebra hQ.toOther lam' μ ≃ₐ[k] RedAlgebra hQ.toOther lam μ,
      (∀ s, O (Canon.KLR.e _ s) =
        Canon.KLR.e _ (Canon.KLR.seqMap (orderColour I π) (mapDomain_redContent μ π) s)) ∧
      (∀ a, O (Canon.KLR.x _ _ a) = Canon.KLR.x _ _ a) ∧
      (∀ a, O (Canon.KLR.tau _ _ a) = Canon.KLR.tau _ _ a) ∧
      ∀ (r : StendhalAlgebra Q lam' ν) (x : RedAlgebra hQ.toOther lam' μ),
        cornerValue hQ.toOther lam' μ x = StendhalAlgebra.toOther hQ lam' hν r →
        (algebraValue hQ lam hν π h (TensorProductAlgebra.mk Q lam' r)).val =
          colourValue hQ.toOther lam μ
            (O (redUnit hQ.toOther lam' μ * x * redUnit hQ.toOther lam' μ)) := by
  subst h
  refine ⟨orderIso hQ.toOther lam μ π, orderIso_e _ _ _ _, orderIso_x _ _ _ _,
    orderIso_tau _ _ _ _, fun r x hx => val_algebraValue_cornerValue hQ lam hν π hx⟩

end Values

variable [Fintype I] {C : CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)] {w : List I} {l : ℕ}

omit [Fintype I] in
/-- **The box in front of all arrangements has the value of the box in the block of the row.** -/
theorem algebraValue_boxBelow (hQ : IsParameterPolynomials C Q)
    (Lam : Fin (l + 2) → I → ℕ) {Lam' : Fin (l + 2) → I → ℕ} {μ g : I →₀ ℕ} {ν : Multiset I}
    {π : Equiv.Perm (Fin (l + 2))} {π₂ : Equiv.Perm (Fin 2)}
    (hπ : ∀ c : Fin 2, π (Fin.castLE (Nat.le_add_left 2 l) c) =
      Fin.castLE (Nat.le_add_left 2 l) (π₂ c))
    (hrest : ∀ m : Fin (l + 2), 2 ≤ (m : ℕ) → π m = m)
    (h : Lam' = Lam ∘ ⇑π⁻¹)
    (h₂ : capPair Lam' (0 : Fin (l + 1)) = boxLabels Lam 0 ∘ ⇑π₂⁻¹)
    (hν : Finsupp.toMultiset μ = ν)
    (hg : Finsupp.toMultiset g = capContent C w Lam' (0 : Fin (l + 1)))
    (hμg : Finsupp.toMultiset (μ + g) = ν + capContent C w Lam' (0 : Fin (l + 1)))
    (a : Block C Q w (Lam' (0 : Fin (l + 1)).castSucc) (Lam' (0 : Fin (l + 1)).succ)) :
    (algebraValue hQ Lam hμg π h (boxBelow C Q w Lam' ν a)).val =
      pairBlock hQ.toOther Lam μ g (algebraValue hQ (boxLabels Lam 0) hg π₂ h₂ a).val := by
  subst h
  obtain rfl : μ = Multiset.toFinsupp ν := by rw [← hν, Finsupp.toMultiset_toFinsupp]
  obtain rfl : g = Multiset.toFinsupp (capContent C w (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1))) := by
    rw [← hg, Finsupp.toMultiset_toFinsupp]
  obtain ⟨r, rfl⟩ :=
    TensorProductAlgebra.mk_surjective Q (capPair (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1))) a
  obtain ⟨x, hx⟩ := cornerValue_surjective (StendhalAlgebra.toOther hQ
    (capPair (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1))) hg r)
  set z := redUnit hQ.toOther (boxLabels (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1))) _ * x *
    redUnit hQ.toOther (boxLabels (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1))) _ with hz
  set u' := redUnit hQ.toOther ((Lam ∘ ⇑π⁻¹) ∘ gapSkip (0 : Fin (l + 1))) (Multiset.toFinsupp ν)
    with hu'
  -- the box in front of all arrangements is a juxtaposition
  set X := boxJoin 0 (Lam ∘ ⇑π⁻¹) hQ.toOther (Multiset.toFinsupp ν) _ (z ⊗ₜ u') with hX
  have hsum : boxBelow C Q w (Lam ∘ ⇑π⁻¹) ν (TensorProductAlgebra.mk Q _ r) =
      toBelow C Q w (Lam ∘ ⇑π⁻¹) 0 hν hg hQ (cornerValue hQ.toOther (Lam ∘ ⇑π⁻¹) _ X) := by
    rw [boxBelow_apply, hX, hu', redUnit, TensorProduct.tmul_sum, map_sum, map_sum, map_sum,
      ← (tripleEquiv (lam := (Lam ∘ ⇑π⁻¹) ∘ gapSkip (0 : Fin (l + 1))) hν).sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [placedBox_toOther, hz]
    refine congrArg (toBelow C Q w (Lam ∘ ⇑π⁻¹) 0 hν hg hQ) ?_
    rw [cornerValue_boxJoin (j := (0 : Fin (l + 1))) rfl, hx]
    rfl
  obtain ⟨O, he, hx', ht, hval⟩ := exists_orderEquiv_algebraValue hQ (boxLabels Lam 0) hg π₂ h₂
  rw [hval r x hx, pairBlock_colourValue, hsum, toBelow_apply]
  have key := val_algebraValue_cornerValue hQ Lam hμg π (x := X)
    (r := StendhalAlgebra.ofOther hQ (Lam ∘ ⇑π⁻¹) hμg (cornerValue hQ.toOther (Lam ∘ ⇑π⁻¹) _ X))
    (DFunLike.congr_fun (StendhalAlgebra.toOther_comp_ofOther hQ hμg) _).symm
  rw [key, boxRowHom_apply,
    ← orderIso_boxJoin hπ hrest O he hx' ht z]
  have hXX : redUnit hQ.toOther (Lam ∘ ⇑π⁻¹) _ * X * redUnit hQ.toOther (Lam ∘ ⇑π⁻¹) _ = X := by
    have hu := isIdempotentElem_redUnit hQ.toOther (boxLabels (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1)))
      (Multiset.toFinsupp (capContent C w (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1))))
    have hu₂ := isIdempotentElem_redUnit hQ.toOther ((Lam ∘ ⇑π⁻¹) ∘ gapSkip (0 : Fin (l + 1)))
      (Multiset.toFinsupp ν)
    obtain ⟨hl, hr⟩ := redUnit_boxJoin_redUnit (P := hQ.toOther) (Lam := Lam ∘ ⇑π⁻¹)
      (μ' := Multiset.toFinsupp ν)
      (g' := Multiset.toFinsupp (capContent C w (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1))))
      (j := (0 : Fin (l + 1))) rfl
    let J := boxJoin 0 (Lam ∘ ⇑π⁻¹) hQ.toOther (Multiset.toFinsupp ν)
      (Multiset.toFinsupp (capContent C w (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1))))
      (redUnit hQ.toOther (boxLabels (Lam ∘ ⇑π⁻¹) (0 : Fin (l + 1))) _ ⊗ₜ u')
    have hJX : J * X = X := by
      simp only [J, hX]
      rw [← boxJoin_mul_tmul, hu₂.eq, hz, ← mul_assoc, ← mul_assoc, hu.eq]
    have hXJ : X * J = X := by
      simp only [J, hX]
      rw [← boxJoin_mul_tmul, hu₂.eq, hz, mul_assoc, hu.eq]
    calc _ = redUnit hQ.toOther (Lam ∘ ⇑π⁻¹) _ * (J * X * J) *
          redUnit hQ.toOther (Lam ∘ ⇑π⁻¹) _ := by rw [hJX, hXJ]
      _ = (redUnit hQ.toOther (Lam ∘ ⇑π⁻¹) _ * J) * X *
          (J * redUnit hQ.toOther (Lam ∘ ⇑π⁻¹) _) := by simp only [mul_assoc]
      _ = J * X * J := by rw [hl, hr]
      _ = X := by rw [hJX, hXJ]
  rw [hXX]

end FloerLinks.Webster.CupFirst

end
