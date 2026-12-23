/-
A crossing beside a cup at the first place as a strip of the other strands.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.RestCorner
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidBase
import Canon.FoamCategories.Webster.Proofs.RedStrip.OrderPart
import Canon.Lemmas.FloerLinks.Webster.Moves.CupCapReduction

/-!
# A crossing beside a cup at the first place

A crossing of two red strands that avoids the first two ends permutes the other strands. The
bimodule of the crossing of the row without the cup is the strip between the two orders of these
strands in their weight of the cut quotient.

## Main statements

* `FloerLinks.Webster.CupFirst.restEmb_crossingPerm`: the order of the other strands.
* `FloerLinks.Webster.CupFirst.exists_restStrip`: the strip.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR MulOpposite
open Canon.Stendhal (finP sizeCornerMap)
open Canon.KLR.SizeAlgebra (cornerIdem weightIdem)
open FloerLinks.Webster.RedKLR
open FloerLinks.Webster.RedCut (cutMap redColours orderList rangeMap)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra

variable {I : Type u} {l : ℕ}

/-- A crossing beyond the first two places fixes the first. -/
theorem crossingPerm_apply_zero {i : Fin (l + 2 - 1)} (hi : 2 ≤ (i : ℕ)) :
    crossingPerm i (0 : Fin (l + 2)) = 0 := by
  refine (Equiv.Perm.inv_eq_iff_eq.1 (Fin.ext ?_)).symm
  rw [crossingPerm_inv_val, if_neg (show ((0 : Fin (l + 2)) : ℕ) ≠ i by simp; omega),
    if_neg (show ((0 : Fin (l + 2)) : ℕ) ≠ (i : ℕ) + 1 by simp)]

/-- A crossing beyond the first two places fixes the second. -/
theorem crossingPerm_apply_one {i : Fin (l + 2 - 1)} (hi : 2 ≤ (i : ℕ)) :
    crossingPerm i (1 : Fin (l + 2)) = 1 := by
  refine (Equiv.Perm.inv_eq_iff_eq.1 (Fin.ext ?_)).symm
  rw [crossingPerm_inv_val, if_neg (show ((1 : Fin (l + 2)) : ℕ) ≠ i by simp; omega),
    if_neg (show ((1 : Fin (l + 2)) : ℕ) ≠ (i : ℕ) + 1 by rw [Fin.val_one]; omega)]

/-- The other strands after the crossing are those before, crossed. -/
theorem restEmb_crossingPerm {i : Fin (l + 2 - 1)} {i' : Fin (l - 1)}
    (hi : (i' : ℕ) + 2 = i) :
    restEmb (crossingPerm i) = ((crossingPerm i')⁻¹).toEmbedding.trans (restEmb 1) := by
  refine Function.Embedding.ext fun m => Fin.ext ?_
  show ((((crossingPerm i)⁻¹ (gapSkip 0 m)) : Fin (l + 2)) : ℕ) =
    ((gapSkip 0 ((crossingPerm i')⁻¹ m) : Fin (l + 2)) : ℕ)
  simp only [crossingPerm_inv_val, gapSkip_val, Fin.val_zero, Nat.not_lt_zero, if_false]
  split_ifs <;> omega

variable [Fintype I] {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q)
  (Lam : Fin (l + 2) → I → ℕ) {ν : Multiset I} {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)

omit [Fintype I] in
/-- The labels of the crossed row without the cup. -/
theorem restLabels_crossingPerm {i : Fin (l + 2 - 1)} {i' : Fin (l - 1)}
    (hi : (i' : ℕ) + 2 = i) :
    (Lam ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip (0 : Fin (l + 1)) =
      ((Lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹) ∘ gapSkip (0 : Fin (l + 1))) ∘
        ⇑(crossingPerm i')⁻¹ :=
  funext fun m => congrArg Lam (DFunLike.congr_fun (restEmb_crossingPerm hi) m)

omit [Fintype I] in
/-- The reading beside the box, through the colours of the order. -/
theorem restColourValue_eq {w : Equiv.Perm (Fin (l + 2))} (h₀ : w 0 = 0) (h₁ : w 1 = 1)
    (r : Canon.KLR.SizeAlgebra (finP hQ.toOther Lam) (Canon.KLR.size (restWeight l μ))) :
    restColourValue hQ Lam hν h₀ h₁ r = (TensorProductAlgebra.otherEquiv hQ _ hν).symm
      (sizeCornerMap hQ.toOther (Lam ∘ restEmb w) μ _
        (rangeMap (RedCut.finP_Q_orderColours hQ.toOther Lam (restEmb w)) _ r)) := by
  rw [← cornerMap_restColours h₀ h₁, ← ofStendhal_cornerValue]
  rfl

omit [Fintype I] in
/-- The algebra read in an order, for equal labels. -/
theorem val_algebraValue_cast {n : ℕ} (lam : Fin n → I → ℕ) (π : Equiv.Perm (Fin n))
    {a b : Fin n → I → ℕ} (e : a = b) (hb : b = lam ∘ ⇑π⁻¹) {κ : I →₀ ℕ} {ρ : Multiset I}
    (hκ : Finsupp.toMultiset κ = ρ) (t : TensorProductAlgebra Q a ρ) :
    (RedStrip.algebraValue hQ lam hκ π hb (e ▸ t)).val =
      (RedStrip.algebraValue hQ lam hκ π (e.trans hb) t).val := by
  subst e
  rfl

/-- **The bimodule of the crossing beside the cup is the strip between the orders of the other
strands**, compatibly with the algebras of the rows without the cup. -/
theorem exists_restStrip {i : Fin (l + 2 - 1)} {i' : Fin (l - 1)} (hi : (i' : ℕ) + 2 = i)
    (h₀ : crossingPerm i (0 : Fin (l + 2)) = 0) (h₁ : crossingPerm i (1 : Fin (l + 2)) = 1) :
    ∃ β : BraidingBimodule Q ((Lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹) ∘
          gapSkip (0 : Fin (l + 1))) (crossingPerm i') ν ≃+
        Strip (NonUnitalRingHom.id (RestPart hQ.toOther Lam μ))
          (isIdempotentElem_restCut hQ Lam (μ := μ) (w := 1))
          (NonUnitalRingHom.id (RestPart hQ.toOther Lam μ))
          (isIdempotentElem_restCut hQ Lam (μ := μ) (w := crossingPerm i)),
      (∀ t x, β (t • x) = restCornerEquiv hQ Lam hν (w := 1) (Equiv.Perm.one_apply _) (Equiv.Perm.one_apply _) t • β x) ∧
      (∀ t x, β (op ((restLabels_crossingPerm Lam hi) ▸ t) • x) =
        op (restCornerEquiv hQ Lam hν h₀ h₁ t) • β x) ∧
      ∀ x s, restOrderIdem hQ Lam μ 1 * s = s →
        s * restOrderIdem hQ Lam μ (crossingPerm i) = s →
        RedStrip.braidingValue hQ (Lam ∘ restEmb (l := l) 1) hν 1 (crossingPerm i') rfl x =
          RedStrip.partValue hQ.toOther Lam (restEmb 1) size_restWeight s →
        (β x).val = restCut hQ.toOther Lam μ s := by
  let f := restEmb (l := l) 1
  let hn := size_restWeight (I := I) (l := l) (μ := μ)
  have hW : RedCut.rangeWeight (RedCut.orderColours I f) (Canon.Stendhal.finContent μ hn) =
      restSize μ := rangeWeight_finContent (Equiv.Perm.one_apply _) (Equiv.Perm.one_apply _) hn
  have hcut : ∀ r, restCut hQ.toOther Lam μ r = 0 ↔ cutMap (finP hQ.toOther Lam)
      (redColours I (l + 2)) _ (weightIdem (finP hQ.toOther Lam) _ (restSize μ) * r) = 0 :=
    fun r => by
      rw [← val_restCut]
      exact ⟨fun h => by rw [h, IsIdempotentElem.Corner.val_zero],
        fun h => IsIdempotentElem.Corner.val_injective h⟩
  have hf1 : restEmb (l := l) 1 = ((1 : Equiv.Perm (Fin l))⁻¹).toEmbedding.trans f :=
    Function.Embedding.ext fun _ => rfl
  have hf2 := restEmb_crossingPerm hi
  obtain ⟨Γ, hΓ⟩ := RedStrip.exists_partStrip hn hW hcut restCut_surjective 1 (crossingPerm i')
    hf1 hf2
  let Φ := AddEquiv.ofBijective
    (RedStrip.braidingStrip hQ (Lam ∘ f) hν 1 (crossingPerm i') rfl (mul_one _).symm)
    (RedStrip.braidingStrip_bijective_crossing hQ (Lam ∘ f) hν i' rfl)
  let β := Φ.trans Γ.symm
  have hrep : ∀ x, ∃ r, (β x).val = restCut hQ.toOther Lam μ r ∧
      RedStrip.partValue hQ.toOther Lam f hn r =
        RedStrip.braidingValue hQ (Lam ∘ f) hν 1 (crossingPerm i') rfl x := fun x => by
    obtain ⟨r, hr⟩ := restCut_surjective (β x).val
    refine ⟨r, hr.symm, ?_⟩
    rw [← hΓ _ r hr.symm]
    show (Γ (Γ.symm (Φ x))).val = _
    rw [AddEquiv.apply_symm_apply]
    rfl
  -- an element is determined by the value of a representative between the two orders
  have huniq : ∀ x s, restOrderIdem hQ Lam μ 1 * s = s →
      RedStrip.braidingValue hQ (Lam ∘ f) hν 1 (crossingPerm i') rfl x =
        RedStrip.partValue hQ.toOther Lam f hn s → (β x).val = restCut hQ.toOther Lam μ s :=
    fun x s hs hv => by
      obtain ⟨r, hr, hr'⟩ := hrep x
      rw [hr]
      refine RedStrip.eq_of_partValue hn hW hcut (g := restEmb 1) (fun m => ⟨m, rfl⟩) ?_ ?_
        (hr'.trans hv)
      · rw [← hr]
        exact (β x).left_val
      · rw [← map_mul]
        exact congrArg _ hs
  refine ⟨β, fun t x => ?_, fun t x => ?_, fun x s hs _ hv => huniq x s hs hv⟩
  · obtain ⟨r, rfl⟩ := restColourValue_surjective hQ Lam hν (μ := μ) (w := 1)
      (Equiv.Perm.one_apply _) (Equiv.Perm.one_apply _) t
    obtain ⟨s, hs, hs'⟩ := hrep x
    refine Strip.ext ((huniq _ (restOrderIdem hQ Lam μ 1 * r * restOrderIdem hQ Lam μ 1 * s)
      ?_ ?_).trans ?_)
    · rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
        (isIdempotentElem_restOrderIdem hQ Lam (μ := μ) (w := 1)).eq]
    · refine (RedStrip.braidingValue_smul hQ (Lam ∘ f) hν 1 (crossingPerm i') rfl _ x).trans
        ((congrArg₂ (· * ·) ((congrArg (fun z => (RedStrip.algebraValue hQ (Lam ∘ f) hν 1 rfl z).val)
          (restColourValue_eq hQ Lam hν (w := 1) _ _ r)).trans
            (RedStrip.partValue_algebra hn hQ hν Lam 1 hf1 rfl r)) hs'.symm).trans ?_)
      rw [map_mul, map_mul, map_mul]
      exact congrArg (fun u => u * RedStrip.partValue hQ.toOther Lam f hn r * u *
        RedStrip.partValue hQ.toOther Lam f hn s) (RedStrip.partValue_orderIdem hn 1).symm
    · refine ((map_mul (restCut hQ.toOther Lam μ) _ _).trans (congrArg₂ (· * ·) ?_ hs.symm))
      exact (restCornerEquiv_restColourValue hQ Lam hν (w := 1) _ _ r).symm
  · obtain ⟨r, rfl⟩ := restColourValue_surjective hQ Lam hν (μ := μ) h₀ h₁ t
    obtain ⟨s, hs, hs'⟩ := hrep x
    refine Strip.ext ((huniq _ (restOrderIdem hQ Lam μ 1 * s *
      (restOrderIdem hQ Lam μ (crossingPerm i) * r * restOrderIdem hQ Lam μ (crossingPerm i)))
      ?_ ?_).trans ?_)
    · rw [← mul_assoc, ← mul_assoc (restOrderIdem hQ Lam μ 1),
        (isIdempotentElem_restOrderIdem hQ Lam (μ := μ) (w := 1)).eq]
    · have h' : ((Lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹) ∘ gapSkip (0 : Fin (l + 1))) ∘
          ⇑(crossingPerm i')⁻¹ = (Lam ∘ f) ∘ ⇑(crossingPerm i')⁻¹ := rfl
      have hl : RedStrip.partValue hQ.toOther Lam f hn (restOrderIdem hQ Lam μ 1) *
          RedStrip.braidingValue hQ (Lam ∘ f) hν 1 (crossingPerm i') rfl x =
            RedStrip.braidingValue hQ (Lam ∘ f) hν 1 (crossingPerm i') rfl x :=
        (congrArg (· * _) (RedStrip.partValue_orderIdem hn 1)).trans (Φ x).left_val
      have hr2 : RedStrip.partValue hQ.toOther Lam f hn (restOrderIdem hQ Lam μ (crossingPerm i)) =
          RedStrip.blockUnit hQ.toOther (Lam ∘ f) μ (crossingPerm i') := by
        rw [← RedStrip.partValue_orderIdem hn (crossingPerm i'), ← hf2]
      refine (RedStrip.braidingValue_op_smul hQ (Lam ∘ f) hν 1 (crossingPerm i') rfl
          (mul_one _).symm h' _ x).trans ?_
      refine (congrArg (_ * ·) ((val_algebraValue_cast hQ _ _ _ h' _ _).trans
        ((congrArg (fun z => (RedStrip.algebraValue hQ (Lam ∘ f) hν (crossingPerm i')
            ((restLabels_crossingPerm Lam hi).trans h') z).val)
          (restColourValue_eq hQ Lam hν h₀ h₁ r)).trans
            (RedStrip.partValue_algebra hn hQ hν Lam (crossingPerm i') hf2 _ r)))).trans ?_
      rw [map_mul, map_mul, map_mul, map_mul, hs', hl, hr2]
    · refine (map_mul (restCut hQ.toOther Lam μ) _ _).trans (congrArg₂ (· * ·) ?_
        (restCornerEquiv_restColourValue hQ Lam hν h₀ h₁ r).symm)
      rw [map_mul, ← hs]
      exact (β x).left_val

end FloerLinks.Webster.CupFirst

end
