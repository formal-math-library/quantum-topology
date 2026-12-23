/-
The strands beside a cup in an order, in one weight of the cut quotient.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.Action
import Canon.FoamCategories.Webster.Proofs.CupFirst.FrameColours
import Canon.FoamCategories.Webster.Proofs.RedStrip.BlockPull

/-!
# The strands beside a cup in the cut quotient

The other strands of a cup at the first place, with a colour for each red strand, map onto the part
of their weight in the cut quotient. There the corner of their order in a row is the algebra `T` of
the row without the cup, by the reading of a diagram beside the box.

## Main definitions

* `FloerLinks.Webster.CupFirst.restCut`: the map onto the part of the weight.
* `FloerLinks.Webster.CupFirst.restColourValue`: the reading in `T`.
* `FloerLinks.Webster.CupFirst.restCornerEquiv`: `T` is the corner of the order.

## Main statements

* `FloerLinks.Webster.CupFirst.restCornerEquiv_restColourValue`: its value.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR
open Canon.Stendhal (finP finContent RedAlgebra redUnit sizeCornerMap)
open Canon.KLR.SizeAlgebra (weightIdem cornerIdem)
open FloerLinks.Webster.RedKLR
open FloerLinks.Webster.RedCut (cutMap CutAlgebra redColours orderList orderColours centralPart
  rangeWeight rangeMap)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra

/-- The corners of a `k`-algebra have scalars that pass the right action. -/
instance isScalarTower_corner {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] {f : A}
    (hf : IsIdempotentElem f) : IsScalarTower k hf.Cornerᵐᵒᵖ hf.Corner :=
  ⟨fun c a b => IsIdempotentElem.Corner.val_injective (mul_smul_comm c b.val a.unop.val)⟩

/-- The corners of a `k`-algebra have a right action that commutes with the scalars. -/
instance smulCommClass_corner {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] {f : A}
    (hf : IsIdempotentElem f) : SMulCommClass hf.Cornerᵐᵒᵖ k hf.Corner :=
  ⟨fun a c b => IsIdempotentElem.Corner.val_injective (smul_mul_assoc c b.val a.unop.val)⟩

section Part

variable {I : Type u} {l : ℕ} [Fintype I] {k : Type v} [Field k] {D : Canon.CartanDatum I}
  (P : Canon.KLRParameters D k) (Lam : Fin (l + 2) → I → ℕ) (μ : I →₀ ℕ)

/-- The weight of the strands beside the cup. -/
abbrev restSize : Canon.KLR.SizeWeight (I ⊕ Fin (l + 2)) (Canon.KLR.size (restWeight l μ)) :=
  ⟨restWeight l μ, rfl⟩

/-- The idempotent of that weight in the cut quotient. -/
abbrev restCentre :
    CutAlgebra (finP P Lam) (redColours I (l + 2)) (Canon.KLR.size (restWeight l μ)) :=
  cutMap (finP P Lam) (redColours I (l + 2)) _ (weightIdem (finP P Lam) _ (restSize μ))

/-- It is idempotent. -/
theorem isIdempotentElem_restCentre : IsIdempotentElem (restCentre P Lam μ) := by
  refine (?_ : IsIdempotentElem (weightIdem (finP P Lam) _ (restSize (l := l) μ))).map _
  funext W
  rw [Pi.mul_apply, Canon.KLR.SizeAlgebra.weightIdem_apply]
  split_ifs <;> simp

/-- It is central. -/
theorem commute_restCentre
    (z : CutAlgebra (finP P Lam) (redColours I (l + 2)) (Canon.KLR.size (restWeight l μ))) :
    Commute (restCentre P Lam μ) z := by
  obtain ⟨r, rfl⟩ := RedCut.cutMap_surjective z
  exact (Canon.KLR.SizeAlgebra.commute_weightIdem _ r).map
    (Ideal.Quotient.mk (RedCut.cutIdeal (finP P Lam) (redColours I (l + 2)) _))

/-- The cut quotient of that weight. -/
abbrev RestPart : Type (max u v) := (isIdempotentElem_restCentre P Lam μ).Corner

/-- **The diagrams on the other strands onto their weight in the cut quotient.** -/
def restCut : Canon.KLR.SizeAlgebra (finP P Lam) (Canon.KLR.size (restWeight l μ)) →ₙ+*
    RestPart P Lam μ :=
  (centralPart (isIdempotentElem_restCentre P Lam μ) (commute_restCentre P Lam μ)).comp
    (cutMap (finP P Lam) (redColours I (l + 2)) _)

variable {P Lam μ}

/-- The value of the map. -/
theorem val_restCut (r : Canon.KLR.SizeAlgebra (finP P Lam) (Canon.KLR.size (restWeight l μ))) :
    (restCut P Lam μ r).val = cutMap (finP P Lam) (redColours I (l + 2)) _
      (weightIdem (finP P Lam) _ (restSize μ) * r) :=
  (RedCut.val_centralPart (isIdempotentElem_restCentre P Lam μ) (commute_restCentre P Lam μ)
    (cutMap _ _ _ r)).trans (map_mul _ _ _).symm

/-- It respects scalars. -/
theorem restCut_smul (c : k)
    (r : Canon.KLR.SizeAlgebra (finP P Lam) (Canon.KLR.size (restWeight l μ))) :
    restCut P Lam μ (c • r) = c • restCut P Lam μ r :=
  IsIdempotentElem.Corner.val_injective (by
    rw [IsIdempotentElem.Corner.val_smul, val_restCut, val_restCut, mul_smul_comm,
      RedCut.cutMap_smul])

/-- It is onto. -/
theorem restCut_surjective : Function.Surjective (restCut P Lam μ) := fun y => by
  obtain ⟨r, hr⟩ := RedCut.cutMap_surjective y.val
  refine ⟨r, IsIdempotentElem.Corner.val_injective ?_⟩
  rw [val_restCut, map_mul, hr]
  exact IsIdempotentElem.Corner.mul_val y

variable {w : Equiv.Perm (Fin (l + 2))} (h₀ : w 0 = 0) (h₁ : w 1 = 1)

include h₀ h₁ in
omit [Fintype I] in
/-- The content of the triples beside the cup lies at the weight of the other strands. -/
theorem rangeWeight_finContent (h : Canon.KLR.size μ + l = Canon.KLR.size (restWeight l μ)) :
    rangeWeight (orderColours I (restEmb w)) (finContent μ h) = restSize μ := by
  refine Subtype.ext ?_
  show (finContent μ h).1.mapDomain _ = _
  simp only [finContent, restWeight, Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp]
  refine congrArg₂ (· + ·) rfl ?_
  refine Eq.trans ?_ (sum_gapSkip (h₀ := (inv_apply_zero h₀)) (h₁ := (inv_apply_one h₁))
    fun a => Finsupp.single (Sum.inr a : I ⊕ Fin (l + 2)) 1)
  rfl

omit [Fintype I] in
/-- The number of the other strands. -/
theorem size_restWeight : Canon.KLR.size μ + l = Canon.KLR.size (restWeight l μ) := by
  simp [restWeight, Canon.KLR.size, ← Finsupp.toMultiset_map]

include h₀ h₁ in
omit [Fintype I] in
/-- Reading beside the box is reading off the colours of the order. -/
theorem cornerMap_restColours
    (r : Canon.KLR.SizeAlgebra (finP P Lam) (Canon.KLR.size (restWeight l μ))) :
    Canon.Stendhal.cornerMap P ((Lam ∘ ⇑w⁻¹) ∘ gapSkip (0 : Fin (l + 1))) μ
        (restColours h₀ h₁ μ P Lam (r (restSize μ))) =
      sizeCornerMap P (Lam ∘ restEmb w) μ (Canon.KLR.size (restWeight l μ))
        (rangeMap (RedCut.finP_Q_orderColours P Lam (restEmb w)) _ r) := by
  rw [Canon.Stendhal.sizeCornerMap_apply size_restWeight]
  refine congrArg (Canon.Stendhal.cornerMap P ((Lam ∘ ⇑w⁻¹) ∘ gapSkip (0 : Fin (l + 1))) μ) ?_
  suffices H : ∀ (W : Canon.KLR.SizeWeight (I ⊕ Fin (l + 2)) (Canon.KLR.size (restWeight l μ)))
      (hW : W = rangeWeight (orderColours I (restEmb w)) (finContent μ size_restWeight))
      (hm : W.1.mapDomain (rowColour I w) = embedContent (restColour (0 : Fin (l + 1))) μ l),
      colourIso (finP_Q_rowColour P Lam) hm (r W) =
        embedIso P μ (redValue_restColour (0 : Fin (l + 1)) (Lam ∘ ⇑w⁻¹))
          (Canon.Stendhal.finRelabel P _ μ size_restWeight
            (rangeMap (RedCut.finP_Q_orderColours P Lam (restEmb w)) _ r
              (finContent μ size_restWeight))) by
    rw [restColours, AlgEquiv.trans_apply]
    refine (AlgEquiv.symm_apply_eq _).2 ?_
    exact H _ (rangeWeight_finContent h₀ h₁ _).symm _
  rintro W rfl hm
  conv_lhs => rw [← RedCut.weightEquiv_rangeMap (RedCut.finP_Q_orderColours P Lam (restEmb w)) r]
  generalize rangeMap (RedCut.finP_Q_orderColours P Lam (restEmb w)) _ r
    (finContent μ size_restWeight) = y
  refine DFunLike.congr_fun (Canon.KLR.algHom_ext
    (f := (colourIso (finP_Q_rowColour P Lam) hm).toAlgHom.comp
      (RedCut.weightEquiv (RedCut.finP_Q_orderColours P Lam (restEmb w)) _).toAlgHom)
    (g := (embedIso P μ (redValue_restColour (0 : Fin (l + 1)) (Lam ∘ ⇑w⁻¹))).toAlgHom.comp
      (Canon.Stendhal.finRelabel P _ μ size_restWeight).toAlgHom)
    (fun s => ?_) (fun p => ?_) fun p => ?_) y
  · refine (congrArg (colourIso (finP_Q_rowColour P Lam) hm) (RedCut.weightEquiv_e _ _ s)).trans
      ((colourIso_e _ _ _).trans (Eq.symm ?_))
    refine (congrArg (embedIso P μ (redValue_restColour (0 : Fin (l + 1)) (Lam ∘ ⇑w⁻¹)))
      (Canon.KLR.relabel_e _ _ _ s)).trans ((embedIso_e _ _ _ _).trans ?_)
    refine congrArg _ (Canon.KLR.Seq.ext ?_)
    simp only [Canon.KLR.seqEquiv_val, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    rcases c with i | m
    · rfl
    · show Sum.inr _ = (Sum.inr ((w (restEmb w m) : Fin (l + 2)) : ℕ) : I ⊕ ℕ)
      rw [val_apply_restEmb]
      rfl
  · exact (congrArg (colourIso (finP_Q_rowColour P Lam) hm) (RedCut.weightEquiv_x _ _ p)).trans
      ((colourIso_x _ _ p).trans ((congrArg (embedIso P μ
        (redValue_restColour (0 : Fin (l + 1)) (Lam ∘ ⇑w⁻¹)))
          (Canon.KLR.relabel_x _ _ _ p)).trans (embedIso_x _ _ _ p)).symm)
  · exact (congrArg (colourIso (finP_Q_rowColour P Lam) hm) (RedCut.weightEquiv_tau _ _ p)).trans
      ((colourIso_tau _ _ p).trans ((congrArg (embedIso P μ
        (redValue_restColour (0 : Fin (l + 1)) (Lam ∘ ⇑w⁻¹)))
          (Canon.KLR.relabel_tau _ _ _ p)).trans (embedIso_tau _ _ _ p)).symm)

end Part

variable {I : Type u} {l : ℕ} [Fintype I] {k : Type v} [Field k]
  {C : QuantumGroup.CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  (hQ : IsParameterPolynomials C Q) (Lam : Fin (l + 2) → I → ℕ) {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) {w : Equiv.Perm (Fin (l + 2))} (h₀ : w 0 = 0) (h₁ : w 1 = 1)

/-- The idempotent of the order of the other strands. -/
abbrev restOrderIdem (μ : I →₀ ℕ) (w : Equiv.Perm (Fin (l + 2))) :
    Canon.KLR.SizeAlgebra (finP hQ.toOther Lam) (Canon.KLR.size (restWeight l μ)) :=
  orderIdem (finP hQ.toOther Lam) _ (redColours I (l + 2)) (orderList (restEmb w))

omit [Fintype I] in
/-- It is idempotent. -/
theorem isIdempotentElem_restOrderIdem : IsIdempotentElem (restOrderIdem hQ Lam μ w) :=
  isIdempotentElem_cornerIdem _

/-- A diagram of the other strands read in `T` of the row without the cup. -/
def restColourValue :
    Canon.KLR.SizeAlgebra (finP hQ.toOther Lam) (Canon.KLR.size (restWeight l μ)) →ₗ[k]
      TensorProductAlgebra Q ((Lam ∘ ⇑w⁻¹) ∘ gapSkip (0 : Fin (l + 1))) ν :=
  topValue Q (Lam ∘ ⇑w⁻¹) hν hQ ∘ₗ (restColours h₀ h₁ μ hQ.toOther Lam).toLinearMap ∘ₗ
    LinearMap.proj (restSize μ)

omit [Fintype I] in
/-- The reading of the idempotent of the order. -/
theorem restColours_restOrderIdem :
    restColours h₀ h₁ μ hQ.toOther Lam (restOrderIdem hQ Lam μ w (restSize μ)) =
      redUnit hQ.toOther _ μ :=
  restColours_orderIdem h₀ h₁ μ hQ.toOther Lam

omit [Fintype I] in
/-- It is multiplicative through the order. -/
theorem restColourValue_mul (r s : Canon.KLR.SizeAlgebra (finP hQ.toOther Lam)
    (Canon.KLR.size (restWeight l μ))) :
    restColourValue hQ Lam hν h₀ h₁ (r * restOrderIdem hQ Lam μ w * s) =
      restColourValue hQ Lam hν h₀ h₁ r * restColourValue hQ Lam hν h₀ h₁ s := by
  show topValue Q (Lam ∘ ⇑w⁻¹) hν hQ (restColours h₀ h₁ μ hQ.toOther Lam
    (r (restSize μ) * restOrderIdem hQ Lam μ w (restSize μ) * s (restSize μ))) = _
  rw [map_mul (restColours h₀ h₁ μ hQ.toOther Lam), map_mul (restColours h₀ h₁ μ hQ.toOther Lam),
    restColours_restOrderIdem, topValue, LinearMap.comp_apply, cornerValue_mul,
    AlgHom.toLinearMap_apply, map_mul]
  rfl

omit [Fintype I] in
/-- It forgets the order on either side. -/
theorem restColourValue_idem_mul_mul (r : Canon.KLR.SizeAlgebra (finP hQ.toOther Lam)
    (Canon.KLR.size (restWeight l μ))) :
    restColourValue hQ Lam hν h₀ h₁
        (restOrderIdem hQ Lam μ w * r * restOrderIdem hQ Lam μ w) =
      restColourValue hQ Lam hν h₀ h₁ r := by
  show topValue Q (Lam ∘ ⇑w⁻¹) hν hQ (restColours h₀ h₁ μ hQ.toOther Lam
    (restOrderIdem hQ Lam μ w (restSize μ) * r (restSize μ) *
      restOrderIdem hQ Lam μ w (restSize μ))) = _
  rw [map_mul (restColours h₀ h₁ μ hQ.toOther Lam),
    map_mul (restColours h₀ h₁ μ hQ.toOther Lam), restColours_restOrderIdem, topValue,
    LinearMap.comp_apply,
    cornerValue_redUnit_mul_mul]
  rfl

omit [Fintype I] in
/-- It is onto. -/
theorem restColourValue_surjective :
    Function.Surjective (restColourValue hQ Lam hν h₀ h₁ (μ := μ)) :=
  fun t => by
    obtain ⟨y, rfl⟩ := ((TensorProductAlgebra.otherEquiv hQ _ hν).symm.surjective.comp
      (Canon.TensorProductAlgebra.ofStendhal_surjective _ _)) t
    obtain ⟨x, rfl⟩ := cornerValue_surjective y
    exact ⟨Pi.single (restSize μ) ((restColours h₀ h₁ μ hQ.toOther Lam).symm x), by
      simp [restColourValue, topValue]⟩

/-- The image of the idempotent of the order. -/
theorem isIdempotentElem_restCut :
    IsIdempotentElem (restCut hQ.toOther Lam μ (restOrderIdem hQ Lam μ w)) :=
  (isIdempotentElem_restOrderIdem hQ Lam).map _

/-- **The kernel of the reading is that of the cut, in the order.** -/
theorem restColourValue_eq_zero_iff (r : Canon.KLR.SizeAlgebra (finP hQ.toOther Lam)
    (Canon.KLR.size (restWeight l μ))) :
    restColourValue hQ Lam hν h₀ h₁ r = 0 ↔
      restCut hQ.toOther Lam μ (restOrderIdem hQ Lam μ w * r * restOrderIdem hQ Lam μ w) = 0 := by
  set e := restOrderIdem hQ Lam μ w
  set W := weightIdem (finP hQ.toOther Lam) _ (restSize (l := l) μ) with hW
  set ρ := RedCut.finP_Q_orderColours hQ.toOther Lam (restEmb w)
  have hval : ∀ r, restColourValue hQ Lam hν h₀ h₁ r =
      (TensorProductAlgebra.otherEquiv hQ _ hν).symm
      (sizeCornerMap hQ.toOther (Lam ∘ restEmb w) μ _ (rangeMap ρ _ r)) := fun r => by
    rw [← cornerMap_restColours h₀ h₁, ← ofStendhal_cornerValue]
    rfl
  have hWr : ∀ r, restColourValue hQ Lam hν h₀ h₁ (W * r) = restColourValue hQ Lam hν h₀ h₁ r :=
      fun r => by
    show topValue Q (Lam ∘ ⇑w⁻¹) hν hQ (restColours h₀ h₁ μ hQ.toOther Lam
      (W (restSize μ) * r (restSize μ))) = _
    rw [hW, Canon.KLR.SizeAlgebra.weightIdem_apply, if_pos rfl, one_mul]
    rfl
  constructor
  · intro h
    refine IsIdempotentElem.Corner.val_injective ?_
    rw [val_restCut, IsIdempotentElem.Corner.val_zero]
    refine RedCut.eq_zero_of_orderLevel (f := restEmb w) ?_ ?_
    · show cutMap _ _ _ e * cutMap _ _ _ _ * cutMap _ _ _ e = _
      rw [← map_mul, ← map_mul]
      refine congrArg _ ?_
      have hc := (Canon.KLR.SizeAlgebra.commute_weightIdem (restSize (l := l) μ) e).eq
      rw [← hW] at hc
      calc e * (W * (e * r * e)) * e = W * ((e * e) * r * (e * e)) := by
            rw [← mul_assoc e W, ← hc]; simp only [mul_assoc]
        _ = _ := by rw [show e * e = e from isIdempotentElem_restOrderIdem hQ Lam]
    · rw [RedCut.orderLevel_cutMap]
      funext κ
      rw [Canon.Stendhal.Components.levelMap_mk, Pi.zero_apply]
      by_cases hκ : κ = μ
      · subst hκ
        refine (TensorProductAlgebra.otherEquiv hQ _ hν).symm.injective ?_
        rw [map_zero, ← hval, hWr, restColourValue_idem_mul_mul, h]
        rfl
      by_cases hn : Canon.KLR.size κ + l = Canon.KLR.size (restWeight l μ)
      swap
      · rw [Canon.Stendhal.sizeCornerMap_of_ne hn, LinearMap.zero_apply]
      rw [Canon.Stendhal.sizeCornerMap_apply hn]
      have hne : rangeWeight (orderColours I (restEmb w)) (finContent κ hn) ≠ restSize μ := by
        rw [← rangeWeight_finContent h₀ h₁ size_restWeight]
        exact fun he => hκ (Canon.Stendhal.Components.finContent_injective
          (RedCut.rangeWeight_injective he))
      have h0 : rangeMap ρ _ (W * (e * r * e)) (finContent κ hn) = 0 :=
        (RedCut.weightEquiv ρ _).injective (by
          rw [RedCut.weightEquiv_rangeMap, Pi.mul_apply, hW,
            Canon.KLR.SizeAlgebra.weightIdem_apply, if_neg hne, zero_mul, map_zero])
      rw [h0, map_zero, map_zero]
  · intro h
    have h' := congrArg IsIdempotentElem.Corner.val h
    rw [val_restCut, IsIdempotentElem.Corner.val_zero, RedCut.cutMap_eq_zero] at h'
    rw [← restColourValue_idem_mul_mul, ← hWr, hval,
      RedCut.sizeCornerMap_eq_zero_of_mem_cutIdeal μ (RedCut.preimage_redColours (I := I)
        (f := restEmb w) ▸ RedCut.rangeMap_mem_cutIdeal ρ h'), map_zero]
    rfl

/-- **`T` of the row without the cup is the corner of the order of the other strands.** -/
def restCornerEquiv : TensorProductAlgebra Q ((Lam ∘ ⇑w⁻¹) ∘ gapSkip (0 : Fin (l + 1))) ν ≃+*
    (isIdempotentElem_restCut hQ Lam (μ := μ) (w := w)).Corner :=
  let G := restColourValue hQ Lam hν h₀ h₁ (μ := μ)
  let H := fun r => IsIdempotentElem.Corner.mk' (isIdempotentElem_restCut hQ Lam (μ := μ) (w := w))
    (restCut hQ.toOther Lam μ r)
  have hH : ∀ r, (H r).val =
      restCut hQ.toOther Lam μ (restOrderIdem hQ Lam μ w * r * restOrderIdem hQ Lam μ w) := fun r =>
    by rw [IsIdempotentElem.Corner.val_mk', map_mul, map_mul]
  have key : ∀ r s, G r = G s ↔ H r = H s := fun r s => by
    rw [← sub_eq_zero, ← map_sub, restColourValue_eq_zero_iff, mul_sub,
      sub_mul, map_sub, sub_eq_zero,
      ← hH, ← hH]
    exact ⟨fun h => IsIdempotentElem.Corner.val_injective h, congrArg _⟩
  have hG : ∀ t, G (Function.surjInv (restColourValue_surjective hQ Lam hν h₀ h₁) t) = t :=
    Function.surjInv_eq (restColourValue_surjective hQ Lam hν h₀ h₁)
  have hs : Function.Surjective H := fun c => by
    obtain ⟨r, hr⟩ := restCut_surjective c.val
    exact ⟨r, IsIdempotentElem.Corner.val_injective (by
      rw [IsIdempotentElem.Corner.val_mk', hr, IsIdempotentElem.Corner.mul_val,
        IsIdempotentElem.Corner.val_mul_self])⟩
  { toFun := fun t => H (Function.surjInv (restColourValue_surjective hQ Lam hν h₀ h₁) t)
    invFun := fun c => G (Function.surjInv hs c)
    left_inv := fun t => ((key _ _).2 (Function.surjInv_eq hs _)).trans (hG t)
    right_inv := fun c => ((key _ _).1 (hG _)).trans (Function.surjInv_eq hs c)
    map_add' := fun t t' => by
      refine ((key _ (Function.surjInv (restColourValue_surjective hQ Lam hν h₀ h₁) t +
        Function.surjInv (restColourValue_surjective hQ Lam hν h₀ h₁) t')).1 ?_).trans
          (IsIdempotentElem.Corner.val_injective ?_)
      · rw [map_add, hG, hG, hG]
      · simp only [IsIdempotentElem.Corner.val_add, H, IsIdempotentElem.Corner.val_mk',
          map_add, mul_add, add_mul]
    map_mul' := fun t t' => by
      refine ((key _ (Function.surjInv (restColourValue_surjective hQ Lam hν h₀ h₁) t *
        restOrderIdem hQ Lam μ w *
          Function.surjInv (restColourValue_surjective hQ Lam hν h₀ h₁) t')).1
        ?_).trans (IsIdempotentElem.Corner.val_injective ?_)
      · rw [hG, restColourValue_mul, hG, hG]
      · rw [IsIdempotentElem.Corner.val_mul, hH, hH, hH, ← map_mul]
        refine congrArg _ ?_
        have he : restOrderIdem hQ Lam μ w * restOrderIdem hQ Lam μ w = restOrderIdem hQ Lam μ w :=
          isIdempotentElem_restOrderIdem hQ Lam
        simp only [mul_assoc]
        rw [← mul_assoc (restOrderIdem hQ Lam μ w) (restOrderIdem hQ Lam μ w), he] }

/-- **The value of the isomorphism.** -/
theorem restCornerEquiv_restColourValue (r : Canon.KLR.SizeAlgebra (finP hQ.toOther Lam)
    (Canon.KLR.size (restWeight l μ))) :
    (restCornerEquiv hQ Lam hν h₀ h₁ (restColourValue hQ Lam hν h₀ h₁ r)).val =
      restCut hQ.toOther Lam μ (restOrderIdem hQ Lam μ w * r * restOrderIdem hQ Lam μ w) := by
  show (IsIdempotentElem.Corner.mk' _ (restCut hQ.toOther Lam μ _)).val = _
  rw [IsIdempotentElem.Corner.val_mk', ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, ← sub_mul,
    ← mul_sub, ← restColourValue_eq_zero_iff hQ Lam hν h₀ h₁, map_sub,
    Function.surjInv_eq (restColourValue_surjective hQ Lam hν h₀ h₁), sub_self]

end FloerLinks.Webster.CupFirst

end
