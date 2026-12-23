/-
The colours of a cup at the first place among those of all orders of the red strands.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.Colours
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Orders
import Canon.FoamCategories.Webster.Proofs.RedCut.OrderLevel
import Canon.FoamCategories.Webster.Proofs.RedKLR.OrderedColours

/-!
# A cup at the first place in the algebra of all orders

With a colour for each red strand, numbered in one order, a permutation of the red strands that
fixes the first two reads the diagrams of the row in another order. The box of a cup at the first
place and the strands beside it become two blocks, and juxtaposition commutes with this reading.

## Main definitions

* `FloerLinks.Webster.CupFirst.fullColours`, `FloerLinks.Webster.CupFirst.boxColours`,
  `FloerLinks.Webster.CupFirst.restColours`: the readings of the row and of the two parts.

## Main statements

* `FloerLinks.Webster.CupFirst.fullColours_juxtapose`: juxtaposition commutes with them.
* `FloerLinks.Webster.CupFirst.fullColours_orderIdem`: the order goes to the triples.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open Canon Canon.Stendhal FloerLinks.Webster.Stendhal
open FloerLinks.Webster.RedKLR
open FloerLinks.Webster.RedCut (redColours orderList)
open FoamCat.Webster (gapSkip gapSkip_val)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

/-! ### Changing colours -/

section ColourIso

variable {I J : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {E : Canon.CartanDatum J} {P : Canon.KLRParameters D k} {P' : Canon.KLRParameters E k}
  {f : J ↪ I} (hQ : ∀ a b, P'.Q a b = P.Q (f a) (f b)) {ν ν₁ ν₂ : J →₀ ℕ} {ν' ν₁' ν₂' : I →₀ ℕ}

/-- The algebra of renamed colours with the same polynomials. -/
def colourIso (h : ν.mapDomain f = ν') : KLR.KLRAlgebra P' ν ≃ₐ[k] KLR.KLRAlgebra P ν' :=
  (valueEquiv (P' := P.comap f) hQ ν).trans (KLR.relabel P f h)

/-- The value on an idempotent. -/
theorem colourIso_e (h : ν.mapDomain f = ν') (s : KLR.Seq ν) :
    colourIso hQ h (KLR.e P' s) = KLR.e P (KLR.seqEquiv f h s) :=
  (congrArg (KLR.relabel P f h) (valueEquiv_mk _ (.e s))).trans (KLR.relabel_e _ _ _ s)

/-- The value on a dot. -/
theorem colourIso_x (h : ν.mapDomain f = ν') (a : ℕ) :
    colourIso hQ h (KLR.x P' ν a) = KLR.x P ν' a :=
  (congrArg (KLR.relabel P f h) (valueEquiv_mk _ (.x a))).trans (KLR.relabel_x _ _ _ a)

/-- The value on a crossing. -/
theorem colourIso_tau (h : ν.mapDomain f = ν') (a : ℕ) :
    colourIso hQ h (KLR.tau P' ν a) = KLR.tau P ν' a :=
  (congrArg (KLR.relabel P f h) (valueEquiv_mk _ (.tau a))).trans (KLR.relabel_tau _ _ _ a)

/-- It commutes with juxtaposition. -/
theorem colourIso_juxtapose (h₁ : ν₁.mapDomain f = ν₁') (h₂ : ν₂.mapDomain f = ν₂')
    (h : (ν₁ + ν₂).mapDomain f = ν₁' + ν₂') (a : KLR.KLRAlgebra P' ν₁)
    (b : KLR.KLRAlgebra P' ν₂) :
    colourIso hQ h (KLR.juxtapose P' ν₁ ν₂ (a ⊗ₜ b)) =
      KLR.juxtapose P ν₁' ν₂' (colourIso hQ h₁ a ⊗ₜ colourIso hQ h₂ b) := by
  let F a b := colourIso hQ h (KLR.juxtapose P' ν₁ ν₂ (a ⊗ₜ b))
  let G a b := KLR.juxtapose P ν₁' ν₂' (colourIso hQ h₁ a ⊗ₜ colourIso hQ h₂ b)
  have hF : ∀ a a' b b', F (a * a') (b * b') = F a b * F a' b' := fun a a' b b' => by
    simp only [F, KLR.juxtapose_mul_mul, map_mul]
  have hG : ∀ a a' b b', G (a * a') (b * b') = G a b * G a' b' := fun a a' b b' => by
    simp only [G, map_mul, KLR.juxtapose_mul_mul]
  have hee : ∀ s t, F (KLR.e _ s) (KLR.e _ t) = G (KLR.e _ s) (KLR.e _ t) := fun s t => by
    simp only [F, G, KLR.juxtapose_e, colourIso_e]
    exact congrArg (KLR.e P) (KLR.Seq.ext List.map_append)
  have hone : F 1 1 = G 1 1 := by
    simp only [F, G, ← KLR.sum_e P' (ν := ν₁), ← KLR.sum_e P' (ν := ν₂), TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, map_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => hee s t
  have hs₁ : KLR.size ν₁ = KLR.size ν₁' := KLR.size_eq_of_mapDomain_eq f h₁
  have hs₂ : KLR.size ν₂ = KLR.size ν₂' := KLR.size_eq_of_mapDomain_eq f h₂
  have hleft : ∀ a, F a 1 = G a 1 := fun a => by
    refine KLR.eq_of_generators P'
      ((colourIso hQ h).toLinearMap ∘ₗ (KLR.juxtapose P' ν₁ ν₂ : _ →ₗ[k] _) ∘ₗ
        (TensorProduct.mk k _ _).flip (1 : KLR.KLRAlgebra P' ν₂))
      ((KLR.juxtapose P ν₁' ν₂' : _ →ₗ[k] _) ∘ₗ (TensorProduct.mk k _ _).flip (colourIso hQ h₂ 1) ∘ₗ
        (colourIso hQ h₁).toLinearMap)
      (fun a b => ?_) (fun a b => ?_) (fun s => ?_) (fun p hp => ?_) (fun p hp => ?_) a
    · show F (a * b) 1 = F a 1 * F b 1
      rw [← hF, one_mul]
    · show G (a * b) 1 = G a 1 * G b 1
      rw [← hG, one_mul]
    · show F (KLR.e _ s) 1 = G (KLR.e _ s) 1
      simp only [F, G, ← KLR.sum_e P' (ν := ν₂), TensorProduct.tmul_sum, map_sum]
      exact Finset.sum_congr rfl fun t _ => hee s t
    · show F (KLR.x _ _ p * 1) 1 = G (KLR.x _ _ p * 1) 1
      simp only [F, G, map_mul, map_one, colourIso_x, KLR.juxtapose_x_mul _ hp,
        KLR.juxtapose_x_mul _ (hs₁ ▸ hp)]
      exact congrArg _ (by simpa only [F, G, map_one] using hone)
    · show F (KLR.tau _ _ p * 1) 1 = G (KLR.tau _ _ p * 1) 1
      simp only [F, G, map_mul, map_one, colourIso_tau, KLR.juxtapose_tau_mul _ hp,
        KLR.juxtapose_tau_mul _ (hs₁ ▸ hp)]
      exact congrArg _ (by simpa only [F, G, map_one] using hone)
  have hright : ∀ b, F 1 b = G 1 b := fun b => by
    refine KLR.eq_of_generators P'
      ((colourIso hQ h).toLinearMap ∘ₗ (KLR.juxtapose P' ν₁ ν₂ : _ →ₗ[k] _) ∘ₗ
        TensorProduct.mk k _ _ (1 : KLR.KLRAlgebra P' ν₁))
      ((KLR.juxtapose P ν₁' ν₂' : _ →ₗ[k] _) ∘ₗ TensorProduct.mk k _ _ (colourIso hQ h₁ 1) ∘ₗ
        (colourIso hQ h₂).toLinearMap)
      (fun a b => ?_) (fun a b => ?_) (fun s => ?_) (fun p hp => ?_) (fun p hp => ?_) b
    · show F 1 (a * b) = F 1 a * F 1 b
      rw [← hF, one_mul]
    · show G 1 (a * b) = G 1 a * G 1 b
      rw [← hG, one_mul]
    · show F 1 (KLR.e _ s) = G 1 (KLR.e _ s)
      simp only [F, G, ← KLR.sum_e P' (ν := ν₁), TensorProduct.sum_tmul, map_sum]
      exact Finset.sum_congr rfl fun t _ => hee t s
    · show F 1 (KLR.x _ _ p * 1) = G 1 (KLR.x _ _ p * 1)
      simp only [F, G, map_mul, map_one, colourIso_x, KLR.juxtapose_mul_x, hs₁]
      exact congrArg _ (by simpa only [F, G, map_one] using hone)
    · show F 1 (KLR.tau _ _ p * 1) = G 1 (KLR.tau _ _ p * 1)
      simp only [F, G, map_mul, map_one, colourIso_tau, KLR.juxtapose_mul_tau, hs₁]
      exact congrArg _ (by simpa only [F, G, map_one] using hone)
  show F a b = G a b
  rw [← mul_one a, ← one_mul b, hF, hG, hleft, hright]

end ColourIso

/-! ### The two blocks -/

variable {I : Type u} {l : ℕ}

/-- The content of the two ends of the cup at the first place. -/
abbrev endsWeight (l : ℕ) (g : I →₀ ℕ) : I ⊕ Fin (l + 2) →₀ ℕ :=
  g.mapDomain Sum.inl + Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inr 1) 1

/-- The content of the strands beside them. -/
abbrev restWeight (l : ℕ) (μ : I →₀ ℕ) : I ⊕ Fin (l + 2) →₀ ℕ :=
  μ.mapDomain Sum.inl + ∑ m : Fin l, Finsupp.single (Sum.inr (gapSkip (0 : Fin (l + 1)) m)) 1

/-- The other red colours in the order of a permutation. -/
def restEmb (w : Equiv.Perm (Fin (l + 2))) : Fin l ↪ Fin (l + 2) :=
  ⟨fun m => w⁻¹ (gapSkip 0 m), w⁻¹.injective.comp
    (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective)⟩

/-- The two red colours of the ends, in their order. -/
abbrev endsOrder (I : Type u) (l : ℕ) : List (I ⊕ Fin (l + 2)) := [Sum.inr 0, Sum.inr 1]

/-- The colours as seen by the row in the order of `w`. -/
def rowColour (I : Type u) (w : Equiv.Perm (Fin (l + 2))) : I ⊕ Fin (l + 2) ↪ I ⊕ ℕ :=
  ((Function.Embedding.refl I).sumMap w.toEmbedding).trans (finColour I (l + 2))

variable {w : Equiv.Perm (Fin (l + 2))} (h₀ : w 0 = 0) (h₁ : w 1 = 1) (μ g : I →₀ ℕ)

/-- A black colour stays. -/
@[simp] theorem rowColour_inl (i : I) : rowColour I w (Sum.inl i) = Sum.inl i := rfl

/-- A red colour is read at its place. -/
@[simp] theorem rowColour_inr (m : Fin (l + 2)) :
    rowColour I w (Sum.inr m) = Sum.inr ((w m : Fin (l + 2)) : ℕ) := rfl

include h₀ in
/-- The first red strand stays. -/
theorem inv_apply_zero : w⁻¹ 0 = 0 := Equiv.Perm.inv_eq_iff_eq.2 h₀.symm

include h₁ in
/-- The second red strand stays. -/
theorem inv_apply_one : w⁻¹ 1 = 1 := Equiv.Perm.inv_eq_iff_eq.2 h₁.symm

/-- A strand beside the cup, in the row. -/
theorem apply_restEmb (m : Fin l) : w (restEmb w m) = gapSkip 0 m :=
  w.apply_symm_apply _

/-- Its number in the row. -/
theorem val_apply_restEmb (m : Fin l) : ((w (restEmb w m) : Fin (l + 2)) : ℕ) = (m : ℕ) + 2 := by
  rw [apply_restEmb, gapSkip_val, if_neg (by simp)]

include h₀ h₁ in
/-- The colours of all the strands in the order of `w`. -/
theorem orderList_inv :
    orderList (I := I) (w⁻¹).toEmbedding = endsOrder I l ++ orderList (restEmb w) := by
  rw [orderList, List.finRange_succ, List.finRange_succ]
  simp only [List.map_cons, List.map_map, Equiv.toEmbedding_apply, Function.comp_def,
    show (Fin.succ (0 : Fin (l + 1))) = 1 from rfl, inv_apply_zero h₀, inv_apply_one h₁]
  refine congrArg _ (congrArg _ (List.map_congr_left fun m _ => ?_))
  refine congrArg (fun a : Fin (l + 2) => (Sum.inr (w⁻¹ a) : I ⊕ Fin (l + 2))) (Fin.ext ?_)
  rw [gapSkip_val, if_neg (by simp)]
  rfl

include h₀ h₁ in
/-- The content of the ends in the row. -/
theorem mapDomain_endsWeight :
    (endsWeight l g).mapDomain (rowColour I w) =
      embedContent (boxColour (0 : Fin (l + 1))) g 2 := by
  simp only [endsWeight, embedContent, redContent, Finsupp.mapDomain_add,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp, rowColour_inr, h₀, h₁]
  rw [add_assoc]
  rfl

include h₀ h₁ in
/-- The other strands are permuted among themselves. -/
theorem sum_gapSkip {M : Type*} [AddCommMonoid M] (F : Fin (l + 2) → M) :
    ∑ m : Fin l, F (w (gapSkip 0 m)) = ∑ m : Fin l, F (gapSkip 0 m) := by
  have hsplit : ∀ F : Fin (l + 2) → M, ∑ a, F a = F 0 + (F 1 + ∑ m : Fin l, F (gapSkip 0 m)) :=
    fun F => by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun m _ => congrArg F (Fin.ext ?_)))
      rw [gapSkip_val, if_neg (by simp)]
      rfl
  let G : Fin (l + 2) → M := fun a => if a = 0 ∨ a = 1 then 0 else F a
  have hG : ∀ m, G (gapSkip 0 m) = F (gapSkip 0 m) ∧
      G (w (gapSkip 0 m)) = F (w (gapSkip 0 m)) := fun m => by
    have hne : gapSkip (0 : Fin (l + 1)) m ≠ 0 ∧ gapSkip (0 : Fin (l + 1)) m ≠ 1 := by
      constructor <;> rw [Ne, Fin.ext_iff, gapSkip_val, if_neg (by simp)] <;> simp
    exact ⟨if_neg (by simp [hne]), if_neg (by
      rintro (h | h)
      · exact hne.1 (w.injective (h.trans h₀.symm))
      · exact hne.2 (w.injective (h.trans h₁.symm)))⟩
  have e := hsplit G
  rw [← Equiv.sum_comp w G, hsplit fun a => G (w a)] at e
  simp only [h₀, h₁, G, true_or, or_true, if_pos, zero_add] at e
  rw [← Finset.sum_congr rfl fun m _ => (hG m).2, ← Finset.sum_congr rfl fun m _ => (hG m).1]
  exact e

include h₀ h₁ in
/-- The content of the other strands in the row. -/
theorem mapDomain_restWeight :
    (restWeight l μ).mapDomain (rowColour I w) =
      embedContent (restColour (0 : Fin (l + 1))) μ l := by
  simp only [restWeight, embedContent, redContent, Finsupp.mapDomain_add,
    Finsupp.mapDomain_finsetSum, Finset.sum_range, Finsupp.mapDomain_single,
    ← Finsupp.mapDomain_comp, rowColour_inr, strandColour_inr]
  refine congrArg₂ (· + ·) rfl ?_
  refine (sum_gapSkip h₀ h₁
    fun a => Finsupp.single (Sum.inr (a : ℕ) : I ⊕ ℕ) 1).trans ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [gapSkip_val]
  rfl

include h₀ h₁ in
/-- The content of all the strands in the row. -/
theorem mapDomain_fullWeight :
    (endsWeight l g + restWeight l μ).mapDomain (rowColour I w) = redContent (μ + g) (l + 2) := by
  rw [Finsupp.mapDomain_add, mapDomain_endsWeight h₀ h₁, mapDomain_restWeight h₀ h₁,
    embedContent_add]

variable {k : Type v} [Field k] {D : Canon.CartanDatum I} (P : Canon.KLRParameters D k)
  (Lam : Fin (l + 2) → I → ℕ)

/-- The parameters of the row are those of its colours. -/
theorem finP_Q_rowColour (a b : I ⊕ Fin (l + 2)) : (finP P Lam).Q a b =
    (extParams P (Lam ∘ ⇑w⁻¹)).Q (rowColour I w a) (rowColour I w b) := by
  rcases a with i | m <;> rcases b with i' | m' <;>
    simp [finP, extParams, redParameters, Canon.KLRParameters.comap, finColour, rowColour,
      redValue, Fin.val_inj]

/-- A diagram of all orders read in the row. -/
def fullColours : KLR.KLRAlgebra (finP P Lam) (endsWeight l g + restWeight l μ) ≃ₐ[k]
    RedAlgebra P (Lam ∘ ⇑w⁻¹) (μ + g) :=
  colourIso (finP_Q_rowColour P Lam) (mapDomain_fullWeight h₀ h₁ μ g)

/-- A diagram of the ends read in the box. -/
def boxColours : KLR.KLRAlgebra (finP P Lam) (endsWeight l g) ≃ₐ[k]
    RedAlgebra P (boxLabels (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1))) g :=
  (colourIso (finP_Q_rowColour P Lam) (mapDomain_endsWeight h₀ h₁ g)).trans
    (embedIso P g (redValue_boxColour (0 : Fin (l + 1)) (Lam ∘ ⇑w⁻¹))).symm

/-- A diagram of the other strands read beside the box. -/
def restColours : KLR.KLRAlgebra (finP P Lam) (restWeight l μ) ≃ₐ[k]
    RedAlgebra P ((Lam ∘ ⇑w⁻¹) ∘ gapSkip (0 : Fin (l + 1))) μ :=
  (colourIso (finP_Q_rowColour P Lam) (mapDomain_restWeight h₀ h₁ μ)).trans
    (embedIso P μ (redValue_restColour (0 : Fin (l + 1)) (Lam ∘ ⇑w⁻¹))).symm

/-- **Juxtaposition commutes with the readings.** -/
theorem fullColours_juxtapose (a : KLR.KLRAlgebra (finP P Lam) (endsWeight l g))
    (b : KLR.KLRAlgebra (finP P Lam) (restWeight l μ)) :
    fullColours h₀ h₁ μ g P Lam (KLR.juxtapose _ _ _ (a ⊗ₜ b)) =
      boxJoin 0 (Lam ∘ ⇑w⁻¹) P μ g
        (boxColours h₀ h₁ g P Lam a ⊗ₜ restColours h₀ h₁ μ P Lam b) := by
  rw [boxJoin_tmul, boxColours, restColours, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
    ← colourIso_juxtapose (finP_Q_rowColour P Lam) _ _
      ((Finsupp.mapDomain_add).trans
        (congrArg₂ (· + ·) (mapDomain_endsWeight h₀ h₁ g) (mapDomain_restWeight h₀ h₁ μ)))]
  generalize KLR.juxtapose (finP P Lam) _ _ (a ⊗ₜ b) = r
  refine DFunLike.congr_fun (KLR.algHom_ext (fun s => ?_) (fun p => ?_) (fun p => ?_) :
    (fullColours h₀ h₁ μ g P Lam).toAlgHom =
      (KLR.weightCast _ (embedContent_add (0 : Fin (l + 1)) μ g)).toAlgHom.comp
        (colourIso (finP_Q_rowColour P Lam) _).toAlgHom) r
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, fullColours, colourIso_e,
      KLR.weightCast_e]
    exact congrArg _ (KLR.Seq.ext rfl)
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, fullColours, colourIso_x,
      KLR.weightCast_x]
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, fullColours, colourIso_tau,
      KLR.weightCast_tau]

/-! ### The orders -/

/-- The lists with red colours in a given order, by their red labels. -/
theorem mem_orderLists_map_inr {τ : List (Fin (l + 2))} (L : List (I ⊕ Fin (l + 2))) :
    L ∈ orderLists (redColours I (l + 2)) (τ.map Sum.inr) ↔ L.filterMap Sum.getRight? = τ := by
  have h : ∀ L : List (I ⊕ Fin (l + 2)), RedCut.redPart (redColours I (l + 2)) L =
      (L.filterMap Sum.getRight?).map Sum.inr := fun L => by
    induction L with
    | nil => rfl
    | cons c L ih => rcases c with i | m <;> simp [RedCut.redPart, redColours] at ih ⊢ <;> exact ih
  show RedCut.redPart _ L = _ ↔ _
  rw [h, (List.map_injective_iff.2 Sum.inr_injective).eq_iff]

/-- Renaming red colours renames the labels. -/
theorem filterMap_getRight_map {α β : Type*} (F : I ⊕ α → I ⊕ β) (f : α → β)
    (hl : ∀ i, F (Sum.inl i) = Sum.inl i) (hr : ∀ a, F (Sum.inr a) = Sum.inr (f a))
    (L : List (I ⊕ α)) :
    (L.map F).filterMap Sum.getRight? = (L.filterMap Sum.getRight?).map f := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    rcases c with i | m
    · simp [List.filterMap_cons, hl, ih]
    · simp [hr, ih]

/-- The idempotent of an order goes to that of the triples, when the order reads as the numbers. -/
theorem map_orderIdem {n : ℕ} {lam : Fin n → I → ℕ} {ν : I ⊕ Fin (l + 2) →₀ ℕ} {ν₀ : I →₀ ℕ}
    (φ : KLR.KLRAlgebra (finP P Lam) ν ≃ₐ[k] RedAlgebra P lam ν₀) (f : ℕ ↪ ℕ)
    (σ : KLR.Seq ν ≃ KLR.Seq (redContent ν₀ n))
    (hφ : ∀ s, φ (KLR.e _ s) = KLR.e _ (σ s))
    (hσ : ∀ s, (σ s).1.map (strandColour I f) = s.1.map (rowColour I w))
    {τ : List (Fin (l + 2))}
    (hτ : τ.map (fun m => ((w m : Fin (l + 2)) : ℕ)) = (List.range n).map f) :
    φ (∑ s : KLR.Seq ν, if s.1 ∈ orderLists (redColours I (l + 2)) (τ.map Sum.inr)
        then KLR.e _ s else 0) = redUnit P lam ν₀ := by
  have key : ∀ s, s.1 ∈ orderLists (redColours I (l + 2)) (τ.map Sum.inr) ↔
      ∃ z : Triple ν₀ n, z.toSeq = σ s := fun s => by
    have e := congrArg (List.filterMap Sum.getRight?) (hσ s)
    rw [filterMap_getRight_map _ f (fun i => rfl) (fun a => rfl),
      filterMap_getRight_map _ (fun m => ((w m : Fin (l + 2)) : ℕ)) (fun i => rfl) fun a => rfl]
      at e
    have hinj : Function.Injective fun m => ((w m : Fin (l + 2)) : ℕ) :=
      Fin.val_injective.comp w.injective
    rw [mem_orderLists_map_inr, ← (List.map_injective_iff.2 hinj).eq_iff, hτ, ← e,
      (List.map_injective_iff.2 f.injective).eq_iff]
    constructor
    · exact fun h => exists_toSeq_eq _ (h ▸ List.pairwise_lt_range)
    · rintro ⟨z, hz⟩
      rw [← hz]
      exact (filterMap_getRight_colours 0 z.1).trans
        (by rw [z.redCount_eq, List.range_eq_range'])
  rw [map_sum, redUnit, ← σ.symm.sum_comp]
  simp only [apply_ite φ, map_zero, hφ, key, Equiv.apply_symm_apply]
  rw [← Finset.sum_filter]
  refine (Finset.sum_image (g := fun z : Triple ν₀ n => z.toSeq)
    fun _ _ _ _ h => Triple.toSeq_injective h).symm.trans (Finset.sum_congr ?_ fun _ _ => rfl)
    |>.symm
  ext t
  simp

/-- The idempotent of the ends goes to that of the triples of the box. -/
theorem boxColours_orderIdem :
    boxColours h₀ h₁ g P Lam (∑ s : KLR.Seq (endsWeight l g),
      if s.1 ∈ orderLists (redColours I (l + 2)) (endsOrder I l) then KLR.e _ s else 0) =
      redUnit P (boxLabels (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1))) g := by
  refine map_orderIdem (τ := [0, 1]) (w := w) P Lam _ (boxColour (0 : Fin (l + 1)))
    ((KLR.seqEquiv (rowColour I w) (mapDomain_endsWeight h₀ h₁ g)).trans
      (KLR.seqEquiv (strandColour I (boxColour (0 : Fin (l + 1)))) rfl).symm)
    (fun s => ?_) (fun s => ?_) ?_
  · rw [boxColours, AlgEquiv.trans_apply, colourIso_e, AlgEquiv.symm_apply_eq, Equiv.trans_apply,
      embedIso_e, Equiv.apply_symm_apply]
  · rw [← KLR.seqEquiv_val _ rfl, Equiv.trans_apply, Equiv.apply_symm_apply, KLR.seqEquiv_val]
  · simp [List.range_succ, h₀, h₁, boxColour]

/-- The idempotent of the other strands goes to that of their triples. -/
theorem restColours_orderIdem :
    restColours h₀ h₁ μ P Lam (∑ s : KLR.Seq (restWeight l μ),
      if s.1 ∈ orderLists (redColours I (l + 2)) (orderList (restEmb w)) then KLR.e _ s else 0) =
      redUnit P ((Lam ∘ ⇑w⁻¹) ∘ gapSkip (0 : Fin (l + 1))) μ := by
  rw [show orderList (I := I) (restEmb w) = ((List.finRange l).map (restEmb w)).map Sum.inr by
    rw [orderList, List.map_map]; rfl]
  refine map_orderIdem (w := w) P Lam _ (restColour (0 : Fin (l + 1)))
    ((KLR.seqEquiv (rowColour I w) (mapDomain_restWeight h₀ h₁ μ)).trans
      (KLR.seqEquiv (strandColour I (restColour (0 : Fin (l + 1)))) rfl).symm)
    (fun s => ?_) (fun s => ?_) ?_
  · rw [restColours, AlgEquiv.trans_apply, colourIso_e, AlgEquiv.symm_apply_eq, Equiv.trans_apply,
      embedIso_e, Equiv.apply_symm_apply]
  · rw [← KLR.seqEquiv_val _ rfl, Equiv.trans_apply, Equiv.apply_symm_apply, KLR.seqEquiv_val]
  · rw [← List.map_coe_finRange_eq_range, List.map_map, List.map_map]
    refine List.map_congr_left fun m _ => ?_
    show ((w (restEmb w m) : Fin (l + 2)) : ℕ) = _
    rw [val_apply_restEmb]
    rfl

/-- **The idempotent of the whole order goes to that of the triples.** -/
theorem fullColours_orderIdem :
    fullColours h₀ h₁ μ g P Lam (∑ s : KLR.Seq (endsWeight l g + restWeight l μ),
      if s.1 ∈ orderLists (redColours I (l + 2)) (endsOrder I l ++ orderList (restEmb w))
      then KLR.e _ s else 0) = redUnit P (Lam ∘ ⇑w⁻¹) (μ + g) := by
  rw [← orderList_inv h₀ h₁,
    show orderList (I := I) (w⁻¹).toEmbedding = ((List.finRange (l + 2)).map ⇑w⁻¹).map Sum.inr by
      rw [orderList, List.map_map]; rfl]
  refine map_orderIdem (w := w) P Lam _ (Function.Embedding.refl ℕ)
    (KLR.seqEquiv (rowColour I w) (mapDomain_fullWeight h₀ h₁ μ g))
    (fun s => colourIso_e _ _ s) (fun s => ?_) ?_
  · rw [KLR.seqEquiv_val, show ⇑(strandColour I (Function.Embedding.refl ℕ)) = id from
      funext fun c => by rcases c with i | m <;> rfl, List.map_id]
  · rw [List.map_map]
    refine Eq.trans ?_ (List.map_id _).symm
    rw [← List.map_coe_finRange_eq_range]
    exact List.map_congr_left fun m _ => congrArg Fin.val (w.apply_symm_apply m)

end FloerLinks.Webster.CupFirst

end
