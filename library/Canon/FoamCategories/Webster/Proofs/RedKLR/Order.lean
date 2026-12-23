import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Relabel
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.CornerMap

/-!
# Orders of red strands in the KLR algebra of the extended datum

In the KLR algebra in which the red strands have colours of their own, those of the labels `lam`
in their order, the diagrams with the red colours in another order form a corner for each order.
Modulo the red dots this corner is the algebra of Stendhal diagrams of the permuted labels.

## Main definitions

* `FloerLinks.Webster.RedKLR.orderSeq`: the colour sequence of a triple in an order.
* `FloerLinks.Webster.RedKLR.orderUnit`: the idempotent of an order, modulo red dots.
* `FloerLinks.Webster.RedKLR.orderEmbedding`: the map from the algebra of the permuted labels.

## Main statements

* `FloerLinks.Webster.RedKLR.orderEmbedding_injective`,
  `FloerLinks.Webster.RedKLR.exists_orderEmbedding_eq`: it is one to one onto the corner.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon Canon.Stendhal
open FreeAlgebra (ι)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}

section SameValues

variable {D' : Canon.CartanDatum I} {P : Canon.KLRParameters D k} {P' : Canon.KLRParameters D' k}

/-- Parameters with the same polynomials give the same relations. -/
theorem rel_of_eq (hQ : ∀ i j, P.Q i j = P'.Q i j) {ν : I →₀ ℕ}
    {b c : FreeAlgebra k (Canon.KLR.Gen ν)} (h : Canon.KLR.Rel P ν b c) :
    Canon.KLR.Rel P' ν b c := by
  cases h
  case e_mul_e s t => exact .e_mul_e s t
  case sum_e => exact .sum_e
  case x_out a h => exact .x_out a h
  case tau_out a h => exact .tau_out a h
  case x_mul_e a s => exact .x_mul_e a s
  case tau_mul_e a s => exact .tau_mul_e a s
  case x_mul_x a b => exact .x_mul_x a b
  case tau_mul_tau a b h => exact .tau_mul_tau a b h
  case tau_mul_x a b h h' => exact .tau_mul_x a b h h'
  case tau_mul_x_left s l₁ l₂ i j hs => exact .tau_mul_x_left s l₁ l₂ i j hs
  case x_mul_tau_left s l₁ l₂ i j hs => exact .x_mul_tau_left s l₁ l₂ i j hs
  case tau_sq s l₁ l₂ i j hs => rw [hQ]; exact .tau_sq s l₁ l₂ i j hs
  case braid s l₁ l₂ i j l hs => rw [hQ]; exact .braid s l₁ l₂ i j l hs

/-- The map between the KLR algebras of parameters with the same polynomials. -/
def valueMap (hQ : ∀ i j, P.Q i j = P'.Q i j) (ν : I →₀ ℕ) :
    Canon.KLR.KLRAlgebra P ν →ₐ[k] Canon.KLR.KLRAlgebra P' ν :=
  Canon.KLR.lift (fun g => Canon.KLR.mk P' ν (ι k g)) fun b c h => by
    have e : FreeAlgebra.lift k (fun g => Canon.KLR.mk P' ν (ι k g)) = Canon.KLR.mk P' ν :=
      FreeAlgebra.hom_ext (funext fun g => by simp)
    rw [e]
    exact Canon.KLR.mk_rel P' ν (rel_of_eq hQ h)

/-- The isomorphism of the KLR algebras of parameters with the same polynomials. -/
def valueEquiv (hQ : ∀ i j, P.Q i j = P'.Q i j) (ν : I →₀ ℕ) :
    Canon.KLR.KLRAlgebra P ν ≃ₐ[k] Canon.KLR.KLRAlgebra P' ν :=
  AlgEquiv.ofAlgHom (valueMap hQ ν) (valueMap (fun i j => (hQ i j).symm) ν)
    (Canon.KLR.algHom_ext (fun s => by simp [valueMap, Canon.KLR.e])
      (fun a => by simp [valueMap, Canon.KLR.x]) fun a => by simp [valueMap, Canon.KLR.tau])
    (Canon.KLR.algHom_ext (fun s => by simp [valueMap, Canon.KLR.e])
      (fun a => by simp [valueMap, Canon.KLR.x]) fun a => by simp [valueMap, Canon.KLR.tau])

/-- The isomorphism fixes the generators. -/
theorem valueEquiv_mk (hQ : ∀ i j, P.Q i j = P'.Q i j) {ν : I →₀ ℕ} (g : Canon.KLR.Gen ν) :
    valueEquiv hQ ν (Canon.KLR.mk P ν (ι k g)) = Canon.KLR.mk P' ν (ι k g) :=
  Canon.KLR.lift_mk _ _ g

end SameValues

variable (P : Canon.KLRParameters D k) {l : ℕ} (lam : Fin l → I → ℕ) (μ : I →₀ ℕ)
  (w : Equiv.Perm (Fin l))

/-- The permutation of the labels, as one of all natural numbers. -/
def labelPerm : Equiv.Perm ℕ :=
  Equiv.Perm.extendDomain w⁻¹ Fin.equivSubtype

/-- The value at a label. -/
theorem labelPerm_val (m : Fin l) : labelPerm w (m : ℕ) = (w⁻¹ m : Fin l) :=
  Equiv.Perm.extendDomain_apply_image _ _ m

/-- What is no label is fixed. -/
theorem labelPerm_of_le {m : ℕ} (h : l ≤ m) : labelPerm w m = m :=
  Equiv.Perm.extendDomain_apply_not_subtype _ _ (not_lt.2 h)

/-- The values of the permuted labels. -/
theorem redValue_labelPerm (m : ℕ) :
    redValue lam (labelPerm w m) = redValue (lam ∘ ⇑w⁻¹) m := by
  funext i
  by_cases h : m < l
  · obtain ⟨m, rfl⟩ : ∃ m' : Fin l, (m' : ℕ) = m := ⟨⟨m, h⟩, rfl⟩
    rw [labelPerm_val, redValue_fin rfl, redValue_fin rfl, Function.comp_apply]
  · rw [labelPerm_of_le w (by omega), redValue, redValue, dif_neg h, dif_neg h]

variable (I) in
/-- The change of colours that puts the red strands in the order `w`. -/
def orderColour : I ⊕ ℕ ↪ I ⊕ ℕ :=
  ((Equiv.refl I).sumCongr (labelPerm w)).toEmbedding

/-- The colours of the content are permuted. -/
theorem mapDomain_redContent :
    (redContent μ l).mapDomain (orderColour I w) = redContent μ l := by
  rw [redContent, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, Finsupp.mapDomain_finsetSum,
    Finset.sum_range, Finset.sum_range]
  congr 1
  refine Fintype.sum_equiv w⁻¹ _ _ fun m => ?_
  simp [orderColour, labelPerm_val]

/-- The colour sequence of a triple with the red strands in the order `w`. -/
def orderSeq (z : Triple μ l) : Canon.KLR.Seq (redContent μ l) :=
  Canon.KLR.seqMap (orderColour I w) (mapDomain_redContent μ w) z.toSeq

/-- The colours of the sequence. -/
theorem orderSeq_val (z : Triple μ l) :
    (orderSeq μ w z).1 = (colours 0 z.1).map (orderColour I w) := rfl

/-- Triples have distinct sequences. -/
theorem orderSeq_injective : Function.Injective (orderSeq μ w) :=
  (Canon.KLR.seqMap_bijective _ _).1.comp Triple.toSeq_injective

/-- The polynomials of the permuted labels are those of the permuted colours. -/
theorem extParams_Q_order (a b : I ⊕ ℕ) :
    (extParams P (lam ∘ ⇑w⁻¹)).Q a b =
      ((extParams P lam).comap (orderColour I w)).Q a b := by
  rcases a with i | m <;> rcases b with j | m' <;>
    simp [extParams, redParameters, Canon.KLRParameters.comap, orderColour, redValue_labelPerm,
      (labelPerm w).injective.eq_iff]

/-- The change of the order of the red colours, as an isomorphism. -/
def orderIso : RedAlgebra P (lam ∘ ⇑w⁻¹) μ ≃ₐ[k] RedAlgebra P lam μ :=
  (valueEquiv (extParams_Q_order P lam w) _).trans
    (Canon.KLR.relabel (extParams P lam) (orderColour I w) (mapDomain_redContent μ w))

/-- The isomorphism on the idempotent of a sequence. -/
theorem orderIso_e (s : Canon.KLR.Seq (redContent μ l)) :
    orderIso P lam μ w (Canon.KLR.e _ s) = Canon.KLR.e (extParams P lam)
      (Canon.KLR.seqMap (orderColour I w) (mapDomain_redContent μ w) s) := by
  rw [orderIso, AlgEquiv.trans_apply, Canon.KLR.e, valueEquiv_mk, Canon.KLR.relabel_mk]
  rfl

/-- The isomorphism on a dot. -/
theorem orderIso_x (a : ℕ) :
    orderIso P lam μ w (Canon.KLR.x _ _ a) = Canon.KLR.x (extParams P lam) _ a := by
  rw [orderIso, AlgEquiv.trans_apply, Canon.KLR.x, valueEquiv_mk, Canon.KLR.relabel_mk]
  rfl

/-- The isomorphism on a crossing. -/
theorem orderIso_tau (a : ℕ) :
    orderIso P lam μ w (Canon.KLR.tau _ _ a) = Canon.KLR.tau (extParams P lam) _ a := by
  rw [orderIso, AlgEquiv.trans_apply, Canon.KLR.tau, valueEquiv_mk, Canon.KLR.relabel_mk]
  rfl

/-- The isomorphism permutes the red dots. -/
theorem orderIso_redDot (m : ℕ) :
    orderIso P lam μ w (redDot P (lam ∘ ⇑w⁻¹) μ m) = redDot P lam μ (labelPerm w m) := by
  simp only [redDot, map_sum, map_mul, orderIso_e, orderIso_x]
  refine Fintype.sum_bijective _
    (Canon.KLR.seqMap_bijective (orderColour I w) (mapDomain_redContent μ w)) _ _ fun s => ?_
  refine congrArg (fun a => Canon.KLR.x (extParams P lam) _ a * _) ?_
  have key : ∀ (L : List (I ⊕ ℕ)), (L.map (orderColour I w)).idxOf (orderColour I w (Sum.inr m)) =
      L.idxOf (Sum.inr m) := by
    intro L
    induction L with
    | nil => rfl
    | cons c L ih =>
      by_cases h : c = Sum.inr m
      · simp [h]
      · simp [List.idxOf_cons_ne _ h, List.idxOf_cons_ne _ ((orderColour I w).injective.ne h), ih]
  exact (key s.1).symm

/-- The red dots go onto the red dots. -/
theorem map_redIdeal :
    redIdeal P lam μ = (redIdeal P (lam ∘ ⇑w⁻¹) μ).map
      (orderIso P lam μ w : RedAlgebra P (lam ∘ ⇑w⁻¹) μ →+* RedAlgebra P lam μ) := by
  rw [redIdeal, redIdeal, Ideal.map_span, ← Set.range_comp]
  congr 1
  refine (Function.Surjective.range_comp w⁻¹.surjective _).symm.trans (congrArg Set.range ?_)
  funext m
  exact ((orderIso_redDot P lam μ w m).trans (by rw [labelPerm_val]; rfl)).symm

/-- The isomorphism of the quotients by the red dots. -/
def orderQuotientIso : (RedAlgebra P (lam ∘ ⇑w⁻¹) μ ⧸ redIdeal P (lam ∘ ⇑w⁻¹) μ) ≃ₐ[k]
    RedAlgebra P lam μ ⧸ redIdeal P lam μ :=
  Ideal.quotientEquivAlg _ _ (orderIso P lam μ w) (map_redIdeal P lam μ w)

/-- The isomorphism of the quotients on a class. -/
theorem orderQuotientIso_mk (r : RedAlgebra P (lam ∘ ⇑w⁻¹) μ) :
    orderQuotientIso P lam μ w (redQuotientMap P (lam ∘ ⇑w⁻¹) μ r) =
      redQuotientMap P lam μ (orderIso P lam μ w r) := rfl

/-- The idempotent of the order `w`, modulo red dots. -/
def orderUnit : RedAlgebra P lam μ ⧸ redIdeal P lam μ :=
  redQuotientMap P lam μ (∑ z : Triple μ l, Canon.KLR.e (extParams P lam) (orderSeq μ w z))

/-- The map from the algebra of Stendhal diagrams of the permuted labels to the corner of the
order `w`. -/
def orderEmbedding :
    Canon.StendhalAlgebra P (lam ∘ ⇑w⁻¹) μ →ₗ[k] RedAlgebra P lam μ ⧸ redIdeal P lam μ :=
  (orderQuotientIso P lam μ w).toLinearMap ∘ₗ
    (IsIdempotentElem.Corner.inclusion k (isIdempotentElem_quotient_redUnit P (lam ∘ ⇑w⁻¹) μ) :
      RedCorner P (lam ∘ ⇑w⁻¹) μ →ₗ[k] _) ∘ₗ (redEmbedding P (lam ∘ ⇑w⁻¹) μ).toLinearMap

variable {P lam μ}

/-- The value of the map. -/
theorem orderEmbedding_apply (y : Canon.StendhalAlgebra P (lam ∘ ⇑w⁻¹) μ) :
    orderEmbedding P lam μ w y =
      orderQuotientIso P lam μ w (redEmbedding P (lam ∘ ⇑w⁻¹) μ y).val := rfl

/-- The map is multiplicative. -/
theorem orderEmbedding_mul (y z : Canon.StendhalAlgebra P (lam ∘ ⇑w⁻¹) μ) :
    orderEmbedding P lam μ w (y * z) =
      orderEmbedding P lam μ w y * orderEmbedding P lam μ w z := by
  rw [orderEmbedding_apply, map_mul, IsIdempotentElem.Corner.val_mul, map_mul]
  rfl

/-- The unit of the order is the image of the unit of triples. -/
theorem orderUnit_eq : orderUnit P lam μ w =
    orderQuotientIso P lam μ w (redQuotientMap P (lam ∘ ⇑w⁻¹) μ (redUnit P (lam ∘ ⇑w⁻¹) μ)) := by
  rw [orderQuotientIso_mk, redUnit, map_sum, orderUnit]
  exact congrArg _ (Finset.sum_congr rfl fun z _ => (orderIso_e P lam μ w z.toSeq).symm)

/-- The map sends `1` to the idempotent of the order. -/
theorem orderEmbedding_one : orderEmbedding P lam μ w 1 = orderUnit P lam μ w := by
  rw [orderEmbedding_apply, map_one, IsIdempotentElem.Corner.val_one, orderUnit_eq]

/-- The idempotent of an order is idempotent. -/
theorem orderUnit_mul_orderUnit :
    orderUnit P lam μ w * orderUnit P lam μ w = orderUnit P lam μ w := by
  rw [← orderEmbedding_one, ← orderEmbedding_mul, one_mul]

/-- The map is one to one. -/
theorem orderEmbedding_injective : Function.Injective (orderEmbedding P lam μ w) := fun _ _ h =>
  redEmbedding_injective
    (IsIdempotentElem.Corner.val_injective ((orderQuotientIso P lam μ w).injective h))

/-- Every element between the idempotents of the order is a value. -/
theorem exists_orderEmbedding_eq (r : RedAlgebra P lam μ ⧸ redIdeal P lam μ) :
    ∃ y, orderEmbedding P lam μ w y = orderUnit P lam μ w * r * orderUnit P lam μ w := by
  obtain ⟨b, rfl⟩ := (orderQuotientIso P lam μ w).surjective r
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (redIdeal P (lam ∘ ⇑w⁻¹) μ) b
  obtain ⟨t, ht⟩ := mem_embeddedImage.1 (redUnit_mul_mul_redUnit_mem b)
  exact ⟨t, by rw [orderEmbedding_apply, ht, orderUnit_eq, map_mul, map_mul, map_mul, map_mul]⟩

/-- The value of the idempotent of a triple. -/
theorem orderEmbedding_e (z : Triple μ l) :
    orderEmbedding P lam μ w (StendhalAlgebra.e P (lam ∘ ⇑w⁻¹) z) =
      redQuotientMap P lam μ (Canon.KLR.e (extParams P lam) (orderSeq μ w z)) := by
  rw [orderEmbedding_apply, redEmbedding_e, val_redGen_e, orderQuotientIso_mk, orderIso_e]
  rfl

/-- The value of a dot on a triple. -/
theorem orderEmbedding_x_mul_e (a : ℕ) (z : Triple μ l) :
    orderEmbedding P lam μ w
        (StendhalAlgebra.x P (lam ∘ ⇑w⁻¹) μ a * StendhalAlgebra.e P (lam ∘ ⇑w⁻¹) z) =
      redQuotientMap P lam μ
        (Canon.KLR.x (extParams P lam) _ a * Canon.KLR.e (extParams P lam) (orderSeq μ w z)) := by
  rw [orderEmbedding_apply, map_mul, redEmbedding_x, redEmbedding_e, (Realises.dot a).1,
    orderQuotientIso_mk, map_mul, orderIso_x, orderIso_e]
  rfl

/-- The value of a crossing not of two red strands. -/
theorem orderEmbedding_tau_mul_e {z : Triple μ l} {l₁ l₂ : List (Option I)} {p q : Option I}
    {a : ℕ} (hz : z.1 = l₁ ++ p :: q :: l₂) (ha : a = l₁.length) (h : p ≠ none ∨ q ≠ none) :
    orderEmbedding P lam μ w
        (StendhalAlgebra.tau P (lam ∘ ⇑w⁻¹) μ a * StendhalAlgebra.e P (lam ∘ ⇑w⁻¹) z) =
      redQuotientMap P lam μ
        (Canon.KLR.tau (extParams P lam) _ a * Canon.KLR.e (extParams P lam) (orderSeq μ w z)) := by
  rw [orderEmbedding_apply, map_mul, redEmbedding_tau, redEmbedding_e,
    (Realises.crossing hz ha h).1, orderQuotientIso_mk, map_mul, orderIso_tau, orderIso_e]
  rfl

end FloerLinks.Webster.RedKLR

end
