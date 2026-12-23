import Canon.FoamCategories.Webster.Proofs.RedKLR.Violated

/-!
# The block of the extended KLR algebra that carries the tensor product algebras

Modulo the red dots and what begins with a black colour, the KLR algebra of the extended datum has
an idempotent for every order of the red colours. Its corner is the tensor product algebra of the
labels in that order, and changing the order carries these idempotents to one another.

## Main definitions

* `FloerLinks.Webster.RedStrip.CutBlock`: the quotient.
* `FloerLinks.Webster.RedStrip.blockUnit`: the idempotent of an order.
* `FloerLinks.Webster.RedStrip.blockIso`: the change of order.
* `FloerLinks.Webster.RedStrip.blockCornerEquiv`: the corner of an order is `T^lam`.

## Main statements

* `FloerLinks.Webster.RedStrip.blockIso_blockIso`: changes of order compose.
* `FloerLinks.Webster.RedStrip.blockIso_blockUnit`: they carry orders to orders.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedStrip

universe u v

open Canon.Stendhal (Triple RedAlgebra redIdeal redQuotientMap redUnit extParams redContent
  redEmbedding blackFirst)
open RedKLR
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  (P : Canon.KLRParameters D k) {l : ℕ} (lam : Fin l → I → ℕ) (μ : I →₀ ℕ)

/-- What begins with a black colour, as an ideal modulo red dots. -/
def blackFirstIdeal : Ideal (RedAlgebra P lam μ ⧸ redIdeal P lam μ) where
  carrier := blackFirstImage P lam μ
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' a _ h := mul_left_mem_blackFirstImage h a

instance : (blackFirstIdeal P lam μ).IsTwoSided :=
  ⟨fun b h => mul_right_mem_blackFirstImage h b⟩

variable {P lam μ} in
/-- Its elements. -/
theorem mem_blackFirstIdeal {y : RedAlgebra P lam μ ⧸ redIdeal P lam μ} :
    y ∈ blackFirstIdeal P lam μ ↔ y ∈ blackFirstImage P lam μ :=
  Iff.rfl

/-- The KLR algebra of the extended datum modulo red dots and black first colours. -/
abbrev CutBlock : Type (max u v) :=
  (RedAlgebra P lam μ ⧸ redIdeal P lam μ) ⧸ blackFirstIdeal P lam μ

/-- The quotient map. -/
def blockMap : RedAlgebra P lam μ ⧸ redIdeal P lam μ →ₐ[k] CutBlock P lam μ :=
  Ideal.Quotient.mkₐ k (blackFirstIdeal P lam μ)

variable {P lam μ}

/-- The quotient map is onto. -/
theorem blockMap_surjective : Function.Surjective (blockMap P lam μ) :=
  Ideal.Quotient.mkₐ_surjective k _

/-- Its kernel. -/
theorem blockMap_eq_zero {y : RedAlgebra P lam μ ⧸ redIdeal P lam μ} :
    blockMap P lam μ y = 0 ↔ y ∈ blackFirstImage P lam μ :=
  Ideal.Quotient.eq_zero_iff_mem

/-! ### Changing the order -/

variable (w : Equiv.Perm (Fin l))

/-- The change of order keeps what begins with a black colour. -/
theorem orderQuotientIso_mem_blackFirstImage
    {y : RedAlgebra P (lam ∘ ⇑w⁻¹) μ ⧸ redIdeal P (lam ∘ ⇑w⁻¹) μ} :
    orderQuotientIso P lam μ w y ∈ blackFirstImage P lam μ ↔
      y ∈ blackFirstImage P (lam ∘ ⇑w⁻¹) μ := by
  have hcolour : ∀ {f : Canon.KLR.Seq (redContent μ l)} {c : I},
      (Canon.KLR.seqMap (orderColour I w) (mapDomain_redContent μ w) f).1.head? =
          some (Sum.inl c) ↔ f.1.head? = some (Sum.inl c) := by
    intro f c
    show (f.1.map _).head? = _ ↔ _
    rcases f.1 with _ | ⟨a, L⟩
    · simp
    · rcases a with a | a <;> simp [orderColour]
  have hgen : ∀ {f : Canon.KLR.Seq (redContent μ l)} {c : I}, f.1.head? = some (Sum.inl c) ↔
      ∃ L, f.1 = Sum.inl c :: L := fun {f c} => by
    rcases f.1 with _ | ⟨a, L⟩ <;> simp
  have key : (blackFirst P (lam ∘ ⇑w⁻¹) μ).map (orderIso P lam μ w).toLinearMap =
      blackFirst P lam μ := by
    rw [blackFirst, blackFirst, Submodule.map_span]
    refine congrArg _ (Set.ext fun z => ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨a, b, f, c, L, hf, rfl⟩, rfl⟩
      obtain ⟨L', hL'⟩ := hgen.1 (hcolour.2 (hgen.2 ⟨L, hf⟩))
      exact ⟨orderIso P lam μ w a, orderIso P lam μ w b, _, c, L', hL', by
        rw [AlgEquiv.toLinearMap_apply, map_mul, map_mul, orderIso_e]⟩
    · rintro ⟨a, b, f, c, L, hf, rfl⟩
      obtain ⟨f', rfl⟩ :=
        (Canon.KLR.seqMap_bijective (orderColour I w) (mapDomain_redContent μ w)).2 f
      obtain ⟨L', hL'⟩ := hgen.1 (hcolour.1 (hgen.2 ⟨L, hf⟩))
      refine ⟨(orderIso P lam μ w).symm a * Canon.KLR.e _ f' * (orderIso P lam μ w).symm b,
        ⟨_, _, f', c, L', hL', rfl⟩, ?_⟩
      rw [AlgEquiv.toLinearMap_apply, map_mul, map_mul, orderIso_e, AlgEquiv.apply_symm_apply,
        AlgEquiv.apply_symm_apply]
  constructor
  · rintro ⟨r, hr, he⟩
    rw [← key] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    exact ⟨r', hr', (orderQuotientIso P lam μ w).injective he⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, key ▸ Submodule.mem_map_of_mem hr, (orderQuotientIso_mk P lam μ w r).symm⟩

/-- The ideals of black first colours go to one another. -/
theorem map_blackFirstIdeal :
    blackFirstIdeal P lam μ = (blackFirstIdeal P (lam ∘ ⇑w⁻¹) μ).map
      (orderQuotientIso P lam μ w :
        (RedAlgebra P (lam ∘ ⇑w⁻¹) μ ⧸ redIdeal P (lam ∘ ⇑w⁻¹) μ) →+*
          RedAlgebra P lam μ ⧸ redIdeal P lam μ) := by
  refine le_antisymm (fun y hy => ?_) (Ideal.map_le_iff_le_comap.2 fun y hy => ?_)
  · obtain ⟨y, rfl⟩ := (orderQuotientIso P lam μ w).surjective y
    rw [mem_blackFirstIdeal, orderQuotientIso_mem_blackFirstImage] at hy
    exact Ideal.mem_map_of_mem _ (mem_blackFirstIdeal.2 hy)
  · rw [Ideal.mem_comap, mem_blackFirstIdeal]
    exact (orderQuotientIso_mem_blackFirstImage w).2 (mem_blackFirstIdeal.1 hy)

variable (P lam μ) in
/-- The change of order on the block. -/
def blockIso : CutBlock P (lam ∘ ⇑w⁻¹) μ ≃ₐ[k] CutBlock P lam μ :=
  Ideal.quotientEquivAlg (blackFirstIdeal P (lam ∘ ⇑w⁻¹) μ) (blackFirstIdeal P lam μ)
    (orderQuotientIso P lam μ w) (map_blackFirstIdeal w)

/-- The change of order on a class. -/
theorem blockIso_blockMap
    (y : RedAlgebra P (lam ∘ ⇑w⁻¹) μ ⧸ redIdeal P (lam ∘ ⇑w⁻¹) μ) :
    blockIso P lam μ w (blockMap P _ μ y) = blockMap P lam μ (orderQuotientIso P lam μ w y) :=
  rfl

/-- The colours of two changes of order compose. -/
theorem orderColour_orderColour (σ τ : Equiv.Perm (Fin l)) (c : I ⊕ ℕ) :
    orderColour I σ (orderColour I τ c) = orderColour I (τ * σ) c := by
  rcases c with c | c
  · rfl
  show (Sum.inr (labelPerm σ (labelPerm τ c)) : I ⊕ ℕ) = Sum.inr (labelPerm (τ * σ) c)
  by_cases h : c < l
  · rw [show c = ((⟨c, h⟩ : Fin l) : ℕ) from rfl, labelPerm_val, labelPerm_val,
      labelPerm_val]
    rfl
  · rw [labelPerm_of_le τ (not_lt.1 h), labelPerm_of_le σ (not_lt.1 h),
      labelPerm_of_le _ (not_lt.1 h)]

/-- The sequences of two changes of order compose. -/
theorem seqMap_orderSeq (σ τ : Equiv.Perm (Fin l)) (z : Triple μ l) :
    Canon.KLR.seqMap (orderColour I σ) (mapDomain_redContent μ σ) (orderSeq μ τ z) =
      orderSeq μ (τ * σ) z :=
  Canon.KLR.Seq.ext <| by
    show ((orderSeq μ τ z).1).map _ = _
    rw [orderSeq_val, orderSeq_val, List.map_map]
    exact List.map_congr_left fun c _ => orderColour_orderColour σ τ c

/-- **Changes of order compose.** -/
theorem blockIso_blockIso (σ τ : Equiv.Perm (Fin l))
    (y : CutBlock P ((lam ∘ ⇑σ⁻¹) ∘ ⇑τ⁻¹) μ) :
    blockIso P lam μ σ (blockIso P (lam ∘ ⇑σ⁻¹) μ τ y) =
      blockIso P lam μ (τ * σ) y := by
  obtain ⟨y, rfl⟩ := blockMap_surjective y
  obtain ⟨r, rfl⟩ :=
    Ideal.Quotient.mkₐ_surjective k (redIdeal P ((lam ∘ ⇑σ⁻¹) ∘ ⇑τ⁻¹) μ) y
  refine congrArg (blockMap P lam μ) (congrArg (redQuotientMap P lam μ) ?_)
  refine DFunLike.congr_fun (Canon.KLR.algHom_ext
    (f := ((orderIso P lam μ σ).toAlgHom.comp (orderIso P (lam ∘ ⇑σ⁻¹) μ τ).toAlgHom))
    (g := (orderIso P lam μ (τ * σ)).toAlgHom)
    (fun s => ?_) (fun a => ?_) fun a => ?_) r
  · show orderIso P lam μ σ (orderIso P _ μ τ _) = _
    rw [orderIso_e, orderIso_e]
    refine ((orderIso_e P lam μ (τ * σ) s).trans (congrArg _ (Canon.KLR.Seq.ext ?_))).symm
    show s.1.map _ = (s.1.map _).map _
    rw [List.map_map]
    exact List.map_congr_left fun c _ => (orderColour_orderColour σ τ c).symm
  · show orderIso P lam μ σ (orderIso P _ μ τ _) = _
    rw [orderIso_x, orderIso_x]
    exact (orderIso_x P lam μ (τ * σ) a).symm
  · show orderIso P lam μ σ (orderIso P _ μ τ _) = _
    rw [orderIso_tau, orderIso_tau]
    exact (orderIso_tau P lam μ (τ * σ) a).symm

variable (P lam μ) in
/-- The idempotent of the order `w`. -/
def blockUnit : CutBlock P lam μ := blockMap P lam μ (orderUnit P lam μ w)

/-- It is idempotent. -/
theorem isIdempotentElem_blockUnit : IsIdempotentElem (blockUnit P lam μ w) := by
  rw [IsIdempotentElem, blockUnit, ← map_mul, orderUnit_mul_orderUnit]

/-- In the order of the labels it is the idempotent of the triples. -/
theorem orderUnit_one :
    orderUnit P lam μ (1 : Equiv.Perm (Fin l)) = redQuotientMap P lam μ (redUnit P lam μ) := by
  refine congrArg _ (Finset.sum_congr rfl fun z _ => congrArg _ (Canon.KLR.Seq.ext ?_))
  rw [orderSeq_val]
  refine (List.map_congr_left fun c _ => ?_).trans (List.map_id _)
  rcases c with c | c
  · rfl
  show (Sum.inr (labelPerm 1 c) : I ⊕ ℕ) = Sum.inr c
  by_cases h : c < l
  · exact congrArg Sum.inr (labelPerm_val 1 ⟨c, h⟩)
  · exact congrArg Sum.inr (labelPerm_of_le 1 (not_lt.1 h))

/-- **The change of order carries orders to orders.** -/
theorem blockIso_blockUnit (σ τ : Equiv.Perm (Fin l)) :
    blockIso P lam μ σ (blockUnit P (lam ∘ ⇑σ⁻¹) μ τ) =
      blockUnit P lam μ (τ * σ) := by
  rw [blockUnit, blockIso_blockMap, blockUnit, orderUnit, orderUnit, orderQuotientIso_mk, map_sum]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun z _ => ?_))
  rw [orderIso_e, seqMap_orderSeq]

/-! ### The corner of an order -/

variable (P lam μ) in
/-- The algebra of Stendhal diagrams of the permuted labels into the corner of the order. -/
def blockHom : Canon.StendhalAlgebra P (lam ∘ ⇑w⁻¹) μ →ₐ[k]
    (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) w).Corner :=
  AlgHom.ofLinearMap
    { toFun := fun y => IsIdempotentElem.Corner.mk' _
        (blockMap P lam μ (orderEmbedding P lam μ w y))
      map_add' := fun y z => IsIdempotentElem.Corner.val_injective (by
        simp [mul_add, add_mul])
      map_smul' := fun c y => IsIdempotentElem.Corner.val_injective (by simp) }
    (IsIdempotentElem.Corner.val_injective <| by
      show _ * blockMap P lam μ (orderEmbedding P lam μ w 1) * _ = blockUnit P lam μ w
      rw [orderEmbedding_one, ← blockUnit, (isIdempotentElem_blockUnit w).eq,
        (isIdempotentElem_blockUnit w).eq])
    fun y z => IsIdempotentElem.Corner.val_injective <| by
      show _ * blockMap P lam μ (orderEmbedding P lam μ w (y * z)) * _ = _ * _ * _ * (_ * _ * _)
      simp only [blockUnit, ← map_mul, ← orderEmbedding_one, ← orderEmbedding_mul, one_mul,
        mul_one]

/-- The value of the map. -/
theorem val_blockHom (y : Canon.StendhalAlgebra P (lam ∘ ⇑w⁻¹) μ) :
    (blockHom P lam μ w y).val = blockMap P lam μ (orderEmbedding P lam μ w y) := by
  show _ * blockMap P lam μ (orderEmbedding P lam μ w y) * _ = _
  simp only [blockUnit, ← map_mul, ← orderEmbedding_one, ← orderEmbedding_mul, one_mul,
    mul_one]

/-- Violated triples vanish. -/
theorem blockHom_e_eq_zero {z : Triple μ l} (hz : z.IsViolated) :
    blockHom P lam μ w (Canon.StendhalAlgebra.e P (lam ∘ ⇑w⁻¹) z) = 0 := by
  obtain ⟨c, L, hL⟩ := exists_orderSeq_eq_inl_cons w hz
  refine IsIdempotentElem.Corner.val_injective ?_
  rw [val_blockHom, orderEmbedding_e, IsIdempotentElem.Corner.val_zero]
  exact blockMap_eq_zero.2 ⟨_, Submodule.subset_span
    ⟨1, 1, _, c, L, hL, by rw [one_mul, mul_one]⟩, rfl⟩

variable (P lam μ) in
/-- The tensor product algebra of the permuted labels into the corner of the order. -/
def blockCornerHom : Canon.TensorProductAlgebra P (lam ∘ ⇑w⁻¹) μ →ₐ[k]
    (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) w).Corner :=
  Canon.TensorProductAlgebra.descend (blockHom P lam μ w) fun _ => blockHom_e_eq_zero w

/-- The value of a diagram. -/
theorem val_blockCornerHom (y : Canon.StendhalAlgebra P (lam ∘ ⇑w⁻¹) μ) :
    (blockCornerHom P lam μ w (Canon.TensorProductAlgebra.ofStendhal P _ μ y)).val =
      blockMap P lam μ (orderEmbedding P lam μ w y) := by
  rw [blockCornerHom, Canon.TensorProductAlgebra.descend_ofStendhal, val_blockHom]

/-- It is one to one and onto. -/
theorem blockCornerHom_bijective : Function.Bijective (blockCornerHom P lam μ w) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨t, rfl⟩ := Canon.TensorProductAlgebra.ofStendhal_surjective P _ x
    have h := congrArg IsIdempotentElem.Corner.val hx
    rw [val_blockCornerHom, IsIdempotentElem.Corner.val_zero, blockMap_eq_zero,
      orderEmbedding_apply, orderQuotientIso_mem_blackFirstImage] at h
    obtain ⟨r, hr, hrt⟩ := h
    have h1 := Canon.Stendhal.cornerMap_eq_zero_of_mem_blackFirst hr
    refine (Canon.Stendhal.cornerMap_eq_of_val ?_).symm.trans h1
    rw [map_mul, map_mul, show redQuotientMap P _ μ r = _ from hrt,
      IsIdempotentElem.Corner.mul_val, IsIdempotentElem.Corner.val_mul_self]
  · intro c
    obtain ⟨r, hr⟩ := blockMap_surjective c.val
    obtain ⟨t, ht⟩ := exists_orderEmbedding_eq (w := w) r
    refine ⟨Canon.TensorProductAlgebra.ofStendhal P _ μ t,
      IsIdempotentElem.Corner.val_injective ?_⟩
    rw [val_blockCornerHom, ht, map_mul, map_mul, hr, ← blockUnit,
      IsIdempotentElem.Corner.mul_val, IsIdempotentElem.Corner.val_mul_self]

variable (P lam μ) in
/-- **The corner of an order is the tensor product algebra of the labels in that order.** -/
def blockCornerEquiv : Canon.TensorProductAlgebra P (lam ∘ ⇑w⁻¹) μ ≃ₐ[k]
    (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) w).Corner :=
  AlgEquiv.ofBijective (blockCornerHom P lam μ w) (blockCornerHom_bijective w)

/-- The value of a diagram under the isomorphism. -/
theorem val_blockCornerEquiv (y : Canon.StendhalAlgebra P (lam ∘ ⇑w⁻¹) μ) :
    (blockCornerEquiv P lam μ w (Canon.TensorProductAlgebra.ofStendhal P _ μ y)).val =
      blockMap P lam μ (orderEmbedding P lam μ w y) :=
  val_blockCornerHom w y

end FloerLinks.Webster.RedStrip

end
