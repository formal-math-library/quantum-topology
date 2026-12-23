/-
Fading the products above and below a piece.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Enlarged

/-!
# Fading sandwiches

A piece between two products, with upright lines beside it, is the piece itself with these lines:
the heights are changed back over the disc and less and less towards a larger one.

## Main results

* `FloerLinks.EventValues.exists_relHomeomorph_sandwich`: **the fading.**
-/

noncomputable section

open FoamCat Set GlFoam

namespace FloerLinks.EventValues

open FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {Γ Γ' : PlaneWeb}

/-- **The piece between two products with lines beside it is the piece with these lines.** -/
theorem exists_relHomeomorph_sandwich {U K R Z : Set (ℝ × ℝ)} (hU : StrictConvex ℝ U)
    (hUc : IsCompact U) (hUK : U ⊆ interior K) (hR : IsCompact R)
    (hQ : U ∩ closure (webSupport Γ \ U) ⊆ R) (hZ : Disjoint Z (interior K))
    {T T₂ : LocalTerm N} {W : FoamBetween Γ Γ'} (hT : T.IsRealizedBy U W)
    (hT₂ : T₂.IsRealizedBy U (TangleMaps.sandwichFoam W)) :
    ∃ f g, IsRelHomeomorph (pieceRim Z) (T₂.support ∪ R ×ˢ Icc (0 : ℝ) 1)
      (T.support ∪ R ×ˢ Icc (0 : ℝ) 1) f g := by
  obtain ⟨δ, hδ, hband⟩ := exists_productBands W
  obtain ⟨hl₀, hl₁⟩ := sandwichLevel_ends hδ
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := exists_continuous_zero_one_of_isClosed hUc.isClosed
    isOpen_interior.isClosed_compl (disjoint_left.2 fun q hq hq' => hq' (hUK hq))
  have hW := RootValue.foamSupport_of_isRealizedBy hU hT
  have hV := RootValue.foamSupport_of_isRealizedBy hU hT₂
  rw [closure_prod_eq, closure_Icc] at hW hV
  have hTU : ∀ x ∈ T.support, x.1 ∈ U ∧ x.2 ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨fst_mem_of_mem_support hU.convex hT hx, snd_mem_of_mem W (hW.symm.subset (.inl hx))⟩
  have hT₂U : ∀ x ∈ T₂.support, x.1 ∈ U ∧ x.2 ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨fst_mem_of_mem_support hU.convex hT₂ hx, snd_mem_of_mem _ (hV.symm.subset (.inl hx))⟩
  let f : Trace.Space → Trace.Space := fun x =>
    (x.1, (1 - θ x.1) * sandwichLevel δ x.2 + θ x.1 * x.2)
  have hfc : Continuous f := by
    refine continuous_fst.prodMk ?_
    exact ((continuous_const.sub (θ.continuous.comp continuous_fst)).mul
      ((continuous_sandwichLevel δ).comp continuous_snd)).add
      ((θ.continuous.comp continuous_fst).mul continuous_snd)
  have hmono : ∀ q, StrictMono fun t => (1 - θ q) * sandwichLevel δ t + θ q * t := fun q s t h => by
    have h₁ := strictMono_sandwichLevel hδ.1 h
    rcases eq_or_lt_of_le (hθ q).1 with h₂ | h₂
    · simpa [← h₂] using h₁
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.2 (hθ q).2))
        (mul_lt_mul_of_pos_left h h₂)
  have hinj : Function.Injective f := fun x y e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [e₁] at e₂
    exact Prod.ext e₁ ((hmono y.1).injective e₂)
  have hI : ∀ x : Trace.Space, x.2 ∈ Icc (0 : ℝ) 1 → (f x).2 ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by simpa [f, hl₀] using (hmono x.1).monotone hx.1,
      by simpa [f, hl₁] using (hmono x.1).monotone hx.2⟩
  have hsurj : ∀ y : Trace.Space, y.2 ∈ Icc (0 : ℝ) 1 → ∃ t ∈ Icc (0 : ℝ) 1, f (y.1, t) = y :=
      fun y hy => by
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one
      (f := fun t => (1 - θ y.1) * sandwichLevel δ t + θ y.1 * t)
      ((continuous_const.mul (continuous_sandwichLevel δ)).add
        (continuous_const.mul continuous_id)).continuousOn
      (by simpa [hl₀, hl₁] using hy)
    exact ⟨t, ht, Prod.ext rfl e⟩
  -- over the disc the heights of the sandwich are those of the piece
  have hiff : ∀ x : Trace.Space, x.1 ∈ U → x.2 ∈ Icc (0 : ℝ) 1 →
      (x ∈ foamSupport (TangleMaps.sandwichFoam W) ↔ f x ∈ foamSupport W) := fun x hq hx => by
    rw [mem_sandwichFoam_iff hδ hband hx]
    simp [f, hθ₀ hq]
  have himage : f '' (T₂.support ∪ R ×ˢ Icc (0 : ℝ) 1) = T.support ∪ R ×ˢ Icc (0 : ℝ) 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx | hx, rfl⟩
      · obtain ⟨hq, ht⟩ := hT₂U x hx
        rcases hW.subset ((hiff x hq ht).1 (hV.symm.subset (.inl hx))) with h | h
        exacts [.inl h, .inr ⟨hQ ⟨hq, h.1⟩, hI x ht⟩]
      · exact .inr ⟨hx.1, hI x hx.2⟩
    · rintro y (hy | hy)
      · obtain ⟨hq, ht⟩ := hTU y hy
        obtain ⟨t, ht', e⟩ := hsurj y ht
        refine ⟨(y.1, t), ?_, e⟩
        rcases hV.subset ((hiff (y.1, t) hq ht').2 (e.symm ▸ hW.symm.subset (.inl hy))) with h | h
        exacts [.inl h, .inr ⟨hQ ⟨hq, h.1⟩, ht'⟩]
      · obtain ⟨t, ht', e⟩ := hsurj y hy.2
        exact ⟨(y.1, t), .inr ⟨hy.1, ht'⟩, e⟩
  have hcompact : IsCompact (T₂.support ∪ R ×ˢ Icc (0 : ℝ) 1) :=
    ((hUc.prod isCompact_Icc).of_isClosed_subset (isClosed_support_of_isRealizedBy hT₂) hT₂U).union
      (hR.prod isCompact_Icc)
  have hfix : ∀ x ∈ pieceRim Z, f x = x := by
    rintro ⟨q, t⟩ (hq | rfl | rfl)
    · simp [f, hθ₁ (disjoint_left.1 hZ hq)]
    · simp [f, hl₀]
    · simp [f, hl₁]
  refine ⟨f, Function.invFunOn f (T₂.support ∪ R ×ˢ Icc (0 : ℝ) 1), hfc.continuousOn, ?_,
    fun x hx => himage ▸ mem_image_of_mem f hx, fun y hy => ?_, hinj.injOn.leftInvOn_invFunOn,
    fun y hy => ?_, fun x hx => hfix x hx.2, fun y ⟨hy, hrim⟩ => ?_⟩
  · rw [← himage]
    exact Jordan.continuousOn_invFunOn hcompact hfc.continuousOn hinj.injOn
  · exact Function.invFunOn_mem (by rwa [← himage] at hy)
  · exact Function.invFunOn_eq (by rwa [← himage] at hy)
  · obtain ⟨x, hx, rfl⟩ := himage.symm ▸ hy
    rw [hinj.injOn.leftInvOn_invFunOn hx, id_eq, hinj (hfix _ hrim)]

end FloerLinks.EventValues

end
