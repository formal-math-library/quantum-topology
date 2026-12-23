import Canon.Lemmas.FareySet.Holonomy
import Canon.Lemmas.FareySet.SurfaceFeed

/-!
# The relations of diagonal exchanges from the closed gons

The relations of diagonal exchanges follow from naturality under re-indexing, the inverse of an
exchange, and two closed sequences of exchanges in alternating edges `a`, `b`: four of them when
the signed adjacency at `(a, b)` vanishes, five when it is `±1`, the latter ending at the
transposition of the two indices.

## Main results

* `FareySet.IdealTriangulation.flipRelations_of_gons`.
-/

open CategoryTheory

namespace FareySet

namespace IdealTriangulation

universe u₁ u₂ u₃ v w

variable {S : Type*} [TopologicalSpace S] {G : Type u₁} {C : Type u₂} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type u₃} [DecidableEq ι]
  {𝒞 : Type v} [Category.{w} 𝒞] {ob : IdealTriangulation G p cusp ι → 𝒞}
  {flip : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i → (ob T ≅ ob T')}
  {re : ∀ (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι), T' = T.reindex α →
    (ob T ≅ ob T')}

omit [IsFareyAction G C] in
/-- **The relations from the gons.** -/
theorem flipRelations_of_gons
    (htrans : ∀ (T T' T'' : IdealTriangulation G p cusp ι) (α β : Equiv.Perm ι)
      (h : T' = T.reindex α) (h' : T'' = T'.reindex β) (h'' : T'' = T.reindex (α * β)),
      re T T' α h ≪≫ re T' T'' β h' = re T T'' (α * β) h'')
    (hsymm : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (h : T.IsFlip T' i)
      (h' : T'.IsFlip T i), flip T T' i h ≪≫ flip T' T i h' = Iso.refl _)
    (hnat : ∀ (T T' U U' : IdealTriangulation G p cusp ι) (i : ι) (α : Equiv.Perm ι)
      (h : T.IsFlip T' i) (hU : U = T.reindex α) (hU' : U' = T'.reindex α)
      (h' : U.IsFlip U' (α.symm i)),
      re T U α hU ≪≫ flip U U' (α.symm i) h' = flip T T' i h ≪≫ re T' U' α hU')
    (h4 : ∀ (T U₁ U₂ U₃ : IdealTriangulation G p cusp ι) (a b : ι) (h₁ : T.IsFlip U₁ a)
      (h₂ : U₁.IsFlip U₂ b) (h₃ : U₂.IsFlip U₃ a) (h₄ : U₃.IsFlip T b), a ≠ b →
      T.signedAdjacency a b = 0 → T.signedAdjacency b a = 0 →
      flip _ _ _ h₁ ≪≫ flip _ _ _ h₂ ≪≫ flip _ _ _ h₃ ≪≫ flip _ _ _ h₄ = Iso.refl _)
    (h5 : ∀ (T U₁ U₂ U₃ U₄ U₅ : IdealTriangulation G p cusp ι) (a b : ι) (h₁ : T.IsFlip U₁ a)
      (h₂ : U₁.IsFlip U₂ b) (h₃ : U₂.IsFlip U₃ a) (h₄ : U₃.IsFlip U₄ b) (h₅ : U₄.IsFlip U₅ a)
      (hU : U₅ = T.reindex (Equiv.swap a b)), a ≠ b →
      (T.signedAdjacency a b = 1 ∧ T.signedAdjacency b a = -1) ∨
        (T.signedAdjacency a b = -1 ∧ T.signedAdjacency b a = 1) →
      flip _ _ _ h₁ ≪≫ flip _ _ _ h₂ ≪≫ flip _ _ _ h₃ ≪≫ flip _ _ _ h₄ ≪≫ flip _ _ _ h₅ =
        re T U₅ _ hU) :
    FlipRelations ob flip re where
  re_trans := htrans
  flip_symm := hsymm
  flip_reindex := hnat
  flip_distant T T₁ T₂ T₁₂ i k h₁ h₂ h₁₂ h₂₁ hne hd := by
    obtain ⟨e, e'⟩ := signedAdjacency_of_distant h₂ h₁ hd
    have := h4 T T₂ T₁₂ T₁ i k h₂ h₂₁ h₁₂.symm h₁.symm hne.symm e e'
    have hA : (flip T T₁ k h₁ ≪≫ flip T₁ T₁₂ i h₁₂) ≪≫
        flip T₁₂ T₁ i h₁₂.symm ≪≫ flip T₁ T k h₁.symm = Iso.refl _ := by
      rw [Iso.trans_assoc, ← Iso.trans_assoc (flip T₁ T₁₂ i h₁₂), hsymm, Iso.refl_trans, hsymm]
    have key : (flip T T₂ i h₂ ≪≫ flip T₂ T₁₂ k h₂₁) ≪≫
        flip T₁₂ T₁ i h₁₂.symm ≪≫ flip T₁ T k h₁.symm = Iso.refl _ := by
      rw [Iso.trans_assoc]
      exact this
    refine Iso.ext ?_
    have := congrArg Iso.hom (hA.trans key.symm)
    rw [Iso.trans_hom, Iso.trans_hom _ (_ ≪≫ _)] at this
    exact (cancel_mono _).mp this
  flip_pentagon T T₁ T₂ T₂₁ P P' i k p₁ p₂ p₃ p₄ p₅ h₁ h₂ h₁₂ h₂₁ hP h₃ hne hp := by
    set σ := Equiv.swap i k with hσ
    have e : ∀ {l l' : ι}, σ l = l' → σ.symm l = l' := fun h => by rwa [hσ, Equiv.symm_swap]
    have h₄ : P'.IsFlip (T₁.reindex σ) k := by
      have := h₁₂.symm.reindex σ
      rwa [e (Equiv.swap_apply_left i k), ← hP] at this
    have h₅ : (T₁.reindex σ).IsFlip (T.reindex σ) i := by
      have := h₁.symm.reindex σ
      rwa [e (Equiv.swap_apply_right i k)] at this
    have H := h5 T T₂ T₂₁ P' (T₁.reindex σ) (T.reindex σ) i k h₂ h₂₁ h₃ h₄ h₅ rfl hne.symm
      (signedAdjacency_of_pentagon h₂ h₁ hp)
    have n₁ : re P P' σ hP ≪≫ flip P' _ k h₄ =
        flip P T₁ i h₁₂.symm ≪≫ re T₁ _ σ rfl := by
      have key : ∀ {l : ι} (hl : P'.IsFlip (T₁.reindex σ) l), σ.symm i = l →
          re P P' σ hP ≪≫ flip P' _ l hl = flip P T₁ i h₁₂.symm ≪≫ re T₁ _ σ rfl := by
        rintro l hl rfl
        exact hnat P T₁ P' _ i σ h₁₂.symm hP rfl hl
      exact key h₄ (e (Equiv.swap_apply_left i k))
    have n₂ : re T₁ _ σ rfl ≪≫ flip (T₁.reindex σ) _ i h₅ =
        flip T₁ T k h₁.symm ≪≫ re T _ σ rfl := by
      have key : ∀ {l : ι} (hl : (T₁.reindex σ).IsFlip (T.reindex σ) l), σ.symm k = l →
          re T₁ _ σ rfl ≪≫ flip (T₁.reindex σ) _ l hl = flip T₁ T k h₁.symm ≪≫ re T _ σ rfl := by
        rintro l hl rfl
        exact hnat T₁ T _ _ k σ h₁.symm rfl rfl hl
      exact key h₅ (e (Equiv.swap_apply_right i k))
    have hA : (flip T T₁ k h₁ ≪≫ flip T₁ P i h₁₂ ≪≫ re P P' σ hP) ≪≫
        flip P' _ k h₄ ≪≫ flip (T₁.reindex σ) _ i h₅ = re T _ σ rfl := by
      simp only [Iso.trans_assoc]
      rw [← Iso.trans_assoc (re P P' σ hP), n₁, Iso.trans_assoc, n₂,
        ← Iso.trans_assoc (flip T₁ P i h₁₂), hsymm, Iso.refl_trans, ← Iso.trans_assoc, hsymm,
        Iso.refl_trans]
    have key : (flip T T₂ i h₂ ≪≫ flip T₂ T₂₁ k h₂₁ ≪≫ flip T₂₁ P' i h₃) ≪≫
        flip P' _ k h₄ ≪≫ flip (T₁.reindex σ) _ i h₅ = re T _ σ rfl := by
      simp only [Iso.trans_assoc]
      exact H
    refine Iso.ext ?_
    have := congrArg Iso.hom (hA.trans key.symm)
    rw [Iso.trans_hom, Iso.trans_hom _ (_ ≪≫ _)] at this
    exact (cancel_mono _).mp this

end IdealTriangulation

end FareySet
