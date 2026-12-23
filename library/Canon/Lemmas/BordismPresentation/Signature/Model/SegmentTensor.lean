/-
Segment charts of tensor products.
-/
import Canon.Lemmas.Bordism.MonoidalCells
import Canon.Lemmas.Bordism.Oriented.TwoClassSum
import Canon.Lemmas.BordismPresentation.Signature.Model.SegmentChart

/-!
# Segment charts of tensor products

A disjoint union of two products is a product, and the bounding 3-manifold of a tensor product
of two 1-morphisms with segment charts has one, the ends matched summand by summand.

## Main results

* `BordismPresentation.Signature.exists_isProduct_sum`: a disjoint union of products.
* `BordismPresentation.Signature.HasSegments.tensor`: a tensor product of segment charts.
-/

open CategoryTheory Bicategory
open scoped Manifold ContDiff CategoryTheory.Prod
open Set Function Topology BordismB BordismB.CSig Bordism

noncomputable section

namespace BordismPresentation.Signature

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m}

/-- A disjoint union of two products is a product, the chart being made of the two charts; this
is stated for a bordism equal to the disjoint union. -/
theorem exists_isProduct_sum {S₁ : BordismB M N} {S₂ : BordismB M' N'}
    {f₁ : M.carrier → N.carrier} {f₂ : M'.carrier → N'.carrier}
    {c₁ : (Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S₁.carrier}
    {c₂ : (Icc (0 : ℝ) 1 × M'.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S₂.carrier}
    (h₁ : IsProduct S₁ f₁ c₁) (h₂ : IsProduct S₂ f₂ c₂) {X Y : ClosedOrientedManifold m}
    (hX : X = M.sum M') (hY : Y = N.sum N') {S : BordismB X Y} (hS : HEq S (S₁.sum S₂))
    {j₁ : S₁.carrier → S.carrier} {j₂ : S₂.carrier → S.carrier}
    (hj₁ : HEq j₁ (Sum.inl : S₁.carrier → S₁.carrier ⊕ S₂.carrier))
    (hj₂ : HEq j₂ (Sum.inr : S₂.carrier → S₁.carrier ⊕ S₂.carrier))
    {ι₁ : M.carrier → X.carrier} {ι₂ : M'.carrier → X.carrier}
    (hι₁ : HEq ι₁ (Sum.inl : M.carrier → M.carrier ⊕ M'.carrier))
    (hι₂ : HEq ι₂ (Sum.inr : M'.carrier → M.carrier ⊕ M'.carrier)) :
    ∃ (f : X.carrier → Y.carrier)
      (c : (Icc (0 : ℝ) 1 × X.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier),
      IsProduct S f c ∧ (∀ u x, c (u, ι₁ x) = j₁ (c₁ (u, x))) ∧
        (∀ u x, c (u, ι₂ x) = j₂ (c₂ (u, x))) ∧ range ι₁ ∪ range ι₂ = univ := by
  subst hX hY
  obtain rfl := eq_of_heq hS
  obtain rfl := eq_of_heq hj₁
  obtain rfl := eq_of_heq hj₂
  obtain rfl := eq_of_heq hι₁
  obtain rfl := eq_of_heq hι₂
  have hd : (Manifold.sumCollar c₁ c₂ :
      Icc (0 : ℝ) 1 × (M.sum M').carrier → S₁.carrier ⊕ S₂.carrier) =
      (Diffeomorph.prodSumDistrib (𝓡 m) (𝓡∂ 1) M.carrier M'.carrier (Icc (0 : ℝ) 1) ∞).trans
        (Diffeomorph.sumCongrModel c₁ c₂) := by
    funext q
    rcases q with ⟨u, x | x⟩ <;> rfl
  refine ⟨Sum.map f₁ f₂,
    (Diffeomorph.prodSumDistrib (𝓡 m) (𝓡∂ 1) M.carrier M'.carrier (Icc (0 : ℝ) 1) ∞).trans
      (Diffeomorph.sumCongrModel c₁ c₂),
    ⟨hd ▸ Manifold.Orientation.preserves_sumCollar h₁.1 h₂.1, fun t x u hu => ?_,
      fun t x u hu => ?_⟩, fun _ _ => rfl, fun _ _ => rfl, range_inl_union_range_inr⟩
  · rcases x with x | x
    exacts [congrArg Sum.inl (h₁.2.1 t x u hu), congrArg Sum.inr (h₂.2.1 t x u hu)]
  · rcases x with x | x
    exacts [congrArg Sum.inl (h₁.2.2 t x u hu), congrArg Sum.inr (h₂.2.2 t x u hu)]

variable {B : ComponentwiseSignatureBordismBicategory}

/-- **A tensor product of segment charts is a segment chart**, and its surface is a product. -/
theorem HasSegments.tensor {a a' b b' : B.toSymMonBicat.carrier} (f : a ⟶ a') (g : b ⟶ b')
    {φ : (B.obj a).bounding.carrier → (B.obj a').bounding.carrier}
    {φ' : (B.obj b).bounding.carrier → (B.obj b').bounding.carrier}
    (hf : HasSegments (B.hom f) φ (productLines (S := (B.hom f).bordism)))
    (hg : HasSegments (B.hom g) φ' (productLines (S := (B.hom g).bordism)))
    (pf : ∃ k c, IsProduct (B.hom f).bordism k c) (pg : ∃ k c, IsProduct (B.hom g).bordism k c)
    {Φ : (B.obj (B.toSymMonBicat.monoidal.tensorObj a b)).bounding.carrier →
      (B.obj (B.toSymMonBicat.monoidal.tensorObj a' b')).bounding.carrier}
    (hΦ₁ : ∀ p, Φ (B.boundSumInl a b p) = B.boundSumInl a' b' (φ p))
    (hΦ₂ : ∀ p, Φ (B.boundSumInr a b p) = B.boundSumInr a' b' (φ' p)) :
    HasSegments (B.hom (B.toSymMonBicat.monoidal.tensorHom f g)) Φ
        (productLines (S := (B.hom (B.toSymMonBicat.monoidal.tensorHom f g)).bordism)) ∧
      ∃ k c, IsProduct (B.hom (B.toSymMonBicat.monoidal.tensorHom f g)).bordism k c := by
  obtain ⟨k₁, c₁, hc₁⟩ := pf
  obtain ⟨k₂, c₂, hc₂⟩ := pg
  obtain ⟨ι₁, ι₂, hι₁, hι₂, hs₁, hs₂⟩ := (B.obj_tensor a b).2
  obtain ⟨hh, hh₁, hh₂⟩ := B.cells.hom_tensor f g
  obtain ⟨k, c, hc, hci₁, hci₂, hι⟩ := exists_isProduct_sum hc₁ hc₂ (B.cells.obj_tensor a b)
    (B.cells.obj_tensor a' b') hh hh₁ hh₂ hι₁ hι₂
  refine ⟨?_, k, c, hc⟩
  obtain ⟨e, e₀, e₁, hφ, -, hseg, -⟩ := hf
  obtain ⟨e', e₀', e₁', hφ', -, hseg', -⟩ := hg
  have hD := B.isTensorUnion.1 f g
  obtain ⟨⟨hs, ht⟩, -, hb, uS₁, uS₂, uI₁, uI₂, uO₁, uO₂, -⟩ := hD
  obtain ⟨⟨is₁, is₂⟩, hsc, ⟨ls₁, -⟩, ls₂, -⟩ := hs
  have cs₁ : Continuous (B.boundSumInl a b) := ls₁.contMDiff.continuous
  have cs₂ : Continuous (B.boundSumInr a b) := ls₂.contMDiff.continuous
  obtain ⟨r, hr, r₁, r₂⟩ := exists_boundingMap_of_isDisjointUnion (B.isTensorUnion.1 f g)
    (u := fun z => ((e.symm z).1, B.boundSumInl a b (e.symm z).2))
    (v := fun z => ((e'.symm z).1, B.boundSumInr a b (e'.symm z).2))
    ((continuous_fst.comp e.symm.continuous).prodMk
      (cs₁.comp (continuous_snd.comp e.symm.continuous)))
    ((continuous_fst.comp e'.symm.continuous).prodMk
      (cs₂.comp (continuous_snd.comp e'.symm.continuous)))
  have hinj : Injective r := fun x y hxy => by
    rcases hb.2.1.sup_eq_top.ge (mem_univ x) with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases hb.2.1.sup_eq_top.ge (mem_univ y) with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
      simp only [r₁, r₂, Prod.mk.injEq] at hxy
    · exact congrArg _ (e.symm.injective (Prod.ext hxy.1 (is₁ hxy.2)))
    · exact (Set.disjoint_left.1 hsc.disjoint ⟨_, rfl⟩ ⟨_, hxy.2.symm⟩).elim
    · exact (Set.disjoint_left.1 hsc.disjoint ⟨_, hxy.2.symm⟩ ⟨_, rfl⟩).elim
    · exact congrArg _ (e'.symm.injective (Prod.ext hxy.1 (is₂ hxy.2)))
  have hsurj : Surjective r := fun ⟨u, p⟩ => by
    rcases hsc.sup_eq_top.ge (mem_univ p) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨B.boundTensorInl f g (e (u, p)), by rw [r₁, e.symm_apply_apply]⟩
    · exact ⟨B.boundTensorInr f g (e' (u, p)), by rw [r₂, e'.symm_apply_apply]⟩
  set E := (hr.homeoOfEquivCompactToT2 (f := Equiv.ofBijective r ⟨hinj, hsurj⟩)).symm
  have E₁ : ∀ u p, E (u, B.boundSumInl a b p) = B.boundTensorInl f g (e (u, p)) := fun u p =>
    (Homeomorph.symm_apply_eq _).2 (show _ = r _ by rw [r₁, e.symm_apply_apply])
  have E₂ : ∀ u p, E (u, B.boundSumInr a b p) = B.boundTensorInr f g (e' (u, p)) := fun u p =>
    (Homeomorph.symm_apply_eq _).2 (show _ = r _ by rw [r₂, e'.symm_apply_apply])
  refine hasSegments_of_isProduct ?_ E ?_ ?_ hc fun u x => ?_
  · intro p
    rcases ht.2.1.sup_eq_top.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · obtain ⟨q, rfl⟩ := hφ q
      exact ⟨_, hΦ₁ q⟩
    · obtain ⟨q, rfl⟩ := hφ' q
      exact ⟨_, hΦ₂ q⟩
  · intro p
    rcases hsc.sup_eq_top.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact (E₁ 0 q).trans ((congrArg _ (e₀ q)).trans (uI₁ _ q).symm)
    · exact (E₂ 0 q).trans ((congrArg _ (e₀' q)).trans (uI₂ _ q).symm)
  · intro p
    rcases hsc.sup_eq_top.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [hΦ₁]
      exact (E₁ 1 q).trans ((congrArg _ (e₁ q)).trans (uO₁ _ (φ q)).symm)
    · rw [hΦ₂]
      exact (E₂ 1 q).trans ((congrArg _ (e₁' q)).trans (uO₂ _ (φ' q)).symm)
  · rcases hι.ge (mem_univ x) with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨v, hv⟩ := hseg _ y ((hc₁.productLines_inl_iff u y y).2 rfl)
      refine ⟨v, ?_⟩
      rw [show (B.obj (B.toSymMonBicat.monoidal.tensorObj a b)).bounding.outEnd (ι₁ y) =
        B.boundSumInl a b ((B.obj a).bounding.outEnd y) from hs₁ _ y, hci₁]
      exact (E₁ v _).trans ((congrArg _ hv).trans (uS₁ _ _).symm)
    · obtain ⟨v, hv⟩ := hseg' _ y ((hc₂.productLines_inl_iff u y y).2 rfl)
      refine ⟨v, ?_⟩
      rw [show (B.obj (B.toSymMonBicat.monoidal.tensorObj a b)).bounding.outEnd (ι₂ y) =
        B.boundSumInr a b ((B.obj b).bounding.outEnd y) from hs₂ _ y, hci₂]
      exact (E₂ v _).trans ((congrArg _ hv).trans (uS₂ _ _).symm)

end BordismPresentation.Signature

end
