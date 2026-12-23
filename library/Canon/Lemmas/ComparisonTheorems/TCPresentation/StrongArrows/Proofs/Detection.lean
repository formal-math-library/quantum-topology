/-
Symmetric monoidal functors that detect colimits also detect composite algebras.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Compatible
import Canon.InfinityCat.CutPullback
import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.EquivalentCones
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ValueCones
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.CutAxis
import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.FurtherNotions.GluedExcision.LocalizationColimits
import Canon.Lemmas.SSet.CofilteredNerve

/-!
# Symmetric monoidal functors that detect colimits

Let `U i` be symmetric monoidal functors from `q₁` to `q` that together detect colimits and
coCartesian edges.  Then `q₁` is compatible with the colimits with which `q` is, and an algebra in
`q₁` is composite if and only if its images under the functors `U i` are.

## Main definitions and results

* `InfinityCat.DetectsColimits J hU`
* `InfinityCat.DetectsColimits.isCompatibleWithColimitsOfShape`
* `InfinityCat.isComposite_iff_of_detectsColimits`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {ι : Type*} {V V₁ J : SSet.{u}} {q : V ⟶ NFin.{u}} {q₁ : V₁ ⟶ NFin.{u}}
  {U : ι → (V₁ ⟶ V)} (hU : ∀ i, U i ≫ q = q₁)

variable (J) in
/-- The maps `U i` over the nerve of the pointed finite sets *detect colimits* of shape `J` if a
cocone in the underlying infinity-category of `q₁` is a colimit cocone if and only if its images are
colimit cocones. -/
def DetectsColimits : Prop :=
  ∀ (h : J ⊗ Δ[1] ⟶ (underlying q₁ : SSet.{u})) (x : _), ι₁ ≫ h = SSet.const x →
    (IsColimitCocone h x ↔ ∀ i, IsColimitCocone (h ≫ fibreMap (U i) (hU i) (NFin.pt 1))
      ((fibreMap (U i) (hU i) (NFin.pt 1)).app _ x))

variable {hU}

/-- A symmetric monoidal infinity-category with symmetric monoidal functors that together detect
the colimits of a shape is compatible with these colimits. -/
theorem DetectsColimits.isCompatibleWithColimitsOfShape (hd : DetectsColimits J hU)
    (hq : IsSymmetricMonoidal q) (hq₁ : IsSymmetricMonoidal q₁)
    (hUc : ∀ i e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q ((U i).app _ e))
    (hJ : HasColimitsOfShape J (underlying q₁ : SSet.{u}))
    (h : IsCompatibleWithColimitsOfShape J (𝟙 NFin.{u}) q) :
    IsCompatibleWithColimitsOfShape J (𝟙 NFin.{u}) q₁ := by
  refine (isCompatibleWithColimitsOfShape_id_iff J _).2 ⟨hJ, fun n i V G hG c x hc => ?_⟩
  refine (hd _ _ (ι₁_comp_comp_eq_const G hc.choose)).2 fun j => ?_
  have hj := (hd _ _ hc.choose).1 hc j
  clear hd
  obtain rfl := hU j
  obtain ⟨G₀, hG₀, e⟩ := exists_isTensorFunctor_fibreComp hq₁ (hUc j) hG
  have : InnerFibration q := hq.1.1
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q _
  have h₃ := ((isCompatibleWithColimitsOfShape_id_iff J q).1 h).2 n i _ _ hG₀ _ _ hj
  rw [Category.assoc] at h₃
  have h₄ := (isColimitCocone_comp_iff_of_areNaturallyEquivalent e hc.choose).1 h₃
  rw [← Category.assoc] at h₄
  exact h₄

open ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {C C₁ : SSet.{u}} {p : C ⟶ NDelta.{u} n} {t : C ⟶ V} {p₁ : C₁ ⟶ NDelta.{u} n}
  {t₁ : C₁ ⟶ V₁} {I : Fin n → SimplexCategory}

section

variable {U : V₁ ⟶ V} (hq : IsCoCartesianFibration q) (hq₁ : IsCoCartesianFibration q₁)
  (hUc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q (U.app _ e)) (ht : IsCutPullback q p t)
  (ht₁ : IsCutPullback q₁ p₁ t₁) {W : C₁ ⟶ C} (hWt : W ≫ t = t₁ ≫ U) (hWp : W ≫ p = p₁)
include hq hq₁ hUc ht ht₁ hWt

/-- The functor between infinity-categories with `n` tensor products that comes from a symmetric
monoidal functor keeps coCartesian edges. -/
theorem isCoCartesianEdge_app_of_isCutPullback {e : C₁ _⦋1⦌} (he : IsCoCartesianEdge p₁ e) :
    IsCoCartesianEdge p (W.app _ e) := by
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq ht _).1 ?_
  exact (congrArg (fun φ => IsCoCartesianEdge q (φ.app _ e)) hWt).mpr
    (hUc _ (hq₁.isCoCartesianEdge_app_of_isPullback ht₁ he))

/-- The functor that comes from a symmetric monoidal functor keeps the factorisation of the cone of
the values of an algebra. -/
theorem factorsThrough_comp_fibreMap {K : SSet.{u}} {g : K ⊗ Δ[1] ⟶ C₁} {k}
    (H : FactorsThrough p₁ g k) :
    FactorsThrough p (g ≫ W) (k ≫ fibreMap W hWp (NDelta.corolla n)) := by
  obtain ⟨G, h₁, h₂, h₀⟩ := H
  refine ⟨G ≫ W, by rw [reassoc_of% h₁], fun k => ?_, by rw [reassoc_of% h₀, Category.assoc]; rfl⟩
  have e := SSet.yonedaEquiv_comp (lift (SSet.const k) (𝟙 Δ[1]) ≫ _ ◁ stdSimplex.δ 2 ≫ G) W
  rw [Category.assoc, Category.assoc] at e
  rw [e, ← NatTrans.comp_app_apply, hWp]
  exact ⟨isCoCartesianEdge_app_of_isCutPullback hq hq₁ hUc ht ht₁ hWt (h₂ k).1, (h₂ k).2⟩

/-- The cone of the values of an algebra, read through a symmetric monoidal functor, is a colimit
cocone if that of an equivalent algebra is. -/
theorem isColimitCocone_comp_fibreMap {M : NDelta.over.{u} I ⟶ C} {M₁ : NDelta.over.{u} I ⟶ C₁}
    (hM : M ≫ p = NDelta.overProj I) (hM₁ : M₁ ≫ p₁ = NDelta.overProj I)
    (e : AreNaturallyEquivalentOver q (M₁ ≫ t₁ ≫ U) (M ≫ t))
    {ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I} {k x}
    (H₁ : FactorsThrough p₁ (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M₁) k)
    (hx : ι₁ ≫ k = SSet.const x)
    (H : ∃ k x, FactorsThrough p (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M) k ∧
      IsColimitCocone k x) :
    IsColimitCocone (k ≫ fibreMap W hWp (NDelta.corolla n)) ((fibreMap W hWp _).app _ x) := by
  have hp : IsCoCartesianFibration p := hq.of_isPullback ht
  have := hp.1
  obtain ⟨s, ⟨hs⟩⟩ := exists_isTerminal_actCell ξ
  have : IsCofiltered (DeltaN.ActCell ξ)ᵒᵖ := .of_isInitial _ (initialOpOfTerminal hs)
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (deltaUnderlying n p : SSet.{u}) := quasicategory_fibre p _
  obtain ⟨h', x', H', hx'⟩ := H
  have e' : AreNaturallyEquivalentOver p (M₁ ≫ W) M :=
    areNaturallyEquivalentOver_of_isPullback ht hq
      ((Category.assoc _ _ _).trans ((congrArg _ hWp).trans (hM₁.trans hM.symm)))
      (by rwa [Category.assoc, hWt])
  have H₁' := factorsThrough_comp_fibreMap hq hq₁ hUc ht ht₁ hWt hWp H₁
  rw [Category.assoc] at H₁'
  refine FactorsThrough.isColimitCocone_of_areNaturallyEquivalentOver hp
    (fun y => FurtherNotions.GluedExcision.isColimitCocone_const_of_isContractible
      isContractible_nerve_of_isCofiltered (nerveEquiv.symm (op s)) y)
    H₁' H' (CatTransfer.areNaturallyEquivalentOver_comp_left _ e') ?_ hx'
  rw [← Category.assoc, hx, SSet.const_comp]

end

/-- Symmetric monoidal functors that detect colimits do so for the infinity-categories with `n`
tensor products. -/
theorem DetectsColimits.isColimitCocone_iff (hd : DetectsColimits J hU) (ht : IsCutPullback q p t)
    (ht₁ : IsCutPullback q₁ p₁ t₁) {W : ι → (C₁ ⟶ C)} (hWt : ∀ i, W i ≫ t = t₁ ≫ U i)
    (hWp : ∀ i, W i ≫ p = p₁) {k : J ⊗ Δ[1] ⟶ (deltaUnderlying n p₁ : SSet.{u})} {x}
    (hx : ι₁ ≫ k = SSet.const x) : IsColimitCocone k x ↔
      ∀ i, IsColimitCocone (k ≫ fibreMap (W i) (hWp i) (NDelta.corolla n))
        ((fibreMap (W i) (hWp i) _).app _ x) := by
  obtain ⟨ε₁, hε₁⟩ := exists_deltaUnderlying_iso_of_isPullback_cut ht₁
  obtain ⟨ε, hε⟩ := exists_deltaUnderlying_iso_of_isPullback_cut ht
  refine (isColimitCocone_comp_iso_iff ε₁.hom k x).symm.trans
    ((hd _ _ ?_).trans (forall_congr' fun i => ?_))
  · rw [← Category.assoc, hx, SSet.const_comp]
  · have w : ε₁.hom ≫ fibreMap (U i) (hU i) (NFin.pt 1) = fibreMap (W i) (hWp i) _ ≫ ε.hom := by
      rw [← cancel_mono (underlying q).ι, Category.assoc, Category.assoc, hε]
      exact ((reassoc_of% hε₁) (U i)).trans (congrArg (_ ≫ ·) (hWt i).symm)
    refine Iff.trans ?_ (isColimitCocone_comp_iso_iff ε.hom _ _)
    rw [Category.assoc, Category.assoc]
    exact iff_of_eq (congrArg (fun φ => IsColimitCocone (k ≫ φ) (φ.app _ x)) w)

variable (hq : IsSymmetricMonoidal q) (hq₁ : IsSymmetricMonoidal q₁)
  (hg : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r)
  (hg₁ : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q₁ r → HasGoodRelativeTensorProducts r)
  (hUc : ∀ e, IsCoCartesianEdge q₁ e ↔ ∀ i, IsCoCartesianEdge q ((U i).app _ e))
  (hd : ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I, DetectsColimits (nerve (DeltaN.ActCell ξ)ᵒᵖ) hU)
include hq hq₁ hg hg₁ hUc hd

/-- An algebra is composite if and only if its images under symmetric monoidal functors that
together detect colimits are. -/
theorem isComposite_iff_of_detectsColimits (ht : IsCutPullback q p t)
    (ht₁ : IsCutPullback q₁ p₁ t₁) {W : ι → (C₁ ⟶ C)} (hWt : ∀ i, W i ≫ t = t₁ ≫ U i)
    (hWp : ∀ i, W i ≫ p = p₁) {M : NDelta.over.{u} I ⟶ C₁} (hM : M ≫ p₁ = NDelta.overProj I) :
    DeltaAlg.IsComposite p₁ I M ↔ ∀ i, DeltaAlg.IsComposite p I (M ≫ W i) := by
  have hc (i) (e) (he : IsCoCartesianEdge q₁ e) := (hUc e).1 he i
  have hMW (i) : (M ≫ W i) ≫ p = NDelta.overProj I := by rw [Category.assoc, hWp, hM]
  refine ⟨fun h i => ⟨isDeltaMonoidal_of_isPullback_cut ht hq, fun k D r hr => hg D r
    (IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨t, ht⟩ hr), ⟨hMW i, fun e he he' => ?_⟩,
      fun ξ => ?_⟩, fun h => ⟨isDeltaMonoidal_of_isPullback_cut ht₁ hq₁, fun k D r hr => hg₁ D r
    (IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨t₁, ht₁⟩ hr), ⟨hM, fun e he he' => ?_⟩,
      fun ξ => ?_⟩⟩
  · exact isCoCartesianEdge_app_of_isCutPullback hq.1 hq₁.1 (hc i) ht ht₁ (hWt i)
      (h.2.2.1.2 e he he')
  · obtain ⟨G, k, x, h₁, h₂, h₀, hk⟩ := h.2.2.2 ξ
    obtain ⟨G', h₁', h₂', h₀'⟩ := factorsThrough_comp_fibreMap hq.1 hq₁.1 (hc i) ht ht₁ (hWt i)
      (hWp i) ⟨G, h₁, h₂, h₀⟩
    exact ⟨G', _, _, h₁'.trans (Category.assoc _ _ _), h₂', h₀',
      ((hd ξ).isColimitCocone_iff ht ht₁ hWt hWp hk.1).1 hk i⟩
  · refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq₁.1 ht₁ _).1
      ((hUc _).2 fun i => ?_)
    refine (congrArg (fun φ => IsCoCartesianEdge q (φ.app _ (M.app _ e))) (hWt i)).mp ?_
    exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq.1 ht _).2
      ((h i).2.2.1.2 e he he')
  · obtain ⟨k, x, H₁, hx⟩ := exists_factorsThrough_nerveCocone (hq₁.1.of_isPullback ht₁) hM ξ
    have hk : IsColimitCocone k x := ((hd ξ).isColimitCocone_iff ht ht₁ hWt hWp hx).2 fun i => by
      obtain ⟨G', k', x', h₁, h₂, h₀, hk'⟩ := (h i).2.2.2 ξ
      refine isColimitCocone_comp_fibreMap hq.1 hq₁.1 (hc i) ht ht₁ (hWt i) (hWp i) (hMW i) hM ?_ H₁
        hx ⟨k', x', ⟨G', h₁, h₂, h₀⟩, hk'⟩
      have := hq.1.1
      rw [Category.assoc, hWt]
      exact AreNaturallyEquivalentOver.refl _ _
    obtain ⟨G, h₁, h₂, h₀⟩ := H₁
    exact ⟨G, k, x, h₁, h₂, h₀, hk⟩

end InfinityCat
