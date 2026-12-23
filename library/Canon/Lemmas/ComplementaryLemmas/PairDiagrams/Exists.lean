import Canon.AlgebraicTopology.KTheory.Waldhausen.Fibration
import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Lift
import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Point
import Canon.Lemmas.ComparisonTheorems.EquivalentOver.RelativeFibre
import Canon.Lemmas.InfinityCat.CatElements.Classifier
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Every pair coCartesian fibration is classified

Transport along an edge of the base preserves ingressive edges, so the diagram of
infinity-categories that classifies a pair coCartesian fibration is a diagram of pairs.

## Main results

* `ComplementaryLemmas.ingressive_transport`: transport preserves ingressive edges.
* `ComplementaryLemmas.exists_isCoclassifiedBy`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
  Limits

namespace ComplementaryLemmas

/-- The fibre as a subcomplex, read in the fibre as a pullback. -/
theorem fiberIso_inv_fst {X S : SSet.{u}} (p : X ⟶ S) (s : S _⦋0⦌) :
    (ComparisonTheorems.EquivalentOver.fiberIso p s).inv ≫ pullback.fst _ _ = (fibre p s).ι :=
  pullback.lift_fst _ _ _

/-- If one functor associated to an edge preserves ingressive edges, coCartesian transport along
this edge preserves them. -/
theorem ingressive_transport_of_isAssociatedFunctor {Y S : SSet.{u}} [Y.Quasicategory] {q : Y ⟶ S}
    (hq : IsCoCartesianFibration q) (P : PairStructure Y) {s t : S _⦋0⦌} {f : Edge s t}
    {T : (fibre q s : SSet.{u}) ⟶ (fibre q t : SSet.{u})} (hT : IsAssociatedFunctor q f T)
    (hP : ∀ a, P.mem ((fibre q s).ι.app _ a) → P.mem ((T ≫ (fibre q t).ι).app _ a))
    {A : SSet.{u}} {H : A ⊗ Δ[1] ⟶ Y} (hH : IsCoCartesianTransformation q f.edge H) (a : A _⦋1⦌)
    (ha : P.mem ((ι₀ ≫ H).app _ a)) : P.mem ((ι₁ ≫ H).app _ a) := by
  obtain ⟨h, ⟨hhp, hhc⟩, h₀, h₁⟩ := hT
  have hs : (ι₀ ≫ H) ≫ q = const s := by
    rw [Category.assoc, hH.1, ← Category.assoc, ι₀_snd, const_comp, yonedaEquiv_symm_app_zero,
      f.src_eq]
  have ht : (ι₁ ≫ H) ≫ q = const t := by
    rw [Category.assoc, hH.1, ← Category.assoc, ι₁_snd, const_comp, yonedaEquiv_symm_app_one,
      f.tgt_eq]
  let j : A ⟶ (fibre q s : SSet.{u}) := Subcomplex.lift (ι₀ ≫ H) (range_le_fibre _ _ _ hs)
  have hG : IsCoCartesianTransformation q f.edge (j ▷ Δ[1] ≫ h) := by
    refine ⟨?_, fun k => ?_⟩
    · rw [Category.assoc, hhp, whiskerRight_snd_assoc]
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hhc _
  have key : AreNaturallyEquivalent (j ≫ T) (Subcomplex.lift (ι₁ ≫ H) (range_le_fibre _ _ _ ht)) :=
    Straightening.areNaturallyEquivalent_of_transformations hq f.tgt_eq hG hH
      (by rw [ι₀_comp_assoc, h₀]; rfl)
      (by rw [ι₁_comp_assoc, h₁, Category.assoc]) (Subcomplex.lift_ι _ _).symm
  exact (ingressive_app_iff P (key.comp_right (fibre q _).ι) a).1 (hP (j.app _ a) ha)

variable {X B : Pair.{u}} {p : X ⟶ B}

/-- In a pair coCartesian fibration coCartesian transport preserves ingressive edges. -/
theorem ingressive_transport (hp : p.IsPairCocartesianFibration) {A : SSet.{u}}
    {η : B.carrier _⦋1⦌} {H : A ⊗ Δ[1] ⟶ X.carrier}
    (hH : IsCoCartesianTransformation p.hom η H) (a : A _⦋1⦌)
    (ha : X.ingressive.mem ((ι₀ ≫ H).app _ a)) : X.ingressive.mem ((ι₁ ≫ H).app _ a) := by
  have := X.quasicategory
  have hc := (isCocartesianFibration_iff p.hom).1 hp.2.1
  obtain ⟨T, hT⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc (Edge.mk' η)
  refine ingressive_transport_of_isAssociatedFunctor hc X.ingressive hT (fun a ha => ?_) hH a ha
  obtain ⟨h, ⟨hhp, hhc⟩, h₀, h₁⟩ := hT
  let i := ComparisonTheorems.EquivalentOver.fiberIso p.hom (B.carrier.δ 1 η)
  let i' := ComparisonTheorems.EquivalentOver.fiberIso p.hom (B.carrier.δ 0 η)
  have hT : IsCocartesianFibreTransport p.hom η (i.hom ≫ T ≫ i'.inv) := by
    refine ⟨i.hom ▷ Δ[1] ≫ h, ?_, ?_, ?_, fun d => ?_⟩
    · rw [Category.assoc, hhp, whiskerRight_snd_assoc]
      rfl
    · rw [ι₀_comp_assoc, h₀]
      rfl
    · rw [ι₁_comp_assoc, h₁, Category.assoc, Category.assoc]
      exact congrArg (i.hom ≫ T ≫ ·) (pullback.lift_fst _ _ _).symm
    · rw [isCocartesianEdge_iff, lift_whiskerRight_assoc, const_comp]
      exact hhc _
  have e₁ : i.inv ≫ (i.hom ≫ T ≫ i'.inv) ≫ pullback.fst _ _ = T ≫ (fibre p.hom _).ι := by
    rw [Category.assoc, Category.assoc, fiberIso_inv_fst, Iso.inv_hom_id_assoc]
  exact (congrArg (fun φ : _ ⟶ X.carrier => X.ingressive.mem (φ.app _ a)) e₁).mp
    (hp.2.2 η _ hT (i.inv.app _ a)
      ((congrArg (fun φ : _ ⟶ X.carrier => X.ingressive.mem (φ.app _ a))
        (fiberIso_inv_fst p.hom _)).mpr ha))

/-- **Every pair coCartesian fibration is classified** by a functor to the infinity-category of
pairs.
See more: Barwick, On the algebraic K-theory of higher categories, Proposition 3.9. -/
theorem exists_isCoclassifiedBy (hp : p.IsPairCocartesianFibration) :
    ∃ F, p.IsCoclassifiedBy F := by
  have := X.quasicategory
  have := B.quasicategory
  have hc := (isCocartesianFibration_iff p.hom).1 hp.2.1
  obtain ⟨F₀, f, hf⟩ := exists_isClassifyingEquivalence hc
  have hF₀ := isCoCartesianFibration_catElementsProj F₀
  obtain ⟨hfp, hfc, -⟩ := CatTransfer.exists_inverse_preserving hF₀ hc hf.2
  obtain ⟨F, rfl, hF⟩ := exists_pairDiagram (p := F₀)
    (fun s => comapStructure X.ingressive (catElements.inclusion F₀ s ≫ f)) fun τ a ha => by
      have hT := isCoCartesianTransformation_edgeTransport F₀ τ
      have h₀ : ι₀ ≫ edgeTransport F₀ τ ≫ f = catElements.inclusion F₀ (B.carrier.δ 1 τ) ≫ f :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (ι₀_edgeTransport F₀ τ))
      have h₁ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (ι₁_edgeTransport F₀ τ))
      have hH : IsCoCartesianTransformation p.hom τ (edgeTransport F₀ τ ≫ f) := by
        refine ⟨by rw [Category.assoc, hfp]; exact hT.1, fun k => ?_⟩
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
        exact hfc _ (hT.2 k)
      have := ingressive_transport hp hH a
        ((congrArg (fun φ : _ ⟶ X.carrier => X.ingressive.mem (φ.app _ a)) h₀).mpr ha)
      exact (congrArg (fun φ : _ ⟶ X.carrier => X.ingressive.mem (φ.app _ a)) h₁).mp this
  refine ⟨F, hp, f, hf, fun s a => ?_⟩
  rw [eq_of_heq (hF s)]
  rfl

end ComplementaryLemmas
