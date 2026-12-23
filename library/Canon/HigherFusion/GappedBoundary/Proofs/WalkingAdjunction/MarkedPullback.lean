import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.PowerAdjunction

/-!
# Marked mixed maps along maps of the source, and at vertices

Mixed maps compose with maps of simplicial sets that keep the left part, and marked ones stay
marked when the marks are kept. In powers by a simplex being marked is tested at the vertices.

## Main definitions

* `HigherFusion.mixedPullback`

## Main results

* `HigherFusion.mapsTo_markedClasses_pullback`
* `HigherFusion.mem_markedClasses_power`
-/

open Canon Canon.SimplicialSpace
open CategoryTheory Simplicial Opposite Limits
open SSet.Subcomplex (range homOfLE)
open HigherFusion.Condensation (postcomp_precomp)

namespace HigherFusion

variable {C₀ C₁ : SimplicialSpace.{0}} {K K' : SSet.{0}} {L : K.Subcomplex} {L' : K'.Subcomplex}
  (φ : K' ⟶ K) (hL : L' ≤ L.preimage φ) {P : K.Subcomplex} {P' : K'.Subcomplex}
  (hP : P' ≤ P.preimage φ)

/-- A map of simplicial sets between subcomplexes. -/
abbrev subcomplexMap {A : K.Subcomplex} {A' : K'.Subcomplex} (h : A' ≤ A.preimage φ) :
    (A' : SSet.{0}) ⟶ (A : SSet.{0}) :=
  homOfLE h ≫ A.fromPreimage φ

/-- Composition of mixed maps with a map of the source. -/
noncomputable def mixedPullback (F : C₀ ⟶ C₁) : mixedMaps F L P ⟶ mixedMaps F L' P' :=
  pullback.map _ _ _ _
    (mapSpace.precomp (discreteSpaceMap (subcomplexMap φ (A := L ⊓ P) (A' := L' ⊓ P')
      fun n x hx ↦ ⟨hL n hx.1, hP n hx.2⟩)) C₀)
    (mapSpace.precomp (discreteSpaceMap (subcomplexMap φ hP)) C₁)
    (mapSpace.precomp (discreteSpaceMap (subcomplexMap φ (A := L ⊓ P) (A' := L' ⊓ P')
      fun n x hx ↦ ⟨hL n hx.1, hP n hx.2⟩)) C₁)
    (postcomp_precomp _ _)
    (by
      rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, ← Functor.whiskerRight_comp,
        ← Functor.whiskerRight_comp]
      exact congrArg (fun t ↦ mapSpace.precomp (discreteSpaceMap t) C₁)
        ((cancel_mono P.ι).1 rfl))

/-- Values of a composite. -/
theorem precomp_subcomplexMap_faceValue {A : K.Subcomplex} {A' : K'.Subcomplex}
    (h : A' ≤ A.preimage φ) (X : SimplicialSpace.{0}) {a : SimplexCategory}
    (f : SSet.stdSimplex.obj a ⟶ K') (hf : range f ≤ A') (hf' : range (f ≫ φ) ≤ A) :
    mapSpace.precomp (discreteSpaceMap (subcomplexMap φ h)) X ≫ faceValue X f hf =
      faceValue X (f ≫ φ) hf' := by
  rw [faceValue, faceValue, ← Category.assoc, ← mapSpace.precomp_comp,
    ← Functor.whiskerRight_comp]
  exact congrArg (fun t ↦ mapSpace.precomp (discreteSpaceMap t) X ≫ _) ((cancel_mono A.ι).1 rfl)

/-- Values of a composite mixed map. -/
theorem mixedPullback_mixedValue (F : C₀ ⟶ C₁) {a b : SimplexCategory}
    (f : SSet.stdSimplex.obj a ⟶ K') (u : b ⟶ a) (hf : range f ≤ P')
    (hu : range (SSet.stdSimplex.map u ≫ f) ≤ L' ⊓ P') (hf' : range (f ≫ φ) ≤ P)
    (hu' : range (SSet.stdSimplex.map u ≫ f ≫ φ) ≤ L ⊓ P) :
    mixedPullback φ hL hP F ≫ mixedValue F L' f u hf hu = mixedValue F L (f ≫ φ) u hf' hu' := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (mixedValue_fst _ _ _ _ _ _)).trans
      (Eq.trans ?_ (mixedValue_fst _ _ _ _ _ _).symm))
    rw [← Category.assoc, mixedPullback, pullback.lift_fst, Category.assoc]
    exact congrArg (_ ≫ ·) (precomp_subcomplexMap_faceValue φ _ C₀ _ hu (by
      rwa [Category.assoc]))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (mixedValue_snd _ _ _ _ _ _)).trans
      (Eq.trans ?_ (mixedValue_snd _ _ _ _ _ _).symm))
    rw [← Category.assoc, mixedPullback, pullback.lift_snd, Category.assoc]
    exact congrArg (_ ≫ ·) (precomp_subcomplexMap_faceValue φ _ C₁ _ hf hf')

variable (A : SegalAdjunction C₀ C₁) {L₀ : K.Subcomplex} {L₀' : K'.Subcomplex}
  {M N : Set (K _⦋1⦌)} {M' N' : Set (K' _⦋1⦌)}

/-- Composites of marked mixed maps are marked when the marks are kept. -/
theorem mapsTo_markedClasses_pullback (hL₀ : L₀'.preimage (𝟙 K') ≤ (L₀.preimage (𝟙 K)).preimage φ)
    (hP : P' ≤ P.preimage φ) (hM : ∀ x ∈ M', φ.app _ x ∈ M) (hN : ∀ x ∈ N', φ.app _ x ∈ N) :
    markedClasses A L₀ M N (𝟙 K) P ⊆ SSet.mapπ₀ (mixedPullback φ hL₀ hP A.left) ⁻¹'
      markedClasses A L₀' M' N' (𝟙 K') P' := by
  have hr : ∀ {a : SimplexCategory} (f : SSet.stdSimplex.obj a ⟶ K') {B : K.Subcomplex}
      {B' : K'.Subcomplex}, B' ≤ B.preimage φ → range f ≤ B' → range (f ≫ φ) ≤ B := by
    rintro a f B B' h hf n _ ⟨x, rfl⟩
    exact h n (hf n ⟨x, rfl⟩)
  have hy : ∀ (f : Δ[1] ⟶ K'), φ.app _ (SSet.yonedaEquiv (f ≫ 𝟙 K')) =
      SSet.yonedaEquiv ((f ≫ φ) ≫ 𝟙 K) := fun f ↦ by
    rw [Category.comp_id, Category.comp_id, SSet.yonedaEquiv_comp]
  refine fun c hc ↦ ⟨fun f hf hm ↦ ?_, fun f hf hu hm ↦ ?_⟩
  · have := hc.1 (f ≫ φ) (hr f hP hf) (hy f ▸ hM _ hm)
    rw [Set.mem_preimage] at this ⊢
    rw [← SSet.mapπ₀_comp_apply]
    refine (congrArg (fun t ↦ SSet.mapπ₀ t c ∈ C₁.invertibleClasses) ?_).mp this
    rw [mixedPullback, pullback.lift_snd_assoc]
    exact congrArg (_ ≫ ·) (precomp_subcomplexMap_faceValue φ hP C₁ f hf (hr f hP hf)).symm
  · have hu' : range (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ f ≫ φ) ≤
        L₀.preimage (𝟙 K) ⊓ P := by
      rw [← Category.assoc]
      exact hr _ (show L₀'.preimage (𝟙 K') ⊓ P' ≤ (L₀.preimage (𝟙 K) ⊓ P).preimage φ from
        fun n x hx ↦ ⟨hL₀ n hx.1, hP n hx.2⟩) hu
    have := hc.2 (f ≫ φ) (hr f hP hf) hu' (hy f ▸ hN _ hm)
    rw [Set.mem_preimage] at this ⊢
    rw [← SSet.mapπ₀_comp_apply]
    refine (congrArg (fun t ↦ SSet.mapπ₀ t c ∈ A.universalClasses) ?_).mp this
    exact (mixedPullback_mixedValue φ hL₀ hP A.left f _ hf hu _ hu').symm

variable {φ} (h₀ : C₀.IsCompleteSegalSpace) (h₁ : C₁.IsCompleteSegalSpace)
  (hF₀ : C₀.IsDiscretelyFibrant) (hF₁ : C₁.IsDiscretelyFibrant)

include h₁ hF₁ in
/-- **Marked at the vertices.** A mixed map into the powers by a simplex is marked when its values
at all vertices are. -/
theorem mem_markedClasses_power {m : ℕ} {g : K' ⟶ K} {Q : K'.Subcomplex}
    {c : SSet.π₀ (mixedMaps (A.power h₀ h₁ hF₀ hF₁ m).left (L₀.preimage g) Q)}
    (h : ∀ p, SSet.mapπ₀ ((A.atVertex h₀ h₁ hF₀ hF₁ m p).mixedMap (L₀.preimage g) Q) c ∈
      markedClasses A L₀ M N g Q) :
    c ∈ markedClasses (A.power h₀ h₁ hF₀ hF₁ m) L₀ M N g Q := by
  obtain ⟨v, rfl⟩ := c.mk_surjective
  refine ⟨fun f hf hm ↦ ?_, fun f hf hu hm ↦ A.mem_universalClasses_power h₀ h₁ hF₀ hF₁ fun p ↦ ?_⟩
  · rw [Set.mem_preimage, SSet.mapπ₀_mk]
    refine ⟨_, rfl, isInvertibleEdge_power h₁ hF₁ _ fun p ↦ ?_⟩
    obtain ⟨e, he, hinv⟩ := (h p).1 f hf hm
    rw [← SSet.mapπ₀_comp_apply, AdjunctionMap.mixedMap_snd_assoc, postcomp_faceValue,
      SSet.mapπ₀_mk] at he
    exact hinv.of_π₀_eq he
  · have := (h p).2 f hf hu hm
    rw [Set.mem_preimage, ← SSet.mapπ₀_comp_apply, AdjunctionMap.mixedMap_arrowValue,
      SSet.mapπ₀_comp_apply] at this
    exact this

end HigherFusion
