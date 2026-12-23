/-
A universal framed family gives a smooth morphism to the stack of bundles.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Chart
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Locus
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Model
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Stack
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.AffineTest
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Atlas

/-!
# Universal framed families are smooth over the stack of bundles

The product of a universal framed family with a family over `Spec R` lies over the open locus
where the latter has a frame, and there it is an open part of the bundle of frames.

## Main results

* `ClassicalLanglands.BunG.UniversalFrames.isSchematicAt`: smooth of relative dimension `a²`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry
open ClassicalLanglands.Picard (TwoChartCover)
open ClassicalLanglands.BunG.TwoChartTorsor

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ}

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] [IsSmoothProjectiveCurve X.hom] in
/-- Bundles on the curve form a stack. -/
theorem isStackInGroupoids_spec :
    (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsStackInGroupoids
      (Scheme.etaleTopology.over (Spec (CommRingCat.of k))) :=
  have : IsAffineHom ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  Bun.isStackInGroupoids

omit [IsAlgClosed k] in
/-- The map of an algebra map to the spectrum of `R` lands in a basic open exactly at the points
where the element does not vanish. -/
theorem algHomEquivSpec_mem_basicOpen {R A : Type u} [CommRing R] [Algebra k R] [CommRing A]
    [Algebra k A] (f : R →ₐ[k] A) (g : R) (x : Spec (CommRingCat.of A)) :
    (algHomEquivSpec f).left x ∈ PrimeSpectrum.basicOpen g ↔ f g ∉ x.asIdeal :=
  Iff.rfl

namespace UniversalFrames

variable (F : UniversalFrames C.toTwoChartCurve c m a) (hc : FDComod.IsComatrix (k := k) c)
include hc

/-- The product of a universal framed family with a family over an affine scheme. -/
theorem exists_product {i : F.ι} (Mi : Model (F.U i)) {R : Type u} [CommRing R] [Algebra k R]
    {T : TwoChartTorsor H C.toTwoChartCurve R} (M : Model T) :
    ∃ (d : Bun X _) (φ : d ⟶ Mi.obj) (ψ : d ⟶ M.obj),
      Nonempty (IsLimit (BinaryFan.mk φ ψ)) ∧
        SmoothOfRelativeDimension (a ^ 2) ψ.base.left := by
  let p := (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _)
  have hp : p.IsStackInGroupoids _ := isStackInGroupoids_spec
  have hloc : IsZariskiLocalAtTarget
      (@SmoothOfRelativeDimension.{u} (a ^ 2) : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @SmoothOfRelativeDimension.{u} (a ^ 2))
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (a ^ 2)))
  have hJ := Functor.zariskiTopology_over_le_etaleTopology_over (Spec (CommRingCat.of k))
  let S : Set R := {g | ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
    (T' : TwoChartTorsor H C.toTwoChartCurve R'), Hom f T T' → IsUnit (f g) →
      Function.Surjective (T'.cech c (m - 1)) ∧ ∃ w : Fin a → _, T'.IsFrame c m w}
  let W : (Spec (CommRingCat.of R)).Opens := ⨆ g : S, PrimeSpectrum.basicOpen g.1
  -- the restriction of the family to the locus
  let wB : Over (Spec (CommRingCat.of k)) :=
    Over.mk (W.ι ≫ ((Spec (.of R)).asOver (Spec (.of k))).hom)
  let ι : wB ⟶ (Spec (.of R)).asOver (Spec (.of k)) := Over.homMk W.ι rfl
  let t : Bun X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨wB, M.E.pullback (X ◁ ι)⟩
  let uW : t ⟶ M.obj := { base := ι, map := .ofPullback _ _ }
  have hWι : IsOpenImmersion (p.map uW).left := inferInstanceAs (IsOpenImmersion W.ι)
  let fg (g : S) : Spec (CommRingCat.of (Localization.Away g.1)) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g.1)))
  have hfg (g : S) : IsOpenImmersion (fg g) := IsOpenImmersion.of_isLocalization g.1
  have hrange (g : S) :
      Set.range (fg g) = (PrimeSpectrum.basicOpen g.1 : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range _ g.1
  have hW (x : Spec (CommRingCat.of R)) :
      x ∈ W ↔ ∃ g : S, x ∈ PrimeSpectrum.basicOpen g.1 := TopologicalSpace.Opens.mem_iSup
  have hsub (g : S) : Set.range (fg g) ⊆ Set.range W.ι := by
    rw [hrange, Scheme.Opens.range_ι]
    exact fun x hx ↦ (hW x).2 ⟨g, hx⟩
  let 𝒰 : wB.left.OpenCover := Scheme.Cover.mkOfCovers S
    (fun g ↦ Spec (CommRingCat.of (Localization.Away g.1)))
    (fun g ↦ IsOpenImmersion.lift W.ι (fg g) (hsub g))
    (fun x ↦ by
      obtain ⟨g, hg⟩ := (hW (W.ι x)).1 x.2
      obtain ⟨y, hy⟩ := (hrange g).ge hg
      refine ⟨g, y, W.ι.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]
      exact hy)
    (fun g ↦ by
      have : IsOpenImmersion (IsOpenImmersion.lift W.ι (fg g) (hsub g) ≫ W.ι) := by
        rw [IsOpenImmersion.lift_fac]
        exact hfg g
      exact IsOpenImmersion.of_comp _ W.ι)
  obtain ⟨d, φ, ψ, ⟨hd⟩, hψ⟩ :
      ∃ (d : Bun X _) (φ : d ⟶ Mi.obj) (ψ : d ⟶ t), Nonempty (IsLimit (BinaryFan.mk φ ψ)) ∧
        SmoothOfRelativeDimension (a ^ 2) (p.map ψ).left := by
    refine Functor.exists_product_of_affineTest (x := Mi.obj) (t := t) hp hJ 𝒰 fun g ↦ ?_
    obtain ⟨A, _, _, f₁, ψ₀, T₀, h₀, h₁, hsm, hex, huniq⟩ := F.exists_chart hc g.1 g.2 i
    obtain ⟨M₀⟩ := nonempty_model T₀
    let q : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (Localization.Away g.1)) :=
      Spec.map (CommRingCat.ofHom f₁.toRingHom)
    have hq : (algHomEquivSpec (f₁.comp
        (IsScalarTower.toAlgHom k R (Localization.Away g.1)))).left = q ≫ fg g := by
      rw [algHomEquivSpec_comp]
      rfl
    obtain ⟨ψt, hψt⟩ := Functor.exists_lift_of_range_subset (p := p) uW (M.map M₀ h₀) (by
      change Set.range (algHomEquivSpec _).left ⊆ Set.range W.ι
      rw [hq]
      rintro _ ⟨x, rfl⟩
      exact hsub g ⟨q x, rfl⟩)
    have hψb : (p.map ψt).left ≫ W.ι = q ≫ fg g :=
      (congrArg (fun v ↦ (p.map v).left) hψt).trans hq
    refine ⟨M₀.obj, Mi.map M₀ h₁, ψt, q, ?_, ?_, fun z f u hz ⟨r, hr⟩ ↦ ?_⟩
    · refine (cancel_mono W.ι).1 ?_
      change (q ≫ IsOpenImmersion.lift W.ι (fg g) (hsub g)) ≫ W.ι = _
      rw [Category.assoc, IsOpenImmersion.lift_fac]
      exact hψb.symm
    · exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (a ^ 2))).2
        (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hsm)
    · have : IsAffine z.base.left := hz
      obtain ⟨R', _, _, T', M', ⟨e⟩⟩ := exists_model_iso C z
      obtain ⟨fR, h, hh⟩ := M.exists_map M' (e.hom ≫ u ≫ uW)
      obtain ⟨ψB, h', hh'⟩ := Mi.exists_map M' (e.hom ≫ f)
      have hfR : (algHomEquivSpec fR).left = (e.hom.base.left ≫ r) ≫ fg g := by
        have : (algHomEquivSpec fR).left = (e.hom ≫ u ≫ uW).base.left :=
          congrArg (fun v : M'.obj ⟶ M.obj ↦ v.base.left) hh
        refine this.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        refine Eq.trans ?_ (congrArg (fun v ↦ e.hom.base.left ≫ r ≫ v)
          (IsOpenImmersion.lift_fac W.ι (fg g) (hsub g)))
        exact congrArg (e.hom.base.left ≫ ·) ((congrArg (· ≫ W.ι) hr.symm).trans
          (Category.assoc _ _ _))
      have hu : IsUnit (fR g.1) := by
        let eL : CommRingCat.of (Localization.Away g.1) ⟶ CommRingCat.of R' :=
          Spec.preimage (e.hom.base.left ≫ r)
        have : CommRingCat.ofHom fR.toRingHom =
            CommRingCat.ofHom (algebraMap R (Localization.Away g.1)) ≫ eL := by
          refine Spec.map_injective ?_
          rw [Spec.map_comp, Spec.map_preimage]
          exact hfR
        have hval : fR g.1 = eL.hom (algebraMap R (Localization.Away g.1) g.1) :=
          congrArg (fun v : CommRingCat.of R ⟶ CommRingCat.of R' ↦ v.hom g.1) this
        rw [hval]
        exact (IsLocalization.Away.algebraMap_isUnit g.1).map eL.hom
      obtain ⟨eA, k₀, hk₀, hk₁⟩ := hex R' T' fR h ψB h' hu
      refine ⟨e.inv ≫ M₀.map M' k₀, ⟨?_, ?_⟩, fun χ ⟨hχ₁, hχ₂⟩ ↦ ?_⟩
      · rw [Category.assoc, ← Model.map_comp, Mi.map_congr M' hk₁, hh', e.inv_hom_id_assoc]
      · have : Mono (p.map uW).left := inferInstanceAs (Mono W.ι)
        refine Functor.hom_ext_of_mono (p := p) uW ?_
        rw [Category.assoc, Category.assoc, hψt, ← Model.map_comp, M.map_congr M' hk₀, hh,
          e.inv_hom_id_assoc]
      · obtain ⟨eA', k', hk'⟩ := M₀.exists_map M' (e.hom ≫ χ)
        have a₀ : M.map M' (k'.comp h₀) = M.map M' (k₀.comp h₀) := by
          rw [M.map_congr M' hk₀, hh, Model.map_comp M M₀ M', hk', Category.assoc, ← hψt,
            reassoc_of% hχ₂]
        have a₁ : Mi.map M' (k'.comp h₁) = Mi.map M' (k₀.comp h₁) := by
          rw [Mi.map_congr M' hk₁, hh', Model.map_comp Mi M₀ M', hk', Category.assoc, hχ₁]
        rw [← M₀.map_congr M' (huniq R' T' eA' eA k' k₀ (M.map_injective M' _ _ a₀)
          (Mi.map_injective M' _ _ a₁)), hk', e.inv_hom_id_assoc]
  -- every pair of maps factors through the locus
  have hfac (z : Bun X _) (f : z ⟶ Mi.obj) (u : z ⟶ M.obj) :
      Set.range (p.map u).left ⊆ Set.range (p.map uW).left := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨_, j, hj⟩ := exists_algebra_hom (S := z.base) (z.base.left.fromSpecResidueField x)
    obtain ⟨T', M', v, hv⟩ := exists_model_hom C z j
    obtain ⟨fR, h, hh⟩ := M.exists_map M' (v ≫ u)
    obtain ⟨ψB, h', -⟩ := Mi.exists_map M' (v ≫ f)
    obtain ⟨g, hg, hgood⟩ := exists_framed_locus hc h (h'.surjective_cech hc (F.surjective_cech i))
      (h'.isFrame hc (surjective_cech_mono (F.surjective_cech i) (sub_le_self m zero_le_one))
        (F.isFrame i))
    let x' : z.base.left := x
    let x₀ : Spec (z.base.left.residueField x') :=
      ⟨⊥, Ideal.isPrime_bot (α := z.base.left.residueField x')⟩
    have hxx : z.base.left.fromSpecResidueField x' x₀ = x' :=
      Scheme.fromSpecResidueField_apply x' x₀
    have hux : u.base.left x = (algHomEquivSpec fR).left x₀ := by
      have : (algHomEquivSpec fR).left = v.base.left ≫ u.base.left :=
        congrArg (fun w : M'.obj ⟶ M.obj ↦ w.base.left) hh
      rw [this, hv, hj]
      exact (congrArg u.base.left hxx).symm
    change u.base.left x ∈ Set.range W.ι
    rw [Scheme.Opens.range_ι]
    refine (hW _).2 ⟨⟨g, hgood⟩, ?_⟩
    rw [hux]
    exact (algHomEquivSpec_mem_basicOpen fR g x₀).2 fun h0 ↦ hg (Ideal.mem_bot.1 h0)
  refine ⟨d, φ, ψ ≫ uW, ⟨BinaryFan.IsLimit.mk _
    (fun {z} f u ↦ (BinaryFan.IsLimit.lift' hd f
      (Functor.exists_lift_of_range_subset (p := p) uW u (hfac z f u)).choose).1)
    (fun {z} f u ↦ (BinaryFan.IsLimit.lift' hd f _).2.1) (fun {z} f u ↦ ?_)
    (fun {z} f u χ h₁ h₂ ↦ ?_)⟩, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ uW)
      (BinaryFan.IsLimit.lift' hd f _).2.2).trans
        (Functor.exists_lift_of_range_subset (p := p) uW u (hfac z f u)).choose_spec)
  · refine BinaryFan.IsLimit.hom_ext hd (h₁.trans (BinaryFan.IsLimit.lift' hd f _).2.1.symm) ?_
    refine Eq.trans ?_ (BinaryFan.IsLimit.lift' hd f _).2.2.symm
    have : Mono (p.map uW).left := inferInstanceAs (Mono W.ι)
    exact Functor.hom_ext_of_mono (p := p) uW ((Category.assoc _ _ _).trans (h₂.trans
      (Functor.exists_lift_of_range_subset (p := p) uW u (hfac z f u)).choose_spec.symm))
  · change SmoothOfRelativeDimension (a ^ 2) ((p.map ψ).left ≫ W.ι)
    have := hψ
    have : SmoothOfRelativeDimension 0 W.ι := by
      have : IsOpenImmersion W.ι := inferInstance
      exact HasRingHomProperty.of_isOpenImmersion (P := @SmoothOfRelativeDimension.{u} 0)
        ((RingHom.locally_holdsForLocalizationAway
          RingHom.isStandardSmoothOfRelativeDimension_holdsForLocalizationAway).containsIdentities)
    exact @smoothOfRelativeDimension_comp (a ^ 2) 0 _ _ (p.map ψ).left _ W.ι hψ this

/-- **A universal framed family is smooth of relative dimension `a²` over the stack.** -/
theorem isSchematicAt {i : F.ι} (Mi : Model (F.U i)) :
    (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
      (@SmoothOfRelativeDimension (a ^ 2)) Mi.obj := by
  let p := (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _)
  have hloc : IsZariskiLocalAtTarget
      (@SmoothOfRelativeDimension.{u} (a ^ 2) : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @SmoothOfRelativeDimension.{u} (a ^ 2))
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (a ^ 2)))
  refine Functor.isSchematicAt_of_isAffine (P := @SmoothOfRelativeDimension (a ^ 2))
    isStackInGroupoids_spec
    (Functor.zariskiTopology_over_le_etaleTopology_over _) fun t ht ↦ ?_
  have : IsAffine t.base.left := ht
  obtain ⟨R, _, _, T, M, ⟨e⟩⟩ := exists_model_iso C t
  obtain ⟨d, φ, ψ, ⟨hd⟩, hψ⟩ := F.exists_product hc Mi M
  refine ⟨d, φ, ψ ≫ e.hom, ⟨BinaryFan.IsLimit.mk _
    (fun f u ↦ (BinaryFan.IsLimit.lift' hd f (u ≫ e.inv)).1)
    (fun f u ↦ (BinaryFan.IsLimit.lift' hd f (u ≫ e.inv)).2.1)
    (fun f u ↦ (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom)
      (BinaryFan.IsLimit.lift' hd f (u ≫ e.inv)).2.2).trans (by simp)))
    (fun f u χ h₁ h₂ ↦ BinaryFan.IsLimit.hom_ext hd
      (h₁.trans (BinaryFan.IsLimit.lift' hd f (u ≫ e.inv)).2.1.symm)
      (Eq.trans (by simp [← h₂]) (BinaryFan.IsLimit.lift' hd f (u ≫ e.inv)).2.2.symm))⟩, ?_⟩
  have hQ : MorphismProperty.RespectsIso
      (@SmoothOfRelativeDimension.{u} (a ^ 2) : MorphismProperty Scheme.{u}) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (a ^ 2)).respectsIso
  have : IsIso e.hom.base.left := inferInstanceAs (IsIso ((p ⋙ Over.forget _).map e.hom))
  change SmoothOfRelativeDimension (a ^ 2) (ψ.base.left ≫ e.hom.base.left)
  exact (@MorphismProperty.cancel_right_of_respectsIso _ _ _ hQ _ _ _ ψ.base.left e.hom.base.left _).2
    hψ

end UniversalFrames

end ClassicalLanglands.BunG
