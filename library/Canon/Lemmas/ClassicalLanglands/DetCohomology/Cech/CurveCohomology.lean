import Canon.Lemmas.ClassicalLanglands.CurveBridge.CechClass
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Cech.TwoCover
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Bundle
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Automorphism

/-!
# The complex of two charts and the cohomology of the curve

For a vector bundle on a smooth projective curve over a field the complex of two affine opens has
the cohomology of the curve, compatibly with endomorphisms of the bundle.

## Main results

* `AlgebraicGeometry.DetCohomology.exists_cohomologyOver`.
-/

noncomputable section

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite ClassicalLanglands
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.DetCohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K : Type u} [Field k] [Field K] [IsAlgClosed K] {X : Scheme.{u}} {g : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {M : (Total g S).Modules} {f : Total g S ⟶ Spec (.of K)}
  [IsSmoothProjectiveCurve f] [HasDerivedCategory.{w} (Total g S).Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of K))] {U₀ U₁ : X.Opens}

/-- **The cohomology of the complex of two charts.** -/
theorem exists_cohomologyOver (hM : M.IsVectorBundle) {θ : K →+* Γ(S.left, ⊤)}
    (hθ : ∀ (U : X.Opens) (c : K) (m : Γ(M, box g S U ⊤)),
      (show Γ(Total g S, box g S U ⊤) from baseToSections f _ c) • m = θ c • m)
    (h₀ : IsAffineOpen (box g S U₀ ⊤)) (h₁ : IsAffineOpen (box g S U₁ ⊤)) (hcov : U₀ ⊔ U₁ = ⊤)
    (hne : Nonempty (box g S (U₀ ⊓ U₁) ⊤)) :
    ∃ h : _root_.DetCohomology.CohomologyOver θ (pairDiff M ⊤ U₀ U₁) (cohomologyModule f M 0)
        (cohomologyModule f M 1),
      ∀ φ : M ⟶ M, (∀ w, h.ι ((cohomologyFunctor f 0).map φ w) =
        (φ.app _ (h.ι w).1, φ.app _ (h.ι w).2)) ∧
          ∀ c, h.π (φ.app _ c) = (cohomologyFunctor f 1).map φ (h.π c) := by
  have := CurveBridge.isIntegral f
  have : IsLocallyNoetherian (Total g S) := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace (Total g S) := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian (Total g S) := ⟨⟩
  have := hM.isQuasicoherent
  have hfr := CurveBridge.hasFrames_of_isVectorBundle hM
  have hW : box g S (U₀ ⊓ U₁) ⊤ = box g S U₀ ⊤ ⊓ box g S U₁ ⊤ := box_inf _ _
  have : Nonempty (box g S U₀ ⊤ ⊓ box g S U₁ ⊤ : (Total g S).Opens) := hW ▸ hne
  have hbox : box g S U₀ ⊤ ⊔ box g S U₁ ⊤ = ⊤ := eq_top_iff.2 fun z _ ↦
    (hcov.ge (Set.mem_univ (pullback.fst g S.hom z))).imp (⟨·, trivial⟩) (⟨·, trivial⟩)
  let iM := sectionsModuleOver f M
  let V₀ := box g S U₀ ⊤
  let V₁ := box g S U₁ ⊤
  let e := (cohomologyZeroEquiv f M).symm.trans (sectionsEquivKerTwoCech f M hbox)
  let r : Γ(M, box g S (U₀ ⊓ U₁) ⊤) →+ Γ(M, V₀ ⊓ V₁) := sectionRes M hW.ge
  let cl : Γ(M, V₀ ⊓ V₁) →ₗ[K] cohomologyModule f M 1 :=
    CurveBridge.adeleClass f hfr ∘ₗ CurveBridge.cechAdele f M V₀ V₁
  have hr (c) : sectionRes M hW.le (r c) = c := (res_res _ _ _).trans (res_self c)
  have hr' (c) : r (sectionRes M hW.le c) = c := (res_res _ _ _).trans (res_self c)
  have hd (p : Γ(M, V₀) × Γ(M, V₁)) :
      r (pairDiff M ⊤ U₀ U₁ p) = -twoCechDiff f M V₀ V₁ p := by
    refine (map_sub r _ _).trans ((congrArg₂ (· - ·) (res_res _ _ _) (res_res _ _ _)).trans ?_)
    exact (neg_sub _ _).symm
  have hcl {c} : cl c = 0 ↔ ∃ p, twoCechDiff f M V₀ V₁ p = c :=
    (CurveBridge.adeleClass_cechAdele_eq_zero_iff f hfr hbox).trans
      (Prod.exists (p := fun p ↦ twoCechDiff f M V₀ V₁ p = c)).symm
  refine ⟨{
    ι := (Submodule.subtype _).toAddMonoidHom.comp e.toLinearMap.toAddMonoidHom
    ι_smul := fun c w ↦ (congrArg Subtype.val (e.map_smul c w)).trans
      (Prod.ext (hθ _ c _) (hθ _ c _))
    ι_injective := Subtype.val_injective.comp e.injective
    d_ι := fun w ↦ by
      have h := (hd (e w).1).trans ((congrArg Neg.neg (e w).2).trans neg_zero)
      exact (hr _).symm.trans ((congrArg _ h).trans (map_zero _))
    exists_ι_eq := fun {m} hm ↦ by
      have h := neg_eq_zero.1 ((hd m).symm.trans ((congrArg r hm).trans (map_zero r)))
      exact ⟨e.symm ⟨m, h⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    π := cl.toAddMonoidHom.comp r
    π_smul := fun c m ↦ by
      refine (congrArg cl ?_).trans (cl.map_smul c (r m))
      refine (congrArg r (hθ _ c m).symm).trans ?_
      exact res_base_smul f M hW.ge c m
    π_surjective := fun y ↦ by
      obtain ⟨c, hc⟩ := CurveBridge.surjective_adeleClass_cechAdele f hfr h₀ h₁ hbox y
      exact ⟨sectionRes M hW.le c, (congrArg cl (hr' c)).trans hc⟩
    π_d := fun m ↦ hcl.2 ⟨-m, (map_neg _ _).trans (hd m).symm⟩
    exists_d_eq := fun {m} hm ↦ by
      obtain ⟨p, hp⟩ := hcl.1 hm
      refine ⟨-p, (hr _).symm.trans ((congrArg _ ((hd (-p)).trans ?_)).trans (hr m))⟩
      rw [map_neg, neg_neg, hp] }, fun φ ↦ ⟨fun w ↦ ?_, fun c ↦ ?_⟩⟩
  · have h := ConcreteCategory.congr_hom ((cohomologyZeroIso f).inv.naturality φ) w
    refine Prod.ext ((congrArg (M.res le_top) h).trans ?_) ((congrArg (M.res le_top) h).trans ?_)
    · exact res_app φ _ _
    · exact res_app φ _ _
  · refine Eq.trans ?_ (CurveBridge.cohomologyFunctor_map_adeleClass_cechAdele f φ hfr hfr _).symm
    exact congrArg cl (res_app φ _ _)

end AlgebraicGeometry.DetCohomology

end
