/-
Left derived functors on C↑ are the functors computed by projective resolutions.
-/
import Canon.FoamCategories.Webster.Proofs.UpperResolutions

/-!
# Left derived functors and projective resolutions

In finite type every complex of `C↑` has a resolution by a complex of projectives of `C↑`, and the
left derived functor of `F` is the functor that applies `F` to the terms of such a resolution.

## Main statements

* `FoamCat.Webster.isLeftDerived_iff`: a functor with values `F(R)` at the complexes `R` of
  projectives, naturally, is the left derived functor of `F`, and conversely.
* `FoamCat.Webster.exists_isLeftDerived_iff`: the left derived functor exists and is unique up to
  isomorphism.
-/

noncomputable section

universe u v

open CategoryTheory

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup FloerLinks.Webster

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}

/-- **Left derived functors are computed by projective resolutions.**  A functor `Φ` of derived
categories is the left derived functor of `F` exactly if there are morphisms `Φ(K) ⟶ F(K)`, natural
in the complex `K` of `C↑`, that are invertible when the terms of `K` are projective. -/
theorem isLeftDerived_iff (hC : C.IsFiniteType) {F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [F.Additive]
    {hF : IsDegreeBounded C Q D F}
    {Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'} :
    IsLeftDerived F hF Φ ↔ ∃ α : (scaledQuasiIso C Q D ls ν).Q ⋙ Φ ⟶
      termwise F hF ⋙ (scaledQuasiIso C Q D ls' ν').Q,
        ∀ R : Cplx C Q D ls ν, (∀ i, Projective (R.obj.X i)) → IsIso (α.app R) := by
  have h : HasUpperResolutions C Q D ls ν := hasUpperResolutions_of_isFiniteType hC ls ν
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨α, isIso_counit_app h α⟩
  · rintro ⟨α, hα⟩
    obtain ⟨Φ₀, α₀, hα₀, hiso⟩ := exists_isLeftDerivedFunctor C Q D h F hF
    set W := scaledQuasiIso C Q D ls ν
    set γ := Φ₀.leftDerivedLift α₀ W Φ α with hγ
    have hγR : ∀ R : Cplx C Q D ls ν, IsProjectiveCplx R → IsIso (γ.app (W.Q.obj R)) :=
      fun R hR => by
        have := hiso R hR
        have := hα R hR
        exact IsIso.of_isIso_fac_right (Φ₀.leftDerived_fac_app α₀ W Φ α R)
    refine ⟨α, (Φ₀.isLeftDerivedFunctor_iff_isIso_leftDerivedLift α₀ W Φ α).2 ?_⟩
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X => ?_
    obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv W).surjective X
    obtain ⟨R, ε, hR, hε⟩ := exists_resolution_cplx C Q D ls ν h K
    have h1 := hγR R hR
    have h2 : IsIso (W.Q.map ε) := W.Q_inverts ε ((scaledQuasiIso_iff C Q D ls ν ε).2 hε)
    have h3 : IsIso (Φ.map (W.Q.map ε)) := inferInstance
    have h4 : IsIso (γ.app (W.Q.obj R) ≫ Φ₀.map (W.Q.map ε)) := inferInstance
    exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ h3 h4 (γ.naturality (W.Q.map ε))

/-- **The left derived functor** of `F` exists, and it is unique up to isomorphism. -/
theorem exists_isLeftDerived_iff (hC : C.IsFiniteType) (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν')
    [F.Additive] (hF : IsDegreeBounded C Q D F) :
    ∃ Φ₀ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν',
      ∀ Φ, IsLeftDerived F hF Φ ↔ Nonempty (Φ ≅ Φ₀) := by
  obtain ⟨Φ₀, α₀, hα₀⟩ :=
    exists_isLeftDerived C Q D (hasUpperResolutions_of_isFiniteType hC ls ν) F hF
  refine ⟨Φ₀, fun Φ => ⟨fun ⟨α, hα⟩ => ?_, fun ⟨e⟩ => ?_⟩⟩
  · exact ⟨Functor.leftDerivedUnique Φ₀ Φ α α₀ (scaledQuasiIso C Q D ls ν)⟩
  · exact ⟨_, (Functor.isLeftDerivedFunctor_iff_of_iso (LF := Φ) (LF' := Φ₀) _ α₀ _ e rfl).2 hα₀⟩

end FoamCat.Webster

end
