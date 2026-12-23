import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact

/-!
# Cokernels of modules localizing on an affine open

Let `X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be exact with `X₁` and `X₂` localizing on an affine open `U`, not
necessarily quasi-coherent elsewhere. On every affine open inside `U` the sections are exact, and
`X₃` is localizing on `U`.

## Main results

* `IsLocalizingOn.exact_sections`: exactness of sections.
* `IsLocalizingOn.cokernel`: the cokernel is localizing.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {U : X.Opens} {S : ShortComplex X.Modules}

/-- Sections on an affine open inside `U` of a right exact sequence of modules localizing on
`U`. -/
theorem IsLocalizingOn.exact_sections (hU : IsAffineOpen U) (hS : S.Exact) [Epi S.g]
    (h₁ : S.X₁.IsLocalizingOn U) (h₂ : S.X₂.IsLocalizingOn U) {W : X.Opens} (hW : IsAffineOpen W)
    (hWU : W ≤ U) : Function.Exact (S.f.app W) (S.g.app W) ∧ Function.Surjective (S.g.app W) := by
  let R := restrictFunctor hU.fromSpec
  have : R.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint R
  let hS' : IsColimit (CokernelCofork.ofπ (R.map S.g) (S.map R).zero) :=
    CokernelCofork.mapIsColimit _ hS.gIsCokernel R
  have hex : (S.map R).Exact := (S.map R).exact_of_g_is_cokernel hS'
  have : Epi (R.map S.g) := R.map_epi S.g
  have : (R.obj S.X₁).IsQuasicoherent := h₁.isQuasicoherent_restrict_fromSpec hU
  have : (R.obj S.X₂).IsQuasicoherent := h₂.isQuasicoherent_restrict_fromSpec hU
  have hq : (R.obj S.X₃).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent.{u} (Spec Γ(X, U)).ringCatSheaf).prop_of_iso
      ((cokernelIsCokernel (R.map S.f)).coconePointUniqueUpToIso hS')
      (isQuasicoherent_cokernel (R.map S.f))
  have : (S.map R).X₁.IsQuasicoherent := ‹(R.obj S.X₁).IsQuasicoherent›
  have : (S.map R).X₂.IsQuasicoherent := ‹(R.obj S.X₂).IsQuasicoherent›
  have : (S.map R).X₃.IsQuasicoherent := hq
  let D : (Spec Γ(X, U)).Opens := hU.fromSpec ⁻¹ᵁ W
  have hD : hU.fromSpec ''ᵁ D = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hU.opensRange_fromSpec, inf_eq_right]
    exact hWU
  have hA : IsAffineOpen D := (hU.fromSpec.isAffineOpen_iff_of_isOpenImmersion).1 (hD ▸ hW)
  rw [← hD]
  refine ⟨fun x ↦ ⟨fun hx ↦ exists_app_eq_of_exact_of_isAffineOpen hA hex x hx, ?_⟩,
    app_surjective_of_epi hA (R.map S.g)⟩
  rintro ⟨y, rfl⟩
  exact congr(Hom.app $(S.zero) _ y)

/-- The cokernel of a map of modules localizing on an affine open is localizing there. -/
theorem IsLocalizingOn.cokernel (hU : IsAffineOpen U) (hS : S.Exact) [Epi S.g]
    (h₁ : S.X₁.IsLocalizingOn U) (h₂ : S.X₂.IsLocalizingOn U) : S.X₃.IsLocalizingOn U := by
  have hsurj : Function.Surjective (S.g.app U) := (exact_sections hU hS h₁ h₂ hU le_rfl).2
  refine ⟨fun f s ↦ ?_, fun f t ht ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := (exact_sections hU hS h₁ h₂ (hU.basicOpen f) (X.basicOpen_le f)).2 s
    obtain ⟨n, t, ht⟩ := h₂.exists_lift f z
    exact ⟨n, S.g.app U t, by rw [res_app, ht, Hom.app_smul]⟩
  · obtain ⟨t, rfl⟩ := hsurj t
    rw [res_app] at ht
    obtain ⟨w, hw⟩ := ((exact_sections hU hS h₁ h₂ (hU.basicOpen f) (X.basicOpen_le f)).1 _).1 ht
    obtain ⟨m, w', hw'⟩ := h₁.exists_lift f w
    obtain ⟨j, hj⟩ := h₂.exists_torsion f (f ^ m • t - S.f.app U w') (by
      rw [show ∀ x y : Γ(S.X₂, U), S.X₂.res (X.basicOpen_le f) (x - y) =
        S.X₂.res _ x - S.X₂.res _ y from fun x y ↦ map_sub _ x y, res_smul, res_app, hw',
        Hom.app_smul, hw, map_pow, sub_self])
    refine ⟨j + m, ?_⟩
    have h := congr(S.g.app U $hj)
    rw [Hom.app_smul, map_sub, Hom.app_smul, map_zero, smul_sub, ← mul_smul, ← pow_add,
      show S.g.app U (S.f.app U w') = 0 from congr(Hom.app $(S.zero) U w'), smul_zero,
      sub_zero] at h
    exact h

end AlgebraicGeometry.Scheme.Modules
