import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.SectionsModel
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalGenerator
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Mathlib.RingTheory.Flat.Basic

/-!
# A generator descends along a flat change of base

Let `M` be a line bundle on a scheme proper over a Noetherian ring `A`, flat over `A`, and `A'` a
flat local `A`-algebra over which `M` becomes trivial and the functions are those of `A'`. Then
some global section of `M` becomes a generator over `A'`. For a field extension this says that a
line bundle trivial after the extension is trivial; for a local ring of `A` it spreads triviality
to a neighbourhood.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_section_isGenerator_pullback`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits TensorProduct ModuleCat

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A A' : CommRingCat.{u}} [IsNoetherianRing A] [IsLocalRing A'] {X X' : Scheme.{u}}
  {f : X ⟶ Spec A} [IsProper f] {f' : X' ⟶ Spec A'} {g : X' ⟶ X} {M : X.Modules}

/-- A line bundle on a proper flat family, trivial after a flat local change of base with the
functions of the new base, has a section generating after the change. -/
theorem exists_section_isGenerator_pullback (φ : A ⟶ A') (hφ : φ.hom.Flat)
    (H : IsPullback g f' f (Spec.map φ)) (hM : M.IsInvertible) (hflat : IsFlatOverSpec f M)
    (hconst : Function.Bijective (baseToSections f' ⊤))
    (htriv : Nonempty ((pullback g).obj M ≅ SheafOfModules.unit X'.ringCatSheaf)) :
    ∃ z : Γ(M, ⊤), IsGenerator ((pullback g).obj M)
      (pullbackSectionHom g M (show (⊤ : X'.Opens) ≤ g ⁻¹ᵁ ⊤ from le_rfl) z) := by
  classical
  have := hM.isQuasicoherent
  have hco : coherent M := ⟨inferInstance, fun W hW =>
    have := hM.invertible_sections hW
    inferInstance⟩
  obtain ⟨K₀, K₁, d, -, -, e, -, hbase⟩ := exists_sectionsModel f hco hflat
  obtain ⟨e', he', he'x⟩ := hbase φ f' g H
  obtain ⟨ι⟩ := htriv
  let z₀ : Γ((pullback g).obj M, ⊤) := ι.inv.app ⊤ (1 : Γ(X', ⊤))
  have hz₀ : IsGenerator ((pullback g).obj M) z₀ := isGenerator_of_iso_unit ι
  by_contra! hne
  let P : Γ((pullback g).obj M, ⊤) → Prop := fun t =>
    ∃ r ∈ IsLocalRing.maximalIdeal A', t = baseToSections f' ⊤ r • z₀
  have hP₁ : ∀ z : Γ(M, ⊤),
      P (pullbackSectionHom g M (show (⊤ : X'.Opens) ≤ g ⁻¹ᵁ ⊤ from le_rfl) z) := fun z => by
    obtain ⟨s, hs⟩ := (hz₀ ⊤ le_rfl).2 (pullbackSectionHom g M (le_rfl : ⊤ ≤ g ⁻¹ᵁ ⊤) z)
    dsimp only at hs
    rw [res_self] at hs
    obtain ⟨r, rfl⟩ := hconst.2 s
    refine ⟨r, fun hr => hne z ?_, hs.symm⟩
    exact hs ▸ hz₀.unit_smul (hr.map _)
  have hadd : ∀ {t t'}, P t → P t' → P (t + t') := fun ⟨r, hr, h⟩ ⟨r', hr', h'⟩ =>
    ⟨r + r', Ideal.add_mem _ hr hr', by rw [h, h', map_add, add_smul]⟩
  have hzero : P 0 := ⟨0, zero_mem _, by rw [map_zero, zero_smul]⟩
  have hsmul : ∀ (c : A') {t}, P t → P (baseToSections f' ⊤ c • t) := fun c t ⟨r, hr, h⟩ =>
    ⟨c * r, Ideal.mul_mem_left _ c hr, by rw [h, map_mul, mul_smul]⟩
  algebraize [φ.hom]
  have hall : ∀ y, P (e' y) := fun y => by
    have hex : Function.Exact (LinearMap.lTensor A' (LinearMap.ker d.hom).subtype)
        (LinearMap.lTensor A' d.hom) :=
      Module.Flat.lTensor_exact A' (LinearMap.exact_subtype_ker_map d.hom)
    obtain ⟨w, hw⟩ := (hex y.1).1 y.2
    obtain ⟨y, hy⟩ := y
    change LinearMap.lTensor A' (LinearMap.ker d.hom).subtype w = y at hw
    subst hw
    induction w using TensorProduct.induction_on with
    | zero =>
      convert hzero
      rw [← map_zero e']
      exact congrArg e' (Subtype.ext (map_zero _))
    | tmul c x =>
      have hx : ((1 : A') ⊗ₜ[A] x.1 : A' ⊗[A] K₀) ∈
          LinearMap.ker ((extendScalars.{u, u, u} φ.hom).map d).hom := by
        change (1 : A') ⊗ₜ[A] d.hom x.1 = 0
        rw [show d.hom x.1 = 0 from x.2, TensorProduct.tmul_zero]
      have key := hsmul c (hP₁ (e x))
      rw [← he'x x hx, ← he'] at key
      convert key using 2
      refine Subtype.ext ?_
      change c ⊗ₜ[A] x.1 = c • ((1 : A') ⊗ₜ[A] x.1)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add w w' hw hw' =>
      have h₁ : LinearMap.lTensor A' (LinearMap.ker d.hom).subtype w ∈
          LinearMap.ker ((extendScalars.{u, u, u} φ.hom).map d).hom := (hex _).2 ⟨w, rfl⟩
      have h₂ : LinearMap.lTensor A' (LinearMap.ker d.hom).subtype w' ∈
          LinearMap.ker ((extendScalars.{u, u, u} φ.hom).map d).hom := (hex _).2 ⟨w', rfl⟩
      convert hadd (hw h₁) (hw' h₂)
      rw [← map_add]
      exact congrArg e' (Subtype.ext (map_add _ w w'))
  obtain ⟨r, hr, h⟩ := hall (e'.symm z₀)
  rw [e'.apply_symm_apply] at h
  have h1 : baseToSections f' ⊤ r = 1 := (hz₀ ⊤ le_rfl).1 (by
    dsimp only
    rw [res_self, one_smul]
    exact h.symm)
  exact (IsLocalRing.maximalIdeal.isMaximal A').ne_top ((Ideal.eq_top_iff_one _).2
    (hconst.1 (h1.trans (map_one (baseToSections f' ⊤).hom).symm) ▸ hr))

end AlgebraicGeometry.Scheme.Modules

end
