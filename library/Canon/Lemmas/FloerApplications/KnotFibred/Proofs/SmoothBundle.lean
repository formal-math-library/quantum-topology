/-
A knot of the 3-sphere is fibred exactly when its complement is a smooth bundle over the circle.
-/
import Canon.Lemmas.FloerApplications.KnotFibred.AngleBundle
import Canon.Lemmas.FloerApplications.KnotFibred.BindingPage
import Canon.Lemmas.FloerApplications.KnotFibred.Proofs.SmoothFibration

/-!
# Fibred knots have smooth fibrations

The definition of a fibred knot asks for a topological bundle whose fibres close up to smooth
surfaces.  For a knot of the 3-sphere the bundle can be chosen smooth.

## Main results

* `Knot.isFibred_iff_exists_smoothBundle`
-/

open scoped Manifold ContDiff
open Metric Set FarFloer.FibredDetection

noncomputable section

namespace Knot

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- **Fibred knots have smooth fibrations.**  A knot of the 3-sphere is fibred exactly when its
complement is the total space of a smooth fibre bundle over the circle whose fibres are the
interiors of Seifert surfaces of the knot. -/
theorem isFibred_iff_exists_smoothBundle
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsFibred K ↔ ∃ p : ↥K.complement → Circle,
      (∀ z, ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
        (_ : IsManifold (𝓡 2) ∞ F) (e : Bundle.Trivialization F p), z ∈ e.baseSet ∧
        ContMDiffOn (𝓡 3) ((𝓡 1).prod (𝓡 2)) ∞ e e.source ∧
        ContMDiffOn ((𝓡 1).prod (𝓡 2)) (𝓡 3) ∞ e.toOpenPartialHomeomorph.symm e.target) ∧
      ∀ z, IsSeifertSurface K (closure (Subtype.val '' (p ⁻¹' {z}))) := by
  constructor
  · intro hK
    obtain ⟨k, hk⟩ := K.exists_isotopic_toSphere
    obtain ⟨Ψ, hΨ⟩ := hk.exists_mapDiffeo_sphere
    have hk' : IsFibred k.toSphere := hΨ ▸ (isFibred_mapDiffeo_iff K Ψ).2 hK
    have hcar : K.carrier = Ψ.symm '' k.toSphere.carrier := by
      rw [← hΨ, Link.carrier_mapDiffeo, image_image]
      simp
    obtain ⟨f, hf, hf0, hfsub, hfreg⟩ := exists_bindingFunction_of_isFibred hk'
    obtain ⟨Φ, hΦ, hΦf, hrad, hsub, hreg⟩ := exists_regularExtension hf hfsub hfreg
    have hzero : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Φ x = 0 ↔ x ∈ k.toSphere.carrier := fun x => by rw [hΦf, hf0]
    obtain ⟨u, -, hu⟩ := exists_isFibreSurface_level k hf hf0 hfsub hfreg
    obtain ⟨g, hg⟩ := hu.isSeifertSurface.1
    have hlevel : {x | (star (u : ℂ) * f x).im = 0 ∧ 0 ≤ (star (u : ℂ) * f x).re} =
        anglePage Φ u := Set.ext fun x => by simp [anglePage, hΦf]
    obtain ⟨p, hp, hpΦ, -⟩ := exists_isFibration_angle hΦ hrad hzero hsub hreg u (hlevel ▸ hg)
    let c : ↥k.toSphere.complement ≃ₜ ↥K.complement := complHomeomorph Ψ.symm.toHomeomorph hcar
    have hc : ContMDiff (𝓡 3) (𝓡 3) ∞ c :=
      Manifold.contMDiff_opens_iff.2 (Ψ.symm.contMDiff.comp contMDiff_subtype_val)
    have hc' : ContMDiff (𝓡 3) (𝓡 3) ∞ c.symm :=
      Manifold.contMDiff_opens_iff.2 (Ψ.contMDiff.comp contMDiff_subtype_val)
    refine ⟨p ∘ c.symm, fun z => ?_, (hp.image Ψ.symm le_rfl hcar).2⟩
    obtain ⟨F, i₁, i₂, i₃, e, hz, he, he'⟩ :=
      exists_contMDiff_trivialization_angle hΦ hrad hzero hsub hreg hpΦ z
    exact ⟨F, i₁, i₂, i₃, e.compHomeomorph c.symm, hz, he.comp hc'.contMDiffOn fun x hx => hx,
      hc.comp_contMDiffOn he'⟩
  · rintro ⟨p, hp, hS⟩
    refine ⟨p, fun z => ?_, hS⟩
    obtain ⟨F, _, _, _, e, hz, -⟩ := hp z
    exact ⟨e.transFiberHomeomorph (e.preimageSingletonHomeomorph hz).symm, hz⟩

end Knot

end
