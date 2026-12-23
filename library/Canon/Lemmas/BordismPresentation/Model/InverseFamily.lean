/-
Inverses of smooth families of diffeomorphisms of a vector space.
-/
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Inverse families

A smooth family of bijections of a finite-dimensional space, each with injective differential,
is inverted by a smooth family: together with the parameter it is one smooth bijection of the
product whose differential is injective, hence a diffeomorphism.

## Main results

* `BordismPresentation.exists_smoothInverseFamily`: the inverse family.
-/

open Function
open scoped ContDiff Manifold

noncomputable section

namespace BordismPresentation

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The inverses of a smooth family of bijections with injective differentials form a smooth
family.** -/
theorem exists_smoothInverseFamily {φ : ℝ → P → P}
    (hφ : ContDiff ℝ ∞ fun p : ℝ × P => φ p.1 p.2) (hb : ∀ t, Bijective (φ t))
    (hd : ∀ t q, Injective (fderiv ℝ (φ t) q)) :
    ∃ ψ : ℝ → P → P, ContDiff ℝ ∞ (fun p : ℝ × P => ψ p.1 p.2) ∧
      (∀ t q, ψ t (φ t q) = q) ∧ ∀ t q, φ t (ψ t q) = q := by
  let Φ : ℝ × P → ℝ × P := fun p => (p.1, φ p.1 p.2)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk hφ
  have hbij : Bijective Φ := by
    refine ⟨fun p p' e => ?_, fun p => ⟨(p.1, surjInv (hb p.1).2 p.2), ?_⟩⟩
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      exact Prod.ext e₁ ((hb p'.1).1 (by rw [← e₂, e₁]))
    · exact Prod.ext rfl (surjInv_eq (hb p.1).2 p.2)
  -- an endomorphism of a finite-dimensional space without kernel is onto
  have hder : ∀ p, Bijective (fderiv ℝ Φ p) := by
    rintro ⟨t, q⟩
    have hinj : Injective (fderiv ℝ Φ (t, q)) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      have hw' : (w.1, fderiv ℝ (fun p : ℝ × P => φ p.1 p.2) (t, q) w) = 0 := by
        rw [← hw]
        exact (congrArg (fun L : ℝ × P →L[ℝ] ℝ × P => L w)
          ((hasFDerivAt_fst.prodMk
            (hφ.differentiable (by simp) (t, q)).hasFDerivAt).fderiv)).symm
      obtain ⟨hw₁, hw₂⟩ := Prod.mk_eq_zero.1 hw'
      rw [show w = ((0 : ℝ), w.2) from Prod.ext hw₁ rfl] at hw₂
      have hs : HasFDerivAt (φ t) ((fderiv ℝ (fun p : ℝ × P => φ p.1 p.2) (t, q)).comp
          (ContinuousLinearMap.inr ℝ ℝ P)) q :=
        (hφ.differentiable (by simp) (t, q)).hasFDerivAt.comp q (hasFDerivAt_prodMk_right t q)
      have h0 : fderiv ℝ (φ t) q w.2 = 0 := by
        rw [hs.fderiv]
        exact hw₂
      exact Prod.ext hw₁ (hd t q (h0.trans (map_zero _).symm))
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ Φ (t, q) : ℝ × P →ₗ[ℝ] ℝ × P))).1 hinj⟩
  obtain ⟨e, he⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv
    (E := ℝ × P) (F := ℝ × P) (n := ∞) (by simp) (f := Φ) (contMDiff_iff_contDiff.2 hΦ) hbij
    fun p => by rw [mfderiv_eq_fderiv]; exact hder p
  have hes : ContDiff ℝ ∞ e.symm := contMDiff_iff_contDiff.1 e.symm.contMDiff
  have hfst : ∀ p, (e.symm p).1 = p.1 := fun p => by
    have h := congrArg Prod.fst (e.apply_symm_apply p)
    rwa [he] at h
  refine ⟨fun t q => (e.symm (t, q)).2, hes.snd, fun t q => ?_, fun t q => ?_⟩
  · have h := e.symm_apply_apply (t, q)
    rw [he] at h
    exact congrArg Prod.snd h
  · have h := congrArg Prod.snd (e.apply_symm_apply (t, q))
    rw [he] at h
    show φ t (e.symm (t, q)).2 = q
    simpa [Φ, hfst] using h

end BordismPresentation

end
