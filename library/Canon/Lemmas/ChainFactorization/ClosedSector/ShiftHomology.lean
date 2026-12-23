/-
The homology of complexes under maps that lower degrees.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.GradedHomology
import Canon.Lemmas.ChainFactorization.DerivedExtension.ShiftPairing

/-!
# Homology and shifts

A quasi-isomorphism of degree `-k`, which commutes with the differentials up to `(-1) ^ k`, shifts
the homology.

* `ChainFactorization.ClosedSector.hasHomology_shift_iff`
-/

universe u u₁ u₂

noncomputable section

namespace ChainFactorization.ClosedSector

open CategoryTheory DirectSum DerivedExtension

variable {K : Type u} [Field K] {ι : Type u₁} {κ : Type u₂} {M : ComplexFamily.{u, u} K ι} {a : ι}
  {N : ComplexFamily.{u, u} K κ} {b : κ} {k : ℤ} {H : ℤ → ModuleCat.{u} K}
  {g : M.obj a →ₗ[K] N.obj b}

/-- Quasi-isomorphisms that lower degrees carry the homology forward. -/
theorem HasHomology.map_shift (h : HasHomology M a H)
    (hg : ∀ {n x}, x ∈ M.deg a n → g x ∈ N.deg b (n - k))
    (hq : IsHomologyIso (M.d a) (GComplex.koszul K k • N.d b) g) :
    HasHomology N b fun n => H (n + k) := by
  obtain ⟨f, hf, hq'⟩ := h
  refine ⟨fun n => g ∘ₗ f (n + k), fun n y => ?_, ?_⟩
  · have h := hg (hf (n + k) y)
    rwa [add_sub_cancel_right] at h
  have h₁ := isHomologyIso_smul (hq'.comp hq) k
  rw [smul_smul, GComplex.koszul_self, one_smul, smul_zero] at h₁
  let e : (⨁ n, H (n + k)) ≃ₗ[K] ⨁ n, H n :=
    (lequivCongrLeft K (M := fun n => H n) (Equiv.addRight k).symm).symm
  convert (IsHomologyIso.of_bijective (dM := 0) (dN := 0) (f := e.toLinearMap)
    (by simp) e.bijective).comp h₁ using 1
  refine DirectSum.linearMap_ext K fun n => LinearMap.ext fun y => ?_
  have he : e (lof K ℤ (fun n => H (n + k)) n y) = lof K ℤ (fun n => H n) (n + k) y :=
    lequivCongrLeft_symm_lof K
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, toModule_lof]

/-- Quasi-isomorphisms that lower degrees keep the homology up to the shift. -/
theorem hasHomology_shift_iff (hg : ∀ {n x}, x ∈ M.deg a n → g x ∈ N.deg b (n - k))
    (hq : IsHomologyIso (M.d a) (GComplex.koszul K k • N.d b) g) :
    HasHomology M a H ↔ HasHomology N b fun n => H (n + k) := by
  refine ⟨fun h => h.map_shift hg hq, fun h => (hasHomology_homology M a).congr fun n => ?_⟩
  obtain ⟨e⟩ := ((hasHomology_homology M a).map_shift hg hq).nonempty_homology_iso (n - k)
  obtain ⟨e'⟩ := h.nonempty_homology_iso (n - k)
  have h := e.symm ≪≫ e'
  rw [sub_add_cancel] at h
  exact ⟨h⟩

end ChainFactorization.ClosedSector
