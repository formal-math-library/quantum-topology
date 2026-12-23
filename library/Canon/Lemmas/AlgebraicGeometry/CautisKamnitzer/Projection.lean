/-
The projections between the varieties of chains are smooth.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.StackPoints

/-!
# The projection `Y_{k+1} → Y_k`

On the stack chart of a word the projection forgetting the last member is the projection of an
affine space along its last coordinate, so it is smooth of relative dimension one.

## Main results

* `CautisKamnitzer.smoothOfRelativeDimension_truncateHom`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Scheme

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Adjoining one variable is standard smooth of relative dimension one. -/
theorem MvPolynomial.isStandardSmoothOfRelativeDimension_rename_castSucc (R : Type) [CommRing R]
    (k : ℕ) :
    RingHom.IsStandardSmoothOfRelativeDimension 1
      (MvPolynomial.rename Fin.castSucc : MvPolynomial (Fin k) R →ₐ[R] _).toRingHom := by
  have h1 := (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).2
    (MvPolynomial.isStandardSmoothOfRelativeDimension_fin (MvPolynomial (Fin k) R) 1)
  let e : MvPolynomial (Fin (k + 1)) R ≃ₐ[R] MvPolynomial (Fin 1) (MvPolynomial (Fin k) R) :=
    (MvPolynomial.renameEquiv R ((finSumFinEquiv (m := k) (n := 1)).symm.trans
      (Equiv.sumComm _ _))).trans (MvPolynomial.sumAlgEquiv R (Fin 1) (Fin k))
  have he : e.toAlgHom.comp (MvPolynomial.rename Fin.castSucc) =
      IsScalarTower.toAlgHom R (MvPolynomial (Fin k) R) _ :=
    MvPolynomial.algHom_ext fun i => by
      have h : (finSumFinEquiv (m := k) (n := 1)).symm i.castSucc = Sum.inl i := by
        rw [Equiv.symm_apply_eq]
        rfl
      simp [e, h]
  have h2 := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 _
    e.symm.toRingEquiv h1
  rwa [show e.symm.toRingEquiv.toRingHom.comp (algebraMap (MvPolynomial (Fin k) R) _) =
      (MvPolynomial.rename Fin.castSucc : MvPolynomial (Fin k) R →ₐ[R] _).toRingHom from
    RingHom.ext fun x => e.injective ((e.apply_symm_apply _).trans (DFunLike.congr_fun he x).symm)]
    at h2

namespace CautisKamnitzer

open Chain

variable {N k : ℕ} {Y Y' : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)} {p' : Y' ⟶ Spec (.of ℂ)}

/-- The projection forgetting the last member is smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_truncateHom (hk : k + 1 ≤ N) (P : PointsModel N k p)
    (P' : PointsModel N (k + 1) p') {π : Y' ⟶ Y}
    (hπp : π ≫ p = p')
    (hπ : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints p A)
      (g' : complexAlgebraPoints p' A), g.1 = g'.1 ≫ π →
        P.pointsEquiv A g = (P'.pointsEquiv A g').truncate) :
    SmoothOfRelativeDimension 1 π := by
  have huniv (w : ℕ → Fin 2) : ∃ (L : Chain (MvPolynomial (Fin k) ℂ) N k)
      (L₁ : Chain (MvPolynomial (Fin (k + 1)) ℂ) N (k + 1)),
      IsStackUniversal w (show k ≤ N by omega) L ∧ IsStackUniversal w hk L₁ ∧
        L₁.truncate = L.map (MvPolynomial.rename Fin.castSucc :
          MvPolynomial (Fin k) ℂ →ₐ[ℂ] MvPolynomial (Fin (k + 1)) ℂ).toRingHom := by
    obtain ⟨L, hL⟩ := exists_universal_stackFrame w (show k ≤ N by omega)
    obtain ⟨L₁, htr, h₁⟩ := exists_universal_step w (show k < N by omega) hL.1 hL.2
    exact ⟨L, L₁, hL, h₁, htr⟩
  choose L L₁ hL hL₁ htr using huniv
  choose w hw using exists_mem_range_stackPoint hk P'
  let 𝒰 : Y'.OpenCover := Scheme.Cover.mkOfCovers Y'
    (fun _ => Spec (.of (MvPolynomial (Fin (k + 1)) ℂ)))
    (fun y => ((P'.pointsEquiv _).symm (L₁ (w y))).1)
    (fun y => ⟨y, hw y _ (hL₁ (w y))⟩)
    (fun y => isOpenImmersion_stackPoint P' (hL₁ (w y)))
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension 1) 𝒰).2
    fun y => ?_
  change SmoothOfRelativeDimension 1 (((P'.pointsEquiv _).symm (L₁ (w y))).1 ≫ π)
  obtain ⟨g, hg⟩ := exists_point_comp π hπp ((P'.pointsEquiv _).symm (L₁ (w y)))
  have h := hπ _ g _ hg
  rw [(P'.pointsEquiv _).apply_symm_apply, htr] at h
  rw [← hg, show g = (P.pointsEquiv _).symm _ from ((Equiv.symm_apply_eq _).2 h.symm).symm,
    pointsEquiv_symm_map]
  have := isOpenImmersion_stackPoint P (hL (w y))
  have : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom
      (MvPolynomial.rename Fin.castSucc :
        MvPolynomial (Fin k) ℂ →ₐ[ℂ] MvPolynomial (Fin (k + 1)) ℂ).toRingHom)) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      (MvPolynomial.isStandardSmoothOfRelativeDimension_rename_castSucc ℂ k)
  exact inferInstanceAs (SmoothOfRelativeDimension (1 + 0) _)

end CautisKamnitzer
