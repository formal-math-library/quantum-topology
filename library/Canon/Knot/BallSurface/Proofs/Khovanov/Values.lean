/-
Formal values of one cobordism, read on chains of labelled states.
-/
import Canon.Bridge.Proofs.BarNatan.CobordismValue
import Canon.Bridge.Proofs.BarNatan.SaddleValue
import Canon.Bridge.Proofs.BarNatan.UpToSign
import Canon.Bridge.Proofs.ClarkMorrisonWalker.TrackEnds
import Canon.Bridge.Proofs.LevineZemke.PointCalculus
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FormalChains

/-!
# Formal values of one cobordism

Homotopic maps of formal brackets act alike on the cycles of labelled states, up to boundaries.
So formal values of one cobordism act alike up to one sign, and those of two cobordisms that undo
each other cancel.

## Main results

* `TopologicalFour.BallSurfaces.eqOnHomology_of_homotopy`;
* `TopologicalFour.BallSurfaces.exists_eqOnHomology_of_toKobUpToSign_map_eq`.
-/

noncomputable section

open CategoryTheory
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology (EqOnHomology formalChains familyChains isPlanar_diagram chainFamily
  FormalFamily khovanovDifferential)
open Canon.LinkCobordism (drawnBracket)
open Canon.VirtualTangleDiagram (ofLinkDiagram)

attribute [local instance] Mat_.linear

namespace TopologicalFour.BallSurfaces

/-- Homotopic maps of formal brackets act alike on cycles, up to boundaries. -/
theorem eqOnHomology_of_homotopy {R : Type*} [CommRing R] {D D' : Canon.LinkDiagram}
    {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
    {φ ψ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'}
    (hP : D.IsPlanar) (hP' : D'.IsPlanar) (H : Homotopy φ ψ) :
    EqOnHomology R (formalChains R φ) (formalChains R ψ) := by
  intro z hz
  refine ⟨familyChains R H.hom z, ?_⟩
  have e₁ := Canon.LinkHomology.familyChains_comp (R := R) (H.hom : FormalFamily hD hD')
    ((ofLinkDiagram D').bracket ℤ hD').d (· - 1)
    fun r r' h => H.zero r r' fun e => h (eq_sub_of_add_eq e)
  have e₂ := Canon.LinkHomology.familyChains_comp (R := R)
    (((ofLinkDiagram D).bracket ℤ hD).d : FormalFamily hD hD) (H.hom : FormalFamily hD hD')
    (· + 1) fun r r' h => HomologicalComplex.shape _ _ _ fun e => h e.symm
  rw [Canon.LinkHomology.familyChains_differential hP'] at e₁
  rw [Canon.LinkHomology.familyChains_differential hP] at e₂
  have hfam : chainFamily φ = fun r r'' => chainFamily ψ r r'' +
      (H.hom r (r - 1) ≫ ((ofLinkDiagram D').bracket ℤ hD').d (r - 1) r'' +
        ((ofLinkDiagram D).bracket ℤ hD).d r (r + 1) ≫ H.hom (r + 1) r'') := by
    funext r r''
    by_cases h : r = r''
    · subst h
      rw [Canon.LinkHomology.chainFamily_self, Canon.LinkHomology.chainFamily_self, H.comm r,
        dNext_eq H.hom (show (ComplexShape.up ℤ).Rel r (r + 1) from rfl),
        prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (r - 1) r from sub_add_cancel r 1)]
      abel
    · rw [Canon.LinkHomology.chainFamily_of_ne _ h, Canon.LinkHomology.chainFamily_of_ne _ h,
        HomologicalComplex.shape _ _ _ (fun e => h ((sub_add_cancel r 1).symm.trans e)),
        H.zero (r + 1) r'' (fun e => h (add_right_cancel e).symm), Limits.comp_zero,
        Limits.comp_zero, add_zero, add_zero]
  have e := congrArg (familyChains R) hfam
  rw [Canon.LinkHomology.familyChains_add, Canon.LinkHomology.familyChains_add, ← e₁, ← e₂] at e
  have e' := LinearMap.congr_fun e z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, hz, map_zero, add_zero] at e'
  rw [formalChains, formalChains, e', add_sub_cancel_left]

/-- Homotopic maps of formal brackets up to sign act on cycles alike, up to that sign. -/
theorem exists_eqOnHomology_of_toKobUpToSign_map_eq (R : Type*) [CommRing R]
    {Z Z' : Canon.DrawnDiagram} {φ φ' : drawnBracket Z ⟶ drawnBracket Z'}
    (h : (toKobUpToSign ℤ).map φ = (toKobUpToSign ℤ).map φ') :
    ∃ σ : ℤˣ, EqOnHomology R (formalChains R φ) ((σ : ℤ) • formalChains R φ') := by
  rcases (BarNatan.toKobUpToSign_map_eq_iff _ _).1 h with h | h <;> obtain ⟨H⟩ := h <;>
    have e := eqOnHomology_of_homotopy (R := R) (isPlanar_diagram _) (isPlanar_diagram _) H
  · exact ⟨1, by simpa using e⟩
  · rw [Canon.LinkHomology.formalChains_neg] at e
    exact ⟨-1, by simpa using e⟩

end TopologicalFour.BallSurfaces
