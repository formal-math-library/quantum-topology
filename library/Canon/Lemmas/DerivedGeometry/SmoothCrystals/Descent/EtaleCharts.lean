import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.RingHom.Etale

/-!
# Affine opens with étale coordinates

A quasi-compact smooth scheme over a field is covered by finitely many affine opens whose rings of
functions are formally étale over polynomial rings in finitely many variables.

## Main results

* `DerivedGeometry.SmoothCrystals.exists_formallyEtale_chart`;
* `DerivedGeometry.SmoothCrystals.exists_finite_formallyEtale_cover`.
-/

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

/-- Every point of a smooth scheme over a field lies in an affine open whose functions are
formally étale over a polynomial ring in finitely many variables. -/
theorem exists_formallyEtale_chart (x : X.left) :
    ∃ W : X.left.Opens, x ∈ W ∧ IsAffineOpen W ∧ ∃ (σ : Type u) (_ : Finite σ)
      (_ : Algebra (MvPolynomial σ k) Γ(X.left, W)),
        IsScalarTower k (MvPolynomial σ k) Γ(X.left, W) ∧
          Algebra.FormallyEtale (MvPolynomial σ k) Γ(X.left, W) := by
  obtain ⟨U, hU, V, hV, hxV, e, hf⟩ := Smooth.exists_isStandardSmooth X.hom x
  have htop : U = ⊤ := top_le_iff.1 fun y _ => Subsingleton.elim (X.hom x) y ▸ e hxV
  subst htop
  have hsm : (algebraMap k Γ(X.left, V)).IsStandardSmooth :=
    RingHom.isStandardSmooth_respectsIso.right (X.hom.appLE ⊤ V e).hom
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv hf
  obtain ⟨d, g, hg, hge⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial hsm
  let ρ := MvPolynomial.renameEquiv k (Equiv.ulift.{u} : ULift.{u} (Fin d) ≃ Fin d)
  let g' : MvPolynomial (ULift.{u} (Fin d)) k →+* Γ(X.left, V) := g.comp ρ.toRingEquiv.toRingHom
  have hge' : g'.Etale := RingHom.Etale.respectsIso.right g ρ.toRingEquiv hge
  let := g'.toAlgebra
  have : Algebra.Etale (MvPolynomial (ULift.{u} (Fin d)) k) Γ(X.left, V) :=
    RingHom.etale_algebraMap.1 hge'
  exact ⟨V, hxV, hV, ULift.{u} (Fin d), inferInstance, g'.toAlgebra,
    IsScalarTower.of_algebraMap_eq fun c =>
      ((congrArg g (ρ.commutes c)).trans (RingHom.congr_fun hg c)).symm, inferInstance⟩

/-- A quasi-compact smooth scheme over a field is covered by finitely many affine opens whose
functions are formally étale over polynomial rings in finitely many variables. -/
theorem exists_finite_formallyEtale_cover [CompactSpace X.left] :
    ∃ (n : ℕ) (W : Fin n → X.left.Opens), (∀ x, ∃ i, x ∈ W i) ∧ (∀ i, IsAffineOpen (W i)) ∧
      ∀ i, ∃ (σ : Type u) (_ : Finite σ) (_ : Algebra (MvPolynomial σ k) Γ(X.left, W i)),
        IsScalarTower k (MvPolynomial σ k) Γ(X.left, W i) ∧
          Algebra.FormallyEtale (MvPolynomial σ k) Γ(X.left, W i) := by
  choose W hxW hW hσ using exists_formallyEtale_chart X
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (W x : Set X.left))
    (fun x => (W x).isOpen) fun x _ => Set.mem_iUnion.2 ⟨x, hxW x⟩
  refine ⟨t.card, fun i => W (t.equivFin.symm i), fun x => ?_, fun i => hW _, fun i => hσ _⟩
  obtain ⟨y, hyt, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact ⟨t.equivFin ⟨y, hyt⟩, by simpa using hy⟩

end DerivedGeometry.SmoothCrystals

end
