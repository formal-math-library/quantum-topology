import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.BaseChange
import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.Ordinary
import Canon.Lemmas.ComplementaryLemmas.Spectral.Pi0Localization
import Canon.Lemmas.ComplementaryLemmas.Spectral.SchemesOver
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.SemilinearTransport
import Canon.Lemmas.ComplementaryLemmas.HomotopyModule.SelfModule

/-!
# Finiteness, projectivity and rank from finite flat structures
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet ComplementaryLemmas.Spectral
open EInfinityRingSpace
open scoped Topology Topology.Homotopy

noncomputable section

namespace ComplementaryLemmas.FiniteFlat

variable {P : Operad.EInfinityPair.{u}}

variable {k : Type u} [CommRing k] {B B' : Under (ofCommRing P k)} (f : B ⟶ B')

/-- The module `π₀` of an algebra that is regarded as a module. -/
theorem exists_semilinear {M : B'.right.RingSpaceHomotopyModule} (hM : M.IsSelf)
    (s : (restrictScalars f.right M).FiniteFlatStructure) :
    ∃ (e : s.R.ring ≃+* Components B) (ψ : s.mod 0 ≃+ Components B'),
      ∀ r m, ψ (r • m) = Spectral.componentsMap f (e r) * ψ m := by
  obtain ⟨φ, hadd, hmul⟩ := HomotopyModule.exists_pi0Equiv hM
  let e : s.R.ring ≃+* Components B := { s.R.equiv with
    map_mul' := s.R.map_mul
    map_add' := s.R.map_add }
  let ψ : s.mod 0 ≃+ Components B' := { (s.equiv 0).trans φ.symm with
    map_add' := fun x y ↦ φ.symm_apply_eq.2 ((s.map_add 0 x y).trans ((congrArg₂ (· * ·)
      (φ.apply_symm_apply _) (φ.apply_symm_apply _)).symm.trans (hadd _ _).symm)) }
  refine ⟨e, ψ, fun r m ↦ φ.symm_apply_eq.2 ?_⟩
  obtain ⟨a, ha⟩ := ZerothHomotopy.mk_surjective (s.R.equiv r)
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (s.equiv 0 m)
  obtain ⟨b, hb⟩ := ZerothHomotopy.mk_surjective (ψ m)
  let g := f.right.toContinuousMap
  let γ' : Ω^ (Fin 2) (M.seq.space 2) (M.seq.base 2) :=
    ⟨⟨fun t ↦ M.act 2 (g a, γ t), by fun_prop⟩, fun t ht ↦
      (congrArg (fun y ↦ M.act 2 (g a, y)) (γ.2 t ht)).trans (M.act_base 2 _)⟩
  have h₁ := s.map_smul 0 a γ γ' fun _ ↦ rfl
  have h₂ := hmul (g a) b γ γ'
    ((congrArg φ hb).trans ((φ.apply_symm_apply _).trans hγ.symm)) fun _ ↦ rfl
  rw [ha, Equiv.symm_apply_apply, show (⟦γ⟧ : _) = s.equiv 0 m from hγ,
    Equiv.symm_apply_apply] at h₁
  refine h₁.trans (h₂.symm.trans (congrArg φ ?_))
  exact congrArg₂ B'.right.pi0Mul (congrArg (Spectral.componentsMap f) ha) hb

variable {R : CommRingCat.{u}} {S S' : CommAlgCat.{u} R} {φ : S ⟶ S'}

/-- **A finite flat algebra is finitely generated and projective.** -/
theorem finite_projective_rank_of_finiteFlatStructure {B B' : Under (ofCommRing P R)} (f : B ⟶ B')
    {M : B'.right.RingSpaceHomotopyModule} (hM : M.IsSelf)
    (s : (restrictScalars f.right M).FiniteFlatStructure)
    (i : Arrow.mk ((pi0Algebra P R).map f) ≅ Arrow.mk φ) :
    letI := φ.hom.toRingHom.toAlgebra
    Module.Finite S S' ∧ Module.Projective S S' ∧ ∀ q, ∃ p, Module.rankAtStalk (R := S) S' q =
      Module.rankAtStalk (R := s.R.ring) (s.mod 0) p := by
  obtain ⟨e, ψ, h⟩ := exists_semilinear f hM s
  let _ := φ.hom.toRingHom.toAlgebra
  have := s.isFiniteFlatGraded.1
  have := s.isFiniteFlatGraded.2.1
  let g : Components B ≃ₐ[R] S := CommAlgCat.algEquivOfIso (Arrow.leftFunc.mapIso i)
  let g' : Components B' ≃ₐ[R] S' := CommAlgCat.algEquivOfIso (Arrow.rightFunc.mapIso i)
  have hi (x : Components B) : g' (Spectral.componentsMap f x) = φ.hom (g x) :=
    (ConcreteCategory.congr_hom (Arrow.w i.hom) x).symm
  refine finite_projective_rank_of_semilinear (e.trans g.toRingEquiv)
    (ψ.trans g'.toRingEquiv.toAddEquiv) fun r m ↦ ?_
  exact (congrArg g' (h r m)).trans ((map_mul g' _ _).trans (congrArg (· * g' (ψ m)) (hi (e r))))

/-- An arrow after an isomorphism. -/
def arrowIso {D : Type*} [Category* D] {X X' Y : D} (α : X ≅ X') (ψ : X' ⟶ Y) :
    Arrow.mk (α.hom ≫ ψ) ≅ Arrow.mk ψ :=
  Arrow.isoMk α (Iso.refl _) (by simp)

end ComplementaryLemmas.FiniteFlat

end
