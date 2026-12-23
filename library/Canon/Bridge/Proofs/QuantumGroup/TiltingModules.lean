/-
Weyl filtrations and tilting modules in the two parts of the library.
-/
import Canon.Bridge.Proofs.Algebra.SubmoduleTransport
import Canon.Bridge.Proofs.QuantumGroup.WeylModules
import Canon.Other.Proofs.QuantumGroup.TiltingCategory
import Canon.Tilting.Category

/-!
# Weyl filtrations and tilting modules in the two parts of the library

On a space with the same action of the restricted quantum group and of the Lusztig quantum group
of the other part of the library the Weyl filtrations are the same, as are the dual Weyl filtrations and the
tilting property.

## Main statements

* `Tilting.hasWeylFiltration_iff_other`, `Tilting.hasDualWeylFiltration_iff_other`,
  `Tilting.isTilting_iff_other`: for a module over both algebras.
* `Tilting.isTilting_iff_tiltingModules`: for the two categories of modules.
-/

noncomputable section

namespace Tilting

open QuantumGroup
open Canon (LusztigSpecialisation)

variable {I : Type} (C : CartanDatum I)

/-- A natural vector as a dominant weight. -/
theorem isDominant_natCast (n : I → ℕ) : C.IsDominant fun i => (n i : ℤ) :=
  fun i => Int.natCast_nonneg (n i)

/-- A dominant weight is the vector of natural numbers of its values. -/
theorem natCast_toNat_eq {x : I → ℤ} (hx : C.IsDominant x) :
    (fun i => (((x i).toNat : ℕ) : ℤ)) = x :=
  funext fun i => Int.toNat_of_nonneg (hx i)

variable {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] (ζ : kˣ)
  {V : Type*} [AddCommGroup V] [Module k V]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [Module (LusztigSpecialisation C.toOther ζ) V]
  [IsScalarTower k (LusztigSpecialisation C.toOther ζ) V]
  (h : ∀ (u : RestrictedUq (RootDatum.rootLattice C) k ζ) (v : V),
    RestrictedUq.otherEquiv C k ζ u • v = u • v)

include h

/-- A subquotient is a Weyl module exactly when its transport is one of the other part of the library. -/
theorem nonempty_weylModule_iff_other
    (N M : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V) (n : I → ℕ) :
    Nonempty ((M ⧸ N.submoduleOf M) ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
        WeylModule C k ζ fun i => (n i : ℤ)) ↔
      Nonempty ((Submodule.transportEquiv (RestrictedUq.otherEquiv C k ζ) h M ⧸
          (Submodule.transportEquiv (RestrictedUq.otherEquiv C k ζ) h N).submoduleOf
            (Submodule.transportEquiv (RestrictedUq.otherEquiv C k ζ) h M))
        ≃ₗ[LusztigSpecialisation C.toOther ζ] LusztigSpecialisation.WeylModule C.toOther ζ n) := by
  obtain ⟨e, he⟩ := Submodule.exists_transportQuotientEquiv _ h N M
  obtain ⟨w, -, hw⟩ := exists_weylModuleOtherEquiv C k ζ n
  constructor
  · rintro ⟨f⟩
    refine ⟨{ e.symm.toAddEquiv.trans (f.toAddEquiv.trans w.toAddEquiv) with
      map_smul' := fun a' x => ?_ }⟩
    obtain ⟨a, rfl⟩ := (RestrictedUq.otherEquiv C k ζ).surjective a'
    obtain ⟨y, rfl⟩ := e.surjective x
    change w (f (e.symm (RestrictedUq.otherEquiv C k ζ a • e y))) = _ • w (f (e.symm (e y)))
    rw [← he, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_smul f, hw]
    rfl
  · rintro ⟨f⟩
    refine ⟨{ e.toAddEquiv.trans (f.toAddEquiv.trans w.symm.toAddEquiv) with
      map_smul' := fun a x => ?_ }⟩
    change w.symm (f (e (a • x))) = a • w.symm (f (e x))
    rw [he, map_smul f, LinearEquiv.symm_apply_eq, hw, LinearEquiv.apply_symm_apply]

/-- The Weyl filtrations are the same. -/
theorem hasWeylFiltration_iff_other :
    HasWeylFiltration C k ζ V ↔
      LusztigSpecialisation.HasWeylFiltration C.toOther ζ V := by
  let T := Submodule.transportEquiv (RestrictedUq.otherEquiv C k ζ) (V := V) h
  constructor
  · rintro ⟨m, F, h0, hm, hle, hstep⟩
    refine ⟨m, fun j => T (F j), ?_, ?_, fun j => ⟨T.monotone (hle j), ?_⟩⟩
    · exact (congrArg T h0).trans T.map_bot
    · exact (congrArg T hm).trans T.map_top
    · obtain ⟨⟨x, hx⟩, hiso⟩ := hstep j
      refine ⟨fun i => (x i).toNat, (nonempty_weylModule_iff_other C ζ h _ _ _).1 ?_⟩
      rw [natCast_toNat_eq C hx]
      exact hiso
  · rintro ⟨m, S, h0, hm, hstep⟩
    refine ⟨m, fun j => T.symm (S j), ?_, ?_, fun j => T.symm.monotone (hstep j).1, fun j => ?_⟩
    · exact (congrArg T.symm h0).trans T.symm.map_bot
    · exact (congrArg T.symm hm).trans T.symm.map_top
    · obtain ⟨n, hiso⟩ := (hstep j).2
      refine ⟨⟨_, isDominant_natCast C n⟩, (nonempty_weylModule_iff_other C ζ h _ _ _).2 ?_⟩
      simp only [T]
      exact hiso

/-- A subquotient is a dual Weyl module exactly when its transport is a contragredient of a
Weyl module of the other part of the library. -/
theorem nonempty_dualWeylModule_iff_other
    (N M : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V) (n : I → ℕ) :
    Nonempty ((M ⧸ N.submoduleOf M) ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
        DualWeylModule C k ζ fun i => (n i : ℤ)) ↔
      Canon.IsContragredientOf k (LusztigSpecialisation C.toOther ζ)
        (Submodule.transportEquiv (RestrictedUq.otherEquiv C k ζ) h M ⧸
          (Submodule.transportEquiv (RestrictedUq.otherEquiv C k ζ) h N).submoduleOf
            (Submodule.transportEquiv (RestrictedUq.otherEquiv C k ζ) h M))
        (LusztigSpecialisation.WeylModule C.toOther ζ n) := by
  obtain ⟨e, he⟩ := Submodule.exists_transportQuotientEquiv _ h N M
  obtain ⟨w, -, hw⟩ := exists_weylModuleOtherEquiv C k ζ n
  constructor
  · rintro ⟨f⟩
    refine ⟨e.symm.trans ((f.restrictScalars k).trans w.symm.dualMap), fun a' x v => ?_⟩
    obtain ⟨a, rfl⟩ := (RestrictedUq.otherEquiv C k ζ).surjective a'
    obtain ⟨y, rfl⟩ := e.surjective x
    let φ : DualWeylModule C k ζ (fun i => (n i : ℤ)) →
      Module.Dual k (WeylModule C k ζ fun i => (n i : ℤ)) := id
    change φ (f (e.symm (RestrictedUq.otherEquiv C k ζ a • e y))) (w.symm v) =
      φ (f (e.symm (e y)))
        (w.symm (HopfAlgebra.antipode k (RestrictedUq.otherEquiv C k ζ a) • v))
    rw [← he, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_smul f,
      ← RestrictedUq.otherEquiv_antipode]
    have hv : w.symm (RestrictedUq.otherEquiv C k ζ (HopfAlgebra.antipode k a) • v) =
        HopfAlgebra.antipode k a • w.symm v := by
      rw [LinearEquiv.symm_apply_eq, hw, LinearEquiv.apply_symm_apply]
    rw [hv]
    rfl
  · rintro ⟨g, hg⟩
    let f : (M ⧸ N.submoduleOf M) ≃ₗ[k] DualWeylModule C k ζ fun i => (n i : ℤ) :=
      e.trans (g.trans w.dualMap)
    refine ⟨{ f.toAddEquiv with map_smul' := fun a x => ?_ }⟩
    refine LinearMap.ext fun v => ?_
    change g (e (a • x)) (w v) =
      g (e x) (w (WeylModule.action C k ζ (fun i => (n i : ℤ)) (HopfAlgebra.antipode k a) v))
    rw [he, hg, ← WeylModule.smul_eq_action, hw, RestrictedUq.otherEquiv_antipode]

/-- The dual Weyl filtrations are the same. -/
theorem hasDualWeylFiltration_iff_other :
    HasDualWeylFiltration C k ζ V ↔
      LusztigSpecialisation.HasDualWeylFiltration C.toOther ζ V := by
  let T := Submodule.transportEquiv (RestrictedUq.otherEquiv C k ζ) (V := V) h
  constructor
  · rintro ⟨m, F, h0, hm, hle, hstep⟩
    refine ⟨m, fun j => T (F j), ?_, ?_, fun j => ⟨T.monotone (hle j), ?_⟩⟩
    · exact (congrArg T h0).trans T.map_bot
    · exact (congrArg T hm).trans T.map_top
    · obtain ⟨⟨x, hx⟩, hiso⟩ := hstep j
      refine ⟨fun i => (x i).toNat, (nonempty_dualWeylModule_iff_other C ζ h _ _ _).1 ?_⟩
      rw [natCast_toNat_eq C hx]
      exact hiso
  · rintro ⟨m, S, h0, hm, hstep⟩
    refine ⟨m, fun j => T.symm (S j), ?_, ?_, fun j => T.symm.monotone (hstep j).1, fun j => ?_⟩
    · exact (congrArg T.symm h0).trans T.symm.map_bot
    · exact (congrArg T.symm hm).trans T.symm.map_top
    · obtain ⟨n, hiso⟩ := (hstep j).2
      refine ⟨⟨_, isDominant_natCast C n⟩, (nonempty_dualWeylModule_iff_other C ζ h _ _ _).2 ?_⟩
      have hS : ∀ l, T (T.symm (S l)) = S l := fun l => T.apply_symm_apply _
      simp only [T] at hS
      rw [hS, hS]
      exact hiso

/-- The tilting modules are the same. -/
theorem isTilting_iff_other :
    IsTilting C k ζ V ↔ LusztigSpecialisation.IsTilting C.toOther ζ V :=
  and_congr (hasWeylFiltration_iff_other C ζ h) (hasDualWeylFiltration_iff_other C ζ h)

omit h

section Categories

universe u

variable {k : Type u} [Field k] [CharZero k] [Algebra ℚ k] (ζ : kˣ)

/-- Tilting modules among the representations and among the modules of the other part of the library. -/
theorem isTilting_iff_tiltingModules
    (X : Canon.FinDimModule k (LusztigSpecialisation C.toOther ζ)) :
    isTilting C ζ
        { V := X.toFGModuleCat, ρ := X.action.comp (RestrictedUq.otherEquiv C k ζ).toAlgHom } ↔
      LusztigSpecialisation.tiltingModules C.toOther ζ X := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X :=
    Module.compHom X (X.action.comp (RestrictedUq.otherEquiv C k ζ).toAlgHom).toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X :=
    ⟨fun c u v => by
      change X.action.comp (RestrictedUq.otherEquiv C k ζ).toAlgHom (c • u) v =
        c • X.action.comp (RestrictedUq.otherEquiv C k ζ).toAlgHom u v
      rw [map_smul, LinearMap.smul_apply]⟩
  exact and_congr (RestrictedUq.isTypeOne_otherRep C ζ X)
    (isTilting_iff_other C ζ (V := X) fun _ _ => rfl)

end Categories

end Tilting
