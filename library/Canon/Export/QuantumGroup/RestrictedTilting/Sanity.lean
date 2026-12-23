/-
Tests of tilting modules of finite type over any commutative ring.
-/
import Canon.Export.QuantumGroup.RestrictedTilting
import Canon.Lemmas.QuantumGroup.IntegralHopfValues
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.Tilting.RankOneTilting
import Canon.Lemmas.Tilting.DualFiltration
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Tilting modules in any characteristic, tested

Over an algebra over the rational numbers the two notions are those of the library.  Over every
commutative ring the dual of a Weyl module has a dual Weyl filtration, and the zero module is
tilting, for instance in characteristic three.  For quantum `sl₂` at a fourth root of unity the
natural module is tilting, and the Weyl module of highest weight `2` has no dual Weyl filtration.
-/

namespace Export.RestrictedTiltingSanity

open QuantumGroup

section General

variable {I : Type*} [Fintype I] (C : CartanDatum I) (hC : C.IsFiniteType) (B : Type*)
  [CommRing B] (ζ : Bˣ) {V : Type*} [AddCommGroup V]
  [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]

/-- Over an algebra over the rational numbers a dual Weyl filtration is one in the sense of
`Tilting.HasDualWeylFiltration`. -/
theorem hasDualWeylFiltration_iff [Algebra ℚ B] :
    HasDualWeylFiltrationOfIsFiniteType C hC B ζ V ↔ Tilting.HasDualWeylFiltration C B ζ V := by
  have h : restrictedHopfAlgebra (RootDatum.rootLattice C) B ζ hC =
      RestrictedUq.hopfAlgebra (RootDatum.rootLattice C) B ζ :=
    RestrictedUq.hopfAlgebraOfIsFiniteType_eq (RootDatum.rootLattice C) hC B ζ
  have hS : ∀ u, (letI := restrictedHopfAlgebra (RootDatum.rootLattice C) B ζ hC;
      HopfAlgebra.antipode B u) =
      HopfAlgebra.antipode B (A := RestrictedUq (RootDatum.rootLattice C) B ζ) u := fun u => by
    rw [h]
  have hd : ∀ (x : I → ℤ) u (φ : Module.Dual B (Tilting.WeylModule C B ζ x)),
      (letI := restrictedHopfAlgebra (RootDatum.rootLattice C) B ζ hC;
        Hopf.dualRep (Tilting.WeylModule.action C B ζ x) u φ) =
      Hopf.dualRep (Tilting.WeylModule.action C B ζ x) u φ := fun x u φ =>
    LinearMap.ext fun w => congrArg (fun z => φ (Tilting.WeylModule.action C B ζ x z w)) (hS u)
  refine exists_congr fun n => exists_congr fun F => and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (forall_congr' fun j => exists_congr fun x => ⟨?_, ?_⟩)))
  · rintro ⟨e, he⟩
    exact ⟨{ e with map_smul' := fun u q => (he u q).trans (hd _ u (e q)) }⟩
  · rintro ⟨e⟩
    exact ⟨e.toAddEquiv, fun u q => (e.map_smul u q).trans (hd _ u (e q)).symm⟩

/-- Over an algebra over the rational numbers a tilting module is one in the sense of
`Tilting.IsTilting`. -/
theorem isTilting_iff [Algebra ℚ B] :
    IsTiltingOfIsFiniteType C hC B ζ V ↔ Tilting.IsTilting C B ζ V :=
  and_congr_right fun _ => hasDualWeylFiltration_iff C hC B ζ

/-- The zero module has filtrations of both kinds. -/
theorem isTilting_of_subsingleton [Subsingleton V] :
    IsTiltingOfIsFiniteType C hC B ζ V :=
  ⟨Tilting.hasFiltration_of_subsingleton _,
    0, fun _ => ⊥, rfl, Subsingleton.elim _ _, fun j => j.elim0, fun j => j.elim0⟩

/-- The dual of a Weyl module of dominant highest weight has a dual Weyl filtration. -/
theorem hasDualWeylFiltration_dual {x : I → ℤ} (hx : C.IsDominant x) :
    letI := restrictedHopfAlgebra (RootDatum.rootLattice C) B ζ hC
    letI : Module (RestrictedUq (RootDatum.rootLattice C) B ζ)
        (Module.Dual B (Tilting.WeylModule C B ζ x)) :=
      Module.compHom _ (Hopf.dualRep (Tilting.WeylModule.action C B ζ x)).toRingHom
    HasDualWeylFiltrationOfIsFiniteType C hC B ζ
      (Module.Dual B (Tilting.WeylModule C B ζ x)) := by
  let _ := restrictedHopfAlgebra (RootDatum.rootLattice C) B ζ hC
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) B ζ)
      (Module.Dual B (Tilting.WeylModule C B ζ x)) :=
    Module.compHom _ (Hopf.dualRep (Tilting.WeylModule.action C B ζ x)).toRingHom
  obtain ⟨n, F, h0, h1, h2, h3⟩ := Tilting.hasFiltration_apply
    (A := RestrictedUq (RootDatum.rootLattice C) B ζ)
    (fun _ : Unit => Module.Dual B (Tilting.WeylModule C B ζ x)) ()
  refine ⟨n, F, h0, h1, h2, fun j => ⟨⟨x, hx⟩, ?_⟩⟩
  obtain ⟨_, ⟨e⟩⟩ := h3 j
  exact ⟨e.toAddEquiv, fun u q => e.map_smul u q⟩

end General

/-- The dual of the natural module of quantum `sl₂` in characteristic three has a dual Weyl
filtration. -/
theorem hasDualWeylFiltration_dual_zmod :
    letI := restrictedHopfAlgebra (RootDatum.rootLattice (CartanDatum.typeA 1)) (ZMod 3) 1
      (CartanDatum.isFiniteType_typeA 1)
    letI : Module (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) (ZMod 3) 1)
        (Module.Dual (ZMod 3) (Tilting.WeylModule (CartanDatum.typeA 1) (ZMod 3) 1 fun _ => 1)) :=
      Module.compHom _ (Hopf.dualRep
        (Tilting.WeylModule.action (CartanDatum.typeA 1) (ZMod 3) 1 fun _ => 1)).toRingHom
    HasDualWeylFiltrationOfIsFiniteType (CartanDatum.typeA 1) (CartanDatum.isFiniteType_typeA 1)
      (ZMod 3) 1
      (Module.Dual (ZMod 3) (Tilting.WeylModule (CartanDatum.typeA 1) (ZMod 3) 1 fun _ => 1)) :=
  hasDualWeylFiltration_dual _ _ _ _ fun _ => zero_le_one

/-- At `ζ = i` the natural module of quantum `sl₂` is tilting. -/
theorem isTilting_natural :
    IsTiltingOfIsFiniteType (CartanDatum.typeA 1) (CartanDatum.isFiniteType_typeA 1) ℂ
      (Units.mk0 Complex.I Complex.I_ne_zero)
      (Tilting.WeylModule (CartanDatum.typeA 1) ℂ (Units.mk0 Complex.I Complex.I_ne_zero)
        fun _ => 1) :=
  (isTilting_iff _ _ _ _).2 (Tilting.isTilting_natural _ _ _ _ rfl)

/-- At `ζ = i` the Weyl module of highest weight `2` of quantum `sl₂` is not tilting, as it has
no dual Weyl filtration. -/
theorem not_isTilting_weylModule_two :
    ¬ IsTiltingOfIsFiniteType (CartanDatum.typeA 1) (CartanDatum.isFiniteType_typeA 1) ℂ
      (Units.mk0 Complex.I Complex.I_ne_zero)
      (Tilting.WeylModule (CartanDatum.typeA 1) ℂ (Units.mk0 Complex.I Complex.I_ne_zero)
        fun _ => 2) := fun h => by
  refine Tilting.not_isTilting_weylModule_two _ _ _ (fun _ : Fin 1 => (2 : ℤ)) rfl ?_
    ((isTilting_iff _ _ _ _).1 h)
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  rw [hd, pow_one, Units.val_mk0, Complex.I_sq]

end Export.RestrictedTiltingSanity
