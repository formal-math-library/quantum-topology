/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DerivedGeometry.QuasiSmooth.Sing

/-!
# The fibres of the scheme of singularities in a chart

Over an affine chart the scheme of singularities is the spectrum of the symmetric algebra of `H¹` of
the tangent complex.  Its points over a point of the classical scheme are therefore the linear maps
from `H¹` of the tangent complex to the values at that point.

## Main results

* `DerivedGeometry.Prestack.AffineChart.exists_equiv_singularityBase_fibre`
-/

universe u

open CategoryTheory Opposite

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- **The fibre of the scheme of singularities** in a chart over a point `b` of the classical scheme
is the set of the maps from `H¹` of the tangent complex that are linear along `b`. -/
theorem AffineChart.exists_equiv_singularityBase_fibre (y : AffineChart Y) {S : CommAlgCat.{u} k}
    (b : y.classicalAlgebra ⟶ S) :
    ∃ e : {t : (uliftYoneda.{u + 1}.obj (op y.singularityAlgebra)).obj (op (op S)) //
        y.singularityBase.app _ t = ULift.up b.op} ≃
          {l : DG.DegreeTwoClass y.algebra.1 →+ S //
            ∀ (h : y.algebra.1.zeroHomology) c, l (h • c) = b.hom h * l c},
      ∀ t c, (e t).1 c = t.1.down.unop.hom (SymmetricAlgebra.ι y.algebra.1.zeroHomology _ c) := by
  let H := y.algebra.1.zeroHomology
  let V := DG.DegreeTwoClass y.algebra.1
  have hb (t : (uliftYoneda.{u + 1}.obj (op y.singularityAlgebra)).obj (op (op S))) :
      y.singularityBase.app _ t = ULift.up b.op ↔
        ∀ h : H, t.down.unop.hom (algebraMap H (SymmetricAlgebra H V) h) = b.hom h :=
    ⟨fun e h => congrArg (fun z => z.down.unop.hom h) e,
      fun e => congrArg (fun g : y.classicalAlgebra ⟶ S => ULift.up g.op)
        (CommAlgCat.hom_ext (AlgHom.ext e))⟩
  let f : {t : (uliftYoneda.{u + 1}.obj (op y.singularityAlgebra)).obj (op (op S)) //
        y.singularityBase.app _ t = ULift.up b.op} →
          {l : V →+ S // ∀ (h : H) c, l (h • c) = b.hom h * l c} := fun t =>
    ⟨(t.1.down.unop.hom : SymmetricAlgebra H V →+ S).comp (SymmetricAlgebra.ι H V).toAddMonoidHom,
      fun h c => by
        change t.1.down.unop.hom (SymmetricAlgebra.ι H V (h • c)) = _
        rw [map_smul, Algebra.smul_def, map_mul, (hb t.1).1 t.2]
        rfl⟩
  let _ : Algebra H S := (b.hom.toRingHom : H →+* S).toAlgebra
  refine ⟨Equiv.ofBijective f ⟨fun t t' h => Subtype.ext (ULift.ext _ _ (Quiver.Hom.unop_inj ?_)),
    fun l => ?_⟩, fun _ _ => rfl⟩
  · let g (t) (ht : y.singularityBase.app _ t = ULift.up b.op) : SymmetricAlgebra H V →ₐ[H] S :=
      { t.down.unop.hom.toRingHom with commutes' := (hb t).1 ht }
    have e : g t.1 t.2 = g t'.1 t'.2 := SymmetricAlgebra.algHom_ext
      (LinearMap.ext fun c => DFunLike.congr_fun (congrArg Subtype.val h) c)
    exact CommAlgCat.hom_ext (AlgHom.ext fun x => DFunLike.congr_fun e x)
  · have : IsScalarTower k H S := IsScalarTower.of_algebraMap_eq fun x => (b.hom.commutes x).symm
    let L : V →ₗ[H] S := { l.1 with map_smul' := l.2 }
    let a : y.singularityAlgebra ⟶ S :=
      CommAlgCat.ofHom ((SymmetricAlgebra.lift L).restrictScalars k)
    refine ⟨⟨ULift.up a.op, (hb _).2 fun h => (SymmetricAlgebra.lift L).commutes h⟩,
      Subtype.ext (AddMonoidHom.ext fun c => SymmetricAlgebra.lift_ι_apply L c)⟩

end DerivedGeometry.Prestack
