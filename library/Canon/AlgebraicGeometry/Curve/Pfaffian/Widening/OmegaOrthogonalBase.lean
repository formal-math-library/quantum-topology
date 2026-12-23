import Canon.AlgebraicGeometry.Curve.Pfaffian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic

open CategoryTheory Limits Opposite

namespace OmegaOrthogonalWidening

open AlgebraicGeometry

/-- `2` is invertible in `𝔽₃ = ZMod 3`, with inverse `2` (`2 · 2 = 4 = 1`): the Lean structure's
own hypothesis holds over this base.

See more: beilinson-drinfeld-hitchin, 4.2.1, pdf p. 132.
Catalogue: rt-def-omega-orthogonal-bundle. -/
instance invertibleTwoZModThree : Invertible (2 : CommRingCat.of (ZMod 3)) :=
  ⟨2, by decide, by decide⟩

/-- The zero `O_X`-module with the zero pairing, an `ω`-orthogonal bundle on `X = Spec 𝔽₃` over
itself. Degenerate (rank `0`). That `ω_{X/X} = 0` and that no nonzero bundle carries a
perfect pairing into it are not proved here.
See more: beilinson-drinfeld-hitchin, 4.2.1, pdf p. 132.
Catalogue: rt-def-omega-orthogonal-bundle. -/
noncomputable def zeroBundle :
    Scheme.OmegaOrthogonalBundle (𝟙 (Spec (CommRingCat.of (ZMod 3)))) :=
  let X := Spec (CommRingCat.of (ZMod 3))
  let Z : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{1}
  have hZ : IsZero Z :=
    (isColimitEquivIsInitialOfIsEmpty _ (SheafOfModules.freeCofan (R := X.ringCatSheaf) PEmpty)
      (SheafOfModules.isColimitFreeCofan PEmpty)).isZero
  have hsub : ∀ U : X.Opens, Subsingleton (Z.toCommPresheaf.obj (op U)) := fun U =>
    ⟨fun x y => by
      have h0 : ∀ z : Z.toCommPresheaf.obj (op U), z = 0 := fun z =>
        congrArg (fun g : Z ⟶ Z => g.val.app (op U) z) (hZ.eq_of_src (𝟙 Z) 0)
      rw [h0 x, h0 y]⟩
  { bundle := Z
    quasicoherent := (inferInstance : Z.IsQuasicoherent)
    finite := fun U _ => by
      have := hsub U
      infer_instance
    projective := fun U _ => by
      have := hsub U
      infer_instance
    pairing := 0
    symm := fun U x y => by
      have := hsub U
      rw [Subsingleton.elim x y]
    perfect := fun U _ => by
      have := hsub U
      exact ⟨fun x y => by rw [Subsingleton.elim x y],
        fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩ }

/-- The underlying module of `zeroBundle` is the zero object: the witness is degenerate. Fact (1)
itself is the definition `zeroBundle` and the first half of `wider_than_source`.
See more: beilinson-drinfeld-hitchin, 4.2.1, pdf p. 132.
Catalogue: rt-def-omega-orthogonal-bundle. -/
theorem isZero_zeroBundle : IsZero zeroBundle.bundle :=
  (isColimitEquivIsInitialOfIsEmpty _
    (SheafOfModules.freeCofan (R := (Spec (CommRingCat.of (ZMod 3))).ringCatSheaf) PEmpty)
    (SheafOfModules.isColimitFreeCofan PEmpty)).isZero

/-- Fact (2): the assumption named in the header fails at this instance: `X = Spec 𝔽₃` admits no
morphism to `Spec ℂ`, so it is not a scheme over `ℂ`, let alone a smooth complete curve over `ℂ`.
A morphism would give a ring map `ℂ → 𝔽₃`, injective as `ℂ` is a field, sending `3 ≠ 0` to `0`.
See more: beilinson-drinfeld-hitchin, 4.2.1, pdf p. 132.
Catalogue: rt-def-omega-orthogonal-bundle. -/
theorem isEmpty_hom_spec_complex :
    IsEmpty (Spec (CommRingCat.of (ZMod 3)) ⟶ Spec (CommRingCat.of ℂ)) := by
  refine ⟨fun g => ?_⟩
  let φ : ℂ →+* ZMod 3 := (Spec.homEquiv g).hom
  have h3 : φ 3 = φ 0 := by
    rw [map_ofNat, map_zero]
    decide
  have h30 : (3 : ℂ) ≠ 0 := by norm_num
  exact h30 (φ.injective h3)

/-- Both facts together: an `ω`-orthogonal bundle in the Lean sense on a scheme that is not over
`ℂ`, so the Lean notion admits an instance that the source's hypothesis excludes.
See more: beilinson-drinfeld-hitchin, 4.2.1, pdf p. 132.
Catalogue: rt-def-omega-orthogonal-bundle. -/
theorem wider_than_source :
    Nonempty (Scheme.OmegaOrthogonalBundle (𝟙 (Spec (CommRingCat.of (ZMod 3))))) ∧
      IsEmpty (Spec (CommRingCat.of (ZMod 3)) ⟶ Spec (CommRingCat.of ℂ)) :=
  ⟨⟨zeroBundle⟩, isEmpty_hom_spec_complex⟩

end OmegaOrthogonalWidening
