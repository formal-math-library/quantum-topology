/-
The two outer slots of a bracketed triple product.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Generators

/-!
# The outer slots of a bracketed triple product

* `BraidedDualizability.BrDual.isCocontinuousBilinear_outer`: for cocontinuous bilinear `R` and
  `T`, the functor `(x, z) ↦ T (x, R (b, z))` is cocontinuous and linear in each variable;
* `BraidedDualizability.BrDual.isCocontinuousBilinear_outer'`: so is `(x, z) ↦ T (R (z, b), x)`.
-/

namespace BraidedDualizability.BrDual

open CategoryTheory PrTensor

universe u

variable {k : Type u} [Field k] {M B C Q W : Type (u + 1)} [Category.{u} M] [Preadditive M]
  [Linear k M] [Category.{u} B] [Preadditive B] [Linear k B] [Category.{u} C] [Preadditive C]
  [Linear k C] [Category.{u} Q] [Preadditive Q] [Linear k Q] [Category.{u} W] [Preadditive W]
  [Linear k W]

/-- The two outer slots of `(x, (y, z)) ↦ T (x, R (y, z))` at a fixed middle slot are cocontinuous
and linear. -/
theorem isCocontinuousBilinear_outer {R : B × C ⥤ Q} {T : M × Q ⥤ W}
    (hR : IsCocontinuousBilinear k (Functor.curry.obj R))
    (hT : IsCocontinuousBilinear k (Functor.curry.obj T)) (b : B) {G : M × C ⥤ W}
    (e : (CategoryTheory.Prod.fst M C).prod' (CategoryTheory.Prod.snd M C ⋙
      (Functor.curry.obj R).obj b) ⋙ T ≅ G) :
    IsCocontinuousBilinear k (Functor.curry.obj G) :=
  ⟨fun x => IsCocontinuousLinear.of_iso
      (NatIso.ofComponents (fun z => e.app (x, z)) fun f =>
        e.hom.naturality (Prod.mkHom (𝟙 x) f))
      (IsCocontinuousLinear.comp k (hR.1 b) (hT.1 x)),
    fun z => IsCocontinuousLinear.of_iso
      (NatIso.ofComponents (fun x => e.app (x, z)) fun f =>
        by simpa [Functor.curry, Functor.curryObj, Functor.flip] using
          e.hom.naturality (Prod.mkHom f (𝟙 z)))
      (hT.2 (R.obj (b, z)))⟩

/-- The two outer slots of `(x, (y, z)) ↦ T (R (z, y), x)` at a fixed middle slot are cocontinuous
and linear. -/
theorem isCocontinuousBilinear_outer' {R : C × B ⥤ Q} {T : Q × M ⥤ W}
    (hR : IsCocontinuousBilinear k (Functor.curry.obj R))
    (hT : IsCocontinuousBilinear k (Functor.curry.obj T)) (b : B) {G : M × C ⥤ W}
    (e : (CategoryTheory.Prod.snd M C ⋙ (Functor.curry.obj R).flip.obj b).prod'
      (CategoryTheory.Prod.fst M C) ⋙ T ≅ G) :
    IsCocontinuousBilinear k (Functor.curry.obj G) :=
  ⟨fun x => IsCocontinuousLinear.of_iso
      (NatIso.ofComponents (fun z => e.app (x, z)) fun f =>
        e.hom.naturality (Prod.mkHom (𝟙 x) f))
      (IsCocontinuousLinear.comp k (hR.2 b) (hT.2 x)),
    fun z => IsCocontinuousLinear.of_iso
      (NatIso.ofComponents (fun x => e.app (x, z)) fun f =>
        by simpa [Functor.curry, Functor.curryObj, Functor.flip] using
          e.hom.naturality (Prod.mkHom f (𝟙 z)))
      (hT.1 (R.obj (z, b)))⟩

end BraidedDualizability.BrDual
