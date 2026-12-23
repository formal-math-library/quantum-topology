import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Extending maps into Kan complexes

A map into a Kan complex defined on a subobject that includes by a weak homotopy equivalence
extends; the union `S × T ∪ Z × T'` includes into `Z × T` by a weak equivalence when `S` does so
into `Z`. These are the two steps by which homotopy coherent maps of spectra are extended.

## Main statements

* `CobordismProgram.Extension.exists_extension`: the extension.
* `CobordismProgram.Extension.isWeakEquivalence_unionProd_right`: the union.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory HigherCat
  HomotopicalAlgebra Opposite

open scoped SSet.modelCategoryQuillen

namespace CobordismProgram.Extension

/-- A map into a Kan complex extends along a monomorphism that is a weak equivalence. -/
theorem exists_extension {A B Y : SSet.{u}} [SSet.KanComplex Y] (i : A ⟶ B) [Mono i]
    (hi : IsWeakEquivalence i) (g : A ⟶ Y) : ∃ l : B ⟶ Y, i ≫ l = g := by
  obtain ⟨c, hc⟩ := (hi Y).2 (HomotopyClass.mk g)
  obtain ⟨h, rfl⟩ := HomotopyClass.mk_surjective c
  obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq (W := Y) hc
  have : Fibration (Limits.terminal.from Y) := (isFibrant_iff _).1 inferInstance
  obtain ⟨G, -, hG, -⟩ := exists_lift_cylinder_of_mono i (p := Limits.terminal.from Y)
    (Limits.terminal.from _) H.h 0 h (Limits.terminal.hom_ext _ _) (Limits.terminal.hom_ext _ _)
    H.h₀.symm
  refine ⟨lift (𝟙 B) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G, ?_⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G)
    (lift_id_const_whiskerRight i 1).symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hG).trans H.h₁)))

/-- The union with the second factor first also includes by a weak equivalence. -/
theorem isWeakEquivalence_unionProd_right {X Y : SSet.{u}} (T : X.Subcomplex)
    {S : Y.Subcomplex} (hS : IsWeakEquivalence S.ι) : IsWeakEquivalence (T.unionProd S).ι := by
  let e : (T.unionProd S : SSet.{u}) ⟶ (S.unionProd T : SSet.{u}) :=
    SSet.Subcomplex.lift ((T.unionProd S).ι ≫ (β_ X Y).hom) (by
      rintro n _ ⟨x, rfl⟩
      exact ((SSet.Subcomplex.mem_unionProd_iff _ _ _).1 x.2).symm.imp id id |>
        (SSet.Subcomplex.mem_unionProd_iff _ _ _).2)
  let e' : (S.unionProd T : SSet.{u}) ⟶ (T.unionProd S : SSet.{u}) :=
    SSet.Subcomplex.lift ((S.unionProd T).ι ≫ (β_ Y X).hom) (by
      rintro n _ ⟨x, rfl⟩
      exact ((SSet.Subcomplex.mem_unionProd_iff _ _ _).1 x.2).symm.imp id id |>
        (SSet.Subcomplex.mem_unionProd_iff _ _ _).2)
  have : IsIso e := ⟨e', by ext n x; rfl, by ext n x; rfl⟩
  have h : (T.unionProd S).ι = e ≫ (S.unionProd T).ι ≫ (β_ Y X).hom := by ext n x <;> rfl
  rw [h]
  exact (isWeakEquivalence_of_isIso e).comp
    ((hS.unionProd_ι T).comp (isWeakEquivalence_of_isIso _))

end CobordismProgram.Extension
