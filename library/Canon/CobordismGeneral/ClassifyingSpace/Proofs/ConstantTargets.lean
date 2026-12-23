import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Setting
import Canon.HigherCat.Duals.Witnesses.PicardExtension
import Canon.HigherCat.InvertibleObj
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.Lemmas.TensorCat.InvertibleIso

/-!
# Constant targets on group-like Γ-spaces

A special `Γ`-space of Kan complexes, regarded as a functor to `n`-uple simplicial spaces that are
constant in every direction, is a symmetric monoidal complete `n`-fold Segal space. It has duals
when all of its objects are invertible. These are the targets through which the framed cobordism
hypothesis sees the classifying space of bordisms.

## Main results

* `CobordismGeneral.isDualizable_of_isInvertibleObj`: invertible objects are dualizable.
* `CobordismGeneral.isSymmetricMonoidalComplete_constTarget`
* `CobordismGeneral.hasDuals_constTarget`
* `CobordismGeneral.isInvertibleObj_constTarget`: invertibility does not depend on the
  dimension.
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat CobordismLow

noncomputable section

namespace CobordismGeneral

/-- In a symmetric monoidal Segal space an invertible object is dualizable, its inverse a
dual. -/
theorem isDualizable_of_isInvertibleObj {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    (hC : IsSymmetricMonoidal C) {x : (C.obj (1 : ℕ)).Obj} (h : IsInvertibleObj C x) :
    IsDualizable hC x := by
  let m : MonoidalCategory (hoCat (C.obj (1 : ℕ))) := (hoSymmMonoidal hC).1
  let s : SymmetricCategory (hoCat (C.obj (1 : ℕ))) := (hoSymmMonoidal hC).2
  obtain ⟨I⟩ := hoSymmMonoidal_nonempty_comparisons hC
  obtain ⟨y, p, e, hx, hy, hf⟩ := h
  have hfold : foldMorphism = SegalGamma.ofFun ![1, 1] := SegalGamma.hom_ext (by decide)
  have hunit : unitMorphism = SegalGamma.unitHom (1 : ℕ) := SegalGamma.hom_ext (by decide)
  rw [hfold, hunit] at hf
  obtain ⟨ix⟩ := DualLink.nonempty_iso_of_isEquivalentObj hx
  obtain ⟨iy⟩ := DualLink.nonempty_iso_of_isEquivalentObj hy
  obtain ⟨ie⟩ := DualLink.nonempty_iso_of_isEquivalentObj hf
  have t := I.tensorIso.app (hoCat.mk p)
  have u := I.unitIso.app (hoCat.mk e)
  simp only [Functor.comp_obj, Functor.prod'_obj, Functor.const_obj_obj, hoCat.map_obj_mk]
    at t u
  have e₁ : hoCat.mk x ⊗ hoCat.mk y ≅ 𝟙_ _ := (ix.symm ⊗ᵢ iy.symm) ≪≫ t ≪≫ ie ≪≫ u.symm
  have e₂ : hoCat.mk y ⊗ hoCat.mk x ≅ 𝟙_ _ := β_ _ _ ≪≫ e₁
  obtain ⟨z, q, -⟩ := IsInvertible.of_tensorIso e₁ e₂
  exact ⟨⟨z⟩⟩

variable (n : ℕ) (T : SegalGamma ⥤ SSet.{u})

/-- One dimension higher the target is the extension of the target. -/
theorem constTarget_succ : constTarget (n + 1) T = constTarget n T ⋙ extensionFunctor n :=
  rfl

/-- A special `Γ`-space of Kan complexes is a symmetric monoidal complete constant target. -/
theorem isSymmetricMonoidalComplete_constTarget (hKan : ∀ m, SSet.KanComplex (T.obj m))
    (hT : ∀ m : ℕ, IsWeakEquivalence (Pi.lift fun β : Fin m =>
      T.map (SegalGamma.segalMorphism m β))) :
    IsSymmetricMonoidalComplete (constTarget n T) :=
  ⟨⟨fun m => have := hKan m; isNFoldSegal_const n (T.obj m), fun m _ => hT m⟩,
    fun m => have := hKan m; isCompleteNFoldSegal_const_of_kanComplex n (T.obj m)⟩

/-- An invertible object of a `Γ`-space stays invertible in the constant target of every
dimension. -/
theorem isInvertibleObj_constTarget [SSet.KanComplex (T.obj (1 : ℕ))]
    {x : ((constTarget 0 T).obj (1 : ℕ)).Obj} (h : IsInvertibleObj (constTarget 0 T) x) :
    IsInvertibleObj (constTarget n T) x := by
  obtain ⟨y, p, e, hx, hy, hf⟩ := h
  have key : ∀ {a b : (T.obj (1 : ℕ)) _⦋0⦌}, SSet.π₀.mk a = SSet.π₀.mk b →
      IsEquivalentObj ((constTarget n T).obj (1 : ℕ)) a b := fun hab =>
    isEquivalentObj_of_nonempty_edge _ (nonempty_edge_of_π₀_mk_eq (T.obj (1 : ℕ)) hab :)
  exact ⟨y, p, e, key hx, key hy, key hf⟩

/-- A special group-like `Γ`-space of Kan complexes gives a constant target with duals: adjoints
of its higher morphisms come from paths, duals of its objects from inverses. -/
theorem hasDuals_constTarget (hKan : ∀ m, SSet.KanComplex (T.obj m))
    (hT : ∀ m : ℕ, IsWeakEquivalence (Pi.lift fun β : Fin m =>
      T.map (SegalGamma.segalMorphism m β)))
    (hinv : ∀ x : ((constTarget 0 T).obj (1 : ℕ)).Obj, IsInvertibleObj (constTarget 0 T) x) :
    HasDuals (constTarget n T) := by
  have := hKan (1 : ℕ)
  have h₁ : HasDuals (constTarget 1 T) :=
    (DualLink.hasDuals_iff_forall_isDualizable
      (isSymmetricMonoidalComplete_constTarget 1 T hKan hT).1).2 fun x =>
        isDualizable_of_isInvertibleObj _ (isInvertibleObj_constTarget 1 T (hinv x))
  clear hinv
  induction n with
  | zero => exact (hasDuals_comp_extensionFunctor_zero_iff (constTarget 0 T)).1 h₁
  | succ n ih =>
    rw [constTarget_succ]
    exact (hasDuals_comp_extensionFunctor_iff (constTarget n T)).2
      ⟨ih, admitsAdjoints_const n (T.obj (1 : ℕ))⟩

end CobordismGeneral
