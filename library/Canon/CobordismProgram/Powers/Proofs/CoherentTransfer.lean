import Canon.CobordismLow.Powers.Proofs.Continuous

/-!
# Field theories as coherent transformations out of an equivalent diagram

A map out of a `Γ`-object into a diagram of spaces which is a weak equivalence at every index
turns the space of symmetric monoidal functors into the space of coherent transformations out
of that diagram, and evaluation at a cell into evaluation at its image.

## Main results

* `CobordismProgram.Powers.exists_coreToCoherentNat`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram.Powers

variable {N : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
  {X : CobordismLow.Powers.Diagram N} (t : Functor.uncurry.obj A ⟶ X)
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N)

/-- **Symmetric monoidal functors are coherent transformations out of an equivalent diagram**,
and evaluation at a cell is evaluation at its image. -/
theorem exists_coreToCoherentNat (ht : ∀ d, IsWeakEquivalence (t.app d))
    (hC : IsSymmetricMonoidalComplete C) :
    ∃ E : (symmMonoidalFun A C).core ⟶ coherentNat X (Functor.uncurry.obj C),
      IsWeakEquivalence E ∧ ∀ (k : (Fin N → SimplexCategory)ᵒᵖ)
        (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌),
        HomotopyClass.mk (symmMonoidalFun.evalAt C k p) =
          HomotopyClass.mk (E ≫ coherentNat.evalAt (G := Functor.uncurry.obj C)
            (((1 : ℕ), k) : SegalGamma × _) ((t.app ((1 : ℕ), k)).app (op ⦋0⦌) p)) := by
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have hto := Bridge.isWeakEquivalence_precomp (α := t) (G := Functor.uncurry.obj C) ht hK
  have hpt := Bridge.isWeakEquivalence_precomp (α := symmMonoidalFun.pointCell A)
    (G := Functor.uncurry.obj C)
    (fun d ↦ have := CobordismLow.isIso_pointCell_app N A d
      isWeakEquivalence_of_isIso _) hK
  have := Bridge.kanComplex_coherentNat (Functor.uncurry.obj A) hK
  have := Bridge.kanComplex_coherentNat X hK
  obtain ⟨r, hr, hr'⟩ := hto.exists_homotopyInverse
  refine ⟨coherentNat.precomp (symmMonoidalFun.pointCell A) (Functor.uncurry.obj C) ≫ r,
    hpt.comp (isWeakEquivalence_of_homotopyInverse r _ hr' hr), fun k p ↦ ?_⟩
  have h₁ : symmMonoidalFun.evalAt C k p =
      coherentNat.precomp (symmMonoidalFun.pointCell A) (Functor.uncurry.obj C) ≫
      coherentNat.evalAt (F := Functor.uncurry.obj A) ((1 : ℕ), k) p := by
    rw [coherentNat.precomp_evalAt]
    rfl
  refine (congrArg HomotopyClass.mk h₁).trans (Eq.trans ?_
    (congrArg HomotopyClass.mk (Category.assoc _ _ _).symm))
  refine HomotopyClass.mk_comp_congr_right _ ?_
  rw [← coherentNat.precomp_evalAt t]
  refine Eq.trans ?_ (congrArg HomotopyClass.mk (Category.assoc _ _ _))
  exact (congrArg HomotopyClass.mk (Category.id_comp _)).symm.trans
    (HomotopyClass.mk_comp_congr_left hr'.symm _)

end CobordismProgram.Powers
