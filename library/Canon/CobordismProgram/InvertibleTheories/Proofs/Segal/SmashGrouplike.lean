import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.Smash

/-!
# The Γ-spaces of the levels are grouplike

The value at `⟨1⟩` of the Γ-space of a level is the level, and its value at `⟨0⟩` is a point.
Above the zeroth level it has a single vertex, and at the zeroth it is the reduced Γ-space, so it
is grouplike special when the Γ-space is.

## Main definitions

* `CobordismProgram.Segal.levelToSmash`: a level as the value at `⟨1⟩` of its Γ-space.

## Main results

* `CobordismProgram.Segal.isWeakEquivalence_levelToSmash`
* `CobordismProgram.Segal.subsingleton_smashLevel_zero`
* `CobordismProgram.Segal.IsGrouplikeSpecial.smashLevel`
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory HigherCat HigherCat.SegalGamma

noncomputable section

namespace CobordismProgram.Segal

variable (A : SegalGamma ⥤ SSet.{0}) (n : ℕ)

/-- A level of the spectrum of a Γ-space as the value at `⟨1⟩` of its Γ-space. -/
def levelToSmash : deloopingLevel A n ⟶ (smashLevel A n).obj ((1 : ℕ) : SegalGamma) where
  app k := (reducedSimplices A).map
    ((smashRightOneIso.inv.app ((sphereIndex n).obj k), 𝟙 k) :
      ((sphereIndex n).obj k, k) ⟶ (_, k))
  naturality k l θ := by
    change (reducedSimplices A).map (((sphereIndex n).map θ, θ) : (_, k) ⟶ (_, l)) ≫
        (reducedSimplices A).map ((smashRightOneIso.inv.app ((sphereIndex n).obj l), 𝟙 l) :
          (_, l) ⟶ (_, l)) =
      (reducedSimplices A).map ((smashRightOneIso.inv.app ((sphereIndex n).obj k), 𝟙 k) :
          (_, k) ⟶ (_, k)) ≫
        (reducedSimplices A).map
            (((smashRight.obj ((1 : ℕ) : SegalGamma)).map ((sphereIndex n).map θ), 𝟙 k) :
              (_, k) ⟶ (_, k)) ≫
          (reducedSimplices A).map ((𝟙 _, θ) : (_, k) ⟶ (_, l))
    simp only [← Functor.map_comp]
    refine congrArg _ (Prod.ext ?_ ?_)
    · exact (smashRightOneIso.inv.naturality _).trans
        (congrArg (_ ≫ ·) (Category.comp_id _).symm)
    · exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm

/-- A level is isomorphic to the value at `⟨1⟩` of its Γ-space. -/
instance isIso_levelToSmash : IsIso (levelToSmash A n) := by
  have (k : SimplexCategoryᵒᵖ) : IsIso ((levelToSmash A n).app k) :=
    inferInstanceAs (IsIso ((reducedSimplices A).map (Iso.prod
      ((smashRightOneIso.app ((sphereIndex n).obj k)).symm) (Iso.refl k)).hom))
  exact NatIso.isIso_of_isIso_app _

/-- A level is the value at `⟨1⟩` of its Γ-space. -/
theorem isWeakEquivalence_levelToSmash : IsWeakEquivalence (levelToSmash A n) :=
  isWeakEquivalence_of_isIso _

/-- The reduced Γ-space is a point at `⟨0⟩`. -/
theorem subsingleton_reducedGamma_zero (k : SimplexCategoryᵒᵖ) :
    Subsingleton (((reducedGamma A).obj (0 : ℕ)).obj k) :=
  ⟨fun x y => (reducedGamma.eq_base_zero A k x).trans (reducedGamma.eq_base_zero A k y).symm⟩

/-- The Γ-space of a level is a point at `⟨0⟩`. -/
theorem subsingleton_smashLevel_zero (k : SimplexCategoryᵒᵖ) :
    Subsingleton (((smashLevel A n).obj (0 : ℕ)).obj k) :=
  subsingleton_reducedGamma_zero A k

/-- The base point of the Γ-space of a level at `⟨0⟩`. -/
def smashLevelBase (k : SimplexCategoryᵒᵖ) : ((smashLevel A n).obj (0 : ℕ)).obj k :=
  reducedGamma.base A _ k

variable {A}

/-- The Γ-space of a level of a grouplike special Γ-space is grouplike special. -/
theorem IsGrouplikeSpecial.smashLevel (hA : IsGrouplikeSpecial A) :
    IsGrouplikeSpecial (smashLevel A n) where
  segal := isWeakEquivalence_segal_smashLevel n hA.segal
  inverse := by
    cases n with
    | succ n =>
      intro x
      let e := smashLevelBase A (n + 1) (op ⦋0⦌)
      let q : ((Segal.smashLevel A (n + 1)).obj (2 : ℕ)) _⦋0⦌ :=
        reducedGamma.base A _ (op ⦋0⦌)
      have : Subsingleton (((Segal.smashLevel A (n + 1)).obj (1 : ℕ)) _⦋0⦌) :=
        subsingleton_reducedGamma_zero A (op ⦋0⦌)
      exact ⟨q, e, congrArg SSet.π₀.mk (Subsingleton.elim _ _),
        congrArg SSet.π₀.mk (Subsingleton.elim _ _)⟩
    | zero =>
      let c (m : SegalGamma) :
          (reducedGamma A).obj ((smashRight.obj m).obj ((1 : ℕ) : SegalGamma)) ⟶
            (Segal.smashLevel A 0).obj m :=
        { app := fun k => 𝟙 _
          naturality := fun k l θ => by
            change (reducedSimplices A).map ((𝟙 _, θ) : (_, k) ⟶ (_, l)) ≫ 𝟙 _ =
              𝟙 _ ≫ (reducedSimplices A).map (((smashRight.obj m).map (𝟙 _), 𝟙 k) :
                  (_, k) ⟶ (_, k)) ≫
                (reducedSimplices A).map ((𝟙 _, θ) : (_, k) ⟶ (_, l))
            rw [Category.id_comp, Category.comp_id, ← Functor.map_comp]
            exact congrArg _ (Prod.ext
              ((congrArg (· ≫ 𝟙 _) ((smashRight.obj m).map_id _)).trans (Category.comp_id _)).symm
              (Category.id_comp _).symm) }
      intro x
      obtain ⟨q, e, h₁, h₂⟩ := hA.reduced.inverse x
      refine ⟨q, e, ?_, ?_⟩
      · have := congrArg (SSet.mapπ₀ (c ((1 : ℕ) : SegalGamma))) h₁
        rw [← show (smashRight.map (segalMorphism 2 0)).app ((1 : ℕ) : SegalGamma) =
          segalMorphism 2 0 from SegalGamma.hom_ext (by decide)] at this
        exact this
      · have := congrArg (SSet.mapπ₀ (c ((1 : ℕ) : SegalGamma))) h₂
        rw [← show (smashRight.map TensorCat.foldMorphism).app ((1 : ℕ) : SegalGamma) =
          TensorCat.foldMorphism from SegalGamma.hom_ext (by decide),
          ← show (smashRight.map TensorCat.unitMorphism).app ((1 : ℕ) : SegalGamma) =
          TensorCat.unitMorphism from SegalGamma.hom_ext (by decide)] at this
        exact this

end CobordismProgram.Segal
