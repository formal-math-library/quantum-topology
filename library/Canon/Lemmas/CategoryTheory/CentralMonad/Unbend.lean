/-
A conjugation coend gives a universal dinatural family.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.CoendBridge

/-!
# From conjugation coends to coends of `Y ↦ Yᘁ ⊗ V ⊗ Y`

The converse of `CentralMonad.conjCoendOfUniversal`: in a monoidal category with right duals the
family `CentralMonad.unbend K` of a conjugation coend `K` of `V`, obtained with an evaluation, is
dinatural and universal among dinatural families.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {V : C}
  (K : ConjCoend V)

/-- The family `Yᘁ ⊗ V ⊗ Y ⟶ T` obtained from the universal family of a conjugation coend by an
evaluation of `Y`. -/
def unbend (Y : C) : (Yᘁ : C) ⊗ V ⊗ Y ⟶ K.T :=
  (tensorLeftHomEquiv (V ⊗ Y) Y (Yᘁ : C) K.T).symm (K.u Y)

/-- Bending the family gives the universal family back. -/
@[simp]
theorem bend_unbend (Y : C) : bend (unbend K) Y = K.u Y :=
  (tensorLeftHomEquiv (V ⊗ Y) Y (Yᘁ : C) K.T).apply_symm_apply _

/-- The family of a conjugation coend is dinatural. -/
theorem isDinatural_unbend : IsDinatural (unbend K) := by
  intro A B f
  dsimp only [unbend, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  calc
    _ = 𝟙 _ ⊗≫ ((fᘁ : (Bᘁ : C) ⟶ (Aᘁ : C)) ▷ (V ⊗ A) ≫ (Aᘁ : C) ◁ K.u A) ⊗≫
          ε_ A (Aᘁ : C) ▷ K.T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Bᘁ : C) ◁ K.u A ⊗≫
          ((fᘁ : (Bᘁ : C) ⟶ (Aᘁ : C)) ▷ A ≫ ε_ A (Aᘁ : C)) ▷ K.T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Bᘁ : C) ◁ (K.u A ≫ f ▷ K.T) ⊗≫ ε_ B (Bᘁ : C) ▷ K.T ⊗≫ 𝟙 _ := by
      rw [rightAdjointMate_comp_evaluation]; monoidal
    _ = _ := by
      rw [← K.u_natural]; monoidal

/-- The family of a conjugation coend is universal among dinatural families. -/
theorem existsUnique_unbend_comp {W : C} (g : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ W)
    (hg : IsDinatural g) : ∃! h : K.T ⟶ W, ∀ Y, unbend K Y ≫ h = g Y := by
  refine ⟨K.desc₀ (bend g) fun f => bend_natural hg f, fun Y => ?_, fun h hh => ?_⟩
  · apply (tensorLeftHomEquiv (V ⊗ Y) Y (Yᘁ : C) W).injective
    rw [tensorLeftHomEquiv_naturality]
    exact (congrArg (· ≫ Y ◁ _) (bend_unbend K Y)).trans
      (K.u_desc₀ (bend g) (fun f => bend_natural hg f) Y)
  · apply K.hom_ext₀
    intro Y
    rw [K.u_desc₀]
    refine (congrArg (· ≫ Y ◁ h) (bend_unbend K Y).symm).trans ?_
    exact ((tensorLeftHomEquiv_naturality _ h).symm.trans
      (congrArg (tensorLeftHomEquiv (V ⊗ Y) Y (Yᘁ : C) W) (hh Y)))

end CategoryTheory.CentralMonad
