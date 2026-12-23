import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.Separability

noncomputable section

universe v₁ u₁ u

open CategoryTheory MonoidalCategory CategoryTheory.MonObj

namespace CategoryTheory.Separable

section Generic

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Left linearity of `s` at `1`: `s = (a ⊗ 1) · s(1)` (the sizing probe's proof, Names.lean). -/
theorem sep_eq_left (A : C) [MonObj A] (s : A ⟶ A ⊗ A) (hs : IsSeparability A s) :
    (ρ_ A).inv ≫ A ◁ (η[A] ≫ s) ≫ (α_ A A A).inv ≫ μ[A] ▷ A = s := by
  have h := congrArg (fun x => (ρ_ A).inv ≫ A ◁ η[A] ≫ x) hs.2.1
  simp only [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp] at h
  simp only [Category.assoc, MonObj.mul_one, Iso.inv_hom_id_assoc] at h
  exact h.symm

/-- Right linearity of `s` at `1`: `s = s(1) · (1 ⊗ a)` (the sizing probe's proof, Names.lean). -/
theorem sep_eq_right (A : C) [MonObj A] (s : A ⟶ A ⊗ A) (hs : IsSeparability A s) :
    (λ_ A).inv ≫ (η[A] ≫ s) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = s := by
  have h := congrArg (fun x => (λ_ A).inv ≫ η[A] ▷ A ≫ x) hs.2.2
  simp only [← Category.assoc, ← comp_whiskerRight] at h
  simp only [Category.assoc, MonObj.one_mul, Iso.inv_hom_id_assoc] at h
  exact h.symm

variable (A : C) [MonObj A] (s : A ⟶ A ⊗ A) (X : C) [ModObj A X]

/-- The section `X ⟶ A ⊗ X`, `m ↦ Σ e' ⊗ e'' m`, of the action, for `e = η ≫ s`. -/
def sepSec : X ⟶ A ⊗ X :=
  (λ_ X).inv ≫ (η[A] ≫ s) ▷ X ≫ (α_ A A X).hom ≫ A ◁ ModObj.smul (M := A) (X := X)

/-- The section splits the action: `Σ e' e'' m = m`, from `s ≫ μ = 𝟙` and the module laws. -/
theorem sepSec_smul (hs : s ≫ μ[A] = 𝟙 A) :
    sepSec A s X ≫ ModObj.smul (M := A) (X := X) = 𝟙 X := by
  have hm : μ[A] ▷ X ≫ ModObj.smul (M := A) (X := X) =
      (α_ _ _ _).hom ≫ A ◁ ModObj.smul (M := A) (X := X) ≫ ModObj.smul (M := A) (X := X) :=
    ModObj.mul_smul (M := A) X
  have h1 : η[A] ▷ X ≫ ModObj.smul (M := A) (X := X) = (λ_ X).hom :=
    ModObj.one_smul (M := A) X
  simp only [sepSec, Category.assoc]
  rw [← hm, ← Category.assoc ((η[A] ≫ s) ▷ X), ← comp_whiskerRight, Category.assoc, hs,
    Category.comp_id, h1, Iso.inv_hom_id]

/-- The section is `A`-linear: `a m ↦ Σ e' ⊗ e'' a m` equals `a ⊗ m ↦ Σ a e' ⊗ e'' m`, both being
`Σ s(a)' ⊗ s(a)'' m` by `sep_eq_right` and `sep_eq_left`. -/
theorem smul_sepSec (hs : IsSeparability A s) :
    ModObj.smul (M := A) (X := X) ≫ sepSec A s X =
      A ◁ sepSec A s X ≫ (α_ A A X).inv ≫ μ[A] ▷ X := by
  have hm : μ[A] ▷ X ≫ ModObj.smul (M := A) (X := X) =
      (α_ _ _ _).hom ≫ A ◁ ModObj.smul (M := A) (X := X) ≫ ModObj.smul (M := A) (X := X) :=
    ModObj.mul_smul (M := A) X
  have h1 : ModObj.smul (M := A) (X := X) ≫ sepSec A s X =
      (λ_ _).inv ≫ (η[A] ≫ s) ▷ (A ⊗ X) ≫ (α_ A A (A ⊗ X)).hom ≫
        A ◁ A ◁ ModObj.smul (M := A) (X := X) ≫ A ◁ ModObj.smul (M := A) (X := X) := by
    simp only [sepSec, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc]
    rfl
  have h2 : A ◁ sepSec A s X ≫ (α_ A A X).inv ≫ μ[A] ▷ X =
      A ◁ (λ_ X).inv ≫ A ◁ ((η[A] ≫ s) ▷ X) ≫ A ◁ (α_ A A X).hom ≫ (α_ A A (A ⊗ X)).inv ≫
        μ[A] ▷ (A ⊗ X) ≫ A ◁ ModObj.smul (M := A) (X := X) := by
    simp only [sepSec, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc]
    rw [whisker_exchange]
  have h3 : s ▷ X ≫ (α_ A A X).hom ≫ A ◁ ModObj.smul (M := A) (X := X) =
      (λ_ _).inv ≫ (η[A] ≫ s) ▷ (A ⊗ X) ≫ (α_ A A (A ⊗ X)).hom ≫
        A ◁ A ◁ ModObj.smul (M := A) (X := X) ≫ A ◁ ModObj.smul (M := A) (X := X) :=
    calc s ▷ X ≫ (α_ A A X).hom ≫ A ◁ ModObj.smul (M := A) (X := X)
        _ = ((λ_ A).inv ≫ (η[A] ≫ s) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ X ≫ (α_ A A X).hom ≫
            A ◁ ModObj.smul (M := A) (X := X) := by rw [sep_eq_right A s hs]
        _ = (λ_ A).inv ▷ X ≫ ((η[A] ≫ s) ▷ A) ▷ X ≫ (α_ A A A).hom ▷ X ≫
            (α_ A (A ⊗ A) X).hom ≫ A ◁ (μ[A] ▷ X ≫ ModObj.smul (M := A) (X := X)) := by
          monoidal
        _ = (λ_ A).inv ▷ X ≫ ((η[A] ≫ s) ▷ A) ▷ X ≫ (α_ A A A).hom ▷ X ≫
            (α_ A (A ⊗ A) X).hom ≫ A ◁ ((α_ _ _ _).hom ≫ A ◁ ModObj.smul (M := A) (X := X) ≫
              ModObj.smul (M := A) (X := X)) := by rw [hm]
        _ = _ := by monoidal
  have h4 : s ▷ X ≫ (α_ A A X).hom ≫ A ◁ ModObj.smul (M := A) (X := X) =
      A ◁ (λ_ X).inv ≫ A ◁ ((η[A] ≫ s) ▷ X) ≫ A ◁ (α_ A A X).hom ≫ (α_ A A (A ⊗ X)).inv ≫
        μ[A] ▷ (A ⊗ X) ≫ A ◁ ModObj.smul (M := A) (X := X) :=
    calc s ▷ X ≫ (α_ A A X).hom ≫ A ◁ ModObj.smul (M := A) (X := X)
        _ = ((ρ_ A).inv ≫ A ◁ (η[A] ≫ s) ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ X ≫ (α_ A A X).hom ≫
            A ◁ ModObj.smul (M := A) (X := X) := by rw [sep_eq_left A s hs]
        _ = _ := by monoidal
  rw [h1, h2, ← h3, h4]

end Generic

end CategoryTheory.Separable

namespace CategoryTheory.CentralFunctor

open Separable

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (T : CentralFunctor (Rep.FinDim k G) D)

/-- The central commutative algebra `A` of the fiber category (as in the header, Roads.lean). -/
abbrev 𝔸 : CentralCommAlgebra D := T.commAlgebra (Rep.FinDim.funAlgebra k G)

/-- Every `A`-module is an `A`-linear retract of a free one,
`M ⟶ A ⊗ M ⟶ M` (the section `m ↦ Σ e' ⊗ e'' m`, from `sep_D`). -/
theorem retract_free (M : T.DeEquivariantization) :
    ∃ (i : M ⟶ (FreeModules.toMod (𝔸 T)).obj ⟨M.X⟩) (r : (FreeModules.toMod (𝔸 T)).obj ⟨M.X⟩ ⟶ M),
      i ≫ r = 𝟙 M := by
  obtain ⟨s, hs⟩ := sep_D T
  have hm : μ[T.algebra] ▷ M.X ≫ ModObj.smul (M := T.algebra) (X := M.X) =
      (α_ _ _ _).hom ≫ T.algebra ◁ ModObj.smul (M := T.algebra) (X := M.X) ≫
        ModObj.smul (M := T.algebra) (X := M.X) :=
    ModObj.mul_smul (M := T.algebra) M.X
  refine ⟨Mod.Hom.mk' (sepSec T.algebra s M.X) ?_,
    Mod.Hom.mk' (ModObj.smul (M := T.algebra) (X := M.X)) ?_, Mod.hom_ext _ _ ?_⟩
  · change ModObj.smul (M := T.algebra) (X := M.X) ≫ sepSec T.algebra s M.X =
      T.algebra ◁ sepSec T.algebra s M.X ≫ (α_ _ _ _).inv ≫ μ[T.algebra] ▷ M.X
    exact smul_sepSec T.algebra s M.X hs
  · change ((α_ _ _ _).inv ≫ μ[T.algebra] ▷ M.X) ≫ ModObj.smul (M := T.algebra) (X := M.X) =
      T.algebra ◁ ModObj.smul (M := T.algebra) (X := M.X) ≫
        ModObj.smul (M := T.algebra) (X := M.X)
    rw [Category.assoc, hm, Iso.inv_hom_id_assoc]
  · exact sepSec_smul T.algebra s M.X hs.1

end CategoryTheory.CentralFunctor
