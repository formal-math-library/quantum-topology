import Canon.CategoryTheory.Monoidal.Fusion.Integral
import Canon.CategoryTheory.Monoidal.Fusion.GroupAction
import Canon.CategoryTheory.Monoidal.Fusion.Equivariantization

noncomputable section

universe w v₁ u₁

namespace CategoryTheory

open MonoidalCategory MonoidalLeftAction Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MonoidalCategory

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The underlying autoequivalence of a tensor autoequivalence, `Aut⊗(C) ⥤ Aut(C)`, a strict
monoidal functor (both tensor products are composition).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §3.2, unnumbered (p. 13).
Catalogue: rt-def-equivariantization. -/
def TensorAutoequivalence.toAutoequivalences : TensorAutoequivalence k C ⥤ Autoequivalences C where
  obj F := ⟨⟨MonoidalOpposite.mop F.toFunctor, F.isEquivalence⟩⟩
  map α := ⟨ObjectProperty.isoMk _ α.iso.mop⟩

/-- `Aut⊗(C) ⥤ Aut(C)` is monoidal with identity structure isomorphisms.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §3.2, unnumbered (p. 13).
Catalogue: rt-def-equivariantization. -/
instance TensorAutoequivalence.toAutoequivalences_monoidal :
    (TensorAutoequivalence.toAutoequivalences (k := k) (C := C)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left _ _ :=
        (Category.comp_id _).trans ((Core.hom_ext rfl).trans (Category.id_comp _).symm)
      μIso_hom_natural_right _ _ :=
        (Category.comp_id _).trans ((Core.hom_ext rfl).trans (Category.id_comp _).symm)
      associativity _ _ _ := by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, MonoidalCategory.whiskerLeft_id]
        repeat erw [Category.id_comp]
      left_unitality _ := by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight]
        repeat erw [Category.id_comp]
        exact Core.hom_ext rfl
      right_unitality _ := by
        simp only [Iso.refl_hom]
        erw [MonoidalCategory.whiskerLeft_id]
        repeat erw [Category.id_comp]
        exact Core.hom_ext rfl }

end MonoidalCategory

attribute [local instance] Abelian.hasFiniteBiproducts

section StrongMFrobenius

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- The *strong `m`-Frobenius property* of a fusion category `C` (`IsFusionCategory k C`; here
`m ∈ ℂ` is a nonzero algebraic integer). For every indecomposable finite semisimple `C`-module
category `M` and simple `n ∈ M`, `FPdim(C) / (m · FPdim_M(n))` is an algebraic integer.
Here `FPdim_M` is normalised as in ENO Def. 1.4 (`MonoidalLeftAction.frobeniusPerronDim`,
normalised by `FPdim(Hom(m, n)) = FPdim(m) FPdim(n)`).
Not claimed: that this agrees with the source's normalisation `FPdim(M) = FPdim(C)` (cf.
Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Proposition 2.2, for `C` fusion;
not proved here). Also not claimed: that `k` is such a field, which is the source's standing
assumption; it is not assumed here, and users carry it. The module `FPdim` is `0` when `M` has no
such dimension function, and the clause then holds at that `M` (Lean's division by zero).
See more: Etingof–Nikshych–Ostrik, Weakly group-theoretical and solvable fusion categories, Def. 6.1.
Catalogue: rt-def-strong-m-frobenius-property. -/
def HasStrongMFrobeniusProperty (m : ℂ) : Prop :=
  IsFusionCategory k C ∧ m ≠ 0 ∧ IsIntegral ℤ m ∧
    ∀ (M : Type u₁) [Category.{v₁} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
      [∀ n : M, (MonoidalLeftAction.actionRight C n).IsLeftAdjoint],
      MonoidalLeftAction.IsFiniteSemisimple k C M → MonoidalLeftAction.IsIndecomposable C M →
      ∀ n : M, Simple n → IsIntegral ℤ ((MonoidalCategory.frobeniusPerronDimCat k C : ℂ) /
        (m * MonoidalLeftAction.frobeniusPerronDim k C n))

end StrongMFrobenius

end CategoryTheory
