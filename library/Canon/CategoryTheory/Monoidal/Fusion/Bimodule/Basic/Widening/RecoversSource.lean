import Mathlib.FieldTheory.IsAlgClosed.Basic
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic.Sanity

universe w v₁ v₂ v₃ u₁ u₂ u₃
namespace CategoryTheory
open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Limits Opposite Module Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxLeftLinear
  Functor.OplaxRightLinear
attribute [local instance] Abelian.hasFiniteBiproducts

section PrintedFusion

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- `IsFusionCategory k C` holds exactly when `C` is multifusion and `End(𝟙) ≅ k` as
`k`-vector spaces, the printed clause of a fusion category. The printed regime is `k`
algebraically closed; the equivalence holds over every field, so in particular there.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 4.1.1, pdf p. 82.
Catalogue: rt-def-multifusion-category. -/
theorem isFusionCategory_iff_nonempty_linearEquiv :
    IsFusionCategory k C ↔
      IsMultifusionCategory k C ∧ Nonempty ((𝟙_ C ⟶ 𝟙_ C) ≃ₗ[k] k) := by
  constructor
  · intro h
    have := h.finiteDimensional_hom (𝟙_ C) (𝟙_ C)
    exact ⟨h.toIsMultifusionCategory,
      ⟨LinearEquiv.ofFinrankEq _ _ (h.finrank_end_tensorUnit.trans (Module.finrank_self k).symm)⟩⟩
  · rintro ⟨h, ⟨e⟩⟩
    exact { toIsMultifusionCategory := h
            finrank_end_tensorUnit := e.finrank_eq.trans (Module.finrank_self k) }

end PrintedFusion

attribute [local instance] FusionBimodulePrep.fgModuleCatRigid_prep in
/-- An example outside the source's regime: `ℚ` is not algebraically closed, and `Vec_ℚ` is a
fusion category in the sense of `IsFusionCategory`. The source (working over an algebraically
closed field) says nothing about this case.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 4.1.1, p. 82.
Catalogue: rt-def-multifusion-category. -/
theorem not_isAlgClosed_rat_and_isFusionCategory :
    ¬ IsAlgClosed ℚ ∧ IsFusionCategory ℚ (FGModuleCat.{0} ℚ) := by
  refine ⟨fun h => ?_, vecRatFusion_prepWitness⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (-1 : ℚ)
  have := mul_self_nonneg z
  linarith

namespace FusionBimoduleTie

/-- A monoidal functor `F : A ⥤ B` is monoidal as a functor `Aᴹᵒᵖ ⥤ Bᴹᵒᵖ` between the monoidal
opposites, with tensorator `F(Y) ⊗ F(X) ≅ F(Y ⊗ X)` at `(mop X, mop Y)`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
@[instance_reducible]
def mopMonoidal {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {B : Type u₂}
    [Category.{v₂} B] [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal] :
    (unmopFunctor A ⋙ F ⋙ mopFunctor B).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Functor.Monoidal.εIso F).mop
      μIso X Y := (Functor.Monoidal.μIso F Y.unmop X.unmop).mop
      μIso_hom_natural_left f Y := Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.μ_natural_right F Y.unmop f.unmop)
      μIso_hom_natural_right X g := Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.μ_natural_left F g.unmop X.unmop)
      associativity X Y Z := Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.associativity_inv F Z.unmop Y.unmop X.unmop)
      left_unitality X := Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.right_unitality F X.unmop)
      right_unitality X := Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.left_unitality F X.unmop) }

end FusionBimoduleTie

section PrintedTensorFunctors

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₃} [Category.{v₃} D]
  [MonoidalCategory D] {M : Type u₂} [Category.{v₂} M]

/-- In `(LeftModuleEndofunctor C M)ᴹᵒᵖ`, the source's `Fun_C(M, M)`, `mop F ⊗ mop G` acts as
`F ∘ G` (first `G`, then `F`), with lineator `μ_F ≫ F(μ_G)`. This is the order forced by (20).
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
theorem LeftModuleEndofunctor.mop_tensorObj_obj_μₗ [MonoidalLeftAction C M]
    (F G : LeftModuleEndofunctor C M) (c : C) (m : M) :
    (MonoidalOpposite.mop F ⊗ MonoidalOpposite.mop G).unmop.toFunctor.obj m =
      F.toFunctor.obj (G.toFunctor.obj m) ∧
    μₗ (MonoidalOpposite.mop F ⊗ MonoidalOpposite.mop G).unmop.toFunctor c m =
      μₗ F.toFunctor c (G.toFunctor.obj m) ≫ F.toFunctor.map (μₗ G.toFunctor c m) := ⟨rfl, rfl⟩

variable [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleAction C D M]

/-- Tie to (20) as printed: `R : Dʳᵉᵛ ⥤ Fun_C(M, M)`, `mop d ↦ mop (- ⊙ᵣ d)`, into the printed
`Fun_C(M, M) = (LeftModuleEndofunctor C M)ᴹᵒᵖ`, has a tensor structure (`Nonempty`); the proof takes
it from `rightMulMonoidal`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
theorem rightMul_printed_monoidal :
    Nonempty (unmopFunctor D ⋙ BimoduleAction.rightMul C D M ⋙
      mopFunctor (LeftModuleEndofunctor C M)).Monoidal :=
  ⟨FusionBimoduleTie.mopMonoidal (BimoduleAction.rightMul C D M)⟩

/-- The tensorator of the printed `R` at `(mop d, mop d')` is `R(d) ∘ R(d') ≅ R(d' ⊗ d)`, i.e.
`(m ⊙ d') ⊙ d ⟶ m ⊙ (d' ⊗ d)`, the inverse right associator: `R(d ⊗ʳᵉᵛ d') = R(d' ⊗ d)`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
theorem rightMul_printed_μ_app (d d' : D) (m : M) :
    letI := FusionBimoduleTie.mopMonoidal (BimoduleAction.rightMul C D M)
    (Functor.LaxMonoidal.μ (unmopFunctor D ⋙ BimoduleAction.rightMul C D M ⋙
      mopFunctor (LeftModuleEndofunctor C M)) (MonoidalOpposite.mop d)
        (MonoidalOpposite.mop d')).unmop.1.app m = (αᵣ m d' d).inv :=
  rfl

/-- Tie to (21) as printed: `L : C ⥤ Fun(M, M)_D`, `c ↦ mop (c ⊙ₗ -)`, out of `C` itself into
the printed `Fun(M, M)_D = (RightModuleEndofunctor D M)ᴹᵒᵖ`, is a tensor functor, built from
`leftMulMopMonoidal`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
@[instance_reducible]
def leftMulPrintedMonoidal :
    (BimoduleAction.leftMul C D M ⋙ mopFunctor (RightModuleEndofunctor D M)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Functor.Monoidal.εIso (BimoduleAction.leftMulMop C D M)).mop
      μIso c c' := (Functor.Monoidal.μIso (BimoduleAction.leftMulMop C D M)
        (MonoidalOpposite.mop c') (MonoidalOpposite.mop c)).mop
      μIso_hom_natural_left f c' := Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.μ_natural_right (BimoduleAction.leftMulMop C D M)
          (MonoidalOpposite.mop c') f.mop)
      μIso_hom_natural_right c g := Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.μ_natural_left (BimoduleAction.leftMulMop C D M) g.mop
          (MonoidalOpposite.mop c))
      associativity c c' c'' := Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.associativity_inv (BimoduleAction.leftMulMop C D M)
          (MonoidalOpposite.mop c'') (MonoidalOpposite.mop c') (MonoidalOpposite.mop c))
      left_unitality c := Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.right_unitality (BimoduleAction.leftMulMop C D M)
          (MonoidalOpposite.mop c))
      right_unitality c := Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.left_unitality (BimoduleAction.leftMulMop C D M)
          (MonoidalOpposite.mop c)) }

/-- The tensorator of the printed `L` at `(c, c')` is `L(c) ∘ L(c') ≅ L(c ⊗ c')`, i.e.
`c ⊙ (c' ⊙ m) ⟶ (c ⊗ c') ⊙ m`, the inverse left associator, out of `C` unreversed.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
theorem leftMul_printed_μ_app (c c' : C) (m : M) :
    letI := leftMulPrintedMonoidal (C := C) (D := D) (M := M)
    (Functor.LaxMonoidal.μ (BimoduleAction.leftMul C D M ⋙
      mopFunctor (RightModuleEndofunctor D M)) c c').unmop.1.app m = (αₗ c c' m).inv :=
  rfl

/-- The unit constraint of the printed `L` is `m ⟶ 𝟙 ⊙ m`, the inverse left unitor.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
theorem leftMul_printed_ε_app (m : M) :
    letI := leftMulPrintedMonoidal (C := C) (D := D) (M := M)
    (Functor.LaxMonoidal.ε (BimoduleAction.leftMul C D M ⋙
      mopFunctor (RightModuleEndofunctor D M))).unmop.1.app m = (λₗ[C] m).inv :=
  rfl

end PrintedTensorFunctors

end CategoryTheory
