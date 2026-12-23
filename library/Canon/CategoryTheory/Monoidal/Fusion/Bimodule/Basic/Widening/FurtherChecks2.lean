import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic

universe v₁ v₂ v₃ u₁ u₂ u₃

noncomputable section

namespace CategoryTheory.BimoduleBasicFurtherChecks

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  MonoidalOpposite

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (D : Type u₃) [Category.{v₃} D]
  [MonoidalCategory D] (M : Type u₂) [Category.{v₂} M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleAction C D M]

/-- The functor `Dᴹᵒᵖ ⥤ (Fun_C(M, M))ᴹᵒᵖ`, `mop d ↦ mop (- ⊙ᵣ d)`, induced by
`BimoduleAction.rightMul`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: qt-def-dual-category. -/
def rightMulRev : Dᴹᵒᵖ ⥤ (LeftModuleEndofunctor C M)ᴹᵒᵖ :=
  unmopFunctor D ⋙ BimoduleAction.rightMul C D M ⋙ mopFunctor (LeftModuleEndofunctor C M)

/-- The monoidal structure on `Dᴹᵒᵖ ⥤ (Fun_C(M, M))ᴹᵒᵖ` induced by `rightMul`: the tensorator at
`(mop d, mop d')` is the opposite of `rightMul`'s tensorator at `(d', d)`, the unit that of
`rightMul`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: qt-def-dual-category. -/
instance rightMulRevMonoidal : (rightMulRev C D M).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Functor.Monoidal.εIso (BimoduleAction.rightMul C D M)).mop
      μIso d d' := (Functor.Monoidal.μIso (BimoduleAction.rightMul C D M) d'.unmop d.unmop).mop
      μIso_hom_natural_left f d' := congrArg Quiver.Hom.mop
        (Functor.LaxMonoidal.μ_natural_right (BimoduleAction.rightMul C D M) d'.unmop f.unmop)
      μIso_hom_natural_right d f := congrArg Quiver.Hom.mop
        (Functor.LaxMonoidal.μ_natural_left (BimoduleAction.rightMul C D M) f.unmop d.unmop)
      associativity d d' d'' := congrArg Quiver.Hom.mop
        (Functor.LaxMonoidal.associativity_inv (BimoduleAction.rightMul C D M) d''.unmop
          d'.unmop d.unmop)
      left_unitality d := congrArg Quiver.Hom.mop
        (Functor.LaxMonoidal.right_unitality (BimoduleAction.rightMul C D M) d.unmop)
      right_unitality d := congrArg Quiver.Hom.mop
        (Functor.LaxMonoidal.left_unitality (BimoduleAction.rightMul C D M) d.unmop) }

/-- The monoidal structure on `leftMul ⋙ mopFunctor : C ⥤ (Fun(M, M)_D)ᴹᵒᵖ`: the tensorator at
`(c, c')` is the opposite of `leftMulMop`'s tensorator at `(mop c', mop c)`, the unit that of
`leftMulMop`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: qt-def-dual-category. -/
instance leftMulMopFunctorMonoidal :
    (BimoduleAction.leftMul C D M ⋙ mopFunctor (RightModuleEndofunctor D M)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Functor.Monoidal.εIso (BimoduleAction.leftMulMop C D M)).mop
      μIso c c' :=
        (Functor.Monoidal.μIso (BimoduleAction.leftMulMop C D M) (mop c') (mop c)).mop
      μIso_hom_natural_left f c' := congrArg Quiver.Hom.mop
        (Functor.LaxMonoidal.μ_natural_right (BimoduleAction.leftMulMop C D M) (mop c') f.mop)
      μIso_hom_natural_right c f := congrArg Quiver.Hom.mop
        (Functor.LaxMonoidal.μ_natural_left (BimoduleAction.leftMulMop C D M) f.mop (mop c))
      associativity c c' c'' := congrArg Quiver.Hom.mop
        (Functor.LaxMonoidal.associativity_inv (BimoduleAction.leftMulMop C D M) (mop c'')
          (mop c') (mop c))
      left_unitality c := congrArg Quiver.Hom.mop
        (Functor.LaxMonoidal.right_unitality (BimoduleAction.leftMulMop C D M) (mop c))
      right_unitality c := congrArg Quiver.Hom.mop
        (Functor.LaxMonoidal.left_unitality (BimoduleAction.leftMulMop C D M) (mop c)) }

/-- The tensorator of `Dᴹᵒᵖ ⥤ (Fun_C(M, M))ᴹᵒᵖ` at `(mop d, mop d')`, at `m : M`, is the inverse
right associator `(m ⊙ᵣ d') ⊙ᵣ d ≅ m ⊙ᵣ (d' ⊗ d)`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: qt-def-dual-category. -/
theorem rightMulRev_μ_app (d d' : D) (m : M) :
    (Functor.LaxMonoidal.μ (rightMulRev C D M) (mop d) (mop d')).unmop.1.app m =
      (αᵣ m d' d).inv :=
  rfl

/-- The tensorator of `leftMul ⋙ mopFunctor : C ⥤ (Fun(M, M)_D)ᴹᵒᵖ` at `(c, c')`, at `m : M`,
is the inverse left associator `c ⊙ₗ (c' ⊙ₗ m) ≅ (c ⊗ c') ⊙ₗ m`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: qt-def-dual-category. -/
theorem leftMulMopFunctor_μ_app (c c' : C) (m : M) :
    (Functor.LaxMonoidal.μ (BimoduleAction.leftMul C D M ⋙
      mopFunctor (RightModuleEndofunctor D M)) c c').unmop.1.app m = (αₗ c c' m).inv :=
  rfl

end CategoryTheory.BimoduleBasicFurtherChecks
