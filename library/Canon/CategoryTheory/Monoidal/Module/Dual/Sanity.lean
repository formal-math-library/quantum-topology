import Canon.CategoryTheory.Monoidal.Module.Dual

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory.MonoidalCategory

open MonoidalLeftAction MonoidalRightAction BimoduleAction Opposite

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] [RigidCategory D]
  {M : Type u₂} [Category.{v₂} M]

section LeftDual

variable [(rightDualFunctor C).Monoidal] [(rightDualFunctor D).Monoidal]
  (hC : ∀ X Y : C,
    Functor.LaxMonoidal.μ (rightDualFunctor C) X Y = (rightDualTensorIso X Y).hom.op.mop)
  (hD : ∀ X Y : D,
    Functor.LaxMonoidal.μ (rightDualFunctor D) X Y = (rightDualTensorIso X Y).hom.op.mop)

/-- In `*M`, `d · *m · c = *(c* ⊗ m ⊗ d*)` with DSPS's right duals `x* = xᘁ` on both sides; catches
the left/right naming swap (left duals `ᘁx`) and the mixed ENO convention on either side.
Catalogue: qt-def-left-dual-of-a-bimodule-category. -/
theorem leftDualBimodule_actionObj
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleAction C D M] [(leftDualFunctor C).Monoidal] [(leftDualFunctor D).Monoidal]
    (d : D) (m : M) (c : C) :
    (d ⊙ₗ (@id (LeftDualBimodule C D M hC hD) (op m))) ⊙ᵣ c = op ((cᘁ : C) ⊙ₗ (m ⊙ᵣ (dᘁ : D))) :=
  rfl

/-- The associativity constraint of the right `C`-action of `*M` is the opposite of
`(c ⊗ c')ᘁ ⊙ₗ m ≅ (c'ᘁ ⊗ cᘁ) ⊙ₗ m ≅ c'ᘁ ⊙ₗ cᘁ ⊙ₗ m`, through Mathlib's canonical
`rightDualTensorIso`; catches an unpinned or non-canonical tensorator of the dual functor.
Catalogue: qt-def-left-dual-of-a-bimodule-category. -/
theorem leftDualBimodule_actionAssocIso_right_inv
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleAction C D M] [(leftDualFunctor C).Monoidal] [(leftDualFunctor D).Monoidal]
    (m : M) (c c' : C) :
    (αᵣ (@id (LeftDualBimodule C D M hC hD) (op m)) c c').inv =
      ((rightDualTensorIso c c').hom ⊵ₗ m ≫ (αₗ (c'ᘁ : C) (cᘁ : C) m).hom).op := by
  calc _ = ((Functor.LaxMonoidal.μ (rightDualFunctor C) c c').unmop.unop ⊵ₗ m ≫
        (αₗ (c'ᘁ : C) (cᘁ : C) m).hom).op := rfl
    _ = _ := by rw [hC]; rfl

/-- The associativity constraint of the left `D`-action of `*M` is the opposite of
`m ⊙ᵣ (d ⊗ d')ᘁ ≅ m ⊙ᵣ (d'ᘁ ⊗ dᘁ) ≅ (m ⊙ᵣ d'ᘁ) ⊙ᵣ dᘁ`, through `rightDualTensorIso`; catches an
unpinned tensorator on the `D` side and left duals acting on the `D` side.
Catalogue: qt-def-left-dual-of-a-bimodule-category. -/
theorem leftDualBimodule_actionAssocIso_left_inv
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleAction C D M] [(leftDualFunctor C).Monoidal] [(leftDualFunctor D).Monoidal]
    (d d' : D) (m : M) :
    (αₗ d d' (@id (LeftDualBimodule C D M hC hD) (op m))).inv =
      (m ⊴ᵣ (rightDualTensorIso d d').hom ≫ (αᵣ m (d'ᘁ : D) (dᘁ : D)).hom).op := by
  calc _ = (m ⊴ᵣ (Functor.LaxMonoidal.μ (rightDualFunctor D) d d').unmop.unop ≫
        (αᵣ m (d'ᘁ : D) (dᘁ : D)).hom).op := rfl
    _ = _ := by rw [hD]; rfl

/-- The middle associator of `*M` at `(d, *m, c)` is the opposite of that of `M` at `(cᘁ, m, dᘁ)`.
Catalogue: qt-def-left-dual-of-a-bimodule-category. -/
theorem leftDualBimodule_middleAssoc_hom
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleAction C D M] [(leftDualFunctor C).Monoidal] [(leftDualFunctor D).Monoidal]
    (d : D) (m : M) (c : C) :
    (middleAssoc d (@id (LeftDualBimodule C D M hC hD) (op m)) c).hom =
      (middleAssoc (cᘁ : C) m (dᘁ : D)).hom.op :=
  rfl

end LeftDual

section RightDual

variable [(leftDualFunctor C).Monoidal] [(leftDualFunctor D).Monoidal]
  (hC : ∀ X Y : C,
    Functor.LaxMonoidal.μ (leftDualFunctor C) X Y = (leftDualTensorIso X Y).hom.op.mop)
  (hD : ∀ X Y : D,
    Functor.LaxMonoidal.μ (leftDualFunctor D) X Y = (leftDualTensorIso X Y).hom.op.mop)

/-- In `M*`, `d · m* · c = (*c ⊗ m ⊗ *d)*` with DSPS's left duals `*x = ᘁx` on both sides; catches
the left/right naming swap and the mixed ENO convention (`op m ⊙ᵣ c = op (cᘁ ⊙ₗ m)`).
Catalogue: qt-def-right-dual-of-a-bimodule-category. -/
theorem rightDualBimodule_actionObj
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleAction C D M] [(rightDualFunctor C).Monoidal] [(rightDualFunctor D).Monoidal]
    (d : D) (m : M) (c : C) :
    (d ⊙ₗ (@id (RightDualBimodule C D M hC hD) (op m))) ⊙ᵣ c = op ((ᘁc : C) ⊙ₗ (m ⊙ᵣ (ᘁd : D))) :=
  rfl

/-- The associativity constraint of the right `C`-action of `M*` is the opposite of
`ᘁ(c ⊗ c') ⊙ₗ m ≅ (ᘁc' ⊗ ᘁc) ⊙ₗ m ≅ ᘁc' ⊙ₗ ᘁc ⊙ₗ m`, through Mathlib's `leftDualTensorIso`.
Catalogue: qt-def-right-dual-of-a-bimodule-category. -/
theorem rightDualBimodule_actionAssocIso_right_inv
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleAction C D M] [(rightDualFunctor C).Monoidal] [(rightDualFunctor D).Monoidal]
    (m : M) (c c' : C) :
    (αᵣ (@id (RightDualBimodule C D M hC hD) (op m)) c c').inv =
      ((leftDualTensorIso c c').hom ⊵ₗ m ≫ (αₗ (ᘁc' : C) (ᘁc : C) m).hom).op := by
  calc _ = ((Functor.LaxMonoidal.μ (leftDualFunctor C) c c').unmop.unop ⊵ₗ m ≫
        (αₗ (ᘁc' : C) (ᘁc : C) m).hom).op := rfl
    _ = _ := by rw [hC]; rfl

/-- The associativity constraint of the left `D`-action of `M*` is the opposite of
`m ⊙ᵣ ᘁ(d ⊗ d') ≅ m ⊙ᵣ (ᘁd' ⊗ ᘁd) ≅ (m ⊙ᵣ ᘁd') ⊙ᵣ ᘁd`, through `leftDualTensorIso`.
Catalogue: qt-def-right-dual-of-a-bimodule-category. -/
theorem rightDualBimodule_actionAssocIso_left_inv
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleAction C D M] [(rightDualFunctor C).Monoidal] [(rightDualFunctor D).Monoidal]
    (d d' : D) (m : M) :
    (αₗ d d' (@id (RightDualBimodule C D M hC hD) (op m))).inv =
      (m ⊴ᵣ (leftDualTensorIso d d').hom ≫ (αᵣ m (ᘁd' : D) (ᘁd : D)).hom).op := by
  calc _ = (m ⊴ᵣ (Functor.LaxMonoidal.μ (leftDualFunctor D) d d').unmop.unop ≫
        (αᵣ m (ᘁd' : D) (ᘁd : D)).hom).op := rfl
    _ = _ := by rw [hD]; rfl

/-- The middle associator of `M*` at `(d, m*, c)` is the opposite of that of `M` at `(ᘁc, m, ᘁd)`.
Catalogue: qt-def-right-dual-of-a-bimodule-category. -/
theorem rightDualBimodule_middleAssoc_hom
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleAction C D M] [(rightDualFunctor C).Monoidal] [(rightDualFunctor D).Monoidal]
    (d : D) (m : M) (c : C) :
    (middleAssoc d (@id (RightDualBimodule C D M hC hD) (op m)) c).hom =
      (middleAssoc (ᘁc : C) m (ᘁd : D)).hom.op :=
  rfl

end RightDual

end CategoryTheory.MonoidalCategory
