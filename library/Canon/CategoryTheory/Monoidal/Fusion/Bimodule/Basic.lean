import Canon.CategoryTheory.Monoidal.Module.Presentable
import Canon.TensorCat.InternalHom
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Rigid.Functor
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Limits Functor.LaxLeftLinear Functor.LaxRightLinear

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A *multifusion category* over a field `k` ([ENO1, §2.4]; EGNO Definition 4.1.1): an abelian
`k`-linear rigid monoidal category with `k`-bilinear tensor product, finite-dimensional Hom
spaces, which is semisimple (every object a finite biproduct of simple objects) with finitely many
simple objects up to isomorphism. The zero category is allowed (`n = 0` in the two existence
fields).
Regime: the source assumes `k` algebraically closed (EGNO p. 82, where the ground field is fixed
to be algebraically closed); here `k` is any field (`[Field k]`), which is wider; the source's
setting is recovered by `[IsAlgClosed k]`. Over a non-closed `k`, End(simple) = k may fail
(e.g. Rep_ℝ(ℤ/3)).

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 29, unnumbered (within
the proof of Lemma 5.1), citing [ENO1, Section 2.4].
Catalogue: rt-def-multifusion-category. -/
class IsMultifusionCategory (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] : Prop where
  finiteDimensional_hom (X Y : C) : FiniteDimensional k (X ⟶ Y)
  exists_iso_biproduct_simple (X : C) :
    ∃ (n : ℕ) (S : Fin n → C), (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S)
  exists_simple_representatives :
    ∃ (n : ℕ) (S : Fin n → C), ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)

/-- A *fusion category*: a multifusion category with `End(𝟙) ≅ k`.
Regime: the source assumes `k` algebraically closed (EGNO p. 82, where the ground field is fixed
to be algebraically closed); here `k` is any field (`[Field k]`), which is wider; the source's
setting is recovered by `[IsAlgClosed k]`. Over a non-closed `k`, End(simple) = k may fail
(e.g. Rep_ℝ(ℤ/3)).

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 29, unnumbered (within
the proof of Lemma 5.1), citing [ENO1, Section 2.4].
Catalogue: rt-def-multifusion-category. -/
class IsFusionCategory (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] : Prop extends IsMultifusionCategory k C where
  finrank_end_tensorUnit : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1

namespace MonoidalCategory

section Opposite

attribute [local instance] endofunctorMonoidalCategory

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M]

/-- The *opposite module category* of a right `C`-module category `M`: `Mᵒᵖ` with the left action
`X ⊙ₗ op m := op (m ⊙ᵣ ᘁX)`, through the left dual functor `C ⥤ (Cᵒᵖ)ᴹᵒᵖ`. Its associativity
constraint comes from the canonical isomorphisms `ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX` (Mathlib's
`leftDualTensorIso`): the tensorator of the monoidal structure on the left dual functor is pinned to
them by `hμ` (the unit constraint is then determined by unitality). The
`Functor.Monoidal` instance built from `leftDualTensorIso` is not yet in Mathlib.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered (prose).
Catalogue: rt-def-opposite-module-category. -/
@[instance_reducible]
def MonoidalRightAction.leftActionOnOpposite [LeftRigidCategory C] [(leftDualFunctor C).Monoidal]
    [MonoidalRightAction C M]
    (_hμ : ∀ X Y : C,
      Functor.LaxMonoidal.μ (leftDualFunctor C) X Y = (leftDualTensorIso X Y).hom.op.mop) :
    MonoidalLeftAction C Mᵒᵖ :=
  letI := MonoidalRightAction.oppositeRightAction (C := C) (D := M)
  letI := MonoidalLeftAction.monoidalOppositeLeftAction (C := Cᵒᵖ) (D := Mᵒᵖ)
  actionOfMonoidalFunctorToEndofunctorMop (leftDualFunctor C ⋙ curriedActionMop (Cᵒᵖ)ᴹᵒᵖ Mᵒᵖ)

/-- The *opposite module category* of a left `C`-module category `N`: `Nᵒᵖ` with the right action
`op n ⊙ᵣ X := op (Xᘁ ⊙ₗ n)`, through the right dual functor, whose tensorator is pinned by `hμ` to
the canonical isomorphisms `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` (Mathlib's `rightDualTensorIso`).

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered (prose).
Catalogue: rt-def-opposite-module-category. -/
@[instance_reducible]
def MonoidalLeftAction.rightActionOnOpposite [RightRigidCategory C]
    [(rightDualFunctor C).Monoidal] [MonoidalLeftAction C M]
    (_hμ : ∀ X Y : C,
      Functor.LaxMonoidal.μ (rightDualFunctor C) X Y = (rightDualTensorIso X Y).hom.op.mop) :
    MonoidalRightAction C Mᵒᵖ :=
  letI := MonoidalLeftAction.oppositeLeftAction (C := C) (D := M)
  letI := MonoidalRightAction.monoidalOppositeRightAction (C := Cᵒᵖ) (D := Mᵒᵖ)
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (rightDualFunctor C ⋙ MonoidalRightAction.curriedAction (Cᵒᵖ)ᴹᵒᵖ Mᵒᵖ)

end Opposite

end MonoidalCategory

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (D : Type u₃) [Category.{v₃} D]
  [MonoidalCategory D] (M : Type u₂) [Category.{v₂} M]

namespace MonoidalCategory

open BimoduleAction in
/-- The *opposite bimodule category*: for a `(C, D)`-bimodule `M`, `Mᵒᵖ` is a `(D, C)`-bimodule,
with the left `D`-action `d ⊙ₗ op m = op (m ⊙ᵣ ᘁd)` of `leftActionOnOpposite`, the right
`C`-action `op m ⊙ᵣ c = op (cᘁ ⊙ₗ m)` of `rightActionOnOpposite`, and middle associator
`(d ⊙ₗ op m) ⊙ᵣ c ≅ d ⊙ₗ (op m ⊙ᵣ c)` the opposite of `M`'s middle associator at `(cᘁ, m, ᘁd)`.
Each naturality is the opposite of one of `M`'s; the pentagon against `αₗ` (resp. `αᵣ`) of `Mᵒᵖ`
is the opposite of `M`'s pentagon against `αᵣ` (resp. `αₗ`), and likewise for the triangles.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered (prose).
Catalogue: rt-def-opposite-module-category. -/
@[instance_reducible]
def BimoduleAction.opposite [RightRigidCategory C] [(rightDualFunctor C).Monoidal]
    [LeftRigidCategory D] [(leftDualFunctor D).Monoidal] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [BimoduleAction C D M]
    (hμD : ∀ X Y : D,
      Functor.LaxMonoidal.μ (leftDualFunctor D) X Y = (leftDualTensorIso X Y).hom.op.mop)
    (hμC : ∀ X Y : C,
      Functor.LaxMonoidal.μ (rightDualFunctor C) X Y = (rightDualTensorIso X Y).hom.op.mop) :
    letI := MonoidalRightAction.leftActionOnOpposite D M hμD
    letI := MonoidalLeftAction.rightActionOnOpposite C M hμC
    BimoduleAction D C Mᵒᵖ :=
  letI := MonoidalRightAction.leftActionOnOpposite D M hμD
  letI := MonoidalLeftAction.rightActionOnOpposite C M hμC
  { middleAssoc d m c := (middleAssoc (cᘁ : C) m.unop (ᘁd : D)).op
    middleAssoc_naturality_left f m c :=
      Quiver.Hom.unop_inj (middleAssoc_naturality_right (cᘁ : C) m.unop (ᘁf)).symm
    middleAssoc_naturality_mid d _ _ g c :=
      Quiver.Hom.unop_inj (middleAssoc_naturality_mid (cᘁ : C) g.unop (ᘁd : D)).symm
    middleAssoc_naturality_right d m _ _ h :=
      Quiver.Hom.unop_inj (middleAssoc_naturality_left (hᘁ) m.unop (ᘁd : D)).symm
    pentagon_left a a' m b := by
      have key : ∀ {z : D} (e : (ᘁa' : D) ⊗ (ᘁa : D) ⟶ z),
          ((αᵣ ((bᘁ : C) ⊙ₗ m.unop) (ᘁa' : D) (ᘁa : D)).inv ≫ ((bᘁ : C) ⊙ₗ m.unop) ⊴ᵣ e) ≫
              (middleAssoc (bᘁ : C) m.unop z).hom =
            ((middleAssoc (bᘁ : C) m.unop (ᘁa' : D)).hom ⊵ᵣ (ᘁa : D) ≫
              (middleAssoc (bᘁ : C) (m.unop ⊙ᵣ (ᘁa' : D)) (ᘁa : D)).hom) ≫
                (bᘁ : C) ⊴ₗ ((αᵣ m.unop (ᘁa' : D) (ᘁa : D)).inv ≫ m.unop ⊴ᵣ e) := by
        intro z e
        simp only [Category.assoc]
        rw [middleAssoc_naturality_right, MonoidalLeftAction.actionHomRight_comp]
        simp only [← Category.assoc]
        congr 1
        rw [Iso.inv_comp_eq, ← cancel_mono ((bᘁ : C) ⊴ₗ (αᵣ m.unop (ᘁa' : D) (ᘁa : D)).hom),
          pentagon_right]
        simp only [Category.assoc, MonoidalLeftAction.actionHomRight_inv_hom, Category.comp_id]
      exact Quiver.Hom.unop_inj (key (Functor.OplaxMonoidal.δ (leftDualFunctor D) a a').unmop.unop)
    pentagon_right a m b b' := by
      have key : ∀ {z : C} (e : (b'ᘁ : C) ⊗ (bᘁ : C) ⟶ z),
          ((αₗ (b'ᘁ : C) (bᘁ : C) m.unop).inv ≫ e ⊵ₗ m.unop) ⊵ᵣ (ᘁa : D) ≫
              (middleAssoc z m.unop (ᘁa : D)).hom =
            ((middleAssoc (b'ᘁ : C) ((bᘁ : C) ⊙ₗ m.unop) (ᘁa : D)).hom ≫
              (b'ᘁ : C) ⊴ₗ (middleAssoc (bᘁ : C) m.unop (ᘁa : D)).hom) ≫
                (αₗ (b'ᘁ : C) (bᘁ : C) (m.unop ⊙ᵣ (ᘁa : D))).inv ≫
                  e ⊵ₗ (m.unop ⊙ᵣ (ᘁa : D)) := by
        intro z e
        simp only [Category.assoc]
        rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, middleAssoc_naturality_left]
        simp only [← Category.assoc]
        congr 1
        rw [Iso.eq_comp_inv, Category.assoc, pentagon_left,
          MonoidalRightAction.inv_hom_actionHomLeft_assoc]
      exact Quiver.Hom.unop_inj
        (key (Functor.OplaxMonoidal.δ (rightDualFunctor C) b b').unmop.unop)
    triangle_left m b := by
      have key : ∀ {w : D} (e : 𝟙_ D ⟶ w),
          ((ρᵣ ((bᘁ : C) ⊙ₗ m.unop)).inv ≫ ((bᘁ : C) ⊙ₗ m.unop) ⊴ᵣ e) ≫
              (middleAssoc (bᘁ : C) m.unop w).hom =
            (bᘁ : C) ⊴ₗ ((ρᵣ m.unop).inv ≫ m.unop ⊴ᵣ e) := by
        intro w e
        rw [Category.assoc, middleAssoc_naturality_right, MonoidalLeftAction.actionHomRight_comp]
        simp only [← Category.assoc]
        congr 1
        rw [Iso.inv_comp_eq, ← triangle_right, Category.assoc,
          ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
          MonoidalLeftAction.actionHomRight_id, Category.comp_id]
      exact Quiver.Hom.unop_inj (key (Functor.OplaxMonoidal.η (leftDualFunctor D)).unmop.unop)
    triangle_right a m := by
      have key : ∀ {w : C} (e : 𝟙_ C ⟶ w),
          ((λₗ m.unop).inv ≫ e ⊵ₗ m.unop) ⊵ᵣ (ᘁa : D) ≫ (middleAssoc w m.unop (ᘁa : D)).hom =
            (λₗ (m.unop ⊙ᵣ (ᘁa : D))).inv ≫ e ⊵ₗ (m.unop ⊙ᵣ (ᘁa : D)) := by
        intro w e
        rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, middleAssoc_naturality_left,
          ← Category.assoc]
        congr 1
        rw [← cancel_mono (λₗ (m.unop ⊙ᵣ (ᘁa : D))).hom, Category.assoc, triangle_left,
          ← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
          MonoidalRightAction.id_actionHomLeft, Iso.inv_hom_id]
      exact Quiver.Hom.unop_inj (key (Functor.OplaxMonoidal.η (rightDualFunctor C)).unmop.unop) }

variable {C M} in
open scoped Classical in
/-- The *internal Hom* of two objects `m` and `n` of a category `M` on which the monoidal
category `C` acts from the left: an object of `C` that represents the contravariant functor
`X ↦ Hom_M(X ⊙ₗ m, n)` from `C` to sets.  It is the object of a chosen
`TensorCat.InternalHom C m n`, so it comes with bijections `Hom_C(X, internalHom m n) ≃
Hom_M(X ⊙ₗ m, n)` natural in `X`, and every object with such bijections is isomorphic to it.
For a multifusion category over an algebraically closed field acting bilinearly on a category
with finite-dimensional spaces of morphisms such an object exists for all `m` and `n`.

See more: standard textbooks
Convention: the chosen representing object, unique up to isomorphism; `C` is any monoidal category acting on any category, the source's fusion category and module category being the case where it exists for all `m`, `n`. Where none exists, outside the source's setting, the value is the unit object. -/
noncomputable def MonoidalLeftAction.internalHom [MonoidalLeftAction C M] (m n : M) : C :=
  if h : Nonempty (TensorCat.InternalHom C m n) then h.some.obj else 𝟙_ C

end MonoidalCategory

variable {C} in
/-- The *canonical algebra* of a tensor functor `T : E ⥤ C` with a right adjoint `I`: the algebra
`A = I(𝟙)` in `E` (the right adjoint is lax monoidal), representing `Z ↦ Hom_C(T Z, 𝟙)`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Remark 3.9.
Catalogue: rt-con-canonical-algebra-representing-tensor-functor-fusion-categor. -/
noncomputable def Functor.canonicalAlgebra {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
    (T : E ⥤ C) [T.Monoidal] [T.IsLeftAdjoint] : Mon E :=
  letI := (Adjunction.ofIsLeftAdjoint T).rightAdjointLaxMonoidal
  T.rightAdjoint.mapMon.obj (Mon.trivial C)

namespace Functor

variable {C} {M} {N : Type u₃} [Category.{v₃} N] {P : Type*} [Category P]

/-- The identity functor is a `C`-module functor, with identity lineator: the unit object of
`Fun_C(M, M)`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
instance LeftLinear.id [MonoidalLeftAction C M] : (𝟭 M).LeftLinear C where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

/-- The composite of `C`-module functors is a `C`-module functor, with lineator
`c ⊙ₗ G (F m) ⟶ G (c ⊙ₗ F m) ⟶ G (F (c ⊙ₗ m))`: the tensor product of `Fun_C(M, M)`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
instance LeftLinear.comp [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [MonoidalLeftAction C P] (F : M ⥤ N) (G : N ⥤ P) [F.LeftLinear C] [G.LeftLinear C] :
    (F ⋙ G).LeftLinear C where
  μₗ c m := μₗ G c (F.obj m) ≫ G.map (μₗ F c m)
  δₗ c m := G.map (OplaxLeftLinear.δₗ F c m) ≫ OplaxLeftLinear.δₗ G c (F.obj m)
  μₗ_naturality_left f m := by
    simp only [comp_obj, comp_map, Category.assoc, μₗ_naturality_left_assoc, ← G.map_comp,
      μₗ_naturality_left]
  μₗ_naturality_right c _ _ f := by
    simp only [comp_obj, comp_map, Category.assoc, μₗ_naturality_right_assoc, ← G.map_comp,
      μₗ_naturality_right]
  μₗ_associativity c c' m := by
    simp only [comp_obj, comp_map, Category.assoc, ← G.map_comp, μₗ_associativity]
    simp only [G.map_comp, μₗ_associativity_assoc, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc, μₗ_naturality_right_assoc]
  μₗ_unitality m := by
    simp only [comp_obj, comp_map, Category.assoc, ← G.map_comp, ← μₗ_unitality]
  δₗ_naturality_left f m := by
    simp only [comp_obj, comp_map, ← G.map_comp_assoc, OplaxLeftLinear.δₗ_naturality_left]
    simp only [G.map_comp, Category.assoc, OplaxLeftLinear.δₗ_naturality_left]
  δₗ_naturality_right c _ _ f := by
    simp only [comp_obj, comp_map, ← G.map_comp_assoc, OplaxLeftLinear.δₗ_naturality_right]
    simp only [G.map_comp, Category.assoc, OplaxLeftLinear.δₗ_naturality_right]
  δₗ_associativity c c' m := by
    simp only [comp_obj, comp_map, Category.assoc, OplaxLeftLinear.δₗ_associativity,
      ← G.map_comp_assoc]
    simp only [G.map_comp, Category.assoc, OplaxLeftLinear.δₗ_naturality_right_assoc,
      MonoidalLeftAction.actionHomRight_comp]
  δₗ_unitality_inv m := by
    simp only [comp_obj, comp_map, ← G.map_comp_assoc, ← OplaxLeftLinear.δₗ_unitality_inv]
  μₗ_comp_δₗ c m := by
    simp only [comp_obj, Category.assoc, ← G.map_comp_assoc, LeftLinear.μₗ_comp_δₗ, G.map_id,
      Category.id_comp]
  δₗ_comp_μₗ c m := by
    simp only [comp_obj, Category.assoc, LeftLinear.δₗ_comp_μₗ_assoc, ← G.map_comp,
      LeftLinear.δₗ_comp_μₗ, G.map_id]

/-- The lineator of a composite of `C`-module functors: `μ_{F ⋙ G} = μ_G ≫ G(μ_F)`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
@[simp]
lemma LeftLinear.comp_μₗ [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [MonoidalLeftAction C P] (F : M ⥤ N) (G : N ⥤ P) [F.LeftLinear C] [G.LeftLinear C] (c : C)
    (m : M) : μₗ (F ⋙ G) c m = μₗ G c (F.obj m) ≫ G.map (μₗ F c m) :=
  rfl

/-- The lineator of the identity functor is the identity.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
@[simp]
lemma LeftLinear.id_μₗ [MonoidalLeftAction C M] (c : C) (m : M) : μₗ (𝟭 M) c m = 𝟙 _ :=
  rfl

/-- The identity functor is a right `C`-module functor, with identity lineator: the unit object
of `C*_M = Fun(M, M)_C`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
instance RightLinear.id [MonoidalRightAction C M] : (𝟭 M).RightLinear C where
  μᵣ _ _ := 𝟙 _
  δᵣ _ _ := 𝟙 _
  μᵣ_comp_δᵣ _ _ := Category.id_comp _
  δᵣ_comp_μᵣ _ _ := Category.id_comp _

/-- The composite of right `C`-module functors is a right `C`-module functor, with lineator
`G (F m) ⊙ᵣ c ⟶ G (F m ⊙ᵣ c) ⟶ G (F (m ⊙ᵣ c))`: the tensor product of `C*_M`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
instance RightLinear.comp [MonoidalRightAction C M] [MonoidalRightAction C N]
    [MonoidalRightAction C P] (F : M ⥤ N) (G : N ⥤ P) [F.RightLinear C] [G.RightLinear C] :
    (F ⋙ G).RightLinear C where
  μᵣ m c := μᵣ G (F.obj m) c ≫ G.map (μᵣ F m c)
  δᵣ m c := G.map (OplaxRightLinear.δᵣ F m c) ≫ OplaxRightLinear.δᵣ G (F.obj m) c
  μᵣ_naturality_left f c := by
    simp only [comp_obj, comp_map, Category.assoc, μᵣ_naturality_left_assoc, ← G.map_comp,
      μᵣ_naturality_left]
  μᵣ_naturality_right m _ _ f := by
    simp only [comp_obj, comp_map, Category.assoc, μᵣ_naturality_right_assoc, ← G.map_comp,
      μᵣ_naturality_right]
  μᵣ_associativity m c c' := by
    simp only [comp_obj, comp_map, Category.assoc, ← G.map_comp, μᵣ_associativity]
    simp only [G.map_comp, μᵣ_associativity_assoc, MonoidalRightAction.comp_actionHomLeft,
      Category.assoc, μᵣ_naturality_left_assoc]
  μᵣ_unitality m := by
    simp only [comp_obj, comp_map, Category.assoc, ← G.map_comp, ← μᵣ_unitality]
  δᵣ_naturality_left f c := by
    simp only [comp_obj, comp_map, ← G.map_comp_assoc, OplaxRightLinear.δᵣ_naturality_left]
    simp only [G.map_comp, Category.assoc, OplaxRightLinear.δᵣ_naturality_left]
  δᵣ_naturality_right m _ _ f := by
    simp only [comp_obj, comp_map, ← G.map_comp_assoc, OplaxRightLinear.δᵣ_naturality_right]
    simp only [G.map_comp, Category.assoc, OplaxRightLinear.δᵣ_naturality_right]
  δᵣ_associativity m c c' := by
    simp only [comp_obj, comp_map, Category.assoc, OplaxRightLinear.δᵣ_associativity,
      ← G.map_comp_assoc]
    simp only [G.map_comp, Category.assoc, OplaxRightLinear.δᵣ_naturality_left_assoc,
      MonoidalRightAction.comp_actionHomLeft]
  δᵣ_unitality_inv m := by
    simp only [comp_obj, comp_map, ← G.map_comp_assoc, ← OplaxRightLinear.δᵣ_unitality_inv]
  μᵣ_comp_δᵣ m c := by
    simp only [comp_obj, Category.assoc, ← G.map_comp_assoc, RightLinear.μᵣ_comp_δᵣ, G.map_id,
      Category.id_comp]
  δᵣ_comp_μᵣ m c := by
    simp only [comp_obj, Category.assoc, RightLinear.δᵣ_comp_μᵣ_assoc, ← G.map_comp,
      RightLinear.δᵣ_comp_μᵣ, G.map_id]

/-- The lineator of a composite of right `C`-module functors: `μ_{F ⋙ G} = μ_G ≫ G(μ_F)`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
@[simp]
lemma RightLinear.comp_μᵣ [MonoidalRightAction C M] [MonoidalRightAction C N]
    [MonoidalRightAction C P] (F : M ⥤ N) (G : N ⥤ P) [F.RightLinear C] [G.RightLinear C]
    (m : M) (c : C) : μᵣ (F ⋙ G) m c = μᵣ G (F.obj m) c ≫ G.map (μᵣ F m c) :=
  rfl

/-- The lineator of the identity functor is the identity.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
@[simp]
lemma RightLinear.id_μᵣ [MonoidalRightAction C M] (m : M) (c : C) : μᵣ (𝟭 M) m c = 𝟙 _ :=
  rfl

end Functor

namespace MonoidalCategory

/-- A *left `C`-module endofunctor* of `M`: an endofunctor with a `C`-module functor structure.
Morphisms are the `C`-module natural transformations. This is `Fun_C(M, M)`.

See more: standard textbooks
Convention: the objects of the dual category; each is `k`-linear by the laws, so linearity is no extra field: for linear `C` with direct sums acting bilinearly every module endofunctor is proved additive and `k`-linear (`LeftModuleEndofunctor.additive_and_linear`). `C` is any monoidal category. -/
structure LeftModuleEndofunctor [MonoidalLeftAction C M] where
  /-- The underlying endofunctor. -/
  toFunctor : M ⥤ M
  /-- The `C`-module functor structure (lineator `μₗ : c ⊙ₗ F m ≅ F (c ⊙ₗ m)`) of the
  underlying endofunctor. -/
  [leftLinear : toFunctor.LeftLinear C]

/-- A *right `C`-module endofunctor* of `M`, morphisms the `C`-module natural transformations.
For `C` fusion and `M` indecomposable this is the *dual category* `C*_M`; in general `Fun(M, M)_C`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered.
See more: standard textbooks
Convention: as in ENO, `M` is a right module category, a left one over `C` with reversed product. The objects of the dual category; each is `k`-linear by the laws, so linearity is no extra field: for linear `C` with direct sums acting bilinearly every module endofunctor is additive and `k`-linear. -/
structure RightModuleEndofunctor [MonoidalRightAction C M] where
  /-- The underlying endofunctor. -/
  toFunctor : M ⥤ M
  /-- The right `C`-module functor structure (lineator `μᵣ : F m ⊙ᵣ c ≅ F (m ⊙ᵣ c)`) of the
  underlying endofunctor. -/
  [rightLinear : toFunctor.RightLinear C]

attribute [instance] LeftModuleEndofunctor.leftLinear RightModuleEndofunctor.rightLinear

/-- `Fun_C(M, M)`: morphisms are natural transformations `τ` with
`c ⊴ₗ τ_m ≫ μ_G = μ_F ≫ τ_{c ⊙ₗ m}`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
instance LeftModuleEndofunctor.category [MonoidalLeftAction C M] :
    Category (LeftModuleEndofunctor C M) where
  Hom F G := { τ : F.toFunctor ⟶ G.toFunctor // ∀ (c : C) (m : M),
    c ⊴ₗ τ.app m ≫ μₗ G.toFunctor c m = μₗ F.toFunctor c m ≫ τ.app (c ⊙ₗ m) }
  id F := ⟨𝟙 _, fun c m => by
    simp only [NatTrans.id_app, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
      Category.comp_id]⟩
  comp τ σ := ⟨τ.1 ≫ σ.1, fun c m => by
    simp only [NatTrans.comp_app, MonoidalLeftAction.actionHomRight_comp, Category.assoc, σ.2,
      reassoc_of% (τ.2 c m)]⟩
  id_comp τ := Subtype.ext (Category.id_comp τ.1)
  comp_id τ := Subtype.ext (Category.comp_id τ.1)
  assoc τ σ ρ := Subtype.ext (Category.assoc τ.1 σ.1 ρ.1)

/-- `C*_M = Fun(M, M)_C`: morphisms are natural transformations `τ` with
`τ_m ⊵ᵣ c ≫ μ_G = μ_F ≫ τ_{m ⊙ᵣ c}`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
instance RightModuleEndofunctor.category [MonoidalRightAction C M] :
    Category (RightModuleEndofunctor C M) where
  Hom F G := { τ : F.toFunctor ⟶ G.toFunctor // ∀ (m : M) (c : C),
    τ.app m ⊵ᵣ c ≫ μᵣ G.toFunctor m c = μᵣ F.toFunctor m c ≫ τ.app (m ⊙ᵣ c) }
  id F := ⟨𝟙 _, fun m c => by
    simp only [NatTrans.id_app, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
      Category.comp_id]⟩
  comp τ σ := ⟨τ.1 ≫ σ.1, fun m c => by
    simp only [NatTrans.comp_app, MonoidalRightAction.comp_actionHomLeft, Category.assoc, σ.2,
      reassoc_of% (τ.2 m c)]⟩
  id_comp τ := Subtype.ext (Category.id_comp τ.1)
  comp_id τ := Subtype.ext (Category.comp_id τ.1)
  assoc τ σ ρ := Subtype.ext (Category.assoc τ.1 σ.1 ρ.1)

section HomAPI

variable {C M}

/-- Morphisms of `Fun_C(M, M)` are equal when their underlying natural transformations are.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
@[ext]
lemma LeftModuleEndofunctor.hom_ext [MonoidalLeftAction C M] {F G : LeftModuleEndofunctor C M}
    {τ σ : F ⟶ G} (h : τ.1 = σ.1) : τ = σ :=
  Subtype.ext h

/-- The identity of `F` in `Fun_C(M, M)` is the identity transformation of `F`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
@[simp]
lemma LeftModuleEndofunctor.id_val [MonoidalLeftAction C M] (F : LeftModuleEndofunctor C M) :
    (𝟙 F : F ⟶ F).1 = 𝟙 F.toFunctor :=
  rfl

/-- Composition in `Fun_C(M, M)` is vertical composition of natural transformations.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
@[simp]
lemma LeftModuleEndofunctor.comp_val [MonoidalLeftAction C M]
    {F G H : LeftModuleEndofunctor C M} (τ : F ⟶ G) (σ : G ⟶ H) : (τ ≫ σ).1 = τ.1 ≫ σ.1 :=
  rfl

/-- Morphisms of `C*_M = Fun(M, M)_C` are equal when their underlying natural transformations
are.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
@[ext]
lemma RightModuleEndofunctor.hom_ext [MonoidalRightAction C M]
    {F G : RightModuleEndofunctor C M} {τ σ : F ⟶ G} (h : τ.1 = σ.1) : τ = σ :=
  Subtype.ext h

/-- The identity of `F` in `C*_M` is the identity transformation of `F`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
@[simp]
lemma RightModuleEndofunctor.id_val [MonoidalRightAction C M] (F : RightModuleEndofunctor C M) :
    (𝟙 F : F ⟶ F).1 = 𝟙 F.toFunctor :=
  rfl

/-- Composition in `C*_M` is vertical composition of natural transformations.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
@[simp]
lemma RightModuleEndofunctor.comp_val [MonoidalRightAction C M]
    {F G H : RightModuleEndofunctor C M} (τ : F ⟶ G) (σ : G ⟶ H) : (τ ≫ σ).1 = τ.1 ≫ σ.1 :=
  rfl

/-- An isomorphism in `Fun_C(M, M)` from a natural isomorphism of the underlying endofunctors
compatible with the lineators.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
@[simps]
def LeftModuleEndofunctor.isoMk [MonoidalLeftAction C M] {F G : LeftModuleEndofunctor C M}
    (e : F.toFunctor ≅ G.toFunctor)
    (h : ∀ (c : C) (m : M),
      c ⊴ₗ e.hom.app m ≫ μₗ G.toFunctor c m = μₗ F.toFunctor c m ≫ e.hom.app (c ⊙ₗ m)) :
    F ≅ G where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun c m => by
    rw [← cancel_epi (c ⊴ₗ e.hom.app m), ← MonoidalLeftAction.actionHomRight_comp_assoc,
      Iso.hom_inv_id_app, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
      reassoc_of% (h c m), Iso.hom_inv_id_app, Category.comp_id]⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

/-- An isomorphism in `C*_M` from a natural isomorphism of the underlying endofunctors compatible
with the lineators.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
@[simps]
def RightModuleEndofunctor.isoMk [MonoidalRightAction C M] {F G : RightModuleEndofunctor C M}
    (e : F.toFunctor ≅ G.toFunctor)
    (h : ∀ (m : M) (c : C),
      e.hom.app m ⊵ᵣ c ≫ μᵣ G.toFunctor m c = μᵣ F.toFunctor m c ≫ e.hom.app (m ⊙ᵣ c)) :
    F ≅ G where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun m c => by
    rw [← cancel_epi (e.hom.app m ⊵ᵣ c), ← MonoidalRightAction.comp_actionHomLeft_assoc,
      Iso.hom_inv_id_app, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
      reassoc_of% (h m c), Iso.hom_inv_id_app, Category.comp_id]⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

end HomAPI

/-- The forgetful functor `Fun_C(M, M) ⥤ (M ⥤ M)` to the underlying endofunctors.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
@[simps]
def LeftModuleEndofunctor.forget [MonoidalLeftAction C M] : LeftModuleEndofunctor C M ⥤ (M ⥤ M)
    where
  obj F := F.toFunctor
  map τ := τ.1

/-- The forgetful functor `Fun_C(M, M) ⥤ (M ⥤ M)` is faithful.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
instance LeftModuleEndofunctor.faithful_forget [MonoidalLeftAction C M] :
    (LeftModuleEndofunctor.forget C M).Faithful where
  map_injective h := Subtype.ext h

/-- The forgetful functor `C*_M ⥤ (M ⥤ M)` to the underlying endofunctors.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
@[simps]
def RightModuleEndofunctor.forget [MonoidalRightAction C M] :
    RightModuleEndofunctor C M ⥤ (M ⥤ M) where
  obj F := F.toFunctor
  map τ := τ.1

/-- The forgetful functor `C*_M ⥤ (M ⥤ M)` is faithful.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
instance RightModuleEndofunctor.faithful_forget [MonoidalRightAction C M] :
    (RightModuleEndofunctor.forget C M).Faithful where
  map_injective h := Subtype.ext h

section Monoidal

attribute [local instance] endofunctorMonoidalCategory

/-- The tensor product of `Fun_C(M, M)` is composition, in Mathlib's order
`F ⊗ G = F ⋙ G` (first `F`, then `G`), with the composite lineator; the unit is `𝟭 M`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
instance LeftModuleEndofunctor.monoidalCategoryStruct [MonoidalLeftAction C M] :
    MonoidalCategoryStruct (LeftModuleEndofunctor C M) where
  tensorObj F G := ⟨F.toFunctor ⋙ G.toFunctor⟩
  whiskerLeft F {G G'} τ := ⟨F.toFunctor ◁ τ.1, fun c m => by
    simp only [endofunctorMonoidalCategory_whiskerLeft_app, Functor.LeftLinear.comp_μₗ,
      Functor.comp_obj, reassoc_of% (τ.2 c (F.toFunctor.obj m)), Category.assoc,
      NatTrans.naturality]⟩
  whiskerRight {F F'} τ G := ⟨τ.1 ▷ G.toFunctor, fun c m => by
    simp only [endofunctorMonoidalCategory_whiskerRight_app, Functor.LeftLinear.comp_μₗ,
      Functor.comp_obj, μₗ_naturality_right_assoc, ← G.toFunctor.map_comp, τ.2]
    rw [G.toFunctor.map_comp, Category.assoc]⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨f.1 ⊗ₘ g.1, fun c m => by
    simp only [endofunctorMonoidalCategory_tensorMap_app, Functor.LeftLinear.comp_μₗ,
      Functor.comp_obj, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      μₗ_naturality_right_assoc, reassoc_of% (g.2 c (X₁.toFunctor.obj m)), ← Functor.map_comp,
      f.2, NatTrans.naturality_assoc]⟩
  tensorUnit := ⟨𝟭 M⟩
  associator F G H := LeftModuleEndofunctor.isoMk (α_ F.toFunctor G.toFunctor H.toFunctor)
    fun c m => by
      simp only [Functor.comp_obj, endofunctorMonoidalCategory_associator_hom_app,
        endofunctorMonoidalCategory_tensorObj_obj, MonoidalLeftAction.actionHomRight_id,
        Functor.LeftLinear.comp_μₗ,
        Functor.comp_map, Category.assoc, Category.id_comp, Functor.map_comp, Category.comp_id]
  leftUnitor F := LeftModuleEndofunctor.isoMk (λ_ F.toFunctor) fun c m => by
    simp only [Functor.comp_obj, Functor.id_obj, endofunctorMonoidalCategory_leftUnitor_hom_app,
      endofunctorMonoidalCategory_tensorObj_obj, endofunctorMonoidalCategory_tensorUnit_obj,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp, Functor.LeftLinear.comp_μₗ,
      Functor.LeftLinear.id_μₗ,
      Functor.map_id, Category.comp_id]
  rightUnitor F := LeftModuleEndofunctor.isoMk (ρ_ F.toFunctor) fun c m => by
    simp only [Functor.comp_obj, Functor.id_obj, endofunctorMonoidalCategory_rightUnitor_hom_app,
      endofunctorMonoidalCategory_tensorObj_obj, endofunctorMonoidalCategory_tensorUnit_obj,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp, Functor.LeftLinear.comp_μₗ,
      Functor.LeftLinear.id_μₗ,
      Functor.id_map, Category.comp_id]

/-- `Fun_C(M, M)` is a monoidal category under composition, induced from the composition
monoidal structure of `M ⥤ M`: each axiom is that of `M ⥤ M` on the underlying transformations.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
instance LeftModuleEndofunctor.monoidalCategory [MonoidalLeftAction C M] :
    MonoidalCategory (LeftModuleEndofunctor C M) where
  tensorHom_def f g := LeftModuleEndofunctor.hom_ext (tensorHom_def f.1 g.1)
  id_tensorHom_id F G := LeftModuleEndofunctor.hom_ext (id_tensorHom_id F.toFunctor G.toFunctor)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    LeftModuleEndofunctor.hom_ext (tensorHom_comp_tensorHom f₁.1 f₂.1 g₁.1 g₂.1)
  whiskerLeft_id F G := LeftModuleEndofunctor.hom_ext (whiskerLeft_id F.toFunctor G.toFunctor)
  id_whiskerRight F G := LeftModuleEndofunctor.hom_ext (id_whiskerRight F.toFunctor G.toFunctor)
  associator_naturality f₁ f₂ f₃ :=
    LeftModuleEndofunctor.hom_ext (associator_naturality f₁.1 f₂.1 f₃.1)
  leftUnitor_naturality f := LeftModuleEndofunctor.hom_ext (leftUnitor_naturality f.1)
  rightUnitor_naturality f := LeftModuleEndofunctor.hom_ext (rightUnitor_naturality f.1)
  pentagon F G H K :=
    LeftModuleEndofunctor.hom_ext (pentagon F.toFunctor G.toFunctor H.toFunctor K.toFunctor)
  triangle F G := LeftModuleEndofunctor.hom_ext (triangle F.toFunctor G.toFunctor)

/-- The tensor product of `C*_M = Fun(M, M)_C` is composition, in Mathlib's order
`F ⊗ G = F ⋙ G`, with the composite lineator; the unit is `𝟭 M`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
instance RightModuleEndofunctor.monoidalCategoryStruct [MonoidalRightAction C M] :
    MonoidalCategoryStruct (RightModuleEndofunctor C M) where
  tensorObj F G := ⟨F.toFunctor ⋙ G.toFunctor⟩
  whiskerLeft F {G G'} τ := ⟨F.toFunctor ◁ τ.1, fun m c => by
    simp only [endofunctorMonoidalCategory_whiskerLeft_app, Functor.RightLinear.comp_μᵣ,
      Functor.comp_obj, reassoc_of% (τ.2 (F.toFunctor.obj m) c), Category.assoc,
      NatTrans.naturality]⟩
  whiskerRight {F F'} τ G := ⟨τ.1 ▷ G.toFunctor, fun m c => by
    simp only [endofunctorMonoidalCategory_whiskerRight_app, Functor.RightLinear.comp_μᵣ,
      Functor.comp_obj, μᵣ_naturality_left_assoc, ← G.toFunctor.map_comp, τ.2]
    rw [G.toFunctor.map_comp, Category.assoc]⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨f.1 ⊗ₘ g.1, fun m c => by
    simp only [endofunctorMonoidalCategory_tensorMap_app, Functor.RightLinear.comp_μᵣ,
      Functor.comp_obj, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      μᵣ_naturality_left_assoc, reassoc_of% (g.2 (X₁.toFunctor.obj m) c), ← Functor.map_comp,
      f.2, NatTrans.naturality_assoc]⟩
  tensorUnit := ⟨𝟭 M⟩
  associator F G H := RightModuleEndofunctor.isoMk (α_ F.toFunctor G.toFunctor H.toFunctor)
    fun m c => by
      simp only [Functor.comp_obj, endofunctorMonoidalCategory_associator_hom_app,
        endofunctorMonoidalCategory_tensorObj_obj, MonoidalRightAction.id_actionHomLeft,
        Functor.RightLinear.comp_μᵣ,
        Functor.comp_map, Category.assoc, Category.id_comp, Functor.map_comp, Category.comp_id]
  leftUnitor F := RightModuleEndofunctor.isoMk (λ_ F.toFunctor) fun m c => by
    simp only [Functor.comp_obj, Functor.id_obj, endofunctorMonoidalCategory_leftUnitor_hom_app,
      endofunctorMonoidalCategory_tensorObj_obj, endofunctorMonoidalCategory_tensorUnit_obj,
      MonoidalRightAction.id_actionHomLeft, Category.id_comp, Functor.RightLinear.comp_μᵣ,
      Functor.RightLinear.id_μᵣ,
      Functor.map_id, Category.comp_id]
  rightUnitor F := RightModuleEndofunctor.isoMk (ρ_ F.toFunctor) fun m c => by
    simp only [Functor.comp_obj, Functor.id_obj, endofunctorMonoidalCategory_rightUnitor_hom_app,
      endofunctorMonoidalCategory_tensorObj_obj, endofunctorMonoidalCategory_tensorUnit_obj,
      MonoidalRightAction.id_actionHomLeft, Category.id_comp, Functor.RightLinear.comp_μᵣ,
      Functor.RightLinear.id_μᵣ,
      Functor.id_map, Category.comp_id]

/-- `C*_M = Fun(M, M)_C` is a monoidal category under composition, induced from the composition
monoidal structure of `M ⥤ M`: each axiom is that of `M ⥤ M` on the underlying transformations.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
instance RightModuleEndofunctor.monoidalCategory [MonoidalRightAction C M] :
    MonoidalCategory (RightModuleEndofunctor C M) where
  tensorHom_def f g := RightModuleEndofunctor.hom_ext (tensorHom_def f.1 g.1)
  id_tensorHom_id F G := RightModuleEndofunctor.hom_ext (id_tensorHom_id F.toFunctor G.toFunctor)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    RightModuleEndofunctor.hom_ext (tensorHom_comp_tensorHom f₁.1 f₂.1 g₁.1 g₂.1)
  whiskerLeft_id F G := RightModuleEndofunctor.hom_ext (whiskerLeft_id F.toFunctor G.toFunctor)
  id_whiskerRight F G := RightModuleEndofunctor.hom_ext (id_whiskerRight F.toFunctor G.toFunctor)
  associator_naturality f₁ f₂ f₃ :=
    RightModuleEndofunctor.hom_ext (associator_naturality f₁.1 f₂.1 f₃.1)
  leftUnitor_naturality f := RightModuleEndofunctor.hom_ext (leftUnitor_naturality f.1)
  rightUnitor_naturality f := RightModuleEndofunctor.hom_ext (rightUnitor_naturality f.1)
  pentagon F G H K :=
    RightModuleEndofunctor.hom_ext (pentagon F.toFunctor G.toFunctor H.toFunctor K.toFunctor)
  triangle F G := RightModuleEndofunctor.hom_ext (triangle F.toFunctor G.toFunctor)

end Monoidal

variable [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleAction C D M]

open BimoduleAction

attribute [local instance] endofunctorMonoidalCategory

/-- For a `(C, D)`-bimodule `M`, right multiplication `R(d) = (- ⊙ᵣ d)` is a left `C`-module
functor, with lineator the inverse middle associator.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
instance BimoduleAction.leftLinearActionRight (d : D) :
    (MonoidalRightAction.actionRight M d).LeftLinear C where
  μₗ c m := (middleAssoc c m d).inv
  δₗ c m := (middleAssoc c m d).hom
  μₗ_naturality_left {c c'} f m := by
    show f ⊵ₗ (m ⊙ᵣ d) ≫ (middleAssoc c' m d).inv = (middleAssoc c m d).inv ≫ (f ⊵ₗ m) ⊵ᵣ d
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (middleAssoc_naturality_left f m d).symm
  μₗ_naturality_right c {m m'} g := by
    show c ⊴ₗ (g ⊵ᵣ d) ≫ (middleAssoc c m' d).inv = (middleAssoc c m d).inv ≫ (c ⊴ₗ g) ⊵ᵣ d
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (middleAssoc_naturality_mid c g d).symm
  μₗ_associativity c c' m := by
    show (middleAssoc (c ⊗ c') m d).inv ≫ (αₗ c c' m).hom ⊵ᵣ d = (αₗ c c' (m ⊙ᵣ d)).hom ≫
      c ⊴ₗ (middleAssoc c' m d).inv ≫ (middleAssoc c (c' ⊙ₗ m) d).inv
    rw [Iso.inv_comp_eq, reassoc_of% (pentagon_left c c' m d)]
    simp only [← MonoidalLeftAction.actionHomRight_comp_assoc, Iso.hom_inv_id,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp, Category.comp_id]
  μₗ_unitality m := by
    show (λₗ[C] (m ⊙ᵣ d)).hom = (middleAssoc (𝟙_ C) m d).inv ≫ (λₗ[C] m).hom ⊵ᵣ d
    rw [← triangle_left, Iso.inv_hom_id_assoc]
  δₗ_naturality_left f m := middleAssoc_naturality_left f m d
  δₗ_naturality_right c _ _ g := middleAssoc_naturality_mid c g d
  δₗ_associativity c c' m := pentagon_left c c' m d
  δₗ_unitality_inv m := by
    show (λₗ[C] (m ⊙ᵣ d)).inv = (λₗ[C] m).inv ⊵ᵣ d ≫ (middleAssoc (𝟙_ C) m d).hom
    rw [← cancel_mono (λₗ[C] (m ⊙ᵣ d)).hom, Iso.inv_hom_id, Category.assoc, triangle_left,
      ← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
      MonoidalRightAction.id_actionHomLeft]
  μₗ_comp_δₗ c m := Iso.inv_hom_id _
  δₗ_comp_μₗ c m := Iso.hom_inv_id _

/-- For a `(C, D)`-bimodule `M`, left multiplication `L(c) = (c ⊙ₗ -)` is a right `D`-module
functor, with lineator the middle associator.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
instance BimoduleAction.rightLinearActionLeft (c : C) :
    (MonoidalLeftAction.actionLeft M c).RightLinear D where
  μᵣ m d := (middleAssoc c m d).hom
  δᵣ m d := (middleAssoc c m d).inv
  μᵣ_naturality_right m _ _ h := middleAssoc_naturality_right c m h
  μᵣ_naturality_left g d := middleAssoc_naturality_mid c g d
  μᵣ_associativity m d d' := pentagon_right c m d d'
  μᵣ_unitality m := (triangle_right c m).symm
  δᵣ_naturality_right m {d d'} h := by
    show c ⊴ₗ (m ⊴ᵣ h) ≫ (middleAssoc c m d').inv = (middleAssoc c m d).inv ≫ (c ⊙ₗ m) ⊴ᵣ h
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (middleAssoc_naturality_right c m h).symm
  δᵣ_naturality_left {m m'} g d := by
    show c ⊴ₗ (g ⊵ᵣ d) ≫ (middleAssoc c m' d).inv = (middleAssoc c m d).inv ≫ (c ⊴ₗ g) ⊵ᵣ d
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (middleAssoc_naturality_mid c g d).symm
  δᵣ_associativity m d d' := by
    show (middleAssoc c m (d ⊗ d')).inv ≫ (αᵣ (c ⊙ₗ m) d d').hom = c ⊴ₗ (αᵣ m d d').hom ≫
      (middleAssoc c (m ⊙ᵣ d) d').inv ≫ (middleAssoc c m d).inv ⊵ᵣ d'
    rw [Iso.inv_comp_eq, reassoc_of% (pentagon_right c m d d')]
    simp only [Iso.hom_inv_id_assoc, MonoidalRightAction.hom_inv_actionHomLeft, Category.comp_id]
  δᵣ_unitality_inv m := by
    show (ρᵣ[D] (c ⊙ₗ m)).inv = c ⊴ₗ (ρᵣ[D] m).inv ≫ (middleAssoc c m (𝟙_ D)).inv
    rw [← cancel_epi (ρᵣ[D] (c ⊙ₗ m)).hom, Iso.hom_inv_id, ← triangle_right]
    simp only [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc, Iso.hom_inv_id,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp]
  μᵣ_comp_δᵣ m d := Iso.hom_inv_id _
  δᵣ_comp_μᵣ m d := Iso.inv_hom_id _

/-- The functor `R : D ⥤ Fun_C(M, M)`, `d ↦ (- ⊙ᵣ d)` (eq. (20)). With Mathlib's composition
order `F ⊗ G = F ⋙ G` it is monoidal out of `D` (`BimoduleAction.rightMulMonoidal`); the source's
`D^rev` is for the order `F ⊗ G = F ∘ G`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
def BimoduleAction.rightMul : D ⥤ LeftModuleEndofunctor C M where
  obj d := ⟨MonoidalRightAction.actionRight M d⟩
  map {d d'} h := ⟨(MonoidalRightAction.curriedAction D M).map h, fun c m => by
    show c ⊴ₗ (m ⊴ᵣ h) ≫ (middleAssoc c m d').inv = (middleAssoc c m d).inv ≫ (c ⊙ₗ m) ⊴ᵣ h
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (middleAssoc_naturality_right c m h).symm⟩
  map_id d := Subtype.ext ((MonoidalRightAction.curriedAction D M).map_id d)
  map_comp h h' := Subtype.ext ((MonoidalRightAction.curriedAction D M).map_comp h h')

/-- The functor `L : C ⥤ Fun(M, M)_D`, `c ↦ (c ⊙ₗ -)` (eq. (21)), as a plain functor. With
Mathlib's composition order `F ⊗ G = F ⋙ G` it is monoidal out of `Cᴹᵒᵖ`
(`BimoduleAction.leftMulMop`); the source's `C` is for the order `F ⊗ G = F ∘ G`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
def BimoduleAction.leftMul : C ⥤ RightModuleEndofunctor D M where
  obj c := ⟨MonoidalLeftAction.actionLeft M c⟩
  map {c c'} f := ⟨(MonoidalLeftAction.curriedAction C M).map f, fun m d => by
    show (f ⊵ₗ m) ⊵ᵣ d ≫ (middleAssoc c' m d).hom = (middleAssoc c m d).hom ≫ f ⊵ₗ (m ⊙ᵣ d)
    exact middleAssoc_naturality_left f m d⟩
  map_id c := Subtype.ext ((MonoidalLeftAction.curriedAction C M).map_id c)
  map_comp f f' := Subtype.ext ((MonoidalLeftAction.curriedAction C M).map_comp f f')

/-- `L` as a functor out of `Cᴹᵒᵖ`: `mop c ↦ (c ⊙ₗ -)`. This is the tensor functor of eq. (21)
in Mathlib's composition order: `L(mop c) ⊗ L(mop c') = (c ⊙ₗ -) ⋙ (c' ⊙ₗ -) ≅ (c' ⊗ c) ⊙ₗ -`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
def BimoduleAction.leftMulMop : Cᴹᵒᵖ ⥤ RightModuleEndofunctor D M :=
  unmopFunctor C ⋙ BimoduleAction.leftMul C D M

/-- The tensor-functor structure of `R : D ⥤ Fun_C(M, M)`, lifted from Mathlib's
monoidal structure of `curriedAction D M : D ⥤ (M ⥤ M)`:
`μ_{d,d'} : (- ⊙ᵣ d) ⊙ᵣ d' ≅ - ⊙ᵣ (d ⊗ d')` is the
inverse right associator and `ε : 𝟭 ≅ (- ⊙ᵣ 𝟙)` the inverse right unitor; that they are module
transformations is the right pentagon and triangle of the bimodule.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
instance BimoduleAction.rightMulMonoidal : (BimoduleAction.rightMul C D M).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := LeftModuleEndofunctor.isoMk
        (Functor.Monoidal.εIso (MonoidalRightAction.curriedAction D M)) fun c m => by
          show c ⊴ₗ (ρᵣ m).inv ≫ (middleAssoc c m (𝟙_ D)).inv = 𝟙 _ ≫ (ρᵣ (c ⊙ₗ m)).inv
          rw [Category.id_comp, Iso.comp_inv_eq, ← cancel_mono (c ⊴ₗ (ρᵣ m).hom)]
          simp only [MonoidalLeftAction.actionHomRight_inv_hom, Category.assoc, triangle_right,
            Iso.inv_hom_id]
      μIso d d' := LeftModuleEndofunctor.isoMk
        (Functor.Monoidal.μIso (MonoidalRightAction.curriedAction D M) d d') fun c m => by
          show c ⊴ₗ (αᵣ m d d').inv ≫ (middleAssoc c m (d ⊗ d')).inv =
            ((middleAssoc c (m ⊙ᵣ d) d').inv ≫ (middleAssoc c m d).inv ⊵ᵣ d') ≫
              (αᵣ (c ⊙ₗ m) d d').inv
          rw [Iso.comp_inv_eq, ← cancel_mono (c ⊴ₗ (αᵣ m d d').hom)]
          simp only [MonoidalLeftAction.actionHomRight_inv_hom, Category.assoc, pentagon_right,
            Iso.inv_hom_id_assoc, MonoidalRightAction.inv_hom_actionHomLeft_assoc, Iso.inv_hom_id]
      μIso_hom_natural_left f d' := LeftModuleEndofunctor.hom_ext
        (Functor.LaxMonoidal.μ_natural_left (MonoidalRightAction.curriedAction D M) f d')
      μIso_hom_natural_right d f := LeftModuleEndofunctor.hom_ext
        (Functor.LaxMonoidal.μ_natural_right (MonoidalRightAction.curriedAction D M) d f)
      associativity d d' d'' := LeftModuleEndofunctor.hom_ext
        (Functor.LaxMonoidal.associativity (MonoidalRightAction.curriedAction D M) d d' d'')
      left_unitality d := LeftModuleEndofunctor.hom_ext
        (Functor.LaxMonoidal.left_unitality (MonoidalRightAction.curriedAction D M) d)
      right_unitality d := LeftModuleEndofunctor.hom_ext
        (Functor.LaxMonoidal.right_unitality (MonoidalRightAction.curriedAction D M) d) }

/-- The tensor-functor structure of `L : Cᴹᵒᵖ ⥤ Fun(M, M)_D`, lifted from Mathlib's
monoidal structure of `curriedActionMop C M : C ⥤ (M ⥤ M)ᴹᵒᵖ`:
`μ : (c ⊙ₗ -) ⋙ (c' ⊙ₗ -) ≅ (c' ⊗ c) ⊙ₗ -`
is the inverse left associator and `ε : 𝟭 ≅ 𝟙 ⊙ₗ -` the inverse left unitor; that they are module
transformations is the left pentagon and triangle of the bimodule.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
instance BimoduleAction.leftMulMopMonoidal : (BimoduleAction.leftMulMop C D M).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := RightModuleEndofunctor.isoMk
        (Functor.Monoidal.εIso (MonoidalLeftAction.curriedActionMop C M)).unmop fun m d => by
          show (λₗ[C] m).inv ⊵ᵣ d ≫ (middleAssoc (𝟙_ C) m d).hom = 𝟙 _ ≫ (λₗ[C] (m ⊙ᵣ d)).inv
          rw [Category.id_comp, ← cancel_mono (λₗ[C] (m ⊙ᵣ d)).hom]
          simp only [Category.assoc, triangle_left, MonoidalRightAction.inv_hom_actionHomLeft,
            Iso.inv_hom_id]
      μIso c c' := RightModuleEndofunctor.isoMk
        (Functor.Monoidal.μIso (MonoidalLeftAction.curriedActionMop C M) c'.unmop c.unmop).unmop
          fun m d => by
          show (αₗ c'.unmop c.unmop m).inv ⊵ᵣ d ≫ (middleAssoc (c'.unmop ⊗ c.unmop) m d).hom =
            ((middleAssoc c'.unmop (c.unmop ⊙ₗ m) d).hom ≫
              c'.unmop ⊴ₗ (middleAssoc c.unmop m d).hom) ≫ (αₗ c'.unmop c.unmop (m ⊙ᵣ d)).inv
          rw [← cancel_mono (αₗ c'.unmop c.unmop (m ⊙ᵣ d)).hom]
          simp only [Category.assoc, pentagon_left, MonoidalRightAction.inv_hom_actionHomLeft_assoc,
            Iso.inv_hom_id, Category.comp_id]
      μIso_hom_natural_left f c := RightModuleEndofunctor.hom_ext (congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.μ_natural_right (MonoidalLeftAction.curriedActionMop C M) c.unmop
          f.unmop))
      μIso_hom_natural_right c f := RightModuleEndofunctor.hom_ext (congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.μ_natural_left (MonoidalLeftAction.curriedActionMop C M) f.unmop
          c.unmop))
      associativity c c' c'' := RightModuleEndofunctor.hom_ext (congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.associativity_inv (MonoidalLeftAction.curriedActionMop C M)
          c''.unmop c'.unmop c.unmop))
      left_unitality c := RightModuleEndofunctor.hom_ext (congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.right_unitality (MonoidalLeftAction.curriedActionMop C M) c.unmop))
      right_unitality c := RightModuleEndofunctor.hom_ext (congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.left_unitality (MonoidalLeftAction.curriedActionMop C M) c.unmop)) }

end MonoidalCategory

end CategoryTheory
