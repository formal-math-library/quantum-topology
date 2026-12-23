import Canon.CategoryTheory.Monoidal.Module.Twisted
import Mathlib.CategoryTheory.Monoidal.Rigid.Functor

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory.MonoidalCategory

open MonoidalLeftAction MonoidalRightAction BimoduleAction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₃} [Category.{v₃} D]
  [MonoidalCategory D] (F : C ⥤ Cᵒᵖᴹᵒᵖ) (G : D ⥤ Dᵒᵖᴹᵒᵖ) (M : Type u₂) [Category.{v₂} M]

/-- The opposite `Mᵒᵖ` of a `C`-`D`-bimodule `M`, made into a `D`-`C`-bimodule through monoidal
functors `F : C ⥤ Cᵒᵖᴹᵒᵖ` and `G : D ⥤ Dᵒᵖᴹᵒᵖ`:
`d ⊙ₗ op m ⊙ᵣ c = op (F c ⊙ₗ m ⊙ᵣ G d)`.
That is, it is `M^{op(F)}` of `OppositeTwist` together with the mirror left action.
Douglas–Schommer-Pries–Snyder build the left and right duals of a bimodule category in this way.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.4.2, Definition 2.4.4.
Catalogue: qt-def-left-dual-of-a-bimodule-category, qt-def-right-dual-of-a-bimodule-category. -/
def BimoduleOppositeTwist (F : C ⥤ Cᵒᵖᴹᵒᵖ) (_G : D ⥤ Dᵒᵖᴹᵒᵖ) (M : Type u₂) : Type u₂ :=
  OppositeTwist F M

/-- The category `BimoduleOppositeTwist F G M` is `Mᵒᵖ`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.4.2, Definition 2.4.4.
Catalogue: qt-def-left-dual-of-a-bimodule-category, qt-def-right-dual-of-a-bimodule-category. -/
instance : Category.{v₂} (BimoduleOppositeTwist F G M) := inferInstanceAs (Category Mᵒᵖ)

/-- The preadditive structure is Mathlib's on `Mᵒᵖ`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.4.2, Definition 2.4.4.
Catalogue: qt-def-left-dual-of-a-bimodule-category, qt-def-right-dual-of-a-bimodule-category. -/
instance [Preadditive M] : Preadditive (BimoduleOppositeTwist F G M) :=
  inferInstanceAs (Preadditive (OppositeTwist F M))

/-- The underlying linear category is `Mᵒᵖ`, with `r • f.op = (r • f).op`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.4.2, Definition 2.4.4.
Catalogue: qt-def-left-dual-of-a-bimodule-category, qt-def-right-dual-of-a-bimodule-category. -/
instance {k : Type*} [Semiring k] [Preadditive M] [Linear k M] :
    Linear k (BimoduleOppositeTwist F G M) :=
  inferInstanceAs (Linear k (OppositeTwist F M))

/-- The abelian structure is Mathlib's on `Mᵒᵖ`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.4.2, Definition 2.4.4.
Catalogue: qt-def-left-dual-of-a-bimodule-category, qt-def-right-dual-of-a-bimodule-category. -/
instance [Abelian M] : Abelian (BimoduleOppositeTwist F G M) :=
  inferInstanceAs (Abelian (OppositeTwist F M))

/-- The right `C`-action `op m ⊙ᵣ c = op (unop (unmop (F c)) ⊙ₗ m)`, that of `OppositeTwist F M`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.4.2, Definition 2.4.4.
Catalogue: qt-def-left-dual-of-a-bimodule-category, qt-def-right-dual-of-a-bimodule-category. -/
instance [MonoidalLeftAction C M] [F.Monoidal] :
    MonoidalRightAction C (BimoduleOppositeTwist F G M) :=
  inferInstanceAs (MonoidalRightAction C (OppositeTwist F M))

/-- The left `D`-action `d ⊙ₗ op m = op (m ⊙ᵣ unop (unmop (G d)))`: `Mᵒᵖ` as a right `Dᵒᵖ`-module,
flipped to a left `Dᵒᵖᴹᵒᵖ`-module and pulled back along `G`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.4.2, Definition 2.4.4.
Catalogue: qt-def-left-dual-of-a-bimodule-category, qt-def-right-dual-of-a-bimodule-category. -/
instance [MonoidalRightAction D M] [G.Monoidal] :
    MonoidalLeftAction D (BimoduleOppositeTwist F G M) :=
  letI := MonoidalRightAction.oppositeRightAction (C := D) (D := M)
  letI := MonoidalLeftAction.monoidalOppositeLeftAction (C := Dᵒᵖ) (D := Mᵒᵖ)
  actionOfMonoidalFunctorToEndofunctorMop (D := Mᵒᵖ) (G ⋙ curriedActionMop Dᵒᵖᴹᵒᵖ Mᵒᵖ)

variable [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleAction C D M] [F.Monoidal]
  [G.Monoidal]

/-- The `D`-`C`-bimodule structure: the middle associator `(d ⊙ₗ op m) ⊙ᵣ c ≅ d ⊙ₗ (op m ⊙ᵣ c)` is
the opposite of `M`'s at `(F c, m, G d)`; each pentagon (triangle) of `Mᵒᵖ` is the opposite of the
other pentagon (triangle) of `M`, composed with the comultiplication (counit) of `F` or `G`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.4.2, Definition 2.4.4.
Catalogue: qt-def-left-dual-of-a-bimodule-category, qt-def-right-dual-of-a-bimodule-category. -/
instance : BimoduleAction D C (BimoduleOppositeTwist F G M) where
  middleAssoc d (m : Mᵒᵖ) c := (middleAssoc (F.obj c).unmop.unop m.unop (G.obj d).unmop.unop).op
  middleAssoc_naturality_left f (m : Mᵒᵖ) c :=
    Quiver.Hom.unop_inj (middleAssoc_naturality_right _ m.unop (G.map f).unmop.unop).symm
  middleAssoc_naturality_mid d (m m' : Mᵒᵖ) (g : m ⟶ m') c :=
    Quiver.Hom.unop_inj (middleAssoc_naturality_mid (M := M) _ g.unop _).symm
  middleAssoc_naturality_right d (m : Mᵒᵖ) _ _ h :=
    Quiver.Hom.unop_inj (middleAssoc_naturality_left (F.map h).unmop.unop m.unop _).symm
  pentagon_left a a' (m : Mᵒᵖ) b := by
    have key : ∀ (x : C) (n : M) {y y' z : D} (e : y' ⊗ y ⟶ z),
        ((αᵣ (x ⊙ₗ n) y' y).inv ≫ (x ⊙ₗ n) ⊴ᵣ e) ≫ (middleAssoc x n z).hom =
          ((middleAssoc x n y').hom ⊵ᵣ y ≫ (middleAssoc x (n ⊙ᵣ y') y).hom) ≫
            x ⊴ₗ ((αᵣ n y' y).inv ≫ n ⊴ᵣ e) := by
      intro x n y y' z e
      simp only [Category.assoc]
      rw [middleAssoc_naturality_right, MonoidalLeftAction.actionHomRight_comp]
      simp only [← Category.assoc]
      congr 1
      rw [Iso.inv_comp_eq, ← cancel_mono (x ⊴ₗ (αᵣ n y' y).hom), pentagon_right]
      simp only [Category.assoc, MonoidalLeftAction.actionHomRight_inv_hom, Category.comp_id]
    exact Quiver.Hom.unop_inj
      (key (F.obj b).unmop.unop m.unop (Functor.OplaxMonoidal.δ G a a').unmop.unop)
  pentagon_right a (m : Mᵒᵖ) b b' := by
    have key : ∀ (y : D) (n : M) {x x' z : C} (e : x' ⊗ x ⟶ z),
        ((αₗ x' x n).inv ≫ e ⊵ₗ n) ⊵ᵣ y ≫ (middleAssoc z n y).hom =
          ((middleAssoc x' (x ⊙ₗ n) y).hom ≫ x' ⊴ₗ (middleAssoc x n y).hom) ≫
            (αₗ x' x (n ⊙ᵣ y)).inv ≫ e ⊵ₗ (n ⊙ᵣ y) := by
      intro y n x x' z e
      simp only [Category.assoc]
      rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, middleAssoc_naturality_left]
      simp only [← Category.assoc]
      congr 1
      rw [Iso.eq_comp_inv, Category.assoc, pentagon_left,
        MonoidalRightAction.inv_hom_actionHomLeft_assoc]
    exact Quiver.Hom.unop_inj
      (key (G.obj a).unmop.unop m.unop (Functor.OplaxMonoidal.δ F b b').unmop.unop)
  triangle_left (m : Mᵒᵖ) b := by
    have key : ∀ (x : C) (n : M) {w : D} (e : 𝟙_ D ⟶ w),
        ((ρᵣ (x ⊙ₗ n)).inv ≫ (x ⊙ₗ n) ⊴ᵣ e) ≫ (middleAssoc x n w).hom =
          x ⊴ₗ ((ρᵣ n).inv ≫ n ⊴ᵣ e) := by
      intro x n w e
      rw [Category.assoc, middleAssoc_naturality_right, MonoidalLeftAction.actionHomRight_comp]
      simp only [← Category.assoc]
      congr 1
      rw [Iso.inv_comp_eq, ← triangle_right, Category.assoc,
        ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
        MonoidalLeftAction.actionHomRight_id, Category.comp_id]
    exact Quiver.Hom.unop_inj
      (key (F.obj b).unmop.unop m.unop (Functor.OplaxMonoidal.η G).unmop.unop)
  triangle_right a (m : Mᵒᵖ) := by
    have key : ∀ (y : D) (n : M) {w : C} (e : 𝟙_ C ⟶ w),
        ((λₗ n).inv ≫ e ⊵ₗ n) ⊵ᵣ y ≫ (middleAssoc w n y).hom =
          (λₗ (n ⊙ᵣ y)).inv ≫ e ⊵ₗ (n ⊙ᵣ y) := by
      intro y n w e
      rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, middleAssoc_naturality_left,
        ← Category.assoc]
      congr 1
      rw [← cancel_mono (λₗ (n ⊙ᵣ y)).hom, Category.assoc, triangle_left,
        ← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
        MonoidalRightAction.id_actionHomLeft, Iso.inv_hom_id]
    exact Quiver.Hom.unop_inj
      (key (G.obj a).unmop.unop m.unop (Functor.OplaxMonoidal.η F).unmop.unop)

variable (C D) in
/-- The *left dual* `*M` of a `C`-`D`-bimodule category `M`: the `D`-`C`-bimodule category with
underlying category `Mᵒᵖ` (`op m` is DSPS's `*m`) and actions `d ⊙ₗ op m ⊙ᵣ c = op (cᘁ ⊙ₗ m ⊙ᵣ dᘁ)`,
DSPS's `d · *m · c := *(c* ⊗ m ⊗ d*)`, through the right dual functors. The monoidal structures on
the right dual functors are pinned to the canonical `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` by `_hC`, `_hD`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.4.2, Definition 2.4.4.
Catalogue: qt-def-left-dual-of-a-bimodule-category. -/
abbrev LeftDualBimodule [RightRigidCategory C] [RightRigidCategory D]
    [(rightDualFunctor C).Monoidal] [(rightDualFunctor D).Monoidal]
    (_hC : ∀ X Y : C,
      Functor.LaxMonoidal.μ (rightDualFunctor C) X Y = (rightDualTensorIso X Y).hom.op.mop)
    (_hD : ∀ X Y : D,
      Functor.LaxMonoidal.μ (rightDualFunctor D) X Y = (rightDualTensorIso X Y).hom.op.mop) :
    Type u₂ :=
  BimoduleOppositeTwist (rightDualFunctor C) (rightDualFunctor D) M

variable (C D) in
/-- The *right dual* `M*` of a `C`-`D`-bimodule category `M`: the `D`-`C`-bimodule category with
underlying category `Mᵒᵖ` (`op m` is DSPS's `m*`) and actions `d ⊙ₗ op m ⊙ᵣ c = op (ᘁc ⊙ₗ m ⊙ᵣ ᘁd)`,
DSPS's `d · m* · c := (*c ⊗ m ⊗ *d)*`, through the left dual functors. The monoidal structures on
the left dual functors are pinned to the canonical `ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX` by `_hC`, `_hD`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.4.2, Definition 2.4.4.
Catalogue: qt-def-right-dual-of-a-bimodule-category. -/
abbrev RightDualBimodule [LeftRigidCategory C] [LeftRigidCategory D]
    [(leftDualFunctor C).Monoidal] [(leftDualFunctor D).Monoidal]
    (_hC : ∀ X Y : C,
      Functor.LaxMonoidal.μ (leftDualFunctor C) X Y = (leftDualTensorIso X Y).hom.op.mop)
    (_hD : ∀ X Y : D,
      Functor.LaxMonoidal.μ (leftDualFunctor D) X Y = (leftDualTensorIso X Y).hom.op.mop) :
    Type u₂ :=
  BimoduleOppositeTwist (leftDualFunctor C) (leftDualFunctor D) M

end CategoryTheory.MonoidalCategory
