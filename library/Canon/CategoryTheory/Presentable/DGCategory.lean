import Canon.AlgebraicTopology.Quasicategory.Calculus.Excisive
import Canon.AlgebraicTopology.Quasicategory.Operad.Commutativity
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.CategoryTheory.Presentable.DGCategory.Linearity

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

def IsStable (X : SSet.{u}) : Prop :=
  X.Quasicategory ∧ (∃ z, IsHomInitial X z ∧ IsHomTerminal X z) ∧ HasFiniteColimits X ∧
    HasFiniteColimits X.op ∧ ∀ q : cube 2 ⟶ X, IsCartesianCube q ↔ IsStronglyCocartesianCube q

/-- The lowest terms of a monoidal structure on `C`: a product, a unit, and componentwise invertible
associativity and unit homotopies which obey Mac Lane's pentagon and triangle rules in the homotopy
category of `C`. Higher coherence is not part of the data, so this is less than a monoidal
infinity-category, for which see `InfinityCat.IsDeltaMonoidal`. -/
structure MonoidalData (C : SSet.{u}) where
  tensor : C ⊗ C ⟶ C
  unit : C _⦋0⦌
  associator : Homotopy ((α_ C C C).inv ≫ tensor ▷ C ≫ tensor) (C ◁ tensor ≫ tensor)
  leftUnitor : Homotopy (lift (const unit) (𝟙 C) ≫ tensor) (𝟙 C)
  rightUnitor : Homotopy (lift (𝟙 C) (const unit) ≫ tensor) (𝟙 C)
  invertible : associator.ComponentwiseInvertible ∧ leftUnitor.ComponentwiseInvertible ∧
    rightUnitor.ComponentwiseInvertible
  coherent : AdditionalLemmas.IsCoherent associator rightUnitor associator leftUnitor := by
    first | infer_instance | exact AdditionalLemmas.isCoherent_of_const rfl rfl rfl rfl

instance {C : SSet.{u}} (μ : MonoidalData C) :
    AdditionalLemmas.IsCoherent μ.associator μ.rightUnitor μ.associator μ.leftUnitor :=
  μ.coherent

/-- The lowest terms of a left action of `C` on `M`: an action map with componentwise invertible
associativity and unit homotopies which obey Mac Lane's pentagon and triangle rules for an action,
in the homotopy category of `M`. Higher coherence is not part of the data, so this is less than an
infinity-category left tensored over a monoidal one, for which see `InfinityCat.IsLeftTensored`. -/
structure MonoidalData.LeftAction {C : SSet.{u}} (μ : MonoidalData C) (M : SSet.{u}) where
  act : C ⊗ M ⟶ M
  associator : Homotopy ((α_ C C M).inv ≫ μ.tensor ▷ M ≫ act) (C ◁ act ≫ act)
  unitor : Homotopy (lift (const μ.unit) (𝟙 M) ≫ act) (𝟙 M)
  invertible : associator.ComponentwiseInvertible ∧ unitor.ComponentwiseInvertible
  [coherent : AdditionalLemmas.IsCoherent μ.associator μ.rightUnitor associator unitor]

def IsLeftAdjointMap {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  ∃ (hX : X.Quasicategory) (hY : Y.Quasicategory),
    Bicategory.IsLeftAdjoint (ObjectProperty.homMk F : (⟨X, hX⟩ : QCat) ⟶ ⟨Y, hY⟩)

def IsRightAdjointMap {X Y : SSet.{u}} (G : X ⟶ Y) : Prop :=
  ∃ (hX : X.Quasicategory) (hY : Y.Quasicategory),
    Bicategory.IsRightAdjoint (ObjectProperty.homMk G : (⟨X, hX⟩ : QCat) ⟶ ⟨Y, hY⟩)

/-- The pairs of a map `F : M ⟶ M'` and a comparison of `F (w · m)` with `w · F m`, where the maps
`a` and `a'` stand for the products `w · m` in `M` and in `M'`. Nothing is asked of the comparison.
The morphisms are the natural transformations that respect the comparisons. -/
noncomputable def functorComparisons {W M M' : SSet.{u}} (a : W ⊗ M ⟶ M) (a' : W ⊗ M' ⟶ M') :
    SSet.{u} :=
  pullback (yonedaBifibration ((ihom (W ⊗ M)).obj M')) (lift ((pre a).app M')
    (curry (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ (ihom.ev M).app M') ≫
      a')))

namespace functorComparisons

variable {W M M' : SSet.{u}} {a : W ⊗ M ⟶ M} {a' : W ⊗ M' ⟶ M'}

/-- The map `F` of a pair. -/
noncomputable def functor (x : (functorComparisons a a') _⦋0⦌) : M ⟶ M' :=
  homOfVertex ((pullback.snd _ _ : functorComparisons a a' ⟶ _).app _ x)

section Plumbing

theorem curry_fst_comp_ev {X : SSet.{u}} (φ : Δ[1] ⟶ X) (i : Fin 2) :
    curry (fst Δ[1] Δ[0] ≫ φ) ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app _ = (const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ φ := by
  rw [← Category.assoc, comp_lift, comp_const, Category.comp_id]
  have : lift (const (stdSimplex.obj₀Equiv.symm i)) (curry (fst Δ[1] Δ[0] ≫ φ)) =
      lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (Δ[1] ◁ curry (fst Δ[1] Δ[0] ≫ φ)) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Nat.reduceAdd, stdSimplex.obj₀Equiv_symm_apply, lift_fst, lift_snd,
        lift_whiskerLeft, Category.id_comp]
  rw [this, Category.assoc, ← uncurry_eq, uncurry_curry, lift_fst_assoc]

theorem whiskerLeft_const_eq {X : SSet.{u}} (i : Fin 2) :
    X ◁ (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      fst X Δ[0] ≫ lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm i)) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [Nat.reduceAdd, stdSimplex.obj₀Equiv_symm_apply, whiskerLeft_fst, whiskerLeft_snd,
      comp_lift, Category.comp_id, comp_const, lift_fst, lift_snd]

theorem mk_condition (F : M ⟶ M') (H : Homotopy (a ≫ F) ((W ◁ F) ≫ a')) :
    curry (fst Δ[1] Δ[0] ≫ curry H.h) ≫ yonedaBifibration ((ihom (W ⊗ M)).obj M') =
      curry (fst M Δ[0] ≫ F) ≫ lift ((pre a).app M') (curry (lift (fst _ _ ≫ fst _ _)
        (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ (ihom.ev M).app M') ≫ a')) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [yonedaBifibration, Category.assoc, lift_fst, curry_fst_comp_ev, ← curry_natural_left,
      whiskerLeft_const_eq, Category.assoc, Category.assoc, lift_fst, curry_pre_app]
    change curry (fst _ _ ≫ ι₀ ≫ H.h) = _
    rw [H.h₀]
    congr 1
  · rw [yonedaBifibration, Category.assoc, lift_snd, curry_fst_comp_ev, ← curry_natural_left,
      whiskerLeft_const_eq, Category.assoc, Category.assoc, lift_snd, ← curry_natural_left]
    change curry (fst _ _ ≫ ι₁ ≫ H.h) = _
    rw [H.h₁]
    congr 1

theorem curry_fst_homOfVertex {K Y : SSet.{u}} (s : Δ[0] ⟶ (ihom K).obj Y) :
    curry (fst K Δ[0] ≫ homOfVertex (yonedaEquiv s)) = s := by
  rw [homOfVertex, Equiv.symm_apply_apply, ← Category.assoc, comp_lift, Category.comp_id,
    show fst K Δ[0] ≫ stdSimplex.isTerminalObj₀.from K = snd K Δ[0] from
      stdSimplex.isTerminalObj₀.hom_ext _ _, lift_fst_snd, Category.id_comp, curry_uncurry]

theorem const_comp_homOfVertex_pullback_fst {X Y : SSet.{u}} (q : Y ⟶ X ⊗ X)
    (g : Δ[0] ⟶ pullback (yonedaBifibration X) q) :
    (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫
        homOfVertex (yonedaEquiv (g ≫ pullback.fst _ _)) = g ≫ pullback.snd _ _ ≫ q ≫ fst X X ∧
      (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫
        homOfVertex (yonedaEquiv (g ≫ pullback.fst _ _)) = g ≫ pullback.snd _ _ ≫ q ≫ snd X X := by
  have e₀ : yonedaBifibration X ≫ fst X X =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X := by
    rw [yonedaBifibration, lift_fst]
  have e₁ : yonedaBifibration X ≫ snd X X =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X := by
    rw [yonedaBifibration, lift_snd]
  constructor
  · rw [← pullback.condition_assoc, e₀, ← curry_fst_comp_ev, curry_fst_homOfVertex,
      Category.assoc]
  · rw [← pullback.condition_assoc, e₁, ← curry_fst_comp_ev, curry_fst_homOfVertex,
      Category.assoc]

theorem const_comp_homOfVertex_comparison (x : (functorComparisons a a') _⦋0⦌) :
    (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫
        homOfVertex ((pullback.fst _ _ : functorComparisons a a' ⟶ _).app _ x) =
        curry (fst (W ⊗ M) Δ[0] ≫ a ≫ functor x) ∧
      (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫
        homOfVertex ((pullback.fst _ _ : functorComparisons a a' ⟶ _).app _ x) =
        curry (fst (W ⊗ M) Δ[0] ≫ (W ◁ functor x) ≫ a') := by
  unfold functor functorComparisons at *
  obtain ⟨g, rfl⟩ := yonedaEquiv.surjective x
  obtain ⟨h₀, h₁⟩ := const_comp_homOfVertex_pullback_fst _ g
  rw [lift_fst, ← Category.assoc, ← curry_fst_homOfVertex (g ≫ pullback.snd _ _), curry_pre_app,
    whiskerRight_fst_assoc] at h₀
  rw [lift_snd, ← Category.assoc, ← curry_fst_homOfVertex (g ≫ pullback.snd _ _),
    ← curry_natural_left] at h₁
  exact ⟨h₀, h₁.trans (by congr 1)⟩

end Plumbing

/-- The comparison of `F (w · m)` with `w · F m` of a pair. -/
noncomputable def comparison (x : (functorComparisons a a') _⦋0⦌) :
    Edge (SimplicialCategory.homEquiv' (W ⊗ M) M' (a ≫ functor x))
      (SimplicialCategory.homEquiv' (W ⊗ M) M' ((W ◁ functor x) ≫ a')) :=
  (Edge.mk' (yonedaEquiv (homOfVertex ((pullback.fst _ _ : functorComparisons a a' ⟶ _).app _
    x)))).ofEq
    ((stdSimplex.yonedaEquiv_δ_comp _ 1).symm.trans (by
      rw [stdSimplex.δ_one_eq_const, (const_comp_homOfVertex_comparison x).1]; rfl))
    ((stdSimplex.yonedaEquiv_δ_comp _ 0).symm.trans (by
      rw [stdSimplex.δ_zero_eq_const, (const_comp_homOfVertex_comparison x).2]; rfl))

/-- The pair of a map and a comparison. -/
noncomputable def mk (F : M ⟶ M') (H : Homotopy (a ≫ F) ((W ◁ F) ≫ a')) :
    (functorComparisons a a') _⦋0⦌ :=
  yonedaEquiv (pullback.lift _ _ (mk_condition F H))

end functorComparisons

/-- An action with the action map `a`. For `a = A.act` it is `A`, found by itself. -/
class MonoidalData.ActionMap {C M : SSet.{u}} (μ : outParam (MonoidalData C)) (a : C ⊗ M ⟶ M) where
  action : μ.LeftAction M
  act_eq : action.act = a

instance {C M : SSet.{u}} {μ : MonoidalData C} (A : μ.LeftAction M) : μ.ActionMap A.act := ⟨A, rfl⟩

/-- The oplax linear functors `F : M ⟶ M'`, where `C` acts on `M` and `M'` with the action maps `a`
and `a'`: the pairs of `F` and a comparison of `F (v · m)` with `v · F m` that respects
associativity and units. The comparison need not be invertible. The morphisms are the natural
transformations that respect the comparisons. As for the actions, higher coherence is not part of
the data. -/
noncomputable def oplaxLinearFunctors {C M M' : SSet.{u}} {μ : MonoidalData C} (a : C ⊗ M ⟶ M)
    (a' : C ⊗ M' ⟶ M') [A : μ.ActionMap a] [A' : μ.ActionMap a'] : SSet.{u} :=
  (fullSubcomplex (functorComparisons a a') fun x =>
    ∃ η : Homotopy (A.action.act ≫ functorComparisons.functor x)
      (C ◁ functorComparisons.functor x ≫ A'.action.act),
      yonedaEquiv (curry η.h) = (functorComparisons.comparison x).edge ∧
        AdditionalLemmas.IsLinear A.action.associator A.action.unitor A'.action.associator
          A'.action.unitor η).toSSet

namespace oplaxLinearFunctors

variable {C M M' : SSet.{u}} {μ : MonoidalData C} {a : C ⊗ M ⟶ M} {a' : C ⊗ M' ⟶ M'}
  [μ.ActionMap a] [μ.ActionMap a']

/-- The map from the oplax linear functors to the functors which forgets the comparison. -/
noncomputable def forget : oplaxLinearFunctors a a' ⟶ (ihom M).obj M' :=
  Subcomplex.ι _ ≫ pullback.snd _ _

/-- The functor `F` of an oplax linear functor. -/
noncomputable abbrev functor (x : (oplaxLinearFunctors a a') _⦋0⦌) : M ⟶ M' :=
  functorComparisons.functor x.1

/-- The comparison of `F (v · m)` with `v · F m` of an oplax linear functor `F`. -/
noncomputable abbrev comparison (x : (oplaxLinearFunctors a a') _⦋0⦌) :
    Edge (SimplicialCategory.homEquiv' (C ⊗ M) M' (a ≫ functor x))
      (SimplicialCategory.homEquiv' (C ⊗ M) M' ((C ◁ functor x) ≫ a')) :=
  functorComparisons.comparison x.1

end oplaxLinearFunctors

/-- The linear functors `F : M ⟶ M'` with the property `P`, where `C` acts on `M` and `M'` with the
action maps `a` and `a'`: the pairs of `F` and an invertible comparison of `F (v · m)` with
`v · F m` that respects associativity and units. The morphisms are the natural transformations that
respect the comparisons. As for the actions, higher coherence is not part of the data, so this is
less than linearity in the sense of infinity-categories, for which see
`InfinityCat.linearFunctors`. -/
noncomputable def linearFunctors {C M M' : SSet.{u}} {μ : MonoidalData C} (P : (M ⟶ M') → Prop)
    (a : C ⊗ M ⟶ M) (a' : C ⊗ M' ⟶ M') [A : μ.ActionMap a] [A' : μ.ActionMap a'] :
    (oplaxLinearFunctors a a').Subcomplex :=
  fullSubcomplex _ fun x => P (oplaxLinearFunctors.functor x) ∧
    Nonempty (oplaxLinearFunctors.comparison x).InvStruct

end SSet
