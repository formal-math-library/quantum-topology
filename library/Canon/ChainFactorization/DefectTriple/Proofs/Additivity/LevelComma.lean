import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.CommaSection
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.PointedLift

/-!
# Sections over two levels as sections of comma spaces

A section over a category times an arrow starts with its values at the first level and has paths
from their images to those at the second: a section of the diagram of comma spaces of the map
between the levels.

## Main definitions

* `Canon.NerveSection.levelComma`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon.NerveSection

variable {C : Type} [SmallCategory C] {H : C × Fin 2 ⥤ SSet.{u}}

/-- The map from the first level to the second. -/
def levelsMap (H : C × Fin 2 ⥤ SSet.{u}) :
    CategoryTheory.Prod.sectL C (0 : Fin 2) ⋙ H ⟶ CategoryTheory.Prod.sectL C (1 : Fin 2) ⋙ H :=
  Functor.whiskerRight
    ({ app := fun c ↦ (𝟙 c, homOfLE (Fin.zero_le 1))
       naturality := fun _ _ f ↦ Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
         (Subsingleton.elim _ _) } :
      CategoryTheory.Prod.sectL C (0 : Fin 2) ⟶ CategoryTheory.Prod.sectL C (1 : Fin 2)) H

variable (s : NerveSection (nerveMap (𝟭 (C × Fin 2))) H)

/-- A chain at the two levels. -/
def levelPrism {l : ℕ} (c : ComposableArrows C l) : Fin 2 × Fin (l + 1) ⥤ C × Fin 2 :=
  Functor.prod' (CategoryTheory.Prod.snd (Fin 2) (Fin (l + 1)) ⋙ c)
    (CategoryTheory.Prod.fst (Fin 2) (Fin (l + 1)))

/-- The paths between the values at the two levels over one simplex. -/
noncomputable def levelCylinder {m : SimplexCategoryᵒᵖ} (c : ComposableArrows C m.unop.len) :
    (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj m.unop ⟶ H.obj (c.right, 1) :=
  (β_ _ _).hom ≫ simplexChain m.unop ▷ Δ[1] ≫ nerveCylinder _ ≫
    pushforwardNerve (G := 𝟭 _) (s.alongFunctor (levelPrism c)) (toPrismTop _)

/-- The values of the paths, read off on any copy of the chain. -/
theorem levelCylinder_app {m k : SimplexCategoryᵒᵖ} (c : ComposableArrows C m.unop.len)
    (z : ((Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj m.unop).obj k)
    (c' : ComposableArrows (C × Fin 2) k.unop.len)
    (h : Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv z.1)).toFunctor
      (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv z.2)).toFunctor ⋙ levelPrism c = c')
    (a : c'.right ⟶ (c.right, 1))
    (ha : (levelPrism c).map ((toPrismTop m.unop.len).app
        (SSet.stdSimplex.asOrderHom z.1 (Fin.last _),
          SSet.stdSimplex.asOrderHom z.2 (Fin.last _))) =
      eqToHom (congrArg ComposableArrows.right h) ≫ a) :
    (levelCylinder s c).app k z = (H.map a).app k (s.app c') :=
  map_app_congr s h _ a ha

theorem levelCylinder_zero {m : SimplexCategoryᵒᵖ} (c : ComposableArrows C m.unop.len) :
    SSet.atTime 0 _ ≫ levelCylinder s c =
      SSet.yonedaEquiv.symm ((s.alongFunctor (CategoryTheory.Prod.sectL C 0)).app (m := m) c) ≫
        (levelsMap H).app c.right := by
  refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective w
  show (levelCylinder s c).app k (SSet.stdSimplex.const 1 0 k, SSet.stdSimplex.objEquiv.symm θ) = _
  let z : ((Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj m.unop).obj k :=
    (SSet.stdSimplex.const 1 0 k, SSet.stdSimplex.objEquiv.symm θ)
  let c'' : ComposableArrows (C × Fin 2) k.unop.len :=
    ((nerve C).map θ.op c : ComposableArrows C k.unop.len) ⋙ CategoryTheory.Prod.sectL C 0
  have h : Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv z.1)).toFunctor
      (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv z.2)).toFunctor ⋙ levelPrism c = c'' :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
      heq_of_eq (Prod.ext rfl (Subsingleton.elim _ _))
  let a : c''.right ⟶ (c.right, (1 : Fin 2)) :=
    (lastHom (nerveMap (𝟭 C)) θ.op c, homOfLE (Fin.zero_le 1))
  refine (levelCylinder_app s c z c'' h a ?_).trans ?_
  · refine Prod.ext ?_ (Subsingleton.elim _ _)
    show c.map _ = 𝟙 _ ≫ 𝟙 _ ≫ c.map _
    exact (congrArg c.map (Subsingleton.elim _ _)).trans ((Category.id_comp _).trans (Category.id_comp _)).symm
  · refine Eq.trans ?_ (congrArg (((levelsMap H).app c.right).app k)
      (SSet.yonedaEquiv_symm_app_objEquiv_symm _ θ).symm)
    refine Eq.trans ?_ (congrArg (((levelsMap H).app c.right).app k)
      ((s.alongFunctor (CategoryTheory.Prod.sectL C 0)).compat θ.op c))
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (H.map_comp _ _) k) _)
    exact congrArg (fun a ↦ (H.map a).app k _)
      (Prod.ext (Category.comp_id _).symm (Subsingleton.elim _ _))


theorem levelCylinder_map {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (c : (nerve C).obj m) :
    levelCylinder s ((nerve C).map g c) ≫
        (CategoryTheory.Prod.sectL C (1 : Fin 2) ⋙ H).map (lastHom (nerveMap (𝟭 C)) g c) =
      (Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map g.unop ≫ levelCylinder s c := by
  refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun ⟨e, w⟩ ↦ ?_
  let c' : ComposableArrows (C × Fin 2) k.unop.len :=
    Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv e)).toFunctor
      (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv w)).toFunctor ⋙
        levelPrism ((nerve C).map g c)
  let x := (toPrismTop m'.unop.len).app
    (SSet.stdSimplex.asOrderHom e (Fin.last _), SSet.stdSimplex.asOrderHom w (Fin.last _))
  let a : c'.right ⟶ (c.right, 1) :=
    (levelPrism ((nerve C).map g c)).map x ≫
      (CategoryTheory.Prod.sectL C (1 : Fin 2)).map (lastHom (nerveMap (𝟭 C)) g c)
  refine Eq.trans (congrArg (((CategoryTheory.Prod.sectL C (1 : Fin 2) ⋙ H).map _).app k)
    (levelCylinder_app s ((nerve C).map g c) (e, w) c' rfl
      ((levelPrism ((nerve C).map g c)).map x) (Category.id_comp _).symm)) ?_
  refine Eq.trans ?_ (levelCylinder_app s c (e, (SSet.stdSimplex.map g.unop).app k w) c'
    (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
      heq_of_eq (Prod.ext rfl (Subsingleton.elim _ _))) a ?_).symm
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (H.map_comp _ _) k) _).symm
  · refine Prod.ext ?_ (Subsingleton.elim _ _)
    show c.map _ = 𝟙 _ ≫ c.map _ ≫ 𝟙 _ ≫ c.map _
    exact (congrArg c.map (Subsingleton.elim _ _)).trans ((c.map_comp _ _).trans
      ((congrArg (_ ≫ ·) (Category.id_comp _).symm).trans (Category.id_comp _).symm))

/-- The family in the comma space over one simplex. -/
noncomputable def levelFamily {m : SimplexCategoryᵒᵖ} (c : ComposableArrows C m.unop.len) :
    SSet.stdSimplex.obj m.unop ⟶ (SSet.commaSpace ((levelsMap H).app c.right) : SSet.{u}) :=
  SSet.commaSpace.ofCylinder
    (SSet.yonedaEquiv.symm ((s.alongFunctor (CategoryTheory.Prod.sectL C 0)).app (m := m) c))
    (levelCylinder s c) (levelCylinder_zero s c)

theorem levelFamily_map {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (c : (nerve C).obj m) :
    levelFamily s ((nerve C).map g c) ≫
        (SSet.commaDiagram (levelsMap H)).map (lastHom (nerveMap (𝟭 C)) g c) =
      SSet.stdSimplex.map g.unop ≫ levelFamily s c := by
  refine SSet.commaSpace.hom_ext ?_ ?_
  · have h : SSet.yonedaEquiv.symm ((s.alongFunctor (CategoryTheory.Prod.sectL C 0)).app
        (m := m') ((nerve C).map g c)) ≫
          (CategoryTheory.Prod.sectL C (0 : Fin 2) ⋙ H).map (lastHom (nerveMap (𝟭 C)) g c) =
        SSet.stdSimplex.map g.unop ≫
          SSet.yonedaEquiv.symm ((s.alongFunctor (CategoryTheory.Prod.sectL C 0)).app (m := m) c) :=
      (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm
        ((s.alongFunctor (CategoryTheory.Prod.sectL C 0)).compat g c)).trans
          (SSet.yonedaEquiv_symm_naturality_left g.unop _).symm)
    exact h
  · have hW : SSet.commaSpace.cylinder (levelFamily s ((nerve C).map g c)) =
        levelCylinder s ((nerve C).map g c) := SSet.commaSpace.cylinder_ofCylinder _ _ _
    have hV : SSet.commaSpace.cylinder (levelFamily s c) = levelCylinder s c :=
      SSet.commaSpace.cylinder_ofCylinder _ _ _
    have h₁ : SSet.commaSpace.cylinder (levelFamily s ((nerve C).map g c) ≫
        (SSet.commaDiagram (levelsMap H)).map (lastHom (nerveMap (𝟭 C)) g c)) =
          SSet.commaSpace.cylinder (levelFamily s ((nerve C).map g c)) ≫
            (CategoryTheory.Prod.sectL C (1 : Fin 2) ⋙ H).map (lastHom (nerveMap (𝟭 C)) g c) :=
      MonoidalClosed.uncurry_natural_right (levelFamily s ((nerve C).map g c) ≫
        SSet.commaSpace.path _) _
    have h₂ : SSet.commaSpace.cylinder (SSet.stdSimplex.map g.unop ≫ levelFamily s c) =
        (Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map g.unop ≫
          SSet.commaSpace.cylinder (levelFamily s c) :=
      (congrArg MonoidalClosed.uncurry (Category.assoc _ _ _)).trans
        (MonoidalClosed.uncurry_natural_left _ _)
    refine h₁.trans ((congrArg (· ≫ _) hW).trans (Eq.trans ?_ (h₂.trans (congrArg (_ ≫ ·) hV)).symm))
    exact levelCylinder_map s g c

/-- A section over two levels as a section of the diagram of comma spaces between them. -/
noncomputable def levelComma : NerveSection (nerveMap (𝟭 C)) (SSet.commaDiagram (levelsMap H)) where
  app {_} c := SSet.yonedaEquiv (levelFamily s c)
  compat {_ _} g c :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (levelFamily_map s g c)).trans
        (SSet.yonedaEquiv_naturality _ _).symm)

/-- The paths start at the values of the first level. -/
theorem levelComma_start :
    (levelComma s).push (SSet.commaDiagramStart (levelsMap H)) =
      s.alongFunctor (CategoryTheory.Prod.sectL C 0) :=
  NerveSection.ext (funext fun _ ↦ funext fun _ ↦
    (SSet.yonedaEquiv_comp _ _).symm.trans (SSet.yonedaEquiv.apply_symm_apply _))

/-- The paths end at the values of the second level. -/
theorem levelComma_end :
    (levelComma s).push (SSet.commaDiagramEnd (levelsMap H)) =
      s.alongFunctor (CategoryTheory.Prod.sectL C 1) := by
  refine NerveSection.ext (funext fun m ↦ funext fun c ↦ ?_)
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
    ((SSet.commaSpace.atTime_one_cylinder _).symm.trans
      (congrArg (SSet.atTime 1 _ ≫ ·) (SSet.commaSpace.cylinder_ofCylinder _ _ _)))).trans ?_)
  refine (levelCylinder_app s c _ (c ⋙ CategoryTheory.Prod.sectL C 1)
    (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
      heq_of_eq (Prod.ext rfl (Subsingleton.elim _ _))) (𝟙 _) ?_).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (H.map_id _) m) _)
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  show c.map _ = 𝟙 _ ≫ 𝟙 _
  exact (congrArg c.map (Subsingleton.elim _ (𝟙 _))).trans
    ((c.map_id _).trans (Category.id_comp _).symm)

/-- The path over an object is the value at its arrow between the levels. -/
theorem levelComma_track (x : C) :
    (SSet.commaSpace.cylinder (SSet.yonedaEquiv.symm ((levelComma s).app (m := op ⦋0⦌)
      (ComposableArrows.mk₀ x) : (SSet.commaSpace ((levelsMap H).app x) : SSet.{u}) _⦋0⦌))).app _
        (SSet.stdSimplex.objMk₁ 1,
          (Δ[0] : SSet.{u}).σ 0 (SSet.stdSimplex.objEquiv.symm (𝟙 _))) =
      s.app (m := op ⦋1⦌) (ComposableArrows.mk₁
        ((𝟙 x, homOfLE (Fin.zero_le 1)) : ((x, 0) : C × Fin 2) ⟶ (x, 1))) := by
  let c : ComposableArrows C (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len := ComposableArrows.mk₀ x
  let z : ((Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj ⦋0⦌).obj (op ⦋1⦌) :=
    (SSet.stdSimplex.objMk₁ 1, (Δ[0] : SSet.{u}).σ 0 (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
  let c' : ComposableArrows (C × Fin 2) (op ⦋1⦌ : SimplexCategoryᵒᵖ).unop.len :=
    ComposableArrows.mk₁ ((𝟙 x, homOfLE (Fin.zero_le 1)) : ((x, 0) : C × Fin 2) ⟶ (x, 1))
  have hcyl : SSet.commaSpace.cylinder (SSet.yonedaEquiv.symm ((levelComma s).app (m := op ⦋0⦌) c :
      (SSet.commaSpace ((levelsMap H).app x) : SSet.{u}) _⦋0⦌)) = levelCylinder s c :=
    (congrArg SSet.commaSpace.cylinder (SSet.yonedaEquiv.symm_apply_apply _)).trans
      (SSet.commaSpace.cylinder_ofCylinder _ _ _)
  have h : Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv z.1)).toFunctor
      (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv z.2)).toFunctor ⋙ levelPrism c = c' := by
    refine ComposableArrows.ext₁ ?_ ?_ ?_
    · rfl
    · rfl
    · exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _)).symm (Subsingleton.elim _ _)
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hcyl (op ⦋1⦌)) z
  have e₂ := levelCylinder_app s c z c' h (𝟙 _) (by
    have k : ∀ {i j : Fin 1} (f : i ⟶ j), c.map f ≍ 𝟙 x := fun {i j} f ↦ by
      obtain rfl := Subsingleton.elim i j
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [Subsingleton.elim f (𝟙 0), c.map_id]
      rfl
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    exact eq_of_heq ((k ((toPrismTop 0).app (SSet.stdSimplex.asOrderHom z.1 (Fin.last 1),
      SSet.stdSimplex.asOrderHom z.2 (Fin.last 1))).2).trans (heq_of_eq (Category.id_comp _).symm)))
  exact e₁.trans (e₂.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (H.map_id _) _) _))

end Canon.NerveSection
