import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Retarget
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Sections
import Canon.InfinityCat.CompositeAlgebra
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.ActiveInert

/-!
# The bar construction of a section

The factorisations of a map from the corolla into an active and a cellular map form the bar index
of that map, and the cocone on them, pushed forward to the corolla, is the bar construction.

## Main results

* `InfinityCat.DeltaN.ActCell.nerveIso`
* `InfinityCat.pushedBar`
* `InfinityCat.nerveIso_pushedBar`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat.Bridge (diagramBase overDown overChainIso)
open Canon (NerveSection MultiSimplex)

namespace Canon.MultiSimplex

variable {n : ℕ} {j k l : MultiSimplex n}

theorem isActive_id (k : MultiSimplex n) : IsActive (𝟙 k) := fun _ => ⟨rfl, rfl⟩

theorem isActive_endsMap (k : MultiSimplex n) : IsActive (endsMap k) := fun _ => ⟨rfl, rfl⟩

end Canon.MultiSimplex

namespace InfinityCat

variable {n : ℕ} {I : Fin n → SimplexCategory}

namespace DeltaN.ActCell

variable (ξ : corolla.{u} n ⟶ of I)

/-- A map from the corolla as a map of multi-simplices. -/
abbrev corollaMap : MultiSimplex.one n ⟶ (I : MultiSimplex n) := ξ

/-- The morphisms of factorisations are active. -/
theorem isActive_val {a b : ActCell ξ} (g : a ⟶ b) :
    MultiSimplex.IsActive (k := (a.mid.shape : MultiSimplex n)) (l := b.mid.shape) g.1 :=
  MultiSimplex.IsActive.of_comp (g := a.act) a.2.1
    (Eq.subst (motive := fun q : MultiSimplex.one n ⟶ (b.mid.shape : MultiSimplex n) =>
      MultiSimplex.IsActive q) g.2.1.symm b.2.1)

/-- A factorisation as a cellular map with the end points of `ξ`. -/
def toBar : ActCell ξ ⥤ MultiSimplex.BarIndex (corollaMap ξ) where
  obj a := ⟨⟨Over.mk (Y := (a.mid.shape : MultiSimplex n)) a.cell⟩, a.2.2.1, by
    show MultiSimplex.endsMap (a.mid.shape : MultiSimplex n) ≫ a.cell = corollaMap ξ
    rw [← MultiSimplex.eq_endsMap (g := a.act) a.2.1]
    exact a.2.2.2⟩
  map {a b} g := ObjectProperty.homMk ⟨Over.homMk g.1 g.2.2,
    isActive_val ξ g⟩

/-- A cellular map with the end points of `ξ` as a factorisation. -/
def ofBar : MultiSimplex.BarIndex (corollaMap ξ) ⥤ ActCell ξ where
  obj ψ := ⟨⟨of ψ.obj.obj.left, MultiSimplex.endsMap ψ.obj.obj.left, ψ.obj.obj.hom⟩,
    MultiSimplex.isActive_endsMap _, ψ.property.1, ψ.property.2⟩
  map f := ⟨f.hom.hom.left, MultiSimplex.endsMap_comp f.hom.2, Over.w f.hom.hom⟩

theorem val_eqToHom_comp {a a' b b' : ActCell ξ} (h : a' = a) (g : a ⟶ b) (h' : b = b') :
    (eqToHom h ≫ g ≫ eqToHom h').1 =
      eqToHom (congrArg ActCell.mid h) ≫ g.1 ≫ eqToHom (congrArg ActCell.mid h') := by
  subst h h'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

theorem toBar_ofBar : toBar ξ ⋙ ofBar ξ = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun a => Subtype.ext (Sigma.ext rfl (heq_of_eq
    (Prod.ext (MultiSimplex.eq_endsMap (g := a.act) a.2.1).symm rfl)))) fun a b g => ?_
  refine Subtype.ext (Eq.trans ?_ (val_eqToHom_comp ξ _ _ _).symm)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The nerve of the factorisations is the nerve of the bar index. -/
def nerveIso : nerve (ActCell ξ)ᵒᵖ ≅
    SSet.uliftFunctor.{u, 0}.obj (nerve (MultiSimplex.BarIndex (corollaMap ξ))ᵒᵖ) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun x => ⟨x ⋙ (toBar ξ).op⟩
      invFun := fun y => y.down ⋙ (ofBar ξ).op
      left_inv := fun x =>
        congrArg (fun G : ActCell ξ ⥤ ActCell ξ => x ⋙ G.op) (toBar_ofBar ξ)
      right_inv := fun _ => rfl })
    fun _ => rfl

/-- The cocone on the factorisations as a functor to the chains under `I`. -/
def coconeFunctor : Fin 2 × (ActCell ξ)ᵒᵖ ⥤ (Over (I : MultiSimplex n))ᵒᵖ :=
  transformationFunctor (cocone ξ).ι ⋙ (overDown I).op

/-- All the maps in the cocone are active. -/
theorem isActive_coconeFunctor_map {x y : Fin 2 × (ActCell ξ)ᵒᵖ} (f : x ⟶ y) :
    MultiSimplex.IsActive ((coconeFunctor ξ).map f).unop.left := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  obtain ⟨fi, g⟩ := f
  have hg := isActive_val ξ g.unop
  match i, j with
  | 0, 0 => exact fun i => ⟨(hg i).1, (hg i).2⟩
  | 1, 1 => exact fun i => ⟨rfl, rfl⟩
  | 0, 1 => exact fun i => ⟨(a.unop.2.1 i).1, (a.unop.2.1 i).2⟩
  | 1, 0 => exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom fi) (by decide)

/-- On the bar index the cocone is the bar cylinder. -/
theorem prod_ofBar_coconeFunctor :
    Functor.prod (𝟭 (Fin 2)) (ofBar ξ).op ⋙ coconeFunctor ξ =
      MultiSimplex.barCylinder (corollaMap ξ) ⋙
        (wideSubcategoryInclusion (MultiSimplex.activeOver (I : MultiSimplex n))).op := by
  refine CategoryTheory.Functor.ext (fun ⟨i, a⟩ => ?_) ?_
  · match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨fi, g⟩
    match i, j with
    | 0, 0 =>
      refine Quiver.Hom.unop_inj (Over.OverMorphism.ext ?_)
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    | 1, 1 =>
      refine Quiver.Hom.unop_inj (Over.OverMorphism.ext ?_)
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    | 0, 1 =>
      refine Quiver.Hom.unop_inj (Over.OverMorphism.ext ?_)
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    | 1, 0 => exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom fi) (by decide)

end DeltaN.ActCell

variable {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- The last component of the simplex of a section, pushed forward. -/
theorem pushValue_ofSectionApp {X : SSet.{0}} {p : X ⟶ nerve (MultiSimplex n)ᵒᵖ}
    (s : NerveSection p F) {m : SimplexCategoryᵒᵖ} (z : X.obj m) :
    pushValue (Canon.RelativeNerve.ofSectionApp s z) =
      (F.map (MultiSimplex.endsMap (NerveSection.chain p z).right.unop).op).app _ (s.app z) := by
  have key : ∀ (y : X.obj m), y = z → ∀ {c : (MultiSimplex n)ᵒᵖ}
      (h : (NerveSection.chain p y).right = c),
      (F.map (MultiSimplex.endsMap c.unop).op).app m ((F.map (eqToHom h)).app m (s.app y)) =
        (F.map (MultiSimplex.endsMap (NerveSection.chain p z).right.unop).op).app m (s.app z) := by
    rintro y rfl c rfl
    rw [eqToHom_refl, CategoryTheory.Functor.map_id]
    rfl
  exact key _ (X.map_id_apply _ z) _

variable (s : NerveSection (nerveMap (Over.forget (I : MultiSimplex n)).op) F)
  (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I)

theorem hasActiveChains_nerveCocone :
    HasActiveChains (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ sectionAlg s) := fun _ _ _ _ h =>
  DeltaN.ActCell.isActive_coconeFunctor_map ξ ((Functor.prod' _ _).map (homOfLE h))

/-- The cocone of the values of a section on the factorisations, pushed forward to the corolla. -/
def pushedBar : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[1] ⟶ F.obj (op (MultiSimplex.one n)) :=
  pushToOne (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ sectionAlg s)
    (hasActiveChains_nerveCocone s ξ)

/-- The pushed forward cocone is the bar construction. -/
theorem nerveIso_pushedBar :
    (DeltaN.ActCell.nerveIso ξ).inv ▷ Δ[1] ≫ pushedBar s ξ =
      Canon.barMap s (DeltaN.ActCell.corollaMap.{u} ξ) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨⟨c⟩, τ⟩ => ?_
  refine (pushValue_ofSectionApp s _).trans ?_
  exact congrArg (fun z : (nerve (Over (I : MultiSimplex n))ᵒᵖ).obj m =>
      (F.map (MultiSimplex.endsMap
        (NerveSection.chain (nerveMap (Over.forget (I : MultiSimplex n)).op) z).right.unop).op).app
          _ (s.app z))
    (congrArg (fun G : Fin 2 × (MultiSimplex.BarIndex (DeltaN.ActCell.corollaMap ξ))ᵒᵖ ⥤
        (Over (I : MultiSimplex n))ᵒᵖ =>
      Functor.prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv τ)).toFunctor c ⋙ G)
      (DeltaN.ActCell.prod_ofBar_coconeFunctor ξ))

end InfinityCat
