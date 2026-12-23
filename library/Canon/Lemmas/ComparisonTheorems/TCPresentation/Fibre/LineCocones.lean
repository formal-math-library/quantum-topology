/-
The cocones of the values of a diagram over the factorisations of a morphism to a line.
-/
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.LineFactorisations
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.RestrictedCocones

/-!
# Values of a diagram along a line

The restriction of a diagram on `Δⁿ_{/I}` along a line `([1], …, [1], [2], [1], …, [1]) ⟶ I` is a
diagram on `Δ_{/[2]}`.  The cocone of the values of a diagram over a line at a morphism that is not
cellular is universal if those of these restrictions at the end points of `[2]` are.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.lineMap g`: the objects over `[2]` as objects over `I`.
* `ComparisonTheorems.TCPresentation.isUniversalWithin_of_line`: universal cocones.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite
open InfinityCat InfinityCat.DeltaN FurtherNotions.CompositeChains

namespace ComparisonTheorems.TCPresentation

open CompositeAlgebra Diagrams

section Over

variable {C : Type*} [Category C] {A A' Y Z : C} {e : A ⟶ A'}

/-- Composition with an equality does not change an object over `Z`. -/
theorem over_mk_comp_eq (h : A = A') (he : e = eqToHom h) (f : A' ⟶ Z) :
    Over.mk (e ≫ f) = Over.mk f := by
  subst h he
  exact congrArg Over.mk (Category.id_comp f)

/-- Composition with an equality does not change a morphism of objects over `Z`. -/
theorem mk₁_homMk_comp_eq (h : A = A') (he : e = eqToHom h) {p : A' ⟶ Y} {q : Y ⟶ Z} {f : A' ⟶ Z}
    (hf : p ≫ q = f) {f' : A ⟶ Z} (hf' : (e ≫ p) ≫ q = f') :
    ComposableArrows.mk₁ (Over.homMk (e ≫ p) hf' : Over.mk f' ⟶ Over.mk q).op =
      ComposableArrows.mk₁ (Over.homMk p hf : Over.mk f ⟶ Over.mk q).op := by
  subst h he hf hf'
  have key : ∀ {p' : A ⟶ Y} (_ : p' = p), ComposableArrows.mk₁ (Over.homMk p' rfl :
      Over.mk (p' ≫ q) ⟶ Over.mk q).op =
        ComposableArrows.mk₁ (Over.homMk p rfl : Over.mk (p ≫ q) ⟶ Over.mk q).op := by
    rintro _ rfl
    rfl
  exact key (Category.id_comp p)

end Over

variable {n : ℕ} {k : Fin n} {I : Fin n → SimplexCategory} {g : of.{u} (lineShape k) ⟶ of I}
  {ξ : corolla.{u} n ⟶ of I}

/-- The identification of the corollas is an equality. -/
theorem axisCorolla_eq : axisCorolla.{u} k = eqToHom (corolla_eq k) := by
  have key : ∀ {X : DeltaN.{u} n} (h : corolla.{u} n = X) (f : corolla.{u} n ⟶ X)
      (_ : ∀ i, f i = eqToHom (congrArg (fun Y => DeltaN.shape Y i) h)), f = eqToHom h := by
    rintro _ rfl f hf
    exact funext hf
  exact key (corolla_eq k) _ fun _ => rfl

/-- The objects over `[2]` as objects over `I`, along a line. -/
def lineOver (g : of.{u} (lineShape k) ⟶ of I) : Over (of.{u} two) ⥤ Over (of I) where
  obj x := Over.mk ((incl k).map x.hom ≫ g)
  map f := Over.homMk ((incl k).map f.left) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ g) (((incl k).map_comp _ _).symm.trans (congrArg (incl k).map (Over.w f)))))
  map_id _ := Over.OverMorphism.ext ((incl k).map_id _)
  map_comp _ _ := Over.OverMorphism.ext ((incl k).map_comp _ _)

/-- The map of nerves of the inclusion of the objects over `[2]` along a line. -/
def lineMap (g : of.{u} (lineShape k) ⟶ of I) : NDelta.over.{u} two ⟶ NDelta.over I :=
  nerveMap (lineOver g).op

/-- The legs of the cocone of factorisations of a morphism to a line are those for the end points of
`[2]`. -/
theorem legEdge_lineCells (hg : IsCellular g)
    (hξ : axisCorolla k ≫ (incl k).map endPoints ≫ g = ξ)
    (x : (nerve (ActCell endPoints.{u})ᵒᵖ) _⦋0⦌) :
    (legEdge (ActCell.cocone ξ) ((nerveMap (lineCells hg hξ).op).app _ x)).edge =
      ((legEdge (ActCell.cocone endPoints.{u}) x).map (lineMap g)).edge := by
  refine Eq.trans ?_ (nerveMap_app_mk₁ _ _).symm
  let a : ActCell endPoints.{u} := (nerveEquiv x).unop
  exact mk₁_homMk_comp_eq (corolla_eq k) axisCorolla_eq
    (Over.w ((lineOver g).map (Over.homMk a.act a.fac : Over.mk endPoints ⟶ Over.mk a.cell)))
    ((lineCells hg hξ).obj a).fac

variable {B : Type w} [Bicategory.{w', v} B]

/-- Equal 2-cells stay equal after composition with right unitors. -/
theorem trans_rightUnitor_heq {a b z z' : B} (hz : z = z') {m : a ⟶ b} {p : b ⟶ z} {q : a ⟶ z}
    {p' : b ⟶ z'} {q' : a ⟶ z'} (hp : p ≍ p') (hq : q ≍ q') {α : m ≫ p ≅ q} {α' : m ≫ p' ≅ q'}
    (h : α ≍ α') : α ≪≫ (ρ_ q).symm ≍ α' ≪≫ (ρ_ q').symm := by
  subst hz
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq h
  rfl

/-- The vertex of the cocone of values at a morphism to a line. -/
theorem obj_lineMap (hξ : axisCorolla k ≫ (incl k).map endPoints ≫ g = ξ)
    (X : Diagram (NDelta.over.{u} I) B) : X.obj (nerveEquiv.symm (ActCell.cocone ξ).pt) =
      (X.comap (lineMap g)).obj (nerveEquiv.symm (ActCell.cocone endPoints.{u}).pt) := by
  subst hξ
  exact congrArg X.obj (ComposableArrows.ext₀ (congrArg op
    (over_mk_comp_eq (corolla_eq k) axisCorolla_eq _)))

/-- The cocone of values at a morphism to a line restricts to the cocone of values at the end points
of `[2]`. -/
theorem restrictMap_valueCocone (hg : IsCellular g)
    (hξ : axisCorolla k ≫ (incl k).map endPoints ≫ g = ξ) (X : Diagram (NDelta.over.{u} I) B) :
    restrictMap (nerveMap (lineCells hg hξ).op) (valueCocone (ActCell.cocone ξ) X) ≍
      valueCocone (ActCell.cocone endPoints.{u}) (X.comap (lineMap g)) := by
  have he (x : (nerve (ActCell endPoints.{u})ᵒᵖ) _⦋0⦌) := X.map_heq (legEdge_lineCells hg hξ x)
  refine Diagrams.trans_heq rfl (congrArg (const _) (obj_lineMap hξ X)) he fun {x y} e => ?_
  refine trans_rightUnitor_heq (obj_lineMap hξ X) (he y) (he x) (X.comp_heq (nerve_ext_two ?_ ?_))
  · refine (legTriangle (ActCell.cocone ξ) _).d₂.trans (Eq.trans ?_
      ((legTriangle (ActCell.cocone endPoints.{u}) e).map (lineMap g)).d₂.symm)
    rfl
  · exact (legTriangle (ActCell.cocone ξ) _).d₀.trans ((legEdge_lineCells hg hξ y).trans
      ((legTriangle (ActCell.cocone endPoints.{u}) e).map (lineMap g)).d₀.symm)

/-- A property of cocones passes to equal cocones. -/
theorem isUniversalWithin_of_heq {P : ∀ ⦃Y W : B⦄, (Y ⟶ W) → Prop} {K : SSet.{u}} {X : Diagrams K B}
    {Z Z' : B} (hZ : Z = Z') {F : X ⟶ const K Z} {F' : X ⟶ const K Z'} (hF : F ≍ F')
    (h : IsUniversalWithin P F') : IsUniversalWithin P F := by
  subst hZ
  exact eq_of_heq hF ▸ h

/-- **Universal cocones along a line.**  Let `A` and `P` be classes of 1-cells.  The cocone of the
values of a diagram over a line at a morphism that is not cellular is universal for `P`, if its
1-cells are in `A` and the cocones of the values at the end points of `[2]` of the restrictions to
`[2]` are universal for `P` as soon as their 1-cells are in `A`. -/
theorem isUniversalWithin_of_line {A P : ∀ ⦃Y W : B⦄, (Y ⟶ W) → Prop}
    {X : Diagram (NDelta.over.{u} (lineShape k)) B} {ξ : corolla.{u} n ⟶ of (lineShape k)}
    (hξ : ¬ IsCellular ξ) (hA : ∀ v, A (leg (valueCocone (ActCell.cocone ξ) X) v))
    (h : ∀ g : of.{u} (lineShape k) ⟶ of (lineShape k),
      (∀ v, A (leg (valueCocone (ActCell.cocone endPoints.{u}) (X.comap (lineMap g))) v)) →
        IsUniversalWithin P (valueCocone (ActCell.cocone endPoints.{u}) (X.comap (lineMap g)))) :
    IsUniversalWithin P (valueCocone (ActCell.cocone ξ) X) := by
  obtain ⟨g, hg, hk, hξ⟩ := exists_line_of_not_isCellular k hξ
  refine .of_restrict (Ψ := (lineCells hg hξ).op) (fun b => ?_)
    (isUniversalWithin_of_heq (obj_lineMap hξ X) (restrictMap_valueCocone hg hξ X)
      (h g fun v => ?_))
  · obtain ⟨a, ε, h⟩ := exists_lineCells_hom k hg hk hξ b.unop
    refine ⟨op a, ε.op, fun f => ?_⟩
    obtain ⟨l, hl⟩ := h f.unop
    exact ⟨l.op, Quiver.Hom.unop_inj hl⟩
  · have key : ∀ {a z z' : B} (_ : z = z') {f : a ⟶ z} {f' : a ⟶ z'}, f ≍ f' → A f → A f' := by
      rintro a z _ rfl f f' hf hf'
      exact eq_of_heq hf ▸ hf'
    exact key (obj_lineMap hξ X) (X.map_heq (legEdge_lineCells hg hξ v)) (hA _)

end ComparisonTheorems.TCPresentation
