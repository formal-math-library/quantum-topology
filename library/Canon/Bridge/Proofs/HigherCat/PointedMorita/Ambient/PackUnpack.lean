import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.GridOver
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.SplitOuter

/-!
# Sections of algebras of a shape are exactly sections over products

Packing undoes unpacking, so joining sections is a bijection onto the sections which invert the
inert edges of the shape, and so is reading algebras of a shape over a joined multi-simplex.

## Main results

* `Canon.NerveSection.pack_unpack`
* `Canon.SymmetricMonoidalQuasicategory.joinSection_injective`
* `Canon.SymmetricMonoidalQuasicategory.overSection_injective`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

namespace NerveSection

variable {I J : Type} [SmallCategory I] [SmallCategory J] {X K : SSet.{0}} {p : X ⟶ nerve I}
  {q : K ⟶ nerve J} {E : Set (X _⦋1⦌)} {F : J ⥤ I ⥤ SSet.{u}}

/-- A section of the diagram of sections is packed from its unpacking. -/
theorem pack_unpack (s : NerveSection q (sectionDiagram p E F)) :
    pack s.unpack (InvertsAtVertices.unpack s) = s := by
  refine NerveSection.ext (funext fun m ↦ funext fun a ↦
    Subtype.ext (NerveSection.ext (funext fun l ↦ funext fun x ↦ ?_)))
  let θ : m ⟶ l := (SSet.stdSimplex.objEquiv x.2).op
  let y : (X ⊗ SSet.stdSimplex.obj l.unop).obj l :=
    (x.1, SSet.stdSimplex.objEquiv.symm (𝟙 l.unop))
  let t : NerveSection (fst X (SSet.stdSimplex.obj m.unop) ≫ p) (F.obj (chain q a).right) :=
    (s.app a).1
  have h₁ := congrArg (fun R : NerveSection (fst X (SSet.stdSimplex.obj l.unop) ≫ p)
    (F.obj (chain q a).right) ↦ R.app y) (congrArg Subtype.val (s.compat θ a))
  refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
    (uncurry_map_mkHom_id_right (lastHom q θ a) (chain p x.1).right) l) _) (h₁.trans ?_)
  refine eq_of_heq (app_congr_heq t (Prod.ext rfl ?_))
  exact SSet.stdSimplex.objEquiv.injective (Category.id_comp (SSet.stdSimplex.objEquiv x.2))

/-- Unpacking is injective. -/
theorem unpack_injective :
    Function.Injective (NerveSection.unpack (p := p) (q := q) (E := E) (F := F)) := fun s s' h ↦ by
  refine (pack_unpack s).symm.trans (Eq.trans ?_ (pack_unpack s'))
  congr 1

end NerveSection

namespace MultiSimplex

variable {k r : ℕ}

theorem outerProj_map_joinIndex {a a' : MultiSimplex k} {b b' : MultiSimplex r} (f : a ⟶ a')
    (g : b ⟶ b') :
    (outerProj k r).map ((joinIndex k r).map (CategoryTheory.Prod.mkHom f g :
      (a, b) ⟶ (a', b'))) =
      eqToHom (outerProj_joinIndex a b) ≫ f ≫ eqToHom (outerProj_joinIndex a' b').symm := by
  have e : ∀ p : MultiSimplex k × MultiSimplex r, (joinIndexOuterIso (k := k) (n := r)).hom.app p =
      eqToHom (outerProj_joinIndex p.1 p.2) := fun p ↦ by
    funext i
    simp [joinIndexOuterIso, NatIso.pi', NatTrans.pi']
    rfl
  have h := (joinIndexOuterIso (k := k) (n := r)).hom.naturality
    (CategoryTheory.Prod.mkHom f g : (a, b) ⟶ (a', b'))
  rw [e, e] at h
  exact ((comp_eqToHom_iff _ _ _).1 h).trans (Category.assoc _ _ _)

theorem innerProj_map_joinIndex {a a' : MultiSimplex k} {b b' : MultiSimplex r} (f : a ⟶ a')
    (g : b ⟶ b') :
    (innerProj k r).map ((joinIndex k r).map (CategoryTheory.Prod.mkHom f g :
      (a, b) ⟶ (a', b'))) =
      eqToHom (innerProj_joinIndex a b) ≫ g ≫ eqToHom (innerProj_joinIndex a' b').symm := by
  have e : ∀ p : MultiSimplex k × MultiSimplex r, (joinIndexInnerIso (k := k) (n := r)).hom.app p =
      eqToHom (innerProj_joinIndex p.1 p.2) := fun p ↦ by
    funext i
    simp [joinIndexInnerIso, NatIso.pi', NatTrans.pi']
    rfl
  have h := (joinIndexInnerIso (k := k) (n := r)).hom.naturality
    (CategoryTheory.Prod.mkHom f g : (a, b) ⟶ (a', b'))
  rw [e, e] at h
  exact ((comp_eqToHom_iff _ _ _).1 h).trans (Category.assoc _ _ _)

/-- An object over a multi-simplex, moved along an equality. -/
theorem over_mk_eqToHom {C : Type*} [Category C] {X : C} (x : Over X) {A : C} (e : A = x.left)
    {h : A ⟶ X} (hh : h = eqToHom e ≫ x.hom) : Over.mk h = x := by
  subst e hh
  rw [eqToHom_refl, Category.id_comp]
  rfl

/-- Maps over a multi-simplex are equal as soon as their domains, codomains and underlying maps
are. -/
theorem over_hom_heq {C : Type*} [Category C] {X : C} {A B A' B' : Over X} (u : A ⟶ B)
    (v : A' ⟶ B') (hA : A = A') (hB : B = B') (h : u.left = eqToHom (congrArg Over.left hA) ≫ v.left ≫
      eqToHom (congrArg Over.left hB).symm) : HEq u v := by
  subst hA hB
  refine heq_of_eq (Over.OverMorphism.ext ?_)
  simpa using h

theorem joinOver_post_outer (w : MultiSimplex (k + r)) :
    joinOver w ⋙ Over.post (outerProj k r) = CategoryTheory.Prod.fst _ _ := by
  have hO : ∀ x : Over ((outerProj k r).obj w) × Over ((innerProj k r).obj w),
      (outerProj k r).map ((joinOver w).obj x).hom =
        eqToHom (outerProj_joinIndex x.1.left x.2.left) ≫ x.1.hom := fun x ↦ by
    refine ((outerProj k r).map_comp _ _).trans ((congrArg₂ (· ≫ ·)
      (outerProj_map_joinIndex x.1.hom x.2.hom)
      ((congrArg (outerProj k r).map (joinSplitIso_hom_app w)).trans (eqToHom_map _ _))).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)
  refine CategoryTheory.Functor.hext (fun x ↦ over_mk_eqToHom x.1
    (outerProj_joinIndex x.1.left x.2.left) (hO x)) fun x y f ↦ over_hom_heq _ _ (over_mk_eqToHom _ _ (hO x))
      (over_mk_eqToHom _ _ (hO y)) ?_
  exact outerProj_map_joinIndex f.1.left f.2.left

theorem joinOver_post_inner (w : MultiSimplex (k + r)) :
    joinOver w ⋙ Over.post (innerProj k r) = CategoryTheory.Prod.snd _ _ := by
  have hO : ∀ x : Over ((outerProj k r).obj w) × Over ((innerProj k r).obj w),
      (innerProj k r).map ((joinOver w).obj x).hom =
        eqToHom (innerProj_joinIndex x.1.left x.2.left) ≫ x.2.hom := fun x ↦ by
    refine ((innerProj k r).map_comp _ _).trans ((congrArg₂ (· ≫ ·)
      (innerProj_map_joinIndex x.1.hom x.2.hom)
      ((congrArg (innerProj k r).map (joinSplitIso_hom_app w)).trans (eqToHom_map _ _))).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)
  refine CategoryTheory.Functor.hext (fun x ↦ over_mk_eqToHom x.2
    (innerProj_joinIndex x.1.left x.2.left) (hO x)) fun x y f ↦ over_hom_heq _ _ (over_mk_eqToHom _ _ (hO x))
      (over_mk_eqToHom _ _ (hO y)) ?_
  exact innerProj_map_joinIndex f.1.left f.2.left

end MultiSimplex

namespace SymmetricMonoidalQuasicategory

open NerveSection MultiSimplex

variable (S : SymmetricMonoidalQuasicategory.{u}) {k r : ℕ} {j : SegalGamma}

/-- A section over grids of algebras of a shape is determined by its joined section. -/
theorem joinSection_injective {K X : SSet.{0}} {q : K ⟶ nerve (MultiSimplex k)ᵒᵖ}
    {p : X ⟶ nerve (MultiSimplex r)ᵒᵖ} :
    Function.Injective (S.joinSection (j := j) (q := q) (p := p)) := fun s s' h ↦ by
  refine NerveSection.unpack_injective (F := SegalGamma.gridsAt k j ⋙ S.gridDiagram r)
    (NerveSection.ext (funext fun m ↦ funext fun z ↦ ?_))
  have e := congrArg ((((S.gridJoinIso k r j).inv.app (chain (pairMap q p) z).right)).app m)
    (congrArg (fun R : NerveSection (pairMap q p ≫ nerveMap (joinOp k r))
      ((S.gridDiagram (k + r)).obj j) ↦ R.app z) h)
  have hid : ∀ v, (((S.gridJoinIso k r j).inv.app (chain (pairMap q p) z).right)).app m
      ((((S.gridJoinIso k r j).hom.app (chain (pairMap q p) z).right)).app m v) = v := fun v ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((S.gridJoinIso k r j).hom_inv_id_app (chain (pairMap q p) z).right) m) v
  exact (hid _).symm.trans (e.trans (hid _))

/-- The maps into joined blocks have those blocks. -/
theorem splitChains_joinChains_app (w : MultiSimplex (k + r)) {m : SimplexCategoryᵒᵖ}
    (z : (nerve (Over ((outerProj k r).obj w))ᵒᵖ ⊗
      nerve (Over ((innerProj k r).obj w))ᵒᵖ).obj m) :
    (splitChains w).app m ((joinChains w).app m z) = z :=
  Prod.ext
    (congrArg (fun Φ : Over ((outerProj k r).obj w) × Over ((innerProj k r).obj w) ⥤
        Over ((outerProj k r).obj w) ↦
      ((Functor.prod' z.1 z.2 ⋙ (prodOpEquiv _).inverse ⋙ Φ.op :) :
        ComposableArrows (Over ((outerProj k r).obj w))ᵒᵖ m.unop.len))
      (joinOver_post_outer w))
    (congrArg (fun Φ : Over ((outerProj k r).obj w) × Over ((innerProj k r).obj w) ⥤
        Over ((innerProj k r).obj w) ↦
      ((Functor.prod' z.1 z.2 ⋙ (prodOpEquiv _).inverse ⋙ Φ.op :) :
        ComposableArrows (Over ((innerProj k r).obj w))ᵒᵖ m.unop.len))
      (joinOver_post_inner w))

/-- A section of algebras of a shape is determined by its section over the multi-simplex. -/
theorem overSection_injective (w : MultiSimplex (k + r)) :
    Function.Injective (S.overSection (j := j) w) := fun s s' h ↦ by
  refine S.joinSection_injective (NerveSection.ext (funext fun m ↦ funext fun z ↦ ?_))
  let σ := (joinChains w).app m z
  let η := (joinSplitHom k r).app ((Over.forget w).op.obj
    (show ComposableArrows (Over w)ᵒᵖ m.unop.len from σ).right)
  have e : (((S.gridDiagram (k + r)).obj j).map η).app m
        ((S.joinSection s).app ((splitChains w).app m σ)) =
      (((S.gridDiagram (k + r)).obj j).map η).app m
        ((S.joinSection s').app ((splitChains w).app m σ)) :=
    (S.overSection_app w s σ).symm.trans ((congrArg
      (fun R : NerveSection (nerveMap (Over.forget w).op) ((S.gridDiagram (k + r)).obj j) ↦
        R.app σ) h).trans (S.overSection_app w s' σ))
  have hη : IsIso η := by
    rw [show η = eqToHom _ from joinSplitHom_app _]
    infer_instance
  have hi := ((isIso_iff_bijective _).1
    (inferInstance : IsIso ((((S.gridDiagram (k + r)).obj j).map η).app m))).1 e
  exact eq_of_heq ((app_congr_heq (S.joinSection s) (splitChains_joinChains_app w z)).symm.trans
    ((heq_of_eq hi).trans (app_congr_heq (S.joinSection s') (splitChains_joinChains_app w z))))

/-- An algebra of a shape is split from its section over the multi-simplex. -/
theorem splitOverSection_overSection {w : MultiSimplex (k + r)}
    (s : NerveSection (nerveMap (Over.forget ((outerProj k r).obj w)).op)
      (((S.shapeAlgebras (overShape w)).gridDiagram k).obj j))
    (hs : (S.overSection w s).PreservesCocartesian (inert (k + r))) :
    S.splitOverSection (S.overSection w s) hs = s :=
  S.overSection_injective w (S.overSection_splitOverSection _ hs)

end SymmetricMonoidalQuasicategory

end Canon
