/-
Families of group elements with a label in an extension.
-/
import Canon.Lemmas.InfinityCat.MonoidNerve
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.NerveAssociated
import Mathlib.CategoryTheory.SingleObj

/-!
# Families of group elements with a label in an extension

Let `π : E → Γ` be a homomorphism of groups.  A map of the simplex category carries a family
`(γ₁, …, γₙ)` of elements of `Γ` to a shorter one and leaves over a product `γᵢ₊₁ ⋯ γₙ`, which acts on
a marked object at the end.  A label of the map is an element of `E` over this product.

## Main definitions and results

* `ComplementaryLemmas.TwistedAction.Family π`: the families, with labels on their morphisms.
* `ComplementaryLemmas.TwistedAction.isCoCartesianFibration_toBase`: if `π` is onto, they are a coCartesian
  fibration over the simplex category, for which every edge is coCartesian.
-/

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.MonoidNerve SSet
open MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas.TwistedAction

variable {E Γ : Type} [Group E] [Group Γ]

/-- The elements of a family that act on the marked object: the product of the entries after the
last vertex. -/
def tail {x y : (barFunctor Γ).Elements} (f : x ⟶ y) : Γ :=
  segProd x.2 ((f.val.unop 0).toOrderHom (Fin.last _)) (x.1.unop.shape 0).len

theorem tail_id (x : (barFunctor Γ).Elements) : tail (𝟙 x) = 1 :=
  segProd_self _ _

theorem tail_comp {x y z : (barFunctor Γ).Elements} (f : x ⟶ y) (g : y ⟶ z) :
    tail (f ≫ g) = tail g * tail f := by
  have h := segProd_barMap (f.val.unop 0).toOrderHom x.2
    ((g.val.unop 0).toOrderHom (Fin.last _)) (y.1.unop.shape 0).len
    (Nat.le_of_lt_succ ((g.val.unop 0).toOrderHom (Fin.last _)).isLt) le_rfl
  have hy : barMap (f.val.unop 0).toOrderHom x.2 = y.2 := f.2
  rw [hy] at h
  refine Eq.trans ?_ (congrArg (· * _) h.symm)
  refine (segProd_mul x.2 (Fin.le_def.1 ?_) (Nat.le_of_lt_succ (Fin.isLt _))).symm
  exact (f.val.unop 0).toOrderHom.monotone (Fin.le_last _)

theorem tail_eqToHom {x y : (barFunctor Γ).Elements} (h : x = y) : tail (eqToHom h) = 1 := by
  subst h
  exact tail_id x

/-- The families of elements of `Γ`, as the objects of a category whose morphisms carry a label in
the extension `π : E → Γ`. -/
@[ext]
structure Family (π : E →* Γ) : Type where
  /-- The family. -/
  base : (barFunctor Γ).Elements

variable {π : E →* Γ}

/-- A morphism of families, with a label in `E` over the elements that act. -/
@[ext]
structure Family.Hom (x y : Family π) : Type where
  /-- The morphism of families. -/
  base : x.base ⟶ y.base
  /-- The label. -/
  label : E
  map_label : π label = tail base

instance : Category (Family π) where
  Hom := Family.Hom
  id x := ⟨𝟙 _, 1, (map_one π).trans (tail_id _).symm⟩
  comp f g := ⟨f.base ≫ g.base, g.label * f.label, by
    rw [map_mul, f.map_label, g.map_label, tail_comp]⟩
  id_comp f := Family.Hom.ext (Category.id_comp _) (mul_one _)
  comp_id f := Family.Hom.ext (Category.comp_id _) (one_mul _)
  assoc f g h := Family.Hom.ext (Category.assoc _ _ _) (mul_assoc _ _ _).symm

variable (π) in
/-- Forgetting the labels. -/
def forgetLabels : Family π ⥤ (barFunctor Γ).Elements where
  obj x := x.base
  map f := f.base

variable (π) in
/-- The labels. -/
def labels : Family π ⥤ SingleObj E where
  obj _ := SingleObj.star E
  map f := f.label

/-- A functor to the families is determined by its families and its labels. -/
theorem functor_ext {J : Type*} [Category* J] {s t : J ⥤ Family π}
    (h₁ : s ⋙ forgetLabels π = t ⋙ forgetLabels π) (h₂ : s ⋙ labels π = t ⋙ labels π) : s = t := by
  have h : ∀ j, s.obj j = t.obj j := fun j => Family.ext (Functor.congr_obj h₁ j)
  refine CategoryTheory.Functor.ext h fun i j f => Family.Hom.ext ?_ ?_
  · have := Functor.congr_hom h₁ f
    change (s.map f).base = (forgetLabels π).map (eqToHom _ ≫ t.map f ≫ eqToHom _)
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact this
  · have := Functor.congr_hom h₂ f
    change (labels π).map (s.map f) = (labels π).map (eqToHom _ ≫ t.map f ≫ eqToHom _)
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact this

/-- Every edge is coCartesian over the families without labels. -/
theorem isCoCartesianEdge_forgetLabels (e : (nerve (Family π)) _⦋1⦌) :
    IsCoCartesianEdge (nerveMap (forgetLabels π)) e := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (isCoCartesianEdge_nerveMap_mk₁_iff (forgetLabels π) f).2
    fun z g (w : y.base ⟶ z.base) (hw : f.base ≫ w = g.base) => ?_
  refine ⟨⟨w, g.label * f.label⁻¹, ?_⟩,
    ⟨rfl, Family.Hom.ext hw (inv_mul_cancel_right _ _)⟩, ?_⟩
  · rw [map_mul, map_inv, g.map_label, f.map_label, ← hw, tail_comp, mul_inv_cancel_right]
  · rintro h ⟨rfl, rfl⟩
    exact Family.Hom.ext rfl (mul_inv_cancel_right _ _).symm

/-- If every element of `Γ` has labels, the families with labels are a coCartesian fibration over
those without. -/
theorem isCoCartesianFibration_forgetLabels (hπ : Function.Surjective π) :
    IsCoCartesianFibration (nerveMap (forgetLabels π)) := by
  refine ⟨innerFibration_nerveMap _, fun x f hxf => ?_⟩
  obtain ⟨c, b, w, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain rfl : c = x.base := congrArg (fun s : ComposableArrows (barFunctor Γ).Elements 0 =>
    s.obj 0) hxf
  obtain ⟨e, he⟩ := hπ (tail w)
  exact ⟨ComposableArrows.mk₁ (⟨w, e, he⟩ : x ⟶ ⟨b⟩), ComposableArrows.ext₀ rfl,
    nerveMap_app_mk₁ (forgetLabels π) _, isCoCartesianEdge_forgetLabels _⟩

variable (π) in
/-- The projection to the simplex category. -/
abbrev toBase : Family π ⥤ (DeltaN.{0} 1)ᵒᵖ :=
  forgetLabels π ⋙ CategoryOfElements.π (barFunctor Γ)

/-- Every edge is coCartesian over the simplex category. -/
theorem isCoCartesianEdge_toBase (e : (nerve (Family π)) _⦋1⦌) :
    IsCoCartesianEdge (nerveMap (toBase π)) e :=
  (isCoCartesianEdge_forgetLabels e).comp_of_app (isCoCartesianEdge_nerveMap_π _ _)

/-- The families with labels are a coCartesian fibration over the simplex category. -/
theorem isCoCartesianFibration_toBase (hπ : Function.Surjective π) :
    IsCoCartesianFibration (nerveMap (toBase π)) := by
  refine ⟨innerFibration_nerveMap _, fun x f hxf => ?_⟩
  obtain ⟨e, he, hef, -⟩ := (isCoCartesianFibration_nerveMap_π (barFunctor Γ)).2
    ((nerveMap (forgetLabels π)).app _ x) f hxf
  obtain ⟨e', he', rfl, -⟩ := (isCoCartesianFibration_forgetLabels hπ).2 x e he
  exact ⟨e', he', hef, isCoCartesianEdge_toBase e'⟩

end ComplementaryLemmas.TwistedAction
