import Canon.CategoryTheory.Enriched.CompactProjective.Cocontinuous
import Canon.CategoryTheory.Enriched.Representable
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Compact projective objects of an ordinary category

An ordinary category is a category enriched over types. The enriched hom-functor out of an object
preserves small weighted colimits exactly if the ordinary hom-functor preserves small colimits.
-/

universe w u

open CategoryTheory MonoidalCategory Limits Opposite

namespace ComplementaryLemmas.CompactProjective

attribute [local instance] MonoidalClosed.enrichedCategorySelf
attribute [local instance 10] enrichedCategoryTypeOfCategory

/-- The value of an element of the internal hom of types. -/
abbrev ev {X Y : Type w} (f : (ihom X).obj Y) (x : X) : Y :=
  TypeCat.homEquiv (X := X) (Y := Y) f x

/-- The element of the internal hom of types that a function gives. -/
abbrev lam {X Y : Type w} (f : X → Y) : (ihom X).obj Y := TypeCat.homEquiv.symm f

/-- Elements of the internal hom of types are determined by their values. -/
theorem ihom_ext {X Y : Type w} {f g : (ihom X).obj Y} (h : ∀ x, ev f x = ev g x) : f = g :=
  TypeCat.homEquiv.injective (funext h)

section Elements

variable {D : Type w} [EnrichedCategory (Type w) D] (W : EnrichedFunctor (Type w) Dᵒᵖ (Type w))

/-- An element of a weight. -/
structure Element where
  /-- The object. -/
  obj : D
  /-- The element of the weight at this object. -/
  elt : W.obj (op obj)

attribute [local instance] categoryOfEnrichedCategoryType in
instance : Category.{w} (Element W) where
  Hom a b := {f : a.obj ⟶ b.obj // ev (W.map (op b.obj) (op a.obj) f) b.elt = a.elt}
  id a := ⟨𝟙 a.obj, congrArg (fun g => ev (g PUnit.unit) a.elt) (W.map_id (op a.obj))⟩
  comp {a b c} f g := ⟨f.1 ≫ g.1,
    (congrArg (fun h => ev (h (g.1, f.1)) c.elt)
      (W.map_comp (op c.obj) (op b.obj) (op a.obj))).trans
      ((congrArg (ev (W.map (op b.obj) (op a.obj) f.1)) g.2).trans f.2)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable {W} {X : Type u} [Category.{w} X] {F : EnrichedFunctor (Type w) D X}

variable (F) in
/-- The diagram over the elements of a weight. -/
def elementDiagram : Element W ⥤ X where
  obj a := F.obj a.obj
  map f := F.map _ _ f.1
  map_id a := congrArg (fun g => g PUnit.unit) (F.map_id a.obj)
  map_comp f g := congrArg (fun h => h (f.1, g.1)) (F.map_comp _ _ _)

/-- A cocone with a weight as a cocone over the elements of the weight. -/
def elementCocone (c : Enriched.WeightedCocone W F) : Cocone (elementDiagram F (W := W)) where
  pt := c.pt
  ι := {
    app a := c.ι a.obj a.elt
    naturality a b f := by
      refine Eq.trans ?_ (Category.comp_id _).symm
      refine (congrArg (fun h => h (f.1, b.elt)) (c.naturality a.obj b.obj)).symm.trans ?_
      exact congrArg (c.ι a.obj) f.2 }

/-- A weighted colimit is a colimit over the elements of the weight. -/
theorem nonempty_isColimit_elementCocone {c : Enriched.WeightedCocone W F} (hc : c.IsColimit) :
    Nonempty (IsColimit (elementCocone c)) := by
  refine ⟨IsColimit.ofExistsUnique fun s => ?_⟩
  obtain ⟨g, hg, hu⟩ := hc PUnit s.pt (fun d => ↾fun p => s.ι.app ⟨d, p.1⟩) fun d d' => by
    ext ⟨f, w, _⟩
    exact (s.w (j := ⟨d', w⟩) (j' := ⟨d, ev (W.map (op d') (op d) f) w⟩) ⟨f, rfl⟩).symm
  refine ⟨g PUnit.unit, fun a => congrArg (fun h => h (a.elt, PUnit.unit)) (hg a.obj),
    fun g' hg' => ?_⟩
  refine congrArg (fun h => h PUnit.unit) (hu (↾fun _ => g') fun d => ?_)
  ext ⟨w, _⟩
  exact hg' ⟨d, w⟩

/-- If the hom-functor out of `x` keeps the colimit over the elements of the weight, the enriched
hom-functor keeps the weighted colimit. -/
theorem isColimit_map_of_isColimit {x : X} {c : Enriched.WeightedCocone W F}
    (hc : IsColimit ((coyoneda.obj (op x)).mapCocone (elementCocone c))) :
    (c.map (closedEnrichedCoyoneda (Type w) x)).IsColimit := by
  intro A n ν hν
  have hν' (d d' : D) (f : d ⟶[Type w] d') (y : W.obj (op d')) (a : A) (p : x ⟶ F.obj d) :
      ev (ν d (ev (W.map (op d') (op d) f) y, a)) p = ev (ν d' (y, a)) (p ≫ F.map d d' f) :=
    congrArg (fun h => ev (h (f, y, a)) p) (hν d d')
  let s (a : A) : Cocone (elementDiagram F (W := W) ⋙ coyoneda.obj (op x)) := {
    pt := n
    ι := {
      app b := ↾fun p => ev (ν b.obj (b.elt, a)) p
      naturality b b' f := by
        ext p
        refine (hν' _ _ f.1 b'.elt a p).symm.trans ?_
        exact congrArg (fun y => ev (ν b.obj (y, a)) p) f.2 } }
  refine ⟨↾fun a => lam fun p => hc.desc (s a) p, fun d => ?_, fun g hg => ?_⟩
  · ext ⟨y, a⟩
    refine ihom_ext fun p => ?_
    exact ConcreteCategory.congr_hom (hc.fac (s a) ⟨d, y⟩) p
  · ext a
    refine ihom_ext fun p => ?_
    refine ConcreteCategory.congr_hom (hc.uniq (s a) (↾fun p => ev (g a) p) fun b => ?_) p
    ext p
    exact congrArg (fun h => ev (h (b.elt, a)) p) (hg b.obj)

end Elements

section Conical

variable {J : Type w} [Category.{w} J] {X : Type u} [Category.{w} X]

variable (J) in
/-- The weight with one element at each object. -/
def pointWeight : EnrichedFunctor (Type w) Jᵒᵖ (Type w) where
  obj _ := PUnit
  map _ _ := ↾fun _ => lam fun _ => PUnit.unit
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- A functor as an enriched functor. -/
def typeFunctor (K : J ⥤ X) : EnrichedFunctor (Type w) J X where
  obj := K.obj
  map _ _ := ↾K.map
  map_id j := by
    ext
    exact K.map_id j
  map_comp _ _ _ := by
    ext ⟨f, g⟩
    exact K.map_comp f g

/-- A cocone as a weighted cocone. -/
def pointCocone {K : J ⥤ X} (c : Cocone K) :
    Enriched.WeightedCocone (pointWeight J) (typeFunctor K) where
  pt := c.pt
  ι j := ↾fun _ => c.ι.app j
  naturality j j' := by
    ext ⟨f, _⟩
    exact (c.w f).symm

/-- A colimit is a weighted colimit. -/
theorem isColimit_pointCocone {K : J ⥤ X} {c : Cocone K} (hc : IsColimit c) :
    (pointCocone c).IsColimit := by
  intro A n ν hν
  let s (a : A) : Cocone K := {
    pt := n
    ι := {
      app j := ν j (PUnit.unit, a)
      naturality j j' f := (congrArg (fun h => h (f, PUnit.unit, a)) (hν j j')).symm.trans
        (Category.comp_id _).symm } }
  refine ⟨↾fun a => hc.desc (s a), fun j => ?_, fun g hg => ?_⟩
  · ext ⟨_, a⟩
    exact hc.fac (s a) j
  · ext a
    exact hc.uniq (s a) (g a) fun j => congrArg (fun h => h (PUnit.unit, a)) (hg j)

/-- If the enriched hom-functor keeps a colimit, so does the hom-functor. -/
theorem nonempty_isColimit_mapCocone {K : J ⥤ X} {c : Cocone K} {x : X}
    (hc : ((pointCocone c).map (closedEnrichedCoyoneda (Type w) x)).IsColimit) :
    Nonempty (IsColimit ((coyoneda.obj (op x)).mapCocone c)) := by
  refine ⟨IsColimit.ofExistsUnique fun s => ?_⟩
  obtain ⟨g, hg, hu⟩ := hc PUnit s.pt (fun j => ↾fun _ => s.ι.app j) fun j j' => by
    ext ⟨f, _⟩
    exact (s.w f).symm
  refine ⟨g PUnit.unit, fun j => congrArg (fun h => h (PUnit.unit, PUnit.unit)) (hg j),
    fun g' hg' => ?_⟩
  refine congrArg (fun h => h PUnit.unit) (hu (↾fun _ => g') fun j => ?_)
  ext
  exact hg' j

end Conical

/-- The enriched hom-functor out of an object `x` of an ordinary category, as a category enriched
over types, preserves small weighted colimits exactly if the ordinary hom-functor out of `x`
preserves small colimits. -/
theorem preservesWeightedColimits_iff_preservesColimits {X : Type u} [Category.{w} X] (x : X) :
    PreservesWeightedColimits (closedEnrichedCoyoneda (Type w) x) ↔
      PreservesColimitsOfSize.{w, w} (coyoneda.obj (op x)) :=
  ⟨fun h => ⟨⟨⟨fun hc => nonempty_isColimit_mapCocone (h _ _ _ _ (isColimit_pointCocone hc))⟩⟩⟩,
    fun _ _ _ _ _ _ hc => isColimit_map_of_isColimit
      (isColimitOfPreserves _ (nonempty_isColimit_elementCocone hc).some)⟩

end ComplementaryLemmas.CompactProjective
