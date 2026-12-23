import Canon.Lemmas.InfinityCat.OrderedElements
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowNerve

/-!
# Maps from the twisted arrows of a category to ordered elements

Let `F` be a functor from a category `B` to partial orders, and let `s x` be an element of `F x` for
every object `x`, such that `s x ≤ F u (s x')` for every morphism `u : x' ⟶ x`.  The elements
`F f (s x)` for the morphisms `f : x ⟶ y` then form a map from the twisted arrows of `B` to the
ordered elements of `F`.  These are the maps over the targets for which composition at the target is
coCartesian.

## Main results

* `ComplementaryLemmas.OrderedTwistedArrows.map`: the map of such a family of elements.
* `ComplementaryLemmas.OrderedTwistedArrows.exists_elements`: every such map comes from a family.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace ComplementaryLemmas.OrderedTwistedArrows

variable {B : Type u} [Category.{0} B] {F : B ⥤ PartOrd.{u}}

/-- The part between the sources of the morphism of twisted arrows that composes `f` with `u` and
`v` is `u`. -/
theorem sourceEdge_mk₃ {x' x y y' : B} (u : x' ⟶ x) (f : x ⟶ y) (v : y ⟶ y') :
    opObjEquiv ((twistedDiagonal (nerve B) ≫ fst _ _).app (op ⦋1⦌)
      (show (edgewiseSubdivision.obj (nerve B)) _⦋1⦌ from ComposableArrows.mk₃ u f v)) =
      ComposableArrows.mk₁ u :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Identities act trivially. -/
theorem map_id_apply {x : B} (a : F.obj x) : F.map (𝟙 x) a = a := by
  rw [F.map_id]
  rfl

section Map

variable (s : ∀ x, F.obj x) (hs : ∀ {x' x : B} (u : x' ⟶ x), s x ≤ F.map u (s x'))

/-- The functor on the twisted arrows with the values `F f (s x)`. -/
def functor : TwistedArrow B ⥤ OrderedElements F where
  obj x := ⟨x.1.2, F.map (show x.1.1.unop ⟶ x.1.2 from x.2) (s x.1.1.unop)⟩
  map {x y} g := ⟨g.1.2, by
    have h : g.1.1.unop ≫ (show x.1.1.unop ⟶ x.1.2 from x.2) ≫ g.1.2 =
      (show y.1.1.unop ⟶ y.1.2 from y.2) := g.2
    rw [OrderedElements.map_map_apply, ← h, ← OrderedElements.map_map_apply _ g.1.1.unop]
    exact (F.map _).hom.monotone (hs _)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map of a family of elements `s x ≤ F u (s x')`. -/
def map : edgewiseSubdivision.obj (nerve B) ⟶ nerve (OrderedElements F) :=
  SatakeTheory.twistedChains B ≫ nerveMap (functor s hs)

/-- The map lies over the targets. -/
theorem map_comp_proj :
    map s hs ≫ nerveMap (OrderedElements.π F) = twistedDiagonal _ ≫ snd _ _ :=
  rfl

/-- The value at an identity. -/
theorem map_app_mk₁_id (x : B) : (map s hs).app (op ⦋0⦌) (ComposableArrows.mk₁ (𝟙 x)) =
    ComposableArrows.mk₀ (⟨x, s x⟩ : OrderedElements F) :=
  ComposableArrows.ext₀ (congrArg (OrderedElements.mk x) (map_id_apply _))

/-- The map is coCartesian on a morphism of twisted arrows whose part `u` between the sources has
`s x = F u (s x')`. -/
theorem isCoCartesianEdge_map {x' x y y' : B} (u : x' ⟶ x) (f : x ⟶ y) (v : y ⟶ y')
    (hu : s x = F.map u (s x')) : IsCoCartesianEdge (nerveMap (OrderedElements.π F))
      ((map s hs).app (op ⦋1⦌) (ComposableArrows.mk₃ u f v)) := by
  have h : F.map v (F.map f (s x)) = F.map (u ≫ f ≫ v) (s x') := by
    rw [OrderedElements.map_map_apply, ← OrderedElements.map_map_apply _ u, ← hu]
  let k : (⟨y, F.map f (s x)⟩ : OrderedElements F) ⟶ ⟨y', F.map (u ≫ f ≫ v) (s x')⟩ := ⟨v, h.le⟩
  have e : (map s hs).app (op ⦋1⦌) (ComposableArrows.mk₃ u f v) = ComposableArrows.mk₁ k :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (IsCoCartesianEdge _) e).mpr ((OrderedElements.isCoCartesianEdge_iff F k).2 h)

end Map

/-- A map over the targets is given by elements over the targets of the arrows, which grow when an
arrow is composed on both sides, and stay the same on the coCartesian edges. -/
theorem exists_values {K : edgewiseSubdivision.obj (nerve B) ⟶ nerve (OrderedElements F)}
    (hK : K ≫ nerveMap (OrderedElements.π F) = twistedDiagonal _ ≫ snd _ _) :
    ∃ t : ∀ {x y : B}, (x ⟶ y) → F.obj y,
      (∀ {x y : B} (f : x ⟶ y), K.app (op ⦋0⦌) (ComposableArrows.mk₁ f) =
        ComposableArrows.mk₀ (⟨y, t f⟩ : OrderedElements F)) ∧
      ∀ {x' x y y' : B} (u : x' ⟶ x) (f : x ⟶ y) (v : y ⟶ y'), F.map v (t f) ≤ t (u ≫ f ≫ v) ∧
        (IsCoCartesianEdge (nerveMap (OrderedElements.π F))
          (K.app (op ⦋1⦌) (ComposableArrows.mk₃ u f v)) → F.map v (t f) = t (u ≫ f ≫ v)) := by
  have hv : ∀ {x y : B} (f : x ⟶ y), ∃ t : F.obj y, K.app (op ⦋0⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₀ (⟨y, t⟩ : OrderedElements F) := fun {x y} f => by
    obtain ⟨⟨c, t⟩, ht⟩ := ComposableArrows.mk₀_surjective
      (K.app (op ⦋0⦌) (ComposableArrows.mk₁ f))
    have hc : c = y := by
      have h := congrFun (congrArg (fun φ : edgewiseSubdivision.obj (nerve B) ⟶ nerve B =>
        ⇑(φ.app (op ⦋0⦌))) hK) (ComposableArrows.mk₁ f)
      have h' : ComposableArrows.mk₀ c = ComposableArrows.mk₀ y :=
        ((congrArg ((nerveMap (OrderedElements.π F)).app (op ⦋0⦌)) ht).trans
          (ComposableArrows.ext₀ rfl)).symm.trans (h.trans (ComposableArrows.ext₀ rfl))
      exact congrArg (fun s : ComposableArrows B 0 => s.obj 0) h'
    subst hc
    exact ⟨t, ht⟩
  choose t ht using @hv
  refine ⟨@t, @ht, fun {x' x y y'} u f v => ?_⟩
  have key : ∀ (a b : OrderedElements F) (k : a ⟶ b),
      K.app (op ⦋1⦌) (ComposableArrows.mk₃ u f v) = ComposableArrows.mk₁ k → a = ⟨y, t f⟩ →
        b = ⟨y', t (u ≫ f ≫ v)⟩ → F.map v (t f) ≤ t (u ≫ f ≫ v) ∧
          (IsCoCartesianEdge (nerveMap (OrderedElements.π F))
            (K.app (op ⦋1⦌) (ComposableArrows.mk₃ u f v)) → F.map v (t f) = t (u ≫ f ≫ v)) := by
    rintro a b k hk rfl rfl
    have hg : k.1 = v := by
      have h := congrFun (congrArg (fun φ : edgewiseSubdivision.obj (nerve B) ⟶ nerve B =>
        ⇑(φ.app (op ⦋1⦌))) hK) (ComposableArrows.mk₃ u f v)
      have h' : ComposableArrows.mk₁ k.1 = ComposableArrows.mk₁ v :=
        ((congrArg ((nerveMap (OrderedElements.π F)).app (op ⦋1⦌)) hk).trans
          (nerveMap_app_mk₁ _ _)).symm.trans (h.trans
            (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
      exact eq_of_heq (congr_arg_heq (fun s => ComposableArrows.hom s) h')
    have hg' : F.map k.1 (t f) = F.map v (t f) := by rw [hg]
    exact ⟨hg'.symm.le.trans k.2, fun hco =>
      hg'.symm.trans ((OrderedElements.isCoCartesianEdge_iff F k).1 (hk ▸ hco))⟩
  obtain ⟨a, b, k, hk⟩ := ComposableArrows.mk₁_surjective
    (K.app (op ⦋1⦌) (ComposableArrows.mk₃ u f v))
  refine key a b k hk ?_ ?_
  · have e : ComposableArrows.mk₁ f = (edgewiseSubdivision.obj (nerve B)).map
        (SimplexCategory.δ (1 : Fin 2)).op (ComposableArrows.mk₃ u f v) :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg (fun s : ComposableArrows (OrderedElements F) 0 => s.obj 0)
      ((ht f).symm.trans ((congrArg (K.app (op ⦋0⦌)) e).trans
        ((NatTrans.naturality_apply K (SimplexCategory.δ (1 : Fin 2)).op _).trans
          (congrArg ((nerve _).map (SimplexCategory.δ (1 : Fin 2)).op) hk)))) :).symm
  · have e : ComposableArrows.mk₁ (u ≫ f ≫ v) = (edgewiseSubdivision.obj (nerve B)).map
        (SimplexCategory.δ (0 : Fin 2)).op (ComposableArrows.mk₃ u f v) :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg (fun s : ComposableArrows (OrderedElements F) 0 => s.obj 0)
      ((ht (u ≫ f ≫ v)).symm.trans ((congrArg (K.app (op ⦋0⦌)) e).trans
        ((NatTrans.naturality_apply K (SimplexCategory.δ (0 : Fin 2)).op _).trans
          (congrArg ((nerve _).map (SimplexCategory.δ (0 : Fin 2)).op) hk)))) :).symm

/-- A map over the targets that is coCartesian on composition at the target comes from a family of
elements `s x ≤ F u (s x')`. -/
theorem exists_elements {K : edgewiseSubdivision.obj (nerve B) ⟶ nerve (OrderedElements F)}
    (hK : K ≫ nerveMap (OrderedElements.π F) = twistedDiagonal _ ≫ snd _ _)
    (hK' : ∀ {x y : B} (f : x ⟶ y), IsCoCartesianEdge (nerveMap (OrderedElements.π F))
      (K.app (op ⦋1⦌) (ComposableArrows.mk₃ (𝟙 x) (𝟙 x) f))) :
    ∃ s : ∀ x, F.obj x,
      (∀ x : B, K.app (op ⦋0⦌) (ComposableArrows.mk₁ (𝟙 x)) =
        ComposableArrows.mk₀ (⟨x, s x⟩ : OrderedElements F)) ∧
      ∀ {x' x : B} (u : x' ⟶ x), s x ≤ F.map u (s x') ∧
        (IsCoCartesianEdge (nerveMap (OrderedElements.π F))
          (K.app (op ⦋1⦌) (ComposableArrows.mk₃ u (𝟙 x) (𝟙 x))) → s x = F.map u (s x')) := by
  obtain ⟨t, ht, hmap⟩ := exists_values hK
  have hpush : ∀ {x y : B} (f : x ⟶ y), F.map f (t (𝟙 x)) = t f := fun {x y} f => by
    rw [(hmap (𝟙 x) (𝟙 x) f).2 (hK' f), Category.id_comp, Category.id_comp]
  refine ⟨fun x => t (𝟙 x), fun x => ht (𝟙 x), fun {x' x} u => ?_⟩
  have h := hmap u (𝟙 x) (𝟙 x)
  rwa [map_id_apply, Category.comp_id, Category.comp_id, ← hpush u] at h

end ComplementaryLemmas.OrderedTwistedArrows
