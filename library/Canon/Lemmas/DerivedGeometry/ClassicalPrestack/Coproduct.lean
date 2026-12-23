import Canon.DerivedGeometry.ClassicalDeRham

/-!
# Coproducts of prestacks in groupoids

The points of the coproduct are the disjoint union of the points of the summands.  As the
morphisms of a disjoint union of categories in Mathlib grow with the index type, the disjoint
union is made here with morphisms in the universe of the summands.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.coproduct X'`, with
  `DerivedGeometry.ClassicalPrestack.coproductι` and
  `DerivedGeometry.ClassicalPrestack.coproductDesc`.

## Main results

* `DerivedGeometry.ClassicalPrestack.bijective_deRhamMap_coproductι`: the points of its de Rham
  prestack are the disjoint union of those of the summands.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {ι : Type (u + 1)} (X' : ι → ClassicalPrestack k)

/-- A point of a coproduct: a summand and a point of it. -/
structure CoproductPoint where
  /-- The summand. -/
  index : ι
  /-- The point of the summand. -/
  point : (X' index).obj

namespace CoproductPoint

variable {X'}

/-- A morphism of points of a coproduct: they lie in one summand, and it is a morphism there. -/
structure Hom (a b : CoproductPoint X') : Type u where
  /-- The two points lie in one summand. -/
  index_eq : a.index = b.index
  /-- The morphism of the summand. -/
  hom : (index_eq ▸ a.point : (X' b.index).obj) ⟶ b.point

/-- The composite of two morphisms of points of a coproduct. -/
def Hom.comp {a b c : CoproductPoint X'} (φ : Hom a b) (ψ : Hom b c) : Hom a c :=
  match a, b, c, φ, ψ with
  | ⟨i, _⟩, ⟨j, _⟩, ⟨l, _⟩, ⟨h, f⟩, ⟨h', g⟩ => by
    obtain rfl : i = j := h
    obtain rfl : i = l := h'
    exact ⟨rfl, f ≫ g⟩

/-- The morphisms between points of one summand are those of the summand. -/
instance category : Category.{u} (CoproductPoint X') where
  Hom := Hom
  id a := ⟨rfl, 𝟙 a.point⟩
  comp := Hom.comp
  id_comp := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, f⟩
    obtain rfl : i = j := h
    exact congrArg (fun l : x ⟶ y => (⟨rfl, l⟩ : Hom ⟨i, x⟩ ⟨i, y⟩)) (Category.id_comp f)
  comp_id := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, f⟩
    obtain rfl : i = j := h
    exact congrArg (fun l : x ⟶ y => (⟨rfl, l⟩ : Hom ⟨i, x⟩ ⟨i, y⟩)) (Category.comp_id f)
  assoc := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨l, z⟩ ⟨m, w⟩ ⟨h, f⟩ ⟨h', g⟩ ⟨h'', e⟩
    obtain rfl : i = j := h
    obtain rfl : i = l := h'
    obtain rfl : i = m := h''
    exact congrArg (fun l : x ⟶ w => (⟨rfl, l⟩ : Hom ⟨i, x⟩ ⟨i, w⟩)) (Category.assoc f g e)

/-- The summand, as a functor to the coproduct. -/
def incl (i : ι) : (X' i).obj ⥤ CoproductPoint X' where
  obj x := ⟨i, x⟩
  map f := Hom.mk rfl f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The action on morphisms of the functor out of a coproduct given by one on each summand. -/
def descMap {D : Type (u + 1)} [Category.{u} D] (F : ∀ i, (X' i).obj ⥤ D)
    {a b : CoproductPoint X'} (φ : a ⟶ b) : (F a.index).obj a.point ⟶ (F b.index).obj b.point :=
  match a, b, φ with
  | ⟨i, _⟩, ⟨j, _⟩, ⟨h, f⟩ => by
    obtain rfl : i = j := h
    exact (F i).map f

/-- A functor on each summand gives one on the coproduct. -/
def desc {D : Type (u + 1)} [Category.{u} D] (F : ∀ i, (X' i).obj ⥤ D) : CoproductPoint X' ⥤ D where
  obj a := (F a.index).obj a.point
  map {a b} f := descMap F f
  map_id := fun ⟨i, x⟩ => (F i).map_id x
  map_comp := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨l, z⟩ ⟨h, f⟩ ⟨h', g⟩
    obtain rfl : i = j := h
    obtain rfl : i = l := h'
    exact (F i).map_comp f g

end CoproductPoint

open CoproductPoint in
/-- The coproduct of a family of prestacks in groupoids. -/
def coproduct : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (desc fun i => (X' i).p)
  exists_lift := by
    rintro ⟨i, x⟩ S f
    obtain ⟨y, φ, hφ⟩ := (X' i).exists_lift x (f : (X' i).p.obj x ⟶ S)
    exact ⟨(incl i).obj y, (incl i).map φ, IsHomLift.of_fac' (desc fun i => (X' i).p) f _ rfl
      (@IsHomLift.codomain_eq _ _ _ _ (X' i).p _ _ _ _ (f : (X' i).p.obj x ⟶ S) φ hφ)
      (@IsHomLift.fac' _ _ _ _ (X' i).p _ _ _ _ (f : (X' i).p.obj x ⟶ S) φ hφ)⟩
  isStronglyCocartesian {a b} φ :=
    isStronglyCocartesian_of_unique (desc fun i => (X' i).p) φ fun {c} g φ' h => by
      obtain ⟨i, x⟩ := a
      obtain ⟨j, y⟩ := b
      obtain ⟨l, z⟩ := c
      obtain ⟨e, φ⟩ := φ
      obtain ⟨e', φ'⟩ := φ'
      obtain rfl : i = j := e
      obtain rfl : i = l := e'
      have := (X' i).isStronglyCocartesian φ
      have : (X' i).p.IsHomLift ((X' i).p.map φ ≫ g) φ' :=
        (show (X' i).p.map φ' = (X' i).p.map φ ≫ g from h) ▸ IsHomLift.map (X' i).p φ'
      obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := Functor.IsStronglyCocartesian.universal_property (X' i).p
        ((X' i).p.map φ) φ g _ rfl φ'
      refine ⟨(incl i).map χ, ⟨(@IsHomLift.eq_of_isHomLift _ _ _ _ (X' i).p _ _ g χ hχ).symm,
        congrArg (fun ρ : x ⟶ z => (⟨rfl, ρ⟩ : Hom ⟨i, x⟩ ⟨i, z⟩)) hc⟩, ?_⟩
      rintro ⟨e, χ'⟩ ⟨hg, hc'⟩
      refine congrArg (fun ρ : y ⟶ z => (⟨rfl, ρ⟩ : Hom ⟨i, y⟩ ⟨i, z⟩)) (hu χ' ⟨?_, ?_⟩)
      · exact (show (X' i).p.map χ' = g from hg) ▸ IsHomLift.map (X' i).p χ'
      · exact CoproductPoint.Hom.mk.inj hc'

variable {X'}

/-- A summand of a coproduct. -/
def coproductι (i : ι) : (X' i).toBasedCategory ⥤ᵇ (coproduct X').toBasedCategory where
  toFunctor := CoproductPoint.incl i
  w := rfl

/-- Morphisms out of the summands give one out of the coproduct. -/
def coproductDesc {X : ClassicalPrestack k}
    (F : ∀ i, (X' i).toBasedCategory ⥤ᵇ X.toBasedCategory) :
    (coproduct X').toBasedCategory ⥤ᵇ X.toBasedCategory where
  toFunctor := CoproductPoint.desc fun i => (F i).toFunctor
  w := by
    refine CategoryTheory.Functor.ext (fun a => (F a.index).w_obj a.point) ?_
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, f⟩
    obtain rfl : i = j := h
    exact Functor.congr_hom (F _).w f

/-- Every chain of points of a coproduct comes from exactly one summand. -/
theorem bijective_pointsMap_coproductι (n : SimplexCategoryᵒᵖ) :
    Function.Bijective fun p : Σ i, (X' i).points.obj n =>
      (pointsMap (coproductι p.1)).app n p.2 := by
  refine ⟨?_, fun σ => ?_⟩
  · rintro ⟨i, τ⟩ ⟨j, τ'⟩ h
    let τ₁ : ComposableArrows (X' i).obj n.unop.len := τ
    let τ₂ : ComposableArrows (X' j).obj n.unop.len := τ'
    have h' : τ₁ ⋙ CoproductPoint.incl i = τ₂ ⋙ CoproductPoint.incl j := h
    obtain rfl : i = j := congrArg CoproductPoint.index (Functor.congr_obj h' 0)
    have hobj : ∀ a, τ₁.obj a = τ₂.obj a := fun a => by
      have := Functor.congr_obj h' a
      exact eq_of_heq (CoproductPoint.mk.inj this).2
    refine Sigma.ext rfl (heq_of_eq (show τ₁ = τ₂ from ?_))
    refine CategoryTheory.Functor.ext hobj fun a b f => ?_
    have hh := Functor.congr_hom h' f
    have key : ∀ {x x' y y' : (X' i).obj} (hx : x = x') (hy : y' = y) (g : x' ⟶ y'),
        (CoproductPoint.incl i).map (eqToHom hx ≫ g ≫ eqToHom hy) =
          eqToHom (congrArg (CoproductPoint.incl i).obj hx) ≫ (CoproductPoint.incl i).map g ≫
            eqToHom (congrArg (CoproductPoint.incl i).obj hy) := by
      rintro _ _ _ _ rfl rfl g
      simp
    have hh' := hh.trans (key (hobj a) (hobj b).symm (τ₂.map f)).symm
    exact CoproductPoint.Hom.mk.inj hh'
  · let σ' : ComposableArrows (CoproductPoint X') n.unop.len := σ
    have hidx : ∀ a, (σ'.obj a).index = (σ'.obj 0).index := fun a =>
      (CoproductPoint.Hom.index_eq (σ'.map (homOfLE (Fin.zero_le a)))).symm
    obtain ⟨i, hi⟩ : ∃ i, ∀ a, (σ'.obj a).index = i := ⟨_, hidx⟩
    let obj : Fin (n.unop.len + 1) → (X' i).obj := fun a => hi a ▸ (σ'.obj a).point
    have heq : ∀ a, σ'.obj a = ⟨i, obj a⟩ := fun a => by
      simp only [obj]
      generalize σ'.obj a = c, hi a = e
      obtain ⟨c, x⟩ := c
      subst e
      rfl
    let τ : ComposableArrows (X' i).obj n.unop.len :=
      { obj := obj
        map := fun {a b} f => CoproductPoint.Hom.hom (eqToHom (heq a).symm ≫ σ'.map f ≫ eqToHom (heq b))
        map_id := fun a => by
          rw [σ'.map_id, Category.id_comp, eqToHom_trans]
          rfl
        map_comp := fun {a b c} f g => by
          have key : ∀ {x y z : (X' i).obj}
              (p : (⟨i, x⟩ : CoproductPoint X') ⟶ ⟨i, y⟩)
              (q : (⟨i, y⟩ : CoproductPoint X') ⟶ ⟨i, z⟩), CoproductPoint.Hom.hom (p ≫ q) =
                CoproductPoint.Hom.hom p ≫ CoproductPoint.Hom.hom q := by
            rintro x y z ⟨_, p⟩ ⟨_, q⟩
            rfl
          rw [← key, σ'.map_comp]
          have hom_congr : ∀ {x y : (X' i).obj} {p q : (⟨i, x⟩ : CoproductPoint X') ⟶ ⟨i, y⟩},
              p = q → CoproductPoint.Hom.hom p = CoproductPoint.Hom.hom q := by
            rintro x y p q rfl
            rfl
          exact hom_congr (by simp) }
    refine ⟨⟨i, τ⟩, ?_⟩
    show τ ⋙ CoproductPoint.incl i = σ'
    exact CategoryTheory.Functor.ext (fun a => (heq a).symm) fun a b f => rfl

/-- Every chain of points of the de Rham prestack of a coproduct comes from exactly one
summand. -/
theorem bijective_deRhamMap_coproductι (n : SimplexCategoryᵒᵖ) :
    Function.Bijective fun p : Σ i, (deRham (X' i)).points.obj n =>
      (Prestack.Hom.points (deRhamMap (coproductι p.1))).app n p.2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, ⟨x, a⟩, hx⟩ ⟨j, ⟨y, b⟩, hy⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (congrArg Subtype.val h)
    obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.1
      ((bijective_pointsMap_coproductι n).1 (a₁ := ⟨i, x⟩) (a₂ := ⟨j, y⟩) h₁)
    obtain rfl := eq_of_heq h₃
    obtain rfl : a = b := h₂
    rfl
  · rintro ⟨⟨x, a⟩, hx⟩
    obtain ⟨⟨i, x'⟩, rfl⟩ := (bijective_pointsMap_coproductι (X' := X') n).2 x
    refine ⟨⟨i, (x', a), ?_⟩, rfl⟩
    change (X' i).pointsProjection.app n x' = (animatedAlgebras.reducedPiZero k).app n a
    rw [← pointsMap_pointsProjection (coproductι i), NatTrans.comp_app_apply]
    exact hx

end DerivedGeometry.ClassicalPrestack

end
