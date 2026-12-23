/-
Finite semisimple categories with dual number coefficients for natural transformations.
-/
import Canon.Lemmas.Bicategory.DualNumbers

/-!
# Finite semisimple categories with dual number coefficients

Let the natural transformations between linear functors of finite semisimple categories have dual
number coefficients.  A deformation of a separable monad is a coboundary, so separable monads split
as before.  Adjoints, direct sums and the one class of simple objects are the old ones too, but the
categories of functors are no longer semisimple.

## Main results

* `CategoryTheory.Bicategory.DualNumberBicat.exists_monadSplitting`
* `CategoryTheory.Bicategory.DualNumberBicat.finite_equivalenceClasses`
* `CategoryTheory.Bicategory.DualNumberBicat.not_isPresemisimple_hom`
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple CategoryTheory.Bicategory

universe v u

namespace CategoryTheory.FinSemisimpleLinCat

section Monad

variable {K : Type*} [Category K] (T : Monad K)
  (δ : T.toFunctor ⟶ T.toFunctor ⋙ T.toFunctor) (f : T.toFunctor ⋙ T.toFunctor ⟶ T.toFunctor)
  (v : 𝟭 K ⟶ T.toFunctor)

/-- The 2-cochain `f` is the coboundary of this transformation. -/
@[simps]
def primitive : T.toFunctor ⟶ T.toFunctor where
  app X := T.η.app (T.obj X) ≫ δ.app (T.obj X) ≫ T.map (f.app X) ≫ T.μ.app X
  naturality X Y g := by
    have h₁ : T.map g ≫ T.η.app (T.obj Y) = T.η.app (T.obj X) ≫ T.map (T.map g) :=
      T.η.naturality (T.map g)
    have h₂ : T.map (T.map g) ≫ δ.app (T.obj Y) = δ.app (T.obj X) ≫ T.map (T.map (T.map g)) :=
      δ.naturality (T.map g)
    have h₃ : T.map (T.map g) ≫ f.app Y = f.app X ≫ T.map g := f.naturality g
    have h₄ : T.map (T.map g) ≫ T.μ.app Y = T.μ.app X ≫ T.map g := T.μ.naturality g
    rw [reassoc_of% h₁, reassoc_of% h₂, ← T.map_comp_assoc, h₃, T.map_comp_assoc, h₄]
    simp only [Category.assoc]

variable (hright : ∀ X, T.μ.app X ≫ δ.app X = δ.app (T.obj X) ≫ T.map (T.μ.app X))
  (hleft : ∀ X, T.μ.app X ≫ δ.app X = T.map (δ.app X) ≫ T.μ.app (T.obj X))
  (hsec : ∀ X, δ.app X ≫ T.μ.app X = 𝟙 _)

include hright hsec in
theorem unit_section (X : K) :
    T.η.app (T.obj X) ≫ δ.app (T.obj X) ≫ T.map (T.μ.app X) ≫ T.μ.app X = 𝟙 _ := by
  rw [← reassoc_of% hright X, hsec, Category.comp_id]
  exact T.left_unit X

variable [Preadditive K] [T.toFunctor.Additive]
  (hf : ∀ X, T.map (f.app X) ≫ T.μ.app X + T.map (T.μ.app X) ≫ f.app X =
    f.app (T.obj X) ≫ T.μ.app X + T.μ.app (T.obj X) ≫ f.app X)
  (hv : ∀ X, T.map (v.app X) ≫ T.μ.app X + T.map (T.η.app X) ≫ f.app X = 0)

include hright hleft hsec hf in
/-- A deformation `f` of the multiplication of a separable monad is a coboundary. -/
theorem mul_primitive (X : K) :
    T.μ.app X ≫ (primitive T δ f).app X + f.app X =
      (primitive T δ f).app (T.obj X) ≫ T.μ.app X +
        T.map ((primitive T δ f).app X) ≫ T.μ.app X := by
  have hη : T.μ.app X ≫ T.η.app (T.obj X) = T.η.app (T.obj (T.obj X)) ≫ T.map (T.μ.app X) :=
    T.η.naturality (T.μ.app X)
  have hδ : T.map (T.μ.app X) ≫ δ.app (T.obj X) =
      δ.app (T.obj (T.obj X)) ≫ T.map (T.map (T.μ.app X)) := δ.naturality (T.μ.app X)
  have hη' : f.app X ≫ T.η.app (T.obj X) = T.η.app (T.obj (T.obj X)) ≫ T.map (f.app X) :=
    T.η.naturality (f.app X)
  have hδ' : T.map (f.app X) ≫ δ.app (T.obj X) =
      δ.app (T.obj (T.obj X)) ≫ T.map (T.map (f.app X)) := δ.naturality (f.app X)
  have hμ' : T.map (T.map (f.app X)) ≫ T.μ.app (T.obj X) =
      T.μ.app (T.obj (T.obj X)) ≫ T.map (f.app X) := T.μ.naturality (f.app X)
  have hu : ∀ Y, T.map (T.η.app Y) ≫ T.μ.app Y = 𝟙 _ := T.right_unit
  have hu' : ∀ Y, T.η.app (T.obj Y) ≫ T.μ.app Y = 𝟙 _ := T.left_unit
  have h₁ : T.μ.app X ≫ (primitive T δ f).app X =
      T.η.app (T.obj (T.obj X)) ≫ δ.app (T.obj (T.obj X)) ≫
        T.map (T.map (T.μ.app X) ≫ f.app X) ≫ T.μ.app X := by
    rw [primitive_app, reassoc_of% hη, reassoc_of% hδ, T.map_comp_assoc]
  have h₂ : f.app X = T.η.app (T.obj (T.obj X)) ≫ δ.app (T.obj (T.obj X)) ≫
      T.map (T.map (f.app X) ≫ T.μ.app X) ≫ T.μ.app X := by
    rw [T.map_comp_assoc, ← reassoc_of% hδ', ← reassoc_of% hη',
      unit_section T δ hright hsec]
    exact (Category.comp_id _).symm
  have h₃ : (primitive T δ f).app (T.obj X) ≫ T.μ.app X =
      T.η.app (T.obj (T.obj X)) ≫ δ.app (T.obj (T.obj X)) ≫
        T.map (f.app (T.obj X) ≫ T.μ.app X) ≫ T.μ.app X := by
    rw [primitive_app, T.map_comp_assoc, T.assoc]
    simp only [Category.assoc]
  have h₄ : T.map ((primitive T δ f).app X) ≫ T.μ.app X =
      T.η.app (T.obj (T.obj X)) ≫ δ.app (T.obj (T.obj X)) ≫
        T.map (T.μ.app (T.obj X) ≫ f.app X) ≫ T.μ.app X := by
    rw [primitive_app, T.map_comp_assoc (T.μ.app (T.obj X)), ← reassoc_of% hright (T.obj X),
      reassoc_of% hu' (T.obj X)]
    simp only [Functor.map_comp, Category.assoc]
    rw [T.assoc, reassoc_of% hμ', ← reassoc_of% hleft (T.obj X), reassoc_of% hu (T.obj X)]
  rw [h₁, h₃, h₄]
  refine (congrArg (fun t : T.obj (T.obj X) ⟶ T.obj X => _ + t) h₂).trans ?_
  simp only [← Preadditive.comp_add, ← Preadditive.add_comp, ← Functor.map_add]
  rw [add_comm (T.map (T.μ.app X) ≫ f.app X), hf]

include hright hsec hv in
/-- The deformation of the unit is the one that belongs to it. -/
theorem unit_primitive (X : K) : T.η.app X ≫ (primitive T δ f).app X + v.app X = 0 := by
  have hη : T.η.app X ≫ T.η.app (T.obj X) = T.η.app X ≫ T.map (T.η.app X) :=
    T.η.naturality (T.η.app X)
  have hδ : T.map (T.η.app X) ≫ δ.app (T.obj X) = δ.app X ≫ T.map (T.map (T.η.app X)) :=
    δ.naturality (T.η.app X)
  have hη' : v.app X ≫ T.η.app (T.obj X) = T.η.app X ≫ T.map (v.app X) := T.η.naturality (v.app X)
  have hδ' : T.map (v.app X) ≫ δ.app (T.obj X) = δ.app X ≫ T.map (T.map (v.app X)) :=
    δ.naturality (v.app X)
  have h₁ : T.η.app X ≫ (primitive T δ f).app X =
      T.η.app X ≫ δ.app X ≫ T.map (T.map (T.η.app X) ≫ f.app X) ≫ T.μ.app X := by
    rw [primitive_app, reassoc_of% hη, reassoc_of% hδ, T.map_comp_assoc]
  have h₂ : v.app X = T.η.app X ≫ δ.app X ≫ T.map (T.map (v.app X) ≫ T.μ.app X) ≫ T.μ.app X := by
    rw [T.map_comp_assoc, ← reassoc_of% hδ', ← reassoc_of% hη',
      unit_section T δ hright hsec]
    exact (Category.comp_id _).symm
  rw [h₁]
  refine (congrArg (_ + ·) h₂).trans ?_
  simp only [← Preadditive.comp_add, ← Preadditive.add_comp, ← Functor.map_add]
  rw [add_comm (T.map (T.η.app X) ≫ f.app X), hv, T.map_zero, zero_comp, comp_zero, comp_zero]

end Monad

end CategoryTheory.FinSemisimpleLinCat

namespace CategoryTheory.Bicategory.DualNumberBicat

open FinSemisimpleLinCat DualNumberCat

attribute [local instance] FinSemisimpleLinCat.isLocallyAdditive
  FinSemisimpleLinCat.locallyLinear

attribute [local instance] reMonObj

variable {k : Type v} [Field k] [IsAlgClosed k]

/-- With dual number coefficients the separable monads on finite semisimple categories split. -/
theorem exists_monadSplitting (a : DualNumberBicat (FinSemisimpleLinCat.{v, v, v + 1} k))
    (p : a ⟶ a) [MonObj p] (hp : IsSeparableMonad p) :
    ∃ (b : DualNumberBicat (FinSemisimpleLinCat.{v, v, v + 1} k)) (l : a ⟶ b) (r : b ⟶ a)
      (S : MonadSplitting p l r), IsSplitEpi S.adj.counit := by
  obtain ⟨b, l, r, S, ⟨⟨s, hs⟩⟩⟩ :=
    FinSemisimpleLinCat.exists_monadSplitting.{v, v, v + 1} a.as p.as (isSeparableMonad_re p hp)
  obtain ⟨c, h₁, h₂, h₃⟩ := isSeparableMonad_re p hp
  let T := toMonad p.as
  let δ : T.toFunctor ⟶ T.toFunctor ⋙ T.toFunctor := separabilityNatTrans c
  let f : p.as ≫ p.as ⟶ p.as := Hom.eps (monadMul p)
  let v : 𝟙 a.as ⟶ p.as := Hom.eps (monadUnit p)
  let f' : T.toFunctor ⋙ T.toFunctor ⟶ T.toFunctor := f
  let v' : 𝟭 a.as.carrier ⟶ T.toFunctor := v
  have hright : ∀ X, T.μ.app X ≫ δ.app X = δ.app (T.obj X) ≫ T.map (T.μ.app X) :=
    separabilityNatTrans_right c h₁
  have hleft : ∀ X, T.μ.app X ≫ δ.app X = T.map (δ.app X) ≫ T.μ.app (T.obj X) :=
    separabilityNatTrans_left c h₂
  have hsec : ∀ X, δ.app X ≫ T.μ.app X = 𝟙 _ := separabilityNatTrans_section c h₃
  have hf : ∀ X, T.map (f'.app X) ≫ T.μ.app X + T.map (T.μ.app X) ≫ f'.app X =
      f'.app (T.obj X) ≫ T.μ.app X + T.μ.app (T.obj X) ≫ f'.app X := fun X => by
    have h : T.map (T.μ.app X) ≫ f'.app X + T.map (f'.app X) ≫ T.μ.app X =
        𝟙 (T.obj (T.obj (T.obj X))) ≫
          (T.μ.app (T.obj X) ≫ f'.app X + f'.app (T.obj X) ≫ T.μ.app X) +
          (0 : T.obj (T.obj (T.obj X)) ⟶ T.obj (T.obj (T.obj X))) ≫ T.μ.app (T.obj X) ≫ T.μ.app X :=
      app_eq_of_eq (congrArg Hom.eps (MonObj.mul_assoc p)) X
    rw [Category.id_comp, zero_comp, add_zero] at h
    rw [add_comm, h, add_comm]
  have hv : ∀ X, T.map (v'.app X) ≫ T.μ.app X + T.map (T.η.app X) ≫ f'.app X = 0 := fun X => by
    have h : T.map (T.η.app X) ≫ f'.app X + T.map (v'.app X) ≫ T.μ.app X = 0 :=
      app_eq_of_eq (congrArg Hom.eps (MonObj.one_mul p)) X
    rw [add_comm, h]
  let φ : p.as ⟶ p.as := ofNatTrans (primitive T δ f')
  have hmul : monadMul p.as ≫ φ + f = p.as ◁ φ ≫ monadMul p.as + φ ▷ p.as ≫ monadMul p.as :=
    hom₂_ext fun X => mul_primitive T δ f' hright hleft hsec hf X
  have hunit : monadUnit p.as ≫ φ + v = 0 :=
    hom₂_ext fun X => unit_primitive T δ f' v' hright hsec hv X
  refine ⟨⟨b⟩, ⟨l⟩, ⟨r⟩, monadSplitting S (-φ) ?_ ?_, ⟨⟨ofHom s, hom_ext hs ?_⟩⟩⟩
  · rw [whiskerLeft_neg, neg_whiskerRight, Preadditive.comp_neg, Preadditive.neg_comp,
      Preadditive.neg_comp, eq_sub_of_add_eq hmul]
    abel
  · rw [Preadditive.comp_neg]
    exact neg_eq_of_add_eq_zero_right hunit
  · change s ≫ 0 + 0 ≫ S.adj.counit = 0
    rw [comp_zero, zero_comp, add_zero]

/-- With dual number coefficients there is still at most one class of simple objects. -/
theorem finite_equivalenceClasses :
    Finite (Quot fun X Y : {X : DualNumberBicat (FinSemisimpleLinCat.{v, v, v + 1} k) //
      Simple (𝟙 X)} => Nonempty (Bicategory.Equivalence X.1 Y.1)) := by
  refine @Finite.of_subsingleton _ ⟨fun x y => ?_⟩
  induction x using Quot.ind with | mk X => ?_
  induction y using Quot.ind with | mk Y => ?_
  have := simple_as (C := X.1.as ⟶ X.1.as) X.2
  have := simple_as (C := Y.1.as ⟶ Y.1.as) Y.2
  exact Quot.sound (nonempty_equivalence_of_simple_id.map equivalence)

variable (k) in
/-- With dual number coefficients not every category of functors is semisimple. -/
theorem not_isPresemisimple_hom :
    ∃ a : DualNumberBicat (FinSemisimpleLinCat.{v, v, v + 1} k), ¬IsPresemisimple (a ⟶ a) :=
  have := simple_id_fgModuleCat k
  ⟨⟨fgModuleCatObject k⟩, not_isPresemisimple (X := ⟨𝟙 (fgModuleCatObject k)⟩) (Simple.not_isZero _)⟩

end CategoryTheory.Bicategory.DualNumberBicat
