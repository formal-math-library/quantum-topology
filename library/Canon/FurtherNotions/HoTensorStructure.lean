/-
Symmetric monoidal functors from the homotopy category of a symmetric monoidal Segal space.
-/
import Canon.HigherCat.HoMonoidal

/-!
# Symmetric monoidal functors out of symmetric monoidal Segal spaces

The symmetric monoidal structure of a symmetric monoidal Segal space is a functor `A` out of Segal's
category `Γ`: an object over `⟨2⟩` is a pair of objects together with a tensor product of the two.
So a functor from its homotopy category to a symmetric monoidal category is made symmetric monoidal
without a choice of tensor products in the source.

## Main definitions

* `FurtherNotions.HoTensorStructure A V`: the structures of a symmetric monoidal functor on a functor
  `V` from the homotopy category of `A⟨1⟩` to a symmetric monoidal category.
-/

universe w v u

open CategoryTheory MonoidalCategory HigherCat

noncomputable section

namespace FurtherNotions

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) {C : Type v} [Category.{w} C]
  [MonoidalCategory C]

/-- A comparison `τ` of the values of a functor `V` at two parts and at their union, along a
morphism `f` from `⟨m⟩` to `⟨2⟩`: if `f` followed by the two Segal morphisms is `a` and `b`, and `f`
followed by the fold is `c`, then it compares the images of an object over `⟨m⟩` under `a`, `b`
and `c`. -/
def HoTensorStructure.tensorIsoAt {V : hoCat (A.obj (1 : ℕ)) ⥤ C}
    (τ : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0)) ⋙ V).prod'
        (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)) ⋙ V) ⋙ tensor C ≅
      hoCat.map (A.map (SegalGamma.ofFun ![1, 1])) ⋙ V)
    {m : SegalGamma} (f : m ⟶ (2 : ℕ)) {a b c : m ⟶ (1 : ℕ)}
    (ha : f ≫ SegalGamma.segalMorphism 2 0 = a) (hb : f ≫ SegalGamma.segalMorphism 2 1 = b)
    (hc : f ≫ SegalGamma.ofFun ![1, 1] = c) (T : hoCat (A.obj m)) :
    V.obj ((hoCat.map (A.map a)).obj T) ⊗ V.obj ((hoCat.map (A.map b)).obj T) ≅
      V.obj ((hoCat.map (A.map c)).obj T) :=
  (V.mapIso (hoGammaCompIso A f _ ha T) ⊗ᵢ V.mapIso (hoGammaCompIso A f _ hb T)) ≪≫
    τ.app ((hoCat.map (A.map f)).obj T) ≪≫ V.mapIso (hoGammaCompIso A f _ hc T).symm

/-- The structure of a **symmetric monoidal functor** on a functor `V` from the homotopy category of
a symmetric monoidal Segal space `A` to a symmetric monoidal category: natural isomorphisms from the
tensor product of two values to the value of the tensor product, and from the unit to the value of
the unit, which respect associativity, the unit and the braiding.

See more: egno-tensor-categories p.47
See more: egno-tensor-categories p.213
See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: the source category is the homotopy category of `A⟨1⟩`, symmetric monoidal through `Γ`: a tensor product of `x` and `y` is the fold of an object over `⟨2⟩` with parts `x` and `y`; `A` may be any functor out of `Γ`. -/
structure HoTensorStructure [SymmetricCategory C] (V : hoCat (A.obj (1 : ℕ)) ⥤ C) where
  /-- The tensor product of the values at the two parts of an object over `⟨2⟩` is the value at its
  fold. -/
  tensorIso : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0)) ⋙ V).prod'
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)) ⋙ V) ⋙ tensor C ≅
    hoCat.map (A.map (SegalGamma.ofFun ![1, 1])) ⋙ V
  /-- The unit is the value at the image of an object over `⟨0⟩`. -/
  unitIso : (Functor.const (hoCat (A.obj (0 : ℕ)))).obj (𝟙_ C) ≅
    hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ))) ⋙ V
  /-- The two ways to fold the three parts of an object over `⟨3⟩` agree. -/
  associativity : ∀ T : hoCat (A.obj (3 : ℕ)),
    (α_ (V.obj ((hoCat.map (A.map (SegalGamma.segalMorphism 3 0))).obj T))
          (V.obj ((hoCat.map (A.map (SegalGamma.segalMorphism 3 1))).obj T))
          (V.obj ((hoCat.map (A.map (SegalGamma.segalMorphism 3 2))).obj T))).hom ≫
        (V.obj ((hoCat.map (A.map (SegalGamma.segalMorphism 3 0))).obj T) ◁
          (HoTensorStructure.tensorIsoAt A tensorIso (SegalGamma.ofFun ![0, 1, 2])
            (a := SegalGamma.segalMorphism 3 1) (b := SegalGamma.segalMorphism 3 2)
            (c := SegalGamma.ofFun ![0, 1, 1]) (SegalGamma.hom_ext (by decide))
            (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom) ≫
        (HoTensorStructure.tensorIsoAt A tensorIso (SegalGamma.ofFun ![1, 2, 2])
          (a := SegalGamma.segalMorphism 3 0) (b := SegalGamma.ofFun ![0, 1, 1])
          (c := SegalGamma.ofFun ![1, 1, 1]) (SegalGamma.hom_ext (by decide))
          (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom =
      ((HoTensorStructure.tensorIsoAt A tensorIso (SegalGamma.ofFun ![1, 2, 0])
          (a := SegalGamma.segalMorphism 3 0) (b := SegalGamma.segalMorphism 3 1)
          (c := SegalGamma.ofFun ![1, 1, 0]) (SegalGamma.hom_ext (by decide))
          (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom ▷
          V.obj ((hoCat.map (A.map (SegalGamma.segalMorphism 3 2))).obj T)) ≫
        (HoTensorStructure.tensorIsoAt A tensorIso (SegalGamma.ofFun ![1, 1, 2])
          (a := SegalGamma.ofFun ![1, 1, 0]) (b := SegalGamma.segalMorphism 3 2)
          (c := SegalGamma.ofFun ![1, 1, 1]) (SegalGamma.hom_ext (by decide))
          (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom
  /-- The exchange of the two parts goes to the braiding. -/
  braiding : ∀ T : hoCat (A.obj (2 : ℕ)),
    (β_ (V.obj ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T))
          (V.obj ((hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj T))).hom ≫
        (HoTensorStructure.tensorIsoAt A tensorIso (SegalGamma.ofFun ![2, 1])
          (a := SegalGamma.segalMorphism 2 1) (b := SegalGamma.segalMorphism 2 0)
          (c := SegalGamma.ofFun ![1, 1]) (SegalGamma.hom_ext (by decide))
          (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom =
      tensorIso.hom.app T
  /-- A part over `⟨0⟩` may be left out. -/
  unitality : ∀ X : hoCat (A.obj (1 : ℕ)),
    (λ_ (V.obj X)).hom =
      ((unitIso.hom.app ((hoCat.map (A.map (SegalGamma.ofFun (m' := 0) ![0]))).obj X) ≫
            V.map (hoGammaCompIso A (SegalGamma.ofFun (m' := 0) ![0]) (SegalGamma.unitHom (1 : ℕ))
              rfl X).inv) ⊗ₘ V.map (hoGammaIdIso A X).inv) ≫
        (HoTensorStructure.tensorIsoAt A tensorIso (SegalGamma.ofFun ![2])
          (a := SegalGamma.ofFun (m' := 0) ![0] ≫ SegalGamma.unitHom (1 : ℕ)) (b := 𝟙 _)
          (c := 𝟙 _) (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
          (SegalGamma.hom_ext (by decide)) X).hom ≫
        V.map (hoGammaIdIso A X).hom

end FurtherNotions
