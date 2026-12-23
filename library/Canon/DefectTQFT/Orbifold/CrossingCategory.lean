/-
The category of bimodules with crossings of a special orbifold datum.
-/
import Canon.DefectTQFT.Orbifold.SpecialDatum
import Canon.TensorCat.FRS.MoritaEquivalence
import Canon.TensorCat.Modular
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Data.Fin.VecNotation

/-!
# The category `C_A` of a special orbifold datum

An object is a bimodule over the surface label `A` with morphisms that let it cross the line
label `T` onto either of the two sheets on the right of `T`.  The tensor product is that over
`A`, the braiding passes the two factors over different sheets of a bubble.

Index `0` stands for the first right action of `A` on `T` and `1` for the second.

## Main definitions

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject D`: the objects; a linear category.
* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.bubbleBraiding X Y`: the diagram of the braiding.
* `DefectTQFT.SpecialOrbifoldDatum.IsSimple D`: the unit of that category is simple.
* `DefectTQFT.SpecialOrbifoldDatum.IsCanonicalStructure D θ' L`: a monoidal, braided and ribbon
  structure on that category is the one of the bubble diagrams.
* `DefectTQFT.SpecialOrbifoldDatum.sqrtDim D r`: the square root of its dimension.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum

variable (D : SpecialOrbifoldDatum k θ)

/-- The right action of the sheet `i` on `T`. -/
def actAt (i : Fin 2) : D.T ⊗ D.A ⟶ D.T :=
  ![D.actFst, D.actSnd] i

/-- The square of the action of `ψ` on `T` from the left. -/
def weightLeft : D.T ⟶ D.T :=
  actLeftBy D.bimodule.actLeft D.psi.hom ≫ actLeftBy D.bimodule.actLeft D.psi.hom

/-- The inverse of `weightLeft`. -/
def weightLeftInv : D.T ⟶ D.T :=
  actLeftBy D.bimodule.actLeft D.psi.inv ≫ actLeftBy D.bimodule.actLeft D.psi.inv

/-- The square of the action of `ψ` on `T` through the sheet `i`. -/
def weightAt (i : Fin 2) : D.T ⟶ D.T :=
  actRightBy (D.actAt i) D.psi.hom ≫ actRightBy (D.actAt i) D.psi.hom

/-- The inverse of `weightAt`. -/
def weightAtInv (i : Fin 2) : D.T ⟶ D.T :=
  actRightBy (D.actAt i) D.psi.inv ≫ actRightBy (D.actAt i) D.psi.inv

/-- A morphism `X ⊗ T ⟶ T ⊗ X` with `T` bent, from `Tᘁ ⊗ X` to `X ⊗ Tᘁ`. -/
def bendCrossing {X : C} (f : X ⊗ D.T ⟶ D.T ⊗ X) :
    (D.Tᘁ : C) ⊗ X ⟶ X ⊗ (D.Tᘁ : C) :=
  (ρ_ _).inv ≫ ((D.Tᘁ : C) ⊗ X) ◁ η_ D.T (D.Tᘁ : C) ⊗≫ (D.Tᘁ : C) ◁ f ▷ (D.Tᘁ : C) ⊗≫
    ε_ D.T (D.Tᘁ : C) ▷ (X ⊗ (D.Tᘁ : C)) ≫ (λ_ _).hom

/-- A morphism `T ⊗ X ⟶ X ⊗ T` with `T` bent, from `X ⊗ Tᘁ` to `Tᘁ ⊗ X`. -/
def bendCrossingBar {X : C} (f : D.T ⊗ X ⟶ X ⊗ D.T) :
    X ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ X :=
  (λ_ _).inv ≫ TensorCat.coevaluationTwisted θ D.T ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫
    (D.Tᘁ : C) ◁ f ▷ (D.Tᘁ : C) ⊗≫
      ((D.Tᘁ : C) ⊗ X) ◁ evaluationTwisted θ D.T ≫ (ρ_ _).hom

/-- An object `(X, τ₁, τ₂, τ̄₁, τ̄₂)` of the category `C_A` of a special orbifold datum: an
`A`–`A`-bimodule with crossings `τ_i : X ⊗₀ T ⟶ T ⊗_i X` and `τ̄_i` back, maps of multimodules
that slide past `α` onto each of its three sheets and are, with the weight of `ψ`, inverse to
each other, also with `T` reversed.

See more: cmrss-reshetikhin-turaev-tqfts p.10; cmrss-reshetikhin-turaev-tqfts p.20
Convention: the seven identities, drawn in the source, are written out; a surface region between lines carries `ψ²` in the interior, and sliding past `ᾱ`, a consequence, is no axiom. -/
structure CrossingObject where
  /-- The underlying object. -/
  X : C
  /-- The bimodule structure. -/
  bimodule : BimoduleStructure D.A D.A X
  /-- The crossing `τ_i` onto the sheet `i`. -/
  tau : Fin 2 → (X ⊗ D.T ⟶ D.T ⊗ X)
  /-- The crossing `τ̄_i` back from the sheet `i`. -/
  tauBar : Fin 2 → (D.T ⊗ X ⟶ X ⊗ D.T)
  contraction_tau (i) : contraction bimodule.actRight D.bimodule.actLeft ≫ tau i = tau i
  tau_contraction (i) : tau i ≫ contraction (D.actAt i) bimodule.actLeft = tau i
  contraction_tauBar (i) : contraction (D.actAt i) bimodule.actLeft ≫ tauBar i = tauBar i
  tauBar_contraction (i) :
    tauBar i ≫ contraction bimodule.actRight D.bimodule.actLeft = tauBar i
  tau_left (i) : actFirstLeft bimodule.actLeft D.T ≫ tau i =
    D.A ◁ tau i ≫ actFirstLeft D.bimodule.actLeft X
  tau_right (i) : actSecondRight (D.actAt i) X ≫ tau i =
    tau i ▷ D.A ≫ actSecondRight bimodule.actRight D.T
  tau_right_other (i : Fin 2) : actSecondRight (D.actAt i.rev) X ≫ tau i =
    tau i ▷ D.A ≫ actFirstRight (decide (i = 0)) (D.actAt i.rev) X
  tauBar_left (i) : actFirstLeft D.bimodule.actLeft X ≫ tauBar i =
    D.A ◁ tauBar i ≫ actFirstLeft bimodule.actLeft D.T
  tauBar_right (i) : actSecondRight bimodule.actRight D.T ≫ tauBar i =
    tauBar i ▷ D.A ≫ actSecondRight (D.actAt i) X
  tauBar_right_other (i : Fin 2) :
    actFirstRight (decide (i = 0)) (D.actAt i.rev) X ≫ tauBar i =
      tauBar i ▷ D.A ≫ actSecondRight (D.actAt i.rev) X
  slide_fst :
    (α_ X D.T D.T).inv ≫ tau 0 ▷ D.T ≫ (α_ D.T X D.T).hom ≫ D.T ◁ (β_ D.T X).inv ≫
        (α_ D.T D.T X).inv ≫ D.alpha ▷ X ≫ (α_ D.T D.T X).hom =
      X ◁ D.alpha ≫ (α_ X D.T D.T).inv ≫ (tau 0 ⊗ₘ D.weightLeft) ≫ (α_ D.T X D.T).hom ≫
        D.T ◁ tau 0
  slide_snd :
    (α_ X D.T D.T).inv ≫ (tau 1 ≫ D.weightAt 1 ▷ X) ▷ D.T ≫ (α_ D.T X D.T).hom ≫ D.T ◁ tau 0 ≫
        (α_ D.T D.T X).inv ≫ D.alpha ▷ X ≫ (α_ D.T D.T X).hom =
      X ◁ D.alpha ≫ (α_ X D.T D.T).inv ≫ (tau 0 ⊗ₘ D.weightLeft) ≫ (α_ D.T X D.T).hom ≫
        D.T ◁ tau 1
  slide_third :
    (α_ X D.T D.T).inv ≫ (tau 1 ≫ D.weightAt 1 ▷ X) ▷ D.T ≫ (α_ D.T X D.T).hom ≫ D.T ◁ tau 1 ≫
        (α_ D.T D.T X).inv ≫ D.alpha ▷ X ≫ (α_ D.T D.T X).hom =
      X ◁ D.alpha ≫ (α_ X D.T D.T).inv ≫ tau 1 ▷ D.T ≫ (α_ D.T X D.T).hom ≫
        D.T ◁ (β_ X D.T).hom
  tau_tauBar (i) : tau i ≫ D.weightAt i ▷ X ≫ tauBar i =
    contraction bimodule.actRight D.bimodule.actLeft ≫ X ◁ D.weightLeftInv
  tauBar_tau (i) : tauBar i ≫ X ◁ D.weightLeft ≫ tau i =
    contraction (D.actAt i) bimodule.actLeft ≫ D.weightAtInv i ▷ X
  bend_tau_tauBar (i) :
    let p := actRightBy bimodule.actRight D.psi.hom
    let q := actLeftBy bimodule.actLeft D.psi.inv
    D.bendCrossing (tau i) ≫ (p ≫ p) ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar (tauBar i) =
      contraction (dualActLeft D.bimodule.actLeft) bimodule.actLeft ≫ (D.Tᘁ : C) ◁ (q ≫ q)
  bend_tauBar_tau (i) :
    let p := actLeftBy bimodule.actLeft D.psi.hom
    let q := actRightBy bimodule.actRight D.psi.inv
    D.bendCrossingBar (tauBar i) ≫ (D.Tᘁ : C) ◁ (p ≫ p) ≫ D.bendCrossing (tau i) =
      contraction bimodule.actRight (dualActRight θ (D.actAt i)) ≫ (q ≫ q) ▷ (D.Tᘁ : C)

namespace CrossingObject

variable {D} (X Y : D.CrossingObject)

/-- A morphism of `C_A`: a bimodule morphism that commutes with the crossings.

See more: cmrss-reshetikhin-turaev-tqfts p.10 -/
def Hom : Type v :=
  { f : X.X ⟶ Y.X // D.A ◁ f ≫ Y.bimodule.actLeft = X.bimodule.actLeft ≫ f ∧
      f ▷ D.A ≫ Y.bimodule.actRight = X.bimodule.actRight ≫ f ∧
      ∀ i, f ▷ D.T ≫ Y.tau i = X.tau i ≫ D.T ◁ f }

instance category : Category D.CrossingObject where
  Hom X Y := Hom X Y
  id X := ⟨𝟙 X.X, by simp, by simp, by simp⟩
  comp f g := ⟨f.1 ≫ g.1,
    by rw [whiskerLeft_comp, Category.assoc, g.2.1, ← Category.assoc, f.2.1, Category.assoc],
    by rw [comp_whiskerRight, Category.assoc, g.2.2.1, ← Category.assoc, f.2.2.1, Category.assoc],
    fun i => by
      rw [comp_whiskerRight, Category.assoc, g.2.2.2 i, ← Category.assoc, f.2.2.2 i,
        Category.assoc, ← whiskerLeft_comp]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (D) in
/-- The forgetful functor from `C_A` to `C`, which keeps the object under the bimodule and the
crossings.

See more: cmrss-reshetikhin-turaev-tqfts p.10 -/
def forget : D.CrossingObject ⥤ C where
  obj X := X.X
  map f := f.1

section Linear

/-- The morphisms of `C_A` inside those of `C`. -/
def homSubmodule : Submodule k (X.X ⟶ Y.X) where
  carrier := { f | D.A ◁ f ≫ Y.bimodule.actLeft = X.bimodule.actLeft ≫ f ∧
      f ▷ D.A ≫ Y.bimodule.actRight = X.bimodule.actRight ≫ f ∧
      ∀ i, f ▷ D.T ≫ Y.tau i = X.tau i ≫ D.T ◁ f }
  zero_mem' := ⟨by simp, by simp, by simp⟩
  add_mem' hf hg := ⟨by simp [hf.1, hg.1], by simp [hf.2.1, hg.2.1],
    fun i => by simp [hf.2.2 i, hg.2.2 i]⟩
  smul_mem' r f hf := ⟨by simp [hf.1], by simp [hf.2.1], fun i => by simp [hf.2.2 i]⟩

instance preadditive : Preadditive D.CrossingObject where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSubmodule X Y))
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add ..)

instance linear : Linear k D.CrossingObject where
  homModule X Y := inferInstanceAs (Module k (homSubmodule X Y))
  smul_comp _ _ _ _ _ _ := Subtype.ext (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Linear.comp_smul ..)

end Linear

/-- The crossing of the sheet `i` on a pair of objects, one after the other, with `ψ` on the
region between them below and above `T`. -/
def pairTau (i : Fin 2) : (X.X ⊗ Y.X) ⊗ D.T ⟶ D.T ⊗ (X.X ⊗ Y.X) :=
  (actRightBy X.bimodule.actRight D.psi.hom ▷ Y.X) ▷ D.T ≫ (α_ X.X Y.X D.T).hom ≫
    X.X ◁ Y.tau i ≫ (α_ X.X D.T Y.X).inv ≫ X.tau i ▷ Y.X ≫ (α_ D.T X.X Y.X).hom ≫
      D.T ◁ actRightBy X.bimodule.actRight D.psi.hom ▷ Y.X

/-- The crossing back from the sheet `i` on a pair of objects, one after the other, with `ψ` on the
region between them below and above `T`. -/
def pairTauBar (i : Fin 2) : D.T ⊗ (X.X ⊗ Y.X) ⟶ (X.X ⊗ Y.X) ⊗ D.T :=
  D.T ◁ (actRightBy X.bimodule.actRight D.psi.hom ▷ Y.X) ≫ (α_ D.T X.X Y.X).inv ≫
    X.tauBar i ▷ Y.X ≫ (α_ X.X D.T Y.X).hom ≫ X.X ◁ Y.tauBar i ≫ (α_ X.X Y.X D.T).inv ≫
      actRightBy X.bimodule.actRight D.psi.hom ▷ Y.X ▷ D.T

/-- The diagram of the evaluation `Xᘁ ⊗ X ⟶ A`: a cap with `A` leaving on the right, `ψ` on the
region inside and `ψ⁻¹` outside. -/
def capLeft : (X.Xᘁ : C) ⊗ X.X ⟶ D.A :=
  (ρ_ _).inv ≫ ((X.Xᘁ : C) ⊗ X.X) ◁ (η[D.A] ≫ Δ[D.A]) ⊗≫
    (X.Xᘁ : C) ◁ (actLeftBy X.bimodule.actLeft D.psi.hom ▷ D.A ≫ X.bimodule.actRight) ▷ D.A ⊗≫
      ε_ X.X (X.Xᘁ : C) ▷ D.A ≫ (λ_ D.A).hom ≫ D.psi.inv

/-- The diagram of the coevaluation `A ⟶ X ⊗ Xᘁ`: a cup with `A` entering on the left, `ψ` on
the region inside and `ψ⁻¹` outside. -/
def cupLeft : D.A ⟶ X.X ⊗ (X.Xᘁ : C) :=
  D.psi.inv ≫ (ρ_ D.A).inv ≫ D.A ◁ η_ X.X (X.Xᘁ : C) ⊗≫
    (X.bimodule.actLeft ≫ actRightBy X.bimodule.actRight D.psi.hom) ▷ (X.Xᘁ : C)

/-- The diagram of the other evaluation `X ⊗ Xᘁ ⟶ A`, with `A` leaving on the left. -/
def capRight : X.X ⊗ (X.Xᘁ : C) ⟶ D.A :=
  (λ_ _).inv ≫ (η[D.A] ≫ Δ[D.A]) ▷ (X.X ⊗ (X.Xᘁ : C)) ⊗≫
    D.A ◁ (D.A ◁ actRightBy X.bimodule.actRight D.psi.hom ≫ X.bimodule.actLeft) ▷
      (X.Xᘁ : C) ⊗≫
      D.A ◁ evaluationTwisted θ X.X ≫ (ρ_ D.A).hom ≫ D.psi.inv

/-- The diagram of the other coevaluation `A ⟶ Xᘁ ⊗ X`, with `A` entering on the right. -/
def cupRight : D.A ⟶ (X.Xᘁ : C) ⊗ X.X :=
  D.psi.inv ≫ (λ_ D.A).inv ≫ TensorCat.coevaluationTwisted θ X.X ▷ D.A ⊗≫
    (X.Xᘁ : C) ◁ (X.bimodule.actRight ≫ actLeftBy X.bimodule.actLeft D.psi.hom)

/-- The diagram `c_{X,Y} : X ⊗ Y ⟶ Y ⊗ X` of the braiding of `C_A`: `φ²` times the bubble of `T`
on which `X` crosses over on the second sheet and `Y` under on the first, with the weights `ψ` of
the regions.

See more: cmrss-reshetikhin-turaev-tqfts p.10
Convention: a map on `X ⊗ Y` that stands for the one on `X ⊗_A Y`; `β_ X Y` draws `X` over `Y`. -/
def bubbleBraiding : X.X ⊗ Y.X ⟶ Y.X ⊗ X.X :=
  ((D.phi ^ 2 : kˣ) : k) •
    (actRightBy X.bimodule.actRight D.psi.hom ▷ Y.X ≫ (ρ_ _).inv ≫
      (X.X ⊗ Y.X) ◁ η_ D.T (D.Tᘁ : C) ⊗≫ X.X ◁ Y.tau 0 ▷ (D.Tᘁ : C) ⊗≫
        X.tau 1 ▷ (Y.X ⊗ (D.Tᘁ : C)) ⊗≫
        ((D.weightAt 0 ≫ D.weightAt 1) ⊗ₘ
          ((actRightBy X.bimodule.actRight D.psi.hom ≫
              actRightBy X.bimodule.actRight D.psi.hom) ⊗ₘ
            (actRightBy Y.bimodule.actRight D.psi.hom ≫
              actRightBy Y.bimodule.actRight D.psi.hom))) ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ (β_ X.X Y.X).hom ▷ (D.Tᘁ : C) ⊗≫ Y.tauBar 0 ▷ (X.X ⊗ (D.Tᘁ : C)) ⊗≫
        Y.X ◁ X.tauBar 1 ▷ (D.Tᘁ : C) ⊗≫ (Y.X ⊗ X.X) ◁ evaluationTwisted θ D.T ≫ (ρ_ _).hom ≫
        actRightBy Y.bimodule.actRight D.psi.hom ▷ X.X)

end CrossingObject

/-- The crossing of `A` onto the sheet `i`, the one of the tensor unit. -/
def unitTau (i : Fin 2) : D.A ⊗ D.T ⟶ D.T ⊗ D.A :=
  D.bimodule.actLeft ≫ actLeftBy D.bimodule.actLeft D.psi.inv ≫
    actRightBy (D.actAt i) D.psi.inv ≫ (ρ_ D.T).inv ≫ D.T ◁ (η[D.A] ≫ Δ[D.A]) ≫
      (α_ D.T D.A D.A).inv ≫ D.actAt i ▷ D.A

/-- The crossing of `A` back from the sheet `i`, the one of the tensor unit. -/
def unitTauBar (i : Fin 2) : D.T ⊗ D.A ⟶ D.A ⊗ D.T :=
  D.actAt i ≫ actRightBy (D.actAt i) D.psi.inv ≫ actLeftBy D.bimodule.actLeft D.psi.inv ≫
    (λ_ D.T).inv ≫ (η[D.A] ≫ Δ[D.A]) ▷ D.T ≫ (α_ D.A D.A D.T).hom ≫ D.A ◁ D.bimodule.actLeft

/-- A special orbifold datum is simple when the tensor unit of `C_A`, the algebra `A` with its
canonical crossings, is a simple object: `A` is not zero, and a bimodule endomorphism of `A`
whose element acts on `T` in the same way from the left and through both sheets is a scalar.

See more: cmrss-reshetikhin-turaev-tqfts p.10
Convention: simplicity is the source's `dim End(𝟙) = 1`; the endomorphisms of `(A, τ^A)` are written as endomorphisms of `A`, as `ψ` is invertible and commutes with them. -/
def IsSimple : Prop :=
  ¬ Limits.IsZero D.A ∧ ∀ f : D.A ⟶ D.A,
    μ[D.A] ≫ f = D.A ◁ f ≫ μ[D.A] → μ[D.A] ≫ f = f ▷ D.A ≫ μ[D.A] →
      (∀ i, actRightBy (D.actAt i) f = actLeftBy D.bimodule.actLeft f) →
        ∃ c : k, f = c • 𝟙 D.A

section Structure

/-- The map `A ⟶ 𝟙` into the unit object of `C_A` that a lax monoidal structure on the forgetful
functor gives: the unit constraint followed by the left action. -/
def unitComparison [MonoidalCategory D.CrossingObject]
    (L : (CrossingObject.forget D).LaxMonoidal) : D.A ⟶ (𝟙_ D.CrossingObject).X :=
  letI := L
  (ρ_ D.A).inv ≫
    (D.A ◁ Functor.LaxMonoidal.ε (CrossingObject.forget D) :
      D.A ⊗ 𝟙_ C ⟶ D.A ⊗ (𝟙_ D.CrossingObject).X) ≫
    (𝟙_ D.CrossingObject).bimodule.actLeft

/-- The monoidal, braided and ribbon structure given on `C_A` is that of the source: through the
lax monoidal structure `L` of the forgetful functor the product is the tensor product over `A`
with the crossings `τ`, `τ̄` one after the other, the unit is `A` with its canonical crossings,
the braiding is `φ²` times the bubble diagram, and the dual of `X` is `Xᘁ` with the dual actions,
whose two evaluations and two coevaluations are the caps and cups with the weights of their
regions; the second evaluation and coevaluation are those of the twist `θ'`.

See more: cmrss-reshetikhin-turaev-tqfts p.10
Convention: the first three properties of `C_A` on that page are one structure (product and unit, duals, braiding); the crossings of a dual are not listed, being the only ones for which its evaluation and coevaluation are morphisms of `C_A`; the trace formula for a simple datum is a consequence. -/
structure IsCanonicalStructure [MonoidalCategory D.CrossingObject]
    [BraidedCategory D.CrossingObject] [RightRigidCategory D.CrossingObject]
    (θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject)
    (L : (CrossingObject.forget D).LaxMonoidal) : Prop where
  /-- The product is the tensor product over `A`. -/
  isTensorOver : letI := L
    ∀ X Y : D.CrossingObject, X.bimodule.IsTensorOver Y.bimodule (X ⊗ Y).bimodule
      (Functor.LaxMonoidal.μ (CrossingObject.forget D) X Y)
  /-- The crossings of a product are those of the factors, one after the other. -/
  tau_tensor : letI := L
    ∀ (X Y : D.CrossingObject) (i : Fin 2),
      (Functor.LaxMonoidal.μ (CrossingObject.forget D) X Y ▷ D.T : (X.X ⊗ Y.X) ⊗ D.T ⟶ _) ≫
          (X ⊗ Y).tau i =
        CrossingObject.pairTau X Y i ≫
          D.T ◁ Functor.LaxMonoidal.μ (CrossingObject.forget D) X Y
  /-- The crossings back of a product are those of the factors, one after the other. -/
  tauBar_tensor : letI := L
    ∀ (X Y : D.CrossingObject) (i : Fin 2),
      (D.T ◁ Functor.LaxMonoidal.μ (CrossingObject.forget D) X Y : D.T ⊗ (X.X ⊗ Y.X) ⟶ _) ≫
          (X ⊗ Y).tauBar i =
        CrossingObject.pairTauBar X Y i ≫
          Functor.LaxMonoidal.μ (CrossingObject.forget D) X Y ▷ D.T
  /-- The unit is `A` with its canonical crossings. -/
  unit : letI := L
    ∃ e : D.A ≅ (𝟙_ D.CrossingObject).X,
      η[D.A] ≫ e.hom = Functor.LaxMonoidal.ε (CrossingObject.forget D) ∧
      D.A ◁ e.hom ≫ (𝟙_ D.CrossingObject).bimodule.actLeft = μ[D.A] ≫ e.hom ∧
      e.hom ▷ D.A ≫ (𝟙_ D.CrossingObject).bimodule.actRight = μ[D.A] ≫ e.hom ∧
      (∀ i, e.hom ▷ D.T ≫ (𝟙_ D.CrossingObject).tau i = D.unitTau i ≫ D.T ◁ e.hom) ∧
      ∀ i, D.T ◁ e.hom ≫ (𝟙_ D.CrossingObject).tauBar i = D.unitTauBar i ≫ e.hom ▷ D.T
  /-- The braiding is the bubble diagram. -/
  braiding : letI := L
    ∀ X Y : D.CrossingObject,
      (Functor.LaxMonoidal.μ (CrossingObject.forget D) X Y ≫
          (CrossingObject.forget D).map (β_ X Y).hom : X.X ⊗ Y.X ⟶ _) =
        CrossingObject.bubbleBraiding X Y ≫
          Functor.LaxMonoidal.μ (CrossingObject.forget D) Y X
  /-- The duals, with their evaluations and coevaluations. -/
  duality : letI := L
    ∀ X : D.CrossingObject, ∃ d : (Xᘁ : D.CrossingObject).X ≅ (X.Xᘁ : C),
      D.A ◁ d.hom ≫ dualActRight θ X.bimodule.actRight =
        (Xᘁ : D.CrossingObject).bimodule.actLeft ≫ d.hom ∧
      d.hom ▷ D.A ≫ dualActLeft X.bimodule.actLeft =
        (Xᘁ : D.CrossingObject).bimodule.actRight ≫ d.hom ∧
      (Functor.LaxMonoidal.μ (CrossingObject.forget D) (Xᘁ : D.CrossingObject) X ≫
          (CrossingObject.forget D).map (ε_ X (Xᘁ : D.CrossingObject)) :
            (Xᘁ : D.CrossingObject).X ⊗ X.X ⟶ _) =
        d.hom ▷ X.X ≫ X.capLeft ≫ D.unitComparison L ∧
      (D.unitComparison L ≫
          (CrossingObject.forget D).map (η_ X (Xᘁ : D.CrossingObject)) : D.A ⟶ _) =
        X.cupLeft ≫ X.X ◁ d.inv ≫
          Functor.LaxMonoidal.μ (CrossingObject.forget D) X (Xᘁ : D.CrossingObject) ∧
      (Functor.LaxMonoidal.μ (CrossingObject.forget D) X (Xᘁ : D.CrossingObject) ≫
          (CrossingObject.forget D).map (evaluationTwisted θ' X) :
            X.X ⊗ (Xᘁ : D.CrossingObject).X ⟶ _) =
        X.X ◁ d.hom ≫ X.capRight ≫ D.unitComparison L ∧
      (D.unitComparison L ≫
          (CrossingObject.forget D).map (TensorCat.coevaluationTwisted θ' X) : D.A ⟶ _) =
        X.cupRight ≫ d.inv ▷ X.X ≫
          Functor.LaxMonoidal.μ (CrossingObject.forget D) (Xᘁ : D.CrossingObject) X

end Structure

/-- The square root `D_{C_A} = D_C / (φ⁴ tr(ψ⁴))` of the dimension of `C_A` that a square root
`D_C = r` of the dimension of `C` gives.

See more: cmrss-reshetikhin-turaev-tqfts p.11
Convention: `r` is a square root of `dim C`; for any other `r`, outside the source's domain, the formula is kept. It is `0` when `tr(ψ⁴) = 0`, which does not happen for a simple datum in a modular category. -/
def sqrtDim (r : k) : k :=
  r / (((D.phi ^ 4 : kˣ) : k) *
    TensorCat.endScalar k
      (TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)))

end SpecialOrbifoldDatum

end DefectTQFT
