/-
Coherence cells joining the cusps of a reversed cusp flip.
-/
import Canon.Bridge.Proofs.Bord2.Presentation.Converse.FlipSides
import Canon.Other.Proofs.TQFT.Extended.ElbowCells
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# The reversed cusp flip from the equation on bracketed sentences

The binary sentences of a cusp flip bracket the two folds and the zigzag differently from the
sides of a reversed flip. With the joins below the equation between the values of the former
gives the flip.

## Main definitions

* `Canon.Bridge.OrientedDictionary.leftJoin`, `Canon.Bridge.OrientedDictionary.rightJoin`.

## Main results

* `Canon.Bridge.OrientedDictionary.flipRev_eq`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Canon.Bridge.OrientedDictionary

open Canon.Bord2 SymmetricMonoidalBicategoryData

section Data

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B] {a b : B}
  {e : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj a b} {e' : tensorObj b a ⟶ unit}
  {c' : unit ⟶ tensorObj b a}

/-- The fold on the right, bracketed from the left. -/
abbrev foldRightLeft (e' : tensorObj b a ⟶ unit) : tensorObj (tensorObj a b) a ⟶ a :=
  ((associator a b a).hom ≫ tensorHom (𝟙 a) e') ≫ (rightUnitor a).inv

/-- A 1-morphism on the last two of three strands. -/
abbrev onLastHom (h : tensorObj b a ⟶ tensorObj b a) :
    tensorObj (tensorObj a b) a ⟶ tensorObj (tensorObj a b) a :=
  (associator a b a).hom ≫ tensorHom (𝟙 a) h ≫ (associator a b a).inv

/-- The identity on the last two of three strands disappears before the fold on the left. -/
abbrev onLastFoldIso (e : tensorObj a b ⟶ unit) :
    onLastHom (𝟙 (tensorObj b a)) ≫ ElbowCells.foldLeft e ≅ ElbowCells.foldLeft e :=
  (whiskerLeftIso (associator a b a).hom
      (whiskerRightIso (tensorId a (tensorObj b a)) (associator a b a).inv ≪≫ λ_ _) ≪≫
    (associator a b a).unit.symm) ▷ᵢ ElbowCells.foldLeft e ≪≫ λ_ (ElbowCells.foldLeft e)

/-- The coherence cells between the piece on the left and the cusp after it. -/
abbrev leftJoin {J : tensorObj a b ⟶ tensorObj a b} (μ : J ⟶ e ≫ c) {Z : a ⟶ a}
    (rb : Z ≅ zigzagFst e c') (k : zigzagSnd e' c ⟶ zigzagFst e c') :
    (tensorHom J (𝟙 a) ≫ foldRightLeft e') ≫ 𝟙 a ⟶
      (onLastHom (𝟙 (tensorObj b a)) ≫ ElbowCells.foldLeft e) ≫ Z :=
  (ρ_ (tensorHom J (𝟙 a) ≫ foldRightLeft e')).hom ≫
    tensorHom J (𝟙 a) ◁ (α_ _ _ _).hom ≫
      (tensorHom₂ μ (𝟙 (𝟙 a)) ≫ (compTensorRight e c a).inv) ▷ ElbowCells.foldRight e' ⊗≫
    tensorHom e (𝟙 a) ◁ (leftUnitor a).unit.hom ▷
      (tensorHom c (𝟙 a) ≫ ElbowCells.foldRight e') ⊗≫
    ElbowCells.foldLeft e ◁ k ≫ (onLastFoldIso e).inv ▷ zigzagFst e c' ≫
      (onLastHom (𝟙 (tensorObj b a)) ≫ ElbowCells.foldLeft e) ◁ rb.inv

/-- The coherence cells between the cusp and the piece on the right after it. -/
abbrev rightJoin {J : tensorObj b a ⟶ tensorObj b a} (ν : e' ≫ c' ⟶ J) {Z : a ⟶ a}
    (rb : Z ≅ zigzagFst e c') :
    (tensorHom (𝟙 (tensorObj a b)) (𝟙 a) ≫ foldRightLeft e') ≫ Z ⟶
      (onLastHom J ≫ ElbowCells.foldLeft e) ≫ 𝟙 a :=
  (tensorHom (𝟙 (tensorObj a b)) (𝟙 a) ≫ foldRightLeft e') ◁ rb.hom ≫
    ((tensorId (tensorObj a b) a).hom ▷ foldRightLeft e' ≫ (λ_ (foldRightLeft e')).hom ≫
      (α_ _ _ _).hom) ▷ zigzagFst e c' ⊗≫
    ((associator a b a).hom ≫ tensorHom (𝟙 a) e') ◁ (rightUnitor a).counit.hom ▷
      (tensorHom (𝟙 a) c' ≫ (associator a b a).inv ≫ ElbowCells.foldLeft e) ⊗≫
    (associator a b a).hom ◁
      (((compTensorLeft a e' c').hom ≫ tensorHom₂ (𝟙 (𝟙 a)) ν) ▷
        ((associator a b a).inv ≫ ElbowCells.foldLeft e)) ≫
    (associator a b a).hom ◁
      (α_ (tensorHom (𝟙 a) J) (associator a b a).inv (ElbowCells.foldLeft e)).inv ≫
    (α_ (associator a b a).hom (tensorHom (𝟙 a) J ≫ (associator a b a).inv)
      (ElbowCells.foldLeft e)).inv ≫
    (ρ_ (onLastHom J ≫ ElbowCells.foldLeft e)).inv

end Data

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {a b : B}
  {e : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj a b} {e' : tensorObj b a ⟶ unit}
  {c' : unit ⟶ tensorObj b a}

set_option maxHeartbeats 1000000 in
-- The sides are long pastings.
/-- The equation between the bracketed sides with the joins gives the reversed flip. -/
theorem flipRev_eq (d : ElbowCells a b e c e' c') {J : tensorObj a b ⟶ tensorObj a b}
    {K : tensorObj b a ⟶ tensorObj b a} {σ : 𝟙 (tensorObj a b) ⟶ J} {μ : J ⟶ e ≫ c}
    {ν : e' ≫ c' ⟶ K} {τ : K ⟶ 𝟙 (tensorObj b a)} (hσ : σ ≫ μ = d.saddle.inv)
    (hτ : ν ≫ τ = d.saddle'.hom) {Z : a ⟶ a} (rb : Z ≅ zigzagFst e c')
    {k : zigzagSnd e' c ⟶ zigzagFst e c'} (hk : d.cuspFst'.hom = k ≫ d.cuspFst.hom ≫ 𝟙 _)
    (h : let R := foldRightLeft e'
      let L := ElbowCells.foldLeft e
      let i := 𝟙 (tensorObj b a)
      let q := (associator a b a).inv
      (((tensorHom₂ σ (𝟙 (𝟙 a)) ▷ R ≫ tensorHom J (𝟙 a) ◁ 𝟙 R) ▷ 𝟙 a ≫
          (tensorHom J (𝟙 a) ≫ R) ◁ 𝟙 (𝟙 a)) ≫ leftJoin μ rb k) ≫
          (𝟙 (onLastHom i ≫ L) ▷ Z ≫ (onLastHom i ≫ L) ◁ (rb.hom ≫ d.cuspFst.hom)) =
        ((𝟙 (tensorHom (𝟙 (tensorObj a b)) (𝟙 a) ≫ R) ▷ 𝟙 a ≫
            (tensorHom (𝟙 (tensorObj a b)) (𝟙 a) ≫ R) ◁ (d.cuspFst.inv ≫ rb.inv)) ≫
            rightJoin ν rb) ≫
          (((𝟙 (associator a b a).hom ▷ (tensorHom (𝟙 a) K ≫ q) ≫ (associator a b a).hom ◁
              (tensorHom₂ (𝟙 (𝟙 a)) τ ▷ q ≫ tensorHom (𝟙 a) i ◁ 𝟙 q)) ▷ L ≫
            onLastHom i ◁ 𝟙 L) ▷ 𝟙 a ≫ (onLastHom i ≫ L) ◁ 𝟙 (𝟙 a))) :
    d.flipCuspSaddleRev = d.flipSaddleCuspRev := by
  have e₁ : tensorHom₂ d.saddle.inv (𝟙 (𝟙 a)) =
      tensorHom₂ σ (𝟙 (𝟙 a)) ≫ tensorHom₂ μ (𝟙 (𝟙 a)) := by
    rw [← HomFunctor.tensorHom₂_comp, hσ, Category.comp_id]
  have e₂ : tensorHom₂ (𝟙 (𝟙 a)) d.saddle'.hom =
      tensorHom₂ (𝟙 (𝟙 a)) ν ≫ tensorHom₂ (𝟙 (𝟙 a)) τ := by
    rw [← HomFunctor.tensorHom₂_comp, hτ, Category.comp_id]
  rw [ElbowCells.flipCuspSaddleRev, ElbowCells.flipSaddleCuspRev, e₁, e₂, hk,
    Category.assoc (tensorHom₂ σ (𝟙 (𝟙 a)))]
  simp only [leftJoin, rightJoin, bicategoricalComp] at h
  rw [saddleThenCusp_eq (τ := tensorId (tensorObj a b) a) (a := α_ _ _ _),
    cuspThenSaddle_eq (t := tensorId a (tensorObj b a)) (ε := (associator a b a).unit)] at h
  have h' := ((cancel_mono _).1 ((cancel_epi _).1 h)).symm
  simpa [bicategoricalComp, BicategoricalCoherence.iso] using h'

end Canon.Bridge.OrientedDictionary
