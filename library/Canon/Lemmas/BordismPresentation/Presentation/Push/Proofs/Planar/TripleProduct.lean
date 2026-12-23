/-
Automorphisms of the product of three inputs on the first three letters of a row.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Products
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Laws

/-!
# Three inputs at the head

Two merges at the head are, up to the associators, the product of three inputs tensored with the
other letters, so an automorphism of that product is an automorphism of any row of at least three
letters.  A cell on the first two inputs is that cell at the first merge.

## Main definitions

* `Push.Move.mapHom`: automorphisms of the 1-cell of a move.
* `Push.besideHom`: automorphisms tensored with a further factor.
* `Push.pantsHom`: automorphisms of the multiplication at the head.
* `Push.tripleIso`, `Push.tripleHom`: three inputs at the head.

## Main results

* `Push.Move.mapHom_comp_first`, `Push.Move.mapHom_comp_second`.
* `Push.pantsHom_outLoop`: a loop after the multiplication is the twist of the pair.
* `Push.tripleHom_leftInner`: a cell on the first two inputs.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {X Y Y' Y'' : B} {f : Y ⟶ X} {f' : Y' ⟶ X}
  {f'' : Y'' ⟶ X}

/-- An automorphism of the 1-cell of a move as one of its target. -/
def Move.mapHom (μ : Move f f') : Aut μ.map →* Aut f' :=
  (carryHom μ.iso).comp (afterHom μ.map f)

@[simp]
theorem Move.mapHom_hom (μ : Move f f') (x : Aut μ.map) :
    (μ.mapHom x).hom = μ.iso.inv ≫ x.hom ▷ f ≫ μ.iso.hom :=
  rfl

/-- A loop after the 1-cell of a move is that loop before its source, carried. -/
theorem Move.mapHom_outLoop (μ : Move f f') (x : Aut μ.map) (y : Aut f) (l : 𝟙 Y ⟶ 𝟙 Y)
    (hx : x.hom = outLoop μ.map l) (hy : y.hom = inLoop l f) : μ.mapHom x = μ.pull y :=
  Iso.ext (by
    rw [Move.mapHom_hom, Move.pull_hom]
    rw [hx, hy, outLoop_whiskerRight])

/-- An automorphism of the 1-cell of the second of two moves. -/
theorem Move.mapHom_comp_first (μ : Move f f') (ν : Move f' f'') (x : Aut ν.map) :
    (μ.comp ν).mapHom (afterHom ν.map μ.map x) = ν.mapHom x := by
  refine Iso.ext ?_
  change ((ν.iso.inv ≫ ν.map ◁ μ.iso.inv) ≫ (α_ _ _ _).inv) ≫ (x.hom ▷ μ.map) ▷ f ≫
      (α_ _ _ _).hom ≫ ν.map ◁ μ.iso.hom ≫ ν.iso.hom = ν.iso.inv ≫ x.hom ▷ f' ≫ ν.iso.hom
  generalize (x.hom : ν.map ⟶ ν.map) = z
  calc _ = ν.iso.inv ≫ ν.map ◁ μ.iso.inv ≫ (z ▷ (μ.map ≫ f) ≫ ν.map ◁ μ.iso.hom) ≫
        ν.iso.hom := by bicategory
    _ = _ := by rw [← whisker_exchange]; simp

/-- An automorphism of the 1-cell of the first of two moves. -/
theorem Move.mapHom_comp_second (μ : Move f f') (ν : Move f' f'') (x : Aut μ.map) :
    (μ.comp ν).mapHom (beforeHom ν.map μ.map x) = ν.pull (μ.mapHom x) := by
  refine Iso.ext ?_
  change ((ν.iso.inv ≫ ν.map ◁ μ.iso.inv) ≫ (α_ _ _ _).inv) ≫ (ν.map ◁ x.hom) ▷ f ≫
      (α_ _ _ _).hom ≫ ν.map ◁ μ.iso.hom ≫ ν.iso.hom =
    ν.iso.inv ≫ ν.map ◁ (μ.iso.inv ≫ x.hom ▷ f ≫ μ.iso.hom) ≫ ν.iso.hom
  generalize (x.hom : μ.map ⟶ μ.map) = z
  bicategory

/-- Agreeing moves carry automorphisms of their 1-cells alike. -/
theorem Move.mapHom_agrees {μ ν : Move f f'} (θ : μ.map ≅ ν.map)
    (h : μ.iso = whiskerRightIso θ f ≪≫ ν.iso) (x : Aut μ.map) :
    μ.mapHom x = ν.mapHom (carryHom θ x) :=
  Iso.ext (by simp [Move.mapHom, h])

end Plain

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- An automorphism tensored with a further factor. -/
def besideHom {b b' : M} (g : b ⟶ b') (c : M) : Aut g →* Aut (tensorHom g (𝟙 c)) where
  toFun x := tensorIso x (Iso.refl _)
  map_one' := Iso.ext (HomFunctor.tensorHom₂_id _ _)
  map_mul' x y := Iso.ext (by
    show tensorHom₂ (y.hom ≫ x.hom) (𝟙 (𝟙 c)) =
      tensorHom₂ y.hom (𝟙 (𝟙 c)) ≫ tensorHom₂ x.hom (𝟙 (𝟙 c))
    rw [← HomFunctor.tensorHom₂_comp, Category.id_comp])

@[simp]
theorem besideHom_hom {b b' : M} (g : b ⟶ b') (c : M) (x : Aut g) :
    (besideHom g c x).hom = tensorHom₂ x.hom (𝟙 (𝟙 c)) :=
  rfl

/-- The square of the inverse associator is natural in cells in the first variable. -/
theorem associatorInvNatFirst_natural {b b' : M} {g g' : b ⟶ b'} (z : g ⟶ g') (c d : M) :
    tensorHom₂ z (𝟙 (𝟙 (tensorObj c d))) ▷ (associator b' c d).inv ≫
        (associatorInvNatFirst g' c d).hom =
      (associatorInvNatFirst g c d).hom ≫
        (associator b c d).inv ◁ tensorHom₂ (tensorHom₂ z (𝟙 (𝟙 c))) (𝟙 (𝟙 d)) := by
  have h := associatorInvNat_natural z (𝟙 (𝟙 c)) (𝟙 (𝟙 d))
  simp only [BicatSquare.IsNatural] at h
  rw [HomFunctor.tensorHom₂_id] at h
  simp only [associatorInvNatFirst]
  generalize associatorInvNat g (𝟙 c) (𝟙 d) = A at h ⊢
  generalize associatorInvNat g' (𝟙 c) (𝟙 d) = A' at h ⊢
  simp only [Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Iso.symm_hom, Category.assoc]
  rw [← h, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
  simp

/-- A loop after a 1-cell beside a further factor. -/
theorem tensorHom₂_outLoop {b b' : M} (g : b ⟶ b') (l : 𝟙 b' ⟶ 𝟙 b') (c : M) :
    tensorHom₂ (outLoop g l) (𝟙 (𝟙 c)) = outLoop (tensorHom g (𝟙 c)) (headLoop l c) := by
  have h := HomFunctor.tensorComp_natural (𝟙 g) (𝟙 (𝟙 c)) l (𝟙 (𝟙 c))
  simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp,
    Bicategory.whiskerLeft_id] at h
  have hr : (tensorComp g (𝟙 c) (𝟙 b') (𝟙 c)).hom ≫ tensorHom₂ (ρ_ g).hom (ρ_ (𝟙 c)).hom =
      tensorHom g (𝟙 c) ◁ (tensorId b' c).hom ≫ (ρ_ _).hom := by
    show _ ≫ tensor.map₂ (ρ_ (g ×ₘ 𝟙 c)).hom = _
    rw [tensor.map₂_right_unitor (g ×ₘ 𝟙 c)]
    exact Iso.inv_hom_id_assoc _ _
  have hl : tensorHom₂ (g ◁ l) (𝟙 (𝟙 c ≫ 𝟙 c)) ≫ tensorHom₂ (ρ_ g).hom (ρ_ (𝟙 c)).hom =
      tensorHom₂ (ρ_ g).hom (ρ_ (𝟙 c)).hom ≫ tensorHom₂ (outLoop g l) (𝟙 (𝟙 c)) := by
    rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp [outLoop]
  have e : tensorHom g (𝟙 c) ◁ tensorHom₂ l (𝟙 (𝟙 c)) ≫
        tensorHom g (𝟙 c) ◁ (tensorId b' c).hom ≫ (ρ_ _).hom =
      (tensorHom g (𝟙 c) ◁ (tensorId b' c).hom ≫ (ρ_ _).hom) ≫
        tensorHom₂ (outLoop g l) (𝟙 (𝟙 c)) := by
    rw [← hr, reassoc_of% h, hl, Category.assoc]
  conv_rhs => rw [outLoop, headLoop, whiskerLeft_comp, whiskerLeft_comp, Category.assoc,
    Category.assoc, e]
  simp

variable {a X Y : M} (m : tensorObj a a ⟶ a) {p : tensorObj a X ⟶ X}

/-- An automorphism of the multiplication at the head. -/
def pantsHom (c : M) : Aut m →* Aut (Forest.pantsHead m c) :=
  (beforeHom _ _).comp (besideHom m c)

/-- Three inputs at the head are two merges. -/
def tripleIso (Y : M) :
    Forest.pantsHead m (tensorObj a Y) ≫ Forest.pantsHead m Y ≅
      ((associator a a (tensorObj a Y)).inv ≫ (associator (tensorObj a a) a Y).inv) ≫
        tensorHom (tensorHom m (𝟙 a) ≫ m) (𝟙 Y) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (associator a a (tensorObj a Y)).inv
      (whiskerRightIso (associatorInvNatFirst m a Y) (tensorHom m (𝟙 Y))) ≪⊗≫
    whiskerLeftIso ((associator a a (tensorObj a Y)).inv ≫ (associator (tensorObj a a) a Y).inv)
      (compTensorRight (tensorHom m (𝟙 a)) m Y)

variable (μ₀ : Forest.Carries (Forest.pantsHead m X) p p) (f : Y ⟶ X)

/-- An automorphism of the product of three inputs on the first three letters. -/
def tripleHom : Aut (tensorHom m (𝟙 a) ≫ m) →* Aut (cons p (cons p (cons p f))) :=
  ((Move.merge f μ₀).comp (Move.merge (cons p f) μ₀)).mapHom.comp
    ((carryHom (tripleIso m Y).symm).comp
      ((beforeHom _ _).comp (besideHom (tensorHom m (𝟙 a) ≫ m) Y)))

variable {m}

/-- A loop after the multiplication at the head is the twist of the pair. -/
theorem pantsHom_outLoop (x : Aut (𝟙 a)) (y : Aut m) (hy : y.hom = outLoop m x.hom) :
    (Move.merge f μ₀).mapHom (pantsHom m Y y) = (Move.merge f μ₀).pull (letterLoop p f x) := by
  refine Move.mapHom_outLoop _ _ _ (headLoop x.hom Y) ?_ (letterLoop_hom p f x)
  simp only [pantsHom, MonoidHom.comp_apply, beforeHom_hom, besideHom_hom, hy,
    tensorHom₂_outLoop]
  exact (outLoop_comp₂ _ _ _).symm

/-- A cell on the first two inputs is that cell at the first merge. -/
theorem tripleHom_leftInner (y : Aut m) :
    tripleHom m μ₀ f (afterHom (tensorHom m (𝟙 a)) m (besideHom m a y)) =
      (Move.merge (cons p f) μ₀).mapHom (pantsHom m (tensorObj a Y) y) := by
  refine Eq.trans ?_ (Move.mapHom_comp_first (Move.merge f μ₀) (Move.merge (cons p f) μ₀)
    (pantsHom m (tensorObj a Y) y))
  refine congrArg ((Move.merge f μ₀).comp (Move.merge (cons p f) μ₀)).mapHom (Iso.ext ?_)
  have hc := SymmetricMonoidalBicategoryData.SwapWord.compTensorRight_natural
    (tensorHom₂ y.hom (𝟙 (𝟙 a))) (𝟙 m) Y
  simp only [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, Category.comp_id] at hc
  have hA := associatorInvNatFirst_natural (y.hom : m ⟶ m) a Y
  change (tripleIso m Y).hom ≫ ((associator a a (tensorObj a Y)).inv ≫
      (associator (tensorObj a a) a Y).inv) ◁
        tensorHom₂ (tensorHom₂ y.hom (𝟙 (𝟙 a)) ▷ m) (𝟙 (𝟙 Y)) ≫ (tripleIso m Y).inv =
    ((associator a a (tensorObj a Y)).inv ◁ tensorHom₂ y.hom (𝟙 (𝟙 (tensorObj a Y)))) ▷
      Forest.pantsHead m Y
  rw [← Category.assoc, Iso.comp_inv_eq]
  generalize (y.hom : m ⟶ m) = z at hA hc ⊢
  simp only [tripleIso]
  generalize associatorInvNatFirst m a Y = A at hA ⊢
  generalize compTensorRight (tensorHom m (𝟙 a)) m Y = C at hc ⊢
  dsimp [bicategoricalIsoComp, whiskerLeftIso, whiskerRightIso]
  symm
  calc _ = 𝟙 _ ⊗≫ (associator a a (tensorObj a Y)).inv ◁
        (tensorHom₂ z (𝟙 (𝟙 (tensorObj a Y))) ▷ (associator a a Y).inv ≫ A.hom) ▷
          tensorHom m (𝟙 Y) ⊗≫ _ ◁ C.hom := by bicategory
    _ = 𝟙 _ ⊗≫ (associator a a (tensorObj a Y)).inv ◁ A.hom ▷ tensorHom m (𝟙 Y) ⊗≫
        ((associator a a (tensorObj a Y)).inv ≫ (associator (tensorObj a a) a Y).inv) ◁
          (tensorHom₂ (tensorHom₂ z (𝟙 (𝟙 a))) (𝟙 (𝟙 Y)) ▷ tensorHom m (𝟙 Y) ≫ C.hom) := by
      rw [hA]; bicategory
    _ = _ := by rw [hc]; bicategory

end BordismPresentation.Push
