/-
Moves of the middle of a circle outside the moved diagonal change the cup.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.CupFixers
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.MovedHalves

/-!
# Changed cups

Let two halves be read through conjugations as a cap and a cup with halves of a circle, and let
`G` move their middle by an injective family which fixes the second half, as the moves of both
points along the same loop do.  The cup has no more fixers than `G` has elements, so every other
invertible move of the middle changes the cup.

## Main results

* `FusionFieldTheory.Boundary.exists_changedCup`: **the other moves change the cup.**
* `FusionFieldTheory.Boundary.exists_label_of_changedCup`: **the label of the moved halves** gets
  nothing from the selected label.
-/

open CategoryTheory MonoidalOpposite TensorCat TensorCat.FinBimodCat TensorCat.VecG
open CobordismLow.DimensionTwo.DualPart (IsInvertible)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)
open TensorCat.FinBimodCat (regular)

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {k : Type} [Field k] [CharZero k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {R : Dualizable.TCReading k C} {c : FinBimodCat k (vect k) E}
  {adj : R.one c ⊣ R.one P.evaluation} {X : R.pt (vect k) ⟶ R.pt E} {φ : R.one c ⟶ X}
  {ε : X ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k))}

/-- **The other moves change the cup.**  A move of the middle other than those of an injective
family over `G` fixing the second half is read as a move of the middle of the cap and the cup
which changes the cup. -/
theorem exists_changedCup (h : CircleHalves P R adj φ ε) (F : B ⥤ᵖ C) {a b e : B}
    [(F.mapFunctor a b).Faithful] (e₀ : Bicategory.Equivalence (F.obj a) (R.pt (vect k)))
    (e₁ : Bicategory.Equivalence (F.obj b) (R.pt E)) {f T : a ⟶ b} {g : b ⟶ a}
    (j₁ : F.map f ≅ (e₀.hom ≫ R.one c) ≫ e₁.inv)
    (j₂ : F.map g ≅ e₁.hom ≫ R.one P.evaluation ≫ e₀.inv)
    (m : F.map T ≅ (e₀.hom ≫ X) ≫ e₁.inv) (cf : f ⟶ T) (cg : T ≫ g ⟶ 𝟙 a)
    (hcf : F.map₂ cf ≫ m.hom = j₁.hom ≫ (e₀.hom ◁ φ) ▷ e₁.inv)
    (hcg : F.map₂ cg ≫ (F.mapId a).hom ≫ e₀.unit.hom ≫ e₀.hom ◁ (λ_ e₀.inv).inv =
      (conjugateMapCompIso F e₀ e₁ m j₂).hom ≫ e₀.hom ◁ (ε ▷ e₀.inv))
    {Fa : e ⟶ a} (hFa : IsInvertible Fa) {F₁ : e ⟶ b} (w : Fa ≫ T ≅ F₁)
    (D : G → (F₁ ⟶ F₁)) (hD : ∀ s, IsIso (D s)) (hinj : Function.Injective D)
    (hfix : ∀ s, D s ▷ g ≫ w.inv ▷ g ≫ (α_ Fa T g).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom =
      w.inv ▷ g ≫ (α_ Fa T g).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom)
    {M : F₁ ⟶ F₁} [IsIso M] (hM : ∀ s, D s ≠ M) :
    ∃ (θ : f ≫ g ⟶ 𝟙 a) (M' : X ⟶ X), IsIso M' ∧ M' ▷ R.one P.evaluation ≫ ε ≠ ε ∧
      (α_ Fa f g).inv ≫ (Fa ◁ cf ≫ w.hom ≫ M) ▷ g ≫
          w.inv ▷ g ≫ (α_ Fa T g).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom = Fa ◁ θ ≫ (ρ_ Fa).hom ∧
      F.map₂ θ ≫ (F.mapId a).hom ≫ e₀.unit.hom ≫ e₀.hom ◁ (λ_ e₀.inv).inv =
        (conjugateMapCompIso F e₀ e₁ j₁ j₂).hom ≫
          e₀.hom ◁ (((φ ≫ M') ▷ R.one P.evaluation ≫ ε) ▷ e₀.inv) := by
  obtain ⟨σ, hσinj, hσiso, hσfix, hσ⟩ := exists_movedMiddle hFa w cf cg
  obtain ⟨τ, hτinj, hτiso, hτfix, hτ⟩ := exists_movedReading F e₀ e₁ j₁ j₂ m φ ε cf cg hcf hcg
  obtain ⟨ι, hι⟩ := exists_injective_cupFixers h
  refine ⟨_, τ (σ M), hτiso _ (hσiso M inferInstance), fun h' ↦ ?_, hσ M, hτ (σ M)⟩
  let d (s : G) : {N : X ⟶ X // IsIso N ∧ N ▷ R.one P.evaluation ≫ ε = ε} :=
    ⟨τ (σ (D s)), hτiso _ (hσiso _ (hD s)), hτfix _ (hσfix _ (hfix s))⟩
  have hd : Function.Injective d := fun s t e ↦ hinj (hσinj (hτinj (congrArg Subtype.val e)))
  obtain ⟨s, hs⟩ := Finite.surjective_of_injective (hι.comp hd)
    (ι ⟨τ (σ M), hτiso _ (hσiso M inferInstance), h'⟩)
  exact hM s (hσinj (hτinj (congrArg Subtype.val (hι hs))))

/-- **The label of the moved halves.** Pasted with such a move, the halves are read as a label
of the composite of the coevaluation and the evaluation, to which no morphism but zero comes from
the transpose of the selected label. -/
theorem exists_label_of_changedCup (h : CircleHalves P R adj φ ε)
    {A : G → (h.left ≫ h.right ⟶ h.left ≫ h.right)} (S : LoopSelection h A)
    {Q : FinBimodCat k (vect k) (vect k)} (cQ : Composite c P.evaluation Q)
    (L : (c ⟶ c) ≌ (Q ⟶ regular (vect k))) [L.functor.Additive]
    (hL : ∀ Y, R.two Y ▷ R.one P.evaluation ≫ h.adj'.counit =
      (R.comp cQ).hom ≫ R.two (L.functor.obj Y) ≫ (R.unit (vect k)).hom)
    (F : B ⥤ᵖ C) {a b e : B} [(F.mapFunctor a b).Faithful]
    (e₀ : Bicategory.Equivalence (F.obj a) (R.pt (vect k)))
    (e₁ : Bicategory.Equivalence (F.obj b) (R.pt E)) {f T : a ⟶ b} {g : b ⟶ a}
    (j₁ : F.map f ≅ (e₀.hom ≫ R.one c) ≫ e₁.inv)
    (j₂ : F.map g ≅ e₁.hom ≫ R.one P.evaluation ≫ e₀.inv)
    (m : F.map T ≅ (e₀.hom ≫ X) ≫ e₁.inv) (cf : f ⟶ T) (cg : T ≫ g ⟶ 𝟙 a)
    (hcf : F.map₂ cf ≫ m.hom = j₁.hom ≫ (e₀.hom ◁ φ) ▷ e₁.inv)
    (hcg : F.map₂ cg ≫ (F.mapId a).hom ≫ e₀.unit.hom ≫ e₀.hom ◁ (λ_ e₀.inv).inv =
      (conjugateMapCompIso F e₀ e₁ m j₂).hom ≫ e₀.hom ◁ (ε ▷ e₀.inv))
    {Fa : e ⟶ a} (hFa : IsInvertible Fa) {F₁ : e ⟶ b} (w : Fa ≫ T ≅ F₁)
    (D : G → (F₁ ⟶ F₁)) (hD : ∀ s, IsIso (D s)) (hinj : Function.Injective D)
    (hfix : ∀ s, D s ▷ g ≫ w.inv ▷ g ≫ (α_ Fa T g).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom =
      w.inv ▷ g ≫ (α_ Fa T g).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom)
    {M : F₁ ⟶ F₁} [IsIso M] (hM : ∀ s, D s ≠ M) :
    ∃ (θ : f ≫ g ⟶ 𝟙 a) (x : Q ⟶ regular (vect k))
      (i : F.map (f ≫ g) ≅ e₀.hom ≫ R.one Q ≫ e₀.inv),
      (∀ z : L.functor.obj S.label ⟶ x, z = 0) ∧
      (α_ Fa f g).inv ≫ (Fa ◁ cf ≫ w.hom ≫ M) ▷ g ≫
          w.inv ▷ g ≫ (α_ Fa T g).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom = Fa ◁ θ ≫ (ρ_ Fa).hom ∧
      F.map₂ θ ≫ (F.mapId a).hom ≫ e₀.unit.hom ≫ e₀.hom ◁ (λ_ e₀.inv).inv =
        i.hom ≫ e₀.hom ◁ ((R.two x ≫ (R.unit (vect k)).hom) ▷ e₀.inv) := by
  obtain ⟨θ, M', hiso, hne, hθ, hread⟩ :=
    exists_changedCup h F e₀ e₁ j₁ j₂ m cf cg hcf hcg hFa w D hD hinj hfix hM
  obtain ⟨x, hx⟩ := R.exists_two ((R.comp cQ).inv ≫
    ((φ ≫ M') ▷ R.one P.evaluation ≫ ε) ≫ (R.unit (vect k)).inv)
  have hx' : (φ ≫ M') ▷ R.one P.evaluation ≫ ε =
      (R.comp cQ).hom ≫ R.two x ≫ (R.unit (vect k)).hom := by simp [hx]
  refine ⟨θ, x, conjugateMapCompIso F e₀ e₁ j₁ j₂ ≪≫
    Bicategory.whiskerLeftIso e₀.hom (Bicategory.whiskerRightIso (R.comp cQ) e₀.inv),
    fun z ↦ eq_zero_of_moved_circle cQ L hL S x M' hne hx' z, hθ, ?_⟩
  rw [hread, hx']
  simp

end FusionFieldTheory.Boundary
