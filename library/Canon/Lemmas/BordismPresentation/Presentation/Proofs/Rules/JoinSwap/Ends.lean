/-
A scalar absorbed at the two ends of a row.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.JoinSwap.Absorb

/-!
# Scalars absorbed at the ends

When some square compares the multiplication after the unit with the right unit constraint, every
2-cell at the unit is that of a scalar absorbed.  When this cell is a counit of a
biadjunction inside the composite `Q = u ≫ t ≫ e`, a scalar absorbed before `e` is the counit.

## Main definitions

* `BordismPresentation.ScalarSlide.actRight`: `x` inserted in the right unit constraint is `x`.

## Main results

* `BordismPresentation.ScalarSlide.exists_absorb_unit`, `exists_emit_unit`: the scalar after the
  unit.
* `BordismPresentation.ScalarSlide.absorb_counit`, `emit_counit`: the scalar before `e`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.BicatSquare Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.ScalarSlide

variable {M : Type u} [Bicategory.{w, v} M] [Canon.SymmetricMonoidalBicategory M] {a : M}

/-- The right unit constraint of `a` as an action of `a` on the unit object. -/
abbrev rightAction (a : M) : tensorObj a (unit : M) ⟶ a :=
  (Canon.SymmetricMonoidalBicategoryData.rightUnitor a).inv

/-- `x` inserted in the right unit constraint is `x`. -/
def actRight (x : (unit : M) ⟶ a) : act x (rightAction a) ≅ x :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerRightIso rightUnitorUnitIso.symm _ ≪≫
      (rightUnitorNat x).symm) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso x (Canon.SymmetricMonoidalBicategoryData.rightUnitor a).unit.symm ≪≫ ρ_ x

/-- `x` inserted in the right unit constraint is natural in `x`. -/
theorem actRight_natural {x x' : (unit : M) ⟶ a} (η : x ⟶ x') :
    actMap η (rightAction a) ≫ (actRight x').hom = (actRight x).hom ≫ η := by
  have h := SymmetricMonoidalBicategory.isNatural_rightUnitorNat η
  have h' : (Canon.SymmetricMonoidalBicategoryData.rightUnitor (unit : M)).hom ◁
      tensorHom₂ η (𝟙 (𝟙 unit)) ≫ (rightUnitorNat x').inv =
        (rightUnitorNat x).inv ≫ η ▷ (Canon.SymmetricMonoidalBicategoryData.rightUnitor a).hom := by
    simp only [IsNatural] at h
    rw [Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
  simp only [actMap, actRight, rightAction]
  generalize rightUnitorNat x = n, rightUnitorNat x' = n' at h' ⊢
  generalize (rightUnitorUnitIso (B := M)).symm = g
  generalize tensorHom₂ η (𝟙 (𝟙 unit)) = P at h' ⊢
  generalize Canon.SymmetricMonoidalBicategoryData.rightUnitor a = r at n n' h' ⊢
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ ((Canon.SymmetricMonoidalBicategoryData.leftUnitor (unit : M)).inv ◁ P ≫
          g.hom ▷ tensorHom x' (𝟙 unit)) ▷ r.inv ⊗≫ n'.inv ▷ r.inv ⊗≫ x' ◁ r.unit.inv ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ g.hom ▷ tensorHom x (𝟙 unit) ▷ r.inv ⊗≫
          ((Canon.SymmetricMonoidalBicategoryData.rightUnitor (unit : M)).hom ◁ P ≫ n'.inv) ▷
            r.inv ⊗≫ x' ◁ r.unit.inv ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ g.hom ▷ tensorHom x (𝟙 unit) ▷ r.inv ⊗≫ n.inv ▷ r.inv ⊗≫
          (η ▷ (r.hom ≫ r.inv) ≫ x' ◁ r.unit.inv) ⊗≫ 𝟙 _ := by rw [h']; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

section Unit

variable (Q : (unit : M) ⟶ unit) {x : (unit : M) ⟶ a} {m : tensorObj a a ⟶ a} {t : a ⟶ a}
  (e : BicatSquare (rightAction a) m (tensorHom (𝟙 a) x) (𝟙 a))
  (s : (Canon.SymmetricMonoidalBicategoryData.leftUnitor a).hom ≅ tensorHom x (𝟙 a) ≫ m)
  (c : tensorHom t (𝟙 a) ≫ m ≅ m ≫ t)

/-- After the unit, `y` inserted in the multiplication is `y`. -/
abbrev actAfterUnit (y : (unit : M) ⟶ a) : x ≫ act y m ≅ y :=
  slide y e ≪≫ ρ_ _ ≪≫ actRight y

/-- After the unit, a changed 1-cell inserted is the change. -/
theorem whiskerLeft_actMap {y y' : (unit : M) ⟶ a} (η : y ⟶ y') :
    x ◁ actMap η m = (actAfterUnit e y).hom ≫ η ≫ (actAfterUnit e y').inv := by
  have k := slide_natural η e
  rw [← Category.assoc, Iso.eq_comp_inv]
  simp only [actAfterUnit]
  generalize slide y e = σ, slide y' e = σ' at k ⊢
  simp only [Iso.trans_hom, Category.assoc]
  rw [reassoc_of% k, rightUnitor_naturality_assoc, actRight_natural]

include e in
/-- **After the unit every 2-cell into the row is a scalar absorbed.** -/
theorem exists_absorb_unit (ψ : x ≫ scalar Q a ⟶ x ≫ t) :
    ∃ μ, x ◁ absorb Q x s c μ = ψ := by
  refine ⟨(actAfterUnit e (Q ≫ x)).inv ≫ x ◁ (scalarStart Q x s).inv ≫ ψ ≫
    x ◁ (absorbEnd x s c).inv ≫ (actAfterUnit e (x ≫ t)).hom, ?_⟩
  rw [absorb, whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_actMap e]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom,
    Category.comp_id]

include e in
/-- **After the unit every 2-cell out of the row is a scalar emitted.** -/
theorem exists_emit_unit (ψ : x ≫ t ⟶ x ≫ scalar Q a) :
    ∃ μ, x ◁ emit Q x s c μ = ψ := by
  refine ⟨(actAfterUnit e (x ≫ t)).inv ≫ x ◁ (absorbEnd x s c).hom ≫ ψ ≫
    x ◁ (scalarStart Q x s).hom ≫ (actAfterUnit e (Q ≫ x)).hom, ?_⟩
  rw [emit, whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_actMap e]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv,
    Category.comp_id]

end Unit

section Counit

variable {x : (unit : M) ⟶ a} {e : a ⟶ (unit : M)} {t : a ⟶ a}

/-- **A scalar absorbed before `e` is the counit.** -/
theorem absorb_counit (ν : 𝟙 (unit : M) ⟶ x ≫ e) (μ : e ≫ x ⟶ 𝟙 a)
    (h₂ : rightZigzag ν μ = (ρ_ e).hom ≫ (λ_ e).inv)
    (Ω : scalar (x ≫ t ≫ e) a ⟶ t)
    (hΩ : x ◁ Ω = (scalarSlide (x ≫ t ≫ e) x).hom ≫ (scalarUnit (x ≫ t ≫ e)).hom ▷ x ≫
      (𝟙 _ ⊗≫ (x ≫ t) ◁ μ ⊗≫ 𝟙 (x ≫ t))) :
    (scalarSlide (x ≫ t ≫ e) e).hom ≫ Ω ▷ e =
      𝟙 _ ⊗≫ e ◁ (scalarUnit (x ≫ t ≫ e)).hom ⊗≫ μ ▷ (t ≫ e) ⊗≫ 𝟙 _ := by
  have hn := isNatural_slide (x ≫ t ≫ e) (e := leftUnitorNat (𝟙 (unit : M)))
    (e₁ := leftUnitorNat (x ≫ e)) (η := ν) (θ := ν)
    (SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_natural ν)
  change IsNatural (scalarSlide _ (𝟙 (unit : M))) (scalarSlide _ (x ≫ e)) ν ν at hn
  rw [scalarSlide_id, scalarSlide_comp] at hn
  generalize scalarUnit (x ≫ t ≫ e) = ξ at hΩ ⊢
  generalize scalarSlide (x ≫ t ≫ e) x = σ at hΩ hn
  generalize scalarSlide (x ≫ t ≫ e) e = τ at hn ⊢
  generalize scalar (x ≫ t ≫ e) (unit : M) = S at ξ σ τ hn ⊢
  generalize scalar (x ≫ t ≫ e) a = S' at σ τ Ω hΩ hn ⊢
  simp only [IsNatural, BicatSquare.comp, BicatSquare.idSides] at hn
  dsimp [whiskerLeftIso, whiskerRightIso] at hn
  calc
    _ = 𝟙 _ ⊗≫ ((ρ_ e).hom ≫ (λ_ e).inv) ▷ S ⊗≫ τ.hom ⊗≫ Ω ▷ e ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ e ◁ ν ▷ S ⊗≫ (μ ▷ (e ≫ S) ≫ 𝟙 a ◁ (τ.hom ≫ Ω ▷ e)) ⊗≫ 𝟙 _ := by
      rw [← h₂]; dsimp [rightZigzag]; bicategory
    _ = 𝟙 _ ⊗≫ e ◁ (ν ▷ S ≫ (α_ _ _ _).hom ≫ x ◁ τ.hom) ⊗≫ e ◁ (x ◁ Ω) ▷ e ⊗≫
          μ ▷ (t ≫ e) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e ◁ (ν ▷ S ≫ (α_ _ _ _).hom ≫ x ◁ τ.hom ≫ (α_ _ _ _).inv ≫ σ.hom ▷ e ≫
            (α_ _ _ _).hom) ⊗≫
          e ◁ ξ.hom ▷ (x ≫ e) ⊗≫ (e ≫ x ≫ t) ◁ μ ▷ e ⊗≫ μ ▷ (t ≫ e) ⊗≫ 𝟙 _ := by
      rw [hΩ]; bicategory
    _ = 𝟙 _ ⊗≫ e ◁ (S ◁ ν ≫ ξ.hom ▷ (x ≫ e)) ⊗≫ (e ≫ x ≫ t) ◁ μ ▷ e ⊗≫ μ ▷ (t ≫ e) ⊗≫
          𝟙 _ := by rw [hn]; bicategory
    _ = 𝟙 _ ⊗≫ e ◁ ξ.hom ⊗≫ (e ≫ x ≫ t) ◁ rightZigzag ν μ ⊗≫ μ ▷ (t ≫ e) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; dsimp [rightZigzag]; bicategory
    _ = _ := by rw [h₂]; bicategory

/-- **A scalar emitted before `e` is the dagger of the counit.** -/
theorem emit_counit (νd : x ≫ e ⟶ 𝟙 (unit : M)) (μd : 𝟙 a ⟶ e ≫ x)
    (h : leftZigzag μd νd = (λ_ e).hom ≫ (ρ_ e).inv)
    (Ω : t ⟶ scalar (x ≫ t ≫ e) a)
    (hΩ : x ◁ Ω ≫ (scalarSlide (x ≫ t ≫ e) x).hom ≫ (scalarUnit (x ≫ t ≫ e)).hom ▷ x =
      𝟙 _ ⊗≫ (x ≫ t) ◁ μd ⊗≫ 𝟙 ((x ≫ t ≫ e) ≫ x)) :
    Ω ▷ e ≫ (scalarSlide (x ≫ t ≫ e) e).inv =
      𝟙 _ ⊗≫ μd ▷ (t ≫ e) ⊗≫ e ◁ (scalarUnit (x ≫ t ≫ e)).inv ⊗≫ 𝟙 _ := by
  have hn := isNatural_slide (x ≫ t ≫ e) (e := leftUnitorNat (x ≫ e))
    (e₁ := leftUnitorNat (𝟙 (unit : M))) (η := νd) (θ := νd)
    (SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_natural νd)
  change IsNatural (scalarSlide _ (x ≫ e)) (scalarSlide _ (𝟙 (unit : M))) νd νd at hn
  rw [scalarSlide_id, scalarSlide_comp] at hn
  generalize scalarUnit (x ≫ t ≫ e) = ξ at hΩ ⊢
  generalize scalarSlide (x ≫ t ≫ e) x = σ at hΩ hn
  generalize scalarSlide (x ≫ t ≫ e) e = τ at hn ⊢
  generalize scalar (x ≫ t ≫ e) (unit : M) = S at ξ σ τ hn ⊢
  generalize scalar (x ≫ t ≫ e) a = S' at σ τ Ω hΩ hn ⊢
  simp only [IsNatural, BicatSquare.comp, BicatSquare.idSides] at hn
  dsimp [whiskerLeftIso, whiskerRightIso] at hn
  have hΩ' : x ◁ Ω ≫ σ.hom =
      (𝟙 _ ⊗≫ (x ≫ t) ◁ μd ⊗≫ 𝟙 ((x ≫ t ≫ e) ≫ x)) ≫ ξ.inv ▷ x := by
    rw [← hΩ, Category.assoc, Category.assoc, hom_inv_whiskerRight, Category.comp_id]
  have hτ : τ.inv = 𝟙 _ ⊗≫ μd ▷ (S' ≫ e) ⊗≫ e ◁ σ.hom ▷ e ⊗≫ (e ≫ S) ◁ νd ⊗≫ 𝟙 _ := by
    calc
      _ = τ.inv ⊗≫ ((λ_ e).hom ≫ (ρ_ e).inv) ▷ S ⊗≫ 𝟙 _ := by bicategory
      _ = τ.inv ⊗≫ μd ▷ (e ≫ S) ⊗≫ e ◁ (νd ▷ S ≫ (λ_ S).hom ≫ (ρ_ S).inv) ⊗≫ 𝟙 _ := by
        rw [← h]; dsimp [leftZigzag]; bicategory
      _ = τ.inv ⊗≫ (μd ▷ (e ≫ S) ≫ (e ≫ x) ◁ τ.hom) ⊗≫ e ◁ σ.hom ▷ e ⊗≫ (e ≫ S) ◁ νd ⊗≫
            𝟙 _ := by rw [hn]; bicategory
      _ = (τ.inv ≫ τ.hom) ⊗≫ μd ▷ (S' ≫ e) ⊗≫ e ◁ σ.hom ▷ e ⊗≫ (e ≫ S) ◁ νd ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ (Ω ▷ e) ≫ μd ▷ (S' ≫ e)) ⊗≫ e ◁ σ.hom ▷ e ⊗≫ (e ≫ S) ◁ νd ⊗≫
          𝟙 _ := by rw [hτ]; bicategory
    _ = 𝟙 _ ⊗≫ μd ▷ (t ≫ e) ⊗≫ e ◁ (x ◁ Ω ≫ σ.hom) ▷ e ⊗≫ (e ≫ S) ◁ νd ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ μd ▷ (t ≫ e) ⊗≫ (e ≫ x ≫ t) ◁ μd ▷ e ⊗≫
          e ◁ (ξ.inv ▷ (x ≫ e) ≫ S ◁ νd) ⊗≫ 𝟙 _ := by rw [hΩ']; bicategory
    _ = 𝟙 _ ⊗≫ μd ▷ (t ≫ e) ⊗≫ (e ≫ x ≫ t) ◁ leftZigzag μd νd ⊗≫ e ◁ ξ.inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; dsimp [leftZigzag]; bicategory
    _ = _ := by rw [h]; bicategory

end Counit

end BordismPresentation.ScalarSlide
