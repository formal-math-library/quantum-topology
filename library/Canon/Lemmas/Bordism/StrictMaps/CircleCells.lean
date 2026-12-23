/-
The cells of the circle and their values under a strict homomorphism.
-/
import Canon.Bordism.BordismBicatCells
import Canon.Bordism.CircleCells.PlanarModels
import Canon.Lemmas.Bordism.StrictMaps.CellValues

/-!
# The values of the cells of the circle

Cells of a bicategory of bordisms are cells of the circle (`BordismB.MonoidalCells.IsCircleCells`)
by a condition on their bordisms and classes of bordisms.  These are cells of the bordism
bicategory itself, and they satisfy the same condition there.

## Main results

* `BordismB.StrictMaps.exists_isCircleCells_iff`: cells have planar models for which they are cells
  of the circle exactly if their values have.
-/

open CategoryTheory Bicategory

open scoped ComplexConjugate

namespace BordismB.StrictMaps

variable {M : SymMonBicat.{1, 1, 1}} {F : StrictPseudofunctor M (BordismBicat 1)}
  (K : MonoidalCells 1 M F.obj F.map F.map₂)

section Pieces

variable {x y z x' y' : M.carrier} {X Y Z X' Y' : (BordismBicat 1).carrier}

/-- The first piece of a composite is that of the value. -/
theorem inl_heq (f : x ⟶ y) (g : y ⟶ z) (u : X ⟶ Y) (v : Y ⟶ Z) [hf : IsHomValue K f u]
    [hg : IsHomValue K g v] : HEq (K.inl f g) ((BordismBicat.monoidalCells 1).inl u v) := by
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hf
  obtain ⟨-, rfl, ⟨⟩⟩ := hg
  exact cast_heq _ _

/-- The second piece of a composite is that of the value. -/
theorem inr_heq (f : x ⟶ y) (g : y ⟶ z) (u : X ⟶ Y) (v : Y ⟶ Z) [hf : IsHomValue K f u]
    [hg : IsHomValue K g v] : HEq (K.inr f g) ((BordismBicat.monoidalCells 1).inr u v) := by
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hf
  obtain ⟨-, rfl, ⟨⟩⟩ := hg
  exact cast_heq _ _

/-- The first summand of a tensor product is that of the value. -/
theorem sumInl_heq (f : x ⟶ x') (g : y ⟶ y') (u : X ⟶ X') (v : Y ⟶ Y') [hf : IsHomValue K f u]
    [hg : IsHomValue K g v] : HEq (K.sumInl f g) ((BordismBicat.monoidalCells 1).sumInl u v) := by
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hf
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hg
  exact cast_heq _ _

/-- The second summand of a tensor product is that of the value. -/
theorem sumInr_heq (f : x ⟶ x') (g : y ⟶ y') (u : X ⟶ X') (v : Y ⟶ Y') [hf : IsHomValue K f u]
    [hg : IsHomValue K g v] : HEq (K.sumInr f g) ((BordismBicat.monoidalCells 1).sumInr u v) := by
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hf
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hg
  exact cast_heq _ _

/-- A bordism has the points of its value. -/
theorem carrier_eq (f : x ⟶ y) (u : X ⟶ Y) [hf : IsHomValue K f u] :
    (F.map f).carrier = u.carrier :=
  MonoidalCells.carrier_congr hf.goesTo.1 hf.goesTo.2.1 hf.goesTo.2.2

end Pieces

/-- Existence over equal types. -/
theorem exists_iff_of_heq {α β : Type} (h : α = β) {p : α → Prop} {q : β → Prop}
    (H : ∀ a b, HEq a b → (p a ↔ q b)) : (∃ a, p a) ↔ ∃ b, q b := by
  subst h
  exact exists_congr fun a => H a a HEq.rfl

/-- Complex conjugation in equal models. -/
theorem conj_iff_of_heq {W W' : Type} (h : W = W') {ι : W → ℂ} {ι' : W' → ℂ} (hι : HEq ι ι')
    {σ : W → W} {σ' : W' → W'} (hσ : HEq σ σ') :
    (∀ p, ι (σ p) = conj (ι p)) ↔ ∀ p, ι' (σ' p) = conj (ι' p) := by
  subst h
  cases hι
  cases hσ
  rfl

variable {a : M.carrier} {A : (BordismBicat 1).carrier} [ha : IsObjValue K a A]
  {m : M.monoidal.tensorObj a a ⟶ a} {m' : (BordismBicat 1).monoidal.tensorObj A A ⟶ A}
  [hm : IsHomValue K m m'] {β : m ⟶ M.symmetric.braiding.bApp a a ≫ m}
  {β' : m' ⟶ (BordismBicat 1).symmetric.braiding.bApp A A ≫ m'} [hβ : IsCellValue K β β']

include ha hm hβ in
/-- A 2-cell is a braiding of the circle exactly if its value is. -/
theorem isCircleBraiding_iff {ι : (F.map m).carrier → ℂ} {ι' : m'.carrier → ℂ} (hι : HEq ι ι') :
    K.IsCircleBraiding m ι β ↔ (BordismBicat.monoidalCells 1).IsCircleBraiding m' ι' β' := by
  let Φ : ∀ {T A : ClosedOrientedManifold 1} (B : BordismB T T) (W X : BordismB T A),
      TwoBordism.Class W X → (W.carrier → ℂ) → (B.carrier → X.carrier) →
        (W.carrier → X.carrier) → Prop := fun B W X a ι i j =>
    ∃ f c ψ, IsProduct B f c ∧ a.IsMappingCylinder ψ ∧
      IsLegExchange ι W.inCollar f (fun p => i (c p)) j ψ
  change Φ (F.map (M.symmetric.braiding.bApp a a)) (F.map m) _ (F.map₂ β) ι (K.inl _ m)
    (K.inr _ m) ↔ Φ ((BordismBicat 1).symmetric.braiding.bApp A A) m' _ β' ι'
      ((BordismBicat.monoidalCells 1).inl _ m') ((BordismBicat.monoidalCells 1).inr _ m')
  refine iff_of_eq ?_
  congr 1
  all_goals first
    | exact IsObjValue.eq K
    | exact (IsHomValue.goesTo K).2.2
    | exact IsCellValue.heq K
    | apply inl_heq
    | apply inr_heq

include ha hm hβ in
/-- **Cells are cells of the circle exactly if their values are.** -/
theorem exists_isCircleCells_iff {e : M.monoidal.tensorUnit.unit ⟶ a}
    {e' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ A} [he : IsHomValue K e e']
    {α : M.monoidal.tensorHom m (𝟙 a) ≫ m ⟶
      M.monoidal.assocApp a a a ≫ M.monoidal.tensorHom (𝟙 a) m ≫ m}
    {α' : (BordismBicat 1).monoidal.tensorHom m' (𝟙 A) ≫ m' ⟶
      (BordismBicat 1).monoidal.assocApp A A A ≫ (BordismBicat 1).monoidal.tensorHom (𝟙 A) m' ≫ m'}
    [hα : IsCellValue K α α']
    {l : M.monoidal.tensorHom e (𝟙 a) ≫ m ⟶ M.monoidal.tensorUnit.lApp a}
    {l' : (BordismBicat 1).monoidal.tensorHom e' (𝟙 A) ≫ m' ⟶
      (BordismBicat 1).monoidal.tensorUnit.lApp A} [hl : IsCellValue K l l']
    {r : M.monoidal.tensorHom (𝟙 a) e ≫ m ⟶ M.monoidal.tensorUnit.rApp a}
    {r' : (BordismBicat 1).monoidal.tensorHom (𝟙 A) e' ≫ m' ⟶
      (BordismBicat 1).monoidal.tensorUnit.rApp A} [hr : IsCellValue K r r']
    {θ : 𝟙 a ⟶ 𝟙 a} {θ' : 𝟙 A ⟶ 𝟙 A} [hθ : IsCellValue K θ θ'] :
    (∃ (ι : (F.map m).carrier → ℂ) (κ : (F.map e).carrier → ℂ),
        K.IsCircleCells m ι κ α l r β θ) ↔
      ∃ (ι : m'.carrier → ℂ) (κ : e'.carrier → ℂ),
        (BordismBicat.monoidalCells 1).IsCircleCells m' ι κ α' l' r' β' θ' := by
  have hc := carrier_eq K m m'
  have hd := carrier_eq K e e'
  refine exists_iff_of_heq (congrArg (· → ℂ) hc) fun ι ι' hι => ?_
  refine exists_iff_of_heq (congrArg (· → ℂ) hd) fun κ κ' hκ => ?_
  refine and_congr (iff_of_eq ?_) (and_congr (iff_of_eq ?_) ?_)
  rotate_left 2
  · refine exists_iff_of_heq (congrArg (fun C : Type => C → C) hc) fun σ σ' hσ => ?_
    refine exists_iff_of_heq (congrArg (fun C : Type => C → C) hd) fun δ δ' hδ => ?_
    refine and_congr (conj_iff_of_heq hc hι hσ) (and_congr (conj_iff_of_heq hd hκ hδ)
      (and_congr (iff_of_eq ?_) (and_congr (iff_of_eq ?_) (and_congr (iff_of_eq ?_)
        (and_congr (isCircleBraiding_iff K hι) (iff_of_eq ?_))))))
    all_goals
      congr 1
      all_goals first
        | exact IsObjValue.eq K
        | exact (IsHomValue.goesTo K).2.2
        | exact IsCellValue.heq K
        | apply inl_heq
        | apply inr_heq
        | apply sumInl_heq
        | apply sumInr_heq
  all_goals
    congr 1
    all_goals first
      | exact IsObjValue.eq K
      | exact (IsHomValue.goesTo K).2.2

end BordismB.StrictMaps
