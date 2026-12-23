/-
Cups and caps between signed rows of a symmetric Frobenius object, read as planar pieces.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Path
import Canon.Lemmas.Tangle.Coloured.ValueCup

/-!
# Readings of events between vertical strands

The coevaluation and the evaluation of either direction, with passive signed strands beside them,
read as the paths of a cup and of a cap.

## Main results

* `DefectTQFT.FrobeniusNetwork.reads_cup`, `DefectTQFT.FrobeniusNetwork.reads_cap`: events at
  the left end of a row.
* `DefectTQFT.FrobeniusNetwork.Reads.listWhiskerLeft`: events behind passive strands.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj TangleB.RibbonCat Autonomous
  Autonomous.WordCat

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A : C) [FrobeniusObj A]

omit [FrobeniusObj A] in
/-- The signed copies of the object with the given signs. -/
abbrev row (l : List Bool) : List (C × Bool) :=
  l.map fun b => (A, b)

/-- The criterion for a reading between rows given by their signs. -/
theorem reads_of_comp_eq {l m : List Bool} {f : listObj signedObj (row A l) ⟶
    listObj signedObj (row A m)} {g : pow A l.length ⟶ pow A m.length}
    (h : f ≫ (rowIso A m).hom = (rowIso A l).hom ≫ g) : Reads A f g := by
  refine ⟨l, m, rfl, rfl, rfl, rfl, ?_⟩
  simp only [castIso_refl, Iso.refl_hom, Iso.refl_inv, eqToHom_refl, Category.id_comp,
    Category.comp_id]
  rw [← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

/-- A reading stays one behind a passive strand. -/
theorem Reads.cons {v w : List (C × Bool)} {p q : ℕ}
    {f : listObj signedObj v ⟶ listObj signedObj w} {g : pow A p ⟶ pow A q}
    (h : Reads A f g) (b : Bool) :
    Reads A (v := (A, b) :: v) (w := (A, b) :: w) (p := p + 1) (q := q + 1)
      (signedObj (A, b) ◁ f) (A ◁ g) := by
  obtain ⟨l, m, rfl, rfl, rfl, rfl, rfl⟩ := h
  refine reads_of_comp_eq A (l := b :: l) (m := b :: m) ?_
  show (signedObj (A, b) ◁ _) ≫ ((signIso A b).hom ⊗ₘ (rowIso A m).hom) =
    ((signIso A b).hom ⊗ₘ (rowIso A l).hom) ≫ A ◁ g
  simp only [castIso_refl, Iso.refl_hom, Iso.refl_inv, eqToHom_refl, Category.id_comp,
    Category.comp_id, MonoidalCategory.tensorHom_def, Category.assoc]
  rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]

/-- A reading of a path stays one behind passive strands. -/
theorem Reads.listWhiskerLeft : ∀ (l : List Bool) {v w : List (C × Bool)} {p q : ℕ}
    {f : listObj signedObj v ⟶ listObj signedObj w} {π : Path p q},
    Reads A f (π.eval A) → ∃ (p' q' : ℕ) (π' : Path p' q'),
      Reads A (Autonomous.listWhiskerLeft signedObj (row A l) f) (π'.eval A)
  | [], _, _, p, q, _, π, h => ⟨p, q, π, h⟩
  | b :: l, _, _, _, _, f, π, h => by
    obtain ⟨p', q', π', h'⟩ := Reads.listWhiskerLeft l h
    refine ⟨p' + 1, q' + 1, π'.cons, ?_⟩
    rw [Path.eval_cons]
    exact h'.cons A b

omit [RightRigidCategory C] [FrobeniusObj A] in
/-- A created pair carried to tensor powers. -/
theorem create_pair_tensorHom {X Y R R' : C} (c : 𝟙_ C ⟶ X ⊗ Y) (x : X ⟶ A) (y : Y ⟶ A)
    (r : R ⟶ R') :
    ((λ_ R).inv ≫ (c ≫ X ◁ (ρ_ Y).inv) ▷ R ≫ (α_ X (Y ⊗ 𝟙_ C) R).hom ≫
        X ◁ ((α_ Y (𝟙_ C) R).hom ≫ Y ◁ (λ_ R).hom)) ≫ (x ⊗ₘ (y ⊗ₘ r)) =
      r ≫ (λ_ R').inv ≫ (c ≫ (x ⊗ₘ y)) ▷ R' ≫ (α_ A A R').hom := by
  have h1 : (X ◁ (ρ_ Y).inv) ▷ R ≫ (α_ X (Y ⊗ 𝟙_ C) R).hom ≫
      X ◁ ((α_ Y (𝟙_ C) R).hom ≫ Y ◁ (λ_ R).hom) = (α_ X Y R).hom := by monoidal
  simp only [comp_whiskerRight, Category.assoc, reassoc_of% h1]
  rw [← associator_naturality, MonoidalCategory.tensorHom_def' (x ⊗ₘ y) r, Category.assoc,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

omit [RightRigidCategory C] [FrobeniusObj A] in
/-- A closed pair carried to tensor powers. -/
theorem close_pair_tensorHom {X Y R R' : C} (x : X ⟶ A) (y : Y ⟶ A) (r : R ⟶ R')
    (e : A ⊗ A ⟶ 𝟙_ C) :
    ((X ◁ (Y ◁ (λ_ R).inv ≫ (α_ Y (𝟙_ C) R).inv) ≫ (α_ X (Y ⊗ 𝟙_ C) R).inv) ≫
        (X ◁ (ρ_ Y).hom ≫ (x ⊗ₘ y) ≫ e) ▷ R ≫ (λ_ R).hom) ≫ r =
      (x ⊗ₘ (y ⊗ₘ r)) ≫ (α_ A A R').inv ≫ e ▷ R' ≫ (λ_ R').hom := by
  have h1 : (X ◁ (Y ◁ (λ_ R).inv ≫ (α_ Y (𝟙_ C) R).inv) ≫ (α_ X (Y ⊗ 𝟙_ C) R).inv) ≫
      (X ◁ (ρ_ Y).hom) ▷ R = (α_ X Y R).inv := by monoidal
  simp only [comp_whiskerRight, Category.assoc] at h1 ⊢
  rw [reassoc_of% h1, associator_inv_naturality_assoc,
    MonoidalCategory.tensorHom_def (x ⊗ₘ y) r, Category.assoc, whisker_exchange_assoc,
    id_whiskerLeft]
  simp

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
  (hs : TensorCat.IsSymmetricAlgebra A θ ε[A])
include hθ hs

/-- The cup of either direction reads as the copairing. -/
theorem coevaluation_signIso (s : Bool) :
    ((valuation θ A).pairing s).coevaluation' ≫
      ((signIso A s).hom ⊗ₘ (signIso A (!s)).hom) = copairing A := by
  cases s
  · show @ExactPairing.coevaluation C _ _ (Aᘁ : C) A (TensorCat.twistedPairing θ A) ≫
      (fromDual A ⊗ₘ 𝟙 A) = _
    rw [tensorHom_id]
    exact coevaluation_twistedPairing_fromDual A hθ hs
  · show η_ A (Aᘁ : C) ≫ (𝟙 A ⊗ₘ fromDual A) = _
    rw [id_tensorHom]
    exact coevaluation_fromDual A

/-- The cap of either direction reads as the pairing. -/
theorem evaluation_signIso (s : Bool) :
    ((valuation θ A).pairing s).evaluation' =
      ((signIso A (!s)).hom ⊗ₘ (signIso A s).hom) ≫ pairing A := by
  cases s
  · show @ExactPairing.evaluation C _ _ (Aᘁ : C) A (TensorCat.twistedPairing θ A) =
      (𝟙 A ⊗ₘ fromDual A) ≫ pairing A
    rw [id_tensorHom]
    exact evaluation_twistedPairing_eq A hθ hs
  · show ε_ A (Aᘁ : C) = (fromDual A ⊗ₘ 𝟙 A) ≫ pairing A
    rw [tensorHom_id]
    exact evaluation_eq_fromDual A

/-- A cup before a row reads as a copairing before it. -/
theorem reads_cup (s : Bool) (r : List Bool) :
    Reads A (v := row A r) (w := row A (s :: (!s) :: r))
      (insertMap (a := [(A, s), (A, !s)]) signedObj ((valuation θ A).gen (.cup s)) (row A r))
      ((Path.cup r.length).eval A) := by
  refine reads_of_comp_eq A (l := r) (m := s :: (!s) :: r) ?_
  rw [Path.eval_cup, ← coevaluation_signIso A hθ hs s]
  exact create_pair_tensorHom A _ (signIso A s).hom (signIso A (!s)).hom (rowIso A r).hom

/-- A cap at the start of a row reads as a pairing there. -/
theorem reads_cap (s : Bool) (r : List Bool) :
    Reads A (v := row A ((!s) :: s :: r)) (w := row A r)
      ((appIso signedObj [(A, !s), (A, s)] (row A r)).hom ≫
        (valuation θ A).gen (.cap s) ▷ listObj signedObj (row A r) ≫
          (appIso signedObj [] (row A r)).inv)
      ((Path.cap r.length).eval A) := by
  refine reads_of_comp_eq A (l := (!s) :: s :: r) (m := r) ?_
  rw [Path.eval_cap]
  show (_ ≫ (signedObj (A, !s) ◁ (ρ_ _).hom ≫ ((valuation θ A).pairing s).evaluation') ▷
    listObj signedObj (row A r) ≫ _) ≫ _ = _
  rw [evaluation_signIso A hθ hs s]
  exact close_pair_tensorHom A (signIso A (!s)).hom (signIso A s).hom (rowIso A r).hom (pairing A)

end DefectTQFT.FrobeniusNetwork

end
