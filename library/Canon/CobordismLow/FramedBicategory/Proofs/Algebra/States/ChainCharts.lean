/-
Charts of closed 1-morphisms by lists of circles.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.ProductCharts
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Generation
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.PowerCharts
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Braiding

/-!
# Charts of closed 1-morphisms by circles

A chain is a product of loops of words in the two twists of the positive point, the ends of the
adjunction of the Serre words. Powers of the point with charts of the twists and comparisons of
their loops with the circles turn a chain into a list of circles. A closed 1-morphism isomorphic to
a chain by a pasting of cusps has the induced chart. If pastings and atoms are composites of circle
operations in charts, all closed 2-morphisms are, and so the cells from circles to the unit are
values of forests.

## Main definitions

* `CobordismLow.FreeFramed.chainHom`, `chainChart`: chains and their charts.
* `CobordismLow.FreeFramed.IsGeneratedCell`: composites of circle operations in charts.

## Main results

* `CobordismLow.FreeFramed.exists_forest_of_charts`: the values of forests exhaust the cells.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2 (ElbowCells.foldLeft)

/-- The twist of the right adjoint of the evaluation. -/
abbrev rightTwist : posPt ⟶ posPt :=
  ((SymmetricMonoidalBicategoryData.leftUnitor posPt).inv ≫
    tensorHom evRightHom (𝟙 posPt)) ≫ foldPlus

/-- The twist of the left adjoint of the evaluation. -/
abbrev leftTwist : posPt ⟶ posPt :=
  (((SymmetricMonoidalBicategoryData.rightUnitor posPt).hom ≫
    tensorHom (𝟙 posPt) (evLeftHom ≫ braiding posPt negPt)) ≫
      (SymmetricMonoidalBicategoryData.associator posPt negPt posPt).inv) ≫
    ElbowCells.foldLeft evHom

/-- The loop of an endomorphism of the positive point. -/
abbrev loopHom (f : posPt ⟶ posPt) : (unit : presentation.Free) ⟶ unit :=
  coevHom ≫ tensorHom f (𝟙 negPt) ≫ evHom

/-- The loop of a word in the twists. -/
abbrev wordLoop (w : List Bool) : (unit : presentation.Free) ⟶ unit :=
  loopHom (IntPowers.word rightTwist leftTwist w)

/-- A product of loops of words in the twists. -/
abbrev chainHom : List (List Bool) → ((unit : presentation.Free) ⟶ unit) :=
  FramedFrobenius.product wordLoop

/-- The degrees of the circles of a chain. -/
abbrev chainDegrees (ws : List (List Bool)) : List ℤ :=
  ws.map (IntPowers.degree · + 1)

variable (F : FramedFrobenius ((unit : presentation.Free) ⟶ unit)) (W : IntPowers posPt)
  (r : rightTwist ≅ W.pow 1) (l : leftTwist ≅ W.pow (-1))
  (γ : ∀ q : ℤ, loopHom (W.pow q) ≅ F.X (q + 1))

/-- A loop of a word is the circle of its degree and one. -/
def loopChart (w : List Bool) :
    wordLoop w ≅ F.X (IntPowers.degree w + 1) :=
  whiskerLeftIso coevHom
    (whiskerRightIso (tensorIso (W.chart r l w) (Iso.refl (𝟙 negPt))) evHom) ≪≫ γ _

/-- A chain is a list of circles. -/
abbrev chainChart (ws : List (List Bool)) : chainHom ws ≅ F.legsObj (chainDegrees ws) :=
  F.productChart (loopChart F W r l γ) ws

/-- Charts: a pasting to a chain followed by its chart. -/
inductive IsChart : ∀ {f : (unit : presentation.Free) ⟶ unit} {ps : List ℤ},
    (f ≅ F.legsObj ps) → Prop
  /-- The chart through a chain. -/
  | mk {f : (unit : presentation.Free) ⟶ unit} (ws : List (List Bool)) (π : f ≅ chainHom ws)
      (hπ : IsPastingIso cusps π) : IsChart (π ≪≫ chainChart F W r l γ ws)

/-- A 2-morphism which is a composite of circle operations in all charts. -/
def IsGeneratedCell {f g : (unit : presentation.Free) ⟶ unit} (η : f ⟶ g) : Prop :=
  ∀ ⦃ps qs : List ℤ⦄ ⦃i : f ≅ F.legsObj ps⦄ ⦃j : g ≅ F.legsObj qs⦄,
    IsChart F W r l γ i → IsChart F W r l γ j → F.Generated ps qs (i.inv ≫ η ≫ j.hom)

/-- The hypothesis on pastings: between chains they are composites of circle operations. -/
abbrev PastingsGenerated : Prop :=
  ∀ (ws ws' : List (List Bool)) (π : chainHom ws ≅ chainHom ws'), IsPastingIso cusps π →
    F.Generated (chainDegrees ws) (chainDegrees ws')
      ((chainChart F W r l γ ws).inv ≫ π.hom ≫ (chainChart F W r l γ ws').hom)

variable {F W r l γ}

section

variable (hC : PastingsGenerated F W r l γ)
  (hex : ∀ f : (unit : presentation.Free) ⟶ unit,
    ∃ (ws : List (List Bool)) (π : f ≅ chainHom ws), IsPastingIso cusps π)

include hC in
/-- Pastings are composites of circle operations in charts. -/
theorem isGeneratedCell_pasting {f g : (unit : presentation.Free) ⟶ unit} {η : f ⟶ g}
    (hη : IsPastingOf cusps η) : IsGeneratedCell F W r l γ η := by
  rintro _ _ _ _ ⟨ws, π, hπ⟩ ⟨ws', π', hπ'⟩
  obtain ⟨e, rfl, he⟩ := exists_isPastingIso_eq hη
  simpa using hC ws ws' (π.symm ≪≫ e ≪≫ π') (hπ.symm.trans (he.trans hπ'))

include hex in
/-- Composites of such cells are. -/
theorem IsGeneratedCell.comp {f g h : (unit : presentation.Free) ⟶ unit} {η : f ⟶ g} {θ : g ⟶ h}
    (hη : IsGeneratedCell F W r l γ η) (hθ : IsGeneratedCell F W r l γ θ) :
    IsGeneratedCell F W r l γ (η ≫ θ) := by
  intro ps qs i j hi hj
  obtain ⟨ws, π, hπ⟩ := hex g
  simpa using (hη hi (.mk ws π hπ)).comp (hθ (.mk ws π hπ) hj)

include hC hex in
/-- Conjugates of such cells are. -/
theorem IsGeneratedCell.of_isConjugate {f g f' g' : (unit : presentation.Free) ⟶ unit}
    {η : f ⟶ g} {η' : f' ⟶ g'} (h : IsConjugate cusps η η')
    (hη : IsGeneratedCell F W r l γ η') : IsGeneratedCell F W r l γ η := by
  obtain ⟨i, j, hi, hj, e⟩ := h
  have : η = i.hom ≫ η' ≫ j.inv := by rw [← Category.assoc, ← e]; simp
  rw [this]
  exact IsGeneratedCell.comp hex (isGeneratedCell_pasting hC hi.hom)
    (IsGeneratedCell.comp hex hη (isGeneratedCell_pasting hC hj.inv))

include hC in
/-- A cell which is a composite of circle operations in one pair of charts is one in all. -/
theorem IsGeneratedCell.of_chart {f g : (unit : presentation.Free) ⟶ unit} {η : f ⟶ g}
    (ws ws' : List (List Bool)) (i : f ≅ chainHom ws) (j : g ≅ chainHom ws')
    (hi : IsPastingIso cusps i) (hj : IsPastingIso cusps j)
    (h : F.Generated (chainDegrees ws) (chainDegrees ws')
      ((chainChart F W r l γ ws).inv ≫ (i.inv ≫ η ≫ j.hom) ≫ (chainChart F W r l γ ws').hom)) :
    IsGeneratedCell F W r l γ η := by
  intro ps qs i' j' hi' hj'
  have h₁ := isGeneratedCell_pasting hC (.id f) hi' (.mk ws i hi)
  have h₂ := isGeneratedCell_pasting hC (.id g) (.mk ws' j hj) hj'
  simpa using (h₁.comp h).comp h₂

/-- The concatenation of chains is a pasting. -/
theorem isPastingIso_chainAppend : ∀ ws ws' : List (List Bool),
    IsPastingIso cusps (FramedFrobenius.productAppend wordLoop ws ws')
  | [], ws' => isPastingIso_cohIso (.idComp (chainHom ws'))
  | w :: ws, ws' =>
    IsPastingIso.trans (j := whiskerLeftIso (wordLoop w)
        (FramedFrobenius.productAppend wordLoop ws ws'))
      (by constructor <;> repeat' constructor)
      ((isPastingIso_chainAppend ws ws').whiskerLeft _)

include hC hex in
/-- Such cells behind a closed 1-morphism are. -/
theorem IsGeneratedCell.whiskerLeft (k : (unit : presentation.Free) ⟶ unit)
    {f g : (unit : presentation.Free) ⟶ unit} {η : f ⟶ g}
    (hη : IsGeneratedCell F W r l γ η) : IsGeneratedCell F W r l γ (k ◁ η) := by
  obtain ⟨u, a, ha⟩ := hex k
  obtain ⟨v, b, hb⟩ := hex f
  obtain ⟨v', b', hb'⟩ := hex g
  have h := hη (.mk v b hb) (.mk v' b' hb')
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc] at h
  refine .of_chart hC (u ++ v) (u ++ v')
    ((whiskerRightIso a f ≪≫ whiskerLeftIso _ b) ≪≫ FramedFrobenius.productAppend wordLoop u v)
    ((whiskerRightIso a g ≪≫ whiskerLeftIso _ b') ≪≫ FramedFrobenius.productAppend wordLoop u v')
    (((ha.whiskerRight _).trans (hb.whiskerLeft _)).trans (isPastingIso_chainAppend u v))
    (((ha.whiskerRight _).trans (hb'.whiskerLeft _)).trans (isPastingIso_chainAppend u v')) ?_
  have h' := FramedFrobenius.Generated.product_whiskerLeft (loopChart F W r l γ) u
    (g := b.inv ≫ η ≫ b'.hom) (by simpa using h)
  convert h' using 3
  simp only [Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerLeftIso_hom, Category.assoc]
  change _ = _ ≫ chainHom u ◁ (b.inv ≫ η ≫ b'.hom) ≫ _
  simp [whisker_exchange_assoc]

include hC hex in
/-- Such cells before a closed 1-morphism are. -/
theorem IsGeneratedCell.whiskerRight {f g : (unit : presentation.Free) ⟶ unit} {η : f ⟶ g}
    (hη : IsGeneratedCell F W r l γ η) (k : (unit : presentation.Free) ⟶ unit) :
    IsGeneratedCell F W r l γ (η ▷ k) := by
  obtain ⟨u, a, ha⟩ := hex k
  obtain ⟨v, b, hb⟩ := hex f
  obtain ⟨v', b', hb'⟩ := hex g
  have h := hη (.mk v b hb) (.mk v' b' hb')
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc] at h
  refine .of_chart hC (v ++ u) (v' ++ u)
    ((whiskerRightIso b k ≪≫ whiskerLeftIso _ a) ≪≫ FramedFrobenius.productAppend wordLoop v u)
    ((whiskerRightIso b' k ≪≫ whiskerLeftIso _ a) ≪≫ FramedFrobenius.productAppend wordLoop v' u)
    (((hb.whiskerRight _).trans (ha.whiskerLeft _)).trans (isPastingIso_chainAppend v u))
    (((hb'.whiskerRight _).trans (ha.whiskerLeft _)).trans (isPastingIso_chainAppend v' u)) ?_
  have h' := FramedFrobenius.Generated.product_whiskerRight (loopChart F W r l γ)
    (g := b.inv ≫ η ≫ b'.hom) (by simpa using h) u
  convert h' using 3
  simp only [Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerLeftIso_hom, Category.assoc]
  change _ = _ ≫ (b.inv ≫ η ≫ b'.hom) ▷ chainHom u ≫ _
  simp [whisker_exchange_assoc]

include hC hex in
/-- If pastings and atoms are composites of circle operations in charts, all closed 2-morphisms
are. -/
theorem isGeneratedCell (hatom : ∀ ⦃f g : (unit : presentation.Free) ⟶ unit⦄ ⦃η : f ⟶ g⦄,
      IsAtom η → IsGeneratedCell F W r l γ η)
    {f g : (unit : presentation.Free) ⟶ unit} (η : f ⟶ g) : IsGeneratedCell F W r l γ η := by
  induction isClosedPasting_atoms η with
  | of h => exact hatom h
  | pasting h => exact isGeneratedCell_pasting hC h
  | comp _ _ ih ih' => exact ih.comp hex ih'
  | whiskerLeft k _ ih => exact ih.whiskerLeft hC hex k
  | whiskerRight _ k ih => exact ih.whiskerRight hC hex k

/-- Every integer is the degree of a word. -/
theorem exists_degree_eq (p : ℤ) : ∃ w, IntPowers.degree w = p := by
  induction p using Int.induction_on with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨true :: w, by simp [IntPowers.degree, IntPowers.sign, hw, add_comm]⟩
  | pred n ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨false :: w, by simp [IntPowers.degree, IntPowers.sign, hw]; omega⟩

/-- Every list of circles is the chart of a chain. -/
theorem exists_chain : ∀ ps : List ℤ, ∃ ws, chainDegrees ws = ps
  | [] => ⟨[], rfl⟩
  | p :: ps => by
    obtain ⟨ws, rfl⟩ := exists_chain ps
    obtain ⟨w, hw⟩ : ∃ w, IntPowers.degree w = p - 1 := exists_degree_eq (p - 1)
    exact ⟨w :: ws, by simp [chainDegrees, hw]⟩

include hC hex in
/-- Every cell from circles to the unit is then the value of a forest. -/
theorem exists_forest_of_charts (hatom : ∀ ⦃f g : (unit : presentation.Free) ⟶ unit⦄ ⦃η : f ⟶ g⦄,
      IsAtom η → IsGeneratedCell F W r l γ η) : ∀ (qs : List ℤ)
    (f : F.legsObj qs ⟶ MonoidalCategoryStruct.tensorUnit ((unit : presentation.Free) ⟶ unit)),
    ∃ T : FramedFrobenius.Forest qs, T.value F = f := fun qs f => by
  obtain ⟨ws, rfl⟩ := exists_chain qs
  refine FramedFrobenius.Generated.exists_forest ?_
  have h := isGeneratedCell hC hex hatom
    ((chainChart F W r l γ ws).hom ≫ f) (.mk ws (Iso.refl _) (.refl _))
    (.mk [] (Iso.refl _) (.refl _))
  change F.Generated _ [] (((chainChart F W r l γ ws).inv ≫ 𝟙 _) ≫
    ((chainChart F W r l γ ws).hom ≫ f) ≫ 𝟙 _ ≫ 𝟙 _) at h
  simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc] at h
  exact (Category.comp_id f) ▸ h

end

end CobordismLow.FreeFramed
