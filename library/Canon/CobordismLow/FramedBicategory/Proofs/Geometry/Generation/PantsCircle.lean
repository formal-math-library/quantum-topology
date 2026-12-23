import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Cusps
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.ClosedValues
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.Pants
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.PairLine
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.SlideCells

/-!
# Pairs of pants between standard circles

Up to rotations of the two circles, a framed class over a pair of pants from two standard circles
to one is the whiskered counit of the left adjoint of the evaluation between isomorphisms of
states; dually for the unit of the right adjoint.

## Main definitions

* `CobordismLow.FramedModel.productCell`, `CobordismLow.FramedModel.coproductCell`.

## Main results

* `CobordismLow.FramedModel.exists_eq_productCell`, `exists_eq_coproductCell`.
-/

open CategoryTheory Bicategory
open Canon Canon.Bord2 SymmetricMonoidalBicategoryData

noncomputable section

namespace CobordismLow

namespace FramedTwoCell.Underlies

variable {X Y : FramedPoints} {X' Y' : BordismPoints ℤˣ} {M N : X ⟶ Y} {A B : X' ⟶ Y'}
  {η : M ⟶ N} {θ : A ⟶ B}

/-- A class heterogeneously equal to the oriented class lies under. -/
theorem of_heq (hM : FramedBordism.Underlies M A) (hN : FramedBordism.Underlies N B)
    (h : HEq (FramedTwoCell.oriented η) θ) : Underlies η θ := by
  obtain ⟨θ', h'⟩ := exists_cell hM hN η
  rwa [← eq_of_heq (h'.heq_oriented.trans h)]

/-- A class over an identification lies over an identity. -/
theorem of_oriented_eq_eqToHom (hM : FramedBordism.Underlies M A)
    (hN : FramedBordism.Underlies N A)
    {h : FramedBordism.oriented M = FramedBordism.oriented N}
    (hη : FramedTwoCell.oriented η = CategoryTheory.eqToHom h) : Underlies η (𝟙 A) :=
  of_heq hM hN ((heq_of_eq hη).trans ((eqToHom_heq_id_dom _ _ h).trans
    ((heq_of_eq (FramedTwoCell.oriented_id M).symm).trans
      (Underlies.id hM).heq_oriented.symm)))

/-- Under an invertible class lies an invertible class. -/
theorem isIso (h : Underlies η θ) [IsIso η] : IsIso θ := by
  obtain ⟨φ, hφ⟩ := exists_cell h.target h.source (CategoryTheory.inv η)
  refine ⟨φ, (h.comp hφ).unique ?_, (hφ.comp h).unique ?_⟩
  · rw [IsIso.hom_inv_id]
    exact .id h.source
  · rw [IsIso.inv_hom_id]
    exact .id h.target

/-- Over an invertible class the oriented class is invertible. -/
theorem isIso_oriented (h : Underlies η θ) [IsIso θ] : IsIso (FramedTwoCell.oriented η) := by
  obtain rfl := X.eq_orientedPoints h.source.source
  obtain rfl := Y.eq_orientedPoints h.source.target
  obtain rfl := h.source.eq
  obtain rfl := h.target.eq
  rw [← h.eq_oriented]
  infer_instance

end FramedTwoCell.Underlies

namespace Generation

universe w₁ v₁ u₁

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {b c : B} {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r)

/-- The transpose of the counit followed by a cell is that cell whiskered. -/
theorem homEquiv₁_symm_counit_comp {p : c ⟶ c} (x : 𝟙 c ⟶ p) :
    adj.homEquiv₁.symm (adj.counit ≫ x) = (ρ_ l).inv ≫ l ◁ x := by
  rw [Equiv.symm_apply_eq, Adjunction.homEquiv₁_apply]
  symm
  calc _ = 𝟙 _ ⊗≫ ((r ≫ l) ◁ x ≫ adj.counit ▷ p) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (adj.counit ▷ 𝟙 c ≫ 𝟙 c ◁ x) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- The transpose of a cell followed by the unit is that cell whiskered. -/
theorem homEquiv₁_comp_unit {p : b ⟶ b} (x : p ⟶ 𝟙 b) :
    adj.homEquiv₁ (x ≫ adj.unit) = r ◁ x ≫ (ρ_ r).hom := by
  rw [← Equiv.eq_symm_apply, Adjunction.homEquiv₁_symm_apply]
  symm
  calc _ = 𝟙 _ ⊗≫ (adj.unit ▷ p ≫ (l ≫ r) ◁ x) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 b ◁ x ≫ adj.unit ▷ 𝟙 b) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by bicategory

end Generation

section Strict

variable {B : Type*} [Bicategory B] [Bicategory.Strict B] {a b c : B}

/-- In a strict bicategory a whiskered middle absorbs a cell inserted after it. -/
theorem middle_comp_inserted {f : a ⟶ b} {g : b ⟶ a} {v Z : b ⟶ b} {X₀ : a ⟶ a} (S : v ⟶ 𝟙 b)
    (P : 𝟙 b ⟶ Z) (p : X₀ = f ≫ v ≫ g) (q : f ≫ 𝟙 b ≫ g = f ≫ g) :
    (eqToHom p ≫ f ◁ (S ▷ g) ≫ eqToHom q) ≫ ((ρ_ f).inv ≫ f ◁ P) ▷ g ≫ (α_ f Z g).hom =
      eqToHom p ≫ f ◁ ((S ≫ P) ▷ g) := by
  simp [Strict.rightUnitor_eqToIso, Strict.associator_eqToIso, whisker_assoc]

/-- In a strict bicategory a whiskered middle absorbs a cell inserted before it. -/
theorem inserted_comp_middle {f : a ⟶ b} {g : b ⟶ a} {v Z : b ⟶ b} {X₀ : a ⟶ a} (S : 𝟙 b ⟶ v)
    (P : Z ⟶ 𝟙 b) (q : f ≫ g = f ≫ 𝟙 b ≫ g) (p : f ≫ v ≫ g = X₀) :
    (α_ f Z g).inv ≫ (f ◁ P ≫ (ρ_ f).hom) ▷ g ≫ (eqToHom q ≫ f ◁ (S ▷ g) ≫ eqToHom p) =
      f ◁ ((P ≫ S) ▷ g) ≫ eqToHom p := by
  simp [Strict.rightUnitor_eqToIso, Strict.associator_eqToIso, whisker_assoc]

end Strict

namespace FramedModel

open FramedTwoCell

/-- The oriented coevaluation of the positive point. -/
abbrev coevUnder : FramedPoints.empty.orientedPoints ⟶ pairEnd.orientedPoints := coev.oriented

/-- The oriented evaluation of the positive point. -/
abbrev evUnder : pairEnd.orientedPoints ⟶ FramedPoints.empty.orientedPoints := ev.oriented

/-- The oriented sheet of the pair of length two. -/
abbrev sheetUnder : pairEnd.orientedPoints ⟶ pairEnd.orientedPoints := pairSheet.oriented

/-- A turned line as a 1-morphism of the framed bicategory. -/
abbrev lineArrow (n : ℤ) : pairEnd ⟶ pairEnd := pairLine n

/-- Automorphisms of the oriented coevaluation are trivial. -/
theorem eq_id_coevUnder (t : coevUnder ⟶ coevUnder) (ht : IsIso t) : t = 𝟙 _ :=
  eq_id_of_toSubmanifold_eq FramedPoints.orientedPoints_empty orientedPoints_pairEnd
    (B := (Oriented.pointCellData (1 : ℤˣ)).coev) rfl toSubmanifold_oriented_coev
    (fun t ht ↦ @eq_id_of_isIso_coevaluation 1 t ht) t ht

/-- The sheet of length two lies over its oriented bordism, as do the turned lines. -/
theorem underlies_lineArrow (n : ℤ) :
    FramedBordism.Underlies (lineArrow n) sheetUnder :=
  show FramedBordism.Underlies (pairLine n) pairSheet.oriented from
    oriented_pairLine n ▸ .oriented (pairLine n)

/-- Turned coevaluations lie over the oriented coevaluation. -/
theorem underlies_stateArrow (n : ℤ) :
    FramedBordism.Underlies (stateArrow n) coevUnder :=
  show FramedBordism.Underlies (stateTurn n) coev.oriented from
    oriented_stateTurn n ▸ .oriented (stateTurn n)

/-- The folded coevaluations have the oriented coevaluation. -/
theorem oriented_coevFold (k : ℤˣ) : (coevFold k).oriented = coev.oriented :=
  (oriented_coevFold_eq_stateTurn k 0).trans (oriented_stateTurn 0)

/-- The folded coevaluations lie over the oriented coevaluation. -/
theorem underlies_coevFoldArrow (k : ℤˣ) :
    FramedBordism.Underlies (coevFoldArrow k) coevUnder :=
  show FramedBordism.Underlies (coevFold k) coev.oriented from
    oriented_coevFold k ▸ .oriented (coevFold k)

/-- The isomorphism of the identity of the pair with its sheet of length two. -/
def sheetIso : 𝟙 (pairEnd : FramedPoints) ≅ (pairSheet : pairEnd ⟶ pairEnd) :=
  FramedTwoCell.shapeIso _ _ rfl

/-- Turning the sheet after a turned coevaluation gives an isomorphism of states, under which
lies the insertion of the sheet. -/
theorem exists_stateIso {m n l : ℤ} (h : m + n = l) :
    ∃ (i : stateArrow m ≫ lineArrow n ≅ stateArrow l)
      (P : 𝟙 pairEnd.orientedPoints ⟶ sheetUnder),
      Underlies sheetIso.hom P ∧ Underlies i.inv ((ρ_ coevUnder).inv ≫ coevUnder ◁ P) := by
  obtain ⟨e, he, he'⟩ := exists_stateTurn_comp_pairLine_iso h
  have hC := underlies_stateArrow l
  have h1 : FramedBordism.Underlies (𝟙 (pairEnd : FramedPoints)) (𝟙 pairEnd.orientedPoints) :=
    .id hC.target
  obtain ⟨P, hP⟩ := Underlies.exists_cell h1 (.oriented pairSheet) sheetIso.hom
  let f : stateArrow m ≫ lineArrow n ≅ stateArrow l ≫ (pairSheet : pairEnd ⟶ pairEnd) := e
  have hf : Underlies f.inv (𝟙 (coevUnder ≫ sheetUnder)) :=
    Underlies.inv (e' := Iso.refl _) (Underlies.of_oriented_eq_eqToHom (η := f.hom)
      ((underlies_stateArrow m).comp (underlies_lineArrow n)) (hC.comp (.oriented pairSheet)) he')
  refine ⟨f ≪≫ whiskerLeftIso _ sheetIso.symm ≪≫ ρ_ _, P, hP, ?_⟩
  have hu := ((Underlies.rightUnitor hC).inv (e := ρ_ (stateArrow l))).comp
    (Underlies.whiskerLeft hC hP)
  have := hu.comp hf
  simpa using this

/-- The cell of a pair of pants from two standard circles: the counit of `adjLeft` between
isomorphisms of states. -/
def productCell {x y z n : ℤ} (j : stateArrow y ⟶ coevFoldArrow 1 ≫ lineArrow n)
    (i : stateArrow x ≫ lineArrow n ⟶ stateArrow z) :
    (stateArrow x ≫ evArrow) ≫ (stateArrow y ≫ evArrow) ⟶ stateArrow z ≫ evArrow :=
  (α_ _ _ _).hom ≫ stateArrow x ◁ (α_ _ _ _).inv ≫
    stateArrow x ◁ (adjLeft.homEquiv₁ j) ▷ evArrow ≫ (α_ _ _ _).inv ≫ i ▷ evArrow

/-- The cell of a pair of pants to two standard circles: the unit of `adjRight` between
isomorphisms of states. -/
def coproductCell {x y z n : ℤ} (i : stateArrow x ⟶ stateArrow y ≫ lineArrow n)
    (j : coevFoldArrow (-1) ≫ lineArrow n ⟶ stateArrow z) :
    stateArrow x ≫ evArrow ⟶ (stateArrow y ≫ evArrow) ≫ (stateArrow z ≫ evArrow) :=
  i ▷ evArrow ≫ (α_ _ _ _).hom ≫ stateArrow y ◁ (adjRight.homEquiv₁.symm j) ▷ evArrow ≫
    stateArrow y ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv

/-- Identical oriented cells at the middle of a pair of pants are identical whiskered between the
elbows. -/
theorem heq_middle {v w : pairEnd.orientedPoints ⟶ pairEnd.orientedPoints}
    {v' w' : pairPoints (1 : ℤˣ) ⟶ pairPoints 1} (hv : HEq v v') (hw : HEq w w')
    {S : v ⟶ w} {S' : v' ⟶ w'} (hS : HEq S S') :
    HEq (coevUnder ◁ (S ▷ evUnder)) (coevHom (1 : ℤˣ) ◁ (S' ▷ evHom 1)) :=
  heq_whiskerLeft (B := BordismPoints ℤˣ) FramedPoints.orientedPoints_empty orientedPoints_pairEnd
    FramedPoints.orientedPoints_empty
    (heq_bordism FramedPoints.orientedPoints_empty orientedPoints_pairEnd rfl
      toSubmanifold_oriented_coev)
    (heq_comp_hom (B := BordismPoints ℤˣ) orientedPoints_pairEnd orientedPoints_pairEnd
      FramedPoints.orientedPoints_empty hv heq_oriented_ev)
    (heq_comp_hom (B := BordismPoints ℤˣ) orientedPoints_pairEnd orientedPoints_pairEnd
      FramedPoints.orientedPoints_empty hw heq_oriented_ev)
    (heq_whiskerRight (B := BordismPoints ℤˣ) orientedPoints_pairEnd orientedPoints_pairEnd
      FramedPoints.orientedPoints_empty hv hw heq_oriented_ev hS)

/-- The composite of the oriented evaluation and coevaluation is that of the elbows. -/
theorem heq_elbows : HEq (evUnder ≫ coevUnder) (evHom (1 : ℤˣ) ≫ coevHom 1) :=
  heq_comp_hom (B := BordismPoints ℤˣ) orientedPoints_pairEnd FramedPoints.orientedPoints_empty
    orientedPoints_pairEnd heq_oriented_ev
    (heq_bordism FramedPoints.orientedPoints_empty orientedPoints_pairEnd rfl
      toSubmanifold_oriented_coev)

/-- A class under which lies the counit followed by the insertion of the sheet is, transposed,
invertible. -/
theorem isIso_homEquiv₁_symm {y n : ℤ} (m : evArrow ≫ stateArrow y ⟶ lineArrow n)
    {S : evUnder ≫ coevUnder ⟶ 𝟙 pairEnd.orientedPoints}
    {P : 𝟙 pairEnd.orientedPoints ⟶ sheetUnder}
    (hS : Underlies leftCounit S) (hP : Underlies sheetIso.hom P) (hm : Underlies m (S ≫ P)) :
    IsIso (adjLeft.homEquiv₁.symm m) := by
  have hE : FramedBordism.Underlies evArrow evUnder := .oriented ev
  have hC1 := underlies_coevFoldArrow 1
  have hCy := underlies_stateArrow y
  obtain ⟨U, hU⟩ := Underlies.exists_cell (.id hC1.source) (hC1.comp hE) leftUnit
  have hj : Underlies (adjLeft.homEquiv₁.symm m) ((λ_ coevUnder).inv ≫ U ▷ coevUnder ≫
      (α_ coevUnder evUnder coevUnder).hom ≫ coevUnder ◁ (S ≫ P)) := by
    rw [Adjunction.homEquiv₁_symm_apply]
    exact ((Underlies.leftUnitor hCy).inv (e := λ_ (stateArrow y))).comp
      ((hU.whiskerRight hCy).comp ((Underlies.associator hC1 hE hCy).comp
        (Underlies.whiskerLeft hC1 hm)))
  have hj₀ : Underlies ((ρ_ (coevFoldArrow 1)).inv ≫ coevFoldArrow 1 ◁ sheetIso.hom)
      ((λ_ coevUnder).inv ≫ U ▷ coevUnder ≫
        (α_ coevUnder evUnder coevUnder).hom ≫ coevUnder ◁ (S ≫ P)) := by
    rw [← Generation.homEquiv₁_symm_counit_comp adjLeft, Adjunction.homEquiv₁_symm_apply]
    exact ((Underlies.leftUnitor hC1).inv (e := λ_ (coevFoldArrow 1))).comp
      ((hU.whiskerRight hC1).comp ((Underlies.associator hC1 hE hC1).comp
        (Underlies.whiskerLeft hC1 (hS.comp hP))))
  have := hj₀.isIso
  exact FramedTwoCell.isIso_of_isIso_oriented (reachesEnds_stateTurn y)
    isPreconnected_coev (connected_comp_pairLine (oriented_coevFold 1) n).1 ⟨_, coevArc_mem 1⟩
    (connected_comp_pairLine (oriented_coevFold 1) n).2 (rigid_oriented_stateTurn y) _
    hj.isIso_oriented

/-- The middle between two turned elbows as a cell on the oriented bordisms. -/
theorem heq_hcomp_middle {x y n : ℤ} {T : evUnder ≫ coevUnder ⟶ sheetUnder}
    {s : (ev.comp (stateTurn y)).oriented ⟶ (pairLine n).oriented} (hs : HEq s T) :
    HEq (coevUnder ◁ (T ▷ evUnder))
      (Canon.TwoCell.hcomp (𝟙 (stateTurn x).oriented)
        (Canon.TwoCell.hcomp s (𝟙 ev.oriented))) := by
  revert s
  rw [FramedBordism.oriented_comp, oriented_stateTurn, oriented_stateTurn, oriented_pairLine]
  intro s hs
  cases hs
  rfl

/-- Without the isomorphism of states a cell of a pair of pants is the whiskered middle. -/
theorem productCell_comp_inserted {x y z n : ℤ}
    (j : stateArrow y ⟶ coevFoldArrow 1 ≫ lineArrow n)
    (i : stateArrow x ≫ lineArrow n ≅ stateArrow z) :
    productCell j i.hom ≫ i.inv ▷ evArrow ≫ (α_ _ _ _).hom =
      eqToHom (by simp only [Strict.assoc]) ≫
        stateArrow x ◁ (adjLeft.homEquiv₁ j) ▷ evArrow := by
  simp [productCell, Strict.associator_eqToIso]

/-- A class over a pair of pants from two standard circles is, below rotations of them, a cell of
a pair of pants. -/
theorem exists_eq_productCell {x y z : ℤ}
    (θ : (circleTurn x).comp (circleTurn y) ⟶ circleTurn z)
    (hθ : HEq (FramedTwoCell.oriented θ)
      (coevHom (1 : ℤˣ) ◁ ((saddlePair (1 : ℤˣ)).hom ▷ evHom 1))) :
    ∃ (k l n : ℤ) (j : stateArrow y ⟶ coevFoldArrow 1 ≫ lineArrow n)
      (i : stateArrow x ≫ lineArrow n ≅ stateArrow z), IsIso j ∧
      (FramedTwoCell.whiskerLeft (circleTurn x)
          (FramedBordism.rotationHom rfl rfl (circleTurn y) l) : _ ⟶ _) ≫
        (FramedTwoCell.whiskerRight (FramedBordism.rotationHom rfl rfl (circleTurn x) k)
          (circleTurn y) : _ ⟶ _) ≫ θ = productCell j i.hom := by
  obtain ⟨i, P, hP, hi⟩ := exists_stateIso (show x + (z - x) = z by ring)
  have hE : FramedBordism.Underlies evArrow evUnder := .oriented ev
  have hCx := underlies_stateArrow x
  have hCy := underlies_stateArrow y
  obtain ⟨S, hS⟩ := Underlies.exists_cell (hE.comp (underlies_coevFoldArrow 1)) (.id hE.source)
    leftCounit
  have e₀ : (coevUnder ≫ evUnder) ≫ (coevUnder ≫ evUnder) =
      coevUnder ≫ (evUnder ≫ coevUnder) ≫ evUnder := by
    simp only [Strict.assoc]
  have e₁ : coevUnder ≫ 𝟙 pairEnd.orientedPoints ≫ evUnder = coevUnder ≫ evUnder := by
    rw [Strict.id_comp]
  have hT : Underlies (M := (stateArrow x ≫ evArrow) ≫ (stateArrow y ≫ evArrow)) θ
      (eqToHom e₀ ≫ coevUnder ◁ (S ▷ evUnder) ≫ eqToHom e₁) :=
    .of_heq ((hCx.comp hE).comp (hCy.comp hE)) ((underlies_stateArrow z).comp hE)
      (hθ.trans (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
        (heq_middle heq_elbows (congr_arg_heq (fun W ↦ 𝟙 W) orientedPoints_pairEnd)
          (hS.heq_oriented.trans heq_oriented_leftCounit))).symm)
  -- the target padded by the turned line
  let x' : (circleTurn x).comp (circleTurn y) ⟶
      (stateTurn x).comp ((pairLine (z - x)).comp ev) :=
    θ ≫ i.inv ▷ evArrow ≫ (α_ _ _ _).hom
  have hx' : Underlies (M := (stateArrow x ≫ evArrow) ≫ (stateArrow y ≫ evArrow))
      (N := stateArrow x ≫ (lineArrow (z - x) ≫ evArrow)) x'
      (eqToHom e₀ ≫ coevUnder ◁ ((S ≫ P) ▷ evUnder)) := by
    rw [← middle_comp_inserted S P e₀ e₁]
    exact hT.comp ((hi.whiskerRight hE).comp
      (Underlies.associator hCx (underlies_lineArrow (z - x)) hE))
  obtain ⟨s, hs⟩ : ∃ s : (ev.comp (stateTurn y)).oriented ⟶ (pairLine (z - x)).oriented,
      HEq s (S ≫ P) :=
    ⟨eqToHom (hE.comp hCy).eq.symm ≫ (S ≫ P) ≫ eqToHom (underlies_lineArrow (z - x)).eq,
      (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)⟩
  have hlen : (pairLine (z - x)).length = (ev.comp (stateTurn y)).length :=
    show (2 : ℝ) = 1 + 1 by norm_num
  obtain ⟨k, l, m, hm, hfac⟩ := exists_product_factor (f := stateTurn x) (f₁ := stateTurn y)
    (g := ev) rfl one_pos (fun η hη ↦ isPreconnected_coev_before hη)
    (fun a η hη ↦ isPreconnected_ev_after a hη) hlen x' s
    (by
      refine eq_of_heq (hx'.heq_oriented.symm.trans (((eqToHom_comp_heq _ _).trans
        (heq_hcomp_middle (x := x) hs)).trans ?_))
      refine HEq.symm ((eqToHom_comp_heq _ _).trans ?_)
      exact comp_eqToHom_heq _ _)
  have hm' : Underlies (M := evArrow ≫ stateArrow y) (N := lineArrow (z - x)) m (S ≫ P) :=
    .of_heq (hE.comp hCy) (underlies_lineArrow _) ((heq_of_eq hm).trans hs)
  refine ⟨k, l, z - x, adjLeft.homEquiv₁.symm m, i, isIso_homEquiv₁_symm m hS hP hm', ?_⟩
  refine (cancel_mono (i.inv ▷ evArrow ≫
    (α_ (stateArrow x) (lineArrow (z - x)) evArrow).hom)).1 ((Category.assoc _ _ _).trans
      (((congrArg _ (Category.assoc _ _ _)).trans hfac).trans
        (Eq.symm ((productCell_comp_inserted _ i).trans ?_))))
  rw [Equiv.apply_symm_apply]
  rfl

/-- A class under which lies the removal of the sheet followed by the unit is, transposed,
invertible. -/
theorem isIso_homEquiv₁ {z n : ℤ} (m : lineArrow n ⟶ evArrow ≫ stateArrow z)
    {S : 𝟙 pairEnd.orientedPoints ⟶ evUnder ≫ coevUnder}
    {Q : sheetUnder ⟶ 𝟙 pairEnd.orientedPoints}
    (hS : Underlies rightUnit S) (hQ : Underlies sheetIso.inv Q) (hm : Underlies m (Q ≫ S)) :
    IsIso (adjRight.homEquiv₁ m) := by
  have hE : FramedBordism.Underlies evArrow evUnder := .oriented ev
  have hC1 := underlies_coevFoldArrow (-1)
  have hCz := underlies_stateArrow z
  have hL := underlies_lineArrow n
  obtain ⟨U, hU⟩ := Underlies.exists_cell (hC1.comp hE) (.id hC1.source) rightCounit
  have hj : Underlies (adjRight.homEquiv₁ m) (coevUnder ◁ (Q ≫ S) ≫
      (α_ coevUnder evUnder coevUnder).inv ≫ U ▷ coevUnder ≫ (λ_ coevUnder).hom) := by
    rw [Adjunction.homEquiv₁_apply]
    exact (Underlies.whiskerLeft hC1 hm).comp
      (((Underlies.associator hC1 hE hCz).inv (e := α_ _ evArrow (stateArrow z))).comp
        ((hU.whiskerRight hCz).comp (Underlies.leftUnitor hCz)))
  have hj₀ : Underlies (coevFoldArrow (-1) ◁ sheetIso.inv ≫ (ρ_ (coevFoldArrow (-1))).hom)
      (coevUnder ◁ (Q ≫ S) ≫
        (α_ coevUnder evUnder coevUnder).inv ≫ U ▷ coevUnder ≫ (λ_ coevUnder).hom) := by
    rw [← Generation.homEquiv₁_comp_unit adjRight, Adjunction.homEquiv₁_apply]
    exact (Underlies.whiskerLeft hC1 (hQ.comp hS)).comp
      (((Underlies.associator hC1 hE hC1).inv (e := α_ _ evArrow (coevFoldArrow (-1)))).comp
        ((hU.whiskerRight hC1).comp (Underlies.leftUnitor hC1)))
  have hT := hj₀.isIso
  have hI := hj.isIso_oriented
  exact FramedTwoCell.isIso_of_isIso_oriented (N := stateTurn z)
    (reachesEnds_comp_pairLine (oriented_coevFold (-1)) n)
    (connected_comp_pairLine (oriented_coevFold (-1)) n).1
    (isPreconnected_coev : IsPreconnected (stateTurn z).curve)
    (connected_comp_pairLine (oriented_coevFold (-1)) n).2 ⟨_, coevArc_mem 1⟩
    (eq_id_of_isIso_of_iso ((eqToIso (hC1.comp hL).eq.symm) ≪≫ @asIso _ _ _ _ _ hT)
      eq_id_coevUnder) (adjRight.homEquiv₁ m) hI

/-- The middle between two turned elbows as a cell on the oriented bordisms, upwards. -/
theorem heq_hcomp_middle' {y z n : ℤ} {T : sheetUnder ⟶ evUnder ≫ coevUnder}
    {s : (pairLine n).oriented ⟶ (ev.comp (stateTurn z)).oriented} (hs : HEq s T) :
    HEq (coevUnder ◁ (T ▷ evUnder))
      (Canon.TwoCell.hcomp (𝟙 (stateTurn y).oriented)
        (Canon.TwoCell.hcomp s (𝟙 ev.oriented))) := by
  revert s
  rw [FramedBordism.oriented_comp, oriented_stateTurn, oriented_stateTurn, oriented_pairLine]
  intro s hs
  cases hs
  rfl

/-- After the inverse isomorphism of states a cell of a pair of pants is the whiskered middle. -/
theorem inserted_comp_coproductCell {x y z n : ℤ} (i : stateArrow y ≫ lineArrow n ≅ stateArrow x)
    (j : coevFoldArrow (-1) ≫ lineArrow n ⟶ stateArrow z) :
    (α_ _ _ _).inv ≫ i.hom ▷ evArrow ≫ coproductCell i.inv j =
      stateArrow y ◁ (adjRight.homEquiv₁.symm j) ▷ evArrow ≫
        eqToHom (by simp only [Strict.assoc]) := by
  simp [coproductCell, Strict.associator_eqToIso]

/-- A class over a pair of pants to two standard circles is, above rotations of them, a cell of a
pair of pants. -/
theorem exists_eq_coproductCell {x y z : ℤ}
    (θ : circleTurn x ⟶ (circleTurn y).comp (circleTurn z))
    (hθ : HEq (FramedTwoCell.oriented θ)
      (coevHom (1 : ℤˣ) ◁ ((saddlePair (1 : ℤˣ)).inv ▷ evHom 1))) :
    ∃ (k l n : ℤ) (i : stateArrow y ≫ lineArrow n ≅ stateArrow x)
      (j : coevFoldArrow (-1) ≫ lineArrow n ⟶ stateArrow z), IsIso j ∧
      θ ≫ (FramedTwoCell.whiskerRight (FramedBordism.rotationHom rfl rfl (circleTurn y) k)
          (circleTurn z) : _ ⟶ _) ≫
        (FramedTwoCell.whiskerLeft (circleTurn y)
          (FramedBordism.rotationHom rfl rfl (circleTurn z) l) : _ ⟶ _) =
        coproductCell i.inv j := by
  obtain ⟨i, P, hP, hi⟩ := exists_stateIso (show y + (x - y) = x by ring)
  have hE : FramedBordism.Underlies evArrow evUnder := .oriented ev
  have hCy := underlies_stateArrow y
  have hCz := underlies_stateArrow z
  obtain ⟨S, hS⟩ := Underlies.exists_cell (.id hE.source) (hE.comp (underlies_coevFoldArrow (-1)))
    rightUnit
  have := hP.isIso
  have hQ : Underlies sheetIso.inv (asIso P).inv :=
    Underlies.inv (e := sheetIso) (e' := asIso P) hP
  have hi' : Underlies i.hom (coevUnder ◁ (asIso P).inv ≫ (ρ_ coevUnder).hom) :=
    Underlies.inv (e := i.symm) (e' := (ρ_ coevUnder).symm ≪≫ whiskerLeftIso coevUnder (asIso P))
      hi
  have e₁ : coevUnder ≫ evUnder = coevUnder ≫ 𝟙 pairEnd.orientedPoints ≫ evUnder := by
    rw [Strict.id_comp]
  have e₀ : coevUnder ≫ (evUnder ≫ coevUnder) ≫ evUnder =
      (coevUnder ≫ evUnder) ≫ (coevUnder ≫ evUnder) := by
    simp only [Strict.assoc]
  have hT : Underlies (N := (stateArrow y ≫ evArrow) ≫ (stateArrow z ≫ evArrow)) θ
      (eqToHom e₁ ≫ coevUnder ◁ (S ▷ evUnder) ≫ eqToHom e₀) :=
    .of_heq ((underlies_stateArrow x).comp hE) ((hCy.comp hE).comp (hCz.comp hE))
      (hθ.trans (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
        (heq_middle (congr_arg_heq (fun W ↦ 𝟙 W) orientedPoints_pairEnd) heq_elbows
          (hS.heq_oriented.trans heq_oriented_rightUnit))).symm)
  -- the source padded by the turned line
  let x' : (stateTurn y).comp ((pairLine (x - y)).comp ev) ⟶
      (circleTurn y).comp (circleTurn z) :=
    (α_ (stateArrow y) (lineArrow (x - y)) evArrow).inv ≫ i.hom ▷ evArrow ≫ θ
  have hx' : Underlies (M := stateArrow y ≫ (lineArrow (x - y) ≫ evArrow))
      (N := (stateArrow y ≫ evArrow) ≫ (stateArrow z ≫ evArrow)) x'
      (coevUnder ◁ (((asIso P).inv ≫ S) ▷ evUnder) ≫ eqToHom e₀) := by
    rw [← inserted_comp_middle S (asIso P).inv e₁ e₀]
    exact ((Underlies.associator hCy (underlies_lineArrow (x - y)) hE).inv
      (e := α_ (stateArrow y) (lineArrow (x - y)) evArrow)).comp ((hi'.whiskerRight hE).comp hT)
  obtain ⟨s, hs⟩ : ∃ s : (pairLine (x - y)).oriented ⟶ (ev.comp (stateTurn z)).oriented,
      HEq s ((asIso P).inv ≫ S) :=
    ⟨eqToHom (underlies_lineArrow (x - y)).eq.symm ≫ ((asIso P).inv ≫ S) ≫
      eqToHom (hE.comp hCz).eq, (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)⟩
  have hlen : (pairLine (x - y)).length = (ev.comp (stateTurn z)).length :=
    show (2 : ℝ) = 1 + 1 by norm_num
  obtain ⟨k, l, m, hm, hfac⟩ := exists_coproduct_factor (f := stateTurn y) (f₁ := stateTurn z)
    (g := ev) rfl one_pos (fun η hη ↦ isPreconnected_coev_before hη)
    (fun a η hη ↦ isPreconnected_ev_after a hη) hlen x' s
    (by
      refine eq_of_heq (hx'.heq_oriented.symm.trans (((comp_eqToHom_heq _ _).trans
        (heq_hcomp_middle' (y := y) hs)).trans ?_))
      refine HEq.symm ((eqToHom_comp_heq _ _).trans ?_)
      exact comp_eqToHom_heq _ _)
  have hm' : Underlies (M := lineArrow (x - y)) (N := evArrow ≫ stateArrow z) m
      ((asIso P).inv ≫ S) :=
    .of_heq (underlies_lineArrow _) (hE.comp hCz) ((heq_of_eq hm).trans hs)
  refine ⟨k, l, x - y, i, adjRight.homEquiv₁ m, isIso_homEquiv₁ m hS hQ hm', ?_⟩
  refine (cancel_epi ((α_ (stateArrow y) (lineArrow (x - y)) evArrow).inv ≫
    i.hom ▷ evArrow)).1 (Eq.trans ?_ ((hfac.trans (Eq.symm ((inserted_comp_coproductCell i
      (adjRight.homEquiv₁ m)).trans ?_))).trans (Category.assoc _ _ _).symm))
  · refine Eq.symm ((Category.assoc _ _ _).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    congr 1
    exact Category.assoc _ _ _
  · rw [Equiv.symm_apply_apply]
    rfl

end FramedModel

end CobordismLow
