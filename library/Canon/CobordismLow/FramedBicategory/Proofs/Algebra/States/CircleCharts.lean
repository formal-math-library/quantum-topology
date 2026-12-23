/-
The comparison of loops of powers with circles, and the discs in charts.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.StrandAtoms
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.Moves

/-!
# Loops of powers as circles

The left adjoint of the evaluation is, by cusps, the coevaluation followed by its twist. So the
state of an endomorphism behind it is the loop of the twist and that endomorphism, naturally, and
the loop of a power of the twists is the circle of the next degree. In these charts the birth of a
circle is the disc and the death is the counit.

## Main definitions

* `CobordismLow.FreeFramed.loopState`: closed states as loops.
* `CobordismLow.FreeFramed.circleComparison`: loops of powers as circles.
* `CobordismLow.FreeFramed.rightComparison`: the right adjoint through the twists.

## Main results

* `CobordismLow.FreeFramed.isGeneratedCell_birth`: the birth is the disc in charts.
* `CobordismLow.FreeFramed.isGeneratedCell_death`: the death is the counit in charts.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalPresentation.Free

universe w v u in
/-- A 2-morphism behind a factor passes a change of that factor. -/
theorem whiskered_naturality {B : Type u} [Bicategory.{w, v} B] {o P : B} {L C : o ⟶ P}
    {T H H' K K' : P ⟶ P} (κ : L ≅ C ≫ T) (t : T ≫ H ≅ K) (t' : T ≫ H' ≅ K') (X : H ⟶ H')
    (Y : K ⟶ K') (e : P ⟶ o) (key : T ◁ X ≫ t'.hom = t.hom ≫ Y) :
    (L ◁ X) ▷ e ≫ (whiskerRightIso (whiskerRightIso κ H' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso C t') e ≪≫
        α_ _ _ _).hom =
      (whiskerRightIso (whiskerRightIso κ H ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso C t) e ≪≫
        α_ _ _ _).hom ≫ C ◁ (Y ▷ e) := by
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← associator_naturality_middle, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  congr 2
  rw [whisker_exchange_assoc, comp_whiskerLeft]
  simp [← Bicategory.whiskerLeft_comp, key]

universe w v u in
/-- A tensor product with an identity passes a 2-morphism of one factor. -/
theorem tensor_id_naturality {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
    {a b : M} (T : a ⟶ a) {h h' : a ⟶ a} (η : h ⟶ h') :
    tensorHom T (𝟙 b) ◁ tensorHom₂ η (𝟙 (𝟙 b)) ≫
        (tensorComp T (𝟙 b) h' (𝟙 b) ≪≫ tensorIso (Iso.refl _) (λ_ (𝟙 b))).hom =
      (tensorComp T (𝟙 b) h (𝟙 b) ≪≫ tensorIso (Iso.refl _) (λ_ (𝟙 b))).hom ≫
        tensorHom₂ (T ◁ η) (𝟙 (𝟙 b)) := by
  change _ ≫ _ ≫ tensorHom₂ (𝟙 _) (λ_ (𝟙 b)).hom =
    ((tensorComp T (𝟙 b) h (𝟙 b)).hom ≫ tensorHom₂ (𝟙 _) (λ_ (𝟙 b)).hom) ≫ _
  rw [Category.assoc, reassoc_of% whiskerLeft_tensorHom₂_tensorComp T (𝟙 b) η (𝟙 (𝟙 b)),
    ← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
  simp

universe w v u in
/-- A twisted coevaluation followed by a pair of powers of which the second is zero: the powers
may be added before or after the zero is split off. -/
theorem twisted_state_power {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
    {a b c : M} {L R C : c ⟶ tensorObj a b} {T S : a ⟶ a} (W : IntPowers a) (V : IntPowers b)
    {p q s : ℤ} (l : T ≅ W.pow p) (r : S ≅ W.pow s) (h : p + q = s)
    (h' : ((p, 0) : ℤ × ℤ) + (q, 0) = (s, 0)) (κL : L ≅ C ≫ tensorHom T (𝟙 b))
    (κR : R ≅ C ≫ tensorHom S (𝟙 b)) :
    whiskerRightIso (κL ≪≫ whiskerLeftIso C (tensorIso l V.zero.symm)) (gridPow W V (q, 0)) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso C (gridAdd W V h') ≪≫
          (κR ≪≫ whiskerLeftIso C (tensorIso r V.zero.symm)).symm =
      (κR ≪≫ whiskerLeftIso C (tensorIso (r ≪≫ (W.add h).symm ≪≫ whiskerRightIso l.symm _)
          (Iso.refl (𝟙 b))) ≪≫
        (whiskerRightIso κL _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso C
          (tensorComp T (𝟙 b) (W.pow q) (𝟙 b) ≪≫ tensorIso (Iso.refl _) (λ_ (𝟙 b)))).symm ≪≫
        whiskerLeftIso L (tensorIso (Iso.refl _) V.zero.symm)).symm := by
  have h₁ : tensorHom₂ l.hom V.zero.inv ▷ gridPow W V (q, 0) ≫ (gridAdd W V h').hom ≫
      tensorHom₂ r.inv V.zero.hom =
      tensorHom T (𝟙 b) ◁ tensorHom₂ (𝟙 (W.pow q)) V.zero.hom ≫
        (tensorComp T (𝟙 b) (W.pow q) (𝟙 b)).hom ≫ tensorHom₂ (𝟙 _) (λ_ (𝟙 b)).hom ≫
          tensorHom₂ (l.hom ▷ W.pow q ≫ (W.add h).hom ≫ r.inv) (𝟙 (𝟙 b)) := by
    rw [gridAdd_hom, Category.assoc, reassoc_of% tensorHom₂_whiskerRight_tensorComp l.hom,
      reassoc_of% whiskerLeft_tensorHom₂_tensorComp T (𝟙 b) (𝟙 (W.pow q)) V.zero.hom]
    simp only [← HomFunctor.tensorHom₂_comp, Bicategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id, Category.assoc, id_whiskerLeft, Iso.inv_hom_id]
    rw [show (V.add (congrArg Prod.snd h')).hom = _ from V.zero_add 0]
    simp
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc, comp_whiskerRight]
  rw [whisker_exchange_assoc, comp_whiskerLeft_assoc]
  simp only [whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc, ← Bicategory.whiskerLeft_comp]
  congr 2
  refine h₁.trans ?_
  congr 3
  change _ = tensorHom₂ ((l.hom ▷ W.pow q ≫ (W.add h).hom) ≫ r.inv) (𝟙 (𝟙 b))
  rw [Category.assoc]

variable (κ : evLeftHom ≅ coevHom ≫ tensorHom leftTwist (𝟙 negPt))

/-- An endomorphism behind the left adjoint is a twisted coevaluation. -/
def stateTwist (h : posPt ⟶ posPt) :
    evLeftHom ≫ tensorHom h (𝟙 negPt) ≅ coevHom ≫ tensorHom (leftTwist ≫ h) (𝟙 negPt) :=
  whiskerRightIso κ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso coevHom
    (tensorComp leftTwist (𝟙 negPt) h (𝟙 negPt) ≪≫ tensorIso (Iso.refl _) (λ_ (𝟙 negPt)))

/-- An endomorphism behind the left adjoint, closed, is a loop. -/
def loopState (h : posPt ⟶ posPt) :
    (evLeftHom ≫ tensorHom h (𝟙 negPt)) ≫ evHom ≅ loopHom (leftTwist ≫ h) :=
  whiskerRightIso (stateTwist κ h) evHom ≪≫ α_ _ _ _

variable {κ} in
/-- The comparison of closed states with loops is a pasting. -/
theorem isPastingIso_loopState (hκ : IsPastingIso cusps κ) (h : posPt ⟶ posPt) :
    IsPastingIso cusps (loopState κ h) := by
  unfold loopState stateTwist
  have e : IsPastingIso cusps (tensorIso (Iso.refl (leftTwist ≫ h)) (λ_ (𝟙 negPt))) :=
    (IsPastingIso.refl _).tensor (isPastingIso_cohIso (.idComp (𝟙 negPt)))
  constructor <;> repeat' first
    | exact hκ.hom | exact hκ.inv | exact e.hom | exact e.inv | constructor

/-- The comparison is natural in the endomorphism. -/
theorem loopState_naturality {h h' : posPt ⟶ posPt} (η : h ⟶ h') :
    (evLeftHom ◁ tensorHom₂ η (𝟙 (𝟙 negPt))) ▷ evHom ≫ (loopState κ h').hom =
      (loopState κ h).hom ≫ loopCell (leftTwist ◁ η) := by
  exact whiskered_naturality κ _ _ _ _ evHom (tensor_id_naturality leftTwist η)

universe w v u in
/-- A single letter, read in the chart and split off again, is the zero power behind it. -/
theorem letter_cancel_add {B : Type u} [Bicategory.{w, v} B] {P : B} (W : IntPowers P)
    {T : P ⟶ P} {p s : ℤ} (t : T ≅ W.pow p) (h : p + 0 = s) :
    (t.hom ▷ 𝟙 P ≫ W.pow p ◁ W.zero.inv ≫ (W.add h).hom) ≫ (W.add h).inv ≫ t.inv ▷ W.pow 0 =
      T ◁ W.zero.inv := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [whisker_exchange, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp]

universe w v u in
/-- The powers zero of both factors are inserted behind a 1-morphism one after the other. -/
theorem insert_zeros {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
    {a b c x : M} (L : c ⟶ tensorObj a b) (e : tensorObj a b ⟶ x) {h : a ⟶ a} {k : b ⟶ b}
    (η : 𝟙 a ⟶ h) (θ : 𝟙 b ⟶ k) :
    ((ρ_ L).inv ≫ L ◁ (tensorId a b).inv) ▷ e ≫ (L ◁ tensorHom₂ η (𝟙 (𝟙 b))) ▷ e ≫
        (L ◁ tensorHom₂ (𝟙 h) θ) ▷ e =
      ((ρ_ L).inv ≫ L ◁ ((tensorId a b).inv ≫ tensorHom₂ η θ)) ▷ e := by
  simp only [← comp_whiskerRight, Category.assoc, ← Bicategory.whiskerLeft_comp,
    ← HomFunctor.tensorHom₂_comp, Category.comp_id, Category.id_comp]

universe v u in
/-- A composite through two comparisons collapses by their naturality. -/
theorem comp_comparisons {C : Type u} [Category.{v} C] {X A B B₁ A' B' Z : C} (a : X ⟶ A)
    (s : A ≅ B) {s' : A' ≅ B'} {p : B ⟶ B₁} {q : B₁ ⟶ B'} {m : A ⟶ A'} {n : B ⟶ B'}
    (hn : p ≫ q = n) (hm : m ≫ s'.hom = s.hom ≫ n) (z : A' ⟶ Z) :
    a ≫ s.hom ≫ p ≫ q ≫ s'.inv ≫ z = a ≫ m ≫ z := by
  rw [reassoc_of% hn, ← reassoc_of% hm, Iso.hom_inv_id_assoc]

universe v u in
/-- A comparison behind a unitor. -/
theorem comp_unitor_chart {C : Type u} [Category.{v} C] [MonoidalCategory C] {X A B D : C}
    (a : X ⟶ A) (s : A ⟶ B) (c : B ⟶ D) :
    (a ≫ s ≫ (MonoidalCategoryStruct.rightUnitor B).inv) ≫
        MonoidalCategoryStruct.tensorHom c (𝟙 _) =
      (a ≫ s ≫ c) ≫ (MonoidalCategoryStruct.rightUnitor D).inv := by
  simp only [Category.assoc, MonoidalCategory.tensorHom_id]
  rw [← MonoidalCategory.rightUnitor_inv_naturality]

universe v u in
/-- A birth followed by a chart is the birth of the value. -/
theorem unit_comp_chart {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B D : C}
    (u : MonoidalCategoryStruct.tensorUnit C ⟶ A) {j : A ⟶ B}
    {c : B ⟶ MonoidalCategoryStruct.tensorObj D (MonoidalCategoryStruct.tensorUnit C)} {a : A ⟶ D}
    (h : j ≫ c = a ≫ (MonoidalCategoryStruct.rightUnitor D).inv) :
    𝟙 _ ≫ (𝟙 _ ≫ u ≫ j) ≫ c = (MonoidalCategoryStruct.leftUnitor _).inv ≫
      MonoidalCategoryStruct.whiskerRight (u ≫ a) (MonoidalCategoryStruct.tensorUnit C) := by
  rw [Category.id_comp, Category.id_comp, Category.assoc, h, MonoidalCategory.unitors_inv_equal,
    ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc]

universe w v u in
/-- The chart of a single letter forgets the unit behind it. -/
theorem rightUnitor_comp_letter {B : Type u} [Bicategory.{w, v} B] {P : B} (W : IntPowers P)
    {T : P ⟶ P} {p : ℤ} (t : T ≅ W.pow p) :
    (ρ_ T).inv ≫ t.hom ▷ 𝟙 P ≫ W.pow p ◁ W.zero.inv ≫ (W.add (Int.add_zero p)).hom = t.hom := by
  rw [W.add_zero p]
  simp

universe w v u in
/-- A composite on a state, closed. -/
theorem whiskerRight_state {B : Type u} [Bicategory.{w, v} B] {o P : B} {R C A A' : o ⟶ P}
    {T K : P ⟶ P} (k : R ≅ C ≫ T) {f : T ⟶ K} (s : A ≅ C ≫ K) (z : A ⟶ A') (e : P ⟶ o) :
    (k.hom ▷ e ≫ (α_ C T e).hom) ≫ C ◁ (f ▷ e) ≫
        (whiskerRightIso s e ≪≫ α_ C K e).inv ≫ z ▷ e =
      (k.hom ≫ C ◁ f ≫ s.inv ≫ z) ▷ e := by
  simp

universe v u in
/-- Three consecutive factors are replaced by their composite. -/
theorem comp_fold {C : Type u} [Category.{v} C] {X A B D E Z : C} (a : X ⟶ A) {p : A ⟶ B}
    {q : B ⟶ D} {q' : D ⟶ E} {n : A ⟶ E} (hn : p ≫ q ≫ q' = n) (z : E ⟶ Z) :
    a ≫ p ≫ q ≫ q' ≫ z = a ≫ n ≫ z := by
  rw [← hn]
  simp

universe v u in
/-- A chart followed by a death is the death of the value. -/
theorem chart_comp_counit {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B D : C}
    (j : A ≅ B) (c : B ≅ MonoidalCategoryStruct.tensorObj D (MonoidalCategoryStruct.tensorUnit C))
    (a : A ≅ D) {u : A ⟶ MonoidalCategoryStruct.tensorUnit C}
    {k : D ⟶ MonoidalCategoryStruct.tensorUnit C} (hu : a.inv ≫ u = k)
    (h : j.hom ≫ c.hom = a.hom ≫ (MonoidalCategoryStruct.rightUnitor D).inv) :
    c.inv ≫ (j.inv ≫ u ≫ 𝟙 _) ≫ 𝟙 _ =
      MonoidalCategoryStruct.whiskerRight k (MonoidalCategoryStruct.tensorUnit C) ≫
        (MonoidalCategoryStruct.leftUnitor _).hom := by
  rw [MonoidalCategory.unitors_equal, MonoidalCategory.rightUnitor_naturality, Category.comp_id,
    Category.comp_id, ← hu, ← cancel_epi c.hom, Iso.hom_inv_id_assoc, ← cancel_epi j.hom,
    Iso.hom_inv_id_assoc, reassoc_of% h, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

/-- The powers of the twists. -/
abbrev twistPowers : IntPowers posPt := universalData.strandPowers

/-- The power one is the right twist. -/
abbrev twistChartRight : rightTwist ≅ twistPowers.pow 1 := universalData.strandChartRight

/-- The power minus one is the left twist. -/
abbrev twistChartLeft : leftTwist ≅ twistPowers.pow (-1) := universalData.strandChartLeft

/-- The loop of a power is the circle of the next degree. -/
def circleComparison (q : ℤ) :
    loopHom (twistPowers.pow q) ≅
      universalData.circlePowers.circle universalData.adjLeft (q + 1) :=
  whiskerLeftIso coevHom (whiskerRightIso (tensorIso
    ((twistPowers.add (show -1 + (q + 1) = q by omega)).symm ≪≫
      whiskerRightIso twistChartLeft.symm _) (Iso.refl (𝟙 negPt))) evHom) ≪≫
  (loopState κ (twistPowers.pow (q + 1))).symm ≪≫
  whiskerRightIso (whiskerLeftIso evLeftHom
    (tensorIso (Iso.refl _) universalData.partnerPowers.zero.symm)) evHom

/-- The left adjoint followed by the power two is the right adjoint, through the twists. -/
def rightComparison (κ' : evRightHom ≅ coevHom ≫ tensorHom rightTwist (𝟙 negPt)) :
    evLeftHom ≫ tensorHom (twistPowers.pow 2) (universalData.partnerPowers.pow 0) ≅ evRightHom :=
  (κ' ≪≫ whiskerLeftIso coevHom (tensorIso (twistChartRight ≪≫
      (twistPowers.add (show (-1 : ℤ) + 2 = 1 from rfl)).symm ≪≫
        whiskerRightIso twistChartLeft.symm _) (Iso.refl (𝟙 negPt))) ≪≫
    (stateTwist κ (twistPowers.pow 2)).symm ≪≫ whiskerLeftIso evLeftHom
      (tensorIso (Iso.refl _) universalData.partnerPowers.zero.symm)).symm

variable {κ} (hκ : IsPastingIso cusps κ)
  (full : ∀ q : ℤ, universalData.circlePowers.rotate universalData.adjLeft (q - 1) q = 𝟙 _)
  (turn : ∀ a b : ℤ,
    universalData.circlePowers.pair universalData.adjLeft universalData.adjRight
          universalData.circlePowersRight (show a + 1 + (1 - a) = 2 by ring) ≫
        universalData.circlePowers.rotate universalData.adjLeft (b + 1) (a + 1) ▷
          universalData.circlePowers.circle universalData.adjLeft (1 - a) ≫
        universalData.circlePowers.mul universalData.adjLeft
          (show a + 1 + (1 - a) = 2 by ring) =
      universalData.circlePowers.pair universalData.adjLeft universalData.adjRight
          universalData.circlePowersRight (show b + 1 + (1 - b) = 2 by ring) ≫
        universalData.circlePowers.rotate universalData.adjLeft (-a + 1) (b + 1) ▷
          universalData.circlePowers.circle universalData.adjLeft (1 - b) ≫
        universalData.circlePowers.mul universalData.adjLeft
          (show b + 1 + (1 - b) = 2 by ring))

/-- The circles of the free pair with their operations. -/
abbrev freeFrobenius : FramedFrobenius ((unit : presentation.Free) ⟶ unit) :=
  universalData.frobeniusOfTurns full turn

include hκ in
/-- The birth of a circle is the disc in charts. -/
theorem isGeneratedCell_birth
    (hC : PastingsGenerated (freeFrobenius full turn) twistPowers twistChartRight twistChartLeft
      (circleComparison κ)) :
    IsGeneratedCell (freeFrobenius full turn) twistPowers twistChartRight twistChartLeft
      (circleComparison κ) leftAdjunction.unit := by
  let j : evLeftHom ≫ evHom ≅ chainHom [[false]] :=
    whiskerRightIso ((ρ_ evLeftHom).symm ≪≫ whiskerLeftIso evLeftHom (tensorId posPt negPt).symm)
      evHom ≪≫ loopState κ (𝟙 posPt) ≪≫ (ρ_ (wordLoop [false])).symm
  refine .of_chart hC [] [[false]] (Iso.refl _) j (.refl _) ?_ ?_
  · constructor <;> repeat' first
      | exact (isPastingIso_loopState hκ _).hom | exact (isPastingIso_loopState hκ _).inv
      | constructor
  have key : j.hom ≫ (chainChart (freeFrobenius full turn) twistPowers twistChartRight
        twistChartLeft (circleComparison κ) [[false]]).hom =
      ((ρ_ evLeftHom).inv ≫ evLeftHom ◁ universalData.circlePowers.zero.inv) ▷ evHom ≫
        (ρ_ (universalData.circlePowers.circle universalData.adjLeft 0)).inv := by
    refine (comp_unitor_chart _ _ _).trans (congrArg (· ≫ _) ?_)
    have hn : loopCell (twistPowers.chart twistChartRight twistChartLeft [false]).hom ≫
        loopCell ((twistPowers.add (show (-1 : ℤ) + 0 = -1 from rfl)).inv ≫
          twistChartLeft.inv ▷ twistPowers.pow 0) =
          loopCell (leftTwist ◁ twistPowers.zero.inv) :=
      (loopCell_comp _ _).symm.trans
        (congrArg (fun φ => loopCell φ) (letter_cancel_add twistPowers twistChartLeft _))
    refine Eq.trans ?_ (insert_zeros evLeftHom evHom twistPowers.zero.inv
      universalData.partnerPowers.zero.inv)
    exact comp_comparisons _ _ hn (loopState_naturality κ twistPowers.zero.inv) _
  rw [show leftAdjunction.unit = universalData.adjLeft.unit from
    (eq_of_heq (universalModel_hom₂ Cell.leftUnit)).symm]
  change (freeFrobenius full turn).Generated [] [0]
    (𝟙 _ ≫ (𝟙 _ ≫ universalData.adjLeft.unit ≫ j.hom) ≫ _)
  convert FramedFrobenius.Generated.one (F := freeFrobenius full turn) [] using 1
  exact unit_comp_chart _ key

/-- The isomorphism of the two adjoints of the fully dual data is the comparison through the
twists. -/
theorem circlePowersRight_eq :
    universalData.circlePowersRight =
      rightComparison universalData.stateTwistLeft universalData.stateTwistRight :=
  twisted_state_power universalData.strandPowers universalData.partnerPowers twistChartLeft
    twistChartRight (show (-1 : ℤ) + 2 = 1 from rfl)
    (show ((-1, 0) : ℤ × ℤ) + (2, 0) = (1, 0) by simp) universalData.stateTwistLeft
    universalData.stateTwistRight

variable {κ' : evRightHom ≅ coevHom ≫ tensorHom rightTwist (𝟙 negPt)}

/-- The death of a circle is the counit in charts, where the right adjoint is compared through the
twists. -/
theorem isGeneratedCell_death (hκ' : IsPastingIso cusps κ')
    (he : universalData.circlePowersRight = rightComparison κ κ')
    (hC : PastingsGenerated (freeFrobenius full turn) twistPowers twistChartRight twistChartLeft
      (circleComparison κ)) :
    IsGeneratedCell (freeFrobenius full turn) twistPowers twistChartRight twistChartLeft
      (circleComparison κ) rightAdjunction.counit := by
  let j : evRightHom ≫ evHom ≅ chainHom [[true]] :=
    (whiskerRightIso κ' evHom ≪≫ α_ _ _ _) ≪≫ whiskerLeftIso coevHom (whiskerRightIso
      (tensorIso (ρ_ rightTwist).symm (Iso.refl (𝟙 negPt))) evHom) ≪≫ (ρ_ (wordLoop [true])).symm
  refine .of_chart hC [[true]] [] j (Iso.refl _) ?_ (.refl _) ?_
  · have e : IsPastingIso cusps (tensorIso (ρ_ rightTwist).symm (Iso.refl (𝟙 negPt))) :=
      ((isPastingIso_cohIso (.compId _)).symm).tensor (.refl _)
    constructor <;> repeat' first
      | exact hκ'.hom | exact hκ'.inv | exact e.hom | exact e.inv | constructor
  have key : j.hom ≫ (chainChart (freeFrobenius full turn) twistPowers twistChartRight
        twistChartLeft (circleComparison κ) [[true]]).hom =
      (rightComparison κ κ').inv ▷ evHom ≫
        (ρ_ (universalData.circlePowers.circle universalData.adjLeft 2)).inv := by
    refine (comp_unitor_chart _ _ _).trans (congrArg (· ≫ _) ?_)
    have hn : loopCell (ρ_ rightTwist).inv ≫
        loopCell (twistPowers.chart twistChartRight twistChartLeft [true]).hom ≫
        loopCell ((twistPowers.add (show (-1 : ℤ) + 2 = 1 from rfl)).inv ≫
          twistChartLeft.inv ▷ twistPowers.pow 2) =
        loopCell (twistChartRight.hom ≫
          (twistPowers.add (show (-1 : ℤ) + 2 = 1 from rfl)).inv ≫
            twistChartLeft.inv ▷ twistPowers.pow 2) := by
      refine (congrArg (loopCell _ ≫ ·) (loopCell_comp _ _).symm).trans
        ((loopCell_comp _ _).symm.trans (congrArg (fun φ => loopCell φ) ?_))
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (rightUnitor_comp_letter twistPowers twistChartRight))
    exact (comp_fold _ hn _).trans (whiskerRight_state κ' _ _ evHom)
  have hu : (rightComparison κ κ').hom ▷ evHom ≫ universalData.adjRight.counit =
      (freeFrobenius full turn).counit := by
    rw [← he]
    rfl
  rw [show rightAdjunction.counit = universalData.adjRight.counit from
    (eq_of_heq (universalModel_hom₂ Cell.rightCounit)).symm]
  change (freeFrobenius full turn).Generated [2] []
    (_ ≫ (j.inv ≫ universalData.adjRight.counit ≫ 𝟙 _) ≫ 𝟙 _)
  convert FramedFrobenius.Generated.counit (F := freeFrobenius full turn) [] using 1
  exact chart_comp_counit j _ (whiskerRightIso (rightComparison κ κ') evHom).symm hu key

end CobordismLow.FreeFramed
