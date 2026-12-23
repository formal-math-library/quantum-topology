/-
The separate saddles of closed cells in charts.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.CircleCharts
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ChainNormal
import Canon.Lemmas.CobordismLow.SlidStates

/-!
# Separate saddles as merges and splittings of circles

Up to pastings the two 1-morphisms of a separate saddle are chains beside a twisted coevaluation and
a twisted evaluation. In the charts of circles the saddle of the left adjunction then merges the
circle of the two twists and the saddle of the right adjunction splits it.

## Main results

* `CobordismLow.FreeFramed.merge_words_eq`, `split_words_eq`: the exact values between words.
* `CobordismLow.FreeFramed.isGeneratedCell_merge`, `isGeneratedCell_split`.
-/

noncomputable section

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData

section Grid

universe w v u

open Canon.SymmetricMonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}
  (W : IntPowers a) (V : IntPowers b)

/-- A 2-morphism of both factors passes the inverse tensorator on the left. -/
theorem tensorComp_inv_whiskerRight {f f' : a ⟶ a} {g g' : b ⟶ b} (η : f ⟶ f') (θ : g ⟶ g')
    (k : a ⟶ a) (l : b ⟶ b) :
    (tensorComp f g k l).inv ≫ tensorHom₂ η θ ▷ tensorHom k l =
      tensorHom₂ (η ▷ k) (θ ▷ l) ≫ (tensorComp f' g' k l).inv := by
  rw [Iso.inv_comp_eq, ← reassoc_of% tensorHom₂_whiskerRight_tensorComp η θ k l,
    Iso.hom_inv_id, Category.comp_id]

/-- A 2-morphism of both factors passes the inverse tensorator on the right. -/
theorem tensorComp_inv_whiskerLeft (f : a ⟶ a) (g : b ⟶ b) {k k' : a ⟶ a} {l l' : b ⟶ b}
    (η : k ⟶ k') (θ : l ⟶ l') :
    (tensorComp f g k l).inv ≫ tensorHom f g ◁ tensorHom₂ η θ =
      tensorHom₂ (f ◁ η) (g ◁ θ) ≫ (tensorComp f g k' l').inv := by
  rw [Iso.inv_comp_eq, ← reassoc_of% whiskerLeft_tensorHom₂_tensorComp f g η θ,
    Iso.hom_inv_id, Category.comp_id]

/-- A letter split off a power beside the power zero. -/
theorem gridLetter_shift {y T : a ⟶ a} {q q' p : ℤ} (f : y ≅ W.pow q) (t : T ≅ W.pow p)
    (h : p + q' = q) (e : ((p, 0) : ℤ × ℤ) + (q', 0) = (q, 0)) :
    (tensorHom₂ f.hom (𝟙 (𝟙 b)) ≫
        tensorHom₂ ((W.add h).inv ≫ t.inv ▷ W.pow q') (𝟙 (𝟙 b))) ≫
      (tensorHom₂ (𝟙 (T ≫ W.pow q')) (λ_ (𝟙 b)).inv ≫
          (tensorComp T (𝟙 b) (W.pow q') (𝟙 b)).inv) ≫
        tensorHom T (𝟙 b) ◁ tensorHom₂ (𝟙 (W.pow q')) V.zero.inv =
      (gridLetter W V f).hom ≫ (gridAdd W V e).inv ≫
        (gridLetter W V t).inv ▷ gridPow W V (q', 0) := by
  change _ = tensorHom₂ f.hom V.zero.inv ≫ (gridAdd W V e).inv ≫
    tensorHom₂ t.inv V.zero.hom ▷ tensorHom (W.pow q') (V.pow 0)
  have k : (V.add (show (0 : ℤ) + 0 = 0 from rfl)).inv =
      (λ_ _).inv ≫ V.zero.inv ▷ V.pow 0 := by
    rw [← cancel_mono (V.add (show (0 : ℤ) + 0 = 0 from rfl)).hom, Iso.inv_hom_id,
      show (V.add (show (0 : ℤ) + 0 = 0 from rfl)).hom = _ from V.zero_add 0]
    simp
  have kz : V.zero.inv ≫ (V.add (show (0 : ℤ) + 0 = 0 from rfl)).inv ≫ V.zero.hom ▷ V.pow 0 =
      (λ_ (𝟙 b)).inv ≫ 𝟙 b ◁ V.zero.inv := by
    rw [k, Category.assoc, inv_hom_whiskerRight, Category.comp_id, leftUnitor_inv_naturality]
  rw [gridAdd_inv]
  simp only [Category.assoc]
  rw [tensorComp_inv_whiskerLeft, tensorComp_inv_whiskerRight]
  simp only [← Category.assoc, ← HomFunctor.tensorHom₂_comp]
  congr 2
  · simp [Category.assoc]
  · simpa [Category.assoc] using kz.symm

/-- A product of powers beside the power zero. -/
theorem gridLetter_mul {x y z : a ⟶ a} {p q s : ℤ} (f : x ≅ W.pow p) (g : y ≅ W.pow q)
    (k : z ≅ W.pow s) (m : x ≫ y ≅ z) (h : p + q = s)
    (e : ((p, 0) : ℤ × ℤ) + (q, 0) = (s, 0))
    (hm : m.hom ≫ k.hom = f.hom ▷ y ≫ W.pow p ◁ g.hom ≫ (W.add h).hom) :
    (tensorComp x (𝟙 b) y (𝟙 b) ≪≫ tensorIso m (λ_ (𝟙 b))).hom ≫ (gridLetter W V k).hom =
      (gridLetter W V f).hom ▷ tensorHom y (𝟙 b) ≫
        gridPow W V (p, 0) ◁ (gridLetter W V g).hom ≫ (gridAdd W V e).hom := by
  change ((tensorComp x (𝟙 b) y (𝟙 b)).hom ≫ tensorHom₂ m.hom (λ_ (𝟙 b)).hom) ≫
      tensorHom₂ k.hom V.zero.inv =
    tensorHom₂ f.hom V.zero.inv ▷ tensorHom y (𝟙 b) ≫
      tensorHom (W.pow p) (V.pow 0) ◁ tensorHom₂ g.hom V.zero.inv ≫ (gridAdd W V e).hom
  have kz : V.zero.inv ▷ 𝟙 b ≫ V.pow 0 ◁ V.zero.inv ≫
      (V.add (show (0 : ℤ) + 0 = 0 from rfl)).hom = (λ_ (𝟙 b)).hom ≫ V.zero.inv := by
    rw [show (V.add (show (0 : ℤ) + 0 = 0 from rfl)).hom = _ from V.zero_add 0,
      whisker_exchange_assoc, inv_hom_whiskerRight_assoc, leftUnitor_naturality]
  rw [gridAdd_hom, reassoc_of% whiskerLeft_tensorHom₂_tensorComp,
    reassoc_of% tensorHom₂_whiskerRight_tensorComp]
  simp only [Category.assoc, ← HomFunctor.tensorHom₂_comp]
  rw [hm, ← kz]

end Grid

namespace FreeFramed

open Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalPresentation.Free

section Monoidal

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B D P Q S : C} (a : A ≅ P)
  (b : B ≅ Q) (c : D ≅ S)

universe v' u' in
/-- A morphism between composite comparisons. -/
theorem conj_trans {C : Type u'} [Category.{v'} C] {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (i : X₁ ≅ X₂)
    (i' : X₂ ≅ X₃) (j : Y₁ ≅ Y₂) (j' : Y₂ ≅ Y₃) (η : X₁ ⟶ Y₁) :
    (i ≪≫ i').inv ≫ η ≫ (j ≪≫ j').hom = i'.inv ≫ (i.inv ≫ η ≫ j.hom) ≫ j'.hom := by
  simp

/-- A merge read in charts of the three objects. -/
theorem merge_chart (η : A ⊗ B ⟶ D) (m : P ⊗ Q ⟶ S) (h : η ≫ c.hom = (a.hom ⊗ₘ b.hom) ≫ m) :
    (a.inv ⊗ₘ (b.inv ⊗ₘ 𝟙 (𝟙_ C))) ≫ (A ◁ (ρ_ B).hom ≫ η ≫ (ρ_ D).inv) ≫ (c.hom ⊗ₘ 𝟙 _) =
      (α_ P Q (𝟙_ C)).inv ≫ m ▷ 𝟙_ C := by
  calc _ = P ◁ (ρ_ Q).hom ≫ (a.inv ⊗ₘ b.inv) ≫ (η ≫ c.hom) ≫ (ρ_ S).inv := by
        monoidal
    _ = P ◁ (ρ_ Q).hom ≫ ((a.inv ⊗ₘ b.inv) ≫ (a.hom ⊗ₘ b.hom)) ≫ m ≫ (ρ_ S).inv := by
        rw [h]; simp only [Category.assoc]
    _ = _ := by
        rw [tensorHom_comp_tensorHom, a.inv_hom_id, b.inv_hom_id, id_tensorHom_id]
        monoidal

/-- A splitting read in charts of the three objects. -/
theorem split_chart (η : D ⟶ A ⊗ B) (s : S ⟶ P ⊗ Q) (h : η ≫ (a.hom ⊗ₘ b.hom) = c.hom ≫ s) :
    (c.inv ⊗ₘ 𝟙 (𝟙_ C)) ≫ ((ρ_ D).hom ≫ η ≫ A ◁ (ρ_ B).inv) ≫
        (a.hom ⊗ₘ (b.hom ⊗ₘ 𝟙 (𝟙_ C))) = s ▷ 𝟙_ C ≫ (α_ P Q (𝟙_ C)).hom := by
  calc _ = (ρ_ S).hom ≫ c.inv ≫ (η ≫ (a.hom ⊗ₘ b.hom)) ≫ P ◁ (ρ_ Q).inv := by monoidal
    _ = (ρ_ S).hom ≫ s ≫ P ◁ (ρ_ Q).inv := by rw [h]; simp
    _ = _ := by monoidal

end Monoidal

/-- A word read as a letter and the rest. -/
theorem chart_cons (x : Bool) (v : List Bool) {d : ℤ} (e : IntPowers.degree v = d)
    (h : IntPowers.sign x + d = IntPowers.degree (x :: v)) :
    (Iso.refl _).hom ≫ (twistPowers.chart twistChartRight twistChartLeft (x :: v)).hom =
      (twistPowers.letterChart twistChartRight twistChartLeft x).hom ▷
          IntPowers.word rightTwist leftTwist v ≫
        twistPowers.pow (IntPowers.sign x) ◁ (twistPowers.chart twistChartRight twistChartLeft v ≪≫
          eqToIso (congrArg twistPowers.pow e)).hom ≫ (twistPowers.add h).hom := by
  subst e
  simp only [eqToIso_refl, Iso.trans_refl, Iso.refl_hom, Category.id_comp]
  rfl

/-- A word read as two words. -/
theorem chart_concat (w v : List Bool) {d : ℤ} (e : IntPowers.degree v = d)
    (h : IntPowers.degree w + d = IntPowers.degree (w ++ v)) :
    (IntPowers.wordAppend rightTwist leftTwist w v).hom ≫
        (twistPowers.chart twistChartRight twistChartLeft (w ++ v)).hom =
      (twistPowers.chart twistChartRight twistChartLeft w).hom ▷
          IntPowers.word rightTwist leftTwist v ≫
        twistPowers.pow (IntPowers.degree w) ◁ (twistPowers.chart twistChartRight twistChartLeft v
          ≪≫ eqToIso (congrArg twistPowers.pow e)).hom ≫ (twistPowers.add h).hom := by
  subst e
  rw [eqToIso_refl, Iso.trans_refl]
  exact (twistPowers.chart_append twistChartRight twistChartLeft w v h).symm

/-- A state before a twisted evaluation is a loop. -/
abbrev stateLoop {X : (unit : presentation.Free) ⟶ pairPt} {x y z : posPt ⟶ posPt}
    (i : X ≅ coevHom ≫ tensorHom x (𝟙 negPt)) (m : x ≫ y ≅ z) :
    X ≫ tensorHom y (𝟙 negPt) ≫ evHom ≅ loopHom z :=
  whiskerRightIso i _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso coevHom ((α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorComp x (𝟙 negPt) y (𝟙 negPt) ≪≫ tensorIso m (λ_ (𝟙 negPt))) evHom)

/-- The comparison of a state before a twisted evaluation with the loop is a pasting. -/
theorem isPastingIso_stateLoop {X : (unit : presentation.Free) ⟶ pairPt} {x y z : posPt ⟶ posPt}
    {i : X ≅ coevHom ≫ tensorHom x (𝟙 negPt)} (hi : IsPastingIso cusps i) {m : x ≫ y ≅ z}
    (hm : IsPastingIso cusps m) : IsPastingIso cusps (stateLoop i m) := by
  have e : IsPastingIso cusps (tensorIso m (λ_ (𝟙 negPt))) :=
    hm.tensor (isPastingIso_cohIso (.idComp (𝟙 negPt)))
  constructor <;> repeat' first
    | exact hi.hom | exact hi.inv | exact e.hom | exact e.inv | constructor

/-- The concatenation of words is a pasting. -/
theorem isPastingIso_wordAppend : ∀ w v : List Bool,
    IsPastingIso cusps (IntPowers.wordAppend rightTwist leftTwist w v)
  | [], v => isPastingIso_cohIso (.idComp (IntPowers.word rightTwist leftTwist v))
  | x :: w, v =>
    IsPastingIso.trans (j := whiskerLeftIso (IntPowers.letter rightTwist leftTwist x)
        (IntPowers.wordAppend rightTwist leftTwist w v))
      (by constructor <;> repeat' constructor)
      ((isPastingIso_wordAppend w v).whiskerLeft _)

variable (κ : evLeftHom ≅ coevHom ≫ tensorHom leftTwist (𝟙 negPt))

/-- The left adjoint is the coevaluation before the power minus one. -/
abbrev stateShift :
    universalData.evLeft ≅ coevHom ≫ universalData.circlePowers.pow (-1, 0) :=
  κ ≪≫ whiskerLeftIso coevHom
    (gridLetter twistPowers universalData.partnerPowers twistChartLeft)

/-- The loop of an endomorphism with a chart by a power is a circle. -/
abbrev circleChart {z : posPt ⟶ posPt} {q : ℤ} (k : z ≅ twistPowers.pow q) :
    loopHom z ≅ universalData.circlePowers.circle universalData.adjLeft (q + 1) :=
  whiskerLeftIso coevHom (whiskerRightIso (tensorIso k (Iso.refl (𝟙 negPt))) evHom) ≪≫
    circleComparison κ q

universe w v u in
/-- Two changes of the second factor are made one after the other. -/
theorem whiskered_split {B : Type u} [Bicategory.{w, v} B] {o P : B} {L c : o ⟶ P}
    {T H H' y y₁ y₂ : P ⟶ P} (e : P ⟶ o) (A₁ : y ⟶ y₁) (A₂ : y₁ ⟶ y₂) (C : y₂ ⟶ T ≫ H)
    (K : c ≫ T ⟶ L) (Z : H ⟶ H') :
    c ◁ ((A₁ ≫ A₂) ▷ e) ≫ (α_ _ _ _).inv ≫ (c ◁ C ≫ (α_ _ _ _).inv ≫ K ▷ H) ▷ e ≫
        (L ◁ Z) ▷ e =
      c ◁ (A₁ ▷ e) ≫ c ◁ (A₂ ▷ e) ≫ ((α_ _ _ _).inv ≫ ((c ◁ C ≫ (α_ _ _ _).inv) ≫ K ▷ H) ▷ e) ≫
        (L ◁ Z) ▷ e := by
  simp

universe w v u in
/-- The context of a merge between two loops. -/
theorem merge_context {B : Type u} [Bicategory.{w, v} B] {o P : B} {ev : P ⟶ o} {L X : o ⟶ P}
    {Y : P ⟶ o} {A A' C : o ⟶ o} (iA : X ≫ ev ≅ A) (iB : L ≫ Y ≅ A') (iC : X ≫ Y ≅ C)
    (z : ev ≫ L ⟶ 𝟙 P) :
    (whiskerLeftIso X (α_ ev L Y) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso iA _ ≪≫
        whiskerLeftIso A iB).inv ≫ X ◁ (z ▷ Y) ≫ (whiskerLeftIso X (λ_ Y) ≪≫ iC).hom =
      (iA.inv ▷ A' ≫ (X ≫ ev) ◁ iB.inv) ≫ (α_ X ev (L ≫ Y)).hom ≫
        X ◁ (α_ ev L Y).inv ≫ X ◁ z ▷ Y ≫ X ◁ (λ_ Y).hom ≫ iC.hom := by
  rw [← whisker_exchange]
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerLeftIso_hom, whiskerRightIso_inv, Category.assoc]

universe w v u in
/-- The context of a splitting between two loops. -/
theorem split_context {B : Type u} [Bicategory.{w, v} B] {o P : B} {ev : P ⟶ o} {R X : o ⟶ P}
    {Y : P ⟶ o} {A A' C : o ⟶ o} (iA : X ≫ ev ≅ A) (iB : R ≫ Y ≅ A') (iC : X ≫ Y ≅ C)
    (z : 𝟙 P ⟶ ev ≫ R) :
    (whiskerLeftIso X (λ_ Y) ≪≫ iC).inv ≫ X ◁ (z ▷ Y) ≫
        (whiskerLeftIso X (α_ ev R Y) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso iA _ ≪≫
          whiskerLeftIso A iB).hom =
      iC.inv ≫ X ◁ (λ_ Y).inv ≫ X ◁ z ▷ Y ≫ X ◁ (α_ ev R Y).hom ≫
        (α_ X ev (R ≫ Y)).inv ≫ iA.hom ▷ (R ≫ Y) ≫ A ◁ iB.hom := by
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]

/-- The chart of loops is the comparison through the powers of the pair. -/
theorem loopChartOf_gridLetter {y : posPt ⟶ posPt} {q : ℤ} (f : y ≅ twistPowers.pow q)
    (h : -1 + (q + 1) = q) :
    (universalData.circlePowers.loopChartOf universalData.adjLeft (stateShift κ)
        (gridLetter twistPowers universalData.partnerPowers f) h).hom =
      (circleChart κ f).hom := by
  refine (universalData.circlePowers.loopChartOf_eq universalData.adjLeft κ
    (gridLetter twistPowers universalData.partnerPowers twistChartLeft) _ h
    (tensorHom₂ f.hom (𝟙 (𝟙 negPt)) ≫ tensorHom₂ ((twistPowers.add h).inv ≫
      twistChartLeft.inv ▷ twistPowers.pow (q + 1)) (𝟙 (𝟙 negPt)))
    (tensorHom₂ (𝟙 (leftTwist ≫ twistPowers.pow (q + 1))) (λ_ (𝟙 negPt)).inv ≫
      (tensorComp leftTwist (𝟙 negPt) (twistPowers.pow (q + 1)) (𝟙 negPt)).inv)
    (tensorHom₂ (𝟙 (twistPowers.pow (q + 1))) universalData.partnerPowers.zero.inv)
    (gridLetter_shift twistPowers universalData.partnerPowers f twistChartLeft h
      (by simp [h]))).trans ?_
  exact whiskered_split evHom _ _ _ _ _

/-- A state and a twisted evaluation are the circle of the product. -/
theorem join_gridLetter {X : (unit : presentation.Free) ⟶ pairPt} {x y z : posPt ⟶ posPt}
    (i : X ≅ coevHom ≫ tensorHom x (𝟙 negPt)) (m : x ≫ y ≅ z) {q d s : ℤ}
    (f : x ≅ twistPowers.pow q) (g : y ≅ twistPowers.pow d) (k : z ≅ twistPowers.pow s)
    (h : q + d = s) (hd : q + 1 + d = s + 1)
    (hm : m.hom ≫ k.hom = f.hom ▷ y ≫ twistPowers.pow q ◁ g.hom ≫ (twistPowers.add h).hom) :
    (universalData.circlePowers.join universalData.adjLeft
      (universalData.circlePowers.stateOf (stateShift κ) i
        (gridLetter twistPowers universalData.partnerPowers f)
        (show -1 + (q + 1) = q by omega))
      (whiskerRightIso (gridLetter twistPowers universalData.partnerPowers g) evHom) hd).hom =
      (stateLoop i m ≪≫ circleChart κ k).hom := by
  refine (universalData.circlePowers.join_stateOf universalData.adjLeft (stateShift κ) i
    (tensorComp x (𝟙 negPt) y (𝟙 negPt) ≪≫ tensorIso m (λ_ (𝟙 negPt))) _ _
    (gridLetter twistPowers universalData.partnerPowers k) _
    (show -1 + (s + 1) = s by omega) (by simp [h]) hd
    (gridLetter_mul twistPowers universalData.partnerPowers f g k m h (by simp [h]) hm)).trans ?_
  exact (congrArg (fun t => _ ≫ _ ≫ _ ≫ t) (loopChartOf_gridLetter κ k _)).trans
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)

universe w v u in
/-- A saddle between two closings, reassociated, merges their circles. -/
theorem counit_between_chart {B : Type u} [Bicategory.{w, v} B] {o P : B} {ev : P ⟶ o}
    (S : SlidPowers ev) {L : o ⟶ P} (adj : L ⊣ ev) {X : o ⟶ P} {Y : P ⟶ o} {p q s : ℤ}
    (a : X ≅ L ≫ S.pow (p, 0)) (b : Y ≅ S.pow (q, 0) ≫ ev) (h : p + q = s)
    {A A' C : o ⟶ o} (iA : X ≫ ev ≅ A) (iB : L ≫ Y ≅ A') (iC : X ≫ Y ≅ C)
    (cA : A ≅ S.circle adj p) (cB : A' ≅ S.circle adj q) (cC : C ≅ S.circle adj s)
    (hA : (S.closeLeft adj a).hom = iA.hom ≫ cA.hom)
    (hB : (S.closeRight adj b).hom = iB.hom ≫ cB.hom)
    (hC : (S.join adj a b h).hom = iC.hom ≫ cC.hom) :
    ((iA.inv ▷ A' ≫ (X ≫ ev) ◁ iB.inv) ≫ (α_ X ev (L ≫ Y)).hom ≫ X ◁ (α_ ev L Y).inv ≫
        X ◁ adj.counit ▷ Y ≫ X ◁ (λ_ Y).hom ≫ iC.hom) ≫ cC.hom =
      (cA.hom ▷ A' ≫ S.circle adj p ◁ cB.hom) ≫ S.mul adj h := by
  calc _ = (iA.inv ▷ A' ≫ (X ≫ ev) ◁ iB.inv) ≫ (𝟙 ((X ≫ ev) ≫ (L ≫ Y)) ⊗≫
        X ◁ adj.counit ▷ Y ⊗≫ (S.join adj a b h).hom) := by rw [hC]; bicategory
    _ = (iA.inv ▷ A' ≫ (iA.hom ≫ cA.hom) ▷ A') ≫
          (S.circle adj p ◁ iB.inv ≫ S.circle adj p ◁ (iB.hom ≫ cB.hom)) ≫ S.mul adj h := by
        rw [S.counit_between_eq_mul adj a b h, hA, hB, Category.assoc (iA.inv ▷ A'),
          whisker_exchange_assoc (η := (iA.hom ≫ cA.hom)) (θ := iB.inv)]
        simp only [Category.assoc]
    _ = _ := by
        rw [← comp_whiskerRight, Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp,
          Iso.inv_hom_id_assoc, Category.assoc]

universe w v u in
/-- A saddle between two closings, reassociated, splits their circle. -/
theorem unit_between_chart {B : Type u} [Bicategory.{w, v} B] {o P : B} {ev : P ⟶ o}
    (S : SlidPowers ev) {L R : o ⟶ P} (adj : L ⊣ ev) (adj' : ev ⊣ R)
    (e : L ≫ S.pow (2, 0) ≅ R) {X : o ⟶ P} {Y : P ⟶ o} {p q s i j : ℤ}
    (a : X ≅ L ≫ S.pow (p, 0)) (b : Y ≅ S.pow (q, 0) ≫ ev) (h : p + q = s) (hi : s + i = p)
    (hij : i + j = 2) (hj : 2 + q = j)
    {A A' C : o ⟶ o} (iA : X ≫ ev ≅ A) (iB : R ≫ Y ≅ A') (iC : X ≫ Y ≅ C)
    (cA : A ≅ S.circle adj p) (cB : A' ≅ S.circle adj j) (cC : C ≅ S.circle adj s)
    (hA : (S.closeLeft adj a).hom = iA.hom ≫ cA.hom)
    (hB : (S.closeRight' adj b e hj).hom = iB.hom ≫ cB.hom)
    (hC : (S.join adj a b h).hom = iC.hom ≫ cC.hom) :
    (iC.inv ≫ X ◁ (λ_ Y).inv ≫ X ◁ adj'.unit ▷ Y ≫ X ◁ (α_ ev R Y).hom ≫
        (α_ X ev (R ≫ Y)).inv ≫ iA.hom ▷ (R ≫ Y) ≫ A ◁ iB.hom) ≫
      (cA.hom ▷ A' ≫ S.circle adj p ◁ cB.hom) =
    cC.hom ≫ (ρ_ (S.circle adj s)).inv ≫ S.circle adj s ◁ S.pair adj adj' e hij ≫
      (α_ _ _ _).inv ≫ S.mul adj hi ▷ S.circle adj j := by
  have hC' : iC.inv = cC.hom ≫ (S.join adj a b h).inv := by
    rw [Iso.eq_comp_inv, hC, Iso.inv_hom_id_assoc]
  rw [← S.unit_between_eq_splitting adj a b adj' e h hi hij hj, hC', hA, hB]
  calc _ = cC.hom ≫ ((S.join adj a b h).inv ⊗≫ X ◁ adj'.unit ▷ Y ⊗≫
        (iA.hom ▷ (R ≫ Y) ≫ (A ◁ iB.hom ≫ cA.hom ▷ A') ≫ S.circle adj p ◁ cB.hom)) := by
        dsimp [SlidPowers.join, whiskerRightIso, whiskerLeftIso, Iso.trans_hom, Iso.trans_inv]
        bicategory
    _ = _ := by
        rw [whisker_exchange]
        dsimp [SlidPowers.join, whiskerRightIso, whiskerLeftIso, Iso.trans_hom, Iso.trans_inv]
        bicategory

/-- The state of a word. -/
abbrev wordState (w : List Bool) : (unit : presentation.Free) ⟶ pairPt :=
  coevHom ≫ tensorHom (IntPowers.word rightTwist leftTwist w) (𝟙 negPt)

/-- The evaluation twisted by a word. -/
abbrev wordEv (v : List Bool) : pairPt ⟶ (unit : presentation.Free) :=
  tensorHom (IntPowers.word rightTwist leftTwist v) (𝟙 negPt) ≫ evHom

/-- The context of a saddle between two words and the letter of an adjoint, as two loops. -/
abbrev twoLoops {A : (unit : presentation.Free) ⟶ pairPt} {x : Bool}
    (i : A ≅ coevHom ≫ tensorHom (IntPowers.letter rightTwist leftTwist x) (𝟙 negPt))
    (w v : List Bool) :
    wordState w ≫ (evHom ≫ A) ≫ wordEv v ≅ wordLoop w ≫ wordLoop (x :: v) :=
  whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _) _ ≪≫
    whiskerLeftIso _ (stateLoop i (Iso.refl (_ ≫ IntPowers.word rightTwist leftTwist v)))

/-- The context of a saddle between two words, as the loop of both. -/
abbrev oneLoop (w v : List Bool) : wordState w ≫ 𝟙 pairPt ≫ wordEv v ≅ wordLoop (w ++ v) :=
  whiskerLeftIso _ (λ_ _) ≪≫
    stateLoop (Iso.refl (wordState w)) (IntPowers.wordAppend rightTwist leftTwist w v)

/-- The two loops of a saddle are a pasting away. -/
theorem isPastingIso_twoLoops {A : (unit : presentation.Free) ⟶ pairPt} {x : Bool}
    {i : A ≅ coevHom ≫ tensorHom (IntPowers.letter rightTwist leftTwist x) (𝟙 negPt)}
    (hi : IsPastingIso cusps i) (w v : List Bool) : IsPastingIso cusps (twoLoops i w v) := by
  have p : IsPastingIso cusps
      (stateLoop i (Iso.refl (_ ≫ IntPowers.word rightTwist leftTwist v))) :=
    isPastingIso_stateLoop hi (.refl _)
  constructor <;> repeat' first | exact p.hom | exact p.inv | constructor

/-- The one loop of a saddle is a pasting away. -/
theorem isPastingIso_oneLoop (w v : List Bool) : IsPastingIso cusps (oneLoop w v) := by
  have p : IsPastingIso cusps (stateLoop (Iso.refl (wordState w))
      (IntPowers.wordAppend rightTwist leftTwist w v)) :=
    isPastingIso_stateLoop (.refl _) (isPastingIso_wordAppend w v)
  constructor <;> repeat' first | exact p.hom | exact p.inv | constructor

/-- The saddle of the left adjunction between two words is the product in charts. -/
theorem merge_words_eq (w v : List Bool)
    (h : IntPowers.degree w + 1 + (IntPowers.degree (false :: v) + 1) =
      IntPowers.degree (w ++ v) + 1) :
    ((twoLoops (x := false) κ w v).inv ≫
        wordState w ◁ (leftAdjunction.counit ▷ wordEv v) ≫ (oneLoop w v).hom) ≫
      (circleChart κ (twistPowers.chart twistChartRight twistChartLeft (w ++ v))).hom =
      ((circleChart κ (twistPowers.chart twistChartRight twistChartLeft w)).hom ▷ _ ≫
        _ ◁ (circleChart κ (twistPowers.chart twistChartRight twistChartLeft (false :: v))).hom) ≫
        universalData.circlePowers.mul universalData.adjLeft h := by
  rw [show leftAdjunction.counit = universalData.adjLeft.counit from
    (eq_of_heq (universalModel_hom₂ Cell.leftCounit)).symm]
  let W := IntPowers.word rightTwist leftTwist
  let iA : wordState w ≫ evHom ≅ wordLoop w := α_ _ _ _
  let iB : evLeftHom ≫ wordEv v ≅ wordLoop (false :: v) :=
    stateLoop κ (Iso.refl (leftTwist ≫ W v))
  let iC : wordState w ≫ wordEv v ≅ wordLoop (w ++ v) :=
    stateLoop (Iso.refl (wordState w)) (IntPowers.wordAppend rightTwist leftTwist w v)
  let d := IntPowers.degree (false :: v) + 1
  have ed : IntPowers.degree v = d := by simp [d, IntPowers.degree, IntPowers.sign]
  have hs : IntPowers.degree w + d = IntPowers.degree (w ++ v) := by
    rw [IntPowers.degree_append, ed]
  have hd : IntPowers.degree w + 1 + d = IntPowers.degree (w ++ v) + 1 := by omega
  let g := twistPowers.chart twistChartRight twistChartLeft v ≪≫
    eqToIso (congrArg twistPowers.pow ed)
  have hA : (universalData.circlePowers.closeLeft universalData.adjLeft
      (universalData.circlePowers.stateOf (stateShift κ) (Iso.refl (wordState w))
        (gridLetter twistPowers universalData.partnerPowers
          (twistPowers.chart twistChartRight twistChartLeft w))
        (show -1 + (IntPowers.degree w + 1) = IntPowers.degree w by omega))).hom =
      iA.hom ≫ (circleChart κ (twistPowers.chart twistChartRight twistChartLeft w)).hom := by
    refine (universalData.circlePowers.closeLeft_stateOf _ _ _ _ _).trans ?_
    exact ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).trans
      (congrArg (_ ≫ ·) (loopChartOf_gridLetter κ _ _))
  have hB : (universalData.circlePowers.closeRight universalData.adjLeft
      (whiskerRightIso (gridLetter twistPowers universalData.partnerPowers g) evHom)).hom =
      iB.hom ≫
        (circleChart κ (twistPowers.chart twistChartRight twistChartLeft (false :: v))).hom := by
    refine Eq.trans ?_ (join_gridLetter κ κ (Iso.refl (leftTwist ≫ W v)) twistChartLeft g _
      (show -1 + d = IntPowers.degree (false :: v) by omega) (by omega)
      (chart_cons false v ed _))
    refine Eq.trans ?_ (universalData.circlePowers.join_adjoint universalData.adjLeft
      (stateShift κ) κ _ _ (Iso.refl _) (Category.id_comp _)).symm
    exact ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm
  have key := counit_between_chart universalData.circlePowers universalData.adjLeft _ _ hd
    iA iB iC _ _ _ hA hB (join_gridLetter κ (Iso.refl _) _ _ g
      (twistPowers.chart twistChartRight twistChartLeft (w ++ v)) hs hd (chart_concat w v ed hs))
  exact (congrArg (· ≫ _) (merge_context iA iB iC universalData.adjLeft.counit)).trans key

universe w v u in
/-- The inverse of an isomorphism induced by two states. -/
theorem induced_symm {B : Type u} [Bicategory.{w, v} B] {o P : B} {L R c : o ⟶ P}
    {x p q r : P ⟶ P} (a : L ≅ c ≫ p) (i : R ≅ c ≫ x) (t : x ≅ r) (add : p ≫ q ≅ r) :
    (whiskerRightIso a q ≪≫ α_ c p q ≪≫ whiskerLeftIso c add ≪≫
        (i ≪≫ whiskerLeftIso c t).symm).symm =
      i ≪≫ whiskerLeftIso c t ≪≫ whiskerLeftIso c add.symm ≪≫ (α_ c p q).symm ≪≫
        whiskerRightIso a.symm q := by
  ext
  simp

/-- In the free pair the right adjoint is the state of its twist. -/
theorem circlePowersRight_symm :
    universalData.circlePowersRight.symm =
      universalData.circlePowers.stateOf (stateShift universalData.stateTwistLeft)
        universalData.stateTwistRight
        (gridLetter twistPowers universalData.partnerPowers twistChartRight)
        (show (-1 : ℤ) + 2 = 1 from rfl) := by
  exact induced_symm _ universalData.stateTwistRight _ _

/-- The saddle of the right adjunction between two words is the splitting in charts. -/
theorem split_words_eq (w v : List Bool) {k : ℤ}
    (hk : k + (IntPowers.degree (true :: v) + 1) = 2)
    (h : IntPowers.degree (w ++ v) + 1 + k = IntPowers.degree w + 1) :
    ((oneLoop w v).inv ≫ wordState w ◁ (rightAdjunction.unit ▷ wordEv v) ≫
        (twoLoops (x := true) universalData.stateTwistRight w v).hom) ≫
      ((circleChart universalData.stateTwistLeft
          (twistPowers.chart twistChartRight twistChartLeft w)).hom ▷ _ ≫
        _ ◁ (circleChart universalData.stateTwistLeft
          (twistPowers.chart twistChartRight twistChartLeft (true :: v))).hom) =
      (circleChart universalData.stateTwistLeft
          (twistPowers.chart twistChartRight twistChartLeft (w ++ v))).hom ≫
        (ρ_ _).inv ≫ _ ◁ universalData.circlePowers.pair universalData.adjLeft
            universalData.adjRight universalData.circlePowersRight hk ≫
          (α_ _ _ _).inv ≫ universalData.circlePowers.mul universalData.adjLeft h ▷ _ := by
  rw [show rightAdjunction.unit = universalData.adjRight.unit from
    (eq_of_heq (universalModel_hom₂ Cell.rightUnit)).symm]
  let W := IntPowers.word rightTwist leftTwist
  let iA : wordState w ≫ evHom ≅ wordLoop w := α_ _ _ _
  let iB : evRightHom ≫ wordEv v ≅ wordLoop (true :: v) :=
    stateLoop universalData.stateTwistRight (Iso.refl (rightTwist ≫ W v))
  let iC : wordState w ≫ wordEv v ≅ wordLoop (w ++ v) :=
    stateLoop (Iso.refl (wordState w)) (IntPowers.wordAppend rightTwist leftTwist w v)
  let κ : evLeftHom ≅ coevHom ≫ tensorHom leftTwist (𝟙 negPt) := universalData.stateTwistLeft
  have hs : IntPowers.degree w + IntPowers.degree v = IntPowers.degree (w ++ v) :=
    (IntPowers.degree_append w v).symm
  have ht : IntPowers.degree (true :: v) = 1 + IntPowers.degree v := rfl
  have hd : IntPowers.degree w + 1 + IntPowers.degree v = IntPowers.degree (w ++ v) + 1 := by omega
  let g := twistPowers.chart twistChartRight twistChartLeft v ≪≫
    eqToIso (congrArg twistPowers.pow (rfl : IntPowers.degree v = _))
  have hA : (universalData.circlePowers.closeLeft universalData.adjLeft
      (universalData.circlePowers.stateOf (stateShift κ) (Iso.refl (wordState w))
        (gridLetter twistPowers universalData.partnerPowers
          (twistPowers.chart twistChartRight twistChartLeft w))
        (show -1 + (IntPowers.degree w + 1) = IntPowers.degree w by omega))).hom =
      iA.hom ≫ (circleChart κ (twistPowers.chart twistChartRight twistChartLeft w)).hom := by
    refine (universalData.circlePowers.closeLeft_stateOf _ _ _ _ _).trans ?_
    exact ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).trans
      (congrArg (_ ≫ ·) (loopChartOf_gridLetter κ _ _))
  have hB : (universalData.circlePowers.closeRight' universalData.adjLeft
      (whiskerRightIso (gridLetter twistPowers universalData.partnerPowers g) evHom)
      universalData.circlePowersRight
      (show 2 + IntPowers.degree v = IntPowers.degree (true :: v) + 1 by omega)).hom =
      iB.hom ≫
        (circleChart κ (twistPowers.chart twistChartRight twistChartLeft (true :: v))).hom := by
    refine Eq.trans ?_ (join_gridLetter κ universalData.stateTwistRight
      (Iso.refl (rightTwist ≫ W v)) twistChartRight g _ ht.symm (by omega)
      (chart_cons true v rfl _))
    exact congrArg (fun a => (universalData.circlePowers.join universalData.adjLeft a _ _).hom)
      circlePowersRight_symm
  have key := unit_between_chart universalData.circlePowers universalData.adjLeft
    universalData.adjRight universalData.circlePowersRight _ _ hd
    h hk _
    iA iB iC _ _ _ hA hB (join_gridLetter κ (Iso.refl _) _ _ g
      (twistPowers.chart twistChartRight twistChartLeft (w ++ v)) hs hd (chart_concat w v rfl hs))
  exact (congrArg (· ≫ _) (split_context iA iB iC universalData.adjRight.unit)).trans key

section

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

include hκ in
/-- The saddle of the left adjunction between two words is a merge in charts. -/
theorem isGeneratedCell_merge_words
    (hC : PastingsGenerated (freeFrobenius full turn) twistPowers twistChartRight twistChartLeft
      (circleComparison κ)) (w v : List Bool) :
    IsGeneratedCell (freeFrobenius full turn) twistPowers twistChartRight twistChartLeft
      (circleComparison κ) (wordState w ◁ (leftAdjunction.counit ▷ wordEv v)) := by
  have h : IntPowers.degree w + 1 + (IntPowers.degree (false :: v) + 1) =
      IntPowers.degree (w ++ v) + 1 := by
    rw [IntPowers.degree_append]; simp [IntPowers.degree, IntPowers.sign]; ring
  refine .of_chart hC [w, false :: v] [w ++ v]
    (twoLoops (x := false) κ w v ≪≫ whiskerLeftIso _ (ρ_ _).symm) (oneLoop w v ≪≫ (ρ_ _).symm)
    ((isPastingIso_twoLoops hκ w v).trans ((isPastingIso_cohIso (.compId _)).symm.whiskerLeft _))
    ((isPastingIso_oneLoop w v).trans (isPastingIso_cohIso (.compId _)).symm) ?_
  change (freeFrobenius full turn).Generated
    [IntPowers.degree w + 1, IntPowers.degree (false :: v) + 1] [IntPowers.degree (w ++ v) + 1] _
  convert FramedFrobenius.Generated.mul (F := freeFrobenius full turn) h [] using 1
  exact (congrArg (fun t => _ ≫ t ≫ _) (conj_trans _ _ _ _ _)).trans
    (merge_chart _ _ _ _ _ (merge_words_eq κ w v h))

/-- The saddle of the right adjunction between two words is a splitting in charts. -/
theorem isGeneratedCell_split_words
    (hC : PastingsGenerated (freeFrobenius full turn) twistPowers twistChartRight twistChartLeft
      (circleComparison universalData.stateTwistLeft)) (w v : List Bool) :
    IsGeneratedCell (freeFrobenius full turn) twistPowers twistChartRight twistChartLeft
      (circleComparison universalData.stateTwistLeft)
      (wordState w ◁ (rightAdjunction.unit ▷ wordEv v)) := by
  have hk : -IntPowers.degree v + (IntPowers.degree (true :: v) + 1) = 2 := by
    simp [IntPowers.degree, IntPowers.sign]; ring
  have h : IntPowers.degree (w ++ v) + 1 + -IntPowers.degree v = IntPowers.degree w + 1 := by
    rw [IntPowers.degree_append]; ring
  refine .of_chart hC [w ++ v] [w, true :: v] (oneLoop w v ≪≫ (ρ_ _).symm)
    (twoLoops (x := true) universalData.stateTwistRight w v ≪≫ whiskerLeftIso _ (ρ_ _).symm)
    ((isPastingIso_oneLoop w v).trans (isPastingIso_cohIso (.compId _)).symm)
    ((isPastingIso_twoLoops isPastingIso_stateTwistRight w v).trans
      ((isPastingIso_cohIso (.compId _)).symm.whiskerLeft _)) ?_
  change (freeFrobenius full turn).Generated [IntPowers.degree (w ++ v) + 1]
    [IntPowers.degree w + 1, IntPowers.degree (true :: v) + 1] _
  convert FramedFrobenius.Generated.split (F := freeFrobenius full turn) hk h [] using 1
  exact (congrArg (fun t => _ ≫ t ≫ _) (conj_trans _ _ _ _ _)).trans
    (split_chart _ _ _ _ _ (split_words_eq w v hk h))

/-- A separate cell with chains beside it is conjugate to the cell between its inner parts. -/
theorem isConjugate_chains {X X₀ : (unit : presentation.Free) ⟶ pairPt}
    {Y Y₀ : pairPt ⟶ (unit : presentation.Free)} {k k' : (unit : presentation.Free) ⟶ unit}
    {π : X ≅ k ≫ X₀} (hπ : IsPastingIso cusps π) {ρ : Y ≅ Y₀ ≫ k'} (hρ : IsPastingIso cusps ρ)
    {f g : pairPt ⟶ pairPt} (η : f ⟶ g) :
    IsConjugate cusps (X ◁ (η ▷ Y)) ((k ◁ (X₀ ◁ (η ▷ Y₀))) ▷ k') :=
  (IsConjugate.congr_whiskerLeft hπ _).trans
    ((((IsConjugate.congr_whiskerRight η hρ).trans
      (IsConjugate.whiskerRight_comp η Y₀ k').symm).whiskerLeft _).trans
        ((IsConjugate.whisker_assoc _ _ _).symm.trans
          ((IsConjugate.comp_whiskerLeft k X₀ _).whiskerRight k')))

include hκ in
/-- The separate saddles of the left adjunction are composites of circle operations in charts. -/
theorem isGeneratedCell_merge
    (hC : PastingsGenerated (freeFrobenius full turn) twistPowers twistChartRight twistChartLeft
      (circleComparison κ)) (X : (unit : presentation.Free) ⟶ pairPt) (Y : pairPt ⟶ unit) :
    IsGeneratedCell (freeFrobenius full turn) twistPowers twistChartRight twistChartLeft
      (circleComparison κ) (X ◁ (leftAdjunction.counit ▷ Y)) := by
  obtain ⟨ws, w, π, hπ⟩ := exists_iso_chain_coev X
  obtain ⟨v, ws', ρ, hρ⟩ := exists_iso_ev_chain Y
  exact .of_isConjugate hC exists_iso_chainHom (isConjugate_chains hπ hρ _)
    (((isGeneratedCell_merge_words hκ full turn hC w v).whiskerLeft hC exists_iso_chainHom
      _).whiskerRight hC exists_iso_chainHom _)

/-- The separate saddles of the right adjunction are composites of circle operations in charts. -/
theorem isGeneratedCell_split
    (hC : PastingsGenerated (freeFrobenius full turn) twistPowers twistChartRight twistChartLeft
      (circleComparison universalData.stateTwistLeft))
    (X : (unit : presentation.Free) ⟶ pairPt) (Y : pairPt ⟶ unit) :
    IsGeneratedCell (freeFrobenius full turn) twistPowers twistChartRight twistChartLeft
      (circleComparison universalData.stateTwistLeft) (X ◁ (rightAdjunction.unit ▷ Y)) := by
  obtain ⟨ws, w, π, hπ⟩ := exists_iso_chain_coev X
  obtain ⟨v, ws', ρ, hρ⟩ := exists_iso_ev_chain Y
  exact .of_isConjugate hC exists_iso_chainHom (isConjugate_chains hπ hρ _)
    (((isGeneratedCell_split_words full turn hC w v).whiskerLeft hC exists_iso_chainHom
      _).whiskerRight hC exists_iso_chainHom _)

end

end FreeFramed

end CobordismLow
