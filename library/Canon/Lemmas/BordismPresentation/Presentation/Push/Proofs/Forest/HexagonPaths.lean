/-
The hexagon of pants between paths of layers.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PentagonReading
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PentagonWords
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.BraidCell
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PassagePants
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.BraidSlides

/-!
# The hexagon between paths

When cells of paths of pants match the associator of data whose braiding satisfies the hexagon,
braiding a circle past the product of two and braiding it past each give the same cell of paths.

## Main results

* `Canon.SymmetricMonoidalBicategoryData.unit_counit_conjugate`: a cell between composites with
  equivalences, conjugated by their units and counits, is itself.
* `Push.isMatched_hexagonatorForward_circle`: it matches the identity of paths.
* `Push.pants_hexagon_paths`: the hexagon as an equation of cells of paths.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.SymmetricMonoidalBicategoryData

variable {B : Type u₁} [Bicategory.{w, v} B]

/-- A cell between composites with two equivalences, conjugated by their units and counits, is
itself. -/
theorem unit_counit_conjugate {s t r r' : B} (e : s ≌ t) (e' : r ≌ r') {b : t ⟶ r}
    {X : s ⟶ r'} (H : e.hom ≫ b ≫ e'.hom ≅ X) :
    𝟙 (e.hom ≫ b ≫ e'.hom) ⊗≫ e.hom ◁ b ◁ e'.unit.hom ▷ e'.hom ⊗≫
        e.hom ◁ e.counit.inv ▷ (b ≫ e'.hom ≫ e'.inv ≫ e'.hom) ⊗≫
        e.hom ◁ e.inv ◁ H.hom ▷ (e'.inv ≫ e'.hom) ⊗≫
        e.unit.inv ▷ (X ≫ e'.inv ≫ e'.hom) ⊗≫ X ◁ e'.counit.hom ⊗≫ 𝟙 X = H.hom := by
  have z := congrArg (·.hom) e'.left_triangle
  have z' := congrArg (·.inv) e.left_triangle
  simp only [leftZigzagIso_hom, leftZigzagIso_inv, leftZigzag, rightZigzag, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv] at z z'
  calc
    _ = 𝟙 _ ⊗≫ e.hom ◁ b ◁ e'.unit.hom ▷ e'.hom ⊗≫
          e.hom ◁ e.counit.inv ▷ (b ≫ e'.hom ≫ e'.inv ≫ e'.hom) ⊗≫
          ((e.hom ≫ e.inv) ◁ H.hom ≫ e.unit.inv ▷ X) ▷ (e'.inv ≫ e'.hom) ⊗≫
          X ◁ e'.counit.hom ⊗≫ 𝟙 X := by bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ b ◁ e'.unit.hom ▷ e'.hom ⊗≫
          (e.hom ◁ e.counit.inv ⊗≫ e.unit.inv ▷ e.hom) ▷ (b ≫ e'.hom ≫ e'.inv ≫ e'.hom) ⊗≫
          (H.hom ▷ (e'.inv ≫ e'.hom) ≫ X ◁ e'.counit.hom) ⊗≫ 𝟙 X := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ b ◁ (e'.unit.hom ▷ e'.hom ⊗≫ e'.hom ◁ e'.counit.hom) ⊗≫ H.hom ⊗≫ 𝟙 X := by
      rw [z', ← whisker_exchange]; bicategory
    _ = _ := by rw [z]; bicategory

end Canon.SymmetricMonoidalBicategoryData

namespace BordismPresentation.Push

open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorHom tensorHom₂ tensorObj
  braidingNat compTensorLeft compTensorRight hexagonatorForward braidingSplitForward)
open Canon.SymmetricMonoidalComputad (Word Sentence PathReading LayerReading)

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (h : D.RigidityLaw)

/-- The hexagonator `R` at three circles matches the identity of paths. -/
theorem isMatched_hexagonatorForward_circle :
    (ribbonReading D h).IsMatched (fun {_ _ _ _} m =>
        Canon.SymmetricMonoidalBicategoryData.IsIdentification (obj := letterValue.{w, v, u₁, u} D)
          (hom := fun f => layerValue D f) m)
      (f := .comp (.assoc circle circle circle)
        (.comp (.braiding circle (.tensor circle circle)) (.assoc circle circle circle)))
      (g := .comp (.tensor (.braiding circle circle) circleSentence)
        (.comp (.assoc circle circle circle) (.tensor circleSentence (.braiding circle circle))))
      (hexagonatorForward D.obj D.obj D.obj) := by
  have hI := Canon.SymmetricMonoidalBicategoryData.isLayerCongruence_isIdentification
    (obj := letterValue.{w, v, u₁, u} D) (hom := fun f => layerValue D f)
  let R := ribbonReading.{w, v, u₁, u} D h
  let A : Sentence GeneratorHom.{u} _ _ := .assoc circle circle circle
  let Ai : Sentence GeneratorHom.{u} _ _ := .assocInv circle circle circle
  let BI : Sentence GeneratorHom.{u} _ _ := .tensor (.braiding circle circle) circleSentence
  let IB : Sentence GeneratorHom.{u} _ _ := .tensor circleSentence (.braiding circle circle)
  let X := Sentence.comp BI A
  let Y := Sentence.comp IB Ai
  have m₁ := ((LayerReading.isMatched_braidingSplitForward_letter (obj := letterValue D)
    (gen := fun g => (generatorReading D h g).path)
    (genSquare := fun g => (generatorReading D h g).square) hI letter circle circle).whiskerRight
      hI A).whiskerLeft hI A
  have m₂ := (LayerReading.isMatched_compAssoc (R := R) hI (.comp Ai X) Y A).whiskerLeft hI A
  have m₃ := (LayerReading.isMatched_compAssoc (R := R) hI Ai X (.comp Y A)).whiskerLeft hI A
  have m₄ := (LayerReading.isMatched_compAssoc (R := R) hI A Ai (.comp X (.comp Y A))).symm hI
  have m₅ := ((LayerReading.isMatched_assocUnit (R := R) hI circle circle circle).symm
    hI).whiskerRight hI (.comp X (.comp Y A))
  have m₆ := LayerReading.isMatched_idComp (R := R) hI (.comp X (.comp Y A))
  have m₇ := ((LayerReading.isMatched_compAssoc (R := R) hI IB Ai A).trans hI
    (((LayerReading.isMatched_assocCounit (R := R) hI circle circle circle).whiskerLeft hI IB).trans
      hI (LayerReading.isMatched_compId (R := R) hI IB))).whiskerLeft hI X
  have m₈ := LayerReading.isMatched_compAssoc (R := R) hI BI A IB
  have m := m₁.trans hI (m₂.trans hI (m₃.trans hI (m₄.trans hI (m₅.trans hI (m₆.trans hI
    (m₇.trans hI m₈))))))
  refine (congrArg (fun z => LayerReading.IsMatched _ _ z) ?_).mp m
  refine Iso.ext ?_
  refine Eq.trans ?_ (Canon.SymmetricMonoidalBicategoryData.unit_counit_conjugate
    (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj D.obj)
    (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj D.obj)
    (hexagonatorForward D.obj D.obj D.obj))
  simp only [braidingSplitForward, Canon.SymmetricMonoidalBicategoryData.hexagonExchange,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  dsimp only [Sentence.eval, Word.eval, letterValue, letter, A, Ai, BI, IB, X, Y]
  bicategory

variable (T : ∀ L : List PUnit.{u + 1},
    pathValue D (.cons (.of (.pants (letter :: L))) (.cons (.of (.pants L)) (.nil _))) ≅
      pathValue D (.cons (.cons letter (.of (.pants L))) (.cons (.of (.pants L)) (.nil _))))
  (hT : ∀ L, (ribbonReading D h).Matches (f := mulLeft) (g := mulRight) D.assoc.hom L (T L).hom)
  (hc : BalancedPseudomonoid.HexagonLaw N.symmetric.hexagonators D.mul D.assoc D.braid)

-- Both composites of cells are normalised by one simplification each.
set_option maxHeartbeats 1000000 in
include hT hc in
/-- The hexagon as an equation between cells of paths of two pants. -/
theorem pants_hexagon_paths (L : List PUnit.{u + 1}) :
    𝟙 (pathValue D (.cons (.of (.pants (letter :: L))) (.cons (.of (.pants L)) (.nil _)))) ⊗≫
      (T L).hom ⊗≫
      Layer.eval (letterValue D) (fun f => layerValue D f) (.cons letter (.of (.pants L))) ◁
        (braidHead D L).hom ⊗≫
      (pantsPassage D L).hom ▷ pathValue D (.cons (.of (.pants L)) (.nil _)) ⊗≫
      (Layer.eval (letterValue D) (fun f => layerValue D f) (.swap letter letter (letter :: L)) ≫
          Layer.eval (letterValue D) (fun f => layerValue D f)
            (.cons letter (.swap letter letter L))) ◁
        (T L).hom ⊗≫
      𝟙 (pathValue D (.cons (.swap letter letter (letter :: L))
        (.cons (.cons letter (.swap letter letter L))
          (.cons (.cons letter (.of (.pants L))) (.cons (.of (.pants L)) (.nil _)))))) =
    𝟙 (pathValue D (.cons (.of (.pants (letter :: L))) (.cons (.of (.pants L)) (.nil _)))) ⊗≫
      (braidHead D (letter :: L)).hom ▷ pathValue D (.cons (.of (.pants L)) (.nil _)) ⊗≫
      Layer.eval (letterValue D) (fun f => layerValue D f) (.swap letter letter (letter :: L)) ◁
        (T L).hom ⊗≫
      Layer.eval (letterValue D) (fun f => layerValue D f) (.swap letter letter (letter :: L)) ◁
        (circle.liftCell (braidHead D L).hom) ▷ pathValue D (.cons (.of (.pants L)) (.nil _)) ⊗≫
      𝟙 (pathValue D (.cons (.swap letter letter (letter :: L))
        (.cons (.cons letter (.swap letter letter L))
          (.cons (.cons letter (.of (.pants L))) (.cons (.of (.pants L)) (.nil _)))))) := by
  have hI := Canon.SymmetricMonoidalBicategoryData.isLayerCongruence_isIdentification
    (obj := letterValue.{w, v, u₁, u} D) (hom := fun f => layerValue D f)
  have idm := fun {x y : Word PUnit.{u + 1}} {f g : Sentence GeneratorHom x y}
      {η : f.eval (letterValue D) (generatorValue D) ≅ g.eval (letterValue D) (generatorValue D)}
      (hη : (ribbonReading D h).IsMatched (fun {_ _ _ _} m =>
        Canon.SymmetricMonoidalBicategoryData.IsIdentification (obj := letterValue D)
          (hom := fun f => layerValue D f) m) η) (l : List PUnit.{u + 1}) (e) =>
    LayerReading.Matches.of_identification hη l e
  let R := ribbonReading.{w, v, u₁, u} D h
  let A : Sentence GeneratorHom.{u} _ _ := .assoc circle circle circle
  let B : Sentence GeneratorHom.{u} _ _ := .braiding circle circle
  let B' : Sentence GeneratorHom.{u} _ _ := .braiding circle (.tensor circle circle)
  let BI : Sentence GeneratorHom.{u} _ _ := .tensor B circleSentence
  let IB : Sentence GeneratorHom.{u} _ _ := .tensor circleSentence B
  let IP : Sentence GeneratorHom.{u} _ _ := .tensor circleSentence mulSentence
  let PI : Sentence GeneratorHom.{u} _ _ := .tensor mulSentence circleSentence
  let W : Sentence GeneratorHom.{u} _ _ := .comp IP mulSentence
  have l₂ := ((matches_braidHead h L).whiskerLeft IP).whiskerLeft A
  have l₃ := (((idm ((LayerReading.isMatched_compAssoc (R := R) hI IP B mulSentence).symm hI) L
      rfl).trans ((matches_pantsPassage h L).whiskerRight mulSentence)).trans
    (idm (LayerReading.isMatched_compAssoc (R := R) hI B' PI mulSentence) L rfl)).whiskerLeft A
  have l₄ := ((hT L).whiskerLeft B').whiskerLeft A
  have left := (((hT L).trans l₂).trans l₃).trans l₄
  have r₁ := (((matches_braidHead h (letter :: L)).tensor
      (LayerReading.Matches.refl (R := R) circleSentence L)).trans
    (idm ((LayerReading.matches_compTensorRight (R := R) B mulSentence circle).symm hI) L
      rfl)).whiskerRight mulSentence
  have r₂ := (idm (LayerReading.isMatched_compAssoc (R := R) hI BI PI mulSentence) L rfl).trans
    ((hT L).whiskerLeft BI)
  have r₃ := (((((LayerReading.Matches.refl (R := R) circleSentence
        (Word.flatten (Word.tensor circle circle) L)).tensor (matches_braidHead h L)).trans
      (idm ((LayerReading.isMatched_compTensorLeft (R := R) hI circle B mulSentence).symm hI) L
        rfl)).whiskerRight mulSentence).trans
    (idm (LayerReading.isMatched_compAssoc (R := R) hI IB IP mulSentence) L rfl)).whiskerLeft
      A |>.whiskerLeft BI
  have r₄ := (((idm ((LayerReading.isMatched_compAssoc (R := R) hI A IB W).symm hI) L
      rfl).whiskerLeft BI).trans
    (idm ((LayerReading.isMatched_compAssoc (R := R) hI BI (.comp A IB) W).symm hI) L rfl)).trans
    ((idm ((isMatched_hexagonatorForward_circle h).symm hI) L rfl).whiskerRight W)
  have r₅ := (idm (LayerReading.isMatched_compAssoc (R := R) hI A (.comp B' A) W) L rfl).trans
    ((idm (LayerReading.isMatched_compAssoc (R := R) hI B' A W) L rfl).whiskerLeft A)
  have right := (((r₁.trans r₂).trans r₃).trans r₄).trans r₅
  unfold BalancedPseudomonoid.HexagonLaw at hc
  refine Eq.trans ?_ ((left.move_eq ((congrArg
    (fun z => R.Matches z L _) ?cells).mp right)).trans ?_)
  case cells =>
    have r₁ : ∀ {a a' a'' : N.carrier} (f : a ⟶ a') (g : a' ⟶ a'') (c : N.carrier),
        compTensorRight f g c = (N.monoidal.tensorCompRight f g c).symm := fun _ _ _ => rfl
    have r₂ : ∀ {b b' b'' : N.carrier} (a : N.carrier) (g : b ⟶ b') (k : b' ⟶ b''),
        compTensorLeft a g k = (N.monoidal.tensorCompLeft a g k).symm := fun _ _ _ => rfl
    have r₃ : tensorHom₂ D.braid.hom (𝟙 (𝟙 D.obj)) =
        (N.monoidal.tensorHomIso D.braid (Iso.refl (𝟙 D.obj))).hom := rfl
    have r₄ : tensorHom₂ (𝟙 (𝟙 D.obj)) D.braid.hom =
        (N.monoidal.tensorHomIso (Iso.refl (𝟙 D.obj)) D.braid).hom := rfl
    have r₅ : (hexagonatorForward D.obj D.obj D.obj).inv =
        (N.symmetric.hexagonators.hexR D.obj D.obj D.obj).inv := rfl
    simp only [Iso.symm_hom, r₁, r₂, Iso.symm_inv]
    dsimp only [Sentence.eval, Word.eval, generatorValue, letterValue, W, A, B, B', BI, IB, IP, PI]
    erw [r₃, r₄, r₅]
    simp only [Iso.trans_hom] at hc
    calc _ = _ := by bicategory
      _ = _ := hc.symm
      _ = _ := by bicategory
  all_goals
    dsimp only [Layers.evalAppend, eqToHom_refl, LayerReading.layers, Word.liftLayers, Word.flatten,
      generatorReading, pantsReading, Layers.append, Layers.lift, Layers.eval,
      pathValue, eqToHom, Eq.mpr, W, A, B, B', BI, IB, IP, PI, R, Word.liftCell,
      Canon.SymmetricMonoidalComputad.LayerReading.ofGenerators,
      Canon.SymmetricMonoidalComputad.braidReading,
      Canon.SymmetricMonoidalComputad.letterBraidReading, PathReading.swap, PathReading.comp,
      PathReading.tensor, PathReading.id, PathReading.assoc, PathReading.assocInv,
      PathReading.splitForward, PathReading.ofIso]
    simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom,
      Iso.symm_inv, Canon.HomFunctor.tensorHom₂_id, Category.id_comp, Category.comp_id,
      Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight]
    bicategory

end BordismPresentation.Push
