import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.CircleOperations
import Canon.Lemmas.CobordismLow.SlidPowers
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationPostcomposition
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationRestriction
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.FreeEvaluation

/-!
# The values of the operations on circles of slid powers

In a presented symmetric monoidal bicategory with a model by framed bordisms, let a 1-morphism
with two adjoints go to an elbow over the oriented evaluation and carry slid powers whose members
go to bordisms over the identity. Then the values of the product, the two discs and the pairs of
circles, read along any isomorphisms of the circles with composites of bordisms over the oriented
elbows, lie over the operations of the oriented circle.

## Main definitions

* `CobordismLow.circleValue`: the value of a circle as a composite of elbows.

## Main results

* `CobordismLow.underlies_evalCell_one`, `underlies_evalCell_counit`, `underlies_evalCell_mul`,
  `underlies_evalCell_pair`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.Bord2 SymmetricMonoidalBicategoryData
open Canon.SymmetricMonoidalPresentation.Free
open scoped MonObj ComonObj

noncomputable section

namespace CobordismLow

namespace SlidPowers

variable {B : Type u} [Bicategory.{w, v} B] {o P : B} {ev : P ⟶ o} (S : SlidPowers ev)
  {L R : o ⟶ P} (adj : L ⊣ ev) (adj' : ev ⊣ R) (e : L ≫ S.pow (2, 0) ≅ R)

/-- The unit 1-morphism split into two opposite powers beside the left adjoint. -/
def splitLeft {a b : ℤ × ℤ} (h : a + b = 0) : L ≅ (L ≫ S.pow a) ≫ S.pow b :=
  (ρ_ L).symm ≪≫ whiskerLeftIso L (S.zero.symm ≪≫ (S.add h).symm) ≪≫ (α_ _ _ _).symm

/-- The addition of two powers beside the left adjoint. -/
def addLeft {a b c : ℤ × ℤ} (h : a + b = c) : (L ≫ S.pow a) ≫ S.pow b ≅ L ≫ S.pow c :=
  α_ _ _ _ ≪≫ whiskerLeftIso L (S.add h)

/-- The product with its associators written out. -/
theorem mul_eq {p q s : ℤ} (h : p + q = s) (h' : ((p, 0) : ℤ × ℤ) + (q, 0) = (s, 0)) :
    S.mul adj h = (α_ (L ≫ S.pow (p, 0)) ev (S.circle adj q)).hom ≫
      (L ≫ S.pow (p, 0)) ◁ ((α_ ev (L ≫ S.pow (q, 0)) ev).inv ≫
        ((α_ ev L (S.pow (q, 0))).inv ≫ adj.counit ▷ S.pow (q, 0) ≫
          (λ_ (S.pow (q, 0))).hom) ▷ ev) ≫
      (α_ (L ≫ S.pow (p, 0)) (S.pow (q, 0)) ev).inv ≫ (S.addLeft h').hom ▷ ev := by
  simp only [mul, act, addLeft, Iso.trans_hom, whiskerLeftIso_hom]
  bicategory

/-- A pair with its associators written out. -/
theorem pair_eq {p q : ℤ} (h : p + q = 2) (h₀ : ((p, 0) : ℤ × ℤ) + (-p, 0) = 0)
    (h₂ : ((2, 0) : ℤ × ℤ) + (-p, 0) = (q, 0)) :
    S.pair adj adj' e h = adj.unit ≫ (S.splitLeft h₀).hom ▷ ev ≫
      (α_ (L ≫ S.pow (p, 0)) (S.pow (-p, 0)) ev).hom ≫
      (L ≫ S.pow (p, 0)) ◁ ((λ_ (S.pow (-p, 0) ≫ ev)).inv ≫
        (adj'.unit ≫ ev ◁ e.inv) ▷ (S.pow (-p, 0) ≫ ev) ≫
          (α_ ev (L ≫ S.pow (2, 0)) (S.pow (-p, 0) ≫ ev)).hom ≫
            ev ◁ ((α_ (L ≫ S.pow (2, 0)) (S.pow (-p, 0)) ev).inv ≫
              (S.addLeft h₂).hom ▷ ev)) ≫
      (α_ (L ≫ S.pow (p, 0)) ev (S.circle adj q)).inv := by
  simp only [pair, saddle, splitZero, splitLeft, addLeft, Iso.trans_hom, whiskerLeftIso_hom,
    Iso.symm_hom]
  bicategory

end SlidPowers

variable {Pr : SymmetricMonoidalPresentation} [SymmetricMonoidalBicategory FramedPoints]
  (I : Pr.Model FramedPoints) {o p : Pr.Free} {ev : p ⟶ o}

variable (S : SlidPowers ev) {L R : o ⟶ p} (adj : L ⊣ ev)
  {σ : ℤ → (I.evalObj o.word ⟶ I.evalObj p.word)} {v : I.evalObj p.word ⟶ I.evalObj o.word}
  (a : ∀ n, I.evalHom (L ≫ S.pow (n, 0)) ≅ σ n) (κ : I.evalHom ev ≅ v)

/-- The value of a circle as a composite of elbows. -/
def circleValue (n : ℤ) : I.evalHom (S.circle adj n) ≅ σ n ≫ v :=
  whiskerRightIso (a n) (I.evalHom ev) ≪≫ whiskerLeftIso (σ n) κ

variable (hσ : ∀ n, FramedBordism.Underlies (σ n) (Oriented.pointCellData (1 : ℤˣ)).coev)
  (hv : FramedBordism.Underlies v (Oriented.pointCellData (1 : ℤˣ)).ev)

attribute [local instance] FramedModel.orientedCircleMonObj FramedModel.orientedCircleComonObj

include hσ hv in
/-- The value of the disc lies over the birth. -/
theorem underlies_evalCell_one :
    FramedTwoCell.Underlies (evalCell I (S.one adj) ≫ (circleValue I S adj a κ 0).hom)
      η[FramedModel.orientedCircle] := by
  let i : L ≅ L ≫ S.pow (0, 0) := (ρ_ L).symm ≪≫ whiskerLeftIso L S.zero.symm
  have h := FramedModel.underlies_circleOne (evalAdjunction I adj) hv κ (hσ 0)
    ((evalPseudofunctor I).map₂Iso i) (a 0)
  rw [show (evalAdjunction I adj).unit = evalCell I adj.unit from rfl] at h
  rw [show evalCell I (S.one adj) = evalCell I adj.unit ≫ evalCell I i.hom ▷ I.evalHom ev by
    rw [← evalCell_whiskerRight, ← evalCell_comp]; rfl]
  exact h

include hσ hv in
/-- The value of the death lies over the death. -/
theorem underlies_evalCell_counit (adj' : ev ⊣ R) (e : L ≫ S.pow (2, 0) ≅ R) :
    FramedTwoCell.Underlies
      ((circleValue I S adj a κ 2).inv ≫ evalCell I (S.counit adj adj' e))
      ε[FramedModel.orientedCircle] := by
  have h := FramedModel.underlies_circleCounit ((evalPseudofunctor I).mapAdjunction adj') hv κ
    (hσ 2) ((evalPseudofunctor I).map₂Iso e) (a 2)
  rw [show evalCell I (S.counit adj adj' e) = evalCell I e.hom ▷ I.evalHom ev ≫
      evalCell I adj'.counit by
    rw [← evalCell_whiskerRight, ← evalCell_comp]; rfl]
  rw [show ((evalPseudofunctor I).mapAdjunction adj').counit = evalCell I adj'.counit from
    (Category.id_comp _).trans (Category.comp_id _)] at h
  exact h

variable (P : ∀ n : ℤ, ∃ t' : pairPoints (1 : ℤˣ) ⟶ pairPoints (1 : ℤˣ),
  FramedBordism.Underlies (I.evalHom (S.pow (n, 0))) t' ∧
    Nonempty (t' ≅ 𝟙 (pairPoints (1 : ℤˣ))))

include hσ hv P in
/-- The value of a product lies over the product. -/
theorem underlies_evalCell_mul {m n s : ℤ} (h : m + n = s) :
    FramedTwoCell.Underlies
      (((circleValue I S adj a κ m).inv ▷ (σ n ≫ v) ≫
          I.evalHom (S.circle adj m) ◁ (circleValue I S adj a κ n).inv) ≫
        evalCell I (S.mul adj h) ≫ (circleValue I S adj a κ s).hom)
      μ[FramedModel.orientedCircle] := by
  obtain ⟨t', ht, ⟨ι⟩⟩ := P n
  have h' : ((m, 0) : ℤ × ℤ) + (n, 0) = (s, 0) := by simp [h]
  let i : L ≅ L ≫ S.pow (0, 0) := (ρ_ L).symm ≪≫ whiskerLeftIso L S.zero.symm
  have key := FramedModel.underlies_circleMul (evalAdjunction I adj) hv κ (hσ 0) (hσ m) (hσ n)
    (hσ s) ht ι ((evalPseudofunctor I).map₂Iso i ≪≫ a 0) (a m) (a n) (a s) (Iso.refl _)
    ((evalPseudofunctor I).map₂Iso (S.addLeft (L := L) h'))
  rw [show (evalAdjunction I adj).counit = evalCell I adj.counit from rfl] at key
  rw [show evalCell I (S.mul adj h) = _ from congrArg (evalCell I) (S.mul_eq adj h h')]
  simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight]
  exact key

include hσ hv P in
/-- The value of a pair lies over the coproduct of the birth. -/
theorem underlies_evalCell_pair (adj' : ev ⊣ R) (e : L ≫ S.pow (2, 0) ≅ R) {m n : ℤ}
    (h : m + n = 2) :
    FramedTwoCell.Underlies (evalCell I (S.pair adj adj' e h) ≫
        (circleValue I S adj a κ m).hom ▷ I.evalHom (S.circle adj n) ≫
          (σ m ≫ v) ◁ (circleValue I S adj a κ n).hom)
      (η[FramedModel.orientedCircle] ≫ Δ[FramedModel.orientedCircle]) := by
  obtain ⟨t', ht, ⟨ι⟩⟩ := P (-m)
  have h₀ : ((m, 0) : ℤ × ℤ) + (-m, 0) = 0 := by simp
  have h₂ : ((2, 0) : ℤ × ℤ) + (-m, 0) = (n, 0) := by simp; omega
  have key := FramedModel.underlies_circlePair (evalAdjunction I adj)
    ((evalPseudofunctor I).mapAdjunction adj') hv κ (hσ 2) (hσ m) (hσ n) ht ι (a 2) (a m) (a n)
    (Iso.refl _)
    ((evalPseudofunctor I).map₂Iso (S.splitLeft (L := L) h₀))
    ((evalPseudofunctor I).map₂Iso e)
    ((evalPseudofunctor I).map₂Iso (S.addLeft (L := L) h₂))
  rw [show (evalAdjunction I adj).unit = evalCell I adj.unit from rfl,
    show ((evalPseudofunctor I).mapAdjunction adj').unit =
    evalCell I adj'.unit from (Category.id_comp _).trans (Category.comp_id _)] at key
  rw [S.pair_eq adj adj' e h h₀ h₂]
  simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight]
  exact key

end CobordismLow
