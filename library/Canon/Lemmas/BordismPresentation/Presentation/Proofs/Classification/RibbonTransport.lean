/-
Transport of a model of a refinement of the modular presentation along an equivalence of
objects.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.ChangeValues
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.EqNorm
import Canon.Lemmas.BordismPresentation.Presentation.Classification.Compare
import Canon.Lemmas.BordismPresentation.Presentation.ModularModel
import Canon.Lemmas.BordismPresentation.Universal.Carries
import Canon.Lemmas.BordismPresentation.Universal.Proofs.Coarsening
import Canon.Lemmas.BordismPresentation.Universal.Proofs.Translation

/-!
# Transport of a modular object along an equivalence

Let `φ` be a model of a presentation `P` which refines the modular presentation and `g` an
equivalence from its object to an object `A'` with cells `m'`, `Δ'`, `e'`, `cap'`, `α'`, `l'`,
`r'`, `c'`, `θ'`, and squares of `g` at the four 1-morphisms which compare `α'`, `l'`, `r'`, `c'`,
`θ'` with those of `φ`.

* `Classification.AdjointsCompare`: the squares commute with the units and counits of the four
  adjunctions.
* `Classification.exists_transport`: a model of `P` with these cells whose evaluation is
  equivalent to that of `φ` and whose units and counits the squares compare.
-/

universe w v t u

open CategoryTheory Bicategory CategoryTheory.Prod

namespace BordismPresentation

namespace Classification

open Canon.Bridge BordismPresentation.Universal Canon.SymmetricMonoidalPresentation.Free
open scoped CategoryTheory.Prod

attribute [local instance] symMon

variable {N : SymMonBicat.{w, v, t}}

section RightUnitor

variable {P : Canon.SymmetricMonoidalPresentation.{u}} {C : Type t} [Bicategory.{w, v} C]
  [Canon.SymmetricMonoidalBicategory C] (I : P.Model C) {o : P.Obj → C}
  (φ : ∀ x, I.obj x ⟶ o x)
  (h : ∀ {x y : Canon.SymmetricMonoidalComputad.Word P.Obj},
    P.Hom x y → (x.eval o ⟶ y.eval o))
  (σ : ∀ {x y : Canon.SymmetricMonoidalComputad.Word P.Obj} (f : P.Hom x y),
    Canon.BicatSquare (I.hom f) (h f) (wordMap I φ x) (wordMap I φ y))

open Canon Canon.SymmetricMonoidalBicategoryData

/-- Between evaluations the square at an inverse right unit constraint is the mate of that of the
right unit constraint. -/
theorem evalComponents_inverseSquare_rightUnitor {I' J' : P.Model C}
    (ψ : ∀ x : P.Obj, I'.obj x ⟶ J'.obj x) (a : P.Free) :
    (evalComponents ψ).inverseSquare (WeakInverse.ofEquivalence (rightUnitor a))
        ((evalComponents ψ).rightUnitorSquare a) =
      (rightUnitorNat (wordTensor ψ a.word)).mate := by
  rw [Components.evalComponents_rightUnitorSquare]
  refine BicatSquare.solveLeft_eq_of_paste_eq _ _ ?_
  refine (BicatSquare.changeEnds_symm_of_isCompatible
    (BicatSquare.isCompatible_paste_mate _)).symm.trans ?_
  ext
  dsimp [WeakInverse.map]
  simp
  erw [Bicategory.whiskerLeft_id, Category.id_comp, id_whiskerRight, Category.id_comp]
  rfl

/-- The square at the inverse right unit constraint of a generating object is the mate of that of
the structure. -/
theorem valuesComponents_rightUnitorInv (x : P.Obj) :
    (valuesComponents I φ @h).sentenceSquare @σ
        (Canon.SymmetricMonoidalComputad.Sentence.rightUnitorInv (.of x) :
          Canon.SymmetricMonoidalComputad.Sentence P.Hom _ _) =
      (rightUnitorNat (φ x)).mate :=
  evalComponents_inverseSquare_rightUnitor (I' := coherenceModel I)
    (J' := valuesBase (P := P) @h) φ _

end RightUnitor

/-- The naturality square of the right unit constraint is the mate of that of its adjoint
inverse. -/
theorem rNat_eq_mate {x y : N.carrier} (g : x ⟶ y) :
    N.monoidal.tensorUnit.rNat g =
      (Canon.SymmetricMonoidalBicategoryData.rightUnitorNat g).mate :=
  (Bicategory.Equivalence.hom_naturality_eq_mateNatIso
    N.monoidal.tensorUnit.rightUnitor g).trans rfl

/-- The squares `sm`, `sd`, `se`, `sc` of `g` at the pants, the copants, the cup and the cap
commute with the units and counits of the four adjunctions of two modular objects. -/
structure AdjointsCompare (D D' : ModularObjectData N) (g : D.obj ⟶ D'.obj)
    (sm : N.monoidal.tensorHom g g ≫ D'.mul ≅ D.mul ≫ g)
    (sd : g ≫ D'.comul ≅ D.comul ≫ N.monoidal.tensorHom g g)
    (se : 𝟙 N.monoidal.tensorUnit.unit ≫ D'.unit ≅ D.unit ≫ g)
    (sc : g ≫ D'.counit ≅ D.counit ≫ 𝟙 N.monoidal.tensorUnit.unit) : Prop where
  /-- The squares commute with the unit `η`. -/
  eta : SquareComm (idNat (N.monoidal.tensorHom g g)) (pasteNat sm sd) D.eta D'.eta
  /-- The squares commute with the counit `ε`. -/
  epsilon : SquareComm (pasteNat sd sm) (idNat g) D.epsilon D'.epsilon
  /-- The squares commute with the dagger `η†`. -/
  etaDagger : SquareComm (pasteNat sm sd) (idNat (N.monoidal.tensorHom g g)) D.etaDagger
    D'.etaDagger
  /-- The squares commute with the dagger `ε†`. -/
  epsilonDagger : SquareComm (idNat g) (pasteNat sd sm) D.epsilonDagger D'.epsilonDagger
  /-- The squares commute with the unit `ν`. -/
  nu : SquareComm (idNat (𝟙 N.monoidal.tensorUnit.unit)) (pasteNat se sc) D.nu D'.nu
  /-- The squares commute with the counit `μ`. -/
  mu : SquareComm (pasteNat sc se) (idNat g) D.mu D'.mu
  /-- The squares commute with the dagger `ν†`. -/
  nuDagger : SquareComm (pasteNat se sc) (idNat (𝟙 N.monoidal.tensorUnit.unit)) D.nuDagger
    D'.nuDagger
  /-- The squares commute with the dagger `μ†`. -/
  muDagger : SquareComm (idNat g) (pasteNat sc se) D.muDagger D'.muDagger

/-- The translated computad of the generators with the relations `S`. -/
abbrev ribbonFree (S : ParagraphRelation.{u}) : Canon.SymmetricMonoidalPresentation.{u} :=
  (translatedComputad (refinedPresentation.{u} S)).freePresentation

/-- A paragraph in the generators, read in the computad. -/
abbrev ribbonParagraph {S : ParagraphRelation.{u}} {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f f' : BinarySentence (refinedPresentation.{u} S).gen₁ a b}
    (p : Paragraph (refinedPresentation.{u} S).gen₂ f f') :=
  toParagraph (G' := translatedComputad (refinedPresentation.{u} S)) id
    (translatedHom (refinedPresentation.{u} S))
    (translatedCell (refinedPresentation.{u} S)) p

variable (B : N.carrier) (m : N.monoidal.tensorObj B B ⟶ B)
  (Δ : B ⟶ N.monoidal.tensorObj B B) (e : N.monoidal.tensorUnit.unit ⟶ B)
  (c : B ⟶ N.monoidal.tensorUnit.unit)

/-- The values of the translated generators for given pants, copants, cup and cap. -/
def generatorValue {S : ParagraphRelation.{u}} :
    ∀ {x y : Canon.SymmetricMonoidalComputad.Word PUnit.{u + 1}},
    TranslatedHom (refinedPresentation.{u} S) x y →
      (x.eval (fun _ => B) ⟶ y.eval (fun _ => B))
  | _, _, .mk .pants => m
  | _, _, .mk .copants => Δ
  | _, _, .mk .cup => e
  | _, _, .mk .cap => c

/-- A 2-cell is determined by its pasting with an invertible square along an equivalence. -/
theorem eq_of_whiskerLeft_comp_eq {B : Type t} [Bicategory.{w, v} B] {a a' b : B} {f : a ⟶ a'}
    (hf : Nonempty (Σ f' : a' ⟶ a, Canon.WeakInverse f f')) {p q : a' ⟶ b} {r : a ⟶ b}
    {s : f ≫ q ≅ r} {x y : p ⟶ q} {z : f ≫ p ⟶ r} (hx : f ◁ x ≫ s.hom = z)
    (hy : f ◁ y ≫ s.hom = z) : x = y :=
  Canon.whiskerLeft_injective_of_iso hf.some.2.counit
    ((cancel_mono s.hom).1 (hx.trans hy.symm))

set_option maxHeartbeats 1600000 in
-- Thirteen generators are compared, each up to unfolding of the evaluation of its sentences.
/-- A model of the presentation transports along an equivalence from its object to one with the
given product, unit and cells, when squares of the equivalence commute with the cells: there is a
model with these cells whose evaluation is equivalent to that of the given model. -/
theorem exists_transport {S : ParagraphRelation.{u}} (hS : RefinesModular S)
    (φ : (refinedPresentation.{u} S).Model N)
    {R : ∀ {a b : Canon.SymmetricMonoidalComputad.Word (ribbonFree.{u} S).Obj}
      {f g : Canon.SymmetricMonoidalComputad.Sentence (ribbonFree.{u} S).Hom a b},
      (ribbonFree.{u} S).toSymmetricMonoidalComputad.Paragraph f g →
        (ribbonFree.{u} S).toSymmetricMonoidalComputad.Paragraph f g → Prop}
    (hR : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
      {f f' : BinarySentence (refinedPresentation.{u} S).gen₁ a b}
      (p q : Paragraph (refinedPresentation.{u} S).gen₂ f f'),
      (refinedPresentation.{u} S).rel p q →
        R (ribbonParagraph p) (ribbonParagraph q))
    (J : (withRelations (ribbonFree.{u} S) R).Model N.carrier)
    (hJ : Matches id (translatedHom (refinedPresentation.{u} S))
          (translatedCell (refinedPresentation.{u} S)) φ J)
    (D : ModularObjectData N) (hD : refinedData hS φ = D)
    {A' : N.carrier} (g : D.obj ⟶ A')
    (hg : Nonempty (Σ g' : A' ⟶ D.obj, Canon.WeakInverse g g'))
    (m' : N.monoidal.tensorObj A' A' ⟶ A') (Δ' : A' ⟶ N.monoidal.tensorObj A' A')
    (e' : N.monoidal.tensorUnit.unit ⟶ A') (cap' : A' ⟶ N.monoidal.tensorUnit.unit)
    (α' : N.monoidal.tensorHom m' (𝟙 A') ≫ m' ≅
      N.monoidal.assocApp A' A' A' ≫ N.monoidal.tensorHom (𝟙 A') m' ≫ m')
    (l' : N.monoidal.tensorHom e' (𝟙 A') ≫ m' ≅ N.monoidal.tensorUnit.lApp A')
    (r' : N.monoidal.tensorHom (𝟙 A') e' ≫ m' ≅ N.monoidal.tensorUnit.rApp A')
    (c' : m' ≅ N.symmetric.braiding.bApp A' A' ≫ m') (θ' : 𝟙 A' ≅ 𝟙 A')
    (sm : N.monoidal.tensorHom g g ≫ m' ≅ D.mul ≫ g)
    (sd : g ≫ Δ' ≅ D.comul ≫ N.monoidal.tensorHom g g)
    (se : 𝟙 N.monoidal.tensorUnit.unit ≫ e' ≅ D.unit ≫ g)
    (sc : g ≫ cap' ≅ D.counit ≫ 𝟙 N.monoidal.tensorUnit.unit)
    (hC : CellsCompare N g sm se D.assoc D.leftUnit D.rightUnit D.braid D.twist α' l' r' c' θ') :
    ∃ (φ' : (refinedPresentation.{u} S).Model N)
      (J' : (withRelations (ribbonFree.{u} S) R).Model N.carrier),
      Matches id (translatedHom (refinedPresentation.{u} S))
          (translatedCell (refinedPresentation.{u} S)) φ' J' ∧
      Canon.AreEquivalentObjects (evalHomomorphism J) (evalHomomorphism J') ∧
      ∃ η ε η' ε' ν μ ν' μ',
        refinedData hS φ' =
            ⟨A', m', Δ', e', cap', α', l', r', c', θ', η, ε, η', ε', ν, μ, ν', μ'⟩ ∧
          AdjointsCompare D ⟨A', m', Δ', e', cap', α', l', r', c', θ', η, ε, η', ε', ν, μ, ν', μ'⟩
            g sm sd se sc := by
  subst hD
  obtain ⟨⟨o, jh, jk⟩, jrel⟩ := J
  obtain rfl : o = fun _ => φ.obj PUnit.unit := funext fun x => (hJ.obj x).symm
  obtain rfl : @jh = @generatorValue N (φ.obj PUnit.unit) (φ.hom .pants) (φ.hom .copants)
      (φ.hom .cup) (φ.hom .cap) S := by
    funext x y f
    cases f with
    | mk f => cases f <;> exact (eq_of_heq (hJ.hom _)).symm
  obtain ⟨gi, wi⟩ := hg.some
  let I : (withRelations (ribbonFree.{u} S) R).Model N.carrier := ⟨⟨_, _, @jk⟩, @jrel⟩
  let gw : ∀ _ : PUnit.{u + 1}, φ.obj PUnit.unit ⟶ A' := fun _ => g
  let σ : ∀ {x y : Canon.SymmetricMonoidalComputad.Word PUnit.{u + 1}}
      (f : TranslatedHom (refinedPresentation.{u} S) x y),
      Canon.BicatSquare (I.hom f) (generatorValue A' m' Δ' e' cap' f)
        (wordMap I gw x) (wordMap I gw y) := fun {x y} f => match x, y, f with
    | _, _, .mk .pants => sm
    | _, _, .mk .copants => sd
    | _, _, .mk .cup => se
    | _, _, .mk .cap => sc
  obtain ⟨k, hk, he, hsq⟩ := exists_changeValues I gw (@generatorValue N A' m' Δ' e' cap' S) @σ
    fun _ => ⟨⟨gi, wi⟩⟩
  let J' : (withRelations (ribbonFree.{u} S) R).Model N.carrier :=
    ⟨⟨_, _, @k⟩, @hk⟩
  obtain ⟨φ', hM⟩ := exists_matches (Q := (refinedPresentation.{u} S)) id
    (translatedHom (refinedPresentation.{u} S))
    (translatedCell (refinedPresentation.{u} S)) J' fun p q h => hk (hR p q h)
  refine ⟨φ', J', hM, he, ?_⟩
  obtain ⟨o', t', k', rel'⟩ := φ'
  obtain rfl : o' = fun _ => A' := funext hM.obj
  obtain rfl : @t' = fun {a b} (f : RibbonGen₁.{u} a b) => match f with
      | .pants => m' | .copants => Δ' | .cup => e' | .cap => cap' := by
    funext a b f
    cases f <;> exact eq_of_heq (hM.hom _)
  have hW := fun w => nonempty_weakInverse_wordMap I gw (fun _ => ⟨⟨gi, wi⟩⟩) w
  have eα : k' RibbonGen₂.alpha = α'.hom := by
    have hk' : k' RibbonGen₂.alpha =
        k (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .alpha) := by
      exact eq_of_heq ((heq_normCell (.comp ⟨rfl, rfl⟩ (.tensor ⟨rfl, rfl⟩ ⟨rfl, rfl⟩))
        (.comp (.comp ⟨rfl, rfl⟩ (.tensor ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)) ⟨rfl, rfl⟩) _).trans
        (hM.hom₂ RibbonGen₂.alpha))
    have hj : φ.hom₂ RibbonGen₂.alpha =
        jk (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .alpha) := by
      exact eq_of_heq ((heq_normCell (.comp ⟨rfl, rfl⟩ (.tensor ⟨rfl, rfl⟩ ⟨rfl, rfl⟩))
        (.comp (.comp ⟨rfl, rfl⟩ (.tensor ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)) ⟨rfl, rfl⟩) _).trans
        (hJ.hom₂ RibbonGen₂.alpha))
    have ha := hsq (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .alpha)
    dsimp only [toSentence, toSym, toWord, RibbonGen₁.A] at ha
    erw [valuesComponents_comp, valuesComponents_comp, valuesComponents_tensor,
      valuesComponents_comp, valuesComponents_tensor, valuesComponents_id,
      valuesComponents_assoc] at ha
    replace ha := ha.trans (congrArg (fun t => _ ≫ t ▷ _) hj.symm)
    exact hk'.trans (eq_of_whiskerLeft_comp_eq (hW _) ha hC.assoc)
  have el : k' RibbonGen₂.lam = l'.hom := by
    have hk' : k' RibbonGen₂.lam =
        k (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .lam) := by
      exact eq_of_heq ((heq_normCell (.comp ⟨rfl, rfl⟩ (.tensor ⟨rfl, rfl⟩ ⟨rfl, rfl⟩))
        ⟨rfl, rfl⟩ _).trans
        (hM.hom₂ RibbonGen₂.lam))
    have hj : φ.hom₂ RibbonGen₂.lam =
        jk (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .lam) := by
      exact eq_of_heq ((heq_normCell (.comp ⟨rfl, rfl⟩ (.tensor ⟨rfl, rfl⟩ ⟨rfl, rfl⟩))
        ⟨rfl, rfl⟩ _).trans
        (hJ.hom₂ RibbonGen₂.lam))
    have ha := hsq (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .lam)
    dsimp only [toSentence, toSym, toWord, RibbonGen₁.A] at ha
    erw [valuesComponents_leftUnitor, valuesComponents_comp, valuesComponents_tensor,
      valuesComponents_id] at ha
    replace ha := ha.trans (congrArg (fun t => _ ≫ t ▷ _) hj.symm)
    exact hk'.trans (eq_of_whiskerLeft_comp_eq (hW _) ha hC.leftUnit)
  have ec : k' RibbonGen₂.beta = c'.hom := by
    have hk' : k' RibbonGen₂.beta =
        k (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .beta) := by
      exact eq_of_heq ((heq_normCell ⟨rfl, rfl⟩ (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) _).trans
        (hM.hom₂ RibbonGen₂.beta))
    have hj : φ.hom₂ RibbonGen₂.beta =
        jk (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .beta) := by
      exact eq_of_heq ((heq_normCell ⟨rfl, rfl⟩ (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) _).trans
        (hJ.hom₂ RibbonGen₂.beta))
    have ha := hsq (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .beta)
    dsimp only [toSentence, toSym, toWord, RibbonGen₁.A] at ha
    erw [valuesComponents_comp, valuesComponents_braiding] at ha
    replace ha := ha.trans (congrArg (fun t => _ ≫ t ▷ _) hj.symm)
    exact hk'.trans (eq_of_whiskerLeft_comp_eq (hW _) ha hC.braid)
  have eθ : k' RibbonGen₂.theta = θ'.hom := by
    have hk' : k' RibbonGen₂.theta =
        k (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .theta) := by
      exact eq_of_heq ((heq_normCell ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ _).trans
        (hM.hom₂ RibbonGen₂.theta))
    have hj : φ.hom₂ RibbonGen₂.theta =
        jk (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .theta) := by
      exact eq_of_heq ((heq_normCell ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ _).trans
        (hJ.hom₂ RibbonGen₂.theta))
    have ha := hsq (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .theta)
    dsimp only [toSentence, toSym, toWord, RibbonGen₁.A] at ha
    erw [valuesComponents_id] at ha
    replace ha := ha.trans (congrArg (fun t => _ ≫ t ▷ _) hj.symm)
    exact hk'.trans (eq_of_whiskerLeft_comp_eq (hW _) ha hC.twist)
  have er : k' RibbonGen₂.rho = r'.hom := by
    have hk' : k' RibbonGen₂.rho =
        k (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .rho) := by
      exact eq_of_heq ((heq_normCell (.comp ⟨rfl, rfl⟩ (.tensor ⟨rfl, rfl⟩ ⟨rfl, rfl⟩))
        ⟨rfl, rfl⟩ _).trans
        (hM.hom₂ RibbonGen₂.rho))
    have hj : φ.hom₂ RibbonGen₂.rho =
        jk (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .rho) := by
      exact eq_of_heq ((heq_normCell (.comp ⟨rfl, rfl⟩ (.tensor ⟨rfl, rfl⟩ ⟨rfl, rfl⟩))
        ⟨rfl, rfl⟩ _).trans
        (hJ.hom₂ RibbonGen₂.rho))
    have ha := hsq (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .rho)
    dsimp only [toSentence, toSym, toSymInv, toWord, RibbonGen₁.A] at ha
    erw [valuesComponents_rightUnitorInv, ← rNat_eq_mate, valuesComponents_comp,
      valuesComponents_tensor, valuesComponents_id] at ha
    replace ha := ha.trans (congrArg (fun t => _ ≫ t ▷ _) hj.symm)
    exact hk'.trans (eq_of_whiskerLeft_comp_eq (hW _) ha hC.rightUnit)
  obtain rfl : α' = (refinedData hS ⟨fun _ => A', _, @k', rel'⟩).assoc := Iso.ext eα.symm
  obtain rfl : l' = (refinedData hS ⟨fun _ => A', _, @k', rel'⟩).leftUnit := Iso.ext el.symm
  obtain rfl : c' = (refinedData hS ⟨fun _ => A', _, @k', rel'⟩).braid := Iso.ext ec.symm
  obtain rfl : θ' = (refinedData hS ⟨fun _ => A', _, @k', rel'⟩).twist := Iso.ext eθ.symm
  obtain rfl : r' = (refinedData hS ⟨fun _ => A', _, @k', rel'⟩).rightUnit := Iso.ext er.symm
  refine ⟨_, _, _, _, _, _, _, _, rfl, ?_⟩
  constructor
  · have ha := hsq (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .eta)
    have hk' := (heq_normCell ⟨rfl, rfl⟩ (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) _).trans
      (hM.hom₂ RibbonGen₂.eta)
    have hj := (heq_normCell ⟨rfl, rfl⟩ (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) _).trans
      (hJ.hom₂ RibbonGen₂.eta)
    dsimp only [toSentence, toSym, toWord, RibbonGen₁.A] at ha
    erw [valuesComponents_id, valuesComponents_comp] at ha
    exact (congrArg (fun t => _ ◁ t ≫ _) (eq_of_heq hk')).trans
      (ha.trans (congrArg (fun t => _ ≫ t ▷ _) (eq_of_heq hj).symm))
  · have ha := hsq (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .epsilon)
    have hk' := (heq_normCell (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ _).trans
      (hM.hom₂ RibbonGen₂.epsilon)
    have hj := (heq_normCell (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ _).trans
      (hJ.hom₂ RibbonGen₂.epsilon)
    dsimp only [toSentence, toSym, toWord, RibbonGen₁.A] at ha
    erw [valuesComponents_id, valuesComponents_comp] at ha
    exact (congrArg (fun t => _ ◁ t ≫ _) (eq_of_heq hk')).trans
      (ha.trans (congrArg (fun t => _ ≫ t ▷ _) (eq_of_heq hj).symm))
  · have ha := hsq (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .etaDagger)
    have hk' := (heq_normCell (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ _).trans
      (hM.hom₂ RibbonGen₂.etaDagger)
    have hj := (heq_normCell (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ _).trans
      (hJ.hom₂ RibbonGen₂.etaDagger)
    dsimp only [toSentence, toSym, toWord, RibbonGen₁.A] at ha
    erw [valuesComponents_id, valuesComponents_comp] at ha
    exact (congrArg (fun t => _ ◁ t ≫ _) (eq_of_heq hk')).trans
      (ha.trans (congrArg (fun t => _ ≫ t ▷ _) (eq_of_heq hj).symm))
  · have ha := hsq (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .epsilonDagger)
    have hk' := (heq_normCell ⟨rfl, rfl⟩ (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) _).trans
      (hM.hom₂ RibbonGen₂.epsilonDagger)
    have hj := (heq_normCell ⟨rfl, rfl⟩ (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) _).trans
      (hJ.hom₂ RibbonGen₂.epsilonDagger)
    dsimp only [toSentence, toSym, toWord, RibbonGen₁.A] at ha
    erw [valuesComponents_id, valuesComponents_comp] at ha
    exact (congrArg (fun t => _ ◁ t ≫ _) (eq_of_heq hk')).trans
      (ha.trans (congrArg (fun t => _ ≫ t ▷ _) (eq_of_heq hj).symm))
  · have ha := hsq (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .nu)
    have hk' := (heq_normCell ⟨rfl, rfl⟩ (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) _).trans
      (hM.hom₂ RibbonGen₂.nu)
    have hj := (heq_normCell ⟨rfl, rfl⟩ (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) _).trans
      (hJ.hom₂ RibbonGen₂.nu)
    dsimp only [toSentence, toSym, toWord, RibbonGen₁.A] at ha
    erw [valuesComponents_id, valuesComponents_comp] at ha
    exact (congrArg (fun t => _ ◁ t ≫ _) (eq_of_heq hk')).trans
      (ha.trans (congrArg (fun t => _ ≫ t ▷ _) (eq_of_heq hj).symm))
  · have ha := hsq (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .mu)
    have hk' := (heq_normCell (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ _).trans
      (hM.hom₂ RibbonGen₂.mu)
    have hj := (heq_normCell (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ _).trans
      (hJ.hom₂ RibbonGen₂.mu)
    dsimp only [toSentence, toSym, toWord, RibbonGen₁.A] at ha
    erw [valuesComponents_id, valuesComponents_comp] at ha
    exact (congrArg (fun t => _ ◁ t ≫ _) (eq_of_heq hk')).trans
      (ha.trans (congrArg (fun t => _ ≫ t ▷ _) (eq_of_heq hj).symm))
  · have ha := hsq (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .nuDagger)
    have hk' := (heq_normCell (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ _).trans
      (hM.hom₂ RibbonGen₂.nuDagger)
    have hj := (heq_normCell (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ _).trans
      (hJ.hom₂ RibbonGen₂.nuDagger)
    dsimp only [toSentence, toSym, toWord, RibbonGen₁.A] at ha
    erw [valuesComponents_id, valuesComponents_comp] at ha
    exact (congrArg (fun t => _ ◁ t ≫ _) (eq_of_heq hk')).trans
      (ha.trans (congrArg (fun t => _ ≫ t ▷ _) (eq_of_heq hj).symm))
  · have ha := hsq (TranslatedHom₂.mk (Q := (refinedPresentation.{u} S)) .muDagger)
    have hk' := (heq_normCell ⟨rfl, rfl⟩ (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) _).trans
      (hM.hom₂ RibbonGen₂.muDagger)
    have hj := (heq_normCell ⟨rfl, rfl⟩ (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) _).trans
      (hJ.hom₂ RibbonGen₂.muDagger)
    dsimp only [toSentence, toSym, toWord, RibbonGen₁.A] at ha
    erw [valuesComponents_id, valuesComponents_comp] at ha
    exact (congrArg (fun t => _ ◁ t ≫ _) (eq_of_heq hk')).trans
      (ha.trans (congrArg (fun t => _ ≫ t ▷ _) (eq_of_heq hj).symm))

end Classification

end BordismPresentation
