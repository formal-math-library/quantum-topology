/-
The lantern on three letters of one colour at the head of a row.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Segments
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.TripleLast
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.TripleSkip
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.TubeLantern
import Canon.Bridge.Proofs.SymmetricMonoidal.Structure
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Exchange
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Natural
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The lantern of three letters

The lantern of the product of three inputs, read on the first three letters of a row, says that
the twist of the first pair, of the skipped pair and of the last pair compose to the twists of
the three letters and of all three.  So both twists of a pair skipping its middle neighbour lie
among the twists of the segments of three letters.

## Main definitions

* `Push.IsMergeAssociative`, `Push.IsExchangeAbsorbed`: the laws of the two moves used.

## Main results

* `Push.letters_lantern`: the lantern.
* `Push.skip_first_mem`, `Push.skip_last_mem`: the skipped pairs.
-/

universe w v u₁

open CategoryTheory Bicategory CategoryTheory.Prod
open Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

section Moves

variable {M : Type u₁} [Bicategory.{w, v} M] [Canon.SymmetricMonoidalBicategory M] {a X Y Y' : M}
  {p : tensorObj a X ⟶ X} {f : Y ⟶ X} {f' : Y' ⟶ X}

/-- An automorphism of a lifted 1-cell is carried behind the letter. -/
theorem Move.mapHom_lift (μ : Move f f') (x : Aut μ.map) :
    (μ.lift (p := p)).mapHom (factorHom a μ.map x) = behindLetter p f' (μ.mapHom x) := by
  refine Iso.ext ?_
  have n := Canon.HomFunctor.compTensorLeft_natural_left a x.hom f
  change (μ.lift (p := p)).iso.inv ≫ tensorHom₂ (𝟙 (𝟙 a)) x.hom ▷ cons p f ≫
      (μ.lift (p := p)).iso.hom = tensorHom₂ (𝟙 (𝟙 a)) (μ.iso.inv ≫ x.hom ▷ f ≫ μ.iso.hom) ▷ p
  rw [Iso.inv_comp_eq]
  simp only [Move.lift]
  generalize compTensorLeft a μ.map f = C at n ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight]
  congr 2
  rw [reassoc_of% n, Category.assoc]
  congr 1
  erw [← Canon.HomFunctor.tensorHom₂_comp, ← Canon.HomFunctor.tensorHom₂_comp]
  simp

omit [Canon.SymmetricMonoidalBicategory M] in
/-- A loop before the 1-cell of a move is that loop before its target. -/
theorem Move.mapHom_inLoop (μ : Move f f') (x : Aut μ.map) (y : Aut f') (l : 𝟙 Y' ⟶ 𝟙 Y')
    (hx : x.hom = inLoop l μ.map) (hy : y.hom = inLoop l f') : μ.mapHom x = y :=
  Iso.ext (by
    rw [Move.mapHom_hom, hx, hy, ← inLoop_comp₁, inLoop_natural, Iso.inv_hom_id_assoc])

omit [Canon.SymmetricMonoidalBicategory M] in
/-- A move whose 1-cell has a left inverse carries automorphisms injectively. -/
theorem Move.pull_injective (μ : Move f f') {g : Y ⟶ Y'} (k : g ≫ μ.map ≅ 𝟙 Y) :
    Function.Injective μ.pull := fun x y e => by
  refine Iso.ext (Canon.whiskerLeft_injective_of_iso k ?_)
  have h := congrArg Iso.hom e
  rwa [Move.pull_hom, Move.pull_hom, cancel_epi, cancel_mono] at h

end Moves

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {X Y : N.carrier}
  {p : tensorObj D.obj X ⟶ X} (μ₀ : Forest.Carries (Forest.pantsHead D.mul X) p p)
  (σ₀ : Forest.Carries (Forest.shift p) p p) (f : Y ⟶ X)

/-- An automorphism of the inputs, behind a letter. -/
theorem behindLetter_inLoop {g : Y ⟶ X} (y : Aut g) {l : 𝟙 Y ⟶ 𝟙 Y} (hy : y.hom = inLoop l g) :
    (behindLetter p g y).hom = inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) l)
      (cons p g) := by
  rw [behindLetter_hom, hy, inLoop_comp₁]
  exact congrArg (fun t => t ▷ p)
    (tensorMap₂_inLoop_right N.monoidal.toTensorAssociator (Z := D.obj) l g)

/-- Loops at the three inputs are loops at the first three letters. -/
theorem tripleHom_inputAut (x y z : Aut (𝟙 D.obj)) :
    (tripleHom D.mul μ₀ f (inputAut D x y z)).hom =
      inLoop (pairLoop N.monoidal.toTensorAssociator x.hom
        (pairLoop N.monoidal.toTensorAssociator y.hom
          (pairLoop N.monoidal.toTensorAssociator z.hom (𝟙 (𝟙 Y)))))
        (cons p (cons p (cons p f))) := by
  let S := N.monoidal.toTensorAssociator
  let l := pairLoop S x.hom (pairLoop S y.hom (pairLoop S z.hom (𝟙 (𝟙 Y))))
  let J := (Move.merge f μ₀).comp (Move.merge (cons p f) μ₀)
  let A₁ := S.assocInvApp D.obj D.obj (S.tensorObj D.obj Y)
  let A₃ := S.assocInvApp (S.tensorObj D.obj D.obj) D.obj Y
  let P₃ := S.tensorHom (product₃ D) (𝟙 Y)
  let L := pairLoop S (pairLoop S (pairLoop S x.hom y.hom) z.hom) (𝟙 (𝟙 Y))
  have hb : tensorMap₂ S.tensor (inputAut D x y z).hom (𝟙 (𝟙 Y)) = inLoop L P₃ :=
    tensorMap₂_inLoop_left S (Z := Y) (pairLoop S (pairLoop S x.hom y.hom) z.hom) (product₃ D)
  have hsp : (A₁ ≫ A₃) ◁ inLoop L P₃ = inLoop l ((A₁ ≫ A₃) ≫ P₃) := by
    have h₁ : outLoop A₃ L = inLoop (pairLoop S (pairLoop S x.hom y.hom)
        (pairLoop S z.hom (𝟙 (𝟙 Y)))) A₃ := (inLoop_assocInvApp S _ _ _).symm
    have h₂ : inLoop l A₁ = outLoop A₁ (pairLoop S (pairLoop S x.hom y.hom)
        (pairLoop S z.hom (𝟙 (𝟙 Y)))) := inLoop_assocInvApp S _ _ _
    rw [← outLoop_whiskerRight, outLoop_comp₂, h₁, ← outLoop_whiskerRight, ← h₂,
      inLoop_comp₁ l (A₁ ≫ A₃), inLoop_comp₁ l A₁]
  have hT : (tripleIso D.mul Y).hom ≫ (A₁ ≫ A₃) ◁ tensorMap₂ S.tensor (inputAut D x y z).hom
      (𝟙 (𝟙 Y)) ≫ (tripleIso D.mul Y).inv = inLoop l J.map := by
    rw [hb, hsp]
    show (tripleIso D.mul Y).hom ≫ inLoop l _ ≫ (tripleIso D.mul Y).inv = _
    rw [inLoop_natural, Iso.hom_inv_id_assoc]
    rfl
  change J.iso.inv ≫ ((tripleIso D.mul Y).hom ≫ (A₁ ≫ A₃) ◁ tensorMap₂ S.tensor
    (inputAut D x y z).hom (𝟙 (𝟙 Y)) ≫ (tripleIso D.mul Y).inv : J.map ⟶ J.map) ▷ cons p f ≫
      J.iso.hom = _
  refine (congrArg (fun t : J.map ⟶ J.map => J.iso.inv ≫ t ▷ cons p f ≫ J.iso.hom) hT).trans ?_
  rw [← inLoop_comp₁, inLoop_natural, Iso.inv_hom_id_assoc]

/-- The twist of the first input is that of the first letter. -/
theorem tripleHom_input₁ (x : Aut (𝟙 D.obj)) :
    tripleHom D.mul μ₀ f (inputAut D x 1 1) = letterLoop p _ x :=
  Iso.ext (by
    rw [tripleHom_inputAut, letterLoop_hom]
    exact congrArg (fun t => inLoop (pairLoop _ x.hom t) _)
      ((congrArg (pairLoop _ (𝟙 _)) (pairLoop_id _)).trans (pairLoop_id _)))

/-- The twist of the second input is that of the second letter. -/
theorem tripleHom_input₂ (x : Aut (𝟙 D.obj)) :
    tripleHom D.mul μ₀ f (inputAut D 1 x 1) = behindLetter p _ (letterLoop p _ x) :=
  Iso.ext (by
    rw [tripleHom_inputAut, behindLetter_inLoop D _ (letterLoop_hom p _ x)]
    exact congrArg (fun t => inLoop (pairLoop _ (𝟙 _) (pairLoop _ x.hom t)) _) (pairLoop_id _))

/-- The twist of the third input is that of the third letter. -/
theorem tripleHom_input₃ (x : Aut (𝟙 D.obj)) :
    tripleHom D.mul μ₀ f (inputAut D 1 1 x) =
      behindLetter p _ (behindLetter p _ (letterLoop p f x)) :=
  Iso.ext (by
    rw [tripleHom_inputAut, behindLetter_inLoop D _
      (behindLetter_inLoop D _ (letterLoop_hom p f x))]
    rfl)

/-- The twist of the output is that of all three letters. -/
theorem tripleHom_output (x : Aut (𝟙 D.obj)) :
    tripleHom D.mul μ₀ f (targetHom (product₃ D) x) =
      (Move.merge (cons p f) μ₀).pull ((Move.merge f μ₀).pull (letterLoop p f x)) := by
  rw [← Move.pull_comp]
  refine Move.mapHom_outLoop _ _ _ (headLoop x.hom Y) ?_ (letterLoop_hom p f x)
  let A := (associator D.obj D.obj (tensorObj D.obj Y)).inv ≫
    (associator (tensorObj D.obj D.obj) D.obj Y).inv
  have hx : tensorHom₂ (targetHom (product₃ D) x).hom (𝟙 (𝟙 Y)) =
      outLoop (tensorHom (tensorHom D.mul (𝟙 D.obj) ≫ D.mul) (𝟙 Y)) (headLoop x.hom Y) :=
    tensorHom₂_outLoop (product₃ D) x.hom Y
  change (tripleIso D.mul Y).hom ≫ A ◁ tensorHom₂ (targetHom (product₃ D) x).hom (𝟙 (𝟙 Y)) ≫
    (tripleIso D.mul Y).inv = _
  rw [hx, ← outLoop_comp₂, outLoop_natural, Iso.hom_inv_id_assoc]
  rfl

/-- The merges at three letters are associative by the associativity of the pants. -/
def IsMergeAssociative : Prop :=
  ((Move.merge f μ₀).comp (Move.merge f μ₀).lift).iso =
    whiskerRightIso (Forest.pantsAssoc D.assoc Y) (cons p f) ≪≫
      ((Move.merge f μ₀).comp (Move.merge (cons p f) μ₀)).iso

/-- The merge absorbs the exchange of two letters by the braiding. -/
def IsExchangeAbsorbed : Prop :=
  ((Move.merge f μ₀).comp (Move.exchange f σ₀)).iso =
    whiskerRightIso (Forest.pantsBraid D.mul D.braid Y).symm (cons p f) ≪≫
      (Move.merge f μ₀).iso

variable {D μ₀ σ₀ f}

/-- The twist of the last pair of inputs is that of the last two letters. -/
theorem tripleHom_lastAut (ha : IsMergeAssociative D μ₀ f) :
    tripleHom D.mul μ₀ f (lastAut D) =
      behindLetter p _ ((Move.merge f μ₀).pull (letterLoop p f D.twist)) := by
  let μ := Move.merge f μ₀
  let y := pantsHom D.mul Y (targetHom D.mul D.twist)
  refine Eq.trans ?_ ((((Move.mapHom_agrees (μ := μ.comp μ.lift)
    (ν := μ.comp (Move.merge (cons p f) μ₀)) (Forest.pantsAssoc D.assoc Y) ha
    (afterHom (μ.lift (p := p)).map μ.map (factorHom D.obj μ.map y))).symm.trans
      (Move.mapHom_comp_first μ μ.lift (factorHom D.obj μ.map y))).trans
        (Move.mapHom_lift μ y)).trans (congrArg (behindLetter p _)
          (pantsHom_outLoop μ₀ f D.twist (targetHom D.mul D.twist) rfl)))
  exact congrArg ((Move.merge f μ₀).comp (Move.merge (cons p f) μ₀)).mapHom
    (Iso.ext (tripleIso_last D.assoc Y (targetHom D.mul D.twist)))

/-- The twist of the skipped pair of inputs is that of the last two letters, exchanged. -/
theorem tripleHom_skipAut (ha : IsMergeAssociative D μ₀ f)
    (hb : IsExchangeAbsorbed D μ₀ σ₀ (cons p f)) :
    tripleHom D.mul μ₀ f (skipAut D) = (Move.exchange (cons p f) σ₀).pull
      (behindLetter p _ ((Move.merge f μ₀).pull (letterLoop p f D.twist))) := by
  rw [← tripleHom_lastAut ha]
  exact (pull_exchange_tripleHom D.braid μ₀ σ₀ f hb (lastAut D)).symm

/-- The twist of the first pair of inputs is that of the first two letters. -/
theorem tripleHom_firstAut :
    tripleHom D.mul μ₀ f (firstAut D) =
      (Move.merge (cons p f) μ₀).pull (letterLoop p _ D.twist) :=
  (tripleHom_leftInner μ₀ f (targetHom D.mul D.twist)).trans
    (pantsHom_outLoop μ₀ (cons p f) D.twist _ rfl)

variable (h : D.IsRibbon)
  (h' : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)

include h h' in
/-- **The lantern of three letters.** -/
theorem letters_lantern (ha : IsMergeAssociative D μ₀ f)
    (hb : IsExchangeAbsorbed D μ₀ σ₀ (cons p f)) :
    (Move.merge (cons p f) μ₀).pull (letterLoop p _ D.twist) *
        (Move.exchange (cons p f) σ₀).pull
          (behindLetter p _ ((Move.merge f μ₀).pull (letterLoop p f D.twist))) *
        behindLetter p _ ((Move.merge f μ₀).pull (letterLoop p f D.twist)) =
      (Move.merge (cons p f) μ₀).pull ((Move.merge f μ₀).pull (letterLoop p f D.twist)) *
        behindLetter p _ (behindLetter p _ (letterLoop p f D.twist)) *
        behindLetter p _ (letterLoop p _ D.twist) * letterLoop p _ D.twist := by
  have l₁ : firstAut D * skipAut D * lastAut D = targetHom (product₃ D) D.twist *
      inputAut D 1 1 D.twist * inputAut D 1 D.twist 1 * inputAut D D.twist 1 1 :=
    Iso.ext (lantern_of_hexagons N.sylleptic.compatR (hexagonLaw_of_isRibbon h) h'
        (balanceLaw_of_isRibbon h))
  have e := congrArg (tripleHom D.mul μ₀ f) l₁
  simp only [map_mul] at e
  exact ((congrArg₂ (· * ·) (congrArg₂ (· * ·) tripleHom_firstAut (tripleHom_skipAut ha hb))
    (tripleHom_lastAut ha)).symm.trans e).trans
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (tripleHom_output D μ₀ f D.twist)
        (tripleHom_input₃ D μ₀ f D.twist)) (tripleHom_input₂ D μ₀ f D.twist))
        (tripleHom_input₁ D μ₀ f D.twist))

variable {q : ℕ} {c : Fin q} {Y : N.carrier} {f : Y ⟶ Forest.slots D.obj q}
  {μ₁ : Forest.Carries (Forest.pantsHead D.mul (Forest.slots D.obj q)) (Forest.act D.mul q c)
    (Forest.act D.mul q c)}
  {σ₁ : Forest.Carries (Forest.shift (Forest.act D.mul q c)) (Forest.act D.mul q c)
    (Forest.act D.mul q c)}

include h h' in
/-- **The pair skipping its middle neighbour by an exchange of the first two letters.** -/
theorem skip_first_mem (ha : IsMergeAssociative D μ₁ f)
    (hb : IsExchangeAbsorbed D μ₁ σ₁ (cons (Forest.act D.mul q c) f)) :
    (Move.exchange (cons (Forest.act D.mul q c) f) σ₁).pull
      (behindLetter _ _ ((Move.merge f μ₁).pull
      (letterLoop (Forest.act D.mul q c) f D.twist))) ∈
        tripleSubgroup D.mul c D.twist μ₁ f := by
  have e := letters_lantern h h' ha hb
  rw [← eq_mul_inv_iff_mul_eq, ← eq_inv_mul_iff_mul_eq] at e
  rw [e]
  refine mul_mem (inv_mem ?_) (mul_mem (mul_mem (mul_mem (mul_mem ?_ ?_) ?_) ?_) (inv_mem ?_)) <;>
    refine Subgroup.subset_closure ?_ <;> simp

include h h' in
/-- **The pair skipping its middle neighbour by an exchange of the last two letters.**  The first
letter passing the merged pair is it passing each of the two letters. -/
theorem skip_last_mem (ha : IsMergeAssociative D μ₁ f)
    (hb : IsExchangeAbsorbed D μ₁ σ₁ (cons (Forest.act D.mul q c) f))
    (hx : ∀ x, (Move.exchange (cons (Forest.act D.mul q c) f) σ₁).pull
      (((Move.exchange f σ₁).lift (p := Forest.act D.mul q c)).pull
        ((Move.merge (cons (Forest.act D.mul q c) f) μ₁).pull x)) =
      ((Move.merge f μ₁).lift (p := Forest.act D.mul q c)).pull ((Move.exchange f σ₁).pull x)) :
    ((Move.exchange f σ₁).lift (p := Forest.act D.mul q c)).pull
      ((Move.merge (cons (Forest.act D.mul q c) f) μ₁).pull (letterLoop _ _ D.twist)) ∈
        tripleSubgroup D.mul c D.twist μ₁ f := by
  let θ : Aut (𝟙 D.obj) := D.twist
  let P := Forest.act D.mul q c
  let σ := Move.exchange (cons P f) σ₁
  let l₀ := letterLoop P (cons P (cons P f)) θ
  let l₁ := behindLetter P (cons P (cons P f)) (letterLoop P (cons P f) θ)
  let l₂ := behindLetter P (cons P (cons P f)) (behindLetter P (cons P f) (letterLoop P f θ))
  let u₀ := (Move.merge (cons P f) μ₁).pull (letterLoop P (cons P f) θ)
  let u₁ := behindLetter P (cons P (cons P f)) ((Move.merge f μ₁).pull (letterLoop P f θ))
  let T := (Move.merge (cons P f) μ₁).pull ((Move.merge f μ₁).pull (letterLoop P f θ))
  have e : u₀ * σ.pull u₁ * u₁ = T * l₂ * l₁ * l₀ := letters_lantern h h' ha hb
  have hσ : ∀ y, σ.pull ((Move.merge (cons P f) μ₁).pull y) =
      (Move.merge (cons P f) μ₁).pull y := fun y => by
    have hA : Move.Agrees ((Move.merge (cons P f) μ₁).comp σ) (Move.merge (cons P f) μ₁) :=
      ⟨_, hb⟩
    rw [← Move.pull_comp, hA.pull_eq]
  have hg : σ.pull (u₁⁻¹ * (u₀⁻¹ * (T * l₂ * l₀ * l₁))) = u₁ := by
    have h₀ : σ.pull u₀ = u₀ := hσ _
    have hT : σ.pull T = T := hσ _
    have h₁ : σ.pull l₀ = l₁ := Move.pull_exchange_first σ₁ θ
    have h₂ : σ.pull l₁ = l₀ := Move.pull_exchange_second σ₁ θ
    have h₃ : σ.pull l₂ = l₂ := Move.pull_exchange_behind σ₁ _
    simp only [map_mul, map_inv, h₀, hT, h₁, h₂, h₃]
    rw [← e]
    group
  have hv : σ.pull (((Move.exchange f σ₁).lift (p := P)).pull u₀) = u₁ := by
    refine (hx _).trans ?_
    rw [Move.pull_exchange_first, Move.pull_lift]
  have k : swapHead D.obj D.obj (tensorObj D.obj Y) ≫ σ.map ≅ 𝟙 _ :=
    swapHeadInvolution D.obj D.obj (tensorObj D.obj Y)
  show ((Move.exchange f σ₁).lift (p := P)).pull u₀ ∈ _
  rw [Move.pull_injective σ k (hv.trans hg.symm)]
  refine mul_mem (inv_mem ?_) (mul_mem (inv_mem ?_) (mul_mem (mul_mem (mul_mem ?_ ?_) ?_) ?_)) <;>
    refine Subgroup.subset_closure ?_ <;> simp [u₀, u₁, T, l₀, l₁, l₂, θ, P]

end BordismPresentation.Push
