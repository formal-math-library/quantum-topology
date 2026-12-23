/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.GlueCross
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.CrossInverse
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.GapFlip
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.CrossedPentagons
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.TurnedPentagons
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.TurnedEnds

/-!
# The window of a letter closed

The window of a letter with the left slit above is two segments between three gaps.  When its
programme absorbs the contractions that the flips to the pipes leave, it carries the two segments
closed onto their pipes to the crossing of the pipes.

## Main definitions

* `FieldTheoryResults.Orbifold.turnedProgramme`: the programme of a letter with the coupons of the book.
* `FieldTheoryResults.Orbifold.windowClosed`: the two segments of a window closed before the others.
* `FieldTheoryResults.Orbifold.WindowAbsorbs`: what the programme absorbs.

## Main results

* `FieldTheoryResults.Orbifold.turnedProgramme_windowClosed`: the crossing of two pipes.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject (pairProj pairBraiding)
open DefectTQFT.BookCells (couponFront saddleProgrammeBack flipProgrammeBack)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Opening

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ Aᵢ Aⱼ P₀ Ga Hi Ea Eb Gc Hc Ec Ee Q₀ : C}

/-- The identity round two objects. -/
theorem slitFlip_id (H E I M R : C) : slitFlip (𝟙 (H ⊗ E)) I M R = 𝟙 _ := by
  simp [slitFlip, BookCells.couponFront, ← MonoidalCategory.whiskerLeft_comp]

/-- Coupons undoing the flips to the pipes before them leave their composites. -/
theorem coupons_windowOpen (k₁ : P₀ ⊗ Ga ⟶ A₀ ⊗ A₁) (k₂ : Hc ⊗ Ec ⟶ A₆ ⊗ Ee)
    (k₃ : Hi ⊗ Ea ⟶ A₃ ⊗ Eb) (k₄ : Eb ⊗ Gc ⟶ A₄ ⊗ A₅) (k₅ : Ee ⊗ Q₀ ⟶ A₈ ⊗ A₉)
    (l₁ : A₀ ⊗ A₁ ⟶ P₀ ⊗ Ga) (g : A₃ ⊗ Eb ⟶ Hi ⊗ Ea) (l₄ : A₄ ⊗ A₅ ⟶ Eb ⊗ Gc)
    (h : A₆ ⊗ Ee ⟶ Hc ⊗ Ec) (l₅ : A₈ ⊗ A₉ ⟶ Ee ⊗ Q₀) (R : C) :
    couponFront l₁ _ ≫ P₀ ◁ Ga ◁ (A₃ ◁ Aᵢ ◁ A₂ ◁ couponFront l₄ _ ≫ slitFlip g Aᵢ A₂ _ ≫
        Hi ◁ Aᵢ ◁ A₂ ◁ Ea ◁ Gc ◁ A₇ ◁ Aⱼ ◁ (A₆ ◁ couponFront l₅ R ≫ couponFront h _)) ≫
      windowOpen k₁ k₂ k₃ k₄ k₅ Aᵢ A₂ A₇ Aⱼ R =
    couponFront (l₁ ≫ k₁) _ ≫ A₀ ◁ A₁ ◁ (A₃ ◁ Aᵢ ◁ A₂ ◁ couponFront l₄ _ ≫
        slitFlip (g ≫ k₃) Aᵢ A₂ _ ≫ A₃ ◁ Aᵢ ◁ A₂ ◁ couponFront k₄ _) ≫
      A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ A₂ ◁ A₄ ◁ A₅ ◁ A₇ ◁ Aⱼ ◁
        (A₆ ◁ couponFront l₅ R ≫ couponFront (h ≫ k₂) _ ≫ A₆ ◁ couponFront k₅ R) := by
  simp only [windowOpen]
  rw [whisker_couponFront_assoc k₁, couponFront_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp A₀, ← MonoidalCategory.whiskerLeft_comp A₁]
  simp only [Category.assoc]
  refine congrArg (couponFront _ _ ≫ ·) ?_
  simp only [← MonoidalCategory.whiskerLeft_comp A₀, ← MonoidalCategory.whiskerLeft_comp A₁]
  refine congrArg (fun t => A₀ ◁ A₁ ◁ t) ?_
  simp only [Category.assoc]
  rw [whisker_slitFlip_assoc, slitFlip_comp_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp A₃, ← MonoidalCategory.whiskerLeft_comp Aᵢ,
    ← MonoidalCategory.whiskerLeft_comp A₂]
  rw [whisker_couponFront_assoc k₄]
  simp only [← MonoidalCategory.whiskerLeft_comp A₄, ← MonoidalCategory.whiskerLeft_comp A₅,
    ← MonoidalCategory.whiskerLeft_comp A₇, ← MonoidalCategory.whiskerLeft_comp Aⱼ,
    Category.assoc, couponFront_comp_assoc]

end Opening

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **The programme of a letter with the left slit above**, with the coupons of the book. -/
def turnedProgramme (S S' R : C) :
    D.T ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ (S ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗
        (D.T ⊗ (S' ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R))))))))))) ⟶
      D.T ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ (S' ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗
        (D.T ⊗ (S ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R))))))))))) :=
  saddleProgrammeBack (A₀ := D.T) (A₁ := (D.Tᘁ : C)) (A₂ := (D.Tᘁ : C)) (Aᵢ := S) (A₇ := D.T)
      (Aⱼ := S') (A₈ := D.T) (A₉ := (D.Tᘁ : C)) (NeutralBraiding.ofBraided C)
      (crossTurnBack θ D.T (crossVertex D)) (saddleTurnBack θ D.T (crossVertex D))
      trivial trivial trivial trivial R ≫
    flipProgrammeBack (A₀ := D.T) (A₁ := (D.Tᘁ : C)) (A₂ := (D.Tᘁ : C)) (Aᵢ := S) (A₇ := D.T)
      (Aⱼ := S') (A₈ := D.T) (A₉ := (D.Tᘁ : C)) (NeutralBraiding.ofBraided C)
      (rightTurn θ D.T (sideVertexBar D)) (rightTurn θ D.T (sideVertexBar D))
      (leftTurn θ D.T (sideVertexBar D)) (halfTurn θ D.T D.vertexBar)
      (leftTurn θ D.T (sideVertex D)) D.vertexBar (leftTurn θ D.T (sideVertex D))
      trivial trivial trivial trivial R

/-- **What the programme of a window absorbs**: the flips there and back at the first gap; at the
middle gap with the contraction round the left slit between them; at the last gap with the
contraction of the dual lines before it between them. -/
structure WindowAbsorbs (S S' R : C) : Prop where
  /-- The first gap. -/
  first : couponFront (leftTurn θ D.T (sideVertex D) ≫ rightTurn θ D.T (sideVertexBar D)) _ ≫
    turnedProgramme D S S' R = turnedProgramme D S S' R
  /-- The middle gap and the left slit. -/
  middle : D.T ◁ (D.Tᘁ : C) ◁ (D.T ◁ S ◁ (D.Tᘁ : C) ◁
        couponFront (leftTurn θ D.T (sideVertex D)) _ ≫
      slitFlip (contraction (D.actAt 0) (dualActRight θ (D.actAt 0))) S (D.Tᘁ : C) _ ≫
        D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront (rightTurn θ D.T (sideVertexBar D)) _) ≫
    turnedProgramme D S S' R = turnedProgramme D S S' R
  /-- The last gap and the dual lines before it. -/
  last : D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁
        ((D.Tᘁ : C) ◁ couponFront (leftTurn θ D.T (sideVertex D)) R ≫
          couponFront (dualFlip D D.vertexBar ≫ dualFlip D D.vertex) _ ≫
          (D.Tᘁ : C) ◁ couponFront (rightTurn θ D.T (sideVertexBar D)) R) ≫
    turnedProgramme D S S' R = turnedProgramme D S S' R

variable [IsIdempotentComplete C] {S S' R W : C} {Z : D.CrossingObject}

variable (S) in
/-- The map to a pipe from its strands is left linear. -/
theorem pipeMap_left :
    D.A ◁ pipeMap D S ≫ (pipeObject D S).bimodule.actLeft =
      actFirstLeft (actFirstLeft D.bimodule.actLeft (innerPipe D S)) (D.Tᘁ : C) ≫
        pipeMap D S := by
  let h := dualFlip D D.vertex
  let g := (D.T ⊗ S) ◁ h ≫ (D.T ⊗ S) ◁ (D.Tᘁ : C) ◁ (D.sheetWeight 0).invᘁ ≫
    (D.T ⊗ S) ◁ dualFlip D D.vertexBar
  have e : pipeMap D S = ((outerWeight D).hom ▷ innerPipe D S ▷ (D.Tᘁ : C) ≫
      (α_ D.T (innerPipe D S) (D.Tᘁ : C)).hom ≫ D.T ◁ ((α_ (D.T ⊗ S) (D.Tᘁ : C) (D.Tᘁ : C)).hom ≫
        g ≫ (α_ (D.T ⊗ S) (D.Tᘁ : C) (D.Tᘁ : C)).inv) ≫
        (α_ D.T (innerPipe D S) (D.Tᘁ : C)).inv) ≫ pipeProj D S := by
    simp only [pipeMap, flipProj, segmentProj, onTail, g, h]
    monoidal
  have key : ∀ {P Q U : C} {m : P ⟶ Q} {p : Q ⟶ U} {lP : D.A ⊗ P ⟶ P} {lQ : D.A ⊗ Q ⟶ Q}
      {lU : D.A ⊗ U ⟶ U}, D.A ◁ m ≫ lQ = lP ≫ m → D.A ◁ p ≫ lU = lQ ≫ p →
      D.A ◁ (m ≫ p) ≫ lU = lP ≫ m ≫ p := fun h₁ h₂ => by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h₂, reassoc_of% h₁]
  rw [e]
  exact key (actFirstLeft_outer D (actLeft_outerWeight D) _) (pipeProj_left D S)

/-- A coupon of the last two lines of a segment before glued strands. -/
theorem onTail_glueStrands {X : D.CrossingObject}
    (h : (D.Tᘁ : C) ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ (D.Tᘁ : C))
    (π : pipeStrands D S ⟶ X.X) (q : R ⟶ Z.X ⊗ W) :
    D.T ◁ D.T ◁ S ◁ couponFront h R ≫ glueStrands D π q =
      glueStrands D (onTail D.T (D.T ⊗ S) h ≫ π) q := by
  rw [← strandsIso_glueStrands D (onTail D.T (D.T ⊗ S) h) q]
  simp only [← Category.assoc]
  refine congrArg (· ≫ glueStrands D π q) ?_
  simp only [strandsIso, onTail, BookCells.couponFront, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  monoidal

variable (S S') in
/-- **Two segments of a window closed** before the closed others. -/
def windowClosed (q : D.T ⊗ R ⟶ Z.X ⊗ W) :
    D.T ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ (S ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗
        (D.T ⊗ (S' ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R))))))))))) ⟶
      (D.Tᘁ : C) ⊗ ((pipeObject D S ⊗ (pipeObject D S' ⊗ Z)).X ⊗ W) :=
  couponFront (leftTurn θ D.T (sideVertex D)) _ ≫ (D.Tᘁ : C) ◁
    (D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront (leftTurn θ D.T (sideVertex D)) _ ≫
      glueStrands D (segmentMap D S)
        (D.T ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ couponFront (leftTurn θ D.T (sideVertex D)) R ≫
          glueStrands D (segmentMap D S') q))

/-- The two closed segments are the flips from the triangles to the pipes and their maps. -/
theorem windowClose_glueStrands (l : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T)
    (q : D.T ⊗ R ⟶ Z.X ⊗ W) :
    couponFront l _ ≫ (D.Tᘁ : C) ◁
      (D.T ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ couponFront l _ ≫
        glueStrands D (segmentMap D S')
          (D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront l R ≫ glueStrands D (segmentMap D S) q)) =
      windowClose l l (dualFlip D D.vertexBar) l (𝟙 (D.T ⊗ (D.Tᘁ : C)))
          S (D.Tᘁ : C) D.T S' R ≫
        (D.Tᘁ : C) ◁ glueStrands D (pipeMap D S') (glueStrands D (segmentMap D S) q) := by
  simp only [windowClose, slitFlip_id, Category.comp_id, ← onTail_pipeMap D S',
    ← onTail_glueStrands, ← whisker_glueStrands, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    whisker_couponFront]

/-- **The programme of a window carries the two closed segments to the crossing of their
pipes.** -/
theorem turnedProgramme_windowClosed (hw : WindowAbsorbs D S S' R) {q : D.T ⊗ R ⟶ Z.X ⊗ W}
    (hq : D.A ◁ q ≫ actFirstLeft Z.bimodule.actLeft W =
      actFirstLeft D.bimodule.actLeft R ≫ q) :
    turnedProgramme D S S' R ≫ windowClosed D S' S q =
      windowClosed D S S' q ≫
        (D.Tᘁ : C) ◁ (headCross true (pipeObject D S) (pipeObject D S') Z).1 ▷ W := by
  obtain ⟨lT, hlT⟩ : ∃ f : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T,
      f = leftTurn θ D.T (sideVertex D) := ⟨_, rfl⟩
  obtain ⟨rT, hrT⟩ : ∃ f : (D.Tᘁ : C) ⊗ D.T ⟶ D.T ⊗ (D.Tᘁ : C),
      f = rightTurn θ D.T (sideVertexBar D) := ⟨_, rfl⟩
  obtain ⟨fA, hfA⟩ : ∃ f : (D.Tᘁ : C) ⊗ D.T ⟶ D.T ⊗ (D.Tᘁ : C),
      f = rightTurn θ D.T (sideVertex D) := ⟨_, rfl⟩
  obtain ⟨u₂, hu₂⟩ : ∃ f : (D.Tᘁ : C) ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ (D.Tᘁ : C),
      f = halfTurn θ D.T D.vertexBar := ⟨_, rfl⟩
  obtain ⟨k₃, hk₃⟩ : ∃ f : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C),
      f = crossTurnBack θ D.T (D.T ◁ θ.inv.app D.T ≫ crossVertex D) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C),
      g ≫ k₃ = contraction (D.actAt 0) (dualActRight θ (D.actAt 0)) := by
    subst hk₃; exact exists_crossTurnBack_inverse D
  let h := dualFlip D D.vertexBar
  let k₂ := dualFlip D D.vertex
  let X := headCross true (pipeObject D S) (pipeObject D S') Z
  let dl := dualActLeft D.bimodule.actLeft
  let π := ((outerWeight D).hom ▷ innerPipe D S ⊗ₘ (sheetRatio D).homᘁ) ≫ aroundProj D S
  have hK : rT ≫ lT = contraction dl D.bimodule.actLeft := by
    subst hrT hlT; exact gapFlipBar_comp D
  have hl : lT ≫ contraction dl D.bimodule.actLeft = lT := by
    subst hlT; exact leftTurn_gap_contraction D
  have hh : h ≫ k₂ ≫ u₂ = h := by
    have hc : ∀ f f' : D.T ⊗ D.T ⟶ D.T ⊗ D.T,
        dualFlip D f ≫ dualFlip D f' = dualFlip D (f' ≫ f) :=
      fun f f' => (transpose_transpose_comp f' f).symm
    have e : u₂ = dualFlip D D.vertexBar := hu₂.trans (halfTurn_eq_dualFlip D _)
    simp only [h, k₂, e]
    rw [hc, hc, Category.assoc, D.vertex_vertexBar, D.vertexBar_contraction]
  have hπ : slitAround D S k₃ ≫ segmentMap D S = π := by
    subst hk₃; exact slitAround_segmentMap D S
  have hgπ : slitAround D S g ≫ π = segmentMap D S := by
    rw [← hπ, reassoc_of% slitAround_comp, hg, contraction_segmentMap]
  have opened : turnedProgramme D S S' R =
      couponFront lT _ ≫ (D.Tᘁ : C) ◁ D.T ◁ (D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront lT _ ≫
        slitFlip g S (D.Tᘁ : C) _ ≫
          D.T ◁ S ◁ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ D.T ◁ D.T ◁ S' ◁ ((D.Tᘁ : C) ◁ couponFront lT R ≫
            couponFront h _)) ≫
        windowOpen rT k₂ k₃ rT rT S (D.Tᘁ : C) D.T S' R ≫ turnedProgramme D S S' R := by
    rw [reassoc_of% coupons_windowOpen rT k₂ k₃ rT rT lT g lT h lT R (Aᵢ := S) (A₂ := (D.Tᘁ : C))
      (A₇ := D.T) (Aⱼ := S'), hg]
    subst hrT hlT
    erw [hw.last, hw.middle, hw.first]
  have red : windowOpen rT k₂ k₃ rT rT S (D.Tᘁ : C) D.T S' R ≫ turnedProgramme D S S' R ≫
      windowClose lT lT u₂ lT (𝟙 (D.T ⊗ (D.Tᘁ : C))) S (D.Tᘁ : C) D.T S' R =
      (D.Tᘁ : C) ◁ D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ D.T ◁ D.T ◁ S' ◁
          couponFront (k₂ ≫ u₂) (D.T ⊗ R) ≫
        windowCross fA D.vertexBar u₂ lT (D.Tᘁ : C) D.T S (D.Tᘁ : C) D.T S' (D.Tᘁ : C) (D.T ⊗ R) ≫
          (D.Tᘁ : C) ◁ D.T ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ D.T ◁
            (slitFlip k₃ S (D.Tᘁ : C) (D.T ⊗ R) ≫
            D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront (rT ≫ lT) R ≫
              slitFlip (𝟙 (D.T ⊗ (D.Tᘁ : C))) S (D.Tᘁ : C) (D.T ⊗ R)) ≫
            couponFront (rT ≫ lT) _ := by
    subst hrT hlT hfA hu₂ hk₃
    unfold turnedProgramme
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
    exact windowOpen_programme_windowClose (l₃ := 𝟙 (D.T ⊗ (D.Tᘁ : C))) (turned_leftEnd D)
      (crossed_saddle D) (turned_rightEnd D) (turned_mixed D) (turned_pair_last D)
      (crossed_cross D) (crossed_end D) (k₂ := k₂) (Aᵢ := S) (A₂ := (D.Tᘁ : C)) (A₇ := D.T)
        (Aⱼ := S') R
  have crossing : (D.Tᘁ : C) ◁ (glueStrands D π (glueStrands D (pipeMap D S') q) ≫ X.1 ▷ W) =
      windowCross fA D.vertexBar u₂ lT (D.Tᘁ : C) D.T S (D.Tᘁ : C) D.T S' (D.Tᘁ : C) (D.T ⊗ R) ≫
        (D.Tᘁ : C) ◁ glueStrands D (pipeMap D S') (glueStrands D π q) := by
    subst hlT hfA hu₂
    exact windowCross_glueStrands D q
  have inner : D.T ◁ (slitFlip k₃ S (D.Tᘁ : C) (D.T ⊗ R) ≫
    D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront (rT ≫ lT) R ≫
        slitFlip (𝟙 (D.T ⊗ (D.Tᘁ : C))) S (D.Tᘁ : C) (D.T ⊗ R)) ≫ glueStrands D (segmentMap D S) q =
      glueStrands D π q := by
    rw [hK, slitFlip_id, Category.comp_id, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      couponFront_glueStrands D (segmentMap_right D S) hq, slitFlip_glueStrands, hπ]
  let Y := pipeObject D S' ⊗ (pipeObject D S ⊗ Z)
  let V := pipeObject D S ⊗ (pipeObject D S' ⊗ Z)
  let endY := couponFront (contraction dl Y.bimodule.actLeft) W
  let endV := couponFront (contraction dl V.bimodule.actLeft) W
  have cross : (D.Tᘁ : C) ◁ X.1 ▷ W ≫ endY = endV ≫ (D.Tᘁ : C) ◁ X.1 ▷ W :=
    (couponFront_contraction_natural _ (actFirstLeft_natural_fst X.2.1 W)).symm
  have start : couponFront lT _ ≫ (D.Tᘁ : C) ◁ (D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront lT _ ≫
        glueStrands D (segmentMap D S)
          (D.T ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ couponFront lT R ≫ glueStrands D (segmentMap D S') q)) ≫
            endV =
      couponFront lT _ ≫ (D.Tᘁ : C) ◁ (D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront lT _ ≫
        glueStrands D (segmentMap D S)
          (D.T ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ couponFront lT R ≫
            glueStrands D (segmentMap D S') q)) := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← couponFront_contraction_natural _ (glueStrands_left D (segmentMap_left D S) _),
      whisker_couponFront_assoc, couponFront_comp_assoc, hl]
  have opening : D.T ◁ (D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront lT _ ≫ slitFlip g S (D.Tᘁ : C) _ ≫
        D.T ◁ S ◁ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ D.T ◁ D.T ◁ S' ◁ ((D.Tᘁ : C) ◁ couponFront lT R ≫
          couponFront h _)) ≫
      D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ D.T ◁ D.T ◁ S' ◁ couponFront (k₂ ≫ u₂) (D.T ⊗ R) ≫
        glueStrands D π (glueStrands D (pipeMap D S') q) =
      D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront lT _ ≫
        glueStrands D (segmentMap D S)
          (D.T ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ couponFront lT R ≫ glueStrands D (segmentMap D S') q) := by
    have b : D.T ◁ D.T ◁ S' ◁ ((D.Tᘁ : C) ◁ couponFront lT R ≫ couponFront h _) ≫
        D.T ◁ D.T ◁ S' ◁ couponFront (k₂ ≫ u₂) (D.T ⊗ R) ≫ glueStrands D (pipeMap D S') q =
        D.T ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ couponFront lT R ≫ glueStrands D (segmentMap D S') q := by
      rw [← onTail_pipeMap D S', ← onTail_glueStrands]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
        couponFront_comp, hh]
      rfl
    simp only [MonoidalCategory.whiskerLeft_comp D.T (D.T ◁ S ◁ (D.Tᘁ : C) ◁ _),
      MonoidalCategory.whiskerLeft_comp D.T (slitFlip _ _ _ _), Category.assoc]
    rw [whisker_glueStrands, whisker_glueStrands, b, slitFlip_glueStrands, hgπ]
  have done : windowClosed D S S' q =
      couponFront lT _ ≫ (D.Tᘁ : C) ◁ (D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront lT _ ≫
        glueStrands D (segmentMap D S)
          (D.T ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ couponFront lT R ≫
            glueStrands D (segmentMap D S') q)) := by
    subst hlT; rfl
  have closed : windowClosed D S' S q =
      windowClose lT lT u₂ lT (𝟙 (D.T ⊗ (D.Tᘁ : C))) S (D.Tᘁ : C) D.T S' R ≫
        (D.Tᘁ : C) ◁ glueStrands D (pipeMap D S') (glueStrands D (segmentMap D S) q) := by
    rw [show u₂ = h from hu₂.trans (halfTurn_eq_dualFlip D _)]
    refine Eq.trans ?_ (windowClose_glueStrands D lT q)
    subst hlT; rfl
  have after : couponFront (rT ≫ lT) _ ≫
      (D.Tᘁ : C) ◁ glueStrands D (pipeMap D S') (glueStrands D (segmentMap D S) q) =
      (D.Tᘁ : C) ◁ glueStrands D (pipeMap D S') (glueStrands D (segmentMap D S) q) ≫ endY := by
    rw [hK]
    exact couponFront_contraction_natural _ (glueStrands_left D (pipeMap_left D S') _)
  have mid : (D.Tᘁ : C) ◁ D.T ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ D.T ◁
        (slitFlip k₃ S (D.Tᘁ : C) (D.T ⊗ R) ≫
          D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront (rT ≫ lT) R ≫
            slitFlip (𝟙 (D.T ⊗ (D.Tᘁ : C))) S (D.Tᘁ : C) (D.T ⊗ R)) ≫
      (D.Tᘁ : C) ◁ glueStrands D (pipeMap D S') (glueStrands D (segmentMap D S) q) =
      (D.Tᘁ : C) ◁ glueStrands D (pipeMap D S') (glueStrands D π q) := by
    rw [← MonoidalCategory.whiskerLeft_comp, whisker_glueStrands, inner]
  rw [closed, done]
  conv_lhs => rw [opened]
  simp only [Category.assoc]
  rw [reassoc_of% red, after, reassoc_of% mid, ← reassoc_of% crossing,
    MonoidalCategory.whiskerLeft_comp_assoc, cross, ← reassoc_of% start]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc (D.Tᘁ : C), opening]
  rfl

end FieldTheoryResults.Orbifold

end
