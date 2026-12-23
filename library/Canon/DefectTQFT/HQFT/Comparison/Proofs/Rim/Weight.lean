/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.SegPairing
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimCover
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Faces
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Split
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimSum
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.RimValue

/-!
# The weight of the rim of a graph

The colours of the arcs split into colours of slits.  For a choice of one summand at every arc, an
arc asks for the upper and the lower label at the two halves of its slit, and a coupon pairs the
action of its morphism between the summands with the cells on its two sheets.  The sum over the
choices is the weight of the labels and states at the middles of the rim.

## Main definitions

* `FieldTheoryResults.CutExterior.cellSide`, `FieldTheoryResults.CutExterior.cellMiddle`: the middles.
* `FurtherProofs.HQFTComparison.couponPairing`: the pairing at a coupon in finitely many degrees.
* `FurtherProofs.HQFTComparison.rimWeight`: the weight.

## Main results

* `FurtherProofs.HQFTComparison.isRimFunctional_rimWeight`: it sees the frontier only.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open DefectTQFT DefectTQFT.TetraSystem

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutExterior

open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows HQFTExterior

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (c : Fin Γ.coupons) (b : Bool)

/-- The middle of the side between the corners `l` and `l'` of the triangle `m` of a slot. -/
def cellSide (j : Fin (Γ.size c)) (m : Fin 4) (l l' : Fin 3) : W.W :=
  rimSheet Γ c b (stdFace (Γ.size_pos c) (cellTriangle j m) (edgeMiddle l l'))

/-- The middle of the triangle `m` of a slot. -/
def cellMiddle (j : Fin (Γ.size c)) (m : Fin 4) : W.W :=
  rimSheet Γ c b (stdFace (Γ.size_pos c) (cellTriangle j m) stdSimplex.barycenter)

theorem rimSheet_mem_frontier (z : couponPage (Γ.size c)) :
    rimSheet Γ c b z ∈ frontier (graphBody Γ) :=
  rimPoint_mem_frontier Γ c b z.2

/-- The side from the bottom to the top before the first slot. -/
def firstSide : W.W :=
  cellSide Γ c b ⟨0, Γ.size_pos c⟩ 0 0 2

/-- The side from the bottom to the top after the last slot. -/
def lastSide : W.W :=
  cellSide Γ c b ⟨Γ.size c - 1, Nat.sub_one_lt (Γ.size_pos c).ne'⟩ 3 0 2

/-- The upper or the lower half of the slit of an arc, at its start. -/
def slitSide (a : Γ.Arc) (upper : Bool) : W.W :=
  cond upper (cellSide Γ a.1 false a.2 1 0 1) (cellSide Γ a.1 false a.2 2 1 2)

/-- The cells on a sheet of a coupon that labels and states on the graph give. -/
def sheetCells {J I₀ : Type*} (χ : W.W → J) (s : W.W → I₀) : List (Cell J I₀) :=
  List.ofFn fun j =>
    ⟨χ (cellSide Γ c b j 0 1 2), χ (cellSide Γ c b j 0 0 1), χ (cellSide Γ c b j 3 1 2),
      χ (cellSide Γ c b j 3 0 1), χ (cellSide Γ c b j 3 0 2), fun m => s (cellMiddle Γ c b j m)⟩

end FieldTheoryResults.CutExterior

namespace FurtherProofs.HQFTComparison

open FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT HQFTExterior FieldTheoryResults.CutExterior FieldTheoryResults.CouponRows
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction Pivotal CategoryTheory.Semisimple
open CategoryTheory.PivotalCategoryB (scalarDim categoryDim)
open _root_.StateSum (slotsObj scalarTraceForm)

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (hγ : γ.IsGFusion k) (R : Reps k γ)

include hγ in
theorem scalarDim_reps_ne_zero (g : G) (i : Fin (R.n g)) : scalarDim k (R.S g i) ≠ 0 :=
  _root_.StateSum.scalarDim_ne_zero_of_isSimpleObject k hγ.unit_end hγ.isNonDegenerate
    ((R.isRepresentative g).end_scalar i)

variable [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}

variable (dec : ∀ (a : G) (A : γ.GCentre),
  (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A)
  (P : Filling (Crossing.structure' hγ.anchor cr) φ)

/-- The splitting of the colour of an arc. -/
abbrev arcSplit (a : P.graph.Arc) :
    ColourSplit R (P.colouring.degree a) (P.colouring.colour a) :=
  dec _ _ (P.colouring.colour_mem a)

/-- A choice of a summand at every arc. -/
abbrev Choices : Type :=
  ∀ a : P.graph.Arc, (arcSplit hγ R dec P a).ι

variable (κ : Choices hγ R dec P) (F : Finset G)

/-- The upper label of the slit of an arc. -/
abbrev upperAt (a : P.graph.Arc) : R.Label :=
  (arcSplit hγ R dec P a).hi (κ a)

/-- The lower label of the slit of an arc. -/
abbrev lowerAt (a : P.graph.Arc) : R.Label :=
  (arcSplit hγ R dec P a).lo (κ a)

/-- A label as one of the finite family, `j₀` if its degree is not among those. -/
def finLabel (j₀ : R.FinLabel F) (j : R.Label) : R.FinLabel F :=
  haveI := Classical.dec (j.1 ∈ F)
  if h : j.1 ∈ F then ⟨⟨j.1, h⟩, j.2⟩ else j₀

variable (hF : ∀ a, (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F)

/-- The upper label in the finite family. -/
abbrev upperIn (a : P.graph.Arc) : R.FinLabel F :=
  ⟨⟨_, (hF a).1⟩, (upperAt hγ R dec P κ a).2⟩

/-- The lower label in the finite family. -/
abbrev lowerIn (a : P.graph.Arc) : R.FinLabel F :=
  ⟨⟨_, (hF a).2⟩, (lowerAt hγ R dec P κ a).2⟩

/-- The colour of the slit of an arc in the finite family. -/
abbrev slitIn (a : P.graph.Arc) : γ.GCentre :=
  slitColour R.isRepresentative (_root_.StateSum.Graded.label R.S F)
    (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) (upperIn hγ R dec P κ F hF)
    (lowerIn hγ R dec P κ F hF) a

/-- The morphism of a coupon between the chosen summands. -/
def couponHom (c : Fin P.graph.coupons) :
    rowObj (Crossing.structure' hγ.anchor cr) (slitIn hγ R dec P κ F hF) (P.colouring.inputs c) ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (slitIn hγ R dec P κ F hF)
        (P.colouring.outputs c) :=
  rowMap (Crossing.structure' hγ.anchor cr) (P.colouring.inputs c)
      (fun _ a => (arcSplit hγ R dec P a).q (κ a)) ≫
    P.colouring.hom c ≫
      rowMap (Crossing.structure' hγ.anchor cr) (P.colouring.outputs c)
        fun _ a => (arcSplit hγ R dec P a).p (κ a)

/-- The action of a coupon on the slits along its track: the mate of that morphism. -/
def couponMate (c : Fin P.graph.coupons) :
    slotsObj (_root_.StateSum.Graded.label R.S F)
        (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) R.S
        (dualRow (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF)
          ((P.colouring.outputs c).map (moveLabel 1))) (𝟙_ C) ⟶
      slotsObj (_root_.StateSum.Graded.label R.S F)
        (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) R.S
        (dualRow (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF)
          ((P.colouring.inputs c).map (moveLabel 1))) (𝟙_ C) :=
  letI := rowPairing R.isRepresentative hγ.anchor cr (fun j => R.finTraceDual j)
    (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF) (scalarDim_reps_ne_zero hγ R)
    ((P.colouring.inputs c).map (moveLabel 1))
  letI := rowPairing R.isRepresentative hγ.anchor cr (fun j => R.finTraceDual j)
    (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF) (scalarDim_reps_ne_zero hγ R)
    ((P.colouring.outputs c).map (moveLabel 1))
  rightMate
    (rowObj (Crossing.structure' hγ.anchor cr) (slitIn hγ R dec P κ F hF)
      ((P.colouring.inputs c).map (moveLabel 1))).1 _
    (rowObj (Crossing.structure' hγ.anchor cr) (slitIn hγ R dec P κ F hF)
      ((P.colouring.outputs c).map (moveLabel 1))).1 _
    ((rowMoveIso (Crossing.structure' hγ.anchor cr) (slitIn hγ R dec P κ F hF) 1
          (P.colouring.inputs c)).hom ≫
      ((Crossing.structure' hγ.anchor cr).action.F 1).map (couponHom hγ R dec P κ F hF c) ≫
      (rowMoveIso (Crossing.structure' hγ.anchor cr) (slitIn hγ R dec P κ F hF) 1
        (P.colouring.outputs c)).inv).f

open scoped Classical in
/-- **The pairing at a coupon** of the cells on its two sheets, in finitely many degrees. -/
def couponPairing (χ : P.bare.W → R.FinLabel F) (s : P.bare.W → ℕ) (c : Fin P.graph.coupons) : k :=
  segPairing (_root_.StateSum.Graded.label R.S F)
    (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) (fun j => R.finTraceDual j)
    (fun a b e => R.B (R.incl F a) (R.incl F b) (R.incl F e))
    (fun a b e => R.B' (R.incl F a) (R.incl F b) (R.incl F e)) R.isRepresentative
    (deg := _root_.StateSum.Graded.labelDeg F)
    (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F).mem
    (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF) P.colouring.inputs P.colouring.outputs
    (fun _ => 1) (couponMate hγ R dec P κ F hF) c (χ (firstSide P.graph c false))
    (χ (lastSide P.graph c false)) (sheetCells P.graph c true χ s) (sheetCells P.graph c false χ s)

/-- The degrees at a coupon: of the labels there and of its slits, and their inverses. -/
def couponDegrees (χ : P.bare.W → R.Label) (c : Fin P.graph.coupons) : Finset G :=
  haveI := Classical.decEq G
  let D := insert 1 ((Finset.univ.image fun a => (upperAt hγ R dec P κ a).1) ∪
    (Finset.univ.image fun a => (lowerAt hγ R dec P κ a).1) ∪
    (Finset.univ.image fun q : Bool × Fin (P.graph.size c) × Fin 4 × Fin 3 × Fin 3 =>
      (χ (cellSide P.graph c q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)).1) ∪
    (Finset.univ.image fun j => (P.colouring.inElem c j)⁻¹) ∪
    (Finset.univ.image fun j => (P.colouring.outElem c j)⁻¹))
  D ∪ D.image (·⁻¹)

theorem slit_mem_couponDegrees (χ : P.bare.W → R.Label) (c : Fin P.graph.coupons)
    (a : P.graph.Arc) : (upperAt hγ R dec P κ a).1 ∈ couponDegrees hγ R dec P κ χ c ∧
      (lowerAt hγ R dec P κ a).1 ∈ couponDegrees hγ R dec P κ χ c := by
  classical
  exact ⟨Finset.mem_union_left _ (by simp), Finset.mem_union_left _ (by simp)⟩

/-- The factor of a coupon: its pairing over the dimensions of the cuts on the side of its
inputs. -/
def couponFactor (χ : P.bare.W → R.Label) (s : P.bare.W → ℕ) (c : Fin P.graph.coupons) : k :=
  let hF := slit_mem_couponDegrees hγ R dec P κ χ c
  couponPairing hγ R dec P κ _ hF
      (fun p => finLabel R _ (lowerIn hγ R dec P κ _ hF ⟨c, 0, P.graph.size_pos c⟩) (χ p)) s c *
    ((sheetCells P.graph c false χ s).map fun y => R.weight y.cut).prod⁻¹

open scoped Classical in
/-- The factor of an arc: the labels at the halves of its slit are the chosen ones. -/
def arcFactor (χ : P.bare.W → R.Label) (a : P.graph.Arc) : k :=
  if χ (slitSide P.graph a true) = upperAt hγ R dec P κ a ∧
      χ (slitSide P.graph a false) = lowerAt hγ R dec P κ a then
    categoryDim k (R.S 1) ^ 2 *
      (R.weight (upperAt hγ R dec P κ a) * R.weight (lowerAt hγ R dec P κ a))⁻¹
  else 0

open scoped Classical in
/-- **The weight of the rim**. -/
def rimWeight (χ : P.bare.W → R.Label) (s : P.bare.W → ℕ) : k :=
  ∑ κ : Choices hγ R dec P, (∏ a, arcFactor hγ R dec P κ χ a) *
    ∏ c, couponFactor hγ R dec P κ χ s c

theorem sheetCells_congr {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (c : Fin Γ.coupons)
    (b : Bool) {J I₀ : Type*} {χ χ' : W.W → J} {s s' : W.W → I₀}
    (h : EqOn χ χ' (frontier (graphBody Γ))) (h' : EqOn s s' (frontier (graphBody Γ))) :
    sheetCells Γ c b χ s = sheetCells Γ c b χ' s' := by
  simp only [sheetCells, cellSide, cellMiddle, h (rimSheet_mem_frontier Γ c b _),
    h' (rimSheet_mem_frontier Γ c b _)]

/-- **The weight sees only the frontier of the thickened graph.** -/
theorem isRimFunctional_rimWeight :
    IsRimFunctional (frontier (graphBody P.graph)) (rimWeight hγ R dec P) := by
  classical
  intro χ χ' s s' h h'
  have hside : ∀ c b j m l l', χ (cellSide P.graph c b j m l l') =
      χ' (cellSide P.graph c b j m l l') := fun c b _ _ _ _ =>
    h (rimSheet_mem_frontier P.graph c b _)
  have harc : ∀ a d, χ (slitSide P.graph a d) = χ' (slitSide P.graph a d) := fun a d => by
    cases d <;> exact hside _ _ _ _ _ _
  refine Finset.sum_congr rfl fun κ _ => congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun a _ => by simp only [arcFactor, harc])
    (Finset.prod_congr rfl fun c _ => ?_)
  have hD : couponDegrees hγ R dec P κ χ c = couponDegrees hγ R dec P κ χ' c := by
    simp only [couponDegrees, hside]
  have key : ∀ (F : Finset G) hF, ∀ F' hF', F = F' →
      couponPairing hγ R dec P κ F hF
          (fun p => finLabel R F (lowerIn hγ R dec P κ F hF ⟨c, 0, P.graph.size_pos c⟩) (χ p)) s c =
        couponPairing hγ R dec P κ F' hF'
          (fun p => finLabel R F' (lowerIn hγ R dec P κ F' hF' ⟨c, 0, P.graph.size_pos c⟩) (χ' p))
          s' c := by
    rintro F hF _ hF' rfl
    simp only [couponPairing]
    congr 1
    · exact congrArg _ (hside _ _ _ _ _ _)
    · exact congrArg _ (hside _ _ _ _ _ _)
    · exact sheetCells_congr _ _ _ (fun p hp => congrArg _ (h hp)) h'
    · exact sheetCells_congr _ _ _ (fun p hp => congrArg _ (h hp)) h'
  exact congrArg₂ (· * ·) (key _ _ _ _ hD)
    (by rw [sheetCells_congr _ _ _ h h'])

end FurtherProofs.HQFTComparison

end
