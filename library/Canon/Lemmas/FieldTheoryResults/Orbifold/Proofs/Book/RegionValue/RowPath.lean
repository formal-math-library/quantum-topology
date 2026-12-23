/-
Diagrams on the row moved from the fan coordinate to the seam.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.FanBoundary
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LabelsMoved
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SeamUnwind

/-!
# The row from the fan coordinate to the seam

The path from the screen at the seam to the page, followed by a path to the fan coordinates, is
run backwards.  Its lanes cross only at different depths, the upper one behind, so their value is
the inverse of the reordering of the row at rest to the sweep, and the values of a diagram at the
fan coordinates and of the moved diagram at the seam are conjugate by this reordering.

## Main results

* `Autonomous.LayerPath.symm`: joined orders are joined backwards.
* `FieldTheoryResults.Orbifold.exists_seamToFan`: the path from the seam to the fan coordinates.
* `FieldTheoryResults.Orbifold.exists_rowMoved`: the moved diagram and its value.
-/

open CategoryTheory MonoidalCategory Autonomous Set Filter Function Topology Real RibbonGraphB
open LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates
  (seamPlace seamEnd seamBoundary slant openHexagon restPath_mem_openHexagon)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (PageStrand restPath)
open DefectTQFT.BookPage (pictureStrands)
open DefectTQFT.BookPicture (signedIso)
open TangleB.RibbonCat (signedObj)
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace Autonomous

variable {L : Type w} {d : L → ℕ}

/-- A crossing of factors of two depths keeps the order at every depth. -/
theorem filter_swapAt (p : L → Bool) : ∀ (k : ℕ) {l : List L},
    (∀ a b r, l.drop k = a :: b :: r → p a = false ∨ p b = false) →
      (swapAt k l).filter p = l.filter p
  | 0, [], _ => rfl
  | 0, [_], _ => rfl
  | 0, a :: b :: r, h => by
    rcases h a b r rfl with e | e <;> simp [swapAt, List.filter_cons, e]
  | _ + 1, [], _ => rfl
  | k + 1, a :: l, h => by
    have := filter_swapAt p k (l := l) h
    simp [swapAt, List.filter_cons, this]

/-- **Joined orders are joined backwards.** -/
theorem LayerPath.symm {l m : List L} (h : LayerPath d l m) : LayerPath d m l := by
  obtain ⟨w, hw, rfl⟩ := h
  refine LayerPath.of_filter_eq fun i => ?_
  induction w generalizing l with
  | nil => rfl
  | cons s w ih =>
    refine (ih (IsLayered.cons hw).2).trans (filter_swapAt _ _ fun a b r e => ?_)
    simp only [IsLayered, e, Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
    by_contra hc
    simp only [beq_eq_false_iff_ne, ne_eq, not_or, not_not] at hc
    exact hw.1.1 (hc.1.trans hc.2.symm)

end Autonomous

namespace FieldTheoryResults.Orbifold

variable {n : ℕ}

section Path

variable {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {Ch : BookChoices s slack} (E : BookScene Ch)

/-- **The path from the seam to the fan coordinates**: along it the framings of the strands keep
the first coordinate one and end upright, the strands end at their fan coordinates, and two of
them meet across only at different depths, the upper one behind. -/
theorem exists_seamToFan {Pf : ℝ → ℝ × ℝ → ℝ × ℝ} (hPf : IsPlanePath fanDomain Pf)
    (hpts : ∀ x, pagePlace n (restPath n x) ∈ fanDomain ∧
      (∀ t, (fderiv ℝ (Pf t) (pagePlace n (restPath n x)) (1, frameSlope n x)).1 = 1) ∧
      Pf 1 (pagePlace n (restPath n x)) = (1 / 2, fanHeight n (fanAcross n (restPath n x))) ∧
      fderiv ℝ (Pf 1) (pagePlace n (restPath n x)) (1, frameSlope n x) = (1, 0))
    (hlay : ∀ t x x', x ≠ x' →
      (Pf t (pagePlace n (restPath n x))).2 = (Pf t (pagePlace n (restPath n x'))).2 →
      segDepth n x ≠ segDepth n x' ∧ (segDepth n x < segDepth n x' →
        (Pf t (pagePlace n (restPath n x))).1 < (Pf t (pagePlace n (restPath n x'))).1)) :
    ∃ P U, IsPlanePath U P ∧
      (∀ z ∈ openHexagon n, seamRead E z ∈ U ∧ P 1 (seamRead E z) = Pf 1 (pagePlace n z)) ∧
      (∀ x, seamPlace n x ∈ U ∧ P 1 (seamPlace n x) = (1 / 2, fanPlace n x) ∧
        (∀ t, (fderiv ℝ (P t) (seamPlace n x) (1, 0)).1 = 1) ∧
        fderiv ℝ (P 1) (seamPlace n x) (1, 0) = (1, 0)) ∧
      ∀ t x x', x ≠ x' → (P t (seamPlace n x)).2 = (P t (seamPlace n x')).2 →
        segDepth n x ≠ segDepth n x' ∧ (segDepth n x < segDepth n x' →
          (P t (seamPlace n x)).1 < (P t (seamPlace n x')).1) := by
  obtain ⟨Q, hQ, hQ1, hQx, hQlay⟩ := exists_seamUnwind E
  have hmaps : MapsTo (Q 1) ((fun q : ℝ × ℝ => seamRead E ⟨q.1, q.2⟩) ''
      {q | ⟨q.1, q.2⟩ ∈ openHexagon n}) fanDomain := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hQ1 _ hq]
    exact pagePlace_mem_fanDomain hq
  have hU : ∀ z ∈ openHexagon n, seamRead E z ∈ (fun q : ℝ × ℝ => seamRead E ⟨q.1, q.2⟩) ''
      {q | ⟨q.1, q.2⟩ ∈ openHexagon n} := fun z hz => ⟨(z.re, z.im), hz, rfl⟩
  have hx : ∀ x, seamPlace n x ∈ (fun q : ℝ × ℝ => seamRead E ⟨q.1, q.2⟩) ''
      {q | ⟨q.1, q.2⟩ ∈ openHexagon n} := fun x => by
    rw [← seamRead_restPath E x]
    exact hU _ (restPath_mem_openHexagon x)
  refine ⟨_, _, hQ.then hPf hmaps, fun z hz => ⟨hU z hz, ?_⟩, fun x => ⟨hx x, ?_, fun t => ?_, ?_⟩,
    fun t x x' hne e => ?_⟩
  · rw [thenPath_one, comp_apply, hQ1 z hz]
  · rw [thenPath_one, comp_apply, (hQx x).2.1, (hpts x).2.2.1, fanPlace]
  · rcases hQ.then_cases hPf hmaps t (hx x) with ⟨r, -, -, e'⟩ | ⟨r, -, -, e'⟩
    · rw [e', (hQx x).1]
    · rw [e', (hQx x).2.2, (hQx x).2.1, (hpts x).2.1]
  · rw [hQ.fderiv_then_one hPf hmaps (hx x), (hQx x).2.2, (hQx x).2.1, (hpts x).2.2.2]
  · rcases le_or_gt t (1 / 2) with ht | ht
    · rw [thenPath_of_le ht] at e ⊢
      exact hQlay _ x x' hne e
    · simp only [thenPath_of_gt ht, comp_apply, (hQx _).2.1] at e ⊢
      exact hlay _ x x' hne e

end Path

section Moved

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)
  {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ} {Ch : BookChoices s slack}
  (E : BookScene Ch)

include hθ in
/-- **A diagram at the fan coordinates moved to the seam**: its figure is moved by one map of the
plane, and its value is the given one conjugated by the reordering of the row at rest to the
sweep. -/
theorem exists_rowMoved {Pf : ℝ → ℝ × ℝ → ℝ × ℝ} (hPf : IsPlanePath fanDomain Pf)
    (hpts : ∀ x, pagePlace n (restPath n x) ∈ fanDomain ∧
      (∀ t, (fderiv ℝ (Pf t) (pagePlace n (restPath n x)) (1, frameSlope n x)).1 = 1) ∧
      Pf 1 (pagePlace n (restPath n x)) = (1 / 2, fanHeight n (fanAcross n (restPath n x))) ∧
      fderiv ℝ (Pf 1) (pagePlace n (restPath n x)) (1, frameSlope n x) = (1, 0))
    (hlay : ∀ t x x', x ≠ x' →
      (Pf t (pagePlace n (restPath n x))).2 = (Pf t (pagePlace n (restPath n x'))).2 →
      segDepth n x ≠ segDepth n x' ∧ (segDepth n x < segDepth n x' →
        (Pf t (pagePlace n (restPath n x))).1 < (Pf t (pagePlace n (restPath n x'))).1))
    (X : C) (sl : Fin n → C) (colS : PageStrand n → C)
    (hcol : ∀ x, colS x = (pageFactor X sl x).1)
    (D : Diagram (fanBoundary (pageFactor X sl) id) (fanBoundary (pageFactor X sl) id))
    (hD : ∀ p ∈ D.support, ∃ z ∈ openHexagon n,
      ((p.1, p.2.1) : ℝ × ℝ) = Pf 1 (pagePlace n z)) :
    ∃ (G : ℝ × ℝ → ℝ × ℝ) (D' : Diagram (seamBoundary colS) (seamBoundary colS)),
      (∀ z ∈ openHexagon n, G (Pf 1 (pagePlace n z)) = seamRead E z) ∧
      (∀ z ∈ openHexagon n, ContDiffAt ℝ ∞ G (Pf 1 (pagePlace n z))) ∧
      D'.figure = D.figure.map (planeLift G) ∧
      ∀ (hw : (seamBoundary colS).colWord.map signedObj = (rowWord X sl).map signedObj)
        (hs : (fanBoundary (pageFactor X sl) id).colWord.map signedObj =
          (sweepWord X sl).map sweepObj),
        ((Boundary.evalObjIso _ ≪≫ signedIso signedObj hw).inv ≫
            D'.presentedVal hθ (Coordinates.seamBoundary_isCentred colS)
              (Coordinates.seamBoundary_isCentred colS) ≫
            (Boundary.evalObjIso _ ≪≫ signedIso signedObj hw).hom) ≫ sweepMap X sl =
          sweepMap X sl ≫ ((Boundary.evalObjIso _ ≪≫ signedIso sweepObj hs).inv ≫
            D.presentedVal hθ (isCentred_fanBoundary _ _) (isCentred_fanBoundary _ _) ≫
            (Boundary.evalObjIso _ ≪≫ signedIso sweepObj hs).hom) := by
  classical
  obtain ⟨P, U, hP, hread, hx, hPlay⟩ := exists_seamToFan E hPf hpts hlay
  obtain ⟨R, hR, hRP⟩ := hP.exists_reverse
  have hA := isCentred_fanBoundary (pageFactor X sl) (id : PageStrand n → PageStrand n)
  have hS := Coordinates.seamBoundary_isCentred colS
  have hend : ∀ x, seamEnd colS x = (seamPlace n x, (1, 0), pageFactor X sl x) := fun x => by
    rcases x with i | k <;> simp [seamEnd, hcol, pageFactor]
  have hq : ∀ x, ((1 / 2 : ℝ), fanPlace n x) ∈ P 1 '' U ∧
      (∀ t, R t (1 / 2, fanPlace n x) = P (1 - t) (seamPlace n x)) ∧
      ∀ t, fderiv ℝ (R t) (1 / 2, fanPlace n x) (1, 0) =
        fderiv ℝ (P (1 - t)) (seamPlace n x) (1, 0) := fun x => by
    obtain ⟨hxU, hx1, -, hxv⟩ := hx x
    refine ⟨⟨_, hxU, hx1⟩, fun t => ?_, fun t => ?_⟩ <;> rw [← hx1]
    · exact (hRP t _ hxU).1
    · rw [← (hRP t _ hxU).2 (1, 0), hxv]
  have hR1 : ∀ x, R 1 (1 / 2, fanPlace n x) = seamPlace n x := fun x => by
    rw [(hq x).2.1, sub_self, hP.zero _ (hx x).1]
  let d : PageStrand n → ℕ := fun x => (sweepBlock x).val
  have hl : (sweepStrands n).Pairwise fun x y => fanPlace n x < fanPlace n y :=
    pairwise_sweepStrands.imp fanPlace_lt
  have hr : (pictureStrands n).Pairwise fun x y => (seamPlace n x).2 < (seamPlace n y).2 := by
    rw [pictureStrands_eq_seamRow]
    exact (Stages.pairwise_seamRow n).imp Coordinates.seamPlace_lt_iff.2
  have hfront : ∀ t x x', x ≠ x' → (R t (1 / 2, fanPlace n x)).2 = (R t (1 / 2, fanPlace n x')).2 →
      d x ≠ d x' ∧
        (d x < d x' → (R t (1 / 2, fanPlace n x')).1 < (R t (1 / 2, fanPlace n x)).1) :=
    fun t x x' hne he => by
    rw [(hq x).2.1, (hq x').2.1] at he ⊢
    obtain ⟨hd, -⟩ := hPlay _ _ _ hne he
    obtain ⟨-, hlt⟩ := hPlay _ _ _ hne.symm he.symm
    have := segDepth_le_two x
    have := segDepth_le_two x'
    simp only [d, sweepBlock]
    exact ⟨by omega, fun h => hlt (by omega)⟩
  have hQ' : LayerPath d (pictureStrands n) (sweepStrands n) := layerPath_sweepStrands
  have hQ : LayerPath d (sweepStrands n) (pictureStrands n) := hQ'.symm
  obtain ⟨D', hD', hval⟩ := hR.exists_labelsMoved hθ (pageFactor X sl) d hA hS
    (A₁ := seamBoundary colS) (place := fanPlace n) (place₁ := fun x => (seamPlace n x).2) rfl
    (congrArg range (funext hend)) (fun x => ⟨(hq x).1, fun t => by
      rw [(hq x).2.2, (hx x).2.2.1]
      exact one_pos, hR1 x, by
      rw [(hq x).2.2, sub_self, Filter.EventuallyEq.fderiv_eq (f := id) (by
        filter_upwards [hP.isOpen.mem_nhds (hx x).1] with y hy using hP.zero y hy), fderiv_id]
      rfl⟩)
    hfront hl mem_sweepStrands hr
    (fun x => by rw [pictureStrands_eq_seamRow]; exact Stages.mem_seamRow x) hQ D fun p hp => by
      obtain ⟨z, hz, hpz⟩ := hD p hp
      exact hpz ▸ ⟨_, (hread z hz).1, (hread z hz).2⟩
  refine ⟨R 1, D', fun z hz => ?_, fun z hz => ?_, hD', fun hw hs => ?_⟩
  · rw [← (hread z hz).2, (hRP 1 _ (hread z hz).1).1, sub_self, hP.zero _ (hread z hz).1]
  · exact hR.contDiffAt 1 ⟨_, hread z hz⟩
  have eX : (fanBoundary (pageFactor X sl) id).colWord.map signedObj =
      (sweepStrands n).map (labelLetter (pageFactor X sl)) := by
    rw [colWord_fanBoundary_id, List.map_map]
    rfl
  have eY : (seamBoundary colS).colWord.map signedObj =
      (pictureStrands n).map (labelLetter (pageFactor X sl)) := by
    rw [hw, List.map_map]
    rfl
  have einv : layerMap (labelLetter (pageFactor X sl)) hQ' ≫
      layerMap (labelLetter (pageFactor X sl)) hQ = 𝟙 _ :=
    (layerMap_trans _ hQ' hQ (LayerPath.refl _)).trans (layerMap_refl _ _)
  have einv' : layerMap (labelLetter (pageFactor X sl)) hQ ≫
      layerMap (labelLetter (pageFactor X sl)) hQ' = 𝟙 _ :=
    (layerMap_trans _ hQ hQ' (LayerPath.refl _)).trans (layerMap_refl _ _)
  -- conjugation backwards
  have key : ∀ {a b : C} (v : a ⟶ a) (v' : b ⟶ b) (r : a ⟶ b) (q : b ⟶ a),
      q ≫ r = 𝟙 _ → r ≫ q = 𝟙 _ → v ≫ r = r ≫ v' → v' ≫ q = q ≫ v := by
    intro a b v v' r q hqr hrq hv
    calc v' ≫ q = q ≫ (r ≫ v') ≫ q := by simp [reassoc_of% hqr]
      _ = q ≫ v := by rw [← hv, Category.assoc, hrq, Category.comp_id]
  have hconj := key _ _ _ (layerMap (labelLetter (pageFactor X sl)) hQ') einv einv' (hval eX eY)
  have fin : ∀ {a a₁ b b₁ c c₁ : C} (i : a ≅ a₁) (j : b ≅ b₁) (v : a ⟶ a) (v' : b ⟶ b)
      (q : b₁ ⟶ a₁) (p : c = b₁) (p' : a₁ = c₁) (i' : a ≅ c₁) (j' : b ≅ c),
      i'.hom = i.hom ≫ eqToHom p' → j'.hom = j.hom ≫ eqToHom p.symm →
      (j.inv ≫ v' ≫ j.hom) ≫ q = q ≫ i.inv ≫ v ≫ i.hom →
      (j'.inv ≫ v' ≫ j'.hom) ≫ eqToHom p ≫ q ≫ eqToHom p' =
        (eqToHom p ≫ q ≫ eqToHom p') ≫ i'.inv ≫ v ≫ i'.hom := by
    intro a a₁ b b₁ c c₁ i j v v' q p p' i' j' hi hj h
    subst p p'
    obtain rfl : i' = i := Iso.ext (by simpa using hi)
    obtain rfl : j' = j := Iso.ext (by simpa using hj)
    simpa using h
  have e' : (rowWord X sl).map signedObj =
      (pictureStrands n).map (labelLetter (pageFactor X sl)) := by
    rw [List.map_map]
    rfl
  rw [sweepMap_eq X sl hQ' e']
  refine fin _ _ _ _ _ (listObj_eq_of_map_eq e') _ _ _ ?_ ?_ hconj <;>
    simp [signedIso]

end Moved

end FieldTheoryResults.Orbifold

end
