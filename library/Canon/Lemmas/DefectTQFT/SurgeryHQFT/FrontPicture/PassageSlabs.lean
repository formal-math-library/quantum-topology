/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.FRS.Sketch.DepthFraming
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.PassagePieces
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Rows

/-!
# The value of a front picture cut into slabs

A front picture whose framings turn at most once through the back along each ribbon has the value
of the same picture framed towards the viewer, so it has the slab value between its bottom and its
top.  When double points are only in windows strictly between consecutive levels, the slab values
between consecutive levels compose to this value.

## Main results

* `RibbonGraphB.Diagram.HasSlabValue.of_shape`: slab values see no framings.
* `RibbonGraphB.Diagram.presentedVal_eq_of_hasSlabValue_passage`: the value with passages.
* `RibbonGraphB.Diagram.forall_windows_notMem`, `RibbonGraphB.Diagram.exists_window_of_slabs`:
  the conditions on windows from those of the slabs.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The row in the picture with other framings. -/
def Row.reframed {D D' : Diagram A B} {f : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ}
    (hD' : D'.shape = Shape.mk D.graph D.colouring D.strand f D.plaque) (P : D.Row) :
    (D'.ofShape _ hD').Row where
  height := P.height
  card := P.card
  ribbon := P.ribbon
  time := P.time
  isRow := ⟨P.isRow.mem, P.isRow.height, P.isRow.ordered, P.isRow.all⟩

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ}

/-- **Slab values see no framings.** -/
theorem HasSlabValue.of_shape {D D' : Diagram A B} {f : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ}
    (hD' : D'.shape = Shape.mk D.graph D.colouring D.strand f D.plaque) {W : Finset (ℝ × ℝ)}
    {L : Set ℝ} {P Q : D.Row} {g : listObj signedObj P.word ⟶ listObj signedObj Q.word}
    (h : HasSlabValue hθ D W L P Q g) :
    HasSlabValue hθ (D'.ofShape _ hD') W L (P.reframed hD') (Q.reframed hD') g := by
  intro γ E hS X Y hX hY T hT
  have hS' : D.IsSlicing W L γ E :=
    ⟨⟨hS.push.contDiff_weight, hS.push.contDiff_slide, hS.push.weight_mem, hS.push.weight_pos,
      hS.push.tsupport_subset, hS.push.slope⟩, hS.shape_eq, hS.front, fun R hR => by
      obtain ⟨hc, X', hX'⟩ := hS.rows (R.reframed hD') hR
      exact ⟨hc, X', hX'.centred, hX'.section_eq, hX'.word_eq, hX'.places⟩⟩
  exact h γ E hS' X Y ⟨hX.centred, hX.section_eq, hX.word_eq, hX.places⟩
    ⟨hY.centred, hY.section_eq, hY.word_eq, hY.places⟩ T hT

/-- **The value of a front picture with passages of the framings**: along each ribbon the framing
is in front where it is seen along the ribbon, but for one passage through the back that returns
on its side; then the slab value between the bottom and the top is the value of the picture. -/
theorem presentedVal_eq_of_hasSlabValue_passage {D : Diagram A B} (hD : D.IsFrontPicture)
    (hA : A.IsCentred) (hB : B.IsCentred) {W : Finset (ℝ × ℝ)} {L : Set ℝ}
    (hpass : ∀ r, IsInFront (D.strand r) (D.framing r) ∨ HasPassage (D.strand r) (D.framing r))
    (hdouble : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
        ∃ w ∈ W, (D.strand r s).2.2 ∈ Ioo w.1 w.2)
    (hL : L.Finite) (hL01 : L ⊆ Ioo 0 1) (hLW : ∀ z ∈ L, ∀ w ∈ W, z ∉ Icc w.1 w.2)
    (hreg : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ L → (deriv (D.strand r) s).2.2 ≠ 0)
    (hcoupon : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ L) {P Q : D.Row}
    (hP : P.height = 0) (hQ : Q.height = 1)
    {g : listObj signedObj P.word ⟶ listObj signedObj Q.word}
    (hg : HasSlabValue hθ D W L P Q g) :
    ∃ (eA : A.colWord = P.word) (eB : B.colWord = Q.word),
      D.presentedVal hθ hA hB = A.evalObjIso.hom ≫ ((castIso signedObj eA).hom ≫ g ≫
        (castIso signedObj eB).inv) ≫ B.evalObjIso.inv := by
  obtain ⟨D', hD'⟩ := hD.exists_frontDiagram hA hB
  have hval := DefectTQFT.FRS.presentedVal_eq_of_depthPassage hθ hA hB hD' hD.annular
    (fun c q hq v => hD.fderiv_plaque_fst c hq v) hpass
  set D₁ := D'.ofShape _ hD'
  have h₁ : D₁.IsFrontPicture := ⟨hD.annular, hD.upright, hD.immersed, hD.avoids⟩
  have hfront : D₁.IsFramedToViewer := isFramedToViewer_of_viewerPart_pos fun r s hs => by
    have hne : (deriv (D.strand r) s).2 ≠ 0 := hD.immersed r s hs
    show 0 < viewerPart (deriv (D.strand r) s) (1, 0, 0)
    simp only [viewerPart, zero_mul, one_mul, mul_zero, add_zero, sub_zero]
    rcases (not_and_or.1 fun h => hne (Prod.ext h.1 h.2) :
      (deriv (D.strand r) s).2.1 ≠ 0 ∨ (deriv (D.strand r) s).2.2 ≠ 0) with h | h
    · exact add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero h)
  obtain ⟨eA, eB, e⟩ := presentedVal_eq_of_hasSlabValue h₁ hA hB hfront hdouble hL hL01 hLW hreg
    hcoupon (P := P.reframed hD') (Q := Q.reframed hD') hP hQ (hg.of_shape hD')
  refine ⟨eA, eB, ?_⟩
  rw [hval, ← D'.ofShape_eq _ hD']
  exact e

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- Windows strictly between consecutive levels meet no level. -/
theorem forall_windows_notMem {m : ℕ} {h : ℕ → ℝ} (hh : ∀ j < m, h j < h (j + 1))
    {W : Fin m → Finset (ℝ × ℝ)}
    (hW : ∀ j : Fin m, ∀ w ∈ W j, Icc w.1 w.2 ⊆ Ioo (h j) (h (j + 1))) {i : ℕ} (hi : i ≤ m)
    {w : ℝ × ℝ} (hw : w ∈ Finset.univ.biUnion W) : h i ∉ Icc w.1 w.2 := by
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hw
  have mono : MonotoneOn h (Iic m) :=
    (strictMonoOn_of_lt_add_one ordConnected_Iic
      fun a _ _ ha => hh a (Nat.lt_of_succ_le ha)).monotoneOn
  intro hx
  obtain ⟨h₁, h₂⟩ := hW j w hj hx
  rcases Nat.lt_or_ge j.1 i with hji | hji
  · exact h₂.not_ge (mono (Nat.succ_le_of_lt j.isLt) hi hji)
  · exact h₁.not_ge (mono hi j.isLt.le hji)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- Double points in the windows of their slabs are in the windows of all. -/
theorem exists_window_of_slabs {D : Diagram A B} {m : ℕ} {h : ℕ → ℝ} (h₀ : h 0 ≤ 0)
    (h₁ : 1 ≤ h m) {W : Fin m → Finset (ℝ × ℝ)}
    (hW : ∀ j : Fin m, ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
        (D.strand r s).2.2 ∈ Icc (h j) (h (j + 1)) →
          ∃ w ∈ W j, (D.strand r s).2.2 ∈ Ioo w.1 w.2)
    (hmem : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc (0 : ℝ) 1) {r r'} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e : (D.strand r s).2 = (D.strand r' s').2) (hne : (r, s) ≠ (r', s')) :
    ∃ w ∈ Finset.univ.biUnion W, (D.strand r s).2.2 ∈ Ioo w.1 w.2 := by
  classical
  obtain ⟨z₀, z₁⟩ := hmem r s hs
  have hex : ∃ j, j < m ∧ (D.strand r s).2.2 ∈ Icc (h j) (h (j + 1)) := by
    by_contra! hno
    have : ∀ j ≤ m, h j ≤ (D.strand r s).2.2 := fun j => by
      induction j with
      | zero => exact fun _ => h₀.trans z₀
      | succ j ih => exact fun hj => le_of_not_ge fun hle => hno j hj ⟨ih (by omega), hle⟩
    rcases m.eq_zero_or_pos with rfl | hm
    · linarith
    · have h' := this m le_rfl
      exact hno (m - 1) (by omega) ⟨this _ (by omega), by
        rw [Nat.sub_add_cancel hm]
        linarith⟩
  obtain ⟨j, hj, hin⟩ := hex
  obtain ⟨w, hw, hz⟩ := hW ⟨j, hj⟩ r r' s hs s' hs' e hne hin
  exact ⟨w, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hw⟩, hz⟩

end RibbonGraphB.Diagram

end
