/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BendRows
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.LetterSlabs

/-!
# A band of blocks of moving points

In a band of heights the branches show moving points of the page, listed by blocks.  When the
points are in the order of the lists at both ends and who is in front where two are seen at one
place is read from depths for which a word of crossings of the blocks is layered, the band is the
braid of this word.  Its double points then keep away from both ends.

## Main definitions

* `RibbonGraphB.Diagram.branchFactors`: the factors of blocks of branches.

## Main results

* `RibbonGraphB.Diagram.IsCoveredBy.isRowOf_blocks`: a row of blocks.
* `RibbonGraphB.Diagram.hasBlockValue_braid_of_page`: the value of the band.
* `RibbonGraphB.Diagram.exists_window_between_rows`: a window strictly inside with its double
  points.
-/

open CategoryTheory MonoidalCategory Autonomous Set Filter
open scoped Topology
open TangleB.RibbonCat
open DefectTQFT.SurgeryHQFT.BendTransfer (PageScreen across)

universe v u

noncomputable section

namespace Autonomous

/-- A word of blocks expands by the lengths of the blocks alone. -/
theorem expandWord_map {L L' L₁ : Type*} (E : L₁ → List L) (g : L → L') :
    ∀ (w : List (ℕ × Bool)) (l : List L₁),
      expandWord (fun x => (E x).map g) w l = expandWord E w l
  | [], _ => rfl
  | s :: w, l => by
    have h : ∀ (i : ℕ) (l : List L₁),
        expandCross (fun x => (E x).map g) s.2 i l = expandCross E s.2 i l := by
      intro i
      induction i with
      | zero => intro l; rcases l with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> simp [expandCross]
      | succ i ih => intro l; cases l <;> simp [expandCross, ih]
    rw [expandWord, expandWord, expandWord_map E g w, h]

end Autonomous

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {X L₁ : Type*}

/-- The factors of the blocks of branches: their colours and directions. -/
abbrev branchFactors (β : X → Branch D) (E : L₁ → List X) (y : L₁) : List (C × Bool) :=
  (E y).map fun x => (D.colouring.ribbon (β x).ribbon, (β x).sign)

variable {β : X → Branch D} (E : L₁ → List X) {a b z : ℝ}

theorem flatMap'_branchFactors (V : List L₁) :
    flatMap' (branchFactors β E) V =
      (flatMap' E V).map fun x => (D.colouring.ribbon (β x).ribbon, (β x).sign) := by
  simp only [flatMap', List.map_flatMap]

/-- **The word of a row of blocks.** -/
theorem IsRowOf.word_blocks {V : List L₁} (hP : D.IsRowOf z (β ∘ (flatMap' E V).get)) :
    hP.row.word = flatMap' (branchFactors β E) V := by
  rw [hP.row_word, flatMap'_branchFactors]
  exact List.ext_getElem (by simp) fun i h h' => by simp

variable {S : PageScreen} {path : X → ℝ → ℂ}
  (hS : ∀ x, ∀ s ∈ Icc (β x).start (β x).stop, (β x).height s ∈ Icc a b →
    D.strand (β x).ribbon s = S.point (path x ((β x).height s)) ((β x).height s))
include hS

/-- **A row of blocks**: all points of the band, in the order of the lists. -/
theorem IsCoveredBy.isRowOf_blocks (h : D.IsCoveredBy a b β)
    (hspan : ∀ x, (β x).bottom < a ∧ b < (β x).top) (hz : z ∈ Icc a b) {V : List L₁}
    (hall : ∀ x, x ∈ flatMap' E V)
    (hord : (flatMap' E V).Pairwise fun x y => across (path x z) < across (path y z)) :
    D.IsRowOf z (β ∘ (flatMap' E V).get) :=
  h.isRowOf_of_page hS hspan hz
    (fun x => let ⟨i, hi, e⟩ := List.mem_iff_getElem.1 (hall x); ⟨⟨i, hi⟩, e⟩)
    fun i j hij => List.pairwise_iff_getElem.1 hord i j i.2 j.2 hij

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ}

/-- **The value of a band of blocks of moving points**: a word on the blocks whose expansion is
layered for depths of the points by which of two seen at one place the lower has the smaller. -/
theorem hasBlockValue_braid_of_page (h : D.IsCoveredBy a b β)
    (hspan : ∀ x, (β x).bottom < a ∧ b < (β x).top) (hlt : a < b)
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc a b)
    {V V' : List L₁} {w : List (ℕ × Bool)} (hw : braidList w V = V') {d : X → ℕ}
    (hl : IsLayered d (expandWord E w V) (flatMap' E V) = true)
    (hP : D.IsRowOf a (β ∘ (flatMap' E V).get)) (hQ : D.IsRowOf b (β ∘ (flatMap' E V').get))
    (hfront : ∀ t ∈ Icc a b, ∀ x y, across (path x t) = across (path y t) →
      (path x t).im < (path y t).im → d x < d y) :
    HasBlockValue hθ D W L (branchFactors β E) hP.row hQ.row
      (braidTo (fun y => listObj signedObj (branchFactors β E y)) w hw) := by
  have hofFn : ∀ U : List L₁, List.ofFn (flatMap' E U).get = flatMap' E U :=
    fun U => List.ofFn_get _
  have hw' : braidList (expandWord E w V) (List.ofFn (flatMap' E V).get) =
      List.ofFn (flatMap' E V').get := by
    rw [hofFn, hofFn, braidList_expandWord, hw]
  have hv := hasSlabValue_braid_of_page (hθ := hθ) (W := W) (Lv := L) (d := d) hS hP hQ hlt hc
    (h.deriv_height_ne_zero_of_span hspan) hw' (by rw [hofFn]; exact hl) hfront
  have e : expandWord (branchFactors β E) w V = expandWord E w V := expandWord_map _ _ w V
  have hy : braidList (expandWord E w V) hP.row.word = hQ.row.word :=
    hP.braidList_word_of_labels hQ hw'
  refine HasBlockValue.of_braid (hP.word_blocks E) hw (e ▸ hy) ?_
  have key : ∀ {w₁ w₂ : List (ℕ × Bool)} (_ : w₁ = w₂) (h₁ : braidList w₁ hP.row.word = hQ.row.word)
      (h₂ : braidList w₂ hP.row.word = hQ.row.word),
      braidTo signedObj w₁ h₁ = braidTo signedObj w₂ h₂ := by
    rintro w₁ _ rfl h₁ h₂
    rfl
  rw [key e _ hy]
  exact hv

omit hS [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- **The double points between two rows are in a window strictly between them** when nothing
there is horizontal. -/
theorem exists_window_between_rows (hlt : a < b) (P Q : D.Row) (hP : P.height = a)
    (hQ : Q.height = b) (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc a b →
      (deriv (D.strand r) s).2.2 ≠ 0) :
    ∃ w : ℝ × ℝ, a < w.1 ∧ w.1 < w.2 ∧ w.2 < b ∧ ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ s' ∈ Icc (0 : ℝ) 1, (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
        (D.strand r s).2.2 ∈ Icc a b → (D.strand r s).2.2 ∈ Ioo w.1 w.2 := by
  have hc : ∀ r, Continuous fun s => (D.strand r s).2 :=
    fun r => (D.strand_contDiff r).continuous.snd
  -- near a double pass there is no other where the height is monotone
  have hloc : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc a b →
      ∀ᶠ q : ℝ × ℝ in 𝓝 (s, s), (D.strand r q.1).2 = (D.strand r q.2).2 → q.1 = q.2 := by
    intro r s hs hz
    have hH : ContDiffAt ℝ 1 (fun x => (D.strand r x).2.2) s :=
      (((D.strand_contDiff r).of_le (by norm_cast)).snd.snd).contDiffAt
    have hd : HasDerivAt (fun x => (D.strand r x).2.2) (deriv (D.strand r) s).2.2 s :=
      (hasFDerivAt_snd.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s
        ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt) :)
    have hpos := abs_pos.2 (hmono r s hs hz)
    have hst := hH.hasStrictDerivAt' hd one_ne_zero
    filter_upwards [(hasStrictFDerivAt_iff_isLittleO.1 hst).def (half_pos hpos)] with q hq e
    rw [congrArg Prod.snd e, sub_self, zero_sub, norm_neg, Real.norm_eq_abs,
      Real.norm_eq_abs] at hq
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, abs_mul] at hq
    exact sub_eq_zero.1 (abs_eq_zero.1 (by nlinarith [abs_nonneg (q.1 - q.2)]))
  -- so the double points form a closed set of heights
  let K : Fin D.graph.ribbons → Fin D.graph.ribbons → Set (ℝ × ℝ) := fun r r' =>
    {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧ (D.strand r q.1).2 = (D.strand r' q.2).2 ∧
      (D.strand r q.1).2.2 ∈ Icc a b ∧ (r = r' → q.1 ≠ q.2)}
  set M := ⋃ p : Fin D.graph.ribbons × Fin D.graph.ribbons,
    (fun q : ℝ × ℝ => (D.strand p.1 q.1).2.2) '' K p.1 p.2
  have hK : ∀ r r', IsClosed (K r r') := by
    intro r r'
    refine isClosed_of_closure_subset fun q hq => ?_
    have hsub : closure (K r r') ⊆ {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧
        (D.strand r q.1).2 = (D.strand r' q.2).2 ∧ (D.strand r q.1).2.2 ∈ Icc a b} :=
      closure_minimal (fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩)
        ((isClosed_Icc.preimage continuous_fst).inter ((isClosed_Icc.preimage continuous_snd).inter
          ((isClosed_eq ((hc r).comp continuous_fst) ((hc r').comp continuous_snd)).inter
            (isClosed_Icc.preimage ((hc r).snd.comp continuous_fst)))))
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hsub hq
    refine ⟨h₁, h₂, h₃, h₄, ?_⟩
    rintro rfl e
    obtain ⟨x, y⟩ := q
    obtain rfl : x = y := e
    obtain ⟨p, hp, hpK⟩ := mem_closure_iff_nhds.1 hq _ (hloc r x h₁ h₄)
    exact hpK.2.2.2.2 rfl (hp hpK.2.2.1)
  have hM : IsClosed M := isClosed_iUnion_of_finite fun p => by
    refine (IsCompact.image ?_ ((hc p.1).snd.comp continuous_fst)).isClosed
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (hK _ _)
      fun q hq => ⟨hq.1, hq.2.1⟩
  have hend : ∀ R : D.Row, R.height ∉ M := by
    intro R hR
    simp only [M, mem_iUnion, mem_image] at hR
    obtain ⟨⟨r, r'⟩, ⟨s, s'⟩, ⟨hs, hs', e, -, hne⟩, ez⟩ := hR
    obtain ⟨i, rfl, rfl⟩ := R.isRow.all r s hs ez
    obtain ⟨j, rfl, rfl⟩ := R.isRow.all r' s' hs' ((congrArg Prod.snd e).symm.trans ez)
    obtain rfl := R.isRow.ordered.injective (congrArg Prod.fst e)
    exact hne rfl rfl
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (hM.isOpen_compl.mem_nhds (hP ▸ hend P))
  obtain ⟨δ', hδ', hb'⟩ := Metric.mem_nhds_iff.1 (hM.isOpen_compl.mem_nhds (hQ ▸ hend Q))
  set c := min (min δ δ' / 2) ((b - a) / 3)
  have hc₀ : 0 < c := lt_min (half_pos (lt_min hδ hδ')) (by linarith)
  have hc₁ : c < δ ∧ c < δ' := by
    have := min_le_left (min δ δ' / 2) ((b - a) / 3)
    constructor <;> linarith [min_le_left δ δ', min_le_right δ δ', lt_min hδ hδ']
  have hc₂ : c ≤ (b - a) / 3 := min_le_right _ _
  refine ⟨(a + c, b - c), by dsimp only; linarith, by dsimp only; linarith,
    by dsimp only; linarith, fun r r' s hs s' hs' e hne hz => ?_⟩
  have hzM : (D.strand r s).2.2 ∈ M := mem_iUnion.2 ⟨(r, r'), (s, s'),
    ⟨hs, hs', e, hz, fun h h' => hne (Prod.ext h h')⟩, rfl⟩
  by_contra hcon
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hcon
  dsimp only at hcon
  rcases hcon with h' | h'
  · exact hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1]) hzM
  · exact hb' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.2]) hzM

end RibbonGraphB.Diagram

end
