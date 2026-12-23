/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookDegrees

/-!
# The degrees of the slits at the stages of an open book

The halves of the slits are on the binding and stand still, so at every stage the side of a
triangle along a slit has the degree of the first row: one below and the label of the component
of its strand above.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.bookDegree_slit`: the degree along a slit.
-/

open Set
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open TetraSystem Stages
open Model (Vertex frame position centres)

variable {n : ℕ}

/-- A point of a slit is on one slit only. -/
theorem eq_of_frame_small {c : Fin n → ℂ} (hc : Model.IsCentres c) {z : ℂ} {j m : Fin n}
    (hj : ‖frame (c j) z‖ ≤ 1 / 20) (hm : ‖frame (c m) z‖ ≤ 1 / 20) : j = m := by
  by_contra hne
  rw [Model.norm_frame] at hj hm
  have h := hc.apart j m hne
  have := norm_sub_le_norm_sub_add_norm_sub (c j) z (c m)
  rw [norm_sub_rev (c j) z] at this
  linarith

/-- The point of a side of an ordered triangle. -/
theorem point_edgeCurve {N : ℕ} (T : Fin N → Ordered (Vertex n)) (p : Vertex n → ℂ) (i : Fin N)
    (a b : Fin 3) (s : unitInterval) :
    Model.point p (fun j => anticlockwise (T j)) i
        (stdSimplex.map (turnover (T i).2) (edgeCurve a b s)) =
      (1 - (s : ℝ)) • p ((T i).1 a) + (s : ℝ) • p ((T i).1 b) := by
  rw [Model.point, Model.sum_map_smul (turnover (T i).2) (edgeCurve a b s)
    fun l => p (anticlockwise (T i) l)]
  simp only [anticlockwise_turnover]
  exact sum_edgeCurve _ a b s

/-- **Two tables at one depth give a slit the same points** on the same side. -/
theorem stage_slit_eq {w : List (Fin (n - 1) × Bool)} {N N' : ℕ} {r : ℝ}
    {T : Fin N → Ordered (Vertex n)} {T' : Fin N' → Ordered (Vertex n)}
    (h : IsStage (centres w r) T) (h' : IsStage (centres w r) T') {i : Fin N} {i' : Fin N'}
    {a b a' b' : Fin 3} {j : Fin n} (ha : (T i).1 a = .leftEnd j) (hb : (T i).1 b = .rightEnd j)
    (ha' : (T' i').1 a' = .leftEnd j) (hb' : (T' i').1 b' = .rightEnd j)
    (hside : Model.side (fun l => anticlockwise (T l)) i j =
      Model.side (fun l => anticlockwise (T' l)) i' j) (s : unitInterval) :
    Model.stage h i (stdSimplex.map (turnover (T i).2) (edgeCurve a b s)) =
      Model.stage h' i' (stdSimplex.map (turnover (T' i').2) (edgeCurve a' b' s)) := by
  refine Subtype.ext ?_
  show Model.stagePoint w (fun l => anticlockwise (T l)) r i _ =
    Model.stagePoint w (fun l => anticlockwise (T' l)) r i' _
  rw [Model.stagePoint, Model.stagePoint, Model.lift,
    Model.lift, point_edgeCurve T, point_edgeCurve T', ha, hb, ha', hb']
  refine congrArg (fun z => turnInv w r (Model.straighten n z))
    ((Model.push_eq_push_iff h.isCentres _ _ _ _).2 ⟨rfl, fun m him hre => ?_⟩)
  set z := (1 - (s : ℝ)) • position (centres w r) (.leftEnd j) +
    (s : ℝ) • position (centres w r) (.rightEnd j)
  have hzj : frame (centres w r j) z = (((s : ℝ) * 2 - 1) / 20 : ℝ) := by
    rw [frame, div_eq_iff Model.slitDir_ne_zero]
    simp [z, position, Complex.real_smul]
    ring
  obtain rfl : j = m := by
    refine eq_of_frame_small h.isCentres (z := z) ?_ ?_
    · rw [hzj, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [s.2.1, s.2.2]
    · rw [show frame (centres w r m) z = ((frame (centres w r m) z).re : ℂ) from
        Complex.ext rfl (by simpa using him), Complex.norm_real, Real.norm_eq_abs]
      exact hre.le
  exact hside

namespace Presentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} (P : Presentation φ w t d o g)
  {C : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h) {ρ : PathDegree M G}
  (hρ : P.IsRowLabelled ρ t d)

include hρ in
/-- **Along a slit the degree is one below and the label above**, at every stage. -/
theorem bookDegree_slit : ∀ {k : ℕ}, k ≤ (bookFlips w).length →
    ∀ (i : Fin (4 * (n + 1))) (a b : Fin 3) (j : Fin n),
      (after (rowTable n) ((bookFlips w).take k) i).1 a = .leftEnd j →
      (after (rowTable n) ((bookFlips w).take k) i).1 b = .rightEnd j →
      P.bookDegree hh ρ k i a b =
        if Model.side (fun l => anticlockwise (after (rowTable n) ((bookFlips w).take k) l)) i j
        then d (ReshetikhinTuraev.Component.mk w j) else 1
  | 0, _, i, a, b, j, ha, hb => by
    obtain ⟨y, rfl⟩ := (number n).surjective i
    rw [List.take_zero, after_nil] at ha hb ⊢
    rw [bookDegree_zero]
    simp only [rowTable, rowStage, Equiv.symm_apply_apply, Function.comp_apply] at ha hb
    rcases y with ⟨m, β⟩ | ⟨m, β⟩ | β
    · cases β
      · fin_cases a <;> fin_cases b <;>
          simp [row, rowClockwise, turnover, Equiv.swap_apply_def] at ha hb
        subst ha
        rw [if_neg]
        · exact hρ.lower m
        · rw [Model.side, decide_eq_true_iff]
          rintro ⟨l, h₁, h₂⟩
          fin_cases l <;> simp [anticlockwise_rowTable, rowStage, row] at h₁ h₂
      · fin_cases a <;> fin_cases b <;>
          simp [row, rowClockwise, turnover] at ha hb
        subst ha
        rw [if_pos]
        · exact hρ.upper m
        · exact decide_eq_true ⟨2, by simp [anticlockwise_rowTable, rowStage, row],
            by simp [anticlockwise_rowTable, rowStage, row]⟩
    · have h₁ : gapLeft m ≠ Vertex.leftEnd j := by rw [gapLeft]; split_ifs <;> simp
      have h₂ : gapRight m ≠ Vertex.rightEnd j := by rw [gapRight]; split_ifs <;> simp
      have h₃ : gapRight m = Vertex.leftEnd j → gapLeft m ≠ Vertex.rightEnd j := by
        rw [gapLeft, gapRight]
        intro e e'
        split_ifs at e e'
        have e₁ : m.val = j.val := congrArg Fin.val (Vertex.leftEnd.inj e)
        have e₂ := congrArg Fin.val (Vertex.rightEnd.inj e')
        have e₃ : m.val ≠ 0 := fun h₀ => ‹¬m = 0› (Fin.ext h₀)
        rw [Fin.val_pred] at e₂
        omega
      cases β <;> fin_cases a <;> fin_cases b <;>
        simp [row, rowClockwise, turnover, Equiv.swap_apply_def, h₁, h₂] at ha hb <;>
        exact absurd hb (h₃ ha)
    · cases β <;> fin_cases a <;>
        simp [row, rowClockwise, turnover, Equiv.swap_apply_def] at ha
  | k + 1, hk, i, a, b, j, ha, hb => by
    set T := after (rowTable n) ((bookFlips w).take k)
    set T' := after (rowTable n) ((bookFlips w).take (k + 1))
    have hk' : k ≤ (bookFlips w).length := Nat.le_of_succ_le hk
    -- a triangle of the stage before on the same side
    obtain ⟨i₀, q, hside, hl, hr, -⟩ := ((bookSchedule w).isStage_end hk').exists_slit_point j
      (Model.side (fun l => anticlockwise (T' l)) i j) (x := 0) (by norm_num)
    obtain ⟨la, hla, -⟩ := Model.exists_corner (v := Vertex.leftEnd j) (by rw [hl]; norm_num)
    obtain ⟨lb, hlb, -⟩ := Model.exists_corner (v := Vertex.rightEnd j) (by rw [hr]; norm_num)
    set a₀ := turnover (T i₀).2 la
    set b₀ := turnover (T i₀).2 lb
    have ha₀ : (T i₀).1 a₀ = .leftEnd j := hla
    have hb₀ : (T i₀).1 b₀ = .rightEnd j := hlb
    have e : P.bookDegree hh ρ (k + 1) i a b = P.bookDegree hh ρ k i₀ a₀ b₀ := by
      refine ρ.deg_eq_of_apply_eq _ _ fun s => ?_
      have htri : (bookSchedule w).tri (k + 1) i (edgeCurve a b s) =
          (bookSchedule w).tri k i₀ (edgeCurve a₀ b₀ s) := by
        refine (((bookSchedule w).isFixedIsotopy_motion (k + 1)).bijective 1).1 ?_
        show (bookSchedule w).motion _ (1, _) = (bookSchedule w).motion _ (1, _)
        rw [(bookSchedule w).motion_tri hk, (bookSchedule w).motion_succ_tri hk']
        exact stage_slit_eq _ _ ha hb ha₀ hb₀ hside.symm s
      show P.bookMap (_, _) = P.bookMap (_, _)
      show P.bookMap ((bookSchedule w).tri (k + 1) i (edgeCurve a b s), _) =
        P.bookMap ((bookSchedule w).tri k i₀ (edgeCurve a₀ b₀ s), _)
      rw [htri]
      refine P.isBookMap_bookMap.collapse _ ?_ _ _
      have h := (bookSchedule w).isStage_start hk'
      rw [← ((bookSchedule w).isFixedIsotopy_motion k).mem_innerPage_iff 1,
        (bookSchedule w).motion_tri hk', ← Model.isBound_iff_notMem h]
      refine Or.inr ⟨j, ?_⟩
      show _ + _ = _
      rw [weight_edgeCurve T, weight_edgeCurve T, ha₀, hb₀]
      have hsum := (stdSimplexHomeomorphUnitInterval.symm s).2.2
      rw [Fin.sum_univ_two] at hsum
      simp only [↓reduceIte, reduceCtorEq, add_zero, zero_add]
      exact hsum
    rw [e, bookDegree_slit hk' i₀ a₀ b₀ j ha₀ hb₀, hside]

end Presentation

end DefectTQFT.SurgeryHQFT.OpenBook

end
