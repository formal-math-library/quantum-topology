/-
A window from two profiles over an affine square.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.SquareArcs

/-!
# The window of a saddle square

Two drawings that are profile curves over an affine square, one of two arcs across it and one of
two arcs that turn back, with the same ends, and that follow one another outside it, have the
square as a window.

## Main results

* `Diagram.RawPD.ComplexDrawing.IsProfileDrawing.exists_window`.
-/

open Set Filter ComplexCurve
open scoped Topology

noncomputable section

namespace Diagram.RawPD.ComplexDrawing

/-- A profile with two zeros inside, negative exactly between them, is positive at both ends. -/
theorem end_pos_of_cut {γ : ℝ → ℝ} {q₁ q₂ : ℝ} (h1 : -1 < q₁) (h12 : q₁ < q₂) (h2 : q₂ < 1)
    (hγ : ∀ q ∈ Icc (-1 : ℝ) 1, (γ q < 0 ↔ q₁ < q ∧ q < q₂) ∧ (γ q = 0 ↔ q = q₁ ∨ q = q₂))
    (q : Fin 4) : 0 < γ (levelSign q) := by
  obtain ⟨hneg, hzero⟩ := hγ _ (levelSign_mem q)
  refine lt_of_le_of_ne (not_lt.1 fun hn => ?_) fun he => ?_
  · obtain ⟨a, b⟩ := hneg.1 hn
    rcases levelSign_cases q with e | e <;> rw [e] at a b <;> linarith
  · rcases hzero.1 he.symm with a | a <;> rcases levelSign_cases q with e | e <;>
      rw [e] at a <;> linarith

namespace IsProfileDrawing

variable {P P' : RawPD} {o : P.Orientation} {o' : P'.Orientation} {k k' : ℕ}
  {A : P.ComplexDrawing o k} {B : P'.ComplexDrawing o' k'} {c : ℂ} {L : (ℝ × ℝ) ≃L[ℝ] ℂ}
  {γ γ' : ℝ → ℝ}

/-- The ports are on the frontier of the square. -/
theorem port_mem_frontier (h : A.IsProfileDrawing c L γ) (hpos : ∀ q, 0 < γ (levelSign q))
    (q : Fin 4) : squarePort c L γ q ∈ frontier (squareImage c L) := by
  rw [squarePort_eq]
  obtain ⟨hz, hs⟩ := h.mem_of_sqrt (levelSign_mem q) (hpos q).le (sideSign_cases q)
  exact (h.mem_frontier_iff hz ((h.mem_iff _ hz).1 hs)).2 (levelSign_cases q).symm

/-- The middles of the sides are on the frontier and differ from the ports, which differ from one
another, and the sides between the ports are connected to them. -/
theorem frontier_sides (h : A.IsProfileDrawing c L γ) (hpos : ∀ q, 0 < γ (levelSign q)) :
    Function.Injective (squarePort c L γ) ∧
      (∀ q, squareMid c L q ∈ frontier (squareImage c L)) ∧
      (∀ q q', squareMid c L q ≠ squarePort c L γ q') ∧
      ∀ x ∈ frontier (squareImage c L), (∀ q, x ≠ squarePort c L γ q) → ∃ q, ∃ S : Set ℂ,
        IsPreconnected S ∧ S ⊆ frontier (squareImage c L) ∧ (∀ q', squarePort c L γ q' ∉ S) ∧
          x ∈ S ∧ squareMid c L q ∈ S := by
  set sb := Real.sqrt (γ (-1)) with hsb
  set st := Real.sqrt (γ 1) with hst
  have hb0 : 0 < sb := Real.sqrt_pos.2 (by simpa [levelSign] using hpos 0)
  have ht0 : 0 < st := Real.sqrt_pos.2 (by simpa [levelSign] using hpos 2)
  have hb1 : sb < 1 := h.sqrt_lt_one (by norm_num)
  have ht1 : st < 1 := h.sqrt_lt_one (by norm_num)
  set Ψ := squareMap c L
  have hfr : ∀ z ∈ unitBox, (z.1 = -1 ∨ z.1 = 1 ∨ z.2 = -1 ∨ z.2 = 1) →
      Ψ z ∈ frontier (squareImage c L) := fun z hz hside => by
    rw [squareImage, ← (squareMap c L).image_frontier]
    refine ⟨z, ⟨subset_closure hz, fun hn => ?_⟩, rfl⟩
    rw [interior_unitBox] at hn
    rcases hside with e | e | e | e <;> linarith [hn.1.1, hn.1.2, hn.2.1, hn.2.2]
  have hne : ∀ z : ℝ × ℝ, (z ≠ (-sb, -1) ∧ z ≠ (sb, -1) ∧ z ≠ (st, 1) ∧ z ≠ (-st, 1)) →
      ∀ q, Ψ z ≠ squarePort c L γ q := fun z ⟨a, b, d, e⟩ q hq => by
    have := Ψ.injective hq
    fin_cases q <;> first | exact a this | exact b this | exact d this | exact e this
  refine ⟨fun a b he => ?_, fun q => ?_, fun q => ?_, fun x hx hxp => ?_⟩
  · have he' := Ψ.injective he
    fin_cases a <;> fin_cases b <;> simp [← hsb, ← hst] at he' ⊢ <;> linarith
  · fin_cases q <;> exact hfr _ ⟨by norm_num, by norm_num⟩ (by norm_num)
  · fin_cases q <;> refine hne _ ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;>
      simp only [Prod.ext_iff] at e <;> simp at e <;>
      linarith
  rw [squareImage, ← (squareMap c L).image_frontier] at hx
  obtain ⟨z, ⟨hz, hzi⟩, rfl⟩ := hx
  rw [show closure unitBox = unitBox from (isClosed_Icc.prod isClosed_Icc).closure_eq] at hz
  rw [interior_unitBox] at hzi
  -- the four sides between the ports
  have piece : ∀ (q : Fin 4) (T : Set (ℝ × ℝ)), IsPreconnected T → T ⊆ unitBox →
      (∀ w ∈ T, (w.1 = -1 ∨ w.1 = 1 ∨ w.2 = -1 ∨ w.2 = 1) ∧
        (w ≠ (-sb, -1) ∧ w ≠ (sb, -1) ∧ w ≠ (st, 1) ∧ w ≠ (-st, 1))) → z ∈ T →
      (![(0, -1), (1, 0), (0, 1), (-1, 0)] : Fin 4 → ℝ × ℝ) q ∈ T →
      ∃ q, ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ frontier (squareImage c L) ∧
        (∀ q', squarePort c L γ q' ∉ S) ∧ Ψ z ∈ S ∧ squareMid c L q ∈ S := by
    intro q T hT hsub hgood hzT hwT
    refine ⟨q, Ψ '' T, hT.image _ Ψ.continuous.continuousOn, ?_, ?_, ⟨z, hzT, rfl⟩, ⟨_, hwT, rfl⟩⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hfr w (hsub hw) (hgood w hw).1
    · rintro q' ⟨w, hw, he⟩
      exact hne w (hgood w hw).2 q' he
  have hgoodPt : ∀ {a b : ℝ}, z = (a, b) → ∀ q, (a, b) ≠
      (![(-sb, -1), (sb, -1), (st, 1), (-st, 1)] q : ℝ × ℝ) :=
    fun {a b} he q e => hxp q (congrArg Ψ (he.trans e))
  obtain ⟨x, y⟩ := z
  have p0 := hgoodPt rfl 0
  have p1 := hgoodPt rfl 1
  have p2 := hgoodPt rfl 2
  have p3 := hgoodPt rfl 3
  simp at p0 p1 p2 p3
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := hz
  simp only at hx0 hx1 hy0 hy1
  have hside : x = -1 ∨ x = 1 ∨ y = -1 ∨ y = 1 := by
    by_contra hc
    push Not at hc
    exact hzi ⟨⟨lt_of_le_of_ne hx0 hc.1.symm, lt_of_le_of_ne hx1 hc.2.1⟩,
      lt_of_le_of_ne hy0 hc.2.2.1.symm, lt_of_le_of_ne hy1 hc.2.2.2⟩
  -- the side pieces
  set T₁ : Set (ℝ × ℝ) := (fun r => (1, r)) '' Icc (-1) 1 ∪
    ((fun r => (r, -1)) '' Ioc sb 1 ∪ (fun r => (r, 1)) '' Ioc st 1) with hT₁
  set T₃ : Set (ℝ × ℝ) := (fun r => (-1, r)) '' Icc (-1) 1 ∪
    ((fun r => (r, -1)) '' Ico (-1) (-sb) ∪ (fun r => (r, 1)) '' Ico (-1) (-st)) with hT₃
  have hcon : ∀ (a : ℝ) (I J : Set ℝ), IsPreconnected I → IsPreconnected J → a ∈ I → a ∈ J →
      IsPreconnected ((fun r => (a, r)) '' Icc (-1 : ℝ) 1 ∪
        ((fun r => (r, (-1 : ℝ))) '' I ∪ (fun r => (r, (1 : ℝ))) '' J)) :=
            fun a I J hI hJ haI haJ =>
      by
    rw [← union_assoc]
    refine IsPreconnected.union (a, 1) (.inl ⟨1, by norm_num, rfl⟩) ⟨a, haJ, rfl⟩
      (IsPreconnected.union (a, -1) ⟨-1, by norm_num, rfl⟩ ⟨a, haI, rfl⟩ ?_ ?_) ?_
    · exact isPreconnected_Icc.image _ (Continuous.continuousOn (by fun_prop))
    · exact hI.image _ (Continuous.continuousOn (by fun_prop))
    · exact hJ.image _ (Continuous.continuousOn (by fun_prop))
  have hT₁' : IsPreconnected T₁ := hcon 1 _ _ isPreconnected_Ioc isPreconnected_Ioc
    ⟨hb1, le_rfl⟩ ⟨ht1, le_rfl⟩
  have hT₃' : IsPreconnected T₃ := hcon (-1) _ _ isPreconnected_Ico isPreconnected_Ico
    ⟨le_rfl, by linarith⟩ ⟨le_rfl, by linarith⟩
  have g₁ : T₁ ⊆ unitBox ∧ ∀ w ∈ T₁, (w.1 = -1 ∨ w.1 = 1 ∨ w.2 = -1 ∨ w.2 = 1) ∧
      (w ≠ (-sb, -1) ∧ w ≠ (sb, -1) ∧ w ≠ (st, 1) ∧ w ≠ (-st, 1)) := by
    refine ⟨?_, ?_⟩ <;> rintro _ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    iterate 3 exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, by norm_num; try exact hr⟩
    all_goals refine ⟨by simp, ?_⟩
    all_goals simp only [ne_eq, Prod.mk.injEq, not_and]
    all_goals refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> intro e' <;> linarith [hr.1, hr.2]
  have g₃ : T₃ ⊆ unitBox ∧ ∀ w ∈ T₃, (w.1 = -1 ∨ w.1 = 1 ∨ w.2 = -1 ∨ w.2 = 1) ∧
      (w ≠ (-sb, -1) ∧ w ≠ (sb, -1) ∧ w ≠ (st, 1) ∧ w ≠ (-st, 1)) := by
    refine ⟨?_, ?_⟩ <;> rintro _ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    iterate 3 exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, by norm_num; try exact hr⟩
    all_goals refine ⟨by simp, ?_⟩
    all_goals simp only [ne_eq, Prod.mk.injEq, not_and]
    all_goals refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> intro e' <;> linarith [hr.1, hr.2]
  have m₁ : ((1 : ℝ), (0 : ℝ)) ∈ T₁ := .inl ⟨0, by norm_num, rfl⟩
  have m₃ : ((-1 : ℝ), (0 : ℝ)) ∈ T₃ := .inl ⟨0, by norm_num, rfl⟩
  rcases hside with rfl | rfl | rfl | rfl
  · exact piece 3 T₃ hT₃' g₃.1 g₃.2 (.inl ⟨y, ⟨hy0, hy1⟩, rfl⟩) m₃
  · exact piece 1 T₁ hT₁' g₁.1 g₁.2 (.inl ⟨y, ⟨hy0, hy1⟩, rfl⟩) m₁
  all_goals rcases le_total 0 x with hx' | hx'
  · rcases lt_or_gt_of_ne fun hxe => p1 hxe rfl with hlt | hgt
    · refine piece 0 ((fun r => (r, -1)) '' Ioo (-sb) sb) (isPreconnected_Ioo.image _
        (Continuous.continuousOn (by fun_prop))) ?_ ?_ ⟨x, ⟨by linarith, hlt⟩, rfl⟩
        ⟨0, ⟨by linarith, hb0⟩, rfl⟩ <;> rintro _ ⟨r, hr, rfl⟩
      · exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, by norm_num⟩
      · refine ⟨by simp, ?_⟩
        simp only [ne_eq, Prod.mk.injEq, not_and]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> intro e' <;> linarith [hr.1, hr.2]
    · exact piece 1 T₁ hT₁' g₁.1 g₁.2 (.inr (.inl ⟨x, ⟨hgt, hx1⟩, rfl⟩)) m₁
  · rcases lt_or_gt_of_ne fun hxe => p0 hxe rfl with hlt | hgt
    · exact piece 3 T₃ hT₃' g₃.1 g₃.2 (.inr (.inl ⟨x, ⟨hx0, hlt⟩, rfl⟩)) m₃
    · refine piece 0 ((fun r => (r, -1)) '' Ioo (-sb) sb) (isPreconnected_Ioo.image _
        (Continuous.continuousOn (by fun_prop))) ?_ ?_ ⟨x, ⟨hgt, by linarith⟩, rfl⟩
        ⟨0, ⟨by linarith, hb0⟩, rfl⟩ <;> rintro _ ⟨r, hr, rfl⟩
      · exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, by norm_num⟩
      · refine ⟨by simp, ?_⟩
        simp only [ne_eq, Prod.mk.injEq, not_and]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> intro e' <;> linarith [hr.1, hr.2]
  · rcases lt_or_gt_of_ne fun hxe => p2 hxe rfl with hlt | hgt
    · refine piece 2 ((fun r => (r, 1)) '' Ioo (-st) st) (isPreconnected_Ioo.image _
        (Continuous.continuousOn (by fun_prop))) ?_ ?_ ⟨x, ⟨by linarith, hlt⟩, rfl⟩
        ⟨0, ⟨by linarith, ht0⟩, rfl⟩ <;> rintro _ ⟨r, hr, rfl⟩
      · exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, by norm_num⟩
      · refine ⟨by simp, ?_⟩
        simp only [ne_eq, Prod.mk.injEq, not_and]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> intro e' <;> linarith [hr.1, hr.2]
    · exact piece 1 T₁ hT₁' g₁.1 g₁.2 (.inr (.inr ⟨x, ⟨hgt, hx1⟩, rfl⟩)) m₁
  · rcases lt_or_gt_of_ne fun hxe => p3 hxe rfl with hlt | hgt
    · exact piece 3 T₃ hT₃' g₃.1 g₃.2 (.inr (.inr ⟨x, ⟨hx0, hlt⟩, rfl⟩)) m₃
    · refine piece 2 ((fun r => (r, 1)) '' Ioo (-st) st) (isPreconnected_Ioo.image _
        (Continuous.continuousOn (by fun_prop))) ?_ ?_ ⟨x, ⟨hgt, by linarith⟩, rfl⟩
        ⟨0, ⟨by linarith, ht0⟩, rfl⟩ <;> rintro _ ⟨r, hr, rfl⟩
      · exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, by norm_num⟩
      · refine ⟨by simp, ?_⟩
        simp only [ne_eq, Prod.mk.injEq, not_and]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> intro e' <;> linarith [hr.1, hr.2]

/-- Two drawings with profiles over a square that differ by a saddle and follow one another
outside it have a window there. -/
theorem exists_window (hA : A.IsProfileDrawing c L γ) (hB : B.IsProfileDrawing c L γ')
    (hd : 0 < cross (L (1, 0)) (L (0, 1)))
    (hends : ∀ q, γ' (levelSign q) = γ (levelSign q))
    (hshape : ((∀ q ∈ Icc (-1 : ℝ) 1, 0 < γ q) ∧ ∃ q₁ q₂, -1 < q₁ ∧ q₁ < q₂ ∧ q₂ < 1 ∧
        ∀ q ∈ Icc (-1 : ℝ) 1, (γ' q < 0 ↔ q₁ < q ∧ q < q₂) ∧ (γ' q = 0 ↔ q = q₁ ∨ q = q₂)) ∨
      ((∃ q₁ q₂, -1 < q₁ ∧ q₁ < q₂ ∧ q₂ < 1 ∧
        ∀ q ∈ Icc (-1 : ℝ) 1, (γ q < 0 ↔ q₁ < q ∧ q < q₂) ∧ (γ q = 0 ↔ q = q₁ ∨ q = q₂)) ∧
        ∀ q ∈ Icc (-1 : ℝ) 1, 0 < γ' q))
    (hF : A.Follows B (squareImage c L)) (hF' : B.Follows A (squareImage c L))
    (e : P.Crossing ≃ P'.Crossing) (turn : P.Crossing → ZMod 4)
    (hdart : ∀ c i, o'.out (e c, i + turn c) = o.out (c, i) ∧
      B.point (e c, i + turn c) = A.point (c, i) ∧
      ∃ r : ℝ, 0 < r ∧ B.dir (e c, i + turn c) = r * A.dir (c, i)) :
    ∃ W : A.Window B, W.crossing = e ∧ W.turn = turn := by
  have hport : squarePort c L γ' = squarePort c L γ := funext fun q => by
    rw [squarePort_eq, squarePort_eq, hends]
  have hpos : ∀ q, 0 < γ (levelSign q) := fun q => by
    rcases hshape with ⟨h, -⟩ | ⟨⟨q₁, q₂, h1, h12, h2, hγ⟩, -⟩
    · exact h _ (levelSign_mem q)
    · exact end_pos_of_cut h1 h12 h2 hγ q
  obtain ⟨hinj, hmid, hmidne, hcover⟩ := frontier_sides hA hpos
  have hpf := port_mem_frontier hA hpos
  have hK : IsCompact (squareImage c L) :=
    (isCompact_Icc.prod isCompact_Icc).image (squareMap c L).continuous
  suffices key : ∃ (j : Fin 4) (out out' : Fin 4 → Bool)
      (h : A.ArcsIn (squareImage c L) (fun q => squarePort c L γ (q + j))
        (fun q => squareMid c L (q + j)) out ![3, 2, 1, 0])
      (h' : B.ArcsIn (squareImage c L) (fun q => squarePort c L γ (q + j))
        (fun q => squareMid c L (q + j)) out' ![1, 0, 3, 2]), h.LeavesAtEnds ∧ h'.LeavesAtEnds by
    obtain ⟨j, out, out', h, h', hl, hl'⟩ := key
    obtain rfl := hF.out_eq hF' h hl h' hl' fun q => (hpf (q + j)).2
    exact ⟨
      { set := squareImage c L
        port := fun q => squarePort c L γ (q + j)
        mid := fun q => squareMid c L (q + j)
        out := out'
        isCompact := hK
        port_injective := fun a b he => add_right_cancel (hinj he)
        port_mem := fun q => hpf _
        mid_mem := fun q => hmid _
        mid_ne := fun q q' => hmidne _ _
        frontier_cover := fun x hx hxp => by
          obtain ⟨q, S, hS, hsub, hno, hxS, hqS⟩ := hcover x hx fun q => by
            simpa using hxp (q - j)
          exact ⟨q - j, S, hS, hsub, fun q' => hno _, hxS, by simpa using hqS⟩
        first := h
        second := h'
        follows := hF
        follows' := hF'
        crossing := e
        turn := turn
        out_dart := fun c i => (hdart c i).1
        point_dart := fun c i => (hdart c i).2.1
        dir_dart := fun c i => (hdart c i).2.2 }, rfl, rfl⟩
  rcases hshape with ⟨hthru, q₁, q₂, h1, h12, h2, hγ⟩ | ⟨⟨q₁, q₂, h1, h12, h2, hγ⟩, hthru⟩
  · obtain ⟨out, h, hl⟩ := hA.exists_arcsIn_through hd hthru
    obtain ⟨out', h', hl'⟩ := hB.exists_arcsIn_cut hd h1 h12 h2 hγ
    revert h' hl'
    rw [hport]
    intro h' hl'
    refine ⟨0, out, out', ?_⟩
    rw [show (fun q => squarePort c L γ (q + 0)) = squarePort c L γ from
        funext fun q => by rw [add_zero],
      show (fun q => squareMid c L (q + 0)) = squareMid c L from funext fun q => by rw [add_zero]]
    exact ⟨h, h', hl, hl'⟩
  · obtain ⟨out, h, hl⟩ := hA.exists_arcsIn_cut hd h1 h12 h2 hγ
    obtain ⟨out', h', hl'⟩ := hB.exists_arcsIn_through hd hthru
    revert h' hl'
    rw [hport]
    intro h' hl'
    have e₁ : (fun q : Fin 4 => (![1, 0, 3, 2] : Fin 4 → Fin 4) (q + 1) - 1) = ![3, 2, 1, 0] := by
      decide
    have e₂ : (fun q : Fin 4 => (![3, 2, 1, 0] : Fin 4 → Fin 4) (q + 1) - 1) = ![1, 0, 3, 2] := by
      decide
    have hr : ∃ r' : A.ArcsIn (squareImage c L) (fun q => squarePort c L γ (q + 1))
        (fun q => squareMid c L (q + 1)) (fun q => out (q + 1)) ![3, 2, 1, 0],
        r'.LeavesAtEnds := by
      rw [← e₁]
      exact ⟨_, ArcsIn.leavesAtEnds_rotate hl⟩
    have hr' : ∃ r' : B.ArcsIn (squareImage c L) (fun q => squarePort c L γ (q + 1))
        (fun q => squareMid c L (q + 1)) (fun q => out' (q + 1)) ![1, 0, 3, 2],
        r'.LeavesAtEnds := by
      rw [← e₂]
      exact ⟨_, ArcsIn.leavesAtEnds_rotate hl'⟩
    obtain ⟨r₁, hr₁⟩ := hr
    obtain ⟨r₂, hr₂⟩ := hr'
    exact ⟨1, _, _, r₁, r₂, hr₁, hr₂⟩

end IsProfileDrawing

end Diagram.RawPD.ComplexDrawing

end
