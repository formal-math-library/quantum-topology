import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.FiniteTypeFoundations.QTangleIntegral.Presents
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.SurgeryExamples
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.SmallLinks
import Canon.Lemmas.Tangle.Family
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.LevelWords
import Canon.Lemmas.Tangle.MorseWordStandard

/-!
# The unknotted bottom arc as a q-tangle diagram

The half circle over the bottom face with framing zero has the diagram with one maximum as its
picture, seen as a diagram of a bottom-top tangle of type `(0, 1)` without a link.

## Main definitions

* `LMOExamples.bottomArcDiagram`: this diagram.
* `LMOExamples.halfArc`, `LMOExamples.arcJet`: the half circle and its points with velocities.
-/

noncomputable section

namespace FiniteTypeFoundations.LMOExamples

open Set
open scoped Real

/-- The maximum as a diagram of a bottom arc without a link, with the word `(+-)` below. -/
def bottomArcDiagram : QTangleDecomposition (ArcIndex 0 1 ⊕ Fin 0) where
  levels := QTangleExamples.capArc.levels
  top := 1
  bottom := .of false * .of true
  joins := rfl
  closed := fun _ => false
  walk := fun _ => [(1, 1), (1, 0)]
  walk_nodup := by decide
  covers := by unfold ExistsUnique; decide
  walk_ne_nil := by decide
  walk_arc := by decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- The half circle over the bottom face with framing zero. -/
abbrev halfArc : FramedTangleB 1 0 :=
  twistedArcTangle 0

/-- The point of the half circle at a parameter, with its velocity. -/
def arcJet (t : ℝ) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  ((1 + Real.cos (π * t) / 4, 0, Real.sin (π * t) / 4),
    (-(Real.sin (π * t) * π / 4), 0, Real.cos (π * t) * π / 4))

theorem arcJet_eq (i : Fin 1) (t : ℝ) :
    (halfArc.arc i t, deriv (halfArc.arc i) t) = arcJet t :=
  Prod.ext rfl (hasDerivAt_halfCircleCurve t).deriv

theorem mem_jets_arc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : arcJet t ∈ halfArc.jets :=
  Or.inl ⟨0, t, ht, (arcJet_eq 0 t).symm⟩

theorem exists_eq_arcJet {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ halfArc.jets) :
    ∃ t ∈ Icc (0 : ℝ) 1, j = arcJet t := by
  rcases hj with ⟨i, t, ht, rfl⟩ | ⟨c, -⟩
  · exact ⟨t, ht, arcJet_eq i t⟩
  · exact c.elim0

/-- The sine of the parameter at a point of given height, and the square of the cosine. -/
theorem sin_cos_arcJet {t z : ℝ} (h : (arcJet t).1.2.2 = z) :
    Real.sin (π * t) = 4 * z ∧ Real.cos (π * t) ^ 2 = 1 - (4 * z) ^ 2 := by
  have hs : Real.sin (π * t) = 4 * z := by simp only [arcJet] at h; linarith
  exact ⟨hs, by rw [← hs, Real.cos_sq']⟩

/-- Away from the top of the half circle the levels are regular. -/
theorem regular_arc {z : ℝ} (hz : z ≠ 1 / 4) (hz' : 0 ≤ z) :
    ∃ l, halfArc.IsLevelWord 0 halfArc.width z l := by
  refine halfArc.exists_isLevelWord_of_alone fun j hj hjz => ?_
  obtain ⟨t, -, rfl⟩ := exists_eq_arcJet hj
  refine ⟨fun h0 => ?_, fun j' hj' hp => ?_⟩
  · have h : Real.cos (π * t) = 0 := by simpa [arcJet, Real.pi_ne_zero] using h0
    obtain ⟨-, hc⟩ := sin_cos_arcJet hjz
    exact hz (by nlinarith)
  · obtain ⟨s, -, rfl⟩ := exists_eq_arcJet hj'
    simp only [TangleB.proj, arcJet, Prod.mk.injEq] at hp ⊢
    exact ⟨hp.1, trivial, hp.2⟩

/-- Above the top of the half circle there is nothing. -/
theorem isLevelWord_above {z : ℝ} (hz : 1 / 4 < z) : halfArc.IsLevelWord 0 halfArc.width z [] := by
  refine ⟨halfArc.isClearLevel_zero_width z, [], fun j => ⟨fun h => absurd h List.not_mem_nil,
    fun h => ?_⟩, List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil, rfl⟩
  obtain ⟨t, -, rfl⟩ := exists_eq_arcJet h.1
  have := sin_cos_arcJet h.2.1
  nlinarith [Real.sin_le_one (π * t)]

theorem sin_cos_five_sixths :
    Real.sin (π * (5 / 6)) = 1 / 2 ∧ Real.cos (π * (5 / 6)) = -(√3 / 2) := by
  rw [show π * (5 / 6) = π - π / 6 by ring, Real.sin_pi_sub, Real.cos_pi_sub,
    Real.sin_pi_div_six, Real.cos_pi_div_six]
  exact ⟨rfl, rfl⟩

theorem sin_cos_one_sixth :
    Real.sin (π * (1 / 6)) = 1 / 2 ∧ Real.cos (π * (1 / 6)) = √3 / 2 := by
  rw [show π * (1 / 6) = π / 6 by ring]
  exact ⟨Real.sin_pi_div_six, Real.cos_pi_div_six⟩

/-- A point at height `1/8` is that of parameter `1/6` or that of parameter `5/6`. -/
theorem eq_of_height {t : ℝ} (h : (arcJet t).1.2.2 = 1 / 8) :
    arcJet t = arcJet (5 / 6) ∨ arcJet t = arcJet (1 / 6) := by
  obtain ⟨hs, hc⟩ := sin_cos_arcJet h
  obtain ⟨hs5, hc5⟩ := sin_cos_five_sixths
  obtain ⟨hs1, hc1⟩ := sin_cos_one_sixth
  have hs' : Real.sin (π * t) = 1 / 2 := by linarith
  have : Real.cos (π * t) ^ 2 = (√3 / 2) ^ 2 := by
    rw [hc, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with e | e
  · right; simp only [arcJet, hs', hs1, hc1, e]
  · left; simp only [arcJet, hs', hs5, hc5, e]

/-- Half way up, the left point runs downwards and the right one upwards. -/
theorem isLevelWord_middle : halfArc.IsLevelWord 0 halfArc.width (1 / 8) [true, false] := by
  obtain ⟨hs5, hc5⟩ := sin_cos_five_sixths
  obtain ⟨hs1, hc1⟩ := sin_cos_one_sixth
  have hsqrt : (0 : ℝ) < √3 := by positivity
  refine ⟨halfArc.isClearLevel_zero_width _, [arcJet (5 / 6), arcJet (1 / 6)], fun j => ?_, ?_, ?_,
    ?_⟩
  · constructor
    · intro hj
      rcases List.mem_pair.1 hj with rfl | rfl
      all_goals
        refine ⟨mem_jets_arc ⟨by norm_num, by norm_num⟩, ?_,
          (halfArc.toTangleB.fst_mem_Ioo_of_mem_jets (mem_jets_arc ⟨by norm_num, by norm_num⟩)).1,
          (halfArc.toTangleB.fst_mem_Ioo_of_mem_jets (mem_jets_arc ⟨by norm_num, by norm_num⟩)).2⟩
        simp only [arcJet, hs1, hs5]; norm_num
    · rintro ⟨hj, hz, -, -⟩
      obtain ⟨t, -, rfl⟩ := exists_eq_arcJet hj
      exact List.mem_pair.2 (eq_of_height hz)
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, arcJet, hc1, hc5]
    linarith
  · intro j hj
    have h1 : Real.cos (π * (1 / 6)) ≠ 0 := by rw [hc1]; positivity
    have h5 : Real.cos (π * (5 / 6)) ≠ 0 := by rw [hc5]; simp
    rcases List.mem_pair.1 hj with rfl | rfl
    · exact div_ne_zero (mul_ne_zero h5 Real.pi_ne_zero) four_ne_zero
    · exact div_ne_zero (mul_ne_zero h1 Real.pi_ne_zero) four_ne_zero
  · have h5 : Real.cos (π * (5 / 6)) * π / 4 < 0 := by rw [hc5]; nlinarith [Real.pi_pos]
    have h1 : ¬ Real.cos (π * (1 / 6)) * π / 4 < 0 := by rw [hc1]; nlinarith [Real.pi_pos]
    simp only [TangleB.jetSigns, List.map_cons, List.map_nil, arcJet, decide_eq_true h5,
      decide_eq_false h1]

/-- The window around the top reads as one maximum, passed from right to left. -/
theorem window_top : halfArc.IsWordIn 0 halfArc.width (1 / 8) 1 [] [⟨[], .cap false, []⟩] := by
  refine ⟨[1 / 4], [[⟨[], .cap false, []⟩]], List.pairwise_singleton _ _, fun z hz => ?_,
    List.Forall₂.cons ?_ List.Forall₂.nil, rfl, fun z hz hz' =>
      ⟨regular_arc (fun e => hz' (List.mem_singleton.2 e)) (by linarith [hz.1]),
        fun _ hm => absurd hm List.not_mem_nil⟩⟩
  · rw [List.mem_singleton.1 hz]; norm_num
  refine TangleB.isItemAt_nil_iff.2
    ⟨_, ⟨halfArc.isClearLevel_zero_width _, 1, one_pos, one_lt_two, ?_, ?_, ?_⟩, rfl⟩
  · have hd : deriv (halfArc.arc 0) (1 / 2) = (-(π / 4), 0, 0) := by
      rw [show deriv (halfArc.arc 0) (1 / 2) = _ from (hasDerivAt_halfCircleCurve (1 / 2)).deriv,
        show π * (1 / 2) = π / 2 by ring]
      simp
    have hp : halfArc.arc 0 (1 / 2) = (1, 0, 1 / 4) := by
      show halfCircleCurve (1 / 2) = _
      unfold halfCircleCurve
      rw [show π * (1 / 2) = π / 2 by ring]
      simp
    have h2 : iteratedDeriv 2 (fun τ => (halfArc.arc 0 τ).2.2) (1 / 2) = -(π ^ 2 / 4) := by
      have h1 : deriv (fun τ => (halfArc.arc 0 τ).2.2) = fun τ => Real.cos (π * τ) * π / 4 := by
        funext τ
        exact (((hasDerivAt_id τ).const_mul π).sin.div_const 4).deriv.trans (by simp)
      rw [iteratedDeriv_succ', iteratedDeriv_one, h1]
      refine ((((hasDerivAt_id (1 / 2 : ℝ)).const_mul π).cos.mul_const π).div_const 4).deriv.trans ?_
      simp [show π * 2⁻¹ = π / 2 by ring]
      ring
    refine ⟨Sum.inl 0, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_,
      fun j hj hq => ?_⟩
    · show TangleB.proj (halfArc.arc 0 (1 / 2)) = _
      rw [hp]; rfl
    · show (deriv (halfArc.arc 0) (1 / 2)).2.2 = 0
      rw [hd]
    · show iteratedDeriv 2 (fun τ => (halfArc.arc 0 τ).2.2) (1 / 2) < 0
      rw [h2]; nlinarith [Real.pi_pos]
    · show (deriv (halfArc.arc 0) (1 / 2)).1 ≠ 0
      rw [hd]; simp [Real.pi_ne_zero]
    · show _ ↔ 0 < (deriv (halfArc.arc 0) (1 / 2)).1
      rw [hd]; simp [Real.pi_pos.le, div_nonneg]
    · obtain ⟨t, -, rfl⟩ := exists_eq_arcJet hj
      show _ = halfArc.arc 0 (1 / 2)
      rw [hp]
      simp only [TangleB.proj, arcJet, Prod.mk.injEq] at hq ⊢
      exact ⟨hq.1, trivial, hq.2⟩
  all_goals
    refine ⟨[], fun j => ⟨fun hj => absurd hj List.not_mem_nil, fun hj => ?_⟩, List.Pairwise.nil,
      fun _ hj => absurd hj List.not_mem_nil, rfl⟩
    obtain ⟨hj, hz, hl, hr⟩ := hj
    obtain ⟨t, -, rfl⟩ := exists_eq_arcJet hj
    obtain ⟨hs, hc⟩ := sin_cos_arcJet hz
    have : Real.cos (π * t) = 0 := by norm_num at hc; exact hc
    simp only [arcJet, this, zero_div, add_zero] at hl hr
    linarith

/-- The half circle with framing zero has the maximum as its picture. -/
theorem draws_bottomArc : bottomArcDiagram.Draws
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 0)) :
      ArcIndex 0 1 ⊕ Fin 0 ≃ Fin (0 + 1) ⊕ Fin 0) halfArc.toTangleB := by
  have hwin : ∀ a b : ℝ, 0 ≤ a → (b ≤ 1 / 8 ∨ 1 / 2 ≤ a) →
      halfArc.IsWordIn 0 halfArc.width a b [] [] := fun a b ha hab =>
    ⟨[], [], List.Pairwise.nil, by simp, List.Forall₂.nil, rfl, fun z hz _ =>
      ⟨regular_arc (by rcases hab with h | h <;> intro e <;> linarith [hz.1, hz.2])
        (by linarith [hz.1]), by simp⟩⟩
  refine ⟨by decide, fun j => if j = 0 then 1 else 1 / 8, fun j hj => ?_, ?_, ?_,
    hwin _ _ (by simp) (Or.inr (by norm_num)),
    hwin _ _ le_rfl (Or.inl (by simp [bottomArcDiagram, QTangleExamples.capArc])), fun j => ?_,
    fun j => ⟨?_, fun x i hi => ?_⟩⟩
  · obtain rfl : j = 0 := by
      have : j < 1 := hj
      omega
    norm_num
  · show (0 : ℝ) < if (1 : ℕ) = 0 then 1 else 1 / 8
    norm_num
  · show (if (0 : ℕ) = 0 then (1 : ℝ) else 1 / 8) < 2
    norm_num
  · obtain rfl : j = ⟨0, by decide⟩ := Subsingleton.elim (α := Fin 1) j _
    exact window_top
  · fin_cases j
    · exact isLevelWord_above (show (1 / 4 : ℝ) < 1 by norm_num)
    · exact isLevelWord_middle
  · have hwalk : ∀ x, ∀ p ∈ bottomArcDiagram.walk x, p = (1, 1) ∨ p = (1, 0) := by decide
    obtain ⟨hs5, hc5⟩ := sin_cos_five_sixths
    obtain ⟨hs1, hc1⟩ := sin_cos_one_sixth
    have hsqrt : (0 : ℝ) < √3 := by positivity
    have hj : (j : ℕ) = 1 := by rcases hwalk x _ hi with h | h <;> exact congrArg Prod.fst h
    rw [hj]
    have hcomp : ∀ t, halfArc.comp ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 0))) x) t =
        (arcJet t).1 := by
      rcases x with (a | a) | c
      · exact a.elim0
      · exact fun _ => rfl
      · exact c.elim0
    have hdom : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ TangleB.familyDomain
        ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 0)) :
          ArcIndex 0 1 ⊕ Fin 0 ≃ Fin (0 + 1) ⊕ Fin 0) x) := by
      rcases x with (a | a) | c
      · exact a.elim0
      · exact fun _ ht => ht
      · exact c.elim0
    have hpt : ∀ {q}, q ∈ halfArc.carrier → q.2.2 = 1 / 8 →
        q = (arcJet (5 / 6)).1 ∨ q = (arcJet (1 / 6)).1 := by
      rintro q (hq | hq) hz
      · obtain ⟨k, t, -, rfl⟩ := mem_iUnion.1 hq
        exact (eq_of_height (t := t) hz).imp (congrArg Prod.fst) (congrArg Prod.fst)
      · exact (mem_iUnion.1 hq).elim fun k _ => k.elim0
    rcases hwalk x _ hi with h | h <;> obtain rfl : i = _ := congrArg Prod.snd h
    · refine ⟨1 / 6, hdom _ ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
      · rw [hcomp]; simp only [arcJet, hs1]; norm_num
      · rw [hcomp]
        refine Set.ncard_eq_one.2 ⟨(arcJet (5 / 6)).1,
          eq_singleton_iff_unique_mem.2 ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
        · exact Or.inl (mem_iUnion.2 ⟨0, 5 / 6, ⟨by norm_num, by norm_num⟩, rfl⟩)
        · simp only [arcJet, hs5]; norm_num
        · simp only [arcJet, hc1, hc5]; linarith
        · rintro q ⟨hq, hz, hlt⟩
          rcases hpt hq (by simpa using hz) with rfl | rfl
          · rfl
          · exact absurd hlt (lt_irrefl _)
    · refine ⟨5 / 6, hdom _ ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
      · rw [hcomp]; simp only [arcJet, hs5]; norm_num
      · rw [hcomp]
        refine (congrArg Set.ncard (eq_empty_of_forall_notMem ?_)).trans (Set.ncard_empty _)
        rintro q ⟨hq, hz, hlt⟩
        rcases hpt hq (by simpa using hz) with rfl | rfl
        · exact lt_irrefl _ hlt
        · simp only [arcJet, hc1, hc5] at hlt; linarith

/-- The half circle with framing zero, in blackboard framing, is presented by the maximum. -/
theorem presents_bottomArc : bottomArcDiagram.Presents
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 0)) :
      ArcIndex 0 1 ⊕ Fin 0 ≃ Fin (0 + 1) ⊕ Fin 0) halfArc := by
  refine ⟨_, _, ⟨fun i t _ => ?_, fun j => j.elim0⟩, draws_bottomArc,
    FramedTangleB.IsRescaling.refl _, fun _ => halfArc, FramedTangleB.isSmoothFamily_const _, ?_, ?_⟩
  · show halfCircleFrame 0 t = _
    simp [halfCircleFrame]
  all_goals exact ⟨fun _ t => t, fun j => j.elim0,
    ⟨rfl, rfl, fun _ => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun _ _ => rfl⟩, fun j => j.elim0⟩,
    fun _ _ _ => rfl, fun j => j.elim0⟩

end FiniteTypeFoundations.LMOExamples

end
