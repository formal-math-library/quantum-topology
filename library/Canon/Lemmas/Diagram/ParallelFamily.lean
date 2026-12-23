/-
The grid of the parallels of a plane diagram of a link.
-/
import Canon.Lemmas.Diagram.ParallelCrossing
import Canon.Lemmas.Diagram.ParallelGrid
import Canon.Lemmas.Diagram.ParallelSeparated
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneLift

/-!
# The parallels of a plane diagram of a link

The parallels of the curves of a plane diagram at small levels meet only near the crossings of
the diagram, where those of the two branches form a grid.  This is the statement for a knot
diagram, `Diagram.IsParallelGrid`, extended to any number of components: the two branches may lie
on different components.

## Main definitions and results

* `Diagram.PlaneDiagram.IsCrossingParam`: two parameter points over a crossing.
* `Diagram.IsFamilyGrid`: the grid of the parallels of all components.
* `Diagram.PlaneDiagram.exists_isFamilyGrid`: a plane diagram with continuous periodic heights
  that separate the two branches at every crossing has such a grid.
-/

open scoped ContDiff

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- The parameter `a` of the component `i` and the parameter `b` of the component `j` are the two
parameters of a crossing. -/
def IsCrossingParam (D : PlaneDiagram n) (i j : Fin n) (a b : ℝ) : Prop :=
  D i a = D j b ∧ ¬ SameParam i j a b

/-- The two parameters of a crossing may be exchanged. -/
theorem IsCrossingParam.symm {D : PlaneDiagram n} {i j : Fin n} {a b : ℝ}
    (h : D.IsCrossingParam i j a b) : D.IsCrossingParam j i b a :=
  ⟨h.1.symm, fun h' => h.2 h'.symm⟩

/-- Two parameters of crossings with the same branch have the same second branch, up to the
period. -/
theorem IsCrossingParam.sameParam {D : PlaneDiagram n} {i j j' : Fin n} {a b b' : ℝ}
    (h : D.IsCrossingParam i j a b) (h' : D.IsCrossingParam i j' a b') : SameParam j j' b b' := by
  rcases D.no_triple h.1.symm h'.1 with h1 | h1 | h1
  · exact absurd h1.symm h.2
  · exact absurd h1 h'.2
  · exact h1

end PlaneDiagram

/-- **The grid of the parallels of a plane diagram.**  For the plane diagram `D`, the heights
`z i`, the bound `ε` for the levels and the radius `δ` of the windows: the parameters of the
crossings on one component are `3δ` apart; the parallels at the levels `|s| ≤ ε` are immersed;
two of them meet exactly once in the windows around the two parameters of a crossing, with the
sign of the crossing, in the order of the levels, and the heights order them as at the crossing;
and they have no other common points. -/
structure IsFamilyGrid {n : ℕ} (D : PlaneDiagram n) (z : Fin n → ℝ → ℝ) (ε δ : ℝ) : Prop where
  ε_pos : 0 < ε
  δ_pos : 0 < δ
  separated : ∀ i j j' a b a' b', D.IsCrossingParam i j a b → D.IsCrossingParam i j' a' b' →
    a ≠ a' → 3 * δ ≤ |a - a'|
  deriv_ne_zero : ∀ i s t, |s| ≤ ε → deriv (parallel (D i) s) t ≠ 0
  existsUnique : ∀ i j a b, D.IsCrossingParam i j a b → ∀ s s', |s| ≤ ε → |s'| ≤ ε →
    ∃! q : ℝ × ℝ, |q.1 - a| < δ ∧ |q.2 - b| < δ ∧ parallel (D i) s q.1 = parallel (D j) s' q.2
  complete : ∀ i j s s' t t', |s| ≤ ε → |s'| ≤ ε → parallel (D i) s t = parallel (D j) s' t' →
    (s = s' ∧ SameParam i j t t') ∨
      ∃ a b, D.IsCrossingParam i j a b ∧ |t - a| < δ ∧ |t' - b| < δ
  planeDet_pos : ∀ i j a b, D.IsCrossingParam i j a b → ∀ s s' t t', |s| ≤ ε → |s'| ≤ ε →
    |t - a| < δ → |t' - b| < δ →
    0 < planeDet (deriv (parallel (D i) s) t) (deriv (parallel (D j) s') t') *
      planeDet (deriv (D i) a) (deriv (D j) b)
  monotone : ∀ i j a b, D.IsCrossingParam i j a b → ∀ s s₁ s₂ t₁ t₁' t₂ t₂', |s| ≤ ε → |s₁| ≤ ε →
    |s₂| ≤ ε → |t₁ - a| < δ → |t₁' - b| < δ → |t₂ - a| < δ → |t₂' - b| < δ →
    parallel (D i) s t₁ = parallel (D j) s₁ t₁' → parallel (D i) s t₂ = parallel (D j) s₂ t₂' →
    s₁ < s₂ → 0 < (t₁ - t₂) * planeDet (deriv (D i) a) (deriv (D j) b)
  height : ∀ i j a b, D.IsCrossingParam i j a b → ∀ t t', |t - a| < δ → |t' - b| < δ →
    (z i t < z j t' ↔ z i a < z j b)

/-- Parallels of two closed plane curves at small levels meet only near the common points of the
curves. -/
theorem exists_pos_parallel_separated_pair {γ η : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ ∞ γ) (hη : ContDiff ℝ ∞ η) (hγp : Function.Periodic γ (2 * Real.pi))
    (hηp : Function.Periodic η (2 * Real.pi)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ s s' t t', |s| ≤ ε → |s'| ≤ ε → parallel γ s t = parallel η s' t' →
      ∃ a b, γ a = η b ∧ |t - a| < δ ∧ |t' - b| < δ := by
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hcγ : Continuous fun p : ℝ × ℝ => parallel γ p.2 p.1 :=
    (contDiff_parallel hγ).continuous.comp continuous_swap
  have hcη : Continuous fun p : ℝ × ℝ => parallel η p.2 p.1 :=
    (contDiff_parallel hη).continuous.comp continuous_swap
  set R : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {q | ∃ a b, γ a = η b ∧ |q.1.1 - a| < δ ∧ |q.2.1 - b| < δ} with hR
  have hRo : IsOpen R := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨a, b, hab, h1, h2⟩
    have hNo : IsOpen {q' : (ℝ × ℝ) × (ℝ × ℝ) | |q'.1.1 - a| < δ ∧ |q'.2.1 - b| < δ} :=
      (isOpen_lt ((continuous_fst.comp continuous_fst).sub continuous_const).abs
        continuous_const).inter
        (isOpen_lt ((continuous_fst.comp continuous_snd).sub continuous_const).abs continuous_const)
    exact Filter.mem_of_superset (hNo.mem_nhds ⟨h1, h2⟩) fun q' hq' => ⟨a, b, hab, hq'⟩
  obtain ⟨ε₀, hε₀, hmain⟩ := NormalBand.exists_pos_forall_mem_of_isCompact
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-1 : ℝ) 1))
    (h := fun y : ℝ × ℝ => |y.2|) continuous_snd.abs
    (S := {q | parallel γ q.1.2 q.1.1 = parallel η q.2.2 q.2.1}) (R := R)
    (isClosed_eq (hcγ.comp continuous_fst) (hcη.comp continuous_snd)) hRo (by
      rintro ⟨t, s⟩ - ⟨t', s'⟩ - h hs hs'
      obtain rfl : s = 0 := abs_nonpos_iff.1 hs
      obtain rfl : s' = 0 := abs_nonpos_iff.1 hs'
      exact ⟨t, t', by simpa using h, by simpa using hδ, by simpa using hδ⟩)
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun s s' t t' hs hs' heq => ?_⟩
  have hmem : ∀ {u v : ℝ}, |v| ≤ min ε₀ 1 →
      ((toIcoMod hT 0 u, v) : ℝ × ℝ) ∈ Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-1 : ℝ) 1 := by
    intro u v hv
    have := toIcoMod_mem_Ico hT 0 u
    rw [zero_add] at this
    exact ⟨⟨this.1, this.2.le⟩, abs_le.1 (hv.trans (min_le_right _ _))⟩
  obtain ⟨a, b, hab, h1, h2⟩ := hmain _ (hmem (u := t) hs) _ (hmem (u := t') hs') (by
    show parallel γ s (toIcoMod hT 0 t) = parallel η s' (toIcoMod hT 0 t')
    rw [NormalBand.periodic_toIcoMod (parallel_periodic hγp s) hT,
      NormalBand.periodic_toIcoMod (parallel_periodic hηp s') hT]
    exact heq) (hs.trans (min_le_left _ _)) (hs'.trans (min_le_left _ _))
  refine ⟨a + toIcoDiv hT 0 t • (2 * Real.pi), b + toIcoDiv hT 0 t' • (2 * Real.pi),
    by rw [hγp.zsmul, hηp.zsmul]; exact hab, ?_, ?_⟩
  · rwa [← sub_sub, sub_right_comm, self_sub_toIcoDiv_zsmul]
  · rwa [← sub_sub, sub_right_comm, self_sub_toIcoDiv_zsmul]

namespace PlaneDiagram

variable {n : ℕ}

/-- Representatives of the crossings: a finite set of pairs of parameters of crossings, the first
in `[0, 2π)`, from which those of every crossing arise by shifts by multiples of the period. -/
theorem exists_finite_isCrossingParam (D : PlaneDiagram n) :
    ∃ S : Set ((Fin n × ℝ) × (Fin n × ℝ)), S.Finite ∧
      (∀ p ∈ S, p.1.2 ∈ Set.Ico 0 (2 * Real.pi) ∧
        D.IsCrossingParam p.1.1 p.2.1 p.1.2 p.2.2) ∧
      ∀ i j a b, D.IsCrossingParam i j a b →
        ∃ m m' : ℤ, ((i, a - m • (2 * Real.pi)), (j, b - m' • (2 * Real.pi))) ∈ S := by
  refine ⟨{p | p.1.2 ∈ Set.Ico 0 (2 * Real.pi) ∧ p.2.2 ∈ Set.Ico 0 (2 * Real.pi) ∧
      D.IsCrossingParam p.1.1 p.2.1 p.1.2 p.2.2},
    (D.finite_crossingParams.prod D.finite_crossingParams).subset ?_,
    fun p hp => ⟨hp.1, hp.2.2⟩, fun i j a b hab => ?_⟩
  · rintro ⟨⟨i, a⟩, ⟨j, b⟩⟩ ⟨ha, hb, hab⟩
    exact ⟨⟨ha, j, b, hab⟩, hb, i, a, hab.symm⟩
  · obtain ⟨m, hm⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos a 0).exists
    obtain ⟨m', hm'⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos b 0).exists
    rw [zero_add] at hm hm'
    refine ⟨m, m', hm, hm', ?_, fun h => hab.2 ?_⟩
    · rw [(D.periodic i).sub_zsmul_eq, (D.periodic j).sub_zsmul_eq]
      exact hab.1
    · have h1 : SameParam i i a (a - m • (2 * Real.pi)) := ⟨rfl, m, by simp [zsmul_eq_mul]⟩
      have h2 : SameParam j j (b - m' • (2 * Real.pi)) b := ⟨rfl, -m', by simp [zsmul_eq_mul]⟩
      exact (h1.trans h).trans h2

/-- The parameters of the crossings on one component are uniformly separated. -/
theorem exists_pos_isCrossingParam_separated (D : PlaneDiagram n) :
    ∃ δ > 0, ∀ i j j' a b a' b', D.IsCrossingParam i j a b → D.IsCrossingParam i j' a' b' →
      a ≠ a' → 3 * δ ≤ |a - a'| := by
  obtain ⟨S, hfin, hS, hred⟩ := D.exists_finite_isCrossingParam
  have := hfin.to_subtype
  have hlt : ∀ x : S × S, |x.1.1.1.2 - x.2.1.1.2| < 2 * Real.pi := fun x => by
    have h1 := (hS _ x.1.2).1
    have h2 := (hS _ x.2.2).1
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨η, hη, hle⟩ := NormalBand.exists_pos_forall_le
    (fun x : S × S => min (if x.1.1.1.2 = x.2.1.1.2 then 1 else |x.1.1.1.2 - x.2.1.1.2|)
      (2 * Real.pi - |x.1.1.1.2 - x.2.1.1.2|)) (fun x => by
      refine lt_min ?_ (sub_pos.2 (hlt x))
      split_ifs with h
      · exact one_pos
      · exact abs_pos.2 (sub_ne_zero.2 h))
  refine ⟨η / 3, by positivity, fun i j j' a b a' b' hab hab' hne => ?_⟩
  obtain ⟨m, m₀, hm⟩ := hred i j a b hab
  obtain ⟨m', m₀', hm'⟩ := hred i j' a' b' hab'
  obtain ⟨h1, h2⟩ := le_min_iff.1 (hle (⟨_, hm⟩, ⟨_, hm'⟩))
  simp only at h1 h2
  have e : a - a' = (a - m • (2 * Real.pi) - (a' - m' • (2 * Real.pi))) +
      ((m - m' : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [zsmul_eq_mul]
    push_cast
    ring
  rcases eq_or_ne (m - m') 0 with h0 | h0
  · rw [h0, Int.cast_zero, zero_mul, add_zero] at e
    rw [if_neg (sub_ne_zero.1 (e ▸ sub_ne_zero.2 hne))] at h1
    rw [e]
    linarith
  · have h3 : (1 : ℝ) ≤ |((m - m' : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h4 := abs_sub_abs_le_abs_sub (((m - m' : ℤ) : ℝ) * (2 * Real.pi))
      (-(a - m • (2 * Real.pi) - (a' - m' • (2 * Real.pi))))
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos Real.two_pi_pos, add_comm, ← e] at h4
    nlinarith [Real.two_pi_pos]

/-- **A plane diagram has a grid of parallels.**  Let the heights `z i` be continuous, of period
`2π`, and different at the two parameters of every crossing.  Then for some bound of the levels
and some radius of the windows the parallels of the curves form a grid. -/
theorem exists_isFamilyGrid (D : PlaneDiagram n) {z : Fin n → ℝ → ℝ} (hz : ∀ i, Continuous (z i))
    (hzper : ∀ i, Function.Periodic (z i) (2 * Real.pi))
    (hzne : ∀ i j a b, D.IsCrossingParam i j a b → z i a ≠ z j b) :
    ∃ ε δ, IsFamilyGrid D z ε δ := by
  obtain ⟨δ₀, hδ₀, hsep⟩ := D.exists_pos_isCrossingParam_separated
  obtain ⟨S, hfin, hS, hred⟩ := D.exists_finite_isCrossingParam
  have := hfin.to_subtype
  have hu : ∀ i (a : ℝ), ContDiff ℝ ∞ fun y => D i (a + y) := fun i a =>
    (D.contDiff i).comp (contDiff_const.add contDiff_id)
  have hd0 : ∀ i (a : ℝ), deriv (fun y => D i (a + y)) 0 = deriv (D i) a := fun i a => by
    rw [deriv_comp_const_add, add_zero]
  -- heights and crossing windows at the representatives
  have hw : ∀ p : S, ∃ r > 0, ∀ t t', |t - p.1.1.2| < r → |t' - p.1.2.2| < r →
      (z p.1.1.1 t < z p.1.2.1 t' ↔ z p.1.1.1 p.1.1.2 < z p.1.2.1 p.1.2.2) := fun p => by
    have hc : 0 < |z p.1.1.1 p.1.1.2 - z p.1.2.1 p.1.2.2| / 2 :=
      half_pos (abs_pos.2 (sub_ne_zero.2 (hzne _ _ _ _ (hS _ p.2).2)))
    obtain ⟨r₁, hr₁, h₁⟩ := Metric.continuous_iff.1 (hz p.1.1.1) p.1.1.2 _ hc
    obtain ⟨r₂, hr₂, h₂⟩ := Metric.continuous_iff.1 (hz p.1.2.1) p.1.2.2 _ hc
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun t t' ht ht' => ?_⟩
    have e₁ := h₁ t (lt_of_lt_of_le ht (min_le_left _ _))
    have e₂ := h₂ t' (lt_of_lt_of_le ht' (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at e₁ e₂
    rcases lt_or_gt_of_ne (hzne _ _ _ _ (hS _ p.2).2) with hlt | hgt
    · rw [abs_of_neg (sub_neg.2 hlt)] at e₁ e₂
      exact ⟨fun _ => hlt, fun _ => by linarith⟩
    · rw [abs_of_pos (sub_pos.2 hgt)] at e₁ e₂
      exact ⟨fun h' => by linarith, fun h' => by linarith⟩
  choose r hr hr' using hw
  choose f hf hf' using fun p : S =>
    exists_parallel_crossing (hu p.1.1.1 p.1.1.2) (hu p.1.2.1 p.1.2.2)
      (by simpa using (hS _ p.2).2.1) (by
        rw [hd0, hd0]
        exact D.planeDet_deriv_ne_zero (hS _ p.2).2.1 (hS _ p.2).2.2)
  obtain ⟨δ₁, hδ₁, hler⟩ := NormalBand.exists_pos_forall_le r hr
  obtain ⟨δ₂, hδ₂, hlef⟩ := NormalBand.exists_pos_forall_le f hf
  set δ := min δ₀ (min δ₁ δ₂) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have hle1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hle2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  choose g hg hg' using fun p : S => hf' p δ hδ (hle2.trans (hlef p))
  obtain ⟨ε₁, hε₁, hleg⟩ := NormalBand.exists_pos_forall_le g hg
  choose e he he' using fun i => exists_pos_deriv_parallel_ne_zero (D.contDiff i) (D.periodic i)
    (D.deriv_ne_zero i)
  obtain ⟨ε₂, hε₂, hlee⟩ := NormalBand.exists_pos_forall_le e he
  choose e₁ he₁ he₁' using fun i =>
    exists_pos_parallel_separated (D.contDiff i) (D.periodic i) (D.deriv_ne_zero i) hδ
  obtain ⟨ε₃, hε₃, hlee₁⟩ := NormalBand.exists_pos_forall_le e₁ he₁
  choose e₂ he₂ he₂' using fun q : Fin n × Fin n => exists_pos_parallel_separated_pair
    (D.contDiff q.1) (D.contDiff q.2) (D.periodic q.1) (D.periodic q.2) hδ
  obtain ⟨ε₄, hε₄, hlee₂⟩ := NormalBand.exists_pos_forall_le e₂ he₂
  set ε := min (min ε₁ ε₂) (min ε₃ ε₄) with hεdef
  have l1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : ε ≤ ε₃ := (min_le_right _ _).trans (min_le_left _ _)
  have l4 : ε ≤ ε₄ := (min_le_right _ _).trans (min_le_right _ _)
  -- the branches at a crossing are those at its representative
  have hkey : ∀ i j a b, D.IsCrossingParam i j a b → ∃ p : S, ∃ m m' : ℤ,
      p.1 = ((i, a - m • (2 * Real.pi)), (j, b - m' • (2 * Real.pi))) ∧
      (fun y => D p.1.1.1 (p.1.1.2 + y)) = (fun y => D i (a + y)) ∧
      (fun y => D p.1.2.1 (p.1.2.2 + y)) = fun y => D j (b + y) := by
    intro i j a b hab
    obtain ⟨m, m', hm⟩ := hred i j a b hab
    refine ⟨⟨_, hm⟩, m, m', rfl, funext fun y => ?_, funext fun y => ?_⟩
    · show D i (a - m • (2 * Real.pi) + y) = _
      rw [sub_add_eq_add_sub, (D.periodic i).sub_zsmul_eq]
    · show D j (b - m' • (2 * Real.pi) + y) = _
      rw [sub_add_eq_add_sub, (D.periodic j).sub_zsmul_eq]
  refine ⟨ε, δ,
    { ε_pos := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)
      δ_pos := hδ
      separated := fun i j j' a b a' b' h h' hne =>
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans
          (hsep i j j' a b a' b' h h' hne)
      deriv_ne_zero := fun i s t hs => he' i s t (hs.trans (l2.trans (hlee i)))
      existsUnique := fun i j a b h s s' hs hs' => ?_
      complete := fun i j s s' t t' hs hs' h => ?_
      planeDet_pos := fun i j a b h s s' t t' hs hs' ht ht' => ?_
      monotone := fun i j a b h s s₁ s₂ t₁ t₁' t₂ t₂' hs hs₁ hs₂ h1 h1' h2 h2' e e' hlt => ?_
      height := fun i j a b h t t' ht ht' => ?_ }⟩
  · obtain ⟨p, m, m', -, e1, e2⟩ := hkey i j a b h
    have key := (hg' p s s' (hs.trans (l1.trans (hleg p))) (hs'.trans (l1.trans (hleg p)))).1
    simp only [e1, e2, parallel_comp_add_const] at key
    obtain ⟨q, ⟨hq1, hq2, hq3⟩, huniq⟩ := key
    refine ⟨(a + q.1, b + q.2), ⟨by simpa using hq1, by simpa using hq2, hq3⟩, ?_⟩
    rintro ⟨r1, r2⟩ ⟨hr1, hr2, hr3⟩
    have h := huniq (r1 - a, r2 - b) ⟨hr1, hr2, by simpa using hr3⟩
    rw [← h]
    simp
  · by_cases hij : i = j
    · subst hij
      rcases he₁' i s s' t t' (hs.trans (l3.trans (hlee₁ i))) (hs'.trans (l3.trans (hlee₁ i))) h
        with ⟨h1, hm⟩ | ⟨a, b, hab, h1, h2⟩
      · exact Or.inl ⟨h1, rfl, hm⟩
      · exact Or.inr ⟨a, b, ⟨hab.1, fun h' => hab.2 h'.2⟩, h1, h2⟩
    · obtain ⟨a, b, hab, h1, h2⟩ := he₂' (i, j) s s' t t' (hs.trans (l4.trans (hlee₂ (i, j))))
        (hs'.trans (l4.trans (hlee₂ (i, j)))) h
      exact Or.inr ⟨a, b, ⟨hab, fun h' => hij h'.1⟩, h1, h2⟩
  · obtain ⟨p, m, m', -, e1, e2⟩ := hkey i j a b h
    have key := (hg' p s s' (hs.trans (l1.trans (hleg p))) (hs'.trans (l1.trans (hleg p)))).2.1
      (t - a) (t' - b) ht ht'
    simpa [e1, e2, hd0, deriv_parallel_comp_add_const] using key
  · obtain ⟨p, m, m', -, f1, f2⟩ := hkey i j a b h
    have key := (hg' p s s₁ (hs.trans (l1.trans (hleg p))) (hs₁.trans (l1.trans (hleg p)))).2.2 s₂
      (t₁ - a) (t₁' - b) (t₂ - a) (t₂' - b) (hs₂.trans (l1.trans (hleg p))) h1 h1' h2 h2'
    simp only [f1, f2, hd0, parallel_comp_add_const, add_sub_cancel] at key
    have h3 := key e e' hlt
    rwa [sub_sub_sub_cancel_right] at h3
  · obtain ⟨p, m, m', hp, -, -⟩ := hkey i j a b h
    have key := hr' p (t - m • (2 * Real.pi)) (t' - m' • (2 * Real.pi))
    rw [hp] at key
    simp only [sub_sub_sub_cancel_right, (hzper _).sub_zsmul_eq] at key
    exact key (ht.trans_le (hle1.trans (hler p))) (ht'.trans_le (hle1.trans (hler p)))

end PlaneDiagram

end Diagram
