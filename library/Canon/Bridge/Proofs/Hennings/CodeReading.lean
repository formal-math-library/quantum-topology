/-
The two passages of every crossing in a rotational Gauss code.
-/
import Canon.Bridge.Proofs.Hennings.Angles
import Canon.Hennings.Reading
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.TangentAngle

/-!
# The passages of a rotational Gauss code

In a rotational Gauss code every crossing occurs once over and once under. The number `pos c`
says that, once both branches are directed upwards, the over branch has the smaller angle.

## Main definitions

* `Hennings.CodeReading`: the angles, points and parameters behind a code, with these properties.

## Main results

* `Hennings.IsRotationalGaussCode.nonempty_codeReading`: every code has such a reading.
* `Hennings.CodeReading.map_code`: the passages in terms of any increasing list of the parameters.
-/

noncomputable section

open Real

namespace Hennings

open Diagram

variable {n m : ℕ} {D : PlaneDiagram n} {b : Fin n → ℝ} {pos : Fin m → Bool} {W : Fin n → ℤ}
  {code : Fin n → List (Fin m × Bool × ℤ)}

/-- The angles, the points of the crossings and the parameters of their two passages behind a
rotational Gauss code. -/
structure CodeReading (D : PlaneDiagram n) (b : Fin n → ℝ) (pos : Fin m → Bool) (W : Fin n → ℤ)
    (code : Fin n → List (Fin m × Bool × ℤ)) where
  /-- The angles of the tangents. -/
  θ : Fin n → ℝ → ℝ
  /-- The points of the crossings. -/
  pt : Fin m → EuclideanSpace ℝ (Fin 2)
  /-- The parameter of the passage over (`true`) or under a crossing. -/
  branch : Fin m → Bool → Fin n × ℝ
  continuous_θ : ∀ i, Continuous (θ i)
  deriv_eq : ∀ i t, deriv (D i) t = ‖deriv (D i) t‖ • !₂[cos (θ i t), sin (θ i t)]
  θ_add_period : ∀ i t, θ i (t + 2 * π) = θ i t + 2 * π * W i
  pt_injective : Function.Injective pt
  range_pt : Set.range pt = D.crossings
  branch_mem : ∀ c o, b (branch c o).1 ≤ (branch c o).2 ∧
    (branch c o).2 < b (branch c o).1 + 2 * π
  apply_branch : ∀ c o, D (branch c o).1 (branch c o).2 = pt c
  isOver_branch : ∀ c o, D.IsOver (branch c o).1 (branch c o).2 ↔ o = true
  mem_code : ∀ i, ∀ p ∈ code i,
    p.2.2 = ⌊θ (branch p.1 p.2.1).1 (branch p.1 p.2.1).2 / π⌋
  countP_code : ∀ (c : Fin m) (o : Bool),
    ((List.finRange n).flatMap fun i => (code i).map fun p => (p.1, p.2.1)).countP
      (fun p => decide (p = (c, o))) = 1
  sin_ne_zero : ∀ c, sin (θ (branch c false).1 (branch c false).2 -
    θ (branch c true).1 (branch c true).2) ≠ 0
  pos_iff : ∀ c, pos c = true ↔ Int.fract (θ (branch c true).1 (branch c true).2 / π) <
    Int.fract (θ (branch c false).1 (branch c false).2 / π)
  map_code : ∀ i (l : List ℝ), l.Pairwise (· < ·) →
    (∀ u, u ∈ l ↔ b i ≤ u ∧ u < b i + 2 * π ∧ D i u ∈ D.crossings) →
    ∀ φ : ℝ → Fin m × Bool, (∀ u ∈ l, D i u = pt (φ u).1 ∧ ((φ u).2 = true ↔ D.IsOver i u)) →
      ((code i).map fun p => (p.1, p.2.1)) = l.map φ

/-- Two parameters of one window that are the same point are equal. -/
theorem eq_of_sameParam_of_window {i j : Fin n} {s t : ℝ} (h : SameParam i j s t)
    (hs : b i ≤ s ∧ s < b i + 2 * π) (ht : b j ≤ t ∧ t < b j + 2 * π) : (i, s) = (j, t) := by
  obtain ⟨rfl, k, hk⟩ := h
  have hp := pi_pos
  have h1 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right (a := 2 * π)
    (by rw [← hk, one_mul]; linarith) (by positivity)
  have h2 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right (a := 2 * π)
    (by rw [← hk, neg_one_mul]; linarith) (by positivity)
  have h1' : k < (1 : ℤ) := by exact_mod_cast h1
  have h2' : (-1 : ℤ) < k := by exact_mod_cast h2
  rw [show k = 0 by omega, Int.cast_zero, zero_mul, sub_eq_zero] at hk
  rw [hk]

/-- Every parameter is the same point as one in the window. -/
theorem exists_window (i : Fin n) (s : ℝ) :
    ∃ u, (b i ≤ u ∧ u < b i + 2 * π) ∧ SameParam i i u s := by
  have hp : 0 < 2 * π := by positivity
  refine ⟨s - ⌊(s - b i) / (2 * π)⌋ * (2 * π), ⟨?_, ?_⟩, rfl, -⌊(s - b i) / (2 * π)⌋, ?_⟩
  · have := (le_div_iff₀ hp).1 (Int.floor_le ((s - b i) / (2 * π)))
    linarith
  · have := (div_lt_iff₀ hp).1 (Int.lt_floor_add_one ((s - b i) / (2 * π)))
    linarith
  · push_cast
    ring

/-- Every rotational Gauss code has a reading. -/
theorem IsRotationalGaussCode.nonempty_codeReading
    (h : IsRotationalGaussCode D b pos W code) : Nonempty (CodeReading D b pos W code) := by
  classical
  obtain ⟨θ, pt, par, hθ, hinj, hrange, hpar, hpos⟩ := h
  have hper : ∀ i t, θ i (t + 2 * π) = θ i t + 2 * π * W i := by
    intro i t
    obtain ⟨⟨hc, hd⟩, -, -, hw⟩ := hθ i
    have hd' : ∀ t, deriv (D i) (t + 2 * π) = deriv (D i) t := fun t => by
      rw [← deriv_comp_add_const]
      exact congrArg (fun f => deriv f t) (funext (D.periodic i))
    have hcs : ∀ t, cos (θ i (t + 2 * π)) = cos (θ i t) ∧ sin (θ i (t + 2 * π)) = sin (θ i t) :=
      fun t => cos_sin_eq_of_smul_eq (norm_ne_zero_iff.2 (D.deriv_ne_zero i t))
        ((((hd' t) ▸ hd (t + 2 * π) :) : deriv (D i) t = _).symm.trans (hd t))
    have := sub_eq_sub_of_cos_eq_of_sin_eq (θ := fun t => θ i (t + 2 * π)) (θ' := θ i)
      (hc.comp (continuous_id.add continuous_const)) hc (fun t => (hcs t).1) (fun t => (hcs t).2)
      t (b i)
    beta_reduce at this
    linarith
  have hbr : ∀ c o, ∃ q : Fin n × ℝ, (b q.1 ≤ q.2 ∧ q.2 < b q.1 + 2 * π) ∧ D q.1 q.2 = pt c ∧
      (D.IsOver q.1 q.2 ↔ o = true) := by
    intro c o
    obtain ⟨i, j, s, t, hs, ht, hne⟩ : pt c ∈ D.crossings := hrange ▸ Set.mem_range_self c
    have hx := D.isOver_xor (hs.trans ht.symm) hne
    obtain ⟨i', s', hs', ho⟩ : ∃ i' s', D i' s' = pt c ∧ (D.IsOver i' s' ↔ o = true) := by
      by_cases h1 : D.IsOver i s <;> cases o
      · exact ⟨j, t, ht, by simpa using hx.1 h1⟩
      · exact ⟨i, s, hs, iff_of_true h1 rfl⟩
      · exact ⟨i, s, hs, by simpa using h1⟩
      · exact ⟨j, t, ht, iff_of_true (not_not.1 fun h2 => h1 (hx.2 h2)) rfl⟩
    obtain ⟨u, hu, hsame⟩ := exists_window (b := b) i' s'
    exact ⟨(i', u), hu, (D.apply_eq_of_sameParam hsame).trans hs',
      (D.over_iff_of_sameParam hsame).trans ho⟩
  choose branch hwin hpt hov using hbr
  have huniq : ∀ c i u, b i ≤ u → u < b i + 2 * π → D i u = pt c → ∀ o : Bool,
      (D.IsOver i u ↔ o = true) → (i, u) = branch c o := by
    intro c i u h1 h2 hu o ho
    by_cases hs : SameParam i (branch c o).1 u (branch c o).2
    · exact eq_of_sameParam_of_window hs ⟨h1, h2⟩ (hwin c o)
    have := D.isOver_xor (hu.trans (hpt c o).symm) hs
    rw [ho, hov c o] at this
    cases o <;> simp at this
  have hmem : ∀ i, ∀ p ∈ code i, branch p.1 p.2.1 ∈ (par i).map (fun u => (i, u)) ∧
      p.2.2 = ⌊θ (branch p.1 p.2.1).1 (branch p.1 p.2.1).2 / π⌋ := by
    intro i p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨-, hmem, hf⟩ := hpar i
    have hk' : k < (par i).length := hf.length_eq ▸ hk
    obtain ⟨h1, h2, h3⟩ := hf.get hk' hk
    simp only [List.get_eq_getElem] at h1 h2 h3
    obtain ⟨hl, hr, -⟩ := (hmem _).1 (List.getElem_mem hk')
    have := huniq _ i _ hl hr h1 _ h2.symm
    exact ⟨List.mem_map.2 ⟨_, List.getElem_mem hk', this⟩, by rw [← this]; exact h3⟩
  have hcross : ∀ c o, D (branch c o).1 (branch c o).2 ∈ D.crossings := fun c o => by
    rw [hpt, ← hrange]
    exact Set.mem_range_self c
  have hparmem : ∀ c o, (branch c o).2 ∈ par (branch c o).1 := fun c o =>
    ((hpar _).2.1 _).2 ⟨(hwin c o).1, (hwin c o).2, hcross c o⟩
  have hmap : ∀ i (l : List ℝ), l.Pairwise (· < ·) →
      (∀ u, u ∈ l ↔ b i ≤ u ∧ u < b i + 2 * π ∧ D i u ∈ D.crossings) →
      ∀ φ : ℝ → Fin m × Bool, (∀ u ∈ l, D i u = pt (φ u).1 ∧ ((φ u).2 = true ↔ D.IsOver i u)) →
        ((code i).map fun p => (p.1, p.2.1)) = l.map φ := by
    intro i l hl hlmem φ hφ
    obtain ⟨hsorted, hmem, hf⟩ := hpar i
    have he : par i = l := List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h1 (lt_asymm h2))
      hsorted hl ((List.perm_ext_iff_of_nodup hsorted.nodup hl.nodup).2 fun u => by
        rw [hmem, hlmem])
    subst he
    refine List.ext_getElem (by simp [hf.length_eq]) fun k h1 h2 => ?_
    simp only [List.length_map] at h1 h2
    obtain ⟨e1, e2, -⟩ := hf.get h2 h1
    simp only [List.get_eq_getElem] at e1 e2
    obtain ⟨f1, f2⟩ := hφ _ (List.getElem_mem h2)
    simp only [List.getElem_map]
    refine Prod.ext (hinj (e1.symm.trans f1)) ?_
    exact Bool.eq_iff_iff.2 (e2.trans f2.symm)
  have hnodup : ∀ i, ((code i).map fun p => (p.1, p.2.1)).Nodup := by
    intro i
    obtain ⟨hsorted, hmem', hf⟩ := hpar i
    have hbp : ∀ k (hk : k < (code i).length) (hk' : k < (par i).length),
        (i, (par i)[k]) = branch (code i)[k].1 (code i)[k].2.1 := fun k hk hk' => by
      obtain ⟨e1, e2, -⟩ := hf.get hk' hk
      simp only [List.get_eq_getElem] at e1 e2
      obtain ⟨hl, hr, -⟩ := (hmem' _).1 (List.getElem_mem hk')
      exact huniq _ i _ hl hr e1 _ e2.symm
    refine List.nodup_iff_injective_getElem.2 fun a a' he => ?_
    obtain ⟨a, ha⟩ := a
    obtain ⟨a', ha'⟩ := a'
    simp only [List.length_map] at ha ha'
    simp only [List.getElem_map, Prod.mk.injEq] at he
    have h1 := hbp a ha (hf.length_eq ▸ ha)
    rw [he.1, he.2, ← hbp a' ha' (hf.length_eq ▸ ha'), Prod.mk.injEq] at h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hsorted.nodup).1 h1.2)
  have hocc : ∀ c o, ∃ i, (c, o) ∈ (code i).map fun p => (p.1, p.2.1) := by
    intro c o
    obtain ⟨-, -, hf⟩ := hpar (branch c o).1
    obtain ⟨k, hk, hku⟩ := List.getElem_of_mem (hparmem c o)
    have hk' : k < (code (branch c o).1).length := hf.length_eq ▸ hk
    obtain ⟨e1, e2, -⟩ := hf.get hk hk'
    simp only [List.get_eq_getElem, hku] at e1 e2
    refine ⟨(branch c o).1, List.mem_map.2 ⟨_, List.getElem_mem hk', Prod.ext ?_ ?_⟩⟩
    · exact hinj (e1.symm.trans (hpt c o))
    · exact Bool.eq_iff_iff.2 (e2.trans (hov c o))
  have hown : ∀ i, ∀ p ∈ code i, (branch p.1 p.2.1).1 = i := fun i p hp => by
    obtain ⟨u, -, he⟩ := List.mem_map.1 (hmem i p hp).1
    exact (congrArg Prod.fst he).symm
  have hall : ((List.finRange n).flatMap fun i => (code i).map fun p => (p.1, p.2.1)).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun i _ => hnodup i, ?_⟩
    refine (List.nodup_finRange n).imp fun {i j} hne p hpi hpj => hne ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpi
    obtain ⟨q', hq', he⟩ := List.mem_map.1 hpj
    simp only [Prod.mk.injEq] at he
    rw [← hown i q hq, ← hown j q' hq', he.1, he.2]
  have hsin : ∀ c, sin (θ (branch c false).1 (branch c false).2 -
      θ (branch c true).1 (branch c true).2) ≠ 0 ∧
      (D.localWrithe (pt c) = 1 ↔ 0 < sin (θ (branch c false).1 (branch c false).2 -
        θ (branch c true).1 (branch c true).2)) := by
    intro c
    have ho := (hov c true).2 rfl
    have hu : ¬ D.IsOver (branch c false).1 (branch c false).2 := by simp [hov]
    have he := (hpt c true).trans (hpt c false).symm
    have hne : ¬ SameParam (branch c true).1 (branch c false).1 (branch c true).2
        (branch c false).2 := fun hs => hu ((D.over_iff_of_sameParam hs).1 ho)
    have hdet : planeDet (deriv (D (branch c true).1) (branch c true).2)
        (deriv (D (branch c false).1) (branch c false).2) =
        ‖deriv (D (branch c true).1) (branch c true).2‖ *
          ‖deriv (D (branch c false).1) (branch c false).2‖ *
          sin (θ (branch c false).1 (branch c false).2 -
            θ (branch c true).1 (branch c true).2) := by
      conv_lhs => rw [(hθ _).1.2 (branch c true).2, (hθ _).1.2 (branch c false).2]
      simp [planeDet, sin_sub]
      ring
    have hpos' : 0 < ‖deriv (D (branch c true).1) (branch c true).2‖ *
        ‖deriv (D (branch c false).1) (branch c false).2‖ :=
      mul_pos (norm_pos_iff.2 (D.deriv_ne_zero _ _)) (norm_pos_iff.2 (D.deriv_ne_zero _ _))
    have hd0 := D.planeDet_deriv_ne_zero he hne
    rw [hdet] at hd0
    have hs0 := (mul_ne_zero_iff.1 hd0).2
    refine ⟨hs0, ?_⟩
    rw [← hpt c true]
    constructor
    · intro h1
      by_contra hc
      have := D.localWrithe_eq_neg_one he ho hu (by
        rw [hdet]; exact mul_neg_of_pos_of_neg hpos' (lt_of_le_of_ne (not_lt.1 hc) hs0))
      omega
    · intro h1
      exact D.localWrithe_eq_one he ho hu (by rw [hdet]; exact mul_pos hpos' h1)
  refine ⟨{
    θ := θ, pt := pt, branch := branch
    continuous_θ := fun i => (hθ i).1.1
    deriv_eq := fun i => (hθ i).1.2
    θ_add_period := hper
    pt_injective := hinj
    range_pt := hrange
    branch_mem := hwin
    apply_branch := hpt
    isOver_branch := hov
    mem_code := fun i p hp => (hmem i p hp).2
    countP_code := fun c o => ?_
    sin_ne_zero := fun c => (hsin c).1
    pos_iff := fun c => ?_
    map_code := hmap }⟩
  · obtain ⟨i, hi⟩ := hocc c o
    exact (List.count_eq_one_of_mem hall (List.mem_flatMap.2 ⟨i, List.mem_finRange i, hi⟩) :
      _ = 1) |> fun h => by simpa [List.count, beq_eq_decide] using h
  · obtain ⟨hne, hw⟩ := hsin c
    have hsum : (∑ i, (((code i).filter fun p => p.1 = c).map fun p => p.2.2).sum) =
        ⌊θ (branch c true).1 (branch c true).2 / π⌋ +
          ⌊θ (branch c false).1 (branch c false).2 / π⌋ := by
      have e : (∑ i, (((code i).filter fun p => p.1 = c).map fun p => p.2.2).sum) =
          ((((List.finRange n).flatMap code).filter fun p => p.1 = c).map fun p => p.2.2).sum := by
        rw [Fin.sum_univ_def]
        generalize List.finRange n = l
        induction l with
        | nil => simp
        | cons i l ih => simp [ih]
      rw [e]
      set hh : Bool → ℤ := fun o => ⌊θ (branch c o).1 (branch c o).2 / π⌋ with hhdef
      set l := ((List.finRange n).flatMap code).filter fun p => p.1 = c with hl
      have hlnd : l.Nodup := by
        refine List.Nodup.filter _ (List.Nodup.of_map (fun p => (p.1, p.2.1)) ?_)
        rw [List.map_flatMap]
        exact hall
      have hp : l.Perm [(c, true, hh true), (c, false, hh false)] := by
        refine (List.perm_ext_iff_of_nodup hlnd (by simp)).2 fun p => ?_
        simp only [hl, List.mem_filter, List.mem_flatMap, List.mem_finRange, true_and,
          decide_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨⟨i, hi⟩, rfl⟩
          obtain ⟨c', o, h'⟩ := p
          have := (hmem i _ hi).2
          simp only at this
          cases o
          · exact .inr (by rw [this])
          · exact .inl (by rw [this])
        · rintro (rfl | rfl)
          · obtain ⟨i, hi⟩ := hocc c true
            obtain ⟨q, hq, he⟩ := List.mem_map.1 hi
            refine ⟨⟨i, ?_⟩, rfl⟩
            have := (hmem i q hq).2
            obtain ⟨c', o, h'⟩ := q
            simp only [Prod.mk.injEq] at he this
            obtain ⟨rfl, rfl⟩ := he
            rwa [this] at hq
          · obtain ⟨i, hi⟩ := hocc c false
            obtain ⟨q, hq, he⟩ := List.mem_map.1 hi
            refine ⟨⟨i, ?_⟩, rfl⟩
            have := (hmem i q hq).2
            obtain ⟨c', o, h'⟩ := q
            simp only [Prod.mk.injEq] at he this
            obtain ⟨rfl, rfl⟩ := he
            rwa [this] at hq
      rw [(hp.map _).sum_eq]
      simp [hhdef]
    rw [hpos c, hsum, hw, sin_sub_pos_iff hne, add_comm (⌊θ (branch c true).1 _ / π⌋)]
    tauto

end Hennings

end
