/-
The vertex sum of the `A`-smoothing of one crossing.
-/
import Canon.Lemmas.ColoredJones.Tail.SmoothedSum
import Canon.Lemmas.ColoredJones.Tail.SpliceSum
import Canon.Lemmas.ColoredJones.Tail.StateTurning
import Canon.Lemmas.Diagram.ResolveCircles

/-!
# Smoothing one crossing in the vertex sum

When a crossing `v` is replaced by its `A`-smoothing, a turning of the code gives one of the new
code: along the arcs joined at `v` it adds up, with the turn of the corner passed.  The vertex sum
of the new code is the sum of the code over the states that are complementary on the two corners
at `v`, without the weight of `v` and with the turns of these corners.

## Main definitions

* `Diagram.PD.resolveTurn`: the turning of the smoothed code.

## Main results

* `Diagram.PD.isTurning_resolveTurn`: it is a turning.
* `Diagram.PD.vertexSum_resolve`: the vertex sum of the smoothed code.
-/

open Equiv Finset CombinatorialMapB ColoredJones.Tail

namespace Diagram

namespace PD

variable (D : PD) (v : D.Crossing)

/-- The turning of the code with the `A`-smoothing at `v`, on all darts: the two corners at `v`
are cut out one after the other. -/
def spliceTwiceTurn (τ : D.Dart → ℤ) : D.Dart → ℤ :=
  spliceTurn (detach D.edge (v, 0) (D.smooth (fun _ => false) (v, 0)))
    (spliceTurn D.edge τ (D.cornerTurn fun _ => false) (v, 0) (D.smooth (fun _ => false) (v, 0)))
    (D.cornerTurn fun _ => false) (v, 2) (D.smooth (fun _ => false) (v, 2))

/-- The turning of the code with the crossing `v` replaced by its `A`-smoothing. -/
def resolveTurn (τ : D.Dart → ℤ) (x : (D.resolve v false).Dart) : ℤ :=
  D.spliceTwiceTurn v τ (D.resolveDart v false x)

/-- The turning of a joined arc at a dart next to the pair cut out. -/
theorem spliceTurn_of_corner {τ : D.Dart → ℤ} {e : D.Dart → D.Dart} (h2 : ∀ x, e (e x) = x)
    {a : D.Dart} {x : D.Dart} (hxa : x ≠ a) (hxb : x ≠ D.smooth (fun _ => false) a)
    (hq : e x = a ∨ e x = D.smooth (fun _ => false) a) :
    spliceTurn e τ (D.cornerTurn fun _ => false) a (D.smooth (fun _ => false) a) x =
      τ x + D.cornerTurn (fun _ => false) (e x) + τ (D.smooth (fun _ => false) (e x)) := by
  have hne : x = e a → x ≠ e (D.smooth (fun _ => false) a) := fun h h' =>
    D.smooth_ne (fun _ => false) a (by
      have := congrArg e (h'.symm.trans h)
      rwa [h2, h2] at this)
  rcases hq with h | h
  · have hx : x = e a := by rw [← h, h2]
    rw [spliceTurn, if_neg (by simp [hxa, hxb]), if_pos hx, h]
  · have hx : x = e (D.smooth (fun _ => false) a) := by rw [← h, h2]
    rw [spliceTurn, if_neg (by simp [hxa, hxb]), if_neg (fun h' => hne h' hx), if_pos hx, h,
      D.smooth_involutive]

/-- The turning of an arc away from the pair cut out. -/
theorem spliceTurn_of_ne {τ : D.Dart → ℤ} {e : D.Dart → D.Dart} (h2 : ∀ x, e (e x) = x)
    {a : D.Dart} {x : D.Dart} (hxa : x ≠ a) (hxb : x ≠ D.smooth (fun _ => false) a)
    (ha : e x ≠ a) (hb : e x ≠ D.smooth (fun _ => false) a) :
    spliceTurn e τ (D.cornerTurn fun _ => false) a (D.smooth (fun _ => false) a) x = τ x := by
  rw [spliceTurn, if_neg (by simp [hxa, hxb]), if_neg fun h => ha (by rw [h, h2]),
    if_neg fun h => hb (by rw [h, h2])]

/-- **The turning of a joined arc.** -/
theorem spliceTwiceTurn_eq (τ : D.Dart → ℤ) {d : D.Dart} (hd : d.1 ≠ v) :
    D.spliceTwiceTurn v τ d =
      if (D.edge d).1 ≠ v then τ d
      else if (D.edge (D.smooth (fun _ => false) (D.edge d))).1 ≠ v then
        τ d + D.cornerTurn (fun _ => false) (D.edge d) +
          τ (D.smooth (fun _ => false) (D.edge d))
      else τ d + D.cornerTurn (fun _ => false) (D.edge d) +
          τ (D.smooth (fun _ => false) (D.edge d)) +
        D.cornerTurn (fun _ => false) (D.edge (D.smooth (fun _ => false) (D.edge d))) +
          τ (D.smooth (fun _ => false)
            (D.edge (D.smooth (fun _ => false) (D.edge d)))) := by
  set P := D.smooth (fun _ => false) with hP
  have hPP : ∀ x, P (P x) = x := D.smooth_involutive _
  set a : D.Dart := (v, 0) with ha_def
  set c : D.Dart := (v, 2) with hc_def
  have hPv : ∀ x, (P x).1 = x.1 := D.smooth_fst _
  obtain ⟨hac, had, hbc, hbd⟩ := D.zero_ne_two_smooth v (fun _ => false)
  have hab : a ≠ P a := Ne.symm (D.smooth_ne (fun _ => false) a)
  have hmem : ∀ {x : D.Dart}, x.1 = v → x = a ∨ x = P a ∨ x = c ∨ x = P c :=
    D.eq_of_fst_eq v (fun _ => false)
  have hout : ∀ {x : D.Dart}, x.1 ≠ v → x ≠ a ∧ x ≠ P a ∧ x ≠ c ∧ x ≠ P c := fun {x} hx =>
    ⟨fun h => hx (by rw [h]), fun h => hx (by rw [h, hPv]), fun h => hx (by rw [h]),
      fun h => hx (by rw [h, hPv])⟩
  set e1 := detach D.edge a (P a) with he1
  have h2 : ∀ x, e1 (e1 x) = x := detach_detach D.edge_edge _ _
  have he1a : e1 a = P a := detach_left D.edge_edge D.edge_ne hab
  have he1b : e1 (P a) = a := detach_right D.edge_ne hab
  obtain ⟨hda, hdb, hdc, hdd⟩ := hout hd
  have he : ∀ x, x ≠ a → x ≠ P a → e1 x =
      if x = D.edge a then D.edge (P a) else if x = D.edge (P a) then D.edge a else D.edge x :=
    fun x h h' => detach_apply_of_ne D.edge_edge D.edge_ne hab h h'
  have hedge : ∀ x y, D.edge x = y ↔ x = D.edge y := fun x y =>
    ⟨fun h => by rw [← h, D.edge_edge], fun h => by rw [h, D.edge_edge]⟩
  change spliceTurn e1 (spliceTurn D.edge τ (D.cornerTurn fun _ => false) a (P a))
    (D.cornerTurn fun _ => false) c (P c) d = _
  by_cases hq : (D.edge d).1 ≠ v
  · obtain ⟨hqa, hqb, hqc, hqd⟩ := hout hq
    have h1 : e1 d = D.edge d := by
      rw [he d hda hdb, if_neg (mt (hedge d a).2 hqa), if_neg (mt (hedge d (P a)).2 hqb)]
    rw [if_pos hq, D.spliceTurn_of_ne h2 hdc hdd (h1 ▸ hqc) (h1 ▸ hqd),
      D.spliceTurn_of_ne D.edge_edge hda hdb hqa hqb]
  rw [if_neg hq]
  have hq' : (D.edge d).1 = v := not_not.1 hq
  have hlast : (D.resolveEdge v false d).1 ≠ v := D.resolveEdge_fst_ne v false d hd
  rw [resolveEdge, if_neg hd, if_neg hq] at hlast
  by_cases hqab : D.edge d = a ∨ D.edge d = P a
  · -- the first corner comes first
    have h1 : e1 d = D.edge (P (D.edge d)) := by
      rw [he d hda hdb]
      rcases hqab with h | h
      · rw [if_pos ((hedge d a).1 h), h]
      · have hne : d ≠ D.edge a := fun h' => hab (((hedge d a).2 h').symm.trans h)
        rw [if_neg hne, if_pos ((hedge d (P a)).1 h), h, hPP]
    have hτ1 := D.spliceTurn_of_corner D.edge_edge (τ := τ) hda hdb hqab
    by_cases hr : (D.edge (P (D.edge d))).1 ≠ v
    · obtain ⟨-, -, hrc, hrd⟩ := hout hr
      rw [if_pos hr, D.spliceTurn_of_ne h2 hdc hdd (h1 ▸ hrc) (h1 ▸ hrd), hτ1]
    · rw [if_neg hr]
      rw [if_neg hr] at hlast
      have hne_a : e1 d ≠ a := fun h => hdb (by rw [← h2 d, h, he1a])
      have hne_b : e1 d ≠ P a := fun h => hda (by rw [← h2 d, h, he1b])
      have hr' : e1 d = c ∨ e1 d = P c := by
        rcases hmem (x := e1 d) (by rw [h1]; exact not_not.1 hr) with h | h | h | h
        exacts [absurd h hne_a, absurd h hne_b, Or.inl h, Or.inr h]
      rw [D.spliceTurn_of_corner h2 hdc hdd hr', hτ1, h1]
      obtain ⟨hla, hlb, -, -⟩ := hout hlast
      have hxa : P (D.edge (P (D.edge d))) ≠ a ∧ P (D.edge (P (D.edge d))) ≠ P a := by
        rw [← h1]
        rcases hr' with h | h <;> rw [h]
        · exact ⟨Ne.symm had, Ne.symm hbd⟩
        · rw [hPP]
          exact ⟨Ne.symm hac, Ne.symm hbc⟩
      rw [D.spliceTurn_of_ne D.edge_edge hxa.1 hxa.2 hla hlb]
  · -- the second corner comes first
    rw [not_or] at hqab
    have h1 : e1 d = D.edge d := by
      rw [he d hda hdb, if_neg (mt (hedge d a).2 hqab.1), if_neg (mt (hedge d (P a)).2 hqab.2)]
    have hqcd : D.edge d = c ∨ D.edge d = P c := by
      rcases hmem hq' with h | h | h | h
      exacts [absurd h hqab.1, absurd h hqab.2, Or.inl h, Or.inr h]
    have hPq : P (D.edge d) ≠ a ∧ P (D.edge d) ≠ P a := by
      rcases hqcd with h | h <;> rw [h]
      · exact ⟨Ne.symm had, Ne.symm hbd⟩
      · rw [hPP]
        exact ⟨Ne.symm hac, Ne.symm hbc⟩
    rw [D.spliceTurn_of_corner h2 hdc hdd (h1 ▸ hqcd), h1,
      D.spliceTurn_of_ne D.edge_edge hda hdb hqab.1 hqab.2]
    by_cases hr : (D.edge (P (D.edge d))).1 ≠ v
    · obtain ⟨hra, hrb, -, -⟩ := hout hr
      rw [if_pos hr, D.spliceTurn_of_ne D.edge_edge hPq.1 hPq.2 hra hrb]
    · rw [if_neg hr]
      have hr' : D.edge (P (D.edge d)) = a ∨ D.edge (P (D.edge d)) = P a := by
        have hx1 : D.edge (P (D.edge d)) ≠ D.edge d := fun h =>
          hd (by rw [← D.edge_edge d, ← h, D.edge_edge, hPv, hq'])
        have hx2 : D.edge (P (D.edge d)) ≠ P (D.edge d) := D.edge_ne _
        rcases hmem (not_not.1 hr) with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exfalso
          rcases hqcd with h' | h'
          · exact hx1 (h.trans h'.symm)
          · exact hx2 (h.trans (by rw [h', hPP]))
        · exfalso
          rcases hqcd with h' | h'
          · exact hx2 (h.trans (by rw [h']))
          · exact hx1 (h.trans h'.symm)
      rw [D.spliceTurn_of_corner D.edge_edge hPq.1 hPq.2 hr']
      ring

/-- The turning of the smoothed code is odd. -/
theorem resolveTurn_edge {τ : D.Dart → ℤ} (hτ : ∀ d, τ (D.edge d) = -τ d)
    (x : (D.resolve v false).Dart) :
    D.resolveTurn v τ ((D.resolve v false).edge x) = -D.resolveTurn v τ x := by
  rw [resolveTurn, resolveTurn, resolveDart_edge, resolveEdge_eq_detach]
  exact spliceTurn_detach (detach_detach D.edge_edge _ _) (detach_ne D.edge_ne _ _)
    (Ne.symm (D.smooth_ne (fun _ => false) (v, 2)))
    (spliceTurn_detach D.edge_edge D.edge_ne (Ne.symm (D.smooth_ne (fun _ => false) (v, 0))) hτ
      (D.cornerTurn_smooth _ _)) (D.cornerTurn_smooth _ _) _

/-- **The smoothed code has the spliced turning as a turning.** -/
theorem isTurning_resolveTurn {τ : D.Dart → ℤ}
    (h : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) :
    IsTurning (D.resolve v false).rotPerm (D.resolve v false).edgePerm (fun _ => -1)
      (D.resolveTurn v τ) := by
  obtain ⟨τ₀, h₀⟩ := (D.resolve v false).exists_isTurning
  refine ⟨⟨h₀.involutive, h₀.ne, h₀.genusZero, h₀.vertex, D.resolveTurn_edge v h.odd⟩, fun x => ?_⟩
  obtain ⟨σ, hσ, hT⟩ := D.exists_isTurning_smoothed h (fun _ => false) {v}
  simp only [mem_singleton] at hσ hT
  set P := D.smooth (fun _ => false) with hP
  have hPv : ∀ x, (P x).1 = x.1 := D.smooth_fst _
  set f := σ * D.edgePerm
  set ι := D.resolveDart v false
  set g := (D.resolve v false).rotPerm * (D.resolve v false).edgePerm
  let len : (D.resolve v false).Dart → ℕ := fun z =>
    if (D.edge (ι z)).1 ≠ v then 1 else if (D.edge (P (D.edge (ι z)))).1 ≠ v then 2 else 3
  have hin : ∀ w, w.1 = v → σ w = P w := fun w hw => by rw [hσ, if_pos hw]
  have houtσ : ∀ w, w.1 ≠ v → σ w = D.rot w := fun w hw => by rw [hσ, if_neg hw]
  have hnot : ∀ w : D.Dart, w.1 = v → w ∉ Set.range ι := by
    rintro w hw ⟨z, rfl⟩
    exact skip_ne v z.1 hw
  have hg : ∀ z, ι (g z) = D.rot (D.resolveEdge v false (ι z)) := fun z => by
    rw [← D.resolveDart_edge v false z]
    rfl
  have hstep : ∀ z,
      ((f ^ len z) (ι z) = ι (g z) ∧ ∀ k, 0 < k → k < len z → (f ^ k) (ι z) ∉ Set.range ι) ∧
      ∑ k ∈ range (len z), stepTurn D.edgePerm
          (fun d => if d.1 = v then D.cornerTurn (fun _ => false) d else -1) τ ((f ^ k) (ι z)) =
        stepTurn (D.resolve v false).edgePerm (fun _ => -1) (D.resolveTurn v τ) z := by
    intro z
    have hd : (ι z).1 ≠ v := skip_ne v z.1
    have hlast := D.resolveEdge_fst_ne v false (ι z) hd
    rw [hg, stepTurn, resolveTurn, D.spliceTwiceTurn_eq v τ hd]
    unfold resolveEdge at hlast ⊢
    rw [if_neg hd] at hlast ⊢
    simp only [len, ← hP] at *
    set d := ι z
    by_cases h1 : (D.edge d).1 ≠ v
    · simp only [if_pos h1] at *
      refine ⟨⟨?_, fun k hk hk' => absurd hk' (by omega)⟩, ?_⟩
      · rw [pow_one]
        exact houtσ _ h1
      · simp [stepTurn, show D.edgePerm d = D.edge d from rfl, h1]
    simp only [if_neg h1] at *
    rw [not_not] at h1
    have f1 : f d = P (D.edge d) := hin _ h1
    have fv : (P (D.edge d)).1 = v := (hPv _).trans h1
    by_cases h2 : (D.edge (P (D.edge d))).1 ≠ v
    · simp only [if_pos h2] at *
      refine ⟨⟨?_, fun k hk hk' => ?_⟩, ?_⟩
      · rw [pow_two, Perm.mul_apply, f1]
        exact houtσ _ h2
      · obtain rfl : k = 1 := by omega
        rw [pow_one, f1]
        exact hnot _ fv
      · rw [sum_range_succ, sum_range_one, pow_zero, pow_one, Perm.one_apply, f1]
        simp [stepTurn, show D.edgePerm d = D.edge d from rfl,
          show D.edgePerm (P (D.edge d)) = D.edge (P (D.edge d)) from rfl, h1, h2]
        ring
    simp only [if_neg h2] at *
    rw [not_not] at h2
    have f2 : f (P (D.edge d)) = P (D.edge (P (D.edge d))) := hin _ h2
    have f12 : (f ^ 2) d = P (D.edge (P (D.edge d))) := by
      rw [pow_two]
      show f (f d) = _
      rw [f1, f2]
    have gv : (P (D.edge (P (D.edge d)))).1 = v := (hPv _).trans h2
    refine ⟨⟨?_, fun k hk hk' => ?_⟩, ?_⟩
    · rw [pow_succ' f 2, Perm.mul_apply, f12]
      exact houtσ _ hlast
    · interval_cases k
      · rw [pow_one, f1]
        exact hnot _ fv
      · rw [f12]
        exact hnot _ gv
    · rw [sum_range_succ, sum_range_succ, sum_range_one, pow_zero, pow_one, Perm.one_apply,
        f12, f1]
      simp [stepTurn, show D.edgePerm d = D.edge d from rfl,
        show D.edgePerm (P (D.edge d)) = D.edge (P (D.edge d)) from rfl,
        show D.edgePerm (P (D.edge (P (D.edge d)))) = D.edge (P (D.edge (P (D.edge d)))) from rfl,
        h1, h2, hlast]
      ring
  have hsum : cycleSum g (stepTurn (D.resolve v false).edgePerm (fun _ => -1)
      (D.resolveTurn v τ)) x = cycleSum f (stepTurn D.edgePerm
        (fun d => if d.1 = v then D.cornerTurn (fun _ => false) d else -1) τ) (ι x) := by
    rw [cycleSum_of_firstReturn (D.resolveDart_injective v false) (len := len)
      (fun z => by simp only [len]; split_ifs <;> omega) (fun z => (hstep z).1.1)
      (fun z => (hstep z).1.2)]
    exact sum_congr rfl fun z _ => ((hstep z).2).symm
  rw [hsum]
  exact hT.face (ι x)

/-- A closed arc at a smoothed corner turns once. -/
theorem loop_turning {τ : D.Dart → ℤ} (h : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) :
    (D.edge (v, 0) = D.smooth (fun _ => false) (v, 0) →
        τ (v, 0) + D.cornerTurn (fun _ => false) (D.smooth (fun _ => false) (v, 0)) = 4 ∨
        τ (v, 0) + D.cornerTurn (fun _ => false) (D.smooth (fun _ => false) (v, 0)) = -4) ∧
      (detach D.edge (v, 0) (D.smooth (fun _ => false) (v, 0)) (v, 2) =
          D.smooth (fun _ => false) (v, 2) →
        spliceTurn D.edge τ (D.cornerTurn fun _ => false) (v, 0)
              (D.smooth (fun _ => false) (v, 0)) (v, 2) +
            D.cornerTurn (fun _ => false) (D.smooth (fun _ => false) (v, 2)) = 4 ∨
          spliceTurn D.edge τ (D.cornerTurn fun _ => false) (v, 0)
              (D.smooth (fun _ => false) (v, 0)) (v, 2) +
            D.cornerTurn (fun _ => false) (D.smooth (fun _ => false) (v, 2)) = -4) := by
  obtain ⟨σ, hσ, hT⟩ := D.exists_isTurning_smoothed h (fun _ => false) {v}
  simp only [mem_singleton] at hσ hT
  set P := D.smooth (fun _ => false) with hP
  have hPP : ∀ x, P (P x) = x := D.smooth_involutive _
  set f := σ * D.edgePerm
  have hin : ∀ w, w.1 = v → σ w = P w := fun w hw => by rw [hσ, if_pos hw]
  have hPv : ∀ x, (P x).1 = x.1 := D.smooth_fst _
  have hE : ∀ x, D.edgePerm x = D.edge x := fun _ => rfl
  -- a cycle with one or two steps
  have hcyc : ∀ (x : D.Dart) (n : ℕ), 0 < n → (f ^ n) x = x →
      (∀ k, 0 < k → k < n → (f ^ k) x ≠ x) →
      cycleSum f (stepTurn D.edgePerm
          (fun d => if d.1 = v then D.cornerTurn (fun _ => false) d else -1) τ) x =
        ∑ k ∈ range n, stepTurn D.edgePerm
          (fun d => if d.1 = v then D.cornerTurn (fun _ => false) d else -1) τ ((f ^ k) x) := by
    intro x n hn hx hk
    have hu : (univ.filter fun y : Unit => (1 : Perm Unit).SameCycle () y) = univ := by
      ext ⟨⟩
      simp
    rw [cycleSum_of_firstReturn (g := (1 : Perm Unit)) (ι := fun _ => x)
      (fun _ _ _ => rfl) (len := fun _ => n) (fun _ => hn) (fun _ => hx)
      (fun _ k h0 h1 => by simpa [Set.range_const] using hk k h0 h1) _ ()]
    rw [cycleSum, hu, Fintype.univ_punit, sum_singleton]
  refine ⟨fun he => ?_, fun he => ?_⟩
  · have hf : f (v, 0) = (v, 0) := by
      show σ (D.edge (v, 0)) = _
      rw [he, hin _ (hPv _), hPP]
    have hface := hT.face (v, 0)
    rw [hcyc (v, 0) 1 Nat.one_pos (by rw [pow_one, hf]) (fun k h0 h1 => absurd h1 (by omega))]
      at hface
    simpa [stepTurn, show D.edgePerm (v, 0) = D.edge (v, 0) from rfl, he, hPv] using hface
  · obtain ⟨hac, had, hbc, hbd⟩ := D.zero_ne_two_smooth v (fun _ => false)
    set a : D.Dart := (v, 0) with ha
    set c : D.Dart := (v, 2) with hc
    have hab : a ≠ P a := Ne.symm (D.smooth_ne (fun _ => false) a)
    rw [detach_apply_of_ne D.edge_edge D.edge_ne hab (Ne.symm hac) (Ne.symm hbc)] at he
    have hface := hT.face c
    by_cases hq : D.edge c = a ∨ D.edge c = P a
    · rw [D.spliceTurn_of_corner D.edge_edge (Ne.symm hac) (Ne.symm hbc) hq]
      have hval : D.edge (P (D.edge c)) = P c := by
        rw [← he]
        rcases hq with hq | hq
        · rw [if_pos (by rw [← hq, D.edge_edge]), hq]
        · have h1 : c ≠ D.edge a := fun h' => hab (by rw [← hq, h', D.edge_edge])
          rw [if_neg h1, if_pos (by rw [← hq, D.edge_edge]), hq, hPP]
      have hqv : (D.edge c).1 = v := by rcases hq with hq | hq <;> simp [hq, ha, hPv]
      have f1 : f c = P (D.edge c) := hin _ hqv
      have f2 : f (P (D.edge c)) = c := by
        show σ (D.edge (P (D.edge c))) = c
        rw [hval, hin _ (by rw [hPv, hc]), hPP]
      have hne : P (D.edge c) ≠ c := by
        rcases hq with hq | hq <;> rw [hq]
        · exact hbc
        · rw [hPP]
          exact hac
      rw [hcyc c 2 (by omega) (by rw [pow_two, Perm.mul_apply, f1, f2]) (fun k h0 h1 => by
        obtain rfl : k = 1 := by omega
        rw [pow_one, f1]; exact hne)] at hface
      rw [sum_range_succ, sum_range_one, pow_zero, pow_one, Perm.one_apply, f1] at hface
      simp only [stepTurn, hE, hval, if_pos hqv, if_pos (show (P c).1 = v from hPv c)] at hface
      simpa only [← hP, add_assoc] using hface
    · rw [not_or] at hq
      rw [D.spliceTurn_of_ne D.edge_edge (Ne.symm hac) (Ne.symm hbc) hq.1 hq.2]
      rw [if_neg (fun h' => hq.1 (by rw [h', D.edge_edge])),
        if_neg (fun h' => hq.2 (by rw [h', D.edge_edge]))] at he
      have hf : f c = c := by
        show σ (D.edge c) = _
        rw [he, hin _ (by rw [hPv, hc]), hPP]
      rw [hcyc c 1 Nat.one_pos (by rw [pow_one, hf]) (fun k h0 h1 => absurd h1 (by omega))]
        at hface
      rw [sum_range_one, pow_zero, Perm.one_apply] at hface
      simp only [stepTurn, hE, he, if_pos (show (P c).1 = v from hPv c)] at hface
      exact hface

/-- The weight of a crossing of the smoothed code is that of the crossing of the code. -/
theorem localWeight_resolve {R : Type*} [CommRing R] (η A : Rˣ) (φ : PowerSeries ℤ →+* R)
    (N : ℕ) {m : D.Dart → ℤ} {m' : (D.resolve v false).Dart → ℤ}
    (hm : ∀ x, m' x = m (D.resolveDart v false x)) (c : (D.resolve v false).Crossing) :
    (D.resolve v false).localWeight η A φ N m' c = D.localWeight η A φ N m (skip v c) := by
  have hu : (D.resolve v false).underStart c = D.underStart (skip v c) := rfl
  simp only [localWeight, hu, hm, resolveDart]

/-- **The vertex sum of the smoothed code.** -/
theorem vertexSum_resolve {R : Type*} [CommRing R] (η A : Rˣ) (φ : PowerSeries ℤ →+* R)
    {τ : D.Dart → ℤ} (h : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) (N : ℕ) :
    (D.resolve v false).vertexSum η A φ (D.resolveTurn v τ) N =
      D.smoothedSum η A φ N τ v * loopWeight η N ^ D.loops := by
  classical
  obtain ⟨hl1, hl2⟩ := D.loop_turning v h
  obtain ⟨hac, had, hbc, hbd⟩ := D.zero_ne_two_smooth v (fun _ => false)
  set P := D.smooth (fun _ => false) with hP
  have hPP : ∀ x, P (P x) = x := D.smooth_involutive _
  set t := D.cornerTurn (fun _ => false)
  set a : D.Dart := (v, 0) with ha
  set c : D.Dart := (v, 2) with hc
  have hPv : ∀ x, (P x).1 = x.1 := D.smooth_fst _
  have hab : a ≠ P a := Ne.symm (D.smooth_ne (fun _ => false) a)
  have hcd : c ≠ P c := Ne.symm (D.smooth_ne (fun _ => false) c)
  have hmem : ∀ {x : D.Dart}, x.1 = v → x = a ∨ x = P a ∨ x = c ∨ x = P c :=
    D.eq_of_fst_eq v (fun _ => false)
  set e1 := detach D.edge a (P a) with he1
  set τ1 := spliceTurn D.edge τ t a (P a) with hτ1
  have h12 : ∀ x, e1 (e1 x) = x := detach_detach D.edge_edge _ _
  have h1ne : ∀ x, e1 x ≠ x := detach_ne D.edge_ne _ _
  have hτ1odd : ∀ x, τ1 (e1 x) = -τ1 x :=
    spliceTurn_detach D.edge_edge D.edge_ne hab h.odd (D.cornerTurn_smooth _ _)
  have he1a : e1 a = P a := detach_left D.edge_edge D.edge_ne hab
  have he1b : e1 (P a) = a := detach_right D.edge_ne hab
  set e2 := detach e1 c (P c) with he2
  have he2ab : e2 a = P a :=
    detach_of_pair h12 he1a hac hbc had hbd
  have he2cd : e2 c = P c := detach_left h12 h1ne hcd
  have h22 : ∀ x, e2 (e2 x) = x := detach_detach h12 _ _
  -- the sum over the darts of the crossing
  have hcorner : ∀ F : D.Dart → ℤ, ∑ j, F (v, j) = F a + F (P a) + (F c + F (P c)) := by
    intro F
    have hV : (univ : Finset (ZMod 4)).map ⟨Prod.mk v, Prod.mk_right_injective v⟩ =
        ({a, P a, c, P c} : Finset D.Dart) := by
      ext x
      simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_insert,
        mem_singleton]
      constructor
      · rintro ⟨j, rfl⟩
        exact hmem rfl
      · intro hx
        refine ⟨x.2, Prod.ext ?_ rfl⟩
        rcases hx with rfl | rfl | rfl | rfl <;> simp [hPv, ha, hc]
    rw [show ∑ j, F (v, j) = ∑ x ∈ (univ : Finset (ZMod 4)).map
      ⟨Prod.mk v, Prod.mk_right_injective v⟩, F x from
        (sum_map univ ⟨Prod.mk v, Prod.mk_right_injective v⟩ F).symm, hV,
      sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]), sum_pair hcd]
    ring
  -- the darts at `v` are cut out
  let W : (D.Dart → ℤ) → R := fun m => ∏ c ∈ univ.erase v, D.localWeight η A φ N m c
  have hW : ∀ m m', (∀ x : D.Dart, x.1 ≠ v → m x = m' x) → W m = W m' := by
    intro m m' hmm
    refine prod_congr rfl fun c' hc' => ?_
    have hne : c' ≠ v := (mem_erase.1 hc').1
    simp only [localWeight, hmm (c', _) hne]
  let F1 : (D.Dart → ℤ) → R := fun m => if m c + m (P c) = N then
    W m * ((η ^ (t c * (N - m c) + t (P c) * (N - m (P c))) : Rˣ) : R) else 0
  let F2 : (D.Dart → ℤ) → R := fun m => if m a = 0 then W m else 0
  have s1 := sum_splice D.edge_edge D.edge_ne hab η N h.odd (c := t)
    (D.cornerTurn_smooth _ _) hl1 F1 fun m m' hmm => by
      simp only [F1, hmm c (Ne.symm hac) (Ne.symm hbc), hmm (P c) (Ne.symm had) (Ne.symm hbd),
        hW m m' fun x hx => hmm x (fun e => hx (by rw [e]))
          (fun e => hx (by rw [e, hPv]))]
  have s2 := sum_splice h12 h1ne hcd η N hτ1odd (c := t) (D.cornerTurn_smooth _ _) hl2 F2
    fun m m' hmm => by
      simp only [F2, hmm a hac had,
        hW m m' fun x hx => hmm x (fun e => hx (by rw [e]))
          (fun e => hx (by rw [e, hPv]))]
  have hLHS : D.smoothedSum η A φ N τ v =
      ∑ m ∈ (pairValues D.edge N).filter (fun m : D.Dart → ℤ => m a + m (P a) = N), F1 m *
        ((η ^ (∑ x, τ x * m x + (t a * (N - m a) + t (P a) * (N - m (P a)))) : Rˣ) : R) := by
    rw [smoothedSum, smoothedValues]
    simp only [F1, ite_mul, zero_mul, ← hP]
    rw [← sum_filter, filter_filter]
    refine sum_congr (filter_congr fun m _ => ?_) fun m _ => ?_
    · refine ⟨fun hj => ⟨by linarith [hj 0], by linarith [hj 2]⟩, fun hj j => ?_⟩
      rcases hmem (x := ((v, j) : D.Dart)) rfl with e | e | e | e <;> rw [e]
      · linarith [hj.1]
      · rw [hPP]; linarith [hj.1]
      · linarith [hj.2]
      · rw [hPP]; linarith [hj.2]
    · rw [hcorner fun x => t x * (N - m x), ← add_assoc, zpow_add, Units.val_mul]
      simp only [W]
      ring
  have hmid : ∑ m ∈ (pairValues e1 N).filter (fun m : D.Dart → ℤ => m a = 0), F1 m *
        ((η ^ ∑ x, τ1 x * m x : Rˣ) : R) =
      ∑ m ∈ (pairValues e1 N).filter (fun m : D.Dart → ℤ => m c + m (P c) = N), F2 m *
        ((η ^ (∑ x, τ1 x * m x + (t c * (N - m c) + t (P c) * (N - m (P c)))) : Rˣ) : R) := by
    simp only [F1, F2, ite_mul, zero_mul]
    rw [← sum_filter, ← sum_filter, filter_filter, filter_filter]
    refine sum_congr (filter_congr fun m _ => and_comm) fun m _ => ?_
    simp only [zpow_add, Units.val_mul]
    ring
  -- the states of the smoothed code
  have hlast : ∑ m ∈ (pairValues e2 N).filter (fun m : D.Dart → ℤ => m c = 0), F2 m *
        ((η ^ ∑ x, D.spliceTwiceTurn v τ x * m x : Rˣ) : R) =
      ∑ m ∈ (D.resolve v false).arcValues N,
        ((η ^ ∑ x, D.resolveTurn v τ x * m x : Rˣ) : R) *
          ∏ c', (D.resolve v false).localWeight η A φ N m c' := by
    simp only [F2, ite_mul, zero_mul]
    rw [← sum_filter, filter_filter]
    let back : ((D.resolve v false).Dart → ℤ) → D.Dart → ℤ := fun m' x =>
      if hx : x.1 = v then (if x = P a ∨ x = P c then (N : ℤ) else 0)
      else m' (unskip v x.1 hx, x.2)
    have hzero : ∀ x : D.Dart, x.1 = v → D.spliceTwiceTurn v τ x = 0 := by
      intro x hx
      rcases hmem hx with e | e | e | e <;> rw [e]
      · rw [spliceTwiceTurn, spliceTurn, if_neg fun e' => Or.elim e' hac had,
          if_neg fun e' => hbc (he1a.symm.trans ((congrArg e1 e').trans (h12 c))),
          if_neg fun e' => hbd (he1a.symm.trans ((congrArg e1 e').trans (h12 (P c)))),
          spliceTurn, if_pos (Or.inl rfl)]
      · rw [spliceTwiceTurn, spliceTurn, if_neg fun e' => Or.elim e' hbc hbd,
          if_neg fun e' => hac (he1b.symm.trans ((congrArg e1 e').trans (h12 c))),
          if_neg fun e' => had (he1b.symm.trans ((congrArg e1 e').trans (h12 (P c)))),
          spliceTurn, if_pos (Or.inr rfl)]
      · rw [spliceTwiceTurn, spliceTurn, if_pos (Or.inl rfl)]
      · rw [spliceTwiceTurn, spliceTurn, if_pos (Or.inr rfl)]
    have hback : ∀ m' x, back m' (D.resolveDart v false x) = m' x := fun m' x => by
      simp only [back, resolveDart]
      rw [dif_neg (skip_ne v x.1)]
      exact congrArg m' (Prod.ext (unskip_skip v x.1) rfl)
    refine sum_bij' (fun m _ x => m (D.resolveDart v false x)) (fun m' _ => back m')
      ?_ ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm, -⟩ := mem_filter.1 hm
      obtain ⟨hb, he⟩ := mem_pairValues.1 hm
      refine mem_pairValues.2 ⟨fun x => hb _, fun x => ?_⟩
      show m (D.resolveDart v false ((D.resolve v false).edge x)) = _
      rw [resolveDart_edge, resolveEdge_eq_detach]
      exact he _
    · intro m' hm'
      obtain ⟨hb, he⟩ := mem_pairValues.1 hm'
      have ha0 : back m' a = 0 := (dif_pos rfl).trans (if_neg fun h' => Or.elim h' hab had)
      have hb0 : back m' (P a) = N := (dif_pos (hPv a)).trans (if_pos (Or.inl rfl))
      have hc0 : back m' c = 0 :=
        (dif_pos rfl).trans (if_neg fun h' => Or.elim h' (Ne.symm hbc) hcd)
      have hd0 : back m' (P c) = N := (dif_pos (hPv c)).trans (if_pos (Or.inr rfl))
      refine mem_filter.2 ⟨mem_pairValues.2 ⟨fun x => ?_, fun x => ?_⟩, hc0, ha0⟩
      · simp only [back]
        split_ifs with hx hx'
        · exact ⟨by omega, le_rfl⟩
        · exact ⟨le_rfl, by omega⟩
        · exact hb _
      · by_cases hx : x.1 = v
        · rcases hmem hx with e | e | e | e <;> rw [e]
          · rw [he2ab, ha0, hb0, sub_zero]
          · rw [← he2ab, h22, he2ab, ha0, hb0, sub_self]
          · rw [he2cd, hc0, hd0, sub_zero]
          · rw [← he2cd, h22, he2cd, hc0, hd0, sub_self]
        · have hy : D.resolveDart v false (unskip v x.1 hx, x.2) = x :=
            Prod.ext (skip_unskip v _ hx) rfl
          rw [← hy, hback, show e2 (D.resolveDart v false (unskip v x.1 hx, x.2)) =
            D.resolveDart v false ((D.resolve v false).edge (unskip v x.1 hx, x.2)) by
              rw [resolveDart_edge, resolveEdge_eq_detach], hback]
          exact he _
    · intro m hm
      obtain ⟨hm, hmc, hma⟩ := mem_filter.1 hm
      obtain ⟨-, he⟩ := mem_pairValues.1 hm
      funext x
      simp only [back, resolveDart]
      split_ifs with hx hx'
      · rcases hx' with rfl | rfl
        · rw [← he2ab, he, hma, sub_zero]
        · rw [← he2cd, he, hmc, sub_zero]
      · rcases hmem hx with rfl | rfl | rfl | rfl
        · exact hma.symm
        · exact absurd (Or.inl rfl) hx'
        · exact hmc.symm
        · exact absurd (Or.inr rfl) hx'
      · rw [skip_unskip]
    · intro m' _
      funext x
      exact hback m' x
    · intro m _
      have hexp : ∑ x, D.spliceTwiceTurn v τ x * m x =
          ∑ x, D.resolveTurn v τ x * m (D.resolveDart v false x) := by
        rw [← sum_filter_add_sum_filter_not univ (fun x : D.Dart => x.1 = v),
          sum_eq_zero (s := univ.filter fun x : D.Dart => x.1 = v)
            fun x hx => by rw [hzero x (mem_filter.1 hx).2, zero_mul], zero_add]
        refine sum_bij' (fun x hx => (unskip v x.1 (mem_filter.1 hx).2, x.2))
          (fun y _ => D.resolveDart v false y) (fun x _ => mem_univ _)
          (fun y _ => mem_filter.2 ⟨mem_univ _, skip_ne v y.1⟩)
          (fun x hx => Prod.ext (skip_unskip v x.1 (mem_filter.1 hx).2) rfl)
          (fun y _ => Prod.ext (unskip_skip v y.1) rfl) fun x hx => ?_
        have hy : D.resolveDart v false (unskip v x.1 (mem_filter.1 hx).2, x.2) = x :=
          Prod.ext (skip_unskip v x.1 (mem_filter.1 hx).2) rfl
        rw [resolveTurn, hy]
      rw [hexp, mul_comm]
      congr 1
      refine prod_bij' (fun c' hc' => unskip v c' (mem_erase.1 hc').1) (fun y _ => skip v y)
        (fun _ _ => mem_univ _) (fun y _ => mem_erase.2 ⟨skip_ne v y, mem_univ _⟩)
        (fun c' _ => skip_unskip v _ _) (fun y _ => unskip_skip v y) fun c' hc' => ?_
      rw [D.localWeight_resolve v η A φ N
        (m' := fun x => m (D.resolveDart v false x)) (m := m) (fun _ => rfl)
        (unskip v c' (mem_erase.1 hc').1), skip_unskip]
  rw [vertexSum, sum_vertexWeight_eq_sum_prod, hLHS, s1, hmid, s2]
  rw [show spliceTurn e1 τ1 t c (P c) = D.spliceTwiceTurn v τ from rfl, hlast]
  have hloops : (D.resolve v false).loops = D.loops +
      ((if D.edge a = P a then 1 else 0) + if e1 c = P c then 1 else 0) := by
    show D.loops + D.resolveLoops v false = _
    rw [resolveLoops_eq_detach]
  rw [hloops, pow_add, pow_add]
  split_ifs <;> simp only [pow_one, pow_zero] <;> ring

end PD

end Diagram
