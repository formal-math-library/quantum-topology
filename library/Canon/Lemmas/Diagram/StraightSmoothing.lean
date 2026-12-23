/-
Circles that run straight through the crossings with auxiliary strands, and a path along one.
-/
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.CircleWinding
import Mathlib.Data.Rat.Floor

/-!
# Circles of the main strands of a planar code and auxiliary paths

Some strands of a planar code are auxiliary, the others are main.  A state smooths the crossings
of two main strands; at the other crossings the main strands run straight.  The resulting circles
of the main strands bound, and a path along auxiliary strands that meets main strands only meets
each of them in an alternating sum that is `-1`, `0` or `1`.

## Main results

* `Diagram.PD.IsPlanar.exists_main_side`: a circle of the main strands has two sides.
* `Diagram.PD.IsPlanar.abs_alternatingSum_le_one`: the alternating sum along a path.
-/

namespace Diagram

namespace PD

variable {D : PD} {M : D.Dart → Bool}

/-- The pairing of the main darts at the crossings: the smoothing where both strands are main,
straight on otherwise. -/
def mainPair (D : PD) (M : D.Dart → Bool) (s : D.State) (d : D.Dart) : D.Dart :=
  if M d = true ∧ M (D.rot d) = true then D.smooth s d else D.opp d

/-- A checkerboard colouring of the main strands: it changes across their arcs only. -/
theorem IsPlanar.exists_main_checkerboard (hD : D.IsPlanar) (o : D.Orientation)
    (hMe : ∀ d, M (D.edge d) = M d) (hMo : ∀ d, M (D.opp d) = M d) :
    ∃ χ : D.Dart → Bool, (∀ d, χ (D.rot (D.edge d)) = χ d) ∧
      ∀ d, χ (D.edge d) = if M d = true then !χ d else χ d := by
  obtain ⟨χ₀, h1, h2⟩ := hD.exists_checkerboard
  set z : D.Dart → ℤ := fun d => if M d = true then 0 else if o.out d = true then 1 else -1
    with hz
  have hze : ∀ d, z (D.edge d) = -z d := fun d => by
    simp only [hz, hMe, o.out_edge]
    cases M d <;> cases o.out d <;> simp
  have hzo : ∀ d, z (D.opp d) = -z d := fun d => by
    simp only [hz, hMo, o.out_opp]
    cases M d <;> cases o.out d <;> simp
  have hzc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0 := fun c => by
    have e : ∀ f : ZMod 4 → ℤ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
    have h0 : z (c, 2) = -z (c, 0) := by rw [← hzo (c, 0)]; rfl
    have h3 : z (c, 3) = -z (c, 1) := by rw [← hzo (c, 1)]; rfl
    rw [e, h0, h3]
    ring
  obtain ⟨g, hg, hjump⟩ := hD.exists_flow_potential z hze hzc
  set p : D.Dart → Bool := fun d => decide (Odd (Int.floor (g d))) with hp
  refine ⟨fun d => xor (χ₀ d) (p d), fun d => ?_, fun d => ?_⟩
  · simp only [hp, hg, h1]
  · have hfl : Int.floor (g d) = Int.floor (g (D.edge d)) + z d := by
      rw [← Int.floor_add_intCast]
      congr 1
      linarith [hjump d]
    have hpe : p (D.edge d) = if M d = true then p d else !p d := by
      simp only [hp, hfl, hz]
      by_cases hd : M d = true
      · simp [hd]
      · simp only [hd]
        by_cases ho : o.out d = true <;> simp [ho, parity_simps, ← Int.not_even_iff_odd]
    simp only [h2, hpe]
    cases M d <;> cases χ₀ d <;> cases p d <;> rfl

/-- The partner of a main dart at a crossing has the other colour. -/
theorem mainPair_colour (hMo : ∀ d, M (D.opp d) = M d)
    {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = if M d = true then !χ d else χ d) (s : D.State) {d : D.Dart}
    (hd : M d = true) : χ (D.mainPair M s d) = !χ d ∧ M (D.mainPair M s d) = true := by
  have hrot : ∀ d, χ (D.rot d) = if M d = true then !χ d else χ d := fun d => by
    have h := h1 (D.edge d)
    rw [D.edge_edge] at h
    rw [h, h2]
  by_cases hr : M (D.rot d) = true
  · rw [mainPair, if_pos ⟨hd, hr⟩]
    rcases D.smooth_eq_rot_or s d with h | h
    · rw [h, hrot, if_pos hd]
      exact ⟨rfl, hr⟩
    · have hb : M (D.smooth s d) = true := by
        have e : D.smooth s d = D.opp (D.rot d) := by
          apply (Function.Injective.eq_iff (f := D.rot) (fun a b hab => by
            simpa [rot, Prod.ext_iff] using hab)).1
          rw [h]
          simp only [rot, opp]
          exact Prod.ext rfl (show d.2 = d.2 + 1 + 2 + 1 by
            rw [add_assoc, add_assoc]; simp [show (1 : ZMod 4) + (2 + 1) = 0 by decide])
        rw [e, hMo]
        exact hr
      have h' := hrot (D.smooth s d)
      rw [h, if_pos hb] at h'
      exact ⟨by rw [h', Bool.not_not], hb⟩
  · rw [mainPair, if_neg fun h => hr h.2, hMo, ← D.rot_rot d, hrot, if_neg hr, hrot, if_pos hd]
    exact ⟨rfl, hd⟩

/-- The pairing of the main darts is an involution. -/
theorem mainPair_mainPair (hMo : ∀ d, M (D.opp d) = M d)
    (s : D.State) (d : D.Dart) : D.mainPair M s (D.mainPair M s d) = d := by
  by_cases h : M d = true ∧ M (D.rot d) = true
  · have hall : ∀ i, M (d.1, d.2 + i) = true := by
      intro i
      have h4 : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
      rcases h4 i with rfl | rfl | rfl | rfl
      · simpa using h.1
      · exact h.2
      · exact (hMo d).trans h.1
      · have := (hMo (D.rot d)).trans h.2
        simpa [opp, rot, add_assoc, show (1 : ZMod 4) + 2 = 3 by decide] using this
    have hs : M (D.smooth s d) = true ∧ M (D.rot (D.smooth s d)) = true := by
      unfold smooth
      split_ifs
      · exact ⟨hall 1, by simpa [rot, add_assoc] using hall (1 + 1)⟩
      · exact ⟨by simpa [sub_eq_add_neg] using hall (-1), by simpa [rot] using hall 0⟩
    rw [mainPair, show D.mainPair M s d = D.smooth s d from if_pos h, if_pos hs,
      D.smooth_involutive s d]
  · have hs : ¬ (M (D.opp d) = true ∧ M (D.rot (D.opp d)) = true) := fun hc => h ⟨by
      rw [← hMo]; exact hc.1, by
      rw [← hMo, show D.opp (D.rot d) = D.rot (D.opp d) from
        Prod.ext rfl (add_right_comm _ _ _)]
      exact hc.2⟩
    rw [mainPair, show D.mainPair M s d = D.opp d from if_neg h, if_neg hs, D.opp_opp]

/-- A circle of the main strands: the class of a main dart under the arcs and the pairing. -/
def MainCircleRel (D : PD) (M : D.Dart → Bool) (s : D.State) : D.Dart → D.Dart → Prop :=
  Relation.EqvGen fun a b => b = D.edge a ∨ b = D.mainPair M s a

/-- **A circle of the main strands has two sides.** -/
theorem IsPlanar.exists_main_side (hD : D.IsPlanar) (hMe : ∀ d, M (D.edge d) = M d)
    (hMo : ∀ d, M (D.opp d) = M d) {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = if M d = true then !χ d else χ d) (s : D.State) {d₀ : D.Dart}
    (hd₀ : M d₀ = true) [DecidablePred (D.MainCircleRel M s d₀)] :
    ∃ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) ∧ (∀ d, 0 ≤ g d ∧ g d ≤ 1) ∧
      ∀ d, g d - g (D.edge d) =
        if D.MainCircleRel M s d₀ d then (if χ d = true then 1 else -1) else 0 := by
  set K : D.Dart → Prop := D.MainCircleRel M s d₀ with hK
  have hKe : ∀ d, K (D.edge d) ↔ K d := fun d =>
    ⟨fun h => Relation.EqvGen.trans _ _ _ h
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))),
    fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.rel _ _ (Or.inl rfl))⟩
  have hKp : ∀ d, K (D.mainPair M s d) ↔ K d := fun d =>
    ⟨fun h => Relation.EqvGen.trans _ _ _ h
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))),
    fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.rel _ _ (Or.inr rfl))⟩
  have hMp : ∀ d, M (D.mainPair M s d) = M d := by
    intro d
    cases hd : M d
    · rw [mainPair, if_neg (by simp [hd]), hMo, hd]
    · exact (mainPair_colour hMo h1 h2 s hd).2
  have hKM : ∀ d, K d → M d = true := by
    intro d hd
    suffices H : ∀ a b, D.MainCircleRel M s a b → (M a = M b) from (H d₀ d hd).symm.trans hd₀
    intro a b h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact (hMe a).symm
      · exact (hMp a).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  set z : D.Dart → ℤ := fun d => if K d then (if χ d = true then 1 else -1) else 0 with hz
  have hze : ∀ d, z (D.edge d) = -z d := by
    intro d
    by_cases hd : K d
    · simp only [hz, if_pos hd, if_pos ((hKe d).2 hd), h2, hKM d hd]
      cases χ d <;> simp
    · simp [hz, if_neg hd, if_neg (mt (hKe d).1 hd)]
  have hzs : ∀ d, z (D.mainPair M s d) = -z d := by
    intro d
    by_cases hd : K d
    · simp only [hz, if_pos hd, if_pos ((hKp d).2 hd),
        (mainPair_colour hMo h1 h2 s (hKM d hd)).1]
      cases χ d <;> simp
    · simp [hz, if_neg hd, if_neg (mt (hKp d).1 hd)]
  have hfst : ∀ d, (D.mainPair M s d).1 = d.1 := by
    intro d
    unfold mainPair
    split_ifs
    · exact D.smooth_fst s d
    · rfl
  have hzc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0 := by
    intro c
    have hinv : Function.Involutive fun i : ZMod 4 => (D.mainPair M s (c, i)).2 := by
      intro i
      have h := mainPair_mainPair hMo s (c, i)
      have hc : D.mainPair M s (c, i) = (c, (D.mainPair M s (c, i)).2) :=
        Prod.ext (hfst (c, i)) rfl
      rw [hc] at h
      exact congrArg Prod.snd h
    have hneg : ∀ i : ZMod 4, z (c, (D.mainPair M s (c, i)).2) = -z (c, i) := by
      intro i
      rw [← hzs (c, i)]
      exact congrArg z (Prod.ext (hfst (c, i)).symm rfl)
    have h := Equiv.sum_comp hinv.toPerm fun i : ZMod 4 => z (c, i)
    simp only [Function.Involutive.coe_toPerm, hneg, Finset.sum_neg_distrib] at h
    linarith
  obtain ⟨g, hg, hjump⟩ := hD.exists_flow_potential z hze hzc
  have hface : ∀ d, g (D.rot d) = g (D.edge d) := by
    intro d
    have h := hg (D.edge d)
    rwa [D.edge_edge] at h
  -- the larger of the values on the two sides is the same along the circle
  set hi : D.Dart → ℚ := fun d => max (g d) (g (D.edge d)) with hhi
  have hhi_edge : ∀ d, hi (D.edge d) = hi d := by
    intro d
    simp only [hhi, D.edge_edge, max_comm]
  have hhi_rot : ∀ a, K a → K (D.rot a) → z (D.rot a) = -z a → hi (D.rot a) = hi a := by
    intro a ha hra hzr
    have ja := hjump a
    have jb := hjump (D.rot a)
    rw [hzr, hface a] at jb
    push_cast at jb
    simp only [hhi, hface a]
    rw [show g (D.edge (D.rot a)) = g a by linarith, max_comm]
  have hhi_pair : ∀ d, K d → hi (D.mainPair M s d) = hi d := by
    intro d hd
    have hp := (hKp d).2 hd
    have hzp := hzs d
    by_cases hr : M (D.rot d) = true
    · have e : D.mainPair M s d = D.smooth s d := if_pos ⟨hKM d hd, hr⟩
      rw [e] at hp hzp ⊢
      rcases D.smooth_eq_rot_or s d with h | h
      · rw [h] at hp hzp ⊢
        exact hhi_rot d hd hp hzp
      · have h' := hhi_rot _ hp (by rw [h]; exact hd) (by rw [h, hzp, neg_neg])
        rw [h] at h'
        exact h'.symm
    · -- straight on across an auxiliary strand
      have e : D.mainPair M s d = D.opp d := if_neg fun h => hr h.2
      rw [e] at hp hzp ⊢
      have hr0 : z (D.rot d) = 0 := if_neg fun h => hr (hKM _ h)
      have ja := hjump d
      have jb := hjump (D.rot d)
      have jc := hjump (D.opp d)
      rw [hr0] at jb
      rw [hzp] at jc
      push_cast at jb jc
      have e1 : g (D.opp d) = g (D.edge d) := by
        rw [← D.rot_rot d, hface (D.rot d), ← hface d]
        linarith
      simp only [hhi, e1]
      rw [show g (D.edge (D.opp d)) = g d by linarith, max_comm]
  have hconst : ∀ d, K d → hi d = hi d₀ := by
    intro d hd
    suffices H : ∀ a b, D.MainCircleRel M s a b → (K a → hi a = hi b) ∧ (K a ↔ K b) from
      ((H d₀ d hd).1 (Relation.EqvGen.refl _)).symm
    intro a b h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact ⟨fun _ => (hhi_edge a).symm, (hKe a).symm⟩
      · exact ⟨fun ha => (hhi_pair a ha).symm, (hKp a).symm⟩
    | refl a => exact ⟨fun _ => rfl, Iff.rfl⟩
    | symm a b _ ih => exact ⟨fun hb => (ih.1 (ih.2.2 hb)).symm, ih.2.symm⟩
    | trans a b c _ _ ih ih' =>
      exact ⟨fun ha => (ih.1 ha).trans (ih'.1 (ih.2.1 ha)), ih.2.trans ih'.2⟩
  refine ⟨fun d => min (max (g d - (hi d₀ - 1)) 0) 1, fun d => ?_, fun d => ⟨?_, ?_⟩, fun d => ?_⟩
  · simp only [hg d]
  · exact le_min (le_max_right _ _) zero_le_one
  · exact min_le_right _ _
  · have h := hjump d
    by_cases hd : K d
    · have hv := hconst d hd
      simp only [hz, if_pos hd] at h ⊢
      simp only [hhi] at hv ⊢
      by_cases hχ : χ d = true
      · rw [if_pos hχ] at h ⊢
        push_cast at h
        rw [max_eq_left (by linarith)] at hv
        rw [← hv, show g d - (g d - 1) = 1 by ring,
          show g (D.edge d) - (g d - 1) = 0 by linarith]
        norm_num
        exact hd
      · rw [if_neg hχ] at h ⊢
        push_cast at h
        rw [max_eq_right (by linarith)] at hv
        rw [← hv, show g (D.edge d) - (g (D.edge d) - 1) = 1 by ring,
          show g d - (g (D.edge d) - 1) = 0 by linarith]
        norm_num
        exact hd
    · simp only [hz, if_neg hd] at h ⊢
      push_cast at h
      rw [show g d = g (D.edge d) by linarith, sub_self, if_neg]
      exact hd

open Classical in
/-- **The alternating sum along an auxiliary path.**  Let `u 0, u 1, …, u N` be darts of auxiliary
strands, each reached from the one before along its arc and straight across a crossing with a
main strand.  Then the crossings of the path with one circle of the main strands have an
alternating sum of absolute value at most one. -/
theorem IsPlanar.abs_alternatingSum_le_one (hD : D.IsPlanar) (o : D.Orientation)
    (hMe : ∀ d, M (D.edge d) = M d) (hMo : ∀ d, M (D.opp d) = M d) (s : D.State) {d₀ : D.Dart}
    (hd₀ : M d₀ = true) {N : ℕ} (u : ℕ → D.Dart) (haux : M (u 0) = false)
    (hnext : ∀ i < N, u (i + 1) = D.opp (D.edge (u i)))
    (hmain : ∀ i < N, M (D.rot (D.edge (u i))) = true) :
    |∑ i ∈ Finset.range N,
        (-1 : ℤ) ^ i * if D.MainCircleRel M s d₀ (D.rot (D.edge (u i))) then 1 else 0| ≤ 1 := by
  obtain ⟨χ, h1, h2⟩ := hD.exists_main_checkerboard o hMe hMo
  obtain ⟨g, hg, hbd, hjump⟩ := hD.exists_main_side hMe hMo h1 h2 s hd₀
  have hu : ∀ i ≤ N, M (u i) = false := by
    intro i hi
    induction i with
    | zero => exact haux
    | succ i ih => rw [hnext i hi, hMo, hMe, ih (Nat.le_of_succ_le hi)]
  have hK0 : ∀ d, M d = false → g (D.edge d) = g d := by
    intro d hd
    have h := hjump d
    rw [if_neg fun hK => ?_] at h
    · linarith
    · have key : ∀ a b, D.MainCircleRel M s a b → M a = M b := by
        intro a b hab
        induction hab with
        | rel a b hab =>
          rcases hab with rfl | rfl
          · exact (hMe a).symm
          · cases ha : M a
            · rw [mainPair, if_neg (by simp [ha]), hMo, ha]
            · exact (mainPair_colour hMo h1 h2 s ha).2.symm
        | refl a => rfl
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ ih ih' => exact ih.trans ih'
      rw [← key _ _ hK, hd₀] at hd
      simp at hd
  have hface : ∀ (f : D.Dart → ℚ), (∀ d, f (D.rot (D.edge d)) = f d) → ∀ d,
      f (D.rot d) = f (D.edge d) := fun f hf d => by
    have h := hf (D.edge d)
    rwa [D.edge_edge] at h
  -- one step along the path
  have hcol : ∀ i < N, χ (u (i + 1)) = !χ (u i) := by
    intro i hi
    rw [hnext i hi, ← D.rot_rot (D.edge (u i))]
    have hb := hmain i hi
    have e : χ (D.rot (D.edge (u i))) = χ (u i) := h1 (u i)
    have h := h1 (D.edge (D.rot (D.edge (u i))))
    rw [D.edge_edge] at h
    rw [h, h2, if_pos hb, e]
  have hstep : ∀ i < N, g (u (i + 1)) - g (u i) =
      -(if D.MainCircleRel M s d₀ (D.rot (D.edge (u i))) then
        (if χ (u i) = true then 1 else -1) else 0) := by
    intro i hi
    have hb := hjump (D.rot (D.edge (u i)))
    rw [h1 (u i), hg (u i)] at hb
    rw [hnext i hi, ← D.rot_rot (D.edge (u i)), hface g hg (D.rot (D.edge (u i)))]
    linarith
  set σ : ℤ := if χ (u 0) = true then 1 else -1 with hσ
  have hsign : ∀ i ≤ N, (if χ (u i) = true then 1 else -1 : ℚ) = (-1) ^ i * σ := by
    intro i hi
    induction i with
    | zero => simp only [hσ, pow_zero, one_mul]; split_ifs <;> simp
    | succ i ih =>
      have h := ih (Nat.le_of_succ_le hi)
      rw [hcol i hi, pow_succ]
      cases hc : χ (u i) <;> simp [hc] at h ⊢ <;> linarith
  have htel : (σ : ℚ) * (∑ i ∈ Finset.range N,
      (-1 : ℤ) ^ i * if D.MainCircleRel M s d₀ (D.rot (D.edge (u i))) then 1 else 0 : ℤ) =
      g (u 0) - g (u N) := by
    rw [← Finset.sum_range_sub' (fun i => g (u i)) N, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have h := hstep i hi'
    rw [hsign i hi'.le] at h
    push_cast
    split_ifs at h ⊢ <;> linarith
  have habs : |(σ : ℚ) * (∑ i ∈ Finset.range N,
      (-1 : ℤ) ^ i * if D.MainCircleRel M s d₀ (D.rot (D.edge (u i))) then 1 else 0 : ℤ)| ≤ 1 := by
    rw [htel, abs_le]
    constructor <;> linarith [hbd (u 0), hbd (u N)]
  rw [abs_mul, ← Int.cast_abs, ← Int.cast_abs,
    show |σ| = 1 by simp only [hσ]; split_ifs <;> simp, Int.cast_one, one_mul] at habs
  exact_mod_cast habs

end PD

end Diagram
