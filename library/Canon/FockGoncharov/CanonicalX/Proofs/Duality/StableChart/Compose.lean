import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Turns

/-!
# Stable charts of compatible points with one leg each

For finitely many compatible points, each with one leg in some chart, and a finite set of
`X`-points, a word that returns to the first chart and fixes the compatible points takes all the
`X`-points to points that satisfy the first criterion. The points are treated one after the other:
repeating the period of one of them makes its coefficient large, so that the flips between the
charts meet no conflict of signs.

## Main statements

* `exists_stable_family`: the statement for the family.
* `exists_stable_of_decomposition`: for a point a multiple of whose shear is the sum of theirs.
-/

namespace ConjectureProofs.FGDuality.StableChart

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Function IXFlip

variable {E : Type*} [DecidableEq E] [Fintype E] {Γ : TrivalentRibbonGraph E}

/-- The sum along a segment is linear in the weight. -/
theorem segmentSum_sum {ι : Type*} [Fintype ι] (x : E → ℤ) (c : ι → ℤ) (s : ι → E → ℤ)
    (t : (E × Bool) × ℤ) (n : ℕ) :
    segmentSum Γ x (∑ i, c i • s i) t n = ∑ i, c i * segmentSum Γ x (s i) t n := by
  simp only [segmentSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- The first criterion for a multiple of a sum follows from the criteria for the summands. -/
theorem leftRightNonneg_of_sum {ι : Type*} [Fintype ι] {N : ℤ} (hN : 0 < N) {x v : E → ℤ}
    {s : ι → E → ℤ} (hx : N • x = ∑ i, s i) (h : ∀ i, LeftRightNonneg Γ (s i) v) :
    LeftRightNonneg Γ x v := by
  rw [leftRightNonneg_iff_rightLeftNonpos]
  intro t ht n hn
  have h1 : segmentSum Γ v (N • x) t n = N * segmentSum Γ v x t n := by
    simpa using segmentSum_sum (Γ := Γ) v (fun _ : Unit => N) (fun _ => x) t n
  have h2 : segmentSum Γ v (N • x) t n ≤ 0 := by
    rw [hx, show ∑ i, s i = ∑ i, (1 : ℤ) • s i from by simp, segmentSum_sum]
    exact Finset.sum_nonpos fun i _ => by
      rw [one_mul]
      exact (leftRightNonneg_iff_rightLeftNonpos Γ _ _).1 (h i) t ht n hn
  rw [h1] at h2
  by_contra hpos
  exact not_lt.2 h2 (mul_pos hN (not_le.1 hpos))

/-- Along a positive word the first criterion for a compatible point is kept. -/
theorem leftRightNonneg_posWord (w : List E) :
    ∀ {Γ : TrivalentRibbonGraph E} {a b v : E → ℤ}, PosWord Γ a w → Compatible Γ a b →
      LeftRightNonneg Γ (shear Γ b) v →
      LeftRightNonneg (flips Γ w) (shear (flips Γ w) (tropAChart Γ b w)) (tropXChart Γ v w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons k w ih =>
    intro Γ a b v hw hab h
    obtain ⟨hk, hs, hw⟩ := hw
    refine ih hw (hab.flip k) ?_
    rw [shear_tropAFlip]
    refine h.flip hk ?_
    rcases (nonneg_of_mul_nonneg_right (hab.mul_nonneg k) hs).lt_or_eq with hb | hb
    · exact mul_nonneg hb.le (coord_nonneg_of_leftRightNonneg Γ h hb)
    · rw [← hb, zero_mul]

variable {ι : Type*} [Fintype ι]

/-- The state of one `X`-point: it is near a non-negative combination of the shears of the
family, and for the treated members it satisfies the first criterion and either the second one
or the coefficient is large. -/
def IsTreated (Γ : TrivalentRibbonGraph E) (g : ι → E → ℤ) (S : Finset ι) (B R : ℤ) (v : E → ℤ) :
    Prop :=
  ∃ c : ι → ℤ, (∀ j, 0 ≤ c j) ∧ (∀ e, |v e - (∑ j, c j • shear Γ (g j)) e| ≤ B) ∧
    ∀ j ∈ S, LeftRightNonneg Γ (shear Γ (g j)) v ∧
      (RightLeftNonpos Γ (shear Γ (g j)) v ∨ R < c j)

/-- **Travel.** Along any word a treated point stays treated, with a larger error, when its large
coefficients exceed that error. -/
theorem IsTreated.chart (w : List E) : ∀ {Γ : TrivalentRibbonGraph E} {g : ι → E → ℤ}
    {S : Finset ι} {B R : ℤ} {v : E → ℤ}, (∀ i j, Compatible Γ (g i) (g j)) →
      5 ^ w.length * B ≤ R → IsTreated Γ g S B R v →
      IsTreated (flips Γ w) (fun j => tropAChart Γ (g j) w) S (5 ^ w.length * B) R
        (tropXChart Γ v w) := by
  induction w with
  | nil =>
    intro Γ g S B R v _ _ h
    rw [List.length_nil, pow_zero, one_mul]
    exact h
  | cons k w ih =>
    intro Γ g S B R v hg hR h
    obtain ⟨c, hc, hv, hS⟩ := h
    have hlen : (5 : ℤ) ^ (k :: w).length * B = 5 ^ w.length * (5 * B) := by
      rw [List.length_cons, pow_succ, mul_assoc]
    rw [hlen] at hR ⊢
    refine ih (g := fun j => tropAFlip Γ k (g j)) (fun i j => (hg i j).flip k) hR
      ⟨c, hc, fun e => ?_, fun j hj => ?_⟩
    · have h1 := abs_tropXFlip_sub_le Γ k hv e
      rw [tropXFlip_sum Γ k hc fun i j => (hg i j).mul_nonneg k] at h1
      simpa only [← shear_tropAFlip] using h1
    · obtain ⟨hL, hR'⟩ := hS j hj
      by_cases hk : Γ.IsLoop k
      · simpa only [flip_of_isLoop Γ k hk, tropAFlip_of_isLoop Γ k hk,
          tropXFlip_of_isLoop Γ k hk] using And.intro hL hR'
      simp only [shear_tropAFlip]
      have hB : 0 ≤ B := (abs_nonneg _).trans (hv k)
      have hsign : 0 ≤ shear Γ (g j) k * v k := by
        rcases lt_trichotomy (shear Γ (g j) k) 0 with hs | hs | hs
        · refine mul_nonneg_of_nonpos_of_nonpos hs.le ?_
          rcases hR' with hR' | hR'
          · exact coord_nonpos_of_rightLeftNonpos Γ hR' hs
          · have h1 := (abs_le.1 (hv k)).2
            rw [Finset.sum_apply] at h1
            have h2 : ∑ l, (c l • shear Γ (g l)) k ≤ (c j • shear Γ (g j)) k := by
              classical
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
              refine add_le_of_nonpos_right (Finset.sum_nonpos fun l _ => ?_)
              refine mul_nonpos_of_nonneg_of_nonpos (hc l) (not_lt.1 fun hl => ?_)
              exact absurd ((hg j l).mul_nonneg k) (not_le.2 (mul_neg_of_neg_of_pos hs hl))
            rw [Pi.smul_apply, smul_eq_mul] at h2
            have h3 : B ≤ R := by
              have : B ≤ 5 ^ w.length * (5 * B) :=
                (show B ≤ 5 * B by omega).trans
                  (le_mul_of_one_le_left (by omega) (one_le_pow₀ (by norm_num)))
              omega
            nlinarith
        · rw [hs, zero_mul]
        · exact mul_nonneg hs.le (coord_nonneg_of_leftRightNonneg Γ hL hs)
      exact ⟨hL.flip hk hsign, hR'.imp_left fun h' => h'.flip hk hsign⟩

omit [Fintype E] in
/-- The letters of a positive word of a point of the family lie in a set that contains all edges
where the shear of such a point is not zero in the charts inside the set. -/
theorem mem_of_posWord {a : E → ℤ} {U : Set E}
    (hU : ∀ w : List E, (∀ e ∈ w, e ∈ U) → ∀ e,
      shear (flips Γ w) (tropAChart Γ a w) e ≠ 0 → e ∈ U)
    (w : List E) : ∀ W : List E, (∀ e ∈ W, e ∈ U) →
      PosWord (flips Γ W) (tropAChart Γ a W) w → ∀ e ∈ w, e ∈ U := by
  induction w with
  | nil => simp
  | cons k w ih =>
    intro W hW hw
    obtain ⟨-, hs, hw⟩ := hw
    have hk := hU W hW k hs.ne'
    have hW' : ∀ e ∈ W ++ [k], e ∈ U := fun e he => by
      rcases List.mem_append.1 he with he | he
      exacts [hW e he, List.mem_singleton.1 he ▸ hk]
    have h1 := ih (W ++ [k]) hW' (by rw [flips_concat, tropAChart_append]; exact hw)
    simpa using ⟨hk, h1⟩

/-- **A stable chart of a compatible family**: a word in the allowed edges that returns to the
chart, fixes all points compatible with the family and takes finitely many points of the
`X`-space to points that satisfy the first criterion for every member. -/
theorem exists_stable_family (Γ : TrivalentRibbonGraph E) (g : ι → E → ℤ)
    (hg : ∀ i j, Compatible Γ (g i) (g j)) (U : Set E)
    (hleg : ∀ i, ∃ (W : List E) (u : E × Bool) (M : ℤ), (∀ e ∈ W, e ∈ U) ∧
      OneLeg (flips Γ W) (tropAChart Γ (g i) W) u M)
    (hU : ∀ i, ∀ w : List E, (∀ e ∈ w, e ∈ U) → ∀ e,
      shear (flips Γ w) (tropAChart Γ (g i) w) e ≠ 0 → e ∈ U)
    (V : Finset (E → ℤ)) :
    ∃ w : List E, (∀ e ∈ w, e ∈ U) ∧ flips Γ w = Γ ∧
      (∀ b, (∀ j, Compatible Γ (g j) b) → tropAChart Γ b w = b) ∧
      ∀ v ∈ V, ∀ i, LeftRightNonneg Γ (shear Γ (g i)) (tropXChart Γ v w) := by
  classical
  suffices h : ∀ S : Finset ι, ∃ B : ℤ, ∀ R : ℤ, ∃ w : List E, (∀ e ∈ w, e ∈ U) ∧
      flips Γ w = Γ ∧ (∀ b, (∀ j, Compatible Γ (g j) b) → tropAChart Γ b w = b) ∧
      ∀ v ∈ V, IsTreated Γ g S B R (tropXChart Γ v w) by
    obtain ⟨B, hB⟩ := h Finset.univ
    obtain ⟨w, hw, hg', hf, hv⟩ := hB 0
    refine ⟨w, hw, hg', hf, fun v hvV i => ?_⟩
    obtain ⟨c, -, -, hS⟩ := hv v hvV
    exact (hS i (Finset.mem_univ i)).1
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∑ v ∈ V, ∑ e, |v e|, fun R => ⟨[], by simp, rfl, fun b _ => rfl, fun v hv => ?_⟩⟩
    refine ⟨0, fun _ => le_rfl, fun e => ?_, by simp⟩
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
    exact (Finset.single_le_sum (f := fun e => |v e|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ e)).trans (Finset.single_le_sum (f := fun v => ∑ e, |v e|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hv)
  | @insert i S hiS ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨W, u, M, hW, hone⟩ := hleg i
    have hg₁ : ∀ i j, Compatible (flips Γ W) (tropAChart Γ (g i) W) (tropAChart Γ (g j) W) :=
      fun i j => (hg i j).chart W
    obtain ⟨C, hC, hturn⟩ :=
      OneLeg.exists_turns (g := fun j => tropAChart Γ (g j) W) (i := i) hone hg₁
    obtain ⟨K, hK⟩ := hturn (5 ^ W.length * B)
    have hundo : flips (flips Γ W) (undo W) = Γ := by
      rw [← flips_append, flips_append_undo]
    have hgback : ∀ b : E → ℤ, tropAChart (flips Γ W) (tropAChart Γ b W) (undo W) = b := fun b => by
      rw [← tropAChart_append, tropAChart_append_undo]
    set B₁ : ℤ := |5 ^ W.length * B| + |K| with hB₁
    refine ⟨5 ^ (undo W).length * B₁, fun R => ?_⟩
    set R₀ : ℤ := max R (max (5 ^ W.length * B) (5 ^ (undo W).length * B₁)) with hR₀
    obtain ⟨w, hw, hgr, hfix, hv⟩ := hB R₀
    -- the points after the travel and their limits along the turns
    have htravel : ∀ v ∈ V, IsTreated (flips Γ W) (fun j => tropAChart Γ (g j) W) S
        (5 ^ W.length * B) R₀ (tropXChart Γ v (w ++ W)) := fun v hvV => by
      rw [tropXChart_append, hgr]
      exact (hv v hvV).chart W hg ((le_max_left _ _).trans (le_max_right _ _))
    have key : ∀ v ∈ V, ∃ n₀, ∀ n, n₀ ≤ n →
        IsTreated (flips Γ W) (fun j => tropAChart Γ (g j) W) (insert i S) B₁ R₀
          (tropXChart (flips Γ W) (tropXChart Γ v (w ++ W)) (C n)) := by
      intro v hvV
      obtain ⟨c, hc, hcv, hcS⟩ := htravel v hvV
      set x := tropXChart Γ v (w ++ W) with hx
      have hkeep : ∀ n, ∀ j ∈ S,
          LeftRightNonneg (flips Γ W) (shear (flips Γ W) (tropAChart Γ (g j) W))
              (tropXChart (flips Γ W) x (C n)) ∧
            (RightLeftNonpos (flips Γ W) (shear (flips Γ W) (tropAChart Γ (g j) W))
              (tropXChart (flips Γ W) x (C n)) ∨ R₀ < c j) := by
        intro n j hj
        obtain ⟨hL, hR⟩ := hcS j hj
        obtain ⟨hgn, hpn, hfn⟩ := hC n
        refine ⟨?_, hR.imp_left fun hR' => ?_⟩
        · have h1 := leftRightNonneg_posWord _ hpn (hg₁ i j) hL
          rwa [hgn, hfn _ (hg₁ i j)] at h1
        · have h1 := (criteria_chart hL hR' (C n)).2
          rwa [← shear_tropAChart, hgn, hfn _ (hg₁ i j)] at h1
      rcases hK c hc x hcv with ⟨hL, hR, hper⟩ | hgrow
      · refine ⟨0, fun n _ => ⟨c, hc, fun e => ?_, fun j hj => ?_⟩⟩
        · rw [hper n, hB₁]
          have := hcv e
          have := le_abs_self (5 ^ W.length * B)
          have := abs_nonneg K
          omega
        · rcases Finset.mem_insert.1 hj with rfl | hj
          · rw [hper n]
            exact ⟨hL, Or.inl hR⟩
          · exact hkeep n j hj
      · obtain ⟨n₀, hn₀⟩ := hgrow (|R₀| + 1)
        refine ⟨n₀, fun n hn => ?_⟩
        obtain ⟨hL, q, hq, hqv⟩ := hn₀ n hn
        have hq0 : 0 ≤ q := by have := abs_nonneg R₀; omega
        refine ⟨fun j => c j + if j = i then q else 0,
          fun j => add_nonneg (hc j) (by split_ifs <;> omega), fun e => ?_, fun j hj => ?_⟩
        · have h1 := hqv e
          simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
            Finset.mem_univ, if_true]
          rw [hB₁]
          have := le_abs_self K
          have := abs_nonneg (5 ^ W.length * B)
          omega
        · rcases Finset.mem_insert.1 hj with rfl | hj
          · refine ⟨hL, Or.inr ?_⟩
            simp only [if_true]
            have := hc j
            have := le_abs_self R₀
            omega
          · obtain ⟨hL', hR'⟩ := hkeep n j hj
            exact ⟨hL', hR'.imp_right fun h => lt_add_of_lt_of_nonneg h (by split_ifs <;> omega)⟩
    choose! n₀ hn₀ using key
    obtain ⟨N, hN⟩ : ∃ N, ∀ v ∈ V, n₀ v ≤ N := ⟨∑ v ∈ V, n₀ v, fun v hv =>
      Finset.single_le_sum (f := n₀) (fun _ _ => Nat.zero_le _) hv⟩
    obtain ⟨hgN, hpN, hfN⟩ := hC N
    refine ⟨w ++ W ++ C N ++ undo W, fun e he => ?_, ?_, fun b hb => ?_, fun v hvV => ?_⟩
    · simp only [List.mem_append, mem_undo] at he
      rcases he with ((he | he) | he) | he
      exacts [hw e he, hW e he, mem_of_posWord (hU i) (C N) W hW hpN e he, hW e he]
    · simp only [flips_append, hgr, hgN, hundo]
    · simp only [tropAChart_append, flips_append, hgr, hgN, hfix b hb]
      rw [hfN _ ((hb i).chart W), hgback]
    · have h1 := (hn₀ v hvV N (hN v hvV)).chart (undo W) hg₁
        ((le_max_right _ _).trans (le_max_right _ _))
      rw [hundo] at h1
      simp only [hgback] at h1
      obtain ⟨c, hc, hcv, hcS⟩ := h1
      simp only [tropXChart_append, flips_append, hgr, hgN] at hcv hcS ⊢
      exact ⟨c, hc, hcv, fun j hj => ⟨(hcS j hj).1,
        (hcS j hj).2.imp_right fun h => lt_of_le_of_lt (le_max_left _ _) h⟩⟩

/-- **A stable chart of a point**: when a positive multiple of its shear is the sum of the shears
of a compatible family with one leg each, a word that returns to the chart and fixes the point
takes finitely many `X`-points to points that satisfy the first criterion for it. -/
theorem exists_stable_of_decomposition (Γ : TrivalentRibbonGraph E) (a : E → ℤ) (g : ι → E → ℤ)
    {N : ℕ} (hN : 0 < N) (ha : (N : ℤ) • shear Γ a = ∑ i, shear Γ (g i))
    (hg : ∀ i j, Compatible Γ (g i) (g j)) (U : Set E)
    (hleg : ∀ i, ∃ (W : List E) (u : E × Bool) (M : ℤ), (∀ e ∈ W, e ∈ U) ∧
      OneLeg (flips Γ W) (tropAChart Γ (g i) W) u M)
    (hU : ∀ i, ∀ w : List E, (∀ e ∈ w, e ∈ U) → ∀ e,
      shear (flips Γ w) (tropAChart Γ (g i) w) e ≠ 0 → e ∈ U)
    (V : Finset (E → ℤ)) :
    ∃ w : List E, (∀ e ∈ w, e ∈ U) ∧ flips Γ w = Γ ∧ tropAChart Γ a w = a ∧
      ∀ v ∈ V, LeftRightNonneg Γ (shear Γ a) (tropXChart Γ v w) := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨w, hw, hgr, hfix, hv⟩ := exists_stable_family Γ g hg U hleg hU V
  refine ⟨w, hw, hgr, hfix a fun j => ?_, fun v hvV => leftRightNonneg_of_sum hN' ha (hv v hvV)⟩
  refine ⟨?_, leftRightNonneg_of_sum hN' ha fun i => (hg j i).right, ?_⟩
  · -- the first criterion in the weight is linear
    intro t ht n hn
    have h1 : segmentSum Γ (shear Γ (g j)) ((N : ℤ) • shear Γ a) t n =
        N * segmentSum Γ (shear Γ (g j)) (shear Γ a) t n := by
      simpa using segmentSum_sum (Γ := Γ) (shear Γ (g j)) (fun _ : Unit => (N : ℤ))
        (fun _ => shear Γ a) t n
    have h2 : 0 ≤ segmentSum Γ (shear Γ (g j)) ((N : ℤ) • shear Γ a) t n := by
      rw [ha, show ∑ i, shear Γ (g i) = ∑ i, (1 : ℤ) • shear Γ (g i) from by simp, segmentSum_sum]
      exact Finset.sum_nonneg fun i _ => by
        rw [one_mul]
        exact (hg j i).left t ht n hn
    rw [h1] at h2
    exact nonneg_of_mul_nonneg_right h2 hN'
  · have h1 := pairing_smul_right (N : ℤ) (g j) (shear Γ a)
    rw [ha, show ∑ i, shear Γ (g i) = ∑ i, (1 : ℤ) • shear Γ (g i) from by simp, pairing_comm,
      pairing_sum_smul, Finset.sum_eq_zero fun i _ => by
        rw [one_mul, pairing_comm, (hg j i).pairing_eq]] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hN'.ne'

end ConjectureProofs.FGDuality.StableChart
