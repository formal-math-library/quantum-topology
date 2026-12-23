/-
Proof that Milnor's invariants with distinct indices are invariants of link homotopy.
-/
import Canon.Knot.MilnorMu.Proofs.ComponentHomotopy
import Canon.Knot.MilnorMu.Statements
import Canon.Lemmas.Knot.LinkOfKnots
import Canon.Lemmas.Knot.MilnorMuDivisibility
import Canon.Lemmas.Knot.MilnorPeripheralExistence
import Canon.Lemmas.Knot.SmoothKnotNear
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Link homotopy invariance of Milnor's invariants

A link homotopy keeps distinct components apart by a positive distance. So it can be followed by
finitely many smooth links, each got from the one before by moving one component along short
segments in the complement of the others. One such move keeps the numbers without repeated
indices modulo their indeterminacy.

## Main result

* `Knot.milnorMu_of_linkHomotopic_proved`: the invariance.
-/

open Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {m : ℕ}

/-- Distinct components of a link homotopy stay a positive distance apart. -/
theorem exists_pos_le_dist {M : Type*} [MetricSpace M] {F : Fin m → ℝ × ℝ → M}
    (hF : ∀ i, Continuous (F i)) (hp : ∀ i u t, F i (u, t + 2 * Real.pi) = F i (u, t))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ∀ s t, F i (u, s) ≠ F j (u, t)) :
    ∃ η > 0, η ≤ 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ∀ s t,
      η ≤ dist (F i (u, s)) (F j (u, t)) := by
  classical
  let K : Set (ℝ × ℝ × ℝ) :=
    Icc 0 1 ×ˢ (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hne : K.Nonempty := ⟨(0, 0, 0), by simp [K, Real.pi_nonneg]⟩
  have h1 : ∀ p : Fin m × Fin m, ∃ η > 0, p.1 ≠ p.2 → ∀ x ∈ K,
      η ≤ dist (F p.1 (x.1, x.2.1)) (F p.2 (x.1, x.2.2)) := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h => absurd hij h⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne
      (f := fun x => dist (F i (x.1, x.2.1)) (F j (x.1, x.2.2)))
      ((((hF i).comp (by fun_prop)).dist ((hF j).comp (by fun_prop))).continuousOn)
    exact ⟨_, dist_pos.2 (hd _ hx₀.1 i j hij _ _), fun _ x hx => hmin hx⟩
  choose η hη hle using h1
  obtain ⟨η₀, hη₀, hle₀⟩ : ∃ η₀ > 0, ∀ p, η₀ ≤ η p :=
    ⟨(insert 1 (Finset.univ.image η)).min' (Finset.insert_nonempty _ _), by
      have := Finset.min'_mem (insert 1 (Finset.univ.image η)) (Finset.insert_nonempty _ _)
      rcases Finset.mem_insert.1 this with h | h
      · rw [h]
        exact one_pos
      · obtain ⟨p, -, hp⟩ := Finset.mem_image.1 h
        rw [← hp]
        exact hη p,
      fun p => Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem η (Finset.mem_univ p)))⟩
  refine ⟨min η₀ 1, lt_min hη₀ one_pos, min_le_right _ _, fun u hu i j hij s t => ?_⟩
  obtain ⟨s', hs', hss⟩ :=
    Function.Periodic.exists_mem_Ico₀ (f := fun r => F i (u, r)) (hp i u) (by positivity) s
  obtain ⟨t', ht', htt⟩ :=
    Function.Periodic.exists_mem_Ico₀ (f := fun r => F j (u, r)) (hp j u) (by positivity) t
  rw [show F i (u, s) = F i (u, s') from hss, show F j (u, t) = F j (u, t') from htt]
  exact (min_le_left _ _).trans ((hle₀ (i, j)).trans (hle (i, j) hij (u, s', t')
    ⟨hu, Ico_subset_Icc_self hs', Ico_subset_Icc_self ht'⟩))

/-- A finite family of periodic homotopies is uniformly continuous in the time. -/
theorem exists_nat_dist_lt {M : Type*} [MetricSpace M] {F : Fin m → ℝ × ℝ → M}
    (hF : ∀ i, Continuous (F i)) (hp : ∀ i u t, F i (u, t + 2 * Real.pi) = F i (u, t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      |u - u'| ≤ 1 / N → ∀ t, dist (F i (u, t)) (F i (u', t)) < ε := by
  classical
  have h1 : ∀ i, ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - u'| < δ →
      ∀ t, dist (F i (u, t)) (F i (u', t)) < ε := by
    intro i
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
      (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).uniformContinuousOn_of_continuous
          (hF i).continuousOn) ε hε
    refine ⟨δ, hδ, fun u h u' h' huu t => ?_⟩
    obtain ⟨t', ht', htt⟩ := Function.Periodic.exists_mem_Ico₀
      (f := fun r => (F i (u, r), F i (u', r)))
      (fun r => Prod.ext (hp i u r) (hp i u' r)) (by positivity) t
    rw [show F i (u, t) = F i (u, t') from congrArg Prod.fst htt,
      show F i (u', t) = F i (u', t') from congrArg Prod.snd htt]
    refine hu _ ⟨h, Ico_subset_Icc_self ht'⟩ _ ⟨h', Ico_subset_Icc_self ht'⟩ ?_
    simpa [Prod.dist_eq, Real.dist_eq, hδ] using huu
  choose δ hδ hle using h1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, 1 / (N + 1 : ℝ) < δ i := by
    have : ∀ i, ∃ N : ℕ, 1 / (N + 1 : ℝ) < δ i := fun i => exists_nat_one_div_lt (hδ i)
    choose g hg using this
    refine ⟨Finset.univ.sup g, fun i => lt_of_le_of_lt ?_ (hg i)⟩
    have : g i ≤ Finset.univ.sup g := Finset.le_sup (Finset.mem_univ i)
    gcongr
  refine ⟨N + 1, N.succ_pos, fun i u hu u' hu' h => hle i u hu u' hu' (h.trans_lt ?_)⟩
  push_cast
  exact hN i

/-- Close closed curves in the sphere are joined by short segments, pushed onto the sphere. -/
theorem exists_homotopy_dist_le {a b : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (ha : Continuous a) (hb : Continuous b) (hap : Function.Periodic a (2 * Real.pi))
    (hbp : Function.Periodic b (2 * Real.pi)) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hab : ∀ t, dist (a t) (b t) ≤ ε) :
    ∃ F : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Continuous F ∧
      (∀ t u, F (t + 2 * Real.pi, u) = F (t, u)) ∧ (∀ t, F (t, 0) = a t) ∧
      (∀ t, F (t, 1) = b t) ∧ ∀ t u, dist (F (t, u)) (a t) ≤ 2 * ε := by
  let s : ℝ → ℝ := fun u => max 0 (min 1 u)
  let p : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun x =>
    (a x.1).1 + s x.2 • ((b x.1).1 - (a x.1).1)
  have hs : ∀ u, 0 ≤ s u ∧ s u ≤ 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hpa : ∀ x, ‖p x - (a x.1).1‖ ≤ ε := fun x => by
    simp only [p, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hs x.2).1]
    have h := hab x.1
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at h
    exact (mul_le_of_le_one_left (norm_nonneg _) (hs x.2).2).trans h
  have hp0 : ∀ x, p x ≠ 0 := fun x h => by
    have := hpa x
    rw [h, zero_sub, norm_neg, norm_eq_of_mem_sphere] at this
    linarith
  let F : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x =>
    ⟨‖p x‖⁻¹ • p x, by simp [norm_smul, norm_ne_zero_iff.2 (hp0 x)]⟩
  have hpc : Continuous p := by fun_prop
  refine ⟨F, ((hpc.norm.inv₀ fun x => norm_ne_zero_iff.2 (hp0 x)).smul hpc).subtype_mk _,
    fun t u => Subtype.ext ?_, fun t => Subtype.ext ?_, fun t => Subtype.ext ?_, fun t u => ?_⟩
  · simp [F, p, hap t, hbp t]
  · simp [F, p, s]
  · simp [F, p, s]
  · rw [Subtype.dist_eq, dist_eq_norm]
    have h1 : ‖‖p (t, u)‖⁻¹ • p (t, u) - p (t, u)‖ ≤ ε := by
      rw [show ‖p (t, u)‖⁻¹ • p (t, u) - p (t, u) = (‖p (t, u)‖⁻¹ - 1) • p (t, u) by
        rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs, ← abs_norm (p (t, u)), ← abs_mul,
        abs_norm, sub_mul, one_mul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hp0 _))]
      have h := abs_norm_sub_norm_le (p (t, u)) (a t).1
      rw [norm_eq_of_mem_sphere, abs_sub_comm] at h
      exact h.trans (hpa (t, u))
    calc ‖‖p (t, u)‖⁻¹ • p (t, u) - (a t).1‖
        ≤ ‖‖p (t, u)‖⁻¹ • p (t, u) - p (t, u)‖ + ‖p (t, u) - (a t).1‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ε := by linarith [hpa (t, u)]

/-- Milnor's invariants with pairwise distinct indices of link homotopic smooth links agree.

Route: the link homotopy is followed by smooth links that differ in one component
(`Knot.exists_knot_dist_lt`). For one component Milnor's argument is used
(`Knot.IsMilnorWords.congruence_of_homotopic_component`): the cyclic symmetry
(`Knot.IsMilnorWords.isRotationSymmetric`), from the relation of the boundary tori
(`Knot.IsPeripheralSystem.hasTorusRelation`), puts the moving index last, and there only the
conjugacy class of the component in the complement of the others enters
(`FreeGroup.exists_conj_mul_mem_milnorRelations_kill`). Departure: the link group is not used. -/
theorem milnorMu_of_linkHomotopic_proved {m : ℕ}
    (L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (h : LinkHomotopic (fun i => L i) (fun i => L' i))
    (I : List (Fin m)) (hI : 2 ≤ I.length) (hnd : I.Nodup) (q q' : ℕ) (hq : I.length ≤ q)
    (hq' : I.length ≤ q') (w w' : Fin m → FreeGroup (Fin m))
    (hw : IsMilnorWords (fun i => L i) q w) (hw' : IsMilnorWords (fun i => L' i) q' w') :
    milnorDelta w I = milnorDelta w' I ∧
      milnorMu w I ≡ milnorMu w' I [ZMOD milnorDelta w I] := by
  refine milnorDelta_eq_and_milnorMu_modEq w w' hI fun d u j hu => ?_
  obtain _ | m := m
  · exact j.elim0
  subst hu
  simp only [List.length_append, List.length_singleton] at hq hq'
  -- the relation between smooth links
  let R : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1) →
      Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1) → Prop := fun A B =>
    ∀ (q q' : ℕ) (w w' : Fin (m + 1) → FreeGroup (Fin (m + 1))),
      IsMilnorWords (fun i => A i) q w → IsMilnorWords (fun i => B i) q' w' →
      u.length ≤ q - 1 → u.length ≤ q' - 1 →
      (FreeGroup.DvdSubindices d w (u ++ [j]) ↔ FreeGroup.DvdSubindices d w' (u ++ [j])) ∧
        (FreeGroup.DvdSubindices d w (u ++ [j]) →
          d ∣ FreeGroup.magnusSubwordCoeff u (w' j) - FreeGroup.magnusSubwordCoeff u (w j))
  have htrans : ∀ A B C, R A B → R B C → R A C := by
    intro A B C h1 h2 q q' w w' hw hw' hq hq'
    obtain ⟨v, hv⟩ := B.exists_isMilnorWords (u.length + 1)
    have e1 := h1 q _ w v hw hv hq (by omega)
    have e2 := h2 _ q' v w' hv hw' (by omega) hq'
    refine ⟨e1.1.trans e2.1, fun H => ?_⟩
    simpa using dvd_add (e2.2 (e1.1.1 H)) (e1.2 H)
  have hrefl : ∀ A, R A A := fun A q q' w w' hw hw' hq hq' =>
    hw.congruence_of_homotopic_component (k := j) (fun _ _ => rfl) (fun p => A j p.1)
      ((A.contMDiff j).continuous.comp continuous_fst) (fun t _ => A.periodic j t) (fun _ => rfl)
      (fun _ => rfl) (fun t _ i s hi e => hi (A.injective e).1.symm) hw' d u j hq hq' hnd
  suffices hR : R L L' by exact hR q q' w w' hw hw' (by omega) (by omega)
  obtain ⟨F, hFc, hFp, hF0, hF1, hFd⟩ := h
  obtain ⟨η, hη, hη1, hsep⟩ := exists_pos_le_dist hFc hFp hFd
  obtain ⟨N, hN, hunif⟩ := exists_nat_dist_lt hFc hFp (show (0 : ℝ) < η / 16 by positivity)
  -- smooth knots along the homotopy
  have hknot : ∀ (n : ℕ) (i : Fin (m + 1)),
      ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (∀ t, dist (K 0 t) (F i ((n : ℝ) / N, t)) < η / 16) ∧
          (n = 0 → K 0 = L i) ∧ (n = N → K 0 = L' i) := by
    intro n i
    rcases eq_or_ne n 0 with rfl | h0
    · refine ⟨L.component i, fun t => ?_, fun _ => rfl, fun h => absurd h.symm hN.ne'⟩
      simp only [Nat.cast_zero, zero_div, hF0]
      change dist (L i t) (L i t) < _
      simpa using by positivity
    rcases eq_or_ne n N with rfl | hnN
    · refine ⟨L'.component i, fun t => ?_, fun h => absurd h h0, fun _ => rfl⟩
      rw [div_self (by positivity), hF1]
      change dist (L' i t) (L' i t) < _
      simpa using by positivity
    obtain ⟨K, hK⟩ := exists_knot_dist_lt ((hFc i).comp (continuous_const.prodMk continuous_id))
      (fun t => hFp i ((n : ℝ) / N) t) (show (0 : ℝ) < η / 16 by positivity)
    exact ⟨K, hK, fun h => absurd h h0, fun h => absurd h hnN⟩
  choose K hK hK0 hKN using hknot
  have htime : ∀ n ≤ N, (n : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun n hn =>
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)⟩
  -- every mixture of the stages `n` and `n + 1` is near the stage `n`
  let K' : ℕ → ℕ → Fin (m + 1) → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
    fun n c i => if i.1 < c then K (n + 1) i else K n i
  have hnext : ∀ n < N, ∀ i t, dist (K (n + 1) i 0 t) (F i ((n : ℝ) / N, t)) < η / 8 := by
    intro n hn i t
    have h2 := hunif i _ (htime (n + 1) hn) _ (htime n hn.le) (by
      rw [← sub_div, abs_div, Nat.cast_succ, add_sub_cancel_left, abs_one, Nat.abs_cast]) t
    linarith [dist_triangle (K (n + 1) i 0 t) (F i (((n + 1 : ℕ) : ℝ) / N, t))
      (F i ((n : ℝ) / N, t)), hK (n + 1) i t]
  have hnear : ∀ n < N, ∀ c i t, dist (K' n c i 0 t) (F i ((n : ℝ) / N, t)) < η / 8 := by
    intro n hn c i t
    simp only [K']
    split_ifs
    · exact hnext n hn i t
    · linarith [hK n i t]
  have hdisj : ∀ n < N, ∀ c,
      Pairwise (Function.onFun Disjoint fun i => (K' n c i).carrier) := by
    intro n hn c i i' hii
    refine Set.disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨a, s, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨b, t, ht⟩ := mem_iUnion.1 hy'
    rw [Subsingleton.elim a 0] at ht
    rw [Subsingleton.elim b 0] at ht
    have h1 := hnear n hn c i' t
    rw [ht] at h1
    linarith [hsep _ (htime n hn.le) i i' hii s t, hnear n hn c i s,
      dist_triangle_left (F i ((n : ℝ) / N, s)) (F i' ((n : ℝ) / N, t)) (K' n c i 0 s)]
  have hstep : ∀ n (hn : n < N) c, c < m + 1 →
      R (Link.ofKnots _ (hdisj n hn c)) (Link.ofKnots _ (hdisj n hn (c + 1))) := by
    intro n hn c hc q q' w w' hw hw' hq hq'
    let k : Fin (m + 1) := ⟨c, hc⟩
    obtain ⟨G, hGc, hGp, hG0, hG1, hGd⟩ := exists_homotopy_dist_le
      (a := K n k 0) (b := K (n + 1) k 0) ((K n k).contMDiff 0).continuous
      ((K (n + 1) k).contMDiff 0).continuous ((K n k).periodic 0) ((K (n + 1) k).periodic 0)
      (ε := η / 4) (by linarith) (fun t => by
        linarith [dist_triangle_right (K n k 0 t) (K (n + 1) k 0 t) (F k ((n : ℝ) / N, t)),
          hK n k t, hnext n hn k t])
    refine hw.congruence_of_homotopic_component (k := k) (fun i hi => ?_) G hGc hGp
      (fun t => (hG0 t).trans ?_) (fun t => (hG1 t).trans ?_) (fun t v i s hi e => ?_) hw' d u j
      hq hq' hnd
    · have : i.1 ≠ c := fun h => hi (Fin.ext h)
      change K' n (c + 1) i 0 = K' n c i 0
      simp only [K']
      rw [if_congr (show i.1 < c + 1 ↔ i.1 < c by omega) rfl rfl]
    · change _ = K' n c k 0 t
      simp [K', k]
    · change _ = K' n (c + 1) k 0 t
      simp [K', k]
    · change G (t, v) = K' n c i 0 s at e
      have h2 := hGd t v
      rw [e] at h2
      linarith [hsep _ (htime n hn.le) i k hi s t, hnear n hn c i s, hK n k t,
        dist_triangle_left (F i ((n : ℝ) / N, s)) (F k ((n : ℝ) / N, t)) (K' n c i 0 s),
        dist_triangle (K' n c i 0 s) (K n k 0 t) (F k ((n : ℝ) / N, t))]
  have hsweep : ∀ n (hn : n < N) c, c ≤ m + 1 →
      R (Link.ofKnots _ (hdisj n hn 0)) (Link.ofKnots _ (hdisj n hn c)) := by
    intro n hn c hc
    induction c with
    | zero => exact hrefl _
    | succ c ih => exact htrans _ _ _ (ih (by omega)) (hstep n hn c (by omega))
  have hall : ∀ n (hn : n < N), R L (Link.ofKnots _ (hdisj n hn (m + 1))) := by
    intro n hn
    induction n with
    | zero =>
      have e : Link.ofKnots _ (hdisj 0 hn 0) = L := Link.ext fun i t => by
        change K' 0 0 i 0 t = L i t
        simp [K', hK0 0 i rfl]
      have := hsweep 0 hn (m + 1) le_rfl
      rwa [e] at this
    | succ n ih =>
      have e : Link.ofKnots _ (hdisj (n + 1) hn 0) =
          Link.ofKnots _ (hdisj n (by omega) (m + 1)) := Link.ext fun i t => by
        change K' (n + 1) 0 i 0 t = K' n (m + 1) i 0 t
        simp [K', i.2]
      exact htrans _ _ _ (ih (by omega)) (e ▸ hsweep (n + 1) hn (m + 1) le_rfl)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have e : Link.ofKnots _ (hdisj n n.lt_succ_self (m + 1)) = L' := Link.ext fun i t => by
    change K' n (m + 1) i 0 t = L' i t
    simp [K', i.2, hKN (n + 1) i rfl]
  have := hall n n.lt_succ_self
  rwa [e] at this

end Knot
