/-
Every drawn diagram with crossings apart has a lift.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.DrawnClosure
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Rounded

/-!
# Lifts of drawn closures

Each cycle of segments of a drawn diagram with crossings apart is run through with one speed in
the supremum norm of the plane, at height one at the corners of over segments and zero at the
others.  Then a corner either turns or keeps the velocity, as segments cannot double back.

## Main results

* `FloerLinks.SphereLoops.exists_lifts`: a lift of every such diagram.
* `FloerLinks.Sweep.exists_closureLift`: a low lift of the drawn closure of a braid word, its
  components numbered as those of a closed braid of the word, flat over the returning rows.
-/

open Set AffineMap GlFoam GlFoam.BraidDrawing FoamCat FoamCat.DrawingCode
open scoped Manifold

noncomputable section

namespace FloerLinks.SphereLoops

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {D : DrawnDiagram}

/-- A periodic polygon through given vertices at given increasing times of one period. -/
theorem exists_periodic_polygon {p : ℕ} (hp : 0 < p) (a : ℕ → ℝ) (h0 : a 0 = 0)
    (ha : ∀ k < p, a k < a (k + 1)) (hap : a p = 2 * Real.pi) (v : ℕ → Space) (hv : v p = v 0) :
    ∃ g : ℝ → Space, Continuous g ∧ Function.Periodic g (2 * Real.pi) ∧
      ∀ k < p, ∀ s ∈ Icc (0 : ℝ) 1,
        g (lineMap (a k) (a (k + 1)) s) = lineMap (v k) (v (k + 1)) s := by
  -- the polygon on one period, as a sum of clamped ramps
  set r : ℕ → ℝ → ℝ := fun k θ => max 0 (min 1 ((θ - a k) / (a (k + 1) - a k))) with hr
  set f : ℝ → Space := fun θ => v 0 + ∑ k ∈ Finset.range p, r k θ • (v (k + 1) - v k) with hf
  have hfc : Continuous f := by
    simp only [hf, hr]; fun_prop
  have hmono : ∀ i j, i ≤ j → j ≤ p → a i ≤ a j := by
    intro i j hij hjp
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (ha j (by omega)).le
  have hone : ∀ k < p, ∀ θ, a (k + 1) ≤ θ → r k θ = 1 := fun k hk θ hθ => by
    have hd : 0 < a (k + 1) - a k := sub_pos.2 (ha k hk)
    simp only [hr]
    rw [min_eq_left ((one_le_div hd).2 (by linarith)), max_eq_right zero_le_one]
  have hzero : ∀ k < p, ∀ θ, θ ≤ a k → r k θ = 0 := fun k hk θ hθ => by
    have hd : 0 < a (k + 1) - a k := sub_pos.2 (ha k hk)
    have hle : (θ - a k) / (a (k + 1) - a k) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    simp only [hr]
    rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  have htel : ∀ m, ∑ k ∈ Finset.range m, (v (k + 1) - v k) = v m - v 0 := fun m => by
    rw [Finset.sum_range_sub v m]
  have hval : ∀ k < p, ∀ s ∈ Icc (0 : ℝ) 1,
      f (lineMap (a k) (a (k + 1)) s) = lineMap (v k) (v (k + 1)) s := by
    intro k hk s hs
    have hd : 0 < a (k + 1) - a k := sub_pos.2 (ha k hk)
    set θ := lineMap (a k) (a (k + 1)) s with hθ
    have hθe : θ = a k + s * (a (k + 1) - a k) := by
      rw [hθ, lineMap_apply_ring']; ring
    have hlo : a k ≤ θ := by nlinarith [hs.1]
    have hhi : θ ≤ a (k + 1) := by nlinarith [hs.2]
    have hs' : r k θ = s := by
      simp only [hr]
      rw [hθe, add_sub_cancel_left, mul_div_cancel_right₀ _ hd.ne', min_eq_right hs.2,
        max_eq_right hs.1]
    have hsum : ∑ j ∈ Finset.range p, r j θ • (v (j + 1) - v j) =
        (v k - v 0) + s • (v (k + 1) - v k) := by
      rw [← htel k, ← Finset.sum_range_add_sum_Ico _ (show k + 1 ≤ p by omega),
        Finset.sum_range_succ, hs', Finset.sum_eq_zero (s := Finset.Ico (k + 1) p), add_zero]
      · congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.1 hj
        rw [hone j (by omega) θ ((hmono (j + 1) k hj' hk.le).trans hlo), one_smul]
      · intro j hj
        obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
        rw [hzero j hj2 θ (hhi.trans (hmono (k + 1) j hj1 hj2.le)), zero_smul]
    simp only [hf]
    rw [hsum, lineMap_apply_module']
    abel
  have hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hends : f 0 = f (0 + 2 * Real.pi) := by
    have e0 : f 0 = v 0 := by
      have := hval 0 hp 0 ⟨le_rfl, zero_le_one⟩
      rwa [lineMap_apply_zero, lineMap_apply_zero, h0] at this
    have e1 : f (2 * Real.pi) = v p := by
      have := hval (p - 1) (by omega) 1 ⟨zero_le_one, le_rfl⟩
      rwa [lineMap_apply_one, lineMap_apply_one, Nat.sub_add_cancel hp, hap] at this
    rw [zero_add, e0, e1, hv]
  refine ⟨fun θ => AddCircle.liftIco (2 * Real.pi) 0 f (θ : AddCircle (2 * Real.pi)), ?_, ?_, ?_⟩
  · exact (AddCircle.liftIco_continuous hends hfc.continuousOn).comp
      continuous_quotient_mk'
  · intro θ
    simp only [AddCircle.coe_add_period]
  · intro k hk s hs
    set θ := lineMap (a k) (a (k + 1)) s with hθ
    have hmem : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      have hseg : θ ∈ Icc (a k) (a (k + 1)) := by
        rw [← segment_eq_Icc (ha k hk).le, segment_eq_image_lineMap]
        exact ⟨s, hs, rfl⟩
      exact ⟨h0 ▸ (hmono 0 k (Nat.zero_le _) hk.le).trans hseg.1,
        hap ▸ hseg.2.trans (hmono (k + 1) p hk le_rfl)⟩
    rw [← hval k hk s hs, ← hθ]
    rcases hmem.2.lt_or_eq with h | h
    · exact AddCircle.liftIco_coe_apply ⟨hmem.1, by rw [zero_add]; exact h⟩
    · beta_reduce
      rw [h, show ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
        ((0 : ℝ) : AddCircle (2 * Real.pi)) by simp,
            AddCircle.liftIco_coe_apply ⟨le_rfl, by simp [Real.pi_pos]⟩]
      simpa using hends

/-- Segments cannot double back at a corner: directions on one line are positive multiples. -/
theorem exists_pos_smul_of_det2_eq_zero {e e' : Fin D.numEdges} (h : D.tail e' = D.head e)
    (hdet : det2 (D.head e - D.tail e) (D.head e' - D.tail e') = 0) :
    ∃ μ > (0 : ℝ), D.head e' - D.tail e' = μ • (D.head e - D.tail e) := by
  set d := D.head e - D.tail e with hd
  set d' := D.head e' - D.tail e' with hd'
  have hd0 : d ≠ 0 := sub_ne_zero.2 (D.tail_ne_head e).symm
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, d' = μ • d := by
    simp only [det2] at hdet
    by_cases h1 : d.1 = 0
    · have h2 : d.2 ≠ 0 := fun h2 => hd0 (Prod.ext h1 h2)
      refine ⟨d'.2 / d.2, Prod.ext ?_ ?_⟩
      · rw [h1, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hdet
        simp [h1, hdet.resolve_left h2]
      · simp [div_mul_cancel₀ _ h2]
    · refine ⟨d'.1 / d.1, Prod.ext (by simp [div_mul_cancel₀ _ h1]) ?_⟩
      simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact D.tail_ne_head e' (sub_eq_zero.1 ((zero_smul ℝ d) ▸ hμ)).symm
  refine ⟨μ, lt_of_le_of_ne (le_of_not_gt fun hneg => ?_) (Ne.symm hμ0), hμ⟩
  have hne : e ≠ e' := by
    rintro rfl
    exact D.tail_ne_head e h
  have hc : ∀ c, ¬(D.overEdge c = e ∧ D.underEdge c = e') ∧
      ¬(D.overEdge c = e' ∧ D.underEdge c = e) := fun c => by
    constructor <;> rintro ⟨rfl, rfl⟩ <;> refine (D.crosses c).1 ?_
    · exact hdet
    · simp only [det2] at hdet ⊢
      linarith
  -- a point inside both segments, near the corner
  set t : ℝ := 1 / (2 * (1 - μ)) with ht
  have ht0 : 0 < t := one_div_pos.2 (by linarith)
  have ht1 : t < 1 := by
    rw [ht, div_lt_one (by linarith)]; linarith
  have htμ0 : 0 < 1 + t * μ := by
    rw [ht, div_mul_eq_mul_div, one_mul, ← neg_lt_iff_pos_add', lt_div_iff₀ (by linarith)]
    linarith
  have htμ1 : 1 + t * μ < 1 := by nlinarith
  have hq : lineMap (D.tail e') (D.head e') t = lineMap (D.tail e) (D.head e) (1 + t * μ) := by
    rw [lineMap_apply_module', lineMap_apply_module', ← hd, ← hd', h, hμ, add_smul, one_smul,
      mul_smul]
    rw [hd]
    abel
  have hmem : lineMap (D.tail e) (D.head e) (1 + t * μ) ∈
      segment ℝ (D.tail e) (D.head e) ∩ segment ℝ (D.tail e') (D.head e') := by
    constructor
    · rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ ⟨htμ0.le, htμ1.le⟩
    · rw [← hq, segment_eq_image_lineMap]
      exact mem_image_of_mem _ ⟨ht0.le, ht1.le⟩
  rcases (D.meet e e' hne hc hmem).1 with h' | h'
  · exact htμ0.ne' (lineMap_injective ℝ (D.tail_ne_head e) (h'.trans (lineMap_apply_zero _ _).symm))
  · exact htμ1.ne (lineMap_injective ℝ (D.tail_ne_head e) (h'.trans (lineMap_apply_one _ _).symm))

/-- Every drawn diagram with crossings apart has a lift with heights in `[-1, 1]`, of height zero
at the corners off the over segments, whose components are single cycles of segments. -/
theorem exists_lifts (hA : CrossingsApart D) :
    ∃ (n : ℕ) (P : Fin n → ℝ → Space) (comp : Fin D.numEdges → Fin n)
      (lo hi : Fin D.numEdges → ℝ), Lifts D P comp lo hi ∧ (∀ i θ, |P i θ 2| ≤ 1) ∧
        (∀ e e', comp e = comp e' → D.succEdge.SameCycle e e') ∧
        ∀ e, (∀ x, D.overEdge x ≠ e ∧ D.overEdge x ≠ D.succEdge.symm e) →
          P (comp e) (lo e) 2 = 0 := by
  classical
  set σ := D.succEdge with hσ
  -- one representative in each cycle, and the place of each segment after it
  obtain ⟨n, q, hq, hsame⟩ : ∃ (n : ℕ) (q : Fin D.numEdges → Fin n), Function.Surjective q ∧
      ∀ x y, q x = q y ↔ σ.SameCycle x y := by
    refine ⟨_, fun x => Fintype.equivFin _ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x),
      (Equiv.surjective _).comp (Quotient.mk_surjective), fun x y => ?_⟩
    rw [(Equiv.injective _).eq_iff, Quotient.eq]
    rfl
  choose rep hrep using hq
  set p : Fin n → ℕ := fun i => Function.minimalPeriod σ (rep i) with hpdef
  have hp : ∀ i, 0 < p i := fun i => by
    obtain ⟨k, hk⟩ := D.exists_iterate_succEdge (rep i)
    exact Function.IsPeriodicPt.minimalPeriod_pos k.succ_pos hk
  have hqσ : ∀ i k, q (σ^[k] (rep i)) = i := fun i k => by
    refine ((hsame _ _).2 ?_).trans (hrep i)
    exact Equiv.Perm.SameCycle.symm ⟨k, by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
  have hplace : ∀ e, ∃ k < p (q e), σ^[k] (rep (q e)) = e := fun e => by
    obtain ⟨k, hk⟩ := ((hsame _ _).1 (hrep (q e))).exists_nat_pow_eq
    refine ⟨k % p (q e), Nat.mod_lt _ (hp _), ?_⟩
    rw [Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow]
    exact hk
  choose pos hpos hposeq using hplace
  have hinj : ∀ i, InjOn (fun k => σ^[k] (rep i)) (Iio (p i)) := fun i =>
    Function.iterate_injOn_Iio_minimalPeriod
  have hpos_eq : ∀ i k, k < p i → pos (σ^[k] (rep i)) = k := fun i k hk => by
    have h1 := hposeq (σ^[k] (rep i))
    have h2 := hpos (σ^[k] (rep i))
    rw [hqσ i k] at h1 h2
    exact hinj i h2 hk h1
  -- the times
  set ℓ : Fin D.numEdges → ℝ := fun e => ‖D.head e - D.tail e‖ with hℓdef
  have hℓ : ∀ e, 0 < ℓ e := fun e => norm_pos_iff.2 (sub_ne_zero.2 (D.tail_ne_head e).symm)
  set S : Fin n → ℕ → ℝ := fun i m => ∑ k ∈ Finset.range m, ℓ (σ^[k] (rep i)) with hS
  set c : Fin n → ℝ := fun i => 2 * Real.pi / S i (p i) with hc
  have hSp : ∀ i, 0 < S i (p i) := fun i =>
    Finset.sum_pos (fun k _ => hℓ _) (Finset.nonempty_range_iff.2 (hp i).ne')
  have hc0 : ∀ i, 0 < c i := fun i => div_pos Real.two_pi_pos (hSp i)
  set a : Fin n → ℕ → ℝ := fun i m => c i * S i m with ha
  have ha0 : ∀ i, a i 0 = 0 := fun i => by simp [ha, hS]
  have hap : ∀ i, a i (p i) = 2 * Real.pi := fun i => div_mul_cancel₀ _ (hSp i).ne'
  have hasucc : ∀ i k, a i (k + 1) = a i k + c i * ℓ (σ^[k] (rep i)) := fun i k => by
    simp only [ha, hS, Finset.sum_range_succ, mul_add]
  have halt : ∀ i, ∀ k, a i k < a i (k + 1) := fun i k => by
    rw [hasucc]; linarith [mul_pos (hc0 i) (hℓ (σ^[k] (rep i)))]
  -- the heights of the corners
  set v : Fin D.numEdges → Space := fun e => !₂[(D.tail e).1, (D.tail e).2,
    if ∃ x, D.overEdge x = e ∨ D.overEdge x = σ.symm e then (1 : ℝ) else 0] with hv
  have hproj : ∀ e, planeProj (v e) = D.tail e := fun e => by simp [hv, planeProj]
  have hperiod : ∀ i, σ^[p i] (rep i) = rep i := fun i => Function.iterate_minimalPeriod
  choose g hgc hgp hg using fun i => exists_periodic_polygon (hp i) (a i) (ha0 i)
    (fun k _ => halt i k) (hap i) (fun k => v (σ^[k] (rep i)))
    (by simp only [hperiod, Function.iterate_zero_apply])
  set lo : Fin D.numEdges → ℝ := fun e => a (q e) (pos e) with hlo
  set hi : Fin D.numEdges → ℝ := fun e => a (q e) (pos e + 1) with hhi
  have hline : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
      g (q e) (lineMap (lo e) (hi e) s) = lineMap (v e) (v (σ e)) s := fun e s hs => by
    have h := hg (q e) (pos e) (hpos e) s hs
    rwa [Function.iterate_succ_apply', hposeq] at h
  have htail : ∀ e, g (q e) (lo e) = v e := fun e => by
    simpa using hline e 0 ⟨le_rfl, zero_le_one⟩
  have hhead : ∀ e, g (q e) (hi e) = v (σ e) := fun e => by
    simpa using hline e 1 ⟨zero_le_one, le_rfl⟩
  have hdiff : ∀ e, hi e - lo e = c (q e) * ℓ e := fun e => by
    simp only [hhi, hlo, hasucc, hposeq]; ring
  have hsucc : ∀ e e', D.tail e' = D.head e → e' = σ e := fun e e' h =>
    ((D.follows_iff).1 h).symm
  have hqnext : ∀ e, q (σ e) = q e := fun e =>
    (hsame _ _).2 (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)
  suffices hL : Lifts D g q lo hi by
    refine ⟨n, g, q, lo, hi, hL, fun i θ => ?_, fun x y h => (hsame x y).1 h, fun e he => ?_⟩
    · obtain ⟨e, s, hs, he, z, hz⟩ := hL.exists_rep i θ
      rw [hL.apply_rep he hz, hline e s (Ico_subset_Icc_self hs), lineMap_apply_module']
      have hcases : ∀ x, v x 2 = 0 ∨ v x 2 = 1 := fun x => by
        by_cases hx : ∃ y, D.overEdge y = x ∨ D.overEdge y = σ.symm x <;> simp [hv, hx]
      rw [abs_le]
      rcases hcases e with h1 | h1 <;> rcases hcases (σ e) with h2 | h2 <;>
        constructor <;> simp [h1, h2] <;> linarith [hs.1, hs.2]
    · have : ¬ ∃ x, D.overEdge x = e ∨ D.overEdge x = σ.symm e :=
        fun ⟨x, hx⟩ => hx.elim (he x).1 (he x).2
      rw [htail]
      simp [hv, this]
  refine ⟨hgc, hgp, fun e => halt _ _, fun e s hs => ?_, fun e => ?_,
    fun e => ?_, fun e e' h => ?_, fun i θ => ?_, fun x s hs s' hs' _ => ?_, fun e e' h => ?_⟩
  · rw [hline e s hs, htail, hhead]
  · rw [htail, hproj]
  · rw [hhead, hproj, hσ, D.tail_succEdge]
  · obtain rfl := hsucc e e' h
    refine ⟨hqnext e, ?_⟩
    have hiter : σ^[pos e + 1] (rep (q e)) = σ e := by
      rw [Function.iterate_succ_apply', hposeq]
    rcases Nat.lt_or_ge (pos e + 1) (p (q e)) with hlt | hge
    · refine ⟨0, ?_⟩
      have := hpos_eq (q e) _ hlt
      rw [hiter] at this
      simp only [hlo, hhi, hqnext, this]
      simp
    · have hpe : pos e + 1 = p (q e) := le_antisymm (hpos e) hge
      have h0 := hpos_eq (q e) 0 (hp _)
      rw [Function.iterate_zero_apply, ← hperiod (q e), ← hpe, hiter] at h0
      refine ⟨-1, ?_⟩
      simp only [hlo, hhi, hqnext, h0, hpe, hap, ha0]
      push_cast
      ring
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, θ + z * (2 * Real.pi) ∈ Ico (0 : ℝ) (2 * Real.pi) := by
      refine ⟨-⌊θ / (2 * Real.pi)⌋, ?_, ?_⟩ <;> push_cast
      · linarith [(le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le (θ / (2 * Real.pi)))]
      · linarith [(div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one (θ / (2 * Real.pi)))]
    set φ := θ + z * (2 * Real.pi) with hφ
    have hex : ∃ m, φ < a i m := ⟨p i, (hap i).symm ▸ hz.2⟩
    have hm := Nat.find_spec hex
    have hmle : Nat.find hex ≤ p i := Nat.find_min' hex ((hap i).symm ▸ hz.2)
    have hm0 : Nat.find hex ≠ 0 := fun h0 => by
      rw [h0, ha0] at hm
      exact absurd hz.1 (not_le.2 hm)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hk' : a i k ≤ φ := not_lt.1 (Nat.find_min hex (by omega))
    refine ⟨σ^[k] (rep i), hqσ i k, z, ?_⟩
    simp only [hlo, hhi, hqσ, hpos_eq i k (by omega)]
    exact ⟨hk', (hk ▸ hm).le⟩
  · -- over segments are high at both ends and under segments low
    have hover : ∀ e, (e = D.overEdge x ∨ e = σ (D.overEdge x)) → v e 2 = 1 := fun e he => by
      have : ∃ y, D.overEdge y = e ∨ D.overEdge y = σ.symm e := by
        rcases he with rfl | rfl
        · exact ⟨x, Or.inl rfl⟩
        · exact ⟨x, Or.inr (by simp)⟩
      simp [hv, this]
    have hne : ∀ y, D.overEdge y ≠ D.underEdge x := fun y hy => by
      simpa using D.crossing_injective (a₁ := Sum.inl y) (a₂ := Sum.inr x) hy
    have hnplain : ¬ D.IsPlain (D.underEdge x) := fun h => (h x).2 rfl
    have hunder : ∀ e, (e = D.underEdge x ∨ e = σ (D.underEdge x)) → v e 2 = 0 := fun e he => by
      have : ¬ ∃ y, D.overEdge y = e ∨ D.overEdge y = σ.symm e := by
        rintro ⟨y, hy⟩
        rcases he with rfl | rfl
        · rcases hy with hy | hy
          · exact hne y hy
          · refine ((hA (σ.symm (D.underEdge x)) (D.underEdge x) ?_).resolve_right hnplain y).1 hy
            rw [← D.tail_succEdge, ← hσ, Equiv.apply_symm_apply]
        · rcases hy with hy | hy
          · exact ((hA _ _ (D.tail_succEdge (D.underEdge x))).resolve_left hnplain y).1 hy
          · exact hne y (by simpa using hy)
      simp [hv, this]
    rw [htail, hhead, htail, hhead, lineMap_apply_module', lineMap_apply_module']
    simp [hover _ (Or.inl rfl), hover _ (Or.inr rfl), hunder _ (Or.inl rfl),
      hunder _ (Or.inr rfl)]
  · obtain rfl := hsucc e e' h
    simp only [planeVel, hdiff, hqnext]
    set d := D.head e - D.tail e with hd
    set d' := D.head (σ e) - D.tail (σ e) with hd'
    by_cases hdet : det2 d d' = 0
    · obtain ⟨μ, hμ, hμe⟩ := exists_pos_smul_of_det2_eq_zero h hdet
      right
      rw [← hd, ← hd'] at hμe
      have hl : ℓ (σ e) = μ * ℓ e := by
        simp only [hℓdef, ← hd, ← hd', hμe, norm_smul, Real.norm_of_nonneg hμ.le]
      rw [hμe, smul_smul, hl]
      congr 1
      have := (hℓ e).ne'
      have := (hc0 (q e)).ne'
      have := hμ.ne'
      field_simp
    · left
      intro h0
      apply hdet
      simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0 ⊢
      refine (mul_eq_zero.1 (show ((c (q e) * ℓ e)⁻¹ * (c (q e) * ℓ (σ e))⁻¹) *
        (d.1 * d'.2 - d.2 * d'.1) = 0 by linear_combination h0)).resolve_left ?_
      exact mul_ne_zero (inv_ne_zero (mul_ne_zero (hc0 _).ne' (hℓ _).ne'))
        (inv_ne_zero (mul_ne_zero (hc0 _).ne' (hℓ _).ne'))

/-- Renumbered lifts are lifts. -/
theorem Lifts.renumber {n m : ℕ} {P : Fin n → ℝ → Space} {comp : Fin D.numEdges → Fin n}
    {lo hi : Fin D.numEdges → ℝ} (hL : Lifts D P comp lo hi) (ρ : Fin m ≃ Fin n) :
    Lifts D (fun c => P (ρ c)) (fun e => ρ.symm (comp e)) lo hi :=
  ⟨fun c => hL.continuous (ρ c), fun c => hL.periodic (ρ c), hL.lt,
    fun e s hs => by simpa using hL.affine e s hs, fun e => by simpa using hL.tail e,
    fun e => by simpa using hL.head e,
    fun e e' h => ⟨congrArg ρ.symm (hL.next e e' h).1, (hL.next e e' h).2⟩,
    fun c θ => by
      obtain ⟨e, he, hz⟩ := hL.cover (ρ c) θ
      exact ⟨e, by simp [he], hz⟩,
    fun c s hs s' hs' h => by simpa using hL.over c s hs s' hs' h, hL.corner⟩

end FloerLinks.SphereLoops

namespace FloerLinks.Sweep

open FloerLinks.SphereLoops

variable {n r : ℕ} {w : List (Fin (r - 1) × Bool)}

/-- A segment in a row that is not the row of a letter is plain. -/
theorem isPlain_seg_of_row {j : Fin (turn w)} {p : Fin r}
    (hj : ∀ c : Fin w.length, j.1 ≠ 2 * c.1) : (diagram w).IsPlain (seg w j p) :=
  (isPlain_seg_iff w j p).2 fun c hc => absurd hc (hj c)

/-- In a drawn closure a plain segment lies between any two crossings. -/
theorem crossingsApart_closure : CrossingsApart (diagram w) := by
  intro e e' h
  obtain ⟨j, p, rfl⟩ := exists_seg w e
  obtain ⟨j', p', rfl⟩ := exists_seg w e'
  by_cases hj : ∀ c : Fin w.length, j.1 ≠ 2 * c.1
  · exact Or.inl (isPlain_seg_of_row hj)
  push Not at hj
  obtain ⟨c, hc⟩ := hj
  obtain ⟨rfl, -⟩ := seg_inj w ((follows_seg_iff w).1 h)
  refine Or.inr (isPlain_seg_of_row fun c' => ?_)
  have hn : (next w j).1 = j.1 + 1 := next_val w (by
    have := c.isLt; simp only [turn]; omega)
  omega

/-- **A lift of the drawn closure of a braid word**: the component over the top of the position of
each component of a closed braid of the word has its number, and the lift is low and flat over
the rows that return. -/
theorem exists_closureLift {f : Fin n → Fin r} {B : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hB : Braid.IsClosedBraidFrom w f B) :
    ∃ (P : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (comp : Fin (diagram w).numEdges → Fin n)
      (lo hi : Fin (diagram w).numEdges → ℝ), Lifts (diagram w) P comp lo hi ∧
      (∀ c, comp (topSeg w (f c)) = c) ∧
      (∀ i θ, |P i θ 2| ≤ 1) ∧
      ∀ (j : Fin (turn w)) (p : Fin r), 2 * w.length < (j : ℕ) →
        P (comp (seg w j p)) (lo (seg w j p)) 2 = 0 := by
  obtain ⟨m, P, comp, lo, hi, hL, hbound, hcycle, hzero⟩ :=
    exists_lifts (crossingsApart_closure (w := w))
  obtain ⟨δ, hδ, hround⟩ := hL.exists_rounded zero_lt_one
  obtain ⟨φ, hφ⟩ : ∃ φ : ContDiffBump (0 : ℝ), φ.rOut < δ :=
    ⟨⟨δ / 4, δ / 2, by positivity, by linarith⟩, by show δ / 2 < δ; linarith⟩
  obtain ⟨L, h, -, hd, -, -, -⟩ := hround φ hφ
  -- a tracing of the rounding numbers the cycles as the closed braid does
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin n ≃ Fin m, ∀ c, ρ c = comp (topSeg w (f c)) := by
    obtain ⟨comp', u, H⟩ := exists_isTracing hd
    obtain ⟨ρ', hρ'⟩ := exists_componentEquiv H hB
    have hconst : ∀ e (k : ℕ), comp' ((diagram w).succEdge^[k] e) = comp' e := fun e k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (comp_eq_of_follows H ((diagram w).tail_succEdge _)).trans ih
    have hinj : Function.Injective fun c => comp (topSeg w (f c)) := fun c c' hc => by
      obtain ⟨k, hk⟩ := (hcycle _ _ hc).exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow] at hk
      refine ρ'.injective ?_
      rw [hρ', hρ', ← hk, hconst]
    have hcard : Fintype.card (Fin n) = Fintype.card (Fin m) := Fintype.card_congr ρ'
    exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩),
      fun c => rfl⟩
  refine ⟨fun c => P (ρ c), fun e => ρ.symm (comp e), lo, hi, hL.renumber ρ, fun c => ?_,
    fun c θ => hbound _ θ, fun j q hj => ?_⟩
  · simp [← hρ c]
  · simp only [Equiv.apply_symm_apply]
    refine hzero _ fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · exact (isPlain_seg_of_row (j := j) (p := q) (fun c => by have := c.isLt; omega) x).1 hx
    · obtain ⟨j', q', hjq⟩ := exists_seg w ((diagram w).succEdge.symm (seg w j q))
      have hfol : (diagram w).Follows (seg w j' q') (seg w j q) := by
        rw [DrawnDiagram.follows_iff, hjq]
        exact Equiv.apply_symm_apply _ _
      obtain ⟨hjj, -⟩ := seg_inj w ((follows_seg_iff w).1 hfol)
      refine (isPlain_seg_of_row (j := j') (p := q') (fun c hc => ?_) x).1 (hx.trans hjq.symm)
      have hn : (next w j').1 = j'.1 + 1 := next_val w (by
        have := c.isLt; simp only [turn]; omega)
      have := congrArg Fin.val hjj
      have := c.isLt
      omega

end FloerLinks.Sweep

end
