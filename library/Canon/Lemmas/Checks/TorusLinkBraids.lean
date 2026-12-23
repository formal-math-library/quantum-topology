/-
The braids whose closures are the torus links.
-/
import Canon.Lemmas.Braid.BlockCrossing
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.Braid.GarsideDivisors

/-!
# The braids of the torus links

The torus link of type `(m, n)` is the closure of two braids: of the torus braid
`(σ_1 ⋯ σ_(m - 1)) ^ n` on `m` strands, and of the braid `X_{m,n}` on `m + n` strands in which a
cable of `m` strands crosses a cable of `n` strands.

The closure of the torus braid is found as for torus knots, whose curves are the strands of a loop
of configurations around the axis of a torus of revolution; here every component of the link starts
with a strand of its own.

## Main results

* `Checks.TorusLinkBraids.exists_isClosure_torusBraid`: the closure of the torus braid.
* `Checks.TorusLinkBraids.exists_isClosure_blockCrossing`: the closure of `X_{m,n}`.
* `Checks.TorusLinkBraids.eq_blockCrossing_iff`: the number of crossings and the ends of the strands
  determine `X_{m,n}` among the positive braids.
-/

open scoped Manifold ContDiff
open Real Braid Braid.BraidGroup Braid.ClosedBraid

namespace Checks.TorusLinkBraids

/-! ### The closures -/

variable {p q : ℕ}

/-- Two strands of the torus link on `p` strands with `q` twists lie on the same component exactly
when their numbers are congruent modulo `gcd p q`. -/
theorem sameCycle_finRotate_pow_iff (x y : Fin p) :
    (finRotate p ^ q).SameCycle x y ↔ x.val ≡ y.val [MOD Nat.gcd p q] := by
  rw [← sameCycle_toPerm_torusBraid_natCast_iff, toPerm_torusBraid, zpow_natCast]

/-- Every component of the torus link on `p` strands with `q` twists consists of `p / gcd p q`
strands. -/
theorem minimalPeriod_finRotate_pow (k : Fin p) :
    Function.minimalPeriod (finRotate p ^ q) k = p / Nat.gcd p q := by
  have hp : 0 < p := k.pos
  have key : ∀ j : ℕ, Function.IsPeriodicPt (finRotate p ^ q) j k ↔ p ∣ q * j := fun j => by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow, ← pow_mul,
      Fin.ext_iff, val_finRotate_pow]
    constructor
    · intro h
      have h4 : (k + q * j) % p = k % p := by rw [h, Nat.mod_eq_of_lt k.isLt]
      exact ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).1 h4.symm).trans (by simp)
    · rintro ⟨c, hc⟩
      rw [hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
  apply Nat.dvd_antisymm
  · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, key]
    rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_left p q), mul_comm q p,
      Nat.mul_div_assoc _ (Nat.gcd_dvd_right p q)]
    exact Dvd.intro _ rfl
  · obtain ⟨c, hc⟩ := (key _).1 (Function.isPeriodicPt_minimalPeriod (finRotate p ^ q) k)
    have hd : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp
    refine (Nat.coprime_div_gcd_div_gcd hd).dvd_of_dvd_mul_left
      ⟨c, Nat.eq_of_mul_eq_mul_left hd ?_⟩
    rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left p q),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right p q), hc]

/-- A loop of configurations homotopic to the one of the torus link reads a word of a braid that is
conjugate to the torus braid. -/
theorem exists_readsOn_torusBraid (hp : 0 < p) (hq : 0 < q) :
    ∃ (r z : Fin p → ℝ → ℝ) (W : List (Fin (p - 1) × Bool)),
      ConfHomotopic (finRotate p ^ q) (torusRadius p q 0 0) (torusHeight p q 0 0) r z ∧
        ReadsOn r z W (Equiv.refl (Fin p)) 0 (2 * π) ∧
        IsConj (BraidGroup.mk p (FreeGroup.mk W)) (torusBraid p q) := by
  rcases Nat.lt_or_ge 1 p with h | h
  · have ha0 := trackParam_nonneg (torusWidth_pos hp).le (torusWidth_le hp)
    have ha1 := trackParam_lt_one (torusWidth_pos hp) (torusWidth_le hp)
    obtain ⟨W, hW, hstep⟩ := exists_readsOn_torus_step h hq
    have hread := readsOn_torus_steps hp hq hstep hq
    rw [mul_div_assoc, div_self (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hq)), mul_one]
      at hread
    refine ⟨_, _, _, (confHomotopic_torus hp hq ha0 ha1 0).trans
      (confHomotopic_torus_phase hp hq ha0 ha1), hread, ?_⟩
    rw [mk_flatten_replicate, mk_torus_step_word hW, ← zpow_natCast]
    exact (isConj_torusBraid_dualGarside_zpow p q).symm
  · obtain rfl : p = 1 := by omega
    refine ⟨_, _, [], confHomotopic_torus hp hq le_rfl zero_lt_one 0,
      ⟨by positivity, fun θ _ b b' hb => absurd hb (by simp [Subsingleton.elim b b'])⟩, ?_⟩
    rw [(BraidGroup.subsingleton_of_le_one le_rfl).elim (torusBraid 1 q) 1]
    exact IsConj.refl 1

/-- For a divisor `d` of `p` the strand number `-c` modulo `p` is congruent to `k` modulo `d`
exactly when `d` divides `k + c`. -/
theorem sub_mod_modEq_iff {d c : ℕ} (hd : d ∣ p) (hc : c ≤ p) (k : ℕ) :
    (p - c) % p ≡ k [MOD d] ↔ d ∣ k + c := by
  have h1 : (p - c) % p ≡ p - c [MOD d] := (Nat.mod_modEq _ p).of_dvd hd
  have h2 : p - c + c ≡ 0 [MOD d] := by
    rw [Nat.sub_add_cancel hc]
    exact (Nat.modEq_zero_iff_dvd).2 hd
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    exact ((h1.symm.trans h).symm.add_right c).trans h2
  · intro h
    exact h1.trans (Nat.ModEq.add_right_cancel' c (h2.trans h.symm))

/-- Among the strands with the numbers `-c` modulo `p` for `c < gcd q p` there is exactly one in
every component of the torus link. -/
theorem existsUnique_sameCycle (hp : 0 < p) (k : Fin p) :
    ∃! c : Fin (Int.gcd q p),
      (finRotate p ^ q).SameCycle ⟨(p - c) % p, Nat.mod_lt _ hp⟩ k := by
  have hg : Int.gcd q p = Nat.gcd p q := by rw [Int.gcd_natCast_natCast, Nat.gcd_comm]
  have hd : 0 < Int.gcd q p := hg ▸ Nat.gcd_pos_of_pos_left q hp
  have hdp : Int.gcd q p ∣ p := hg ▸ Nat.gcd_dvd_left p q
  have key : ∀ c : Fin (Int.gcd q p),
      (finRotate p ^ q).SameCycle ⟨(p - c) % p, Nat.mod_lt _ hp⟩ k ↔
        Int.gcd q p ∣ k + c := fun c => by
    rw [sameCycle_finRotate_pow_iff, ← hg]
    exact sub_mod_modEq_iff hdp (c.isLt.le.trans (Nat.le_of_dvd hp hdp)) k
  have h0 : Int.gcd q p ∣ k + (Int.gcd q p - k % Int.gcd q p) % Int.gcd q p := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod, Nat.add_sub_cancel' (Nat.mod_lt _ hd).le,
      Nat.mod_self]
  refine ⟨⟨_, Nat.mod_lt _ hd⟩, (key _).2 h0, fun c hc => Fin.ext ?_⟩
  exact (Nat.ModEq.add_left_cancel' k ((Nat.modEq_zero_iff_dvd.2 ((key c).1 hc)).trans
    (Nat.modEq_zero_iff_dvd.2 h0).symm)).eq_of_lt_of_lt c.isLt (Nat.mod_lt _ hd)

/-- On the Clifford torus the strand number `-c` modulo `p`, with its parameter shifted, is the
component `c` of the torus link `T(q, p)`. -/
theorem torusPoint_torusAngle (hp : 0 < p) {c : ℕ} (hc : c ≤ p) (t : ℝ) :
    Knot.torusPoint (1 / √2) (1 / √2)
        ((p / Nat.gcd p q : ℕ) * t + 2 * π * c * q / ((q : ℝ) ^ 2 + (p : ℝ) ^ 2))
        (torusAngle p q 0 ⟨(p - c) % p, Nat.mod_lt _ hp⟩
          ((p / Nat.gcd p q : ℕ) * t + 2 * π * c * q / ((q : ℝ) ^ 2 + (p : ℝ) ^ 2))) =
      Knot.torusCurve q p c t := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hg : Int.gcd q p = Nat.gcd p q := by rw [Int.gcd_natCast_natCast, Nat.gcd_comm]
  have e1 : (((p : ℤ) / (Nat.gcd p q : ℤ) : ℤ) : ℝ) = ((p / Nat.gcd p q : ℕ) : ℝ) := by
    rw [← Int.natCast_div, Int.cast_natCast]
  have e2 : (((q : ℤ) / (Nat.gcd p q : ℤ) : ℤ) : ℝ) = ((q / Nat.gcd p q : ℕ) : ℝ) := by
    rw [← Int.natCast_div, Int.cast_natCast]
  have e3 : (q : ℝ) * ((p / Nat.gcd p q : ℕ) : ℝ) = p * ((q / Nat.gcd p q : ℕ) : ℝ) := by
    have h : q * (p / Nat.gcd p q) = p * (q / Nat.gcd p q) := by
      rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_left p q), mul_comm q p,
        Nat.mul_div_assoc _ (Nat.gcd_dvd_right p q)]
    exact_mod_cast h
  obtain ⟨m, e4⟩ : ∃ m : ℕ, (((p - c) % p : ℕ) : ℝ) = p - c - p * m := by
    refine ⟨(p - c) / p, ?_⟩
    rw [← Nat.cast_sub hc, eq_sub_iff_add_eq]
    exact_mod_cast Nat.mod_add_div (p - c) p
  unfold Knot.torusCurve
  rw [hg, e1, e2, Int.cast_natCast, Int.cast_natCast]
  refine Knot.torusPoint.eq_iff.2 ⟨Or.inr ⟨0, by simp⟩, Or.inr ⟨1 - m, ?_⟩⟩
  have hD : (q : ℝ) ^ 2 + (p : ℝ) ^ 2 ≠ 0 := by positivity
  unfold torusAngle
  simp only [e4]
  generalize ((p / Nat.gcd p q : ℕ) : ℝ) = P at e3 ⊢
  generalize ((q / Nat.gcd p q : ℕ) : ℝ) = Q at e3 ⊢
  push_cast
  field_simp
  linear_combination t * ((q : ℝ) ^ 2 + (p : ℝ) ^ 2) * e3

/-- **The torus link is the closure of the torus braid.** For all positive `p` and `q` the torus
braid `(σ_1 ⋯ σ_(p - 1)) ^ q` on `p` strands has a closure in `ℝ³` whose image in the 3-sphere is
the torus link `T(q, p)` on the Clifford torus, which has `gcd q p` components. -/
theorem exists_isClosure_torusBraid (hp : 0 < p) (hq : 0 < q) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Int.gcd q p),
      IsClosure (torusBraid p q) K ∧ K.toSphere = Knot.torusLink q p := by
  have hc := isConfLoop_torus hp hq (le_refl (0 : ℝ)) zero_lt_one 0
  let f : Fin (Int.gcd q p) → Fin p := fun c => ⟨(p - c) % p, Nat.mod_lt _ hp⟩
  have hf : ∀ k : Fin p, ∃! c : Fin (Int.gcd q p), (finRotate p ^ q).SameCycle (f c) k :=
    existsUnique_sameCycle hp
  -- the closed curves of the strands
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Int.gcd q p),
      ∀ (c : Fin (Int.gcd q p)) (t : ℝ),
        K₁ c t = cyl (torusRadius p q 0 0 (f c)
            (Function.minimalPeriod (finRotate p ^ q) (f c) * t),
          torusHeight p q 0 0 (f c) (Function.minimalPeriod (finRotate p ^ q) (f c) * t))
          (Function.minimalPeriod (finRotate p ^ q) (f c) * t) :=
    ⟨strandLink (finRotate p ^ q)
      (fun k θ => (torusRadius p q 0 0 k θ, torusHeight p q 0 0 k θ)) f hf
      (fun k => (hc.contDiff_r k).prodMk (hc.contDiff_z k))
      (fun k θ => Prod.ext (hc.shift_r k θ) (hc.shift_z k θ))
      (fun θ k k' hkk => hc.inj θ k k' (congrArg Prod.fst hkk) (congrArg Prod.snd hkk))
      (fun k θ => hc.pos k θ), fun c t => rfl⟩
  obtain ⟨r, z, W, hhom, hread, hconj⟩ := exists_readsOn_torusBraid hp hq
  have hcl := isClosure_of_confHomotopic_readsOn hhom hread f hf K₁ hK₁
  obtain ⟨γ, hγ⟩ := isConj_iff.1 hconj
  -- the parameters are shifted so that the components are those of the torus link
  have hP : ((p / Nat.gcd p q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2
    (Nat.div_pos (Nat.gcd_le_left q hp) (Nat.gcd_pos_of_pos_left q hp)).ne'
  let s : Fin (Int.gcd q p) → ℝ := fun c =>
    2 * π * c * q / ((q : ℝ) ^ 2 + (p : ℝ) ^ 2) / (p / Nat.gcd p q : ℕ)
  refine ⟨K₁.reparam (fun c t => t + s c) (fun c => contDiff_id.add contDiff_const)
    (fun c t => by simp) (fun c t => by ring), ?_, ?_⟩
  · rw [← hγ]
    exact ((isClosure_conj_iff γ).2 hcl).of_isotopic (Knot.Link.isotopic_reparam K₁ _ _ _ _)
  · refine Knot.Link.ext fun c t => Subtype.ext ?_
    have hcp : (c : ℕ) ≤ p := by
      have h1 := c.isLt
      have h2 : Int.gcd q p ≤ p := Nat.le_of_dvd hp (by
        rw [Int.gcd_natCast_natCast]
        exact Nat.gcd_dvd_right q p)
      omega
    refine Eq.trans ?_ (torusPoint_torusAngle hp hcp t)
    have e : ((p / Nat.gcd p q : ℕ) : ℝ) * (t + s c) =
        (p / Nat.gcd p q : ℕ) * t + 2 * π * c * q / ((q : ℝ) ^ 2 + (p : ℝ) ^ 2) := by
      rw [mul_add, mul_div_cancel₀ _ hP]
    rw [Knot.Link.toSphere_apply, Knot.Link.reparam_apply, hK₁, minimalPeriod_finRotate_pow, e]
    unfold torusRadius torusHeight
    rw [stereoInv_cyl_track]

/-- **The torus link is the closure of the crossing of two cables.** For all positive `m` and `n`
the braid `X_{m,n}` on `m + n` strands has a closure in `ℝ³` whose image in the 3-sphere is the
same torus link as for the torus braid on `m` strands with `n` twists. -/
theorem exists_isClosure_blockCrossing {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Int.gcd n m),
      IsClosure (blockCrossing m n) K ∧ K.toSphere = Knot.torusLink n m := by
  obtain ⟨K, hK, h⟩ := exists_isClosure_torusBraid hm hn
  exact ⟨K, (markovEquiv_blockCrossing_torusBraid hm n).isClosure_iff.2 hK, h⟩

/-! ### The picture of two crossing cables -/

section Picture

open Garside Garside.Perm

/-- A positive braid with no more crossings than its permutation has inversions is determined by
its permutation: two positive braids in which any two strands cross at most once are equal if they
connect the same points. -/
theorem eq_of_toPerm_eq {N : ℕ} {x y : BraidGroup N} (hx : x ∈ positiveSubmonoid N)
    (hy : y ∈ positiveSubmonoid N) (h : toPerm N x = toPerm N y)
    (hlx : Multiplicative.toAdd (exponentSum N x) = invCount (toPerm N x))
    (hly : Multiplicative.toAdd (exponentSum N y) = invCount (toPerm N y)) : x = y := by
  rcases N with _ | N
  · exact (BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)).elim _ _
  · have hs := (garsideSystem_positive N).toBraidSystem
    have key : ∀ (z : BraidGroup (N + 1)) (hz : z ∈ positiveSubmonoid (N + 1)),
        Multiplicative.toAdd (exponentSum (N + 1) z) = invCount (toPerm (N + 1) z) →
          permBraid (posGen N) (toPerm (N + 1) z) = ⟨z, hz⟩ := by
      intro z hz hl
      have h1 : posLen N ⟨z, hz⟩ = invCount (posPerm N ⟨z, hz⟩) := by
        unfold posLen
        rw [hl]
        rfl
      obtain ⟨v, hv⟩ := hs.mem_range_permBraid_iff.2 h1
      have h2 : v = toPerm (N + 1) z := by
        rw [← hs.perm_permBraid v, hv]
        rfl
      rw [← h2, hv]
    have h1 := key x hx hlx
    rw [h, key y hy hly] at h1
    exact (congrArg Subtype.val h1).symm

/-- The permutation of the crossing of a cable of `m` strands with a cable of `n` strands has
`m * n` inversions: the pairs of strands of different cables. -/
theorem invCount_toPerm_blockCrossing (m n : ℕ) :
    invCount (toPerm (m + n) (blockCrossing m n)) = m * n := by
  have h : inversions (toPerm (m + n) (blockCrossing m n)) =
      (Finset.univ : Finset (Fin m × Fin n)).map
        ((Fin.castAddEmb n).prodMap (Fin.natAddEmb m)) := by
    ext ⟨a, b⟩
    rw [mem_inversions, Fin.lt_def, Fin.lt_def, toPerm_blockCrossing_apply_val,
      toPerm_blockCrossing_apply_val]
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : a.val < m ∧ m ≤ b.val := by split_ifs at h2 <;> omega
      exact ⟨⟨a, h3.1⟩, ⟨b - m, by omega⟩, Prod.ext rfl (Fin.ext (Nat.add_sub_cancel' h3.2))⟩
    · rintro ⟨c, d, h⟩
      have ha : a.val = c.val := congrArg (fun p => p.1.val) h.symm
      have hb : b.val = m + d.val := congrArg (fun p => p.2.val) h.symm
      have hc := c.isLt
      have hd := d.isLt
      rw [if_neg (by omega), if_pos (by omega)]
      omega
  rw [invCount, h, Finset.card_map]
  simp

/-- **The picture of two crossing cables determines the braid.** The braid `X_{m,n}` is the only
positive braid on `m + n` strands with `m * n` crossings in which the cable of the `m` strands that
end on the left changes places with the cable of the other `n` strands and in either cable the
order of the strands is kept. -/
theorem eq_blockCrossing_iff {m n : ℕ} (b : BraidGroup (m + n)) :
    b = blockCrossing m n ↔ b ∈ positiveSubmonoid (m + n) ∧
      Multiplicative.toAdd (exponentSum (m + n) b) = m * n ∧
      ∀ x, (toPerm (m + n) b x).val = if x.val < m then x.val + n else x.val - m := by
  constructor
  · rintro rfl
    exact ⟨blockCrossing_mem_positiveSubmonoid m n, toAdd_exponentSum_blockCrossing m n,
      toPerm_blockCrossing_apply_val m n⟩
  · rintro ⟨hb, hl, hp⟩
    have h : toPerm (m + n) b = toPerm (m + n) (blockCrossing m n) :=
      Equiv.ext fun x => Fin.ext (by rw [hp, toPerm_blockCrossing_apply_val])
    refine eq_of_toPerm_eq hb (blockCrossing_mem_positiveSubmonoid m n) h ?_ ?_
    · rw [hl, h, invCount_toPerm_blockCrossing, Nat.cast_mul]
    · rw [toAdd_exponentSum_blockCrossing, invCount_toPerm_blockCrossing, Nat.cast_mul]

end Picture

end Checks.TorusLinkBraids
