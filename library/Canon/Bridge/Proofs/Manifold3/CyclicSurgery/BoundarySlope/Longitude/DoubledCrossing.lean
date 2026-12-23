/-
The crossings of the torus with the two copies of a coherent surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledSetting

/-!
# Crossings of the doubled split

In the setting of the doubled split the map to the circle of the surface, read through the
straightening map, does not take the value one on the first piece and is minus one on the circles
of the split.  Over each annulus of the second piece the torus runs through the collar from the
copy at one side to that at the other, so the lift steps by one turn, with the same sign each
time, and takes different values at the even circles of the plane.

## Main results

* `CyclicSurgery.Split.IsDoubled.exists_crossing`
-/

open Set Function Topology Real
open scoped Manifold ContDiff

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **The crossing data.** -/
theorem IsDoubled.exists_crossing {τ : C(Circle × Circle, M)} {r : ℤ × ℤ}
    {φ : FundamentalGroup M (τ (1, 1)) →* Multiplicative ℤ} {E : Canon.TwoSidedCut M}
    {f : C(M, Circle)} {R : C(M, M)} {Ψ : Circle × Circle ≃ₜ Circle × Circle} {P : Split M}
    (h : P.IsDoubled τ r φ E f R Ψ) :
    ∃ (θ : C(M, Circle)) (g : ℝ → ℝ) (c : Circle), Continuous g ∧
      (∀ t, θ (P.plane (0, t)) = Circle.exp (g t)) ∧ (∀ p : ℤ, θ (P.plane (0, p)) = c) ∧
      (∀ z ∈ P.pieceOne, θ z ≠ 1) ∧
      ∀ j k : ℤ, g ((2 * j : ℤ) : ℝ) = g ((2 * k : ℤ) : ℝ) → j = k := by
  obtain ⟨sg, hsg, hcirc⟩ := h.circle_mem
  have hR : ∀ (s : E.surface) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
      f (E.collar (s, t)) = Circle.exp (π * t) := fun s t ht => h.collar_eq s t ht
  -- an integral height of the plane goes to the copy of its parity
  have hplane : ∀ p : ℤ, ∃ s : E.surface,
      R (P.plane (0, (p : ℝ))) = E.collar (s, (-1) ^ p * sg) := by
    intro p
    have hn : (2 * P.num : ℤ) ≠ 0 := by have := P.num_pos; omega
    have hk : ((p % (2 * P.num)).toNat : ℤ) = p - 2 * P.num * (p / (2 * P.num)) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg p hn), Int.emod_def]
    have e : P.plane (0, (p : ℝ)) = P.circle (p % (2 * P.num)).toNat 1 := by
      have hn' : (P.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.num_pos.ne'
      have hk' : (((p % (2 * P.num)).toNat : ℕ) : ℝ) = p - 2 * P.num * (p / (2 * P.num) : ℤ) := by
        exact_mod_cast hk
      show P.torus (Circle.exp (2 * π * 0), _) = P.torus (1, _)
      rw [mul_zero, Circle.exp_zero]
      refine congrArg (fun z => P.torus (1, z)) (Circle.exp_eq_exp.2 ⟨p / (2 * P.num), ?_⟩)
      rw [hk']
      field_simp
      ring
    have hpow : (-1 : ℝ) ^ (p % (2 * P.num)).toNat = (-1) ^ p := by
      rw [← zpow_natCast, hk, zpow_sub₀ (by norm_num), mul_assoc, zpow_mul]
      norm_num
    obtain ⟨⟨s, t⟩, ⟨-, ht⟩, hst⟩ := hcirc (p % (2 * P.num)).toNat 1
    obtain rfl : t = (-1) ^ (p % (2 * P.num)).toNat * sg := ht
    exact ⟨s, by rw [e, ← hst, hpow]⟩
  -- the lift along the torus
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (f (R (P.plane (0, 0))))
  obtain ⟨g, ⟨-, hg⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun t : ℝ => f (R (P.plane (0, t))), by fun_prop⟩ 0 t₀ ht₀
  have hgθ : ∀ t, Circle.exp (g t) = f (R (P.plane (0, t))) := fun t => congrFun hg t
  have hc : ∀ p : ℤ, f.comp R (P.plane (0, p)) = Circle.exp π := fun p => by
    obtain ⟨s, hs⟩ := hplane p
    have hflip : Circle.exp (π * -1) = Circle.exp π :=
      Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
    rcases hsg with rfl | rfl <;> rcases Int.even_or_odd p with hp | hp <;>
      simp only [ContinuousMap.comp_apply, hs, hp.neg_one_zpow, one_mul, neg_mul, neg_neg] <;>
      rw [hR s _ (by norm_num)] <;> first | rw [mul_one] | exact hflip
  have hpiece : ∀ z ∈ P.pieceOne, f.comp R z ≠ 1 := fun z hz h1 => by
    rw [h.pieceOne_eq] at hz
    by_cases hE : R z ∈ E.surface
    · exact hz ⟨(⟨R z, hE⟩, 0), ⟨trivial, by norm_num⟩, E.collar_zero _⟩
    · exact h.ne_one _ hE h1
  refine ⟨f.comp R, g, Circle.exp π, g.continuous, fun t => (hgθ t).symm, hc, hpiece, ?_⟩
  -- one turn over each annulus of the second piece, the same way round
  have hstep : ∀ j : ℤ, g ((2 * j + 1 : ℤ) : ℝ) = g ((2 * j : ℤ) : ℝ) + -(2 * π * sg) := by
    intro j
    set a : ℝ := ((2 * j : ℤ) : ℝ) with ha
    have hb : ((2 * j + 1 : ℤ) : ℝ) = a + 1 := by rw [ha]; push_cast; ring
    have hband : ∀ t ∈ Icc a (a + 1), ∃ q : E.surface × ℝ,
        q.2 ∈ Icc (-1 : ℝ) 1 ∧ E.collar q = R (P.plane (0, t)) := fun t ht => by
      have hmem : P.plane (0, t) ∈ P.pieceTwo := by
        refine (P.collar_mem_pieceTwo _).2 ?_
        rw [P.im_exp_pow_num]
        have e : sin (π * t) = sin (π * (t - a)) := by
          rw [show π * t = π * (t - a) + (2 * j : ℤ) * π by rw [ha]; ring, sin_add_int_mul_pi,
            zpow_mul]
          norm_num
        rw [e]
        exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (by linarith [ht.1]))
          (mul_le_of_le_one_right pi_pos.le (by linarith [ht.2]))
      rw [h.pieceTwo_eq] at hmem
      obtain ⟨q, hq, hqe⟩ := hmem
      exact ⟨q, hq.2, hqe⟩
    obtain ⟨s₀, -⟩ := hplane 0
    have : Nonempty (E.surface × ℝ) := ⟨(s₀, 0)⟩
    choose! q hq hqe using hband
    have hcont : ContinuousOn (fun t => (q t).2) (Icc a (a + 1)) := by
      have h1 : ContinuousOn q (Icc a (a + 1)) := E.isOpenEmbedding.isInducing.continuousOn_iff.2
        (ContinuousOn.congr (f := fun t => R (P.plane (0, t))) (by fun_prop) hqe)
      exact continuous_snd.comp_continuousOn h1
    have key := Circle.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc
      (g₁ := g) (g₂ := fun t => π * (q t).2 + (g a - π * (q a).2))
      g.continuous.continuousOn ((continuousOn_const.mul hcont).add continuousOn_const)
      (fun t ht => by
        have hla : a ∈ Icc a (a + 1) := left_mem_Icc.2 (by linarith)
        have e : ∀ t ∈ Icc a (a + 1), Circle.exp (g t) = Circle.exp (π * (q t).2) := fun t ht => by
          rw [hgθ, ← hqe t ht, ← hR (q t).1 _ (hq t ht)]
        simp only [Function.comp_apply, Circle.exp_add, Circle.exp_sub]
        rw [e t ht, e a hla, div_self', mul_one])
      (left_mem_Icc.2 (by linarith)) (by ring)
    obtain ⟨s, hs⟩ := hplane (2 * j)
    obtain ⟨s', hs'⟩ := hplane (2 * j + 1)
    rw [← ha, ← hqe a (left_mem_Icc.2 (by linarith))] at hs
    rw [hb, ← hqe (a + 1) (right_mem_Icc.2 (by linarith))] at hs'
    have hqa := congrArg Prod.snd (E.isOpenEmbedding.injective hs)
    have hqb := congrArg Prod.snd (E.isOpenEmbedding.injective hs')
    have hv : g (a + 1) = π * (q (a + 1)).2 + (g a - π * (q a).2) :=
      key (right_mem_Icc.2 (by linarith))
    have hev : (-1 : ℝ) ^ (2 * j) = 1 := by rw [zpow_mul]; norm_num
    simp only [zpow_add₀ (show (-1 : ℝ) ≠ 0 by norm_num), hev, zpow_one, one_mul] at hqa hqb
    rw [hb, hv, hqa, hqb]
    ring
  -- no change over each annulus of the first piece
  have hflat : ∀ j : ℤ, g ((2 * j + 1 : ℤ) : ℝ) = g ((2 * (j + 1) : ℤ) : ℝ) := by
    intro j
    have hne : ∀ t ∈ Icc ((2 * j + 1 : ℤ) : ℝ) ((2 * (j + 1) : ℤ) : ℝ),
        Circle.exp (g t) ≠ 1 := fun t ht h1 => by
      have hb : ((2 * (j + 1) : ℤ) : ℝ) = ((2 * j + 1 : ℤ) : ℝ) + 1 := by push_cast; ring
      rw [hb] at ht
      have hE : R (P.plane (0, t)) ∈ E.surface := by
        by_contra hE
        exact h.ne_one _ hE ((hgθ t).symm.trans h1)
      have hmem : P.plane (0, t) ∈ P.pieceTwo := by
        rw [h.pieceTwo_eq]
        exact ⟨(⟨R (P.plane (0, t)), hE⟩, 0), ⟨trivial, by norm_num⟩, E.collar_zero _⟩
      have hs : 0 ≤ sin (π * t) := by
        have h2 := (P.collar_mem_pieceTwo _).1 hmem
        rw [P.im_exp_pow_num] at h2
        exact h2
      have hodd : (-1 : ℝ) ^ (2 * j + 1) = -1 := Odd.neg_one_zpow ⟨j, rfl⟩
      have e : sin (π * t) = -sin (π * (t - ((2 * j + 1 : ℤ) : ℝ))) := by
        rw [show π * t = π * (t - ((2 * j + 1 : ℤ) : ℝ)) + ((2 * j + 1 : ℤ) : ℝ) * π by ring,
          sin_add_int_mul_pi, hodd, neg_one_mul]
      have hs' : 0 ≤ sin (π * (t - ((2 * j + 1 : ℤ) : ℝ))) :=
        sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (sub_nonneg.2 ht.1))
          (mul_le_of_le_one_right pi_pos.le (by linarith [ht.2]))
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 (show sin (π * t) = 0 by linarith)
      have htn : t = (n : ℝ) := mul_left_cancel₀ pi_ne_zero (by linarith)
      subst htn
      have hπ : Circle.exp π = 1 := (hc n).symm.trans ((hgθ n).symm.trans h1)
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hπ.trans Circle.exp_zero.symm)
      have hm1 : (1 : ℝ) = 2 * (m : ℝ) := mul_left_cancel₀ pi_ne_zero (by linarith)
      have hm2 : (1 : ℤ) = 2 * m := by exact_mod_cast hm1
      omega
    have hp : ∀ p : ℤ, ∃ m : ℤ, g (p : ℝ) = π + m * (2 * π) := fun p =>
      Circle.exp_eq_exp.1 ((hgθ p).trans (hc p))
    obtain ⟨m, hm⟩ := hp (2 * j + 1)
    obtain ⟨n, hn⟩ := hp (2 * (j + 1))
    have hle : ((2 * j + 1 : ℤ) : ℝ) ≤ ((2 * (j + 1) : ℤ) : ℝ) := Int.cast_le.2 (by omega)
    have himg : uIcc (g ((2 * j + 1 : ℤ) : ℝ)) (g ((2 * (j + 1) : ℤ) : ℝ)) ⊆
        g '' uIcc ((2 * j + 1 : ℤ) : ℝ) ((2 * (j + 1) : ℤ) : ℝ) :=
      intermediate_value_uIcc g.continuous.continuousOn
    have key : ∀ k : ℤ, (k : ℝ) * (2 * π) ∉
        uIcc (g ((2 * j + 1 : ℤ) : ℝ)) (g ((2 * (j + 1) : ℤ) : ℝ)) := fun k hk => by
      obtain ⟨t, ht, hgt⟩ := himg hk
      rw [uIcc_of_le hle] at ht
      refine hne t ht ?_
      rw [hgt, ← Circle.exp_zero]
      exact Circle.exp_eq_exp.2 ⟨k, by ring⟩
    have hpos := Real.two_pi_pos
    rcases lt_trichotomy m n with hmn | hmn | hmn
    · have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.2 hmn
      have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
      refine (key (m + 1) (mem_uIcc.2 (Or.inl ⟨?_, ?_⟩))).elim
      · rw [hm]
        push_cast
        linarith
      · rw [hn]
        push_cast
        linarith
    · rw [hm, hn, hmn]
    · have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_iff.2 hmn
      have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
      refine (key m (mem_uIcc.2 (Or.inr ⟨?_, ?_⟩))).elim
      · rw [hn]
        linarith
      · rw [hm]
        linarith
  have hnext : ∀ j : ℤ, g ((2 * (j + 1) : ℤ) : ℝ) = g ((2 * j : ℤ) : ℝ) + -(2 * π * sg) :=
    fun j => (hflat j).symm.trans (hstep j)
  have hall : ∀ j : ℤ,
      g ((2 * j : ℤ) : ℝ) = g ((2 * 0 : ℤ) : ℝ) + (j : ℝ) * -(2 * π * sg) := by
    intro j
    induction j using Int.induction_on
    · simp
    · rename_i i ih
      rw [hnext (i : ℤ), ih]
      push_cast
      ring
    · rename_i i ih
      have h1 := hnext (-(i : ℤ) - 1)
      rw [sub_add_cancel, ih] at h1
      have h2 : ((-(i : ℤ) - 1 : ℤ) : ℝ) = ((-(i : ℤ) : ℤ) : ℝ) - 1 := by push_cast; ring
      rw [h2, sub_mul, one_mul]
      linarith
  have he : -(2 * π * sg) ≠ 0 := by
    rcases hsg with rfl | rfl <;> simp [pi_ne_zero]
  intro j k hjk
  have h1 : (j : ℝ) * -(2 * π * sg) = (k : ℝ) * -(2 * π * sg) :=
    add_left_cancel ((hall j).symm.trans (hjk.trans (hall k)))
  exact Int.cast_injective (mul_right_cancel₀ he h1)

end CyclicSurgery.Split

end
