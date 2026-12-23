import Canon.Lemmas.Cluster.PathOrdered
import Canon.Lemmas.Cluster.Scattering.LineBrokenLines
import Canon.Lemmas.Cluster.Scattering.Mutation.Monomial

/-!
# Theta functions of a diagram of one wall with multipliers

For a diagram whose only wall is a whole hyperplane `n^⊥` with the function `1 + X`, over any
multipliers, a broken line bends at most once, and the theta function of an exponent `m₀` of
negative height has on the positive side the coefficients of `(1 + X) ^ |⟨n₀', m₀⟩|`, `n₀'` the
generator of `ℝ≥0 n ∩ N°`. So the multiple of `n` that generates this monoid is read off the
theta function.

## Main statements

* `Cluster.isMultiplierBend_iff_of_singleWall`: the bends.
* `Cluster.multiplierTheta_singleWall`: the theta functions.
-/

open Matrix

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- A piecewise linear path whose exponents have constant pairing with a covector moves linearly
in this pairing. -/
theorem intPairing_brokenPath_of_forall_eq (c : ι → ℤ) (m₀ : ι → ℤ) (l : List (ℝ × (ι → ℤ)))
    (Q : ι → ℝ) (t : ℝ) (h : ∀ b ∈ l, c ⬝ᵥ b.2 = c ⬝ᵥ m₀) :
    intPairing c (brokenPath m₀ l Q t) = intPairing c Q - t * (c ⬝ᵥ m₀ : ℤ) := by
  have hlin : ∀ (x : ι → ℝ) (s : ℝ) (a : ι → ℤ),
      intPairing c (x + s • fun i => (a i : ℝ)) = intPairing c x + s * (c ⬝ᵥ a : ℤ) := by
    intro x s a
    rw [intPairing_add_right, intPairing_smul_right, intPairing_intCast]
  induction l generalizing m₀ t with
  | nil =>
    rw [brokenPath, sub_eq_add_neg Q, ← neg_smul, hlin]
    ring
  | cons b l ih =>
    have hb := h b List.mem_cons_self
    have hl : ∀ e ∈ l, c ⬝ᵥ e.2 = c ⬝ᵥ b.2 := fun e he => by
      rw [h e (List.mem_cons_of_mem _ he), hb]
    unfold brokenPath
    split
    · rw [hlin, ih b.2 b.1 hl, hb]
      ring
    · rw [ih b.2 t hl, hb]

variable [DecidableEq ι] {B : Matrix ι ex ℤ} {𝔇 : ScatteringDiagram B ℚ} {W : Wall B ℚ}
  {d : ι → ℕ+}

omit [DecidableEq ι] in
/-- **The bends on a diagram of one wall with the function `1 + X`**: the term of order `j` of
`c z ^ m (1 + X) ^ |⟨n₀', m⟩|`, on the wall. -/
theorem isMultiplierBend_iff_of_singleWall (hW : 𝔇.walls = {W})
    (hs : W.series = 1 + PowerSeries.X) (x : ι → ℝ) (c : ℚ) (m : ι → ℤ) (c' : ℚ) (m' : ι → ℤ) :
    𝔇.IsMultiplierBend d x c m c' m' ↔
      x ∈ W.support ∧ ∃ j : ℕ, 0 < j ∧ m' = m + j • wallExponent B W.normal ∧
        c' = c * ((dualNormalPairing d W.normal m).natAbs.choose j : ℚ) ∧ c' ≠ 0 := by
  classical
  have hprod : ∀ (j : ℕ), 0 < j → x ∈ W.support → PowerSeries.coeff j
      (∏ᶠ (V : Wall B ℚ) (_ : V ∈ 𝔇.walls ∧ x ∈ V.support ∧
          V.NontrivialAt (j * W.normal.degree)),
        V.series ^ (dualNormalPairing d W.normal m).natAbs) =
      ((dualNormalPairing d W.normal m).natAbs.choose j : ℚ) := by
    intro j hj hx
    have hp : ∀ V : Wall B ℚ, (V ∈ 𝔇.walls ∧ x ∈ V.support ∧
        V.NontrivialAt (j * W.normal.degree)) = (V ∈ ({W} : Set (Wall B ℚ))) :=
      fun V => propext ⟨fun h => hW ▸ h.1, fun h => by
        obtain rfl : V = W := h
        exact ⟨hW ▸ rfl, hx, 1, one_pos, Nat.mul_le_mul_right _ hj, by simp [hs]⟩⟩
    rw [finprod_congr fun V => finprod_congr_Prop (hp V) fun _ => rfl, finprod_mem_singleton,
      hs, coeff_one_add_X_pow]
  constructor
  · rintro ⟨n, hn, j, hj, hm, hc, hc'⟩
    by_cases hx : x ∈ W.support
    · obtain rfl := hn W (by rw [hW]; rfl) hx
      rw [hprod j hj hx] at hc
      exact ⟨hx, j, hj, hm, hc, hc'⟩
    · refine absurd ?_ hc'
      rw [hc, finprod_of_forall_not fun V h => hx (by
        have hV := h.1
        rw [hW] at hV
        obtain rfl : V = W := hV
        exact h.2.1), PowerSeries.coeff_one, if_neg hj.ne', mul_zero]
  · rintro ⟨hx, j, hj, hm, hc, hc'⟩
    refine ⟨W.normal, fun V hV _ => ?_, j, hj, hm, by rw [hprod j hj hx, hc], hc'⟩
    rw [hW] at hV
    rw [show V = W from hV]

variable {m₀ : ι → ℤ} {Q : ι → ℝ}

omit [DecidableEq ι] in
/-- A broken line on a diagram of one hyperplane with the function `1 + X` is straight, or bends
once, where its path meets the hyperplane. -/
theorem bends_of_singleWall (hW : 𝔇.walls = {W}) (hs : W.series = 1 + PowerSeries.X)
    (hsupp : W.support = wallHyperplane W.normal) (γ : MultiplierBrokenLine 𝔇 d m₀ Q) :
    γ.bends = [] ∨ ∃ j : ℕ, 0 < j ∧
      γ.bends = [(intPairing (wallNormal W.normal) Q / wallHeight W.normal m₀,
        ((dualNormalPairing d W.normal m₀).natAbs.choose j : ℚ),
        m₀ + j • wallExponent B W.normal)] := by
  set N := wallNormal W.normal
  have hconst : ∀ b ∈ γ.bends, N ⬝ᵥ b.2.2 = N ⬝ᵥ m₀ := by
    intro b hb
    refine List.IsChain.cons_induction (fun a : ℝ × ℚ × (ι → ℤ) => N ⬝ᵥ a.2.2 = N ⬝ᵥ m₀) _
      γ.bend_rule ?_ rfl b hb
    rintro a e ⟨-, h⟩ ha
    obtain ⟨-, j, -, hm, -⟩ := (isMultiplierBend_iff_of_singleWall hW hs _ _ _ _ _).1 h
    have := wallHeight_add_nsmul W.skew W.normal a.2.2 j
    rw [wallExponent_nsmul, wallHeight, wallHeight, ← hm] at this
    rw [dotProduct_comm, this, dotProduct_comm, ha]
  have hpath : ∀ t, intPairing N (brokenPath m₀ (γ.bends.map fun b => (b.1, b.2.2)) Q t) =
      intPairing N Q - t * (wallHeight W.normal m₀ : ℤ) := fun t => by
    rw [intPairing_brokenPath_of_forall_eq N m₀ _ Q t fun b hb => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
      exact hconst e he, wallHeight, dotProduct_comm]
  have hQ : intPairing N Q ≠ 0 := fun h => γ.endpoint_notMem (by
    simp only [ScatteringDiagram.support, hW, Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left,
      hsupp]
    exact h)
  have htime : ∀ a e : ℝ × ℚ × (ι → ℤ), e.2.2 ≠ a.2.2 ∧
      𝔇.IsMultiplierBend d (brokenPath m₀ (γ.bends.map fun b => (b.1, b.2.2)) Q e.1)
        a.2.1 a.2.2 e.2.1 e.2.2 →
      e.1 = intPairing N Q / wallHeight W.normal m₀ ∧ (wallHeight W.normal m₀ : ℝ) ≠ 0 := by
    rintro a e ⟨-, h⟩
    obtain ⟨hx, -⟩ := (isMultiplierBend_iff_of_singleWall hW hs _ _ _ _ _).1 h
    rw [hsupp] at hx
    have h0 : intPairing N Q - e.1 * (wallHeight W.normal m₀ : ℤ) = 0 := (hpath e.1).symm.trans hx
    have hne : (wallHeight W.normal m₀ : ℝ) ≠ 0 := fun h => hQ (by rw [h] at h0; linarith)
    exact ⟨by rw [eq_div_iff hne]; linarith, hne⟩
  cases hb : γ.bends with
  | nil => exact Or.inl rfl
  | cons b l =>
    right
    have hrule := γ.bend_rule
    rw [hb] at hrule
    obtain ⟨hfirst, hrest⟩ := List.isChain_cons_cons.1 hrule
    have ht := htime (0, 1, m₀) b (by rw [hb]; exact hfirst)
    have hl : l = [] := by
      cases l with
      | nil => rfl
      | cons e l' =>
        exfalso
        have hsec := htime b e (by rw [hb]; exact (List.isChain_cons_cons.1 hrest).1)
        have hinc := γ.times_increasing
        rw [hb, List.pairwise_cons] at hinc
        have := hinc.1 e List.mem_cons_self
        rw [ht.1, hsec.1] at this
        exact lt_irrefl _ this
    subst hl
    obtain ⟨-, j, hj, hm, hc, -⟩ :=
      (isMultiplierBend_iff_of_singleWall hW hs _ _ _ _ _).1 hfirst.2
    rw [one_mul] at hc
    exact ⟨j, hj, congrArg (fun z => [z]) (Prod.ext ht.1 (Prod.ext hc hm))⟩

/-- **The theta functions of a diagram of one hyperplane with the function `1 + X`**: on the
positive side, for an exponent of negative height, the coefficient at the `j`-th multiple of the
exponent of the wall is a binomial coefficient of `|⟨n₀', m₀⟩|`. -/
theorem multiplierTheta_singleWall (hW : 𝔇.walls = {W}) (hs : W.series = 1 + PowerSeries.X)
    (hsupp : W.support = wallHyperplane W.normal) (hsing : 𝔇.singularLocus = ∅)
    (hd : HasMultipliers B d) (hm : IsMultiplierExponent d m₀)
    (hneg : wallHeight W.normal m₀ < 0) (hQ : 0 < intPairing (wallNormal W.normal) Q) (j : ℕ) :
    𝔇.multiplierTheta d Q m₀ (m₀ + j • wallExponent B W.normal) =
      ((dualNormalPairing d W.normal m₀).natAbs.choose j : ℚ) := by
  have hm0 : m₀ ≠ 0 := fun h => by simp [h, wallHeight] at hneg
  set v := wallExponent B W.normal with hv
  have hv0 : v ≠ 0 := fun h => by
    have h0 : B *ᵥ (Nat.cast ∘ ⇑W.normal : ex → ℤ) = B *ᵥ 0 := by
      rw [mulVec_zero]
      exact h
    have hn : W.normal = 0 := Finsupp.ext fun i => by simpa using congrFun (W.injective h0) i
    have hprim := W.normal_primitive
    rw [hn, (Finset.gcd_eq_zero_iff (f := ⇑(0 : ex →₀ ℕ))).2 fun _ _ => rfl] at hprim
    exact zero_ne_one hprim
  have hinj : ∀ i i' : ℕ, m₀ + i • v = m₀ + i' • v → i = i' := fun i i' h => by
    obtain ⟨r, hr⟩ := Function.ne_iff.1 hv0
    have h' : i • v r = i' • v r := congrFun (add_left_cancel h) r
    rw [nsmul_eq_mul, nsmul_eq_mul] at h'
    exact_mod_cast mul_right_cancel₀ hr h'
  have hQs : Q ∉ 𝔇.support := by
    simp only [ScatteringDiagram.support, hW, Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left,
      hsupp]
    exact fun h => hQ.ne' h
  have hns : ∀ (l : List (ℝ × (ι → ℤ))), ∀ t ≤ (0 : ℝ),
      brokenPath m₀ l Q t ∉ 𝔇.singularLocus := fun l t _ => hsing ▸ Set.notMem_empty _
  rw [ScatteringDiagram.multiplierTheta, if_neg hm0]
  set C : ℚ := ((dualNormalPairing d W.normal m₀).natAbs.choose j : ℚ) with hC
  have hall : ∀ γ : MultiplierBrokenLine 𝔇 d m₀ Q, γ.finalExponent = m₀ + j • v →
      γ.finalCoeff = C ∧ ((j = 0 ∧ γ.bends = []) ∨ γ.bends =
        [(intPairing (wallNormal W.normal) Q / wallHeight W.normal m₀, C, m₀ + j • v)]) := by
    intro γ hγ
    rcases bends_of_singleWall hW hs hsupp γ with hb | ⟨i, -, hb⟩
    · have : j = 0 := hinj j 0 (by simpa [MultiplierBrokenLine.finalExponent, hb] using hγ.symm)
      subst this
      exact ⟨by simp [MultiplierBrokenLine.finalCoeff, hb, hC], Or.inl ⟨rfl, hb⟩⟩
    · obtain rfl : i = j :=
        hinj i j (by simpa [MultiplierBrokenLine.finalExponent, hb] using hγ)
      exact ⟨by simp [MultiplierBrokenLine.finalCoeff, hb, hC], Or.inr hb⟩
  by_cases hex : ∃ γ : MultiplierBrokenLine 𝔇 d m₀ Q, γ.finalExponent = m₀ + j • v
  · obtain ⟨γ₀, h₀⟩ := hex
    rw [finsum_eq_single _ γ₀ fun γ hγ => if_neg fun h => hγ ?_, if_pos h₀, (hall γ₀ h₀).1]
    refine MultiplierBrokenLine.eq_of_bends ?_
    rcases (hall γ h).2 with ⟨hj0, hb⟩ | hb <;> rcases (hall γ₀ h₀).2 with ⟨hj0', hb'⟩ | hb'
    · rw [hb, hb']
    · exfalso
      rcases bends_of_singleWall hW hs hsupp γ₀ with e | ⟨i, hi, e⟩
      · simp [hb'] at e
      · rw [hb', List.cons.injEq] at e
        have := hinj j i (congrArg (fun z => z.2.2) e.1)
        omega
    · exfalso
      rcases bends_of_singleWall hW hs hsupp γ with e | ⟨i, hi, e⟩
      · simp [hb] at e
      · rw [hb, List.cons.injEq] at e
        have := hinj j i (congrArg (fun z => z.2.2) e.1)
        omega
    · rw [hb, hb']
  · rw [finsum_eq_zero_of_forall_eq_zero fun γ => if_neg fun h => hex ⟨γ, h⟩]
    by_contra hC0
    apply hex
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨⟨[], hm0, hm, hd, hQs, List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil,
        List.isChain_singleton _, hns _⟩, by simp [MultiplierBrokenLine.finalExponent]⟩
    · have hh : (wallHeight W.normal m₀ : ℝ) < 0 := by exact_mod_cast hneg
      set t := intPairing (wallNormal W.normal) Q / wallHeight W.normal m₀
      have hne : m₀ + j • v ≠ m₀ := fun h => hj.ne' (hinj j 0 (by simpa using h))
      have hx : brokenPath m₀ [(t, m₀ + j • v)] Q t ∈ W.support := by
        rw [hsupp]
        show intPairing _ _ = 0
        rw [intPairing_brokenPath_of_forall_eq _ m₀ _ Q t fun b hb => ?_]
        · rw [show wallNormal W.normal ⬝ᵥ m₀ = wallHeight W.normal m₀ from dotProduct_comm _ _,
            div_mul_cancel₀ _ hh.ne, sub_self]
        · obtain rfl := List.mem_singleton.1 hb
          have := wallHeight_add_nsmul W.skew W.normal m₀ j
          rw [wallExponent_nsmul, wallHeight, wallHeight] at this
          rw [dotProduct_comm, this, dotProduct_comm]
      exact ⟨⟨[(t, C, m₀ + j • v)], hm0, hm, hd, hQs, List.pairwise_singleton _ _,
        by simpa using div_neg_of_pos_of_neg hQ hh, by
          rw [List.isChain_pair]
          exact ⟨hne, (isMultiplierBend_iff_of_singleWall hW hs _ _ _ _ _).2
            ⟨hx, j, hj, rfl, (one_mul _).symm, Ne.symm hC0⟩⟩, hns _⟩,
        by simp [MultiplierBrokenLine.finalExponent]⟩

end Cluster
