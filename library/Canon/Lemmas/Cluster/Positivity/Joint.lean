/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Positivity.TopNumber
import Canon.Lemmas.Cluster.Positivity.VanishingSlope
import Canon.Lemmas.Cluster.Scattering.BentPath
import Canon.Lemmas.Cluster.Scattering.SignConstant

/-!
# The exponents of a wall function at a joint

Let `F` be a consistent family at the parameter `1`, `y` generic on the hyperplane of `n` and
`z = y + T p*(n)`. Two paths with common end points bend close to `z` along `p*(n)`, one to each
side, and cross the hyperplanes through `z` in the order of their slopes on the negative side. So,
if all exponents below a degree are good on a lattice of exponents, those of `n` in this degree
increase by a good number across `z` towards the negative side.

## Main definitions

* `Cluster.IsGoodExponent`: a non-negative exponent that is integral on a lattice.
* `Cluster.crossingMaps`: the elementary maps of the crossings of a path.

## Main statements

* `Cluster.IsConsistentFamily.exists_isGoodExponent_add`.
-/

noncomputable section

namespace Cluster

open Matrix Finset
open Positivity (MonomialMap classicalForm classicalForm_normal classicalForm_expo eulerExponent
  eulerExponent_congr wallList coeff_eventProduct_eq_prodMap)

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries ℚ}

/-- An exponent in the degree of `n` that is non-negative and integral on `L`. -/
def IsGoodExponent (L : AddSubgroup (ι → ℤ)) (n : ex →₀ ℕ) (e : ℚ) : Prop :=
  0 ≤ e ∧ ∀ m ∈ L, ∃ a : ℤ, e * (wallHeight n m : ℚ) = a

/-- Zero is a good exponent. -/
theorem isGoodExponent_zero (L : AddSubgroup (ι → ℤ)) (n : ex →₀ ℕ) : IsGoodExponent L n 0 :=
  ⟨le_rfl, fun _ _ => ⟨0, by simp⟩⟩

/-- Good exponents add. -/
theorem IsGoodExponent.add {L : AddSubgroup (ι → ℤ)} {n : ex →₀ ℕ} {e e' : ℚ}
    (h : IsGoodExponent L n e) (h' : IsGoodExponent L n e') : IsGoodExponent L n (e + e') := by
  refine ⟨add_nonneg h.1 h'.1, fun m hm => ?_⟩
  obtain ⟨a, ha⟩ := h.2 m hm
  obtain ⟨a', ha'⟩ := h'.2 m hm
  exact ⟨a + a', by rw [add_mul, ha, ha']; push_cast; rfl⟩

omit [Fintype ι] in
/-- The elementary maps of the crossings of a path, each wall up to the length `N`. -/
def crossingMaps (F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries ℚ) (γ : ℝ → ι → ℝ)
    (M : ℝ → ex →₀ ℕ) (ts : List ℝ) (N : ℕ) : List ((ex →₀ ℕ) × ℚ) :=
  ts.flatMap fun t => wallList (M t) (F (M t) (γ t)) N

omit [Fintype ι] in
/-- A number closer to `a` than zero is has the sign of `a`. -/
theorem sign_eq_of_abs_sub_lt {a x : ℝ} (h : |x - a| < |a|) :
    SignType.sign x = SignType.sign a := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [abs_of_neg ha] at h1 h2
    rw [sign_neg ha, sign_neg (by linarith)]
  · exact absurd h (not_lt.2 (by simp))
  · rw [abs_of_pos ha] at h1 h2
    rw [sign_pos ha, sign_pos (by linarith)]

/-- Near a point there is one whose translates by given points lie on no rational hyperplane. -/
theorem exists_translate_near (z : ι → ℝ) (U : Finset (ι → ℝ)) (C : Finset (ι → ℤ)) {η : ℝ}
    (hη : 0 < η) : ∃ b : ι → ℝ, (∀ u ∈ U, IsGenericOn 0 (b + u)) ∧
      ∀ c ∈ C, |intPairing c b - intPairing c z| ≤ η := by
  obtain ⟨w, hw⟩ := exists_forall_dotProduct_ne_zero
    (Set.countable_range fun c : ι → ℤ => (Int.cast ∘ c : ι → ℝ))
  have hcw : ∀ c : ι → ℤ, c ≠ 0 → intPairing c w ≠ 0 := fun c hc =>
    hw _ ⟨c, rfl⟩ fun h => hc (funext fun i => by simpa using congrFun h i)
  have hbad : (⋃ u ∈ U, ⋃ c ∈ {c : ι → ℤ | c ≠ 0},
      {ζ : ℝ | (intPairing c z + intPairing c u) + ζ * intPairing c w = 0}).Countable :=
    U.countable_toSet.biUnion fun u _ =>
      (Set.to_countable _).biUnion fun c hc => countable_setOf_add_mul_eq_zero (hcw c hc)
  set K : ℝ := 1 + ∑ c ∈ C, |intPairing c w| with hK
  have hK0 : 0 < K := by
    have : 0 ≤ ∑ c ∈ C, |intPairing c w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  obtain ⟨ζ, hζ0, hζ, hζbad⟩ := exists_mem_Ioo_notMem (div_pos hη hK0) hbad
  refine ⟨z + ζ • w, fun u hu => isGenericOn_zero fun c hc h0 => hζbad ?_, fun c hc => ?_⟩
  · refine Set.mem_iUnion₂.2 ⟨u, hu, Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩⟩
    rw [intPairing_add_right, intPairing_add_right, intPairing_smul_right] at h0
    rw [Set.mem_ofPred_eq]
    linarith
  · rw [intPairing_add_right, intPairing_smul_right, add_sub_cancel_left, abs_mul,
      abs_of_pos hζ0]
    have hle : |intPairing c w| ≤ K := by
      have := Finset.single_le_sum (f := fun c => |intPairing c w|) (fun _ _ => abs_nonneg _) hc
      linarith
    calc ζ * |intPairing c w| ≤ ζ * K := mul_le_mul_of_nonneg_left hle hζ0.le
      _ ≤ η := ((lt_div_iff₀ hK0).1 hζ).le

/-- A zero, at the parameter `σ`, of a value bent by `a` at a covector of degree `d`, close to the
value `z`: this value vanishes, `σ` is small and the value decreases. -/
theorem bent_zero {σ ρ d a z x r δ N η c : ℝ} (hσ : |σ| ≤ 1) (hd : 1 ≤ d) (hdN : d ≤ N)
    (hr : r < ρ) (hρ : ρ < 2 * r) (hx : |x - z| ≤ η) (ha : |a| ≤ c) (hη : 4 * η ≤ r)
    (hc : 4 * c ≤ r) (hδ : r * (4 * (N + 1)) = δ) (hoff : z ≠ 0 → δ ≤ |z|)
    (h : x + σ * ρ * d + (1 - σ ^ 2) * a = 0) :
    z = 0 ∧ |σ| ≤ 1 / 2 ∧ -2 * ρ * d + 4 * σ * a < 0 := by
  have hc0 : 0 ≤ c := (abs_nonneg a).trans ha
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hx
  have hr0 : 0 < r := by linarith
  have hρd : 0 < ρ * d := by nlinarith
  have hσ2 : |1 - σ ^ 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_abs σ, abs_nonneg σ]
  have hlast : |(1 - σ ^ 2) * a| ≤ c := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hσ2).trans ha
  have hmid : |σ * ρ * d| ≤ 2 * r * N := by
    rw [mul_assoc, abs_mul, abs_of_pos hρd]
    exact (mul_le_of_le_one_left hρd.le hσ).trans
      (mul_le_mul hρ.le hdN (by linarith) (by linarith))
  obtain ⟨hl1, hl2⟩ := abs_le.1 hlast
  obtain ⟨hm1, hm2⟩ := abs_le.1 hmid
  obtain ⟨hb1, hb2⟩ := abs_le.1 hx
  have hNr : 0 ≤ r * N := mul_nonneg hr0.le (by linarith)
  have hz : z = 0 := by
    by_contra hne
    exact lt_irrefl _ ((abs_lt.2 ⟨by linarith, by linarith⟩ : |z| < δ).trans_le (hoff hne))
  subst hz
  have hle : |σ * ρ * d| ≤ η + c := abs_le.2 ⟨by linarith, by linarith⟩
  rw [mul_assoc, abs_mul, abs_of_pos hρd] at hle
  have hrd : r ≤ ρ * d := by nlinarith
  have hhalf : |σ| ≤ 1 / 2 := by nlinarith [abs_nonneg σ]
  refine ⟨rfl, hhalf, ?_⟩
  have : |σ * a| ≤ c := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans ha
  linarith [(abs_le.1 this).2, mul_assoc (-2) ρ d]

/-- The bent values of two covectors that vanish at `σ` and, later, at `τ`. -/
theorem bent_zero_compare {σ τ ρ d d' a a' x x' r c : ℝ} (hστ : τ < σ) (hσ : |σ| ≤ 1 / 2)
    (hτ : |τ| ≤ 1 / 2) (hd : 1 ≤ d) (hd' : 0 < d') (hr : r < ρ) (hc : c < r) (ha : |a| ≤ c)
    (h : x + σ * ρ * d + (1 - σ ^ 2) * a = 0) (h' : x' + τ * ρ * d' + (1 - τ ^ 2) * a' = 0) :
    x * d' - x' * d + (1 - τ ^ 2) * (a * d' - a' * d) < 0 := by
  have hc0 : 0 ≤ c := (abs_nonneg a).trans ha
  have hsum : |σ + τ| ≤ 1 := (abs_add_le σ τ).trans (by linarith)
  have hprod : |(σ + τ) * a| ≤ c := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hsum).trans ha
  have hfac : 0 < ρ * d - (σ + τ) * a := by
    have := (abs_le.1 hprod).2
    nlinarith
  have hpos := mul_pos (mul_pos (sub_pos.2 hστ) hd') hfac
  have hkey : x * d' - x' * d + (1 - τ ^ 2) * (a * d' - a' * d) =
      -((σ - τ) * d' * (ρ * d - (σ + τ) * a)) := by
    linear_combination d' * h - d * h'
  linarith

/-- A value bent by `a` has the sign of `z + a` at a small parameter. -/
theorem sign_bent {σ ρ d a z x r δ N η c ε : ℝ} (hσ : |σ| ≤ 1 / 2) (hσρ : |σ * ρ| ≤ η)
    (hd0 : 0 ≤ d) (hdN : d ≤ N) (hN : 0 ≤ N) (hx : |x - z| ≤ η) (ha : |a| ≤ c) (hr : 0 < r)
    (hη : η * (4 * (N + 1)) ≤ ε) (hεr : ε ≤ r) (hc : 4 * c ≤ r) (hδ : r * (4 * (N + 1)) = δ)
    (hε : 0 < ε) (hoff : z ≠ 0 → δ ≤ |z|) (hon : z = 0 → ε ≤ |a|) :
    SignType.sign (x + σ * ρ * d + (1 - σ ^ 2) * a) = SignType.sign (z + a) := by
  have hσ0 := abs_nonneg σ
  have hσsq : 3 / 4 ≤ 1 - σ ^ 2 := by nlinarith [sq_abs σ]
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hx
  have hc0 : 0 ≤ c := (abs_nonneg a).trans ha
  have hmid : |σ * ρ * d| ≤ η * N := by
    rw [abs_mul, abs_of_nonneg hd0]
    exact mul_le_mul hσρ hdN hd0 hη0
  obtain ⟨hm1, hm2⟩ := abs_le.1 hmid
  obtain ⟨hb1, hb2⟩ := abs_le.1 hx
  by_cases hz : z = 0
  · subst hz
    have hpos : (0 : ℝ) < 1 - σ ^ 2 := by linarith
    rw [zero_add, show SignType.sign a = SignType.sign ((1 - σ ^ 2) * a) by
      rw [sign_mul, sign_pos hpos, one_mul]]
    refine sign_eq_of_abs_sub_lt ?_
    rw [abs_mul (1 - σ ^ 2), abs_of_pos hpos]
    have : 3 / 4 * ε ≤ (1 - σ ^ 2) * |a| := mul_le_mul hσsq (hon rfl) hε.le hpos.le
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · have hlast : |(1 - σ ^ 2) * a| ≤ c := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - σ ^ 2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [sq_nonneg σ])).trans ha
    obtain ⟨hl1, hl2⟩ := abs_le.1 hlast
    obtain ⟨ha1, ha2⟩ := abs_le.1 ha
    have hNr : 0 ≤ r * N := mul_nonneg hr.le hN
    exact (sign_eq_of_abs_sub_lt (a := z)
      ((abs_lt.2 ⟨by linarith, by linarith⟩).trans_le (hoff hz))).trans
      (sign_eq_of_abs_sub_lt (a := z)
        ((abs_lt.2 ⟨by linarith, by linarith⟩).trans_le (hoff hz))).symm

/-- Values bent by small multiples of `w` and `w'` have the sign of `w' - w` if this is an
integer. -/
theorem bent_gap {τ ε η N d d' x x' w w' : ℝ} (hτ : |τ| ≤ 1 / 2) (hε : 0 < ε)
    (hη : η * (4 * (N + 1)) ≤ ε) (hx : |x| ≤ η) (hx' : |x'| ≤ η) (hd : 0 ≤ d) (hdN : d ≤ N)
    (hd' : 0 ≤ d') (hdN' : d' ≤ N) (hw : 1 ≤ w' - w) :
    0 < x * d' - x' * d + (1 - τ ^ 2) * ((-ε) * (w - w')) := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hx
  have h1 : |x * d'| ≤ η * N := by
    rw [abs_mul, abs_of_nonneg hd']
    exact mul_le_mul hx hdN' hd' hη0
  have h2 : |x' * d| ≤ η * N := by
    rw [abs_mul, abs_of_nonneg hd]
    exact mul_le_mul hx' hdN hd hη0
  have hsq : 3 / 4 ≤ 1 - τ ^ 2 := by nlinarith [sq_abs τ, abs_nonneg τ]
  have h3 : 3 / 4 * ε ≤ (1 - τ ^ 2) * (ε * (w' - w)) :=
    mul_le_mul hsq (le_mul_of_one_le_right hε.le hw) hε.le (by linarith)
  linarith [(abs_le.1 h1).1, (abs_le.1 h2).2]

variable [DecidableEq ι]

/-- The maps of the downward crossings of two generic paths with the same end points agree below
a degree within the order of the crossings. -/
theorem IsConsistentFamily.agree_crossingMaps (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B (1 : ℚˣ) F) {γ γ' : ℝ → ι → ℝ} (hγ : IsGenericPath γ)
    (hγ' : IsGenericPath γ') (h0 : γ 0 = γ' 0) (h1 : γ 1 = γ' 1) {N : ℕ} {ts ts' : List ℝ}
    {M M' : ℝ → ex →₀ ℕ} (h : IsCrossingTimes γ N ts M) (h' : IsCrossingTimes γ' N ts' M')
    (hd : ∀ t ∈ ts, intPairing (wallNormal (M t)) (deriv γ t) < 0)
    (hd' : ∀ t ∈ ts', intPairing (wallNormal (M' t)) (deriv γ' t) < 0)
    {v₀ : ex →₀ ℕ} (hv₀ : v₀.degree ≤ N) :
    MonomialMap.Agree (Set.Iic v₀) ((classicalForm hB).prodMap (crossingMaps F γ M ts N))
      ((classicalForm hB).prodMap (crossingMaps F γ' M' ts' N)) := by
  classical
  intro m ν hν
  set S := classicalForm hB
  have hνN : ν.degree ≤ N := (Finsupp.degree_mono hν).trans hv₀
  have key : ∀ (δ : ℝ → ι → ℝ) (us : List ℝ) (K : ℝ → ex →₀ ℕ), IsCrossingTimes δ N us K →
      (∀ t ∈ us, intPairing (wallNormal (K t)) (deriv δ t) < 0) →
      ∃ us', IsCrossingTimes δ ν.degree us' K ∧
        MvPowerSeries.coeff ν (eventProduct B (1 : ℚˣ) (us'.map (crossingEvent F δ K)) m) =
          MvPowerSeries.coeff ν ((S.prodMap (crossingMaps F δ K us N)).toFun m) := by
    intro δ us K hus hdown
    refine ⟨us.filter fun t => decide ((K t).degree ≤ ν.degree),
      ⟨hus.1.filter _, fun t ht => ?_, fun t ht μ hμ0 hμ hz => ?_⟩, ?_⟩
    · obtain ⟨ht, hdeg⟩ := List.mem_filter.1 ht
      obtain ⟨hI, hp, -, hzero⟩ := hus.2.1 t ht
      exact ⟨hI, hp, of_decide_eq_true hdeg, hzero⟩
    · obtain ⟨ht', c, hc⟩ := hus.2.2 t ht μ hμ0 (hμ.trans hνN) hz
      refine ⟨List.mem_filter.2 ⟨ht', decide_eq_true ?_⟩, c, hc⟩
      refine le_trans ?_ hμ
      rw [hc]
      exact degree_le_degree_nsmul _ (Nat.pos_of_ne_zero fun e => hμ0 (by rw [hc, e, zero_smul]))
    · rw [coeff_eventProduct_eq_prodMap hB (N := N) ?_ ?_ m hνN, List.flatMap_map]
      · rw [S.agree_prodMap_filter (isLowerSet_Iic ν) _ m ν Set.self_mem_Iic,
          S.agree_prodMap_filter (isLowerSet_Iic ν) (crossingMaps F δ K us N) m ν Set.self_mem_Iic]
        refine congrArg (fun l => MvPowerSeries.coeff ν ((S.prodMap l).toFun m)) ?_
        simp only [crossingMaps, crossingEvent]
        clear hus hdown
        induction us with
        | nil => rfl
        | cons t us ihus =>
          by_cases hK : (K t).degree ≤ ν.degree
          · rw [List.filter_cons_of_pos (by simpa using hK), List.flatMap_cons, List.filter_append,
              ihus, List.flatMap_cons, List.filter_append]
          · rw [List.filter_cons_of_neg (by simpa using hK), ihus,
              List.flatMap_cons, List.filter_append,
              (List.filter_eq_nil_iff (l := wallList (K t) (F (K t) (δ t)) N)).2 fun e he hle =>
                hK ?_, List.nil_append]
            obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
            exact (degree_le_degree_nsmul _ (Nat.succ_pos i)).trans
              (Finsupp.degree_mono (by simpa using hle))
      all_goals
        intro e he
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
        have ht' := (List.mem_filter.1 ht).1
      · exact ⟨ne_zero_of_gcd_eq_one (hus.2.1 t ht').2.1, hF.1 _ _⟩
      · exact sign_neg (hdown t ht')
  obtain ⟨us, hus, he⟩ := key γ ts M h hd
  obtain ⟨us', hus', he'⟩ := key γ' ts' M' h' hd'
  rw [← he, ← he']
  exact hF.2 γ γ' hγ hγ' h0 h1 ν us us' M M' hus hus' m

/-- The maps of crossings that pass each hyperplane once split off the one of the degree
`(k + 1) • n`, and those below it are good if the exponents below it are. -/
theorem exists_rest_crossingMaps (hB : ∀ i j : ex, B i j = -B j i) {L : AddSubgroup (ι → ℤ)}
    {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ} (hy : IsGenericOn (wallNormal n) y)
    (T : ℝ) {k : ℕ}
    (ih : ∀ (n' : ex →₀ ℕ) (y' : ι → ℝ) (i : ℕ), Finset.univ.gcd n' = 1 →
      IsGenericOn (wallNormal n') y' → (i + 1) * n'.degree < (k + 1) * n.degree →
        IsGoodExponent L n' (eulerExponent (F n' y') i))
    {γ : ℝ → ι → ℝ} (hγ : IsGenericPath γ) {ts : List ℝ} {Ms : ℝ → ex →₀ ℕ}
    (hts : IsCrossingTimes γ ((k + 1) * n.degree) ts Ms)
    (hz : ∀ t ∈ ts, intPairing (wallNormal (Ms t)) (y + T • exponentPoint B n) = 0)
    (hne : ∀ a ∈ ts, ∀ c ∈ ts, a < c → Ms a ≠ Ms c) {t₀ : ℝ} (ht₀ : t₀ ∈ ts) (hMt₀ : Ms t₀ = n) :
    ∃ rest : List ((ex →₀ ℕ) × ℚ),
      MonomialMap.Agree (Set.Iic ((k + 1) • n))
        ((classicalForm hB).prodMap (crossingMaps F γ Ms ts ((k + 1) * n.degree)))
        ((classicalForm hB).elem ((k + 1) • n, eulerExponent (F n (γ t₀)) k / (k + 1)) *
          (classicalForm hB).prodMap rest) ∧
      (∀ e ∈ rest, e.1 ≠ (k + 1) • n ∧ (vanishingSlope hB hn hy T).Good L e) ∧
      rest.Sublist (crossingMaps F γ Ms ts ((k + 1) * n.degree)) := by
  classical
  set S := classicalForm hB
  set v₀ := (k + 1) • n with hv₀
  set N := (k + 1) * n.degree
  have hn0 := ne_zero_of_gcd_eq_one hn
  have hv₀0 : v₀ ≠ 0 := smul_ne_zero (Nat.succ_ne_zero k) hn0
  have hv₀deg : v₀.degree = N := by rw [hv₀, map_nsmul, smul_eq_mul]
  set E := crossingMaps F γ Ms ts N with hE
  have hnodup : (E.map Prod.fst).Nodup := by
    simp only [hE, crossingMaps, List.map_flatMap, wallList, List.map_map]
    refine List.nodup_flatMap.2 ⟨fun t ht => List.nodup_range.map ?_,
      hts.1.imp_of_mem fun {a c} ha hc hac => ?_⟩
    · exact fun i i' hii => Nat.succ_injective (nsmul_injective_of_ne_zero
        (ne_zero_of_gcd_eq_one (hts.2.1 t ht).2.1) hii)
    · intro v hva hvc
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hva
      obtain ⟨i', -, hii⟩ := List.mem_map.1 hvc
      simp only [Function.comp_apply] at hii
      have hh := congrArg (wallNormal (ι := ι) (ex := ex)) hii
      rw [wallNormal_nsmul, wallNormal_nsmul] at hh
      exact hne a ha c hc hac (eq_of_zsmul_wallNormal (hts.2.1 a ha).2.1
        (hts.2.1 c hc).2.1 (Int.natCast_ne_zero.2 (Nat.succ_ne_zero i')) hh).symm
  have hmem : (v₀, eulerExponent (F n (γ t₀)) k / (k + 1)) ∈ E := by
    refine List.mem_flatMap.2 ⟨t₀, ht₀, List.mem_map.2 ⟨k, List.mem_range.2 ?_, by rw [hMt₀]⟩⟩
    exact lt_of_lt_of_le (Nat.lt_succ_self k)
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun e =>
        hn0 ((Finsupp.degree_eq_zero_iff n).1 e)))
  refine ⟨(E.filter fun e => e.1 ≠ v₀).filter fun e => e.1 ∈ Set.Iic v₀, ?_, fun e he => ?_,
    List.filter_sublist.trans List.filter_sublist⟩
  · refine (S.agree_prodMap_gather hv₀0 E).trans ?_
    rw [Positivity.sum_filter_eq_of_nodup_fst hnodup hmem]
    refine (MonomialMap.Agree.refl _).mul (isLowerSet_Iic v₀) ?_
    convert S.agree_prodMap_filter (isLowerSet_Iic v₀) (E.filter fun e => e.1 ≠ v₀) using 5
  simp only [List.mem_filter, decide_eq_true_eq, Set.mem_Iic] at he
  obtain ⟨⟨he, hne'⟩, hle⟩ := he
  obtain ⟨t, ht, he⟩ := List.mem_flatMap.1 he
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  obtain ⟨hI, hvp, hvN, hv0⟩ := hts.2.1 t ht
  have hlt : (i + 1) * (Ms t).degree < N := by
    obtain ⟨c, hc⟩ := exists_add_of_le hle
    have hc0 : c ≠ 0 := fun e => hne' (by rw [hc, e, add_zero])
    rw [← hv₀deg, hc, map_add, map_nsmul, smul_eq_mul]
    exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero fun e =>
      hc0 ((Finsupp.degree_eq_zero_iff c).1 e))
  obtain ⟨hpos, hint⟩ := ih (Ms t) (γ t) i hvp (hγ.2.2.2.2 t ⟨hI.1.le, hI.2.le⟩ _
    (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hvp)) hv0).1 hlt
  refine ⟨hne', (vanishingSlope hB hn hy T).carrier.nsmul_mem (hz t ht) _,
    smul_ne_zero (Nat.succ_ne_zero i) (ne_zero_of_gcd_eq_one hvp),
    div_nonneg hpos (by positivity), fun m hm => ?_⟩
  obtain ⟨a, ha⟩ := hint m hm
  refine ⟨a, ?_⟩
  rw [map_nsmul, AddMonoidHom.smul_apply, classicalForm_normal, nsmul_eq_mul, ← ha]
  push_cast
  field_simp

omit [DecidableEq ι] in
/-- Crossings in the order of decreasing slope of their normals give a sorted list. -/
theorem sorted_crossingMaps (hB : ∀ i j : ex, B i j = -B j i) {n : ex →₀ ℕ}
    (hn : Finset.univ.gcd n = 1) {y : ι → ℝ} (hy : IsGenericOn (wallNormal n) y) (T : ℝ)
    (γ : ℝ → ι → ℝ) {ts : List ℝ} (hts : ts.Pairwise (· < ·)) {Ms : ℝ → ex →₀ ℕ} (N : ℕ)
    (h : ∀ a ∈ ts, ∀ c ∈ ts, a < c → degreePairing B n (Ms c) * (Ms a).degree ≤
      degreePairing B n (Ms a) * (Ms c).degree) :
    (vanishingSlope hB hn hy T).Sorted (crossingMaps F γ Ms ts N) := by
  set Z := vanishingSlope hB hn hy T
  have hpair : ∀ a ∈ ts, ∀ c ∈ ts, a ≤ c → ∀ i i' : ℕ,
      Z.LE ((i + 1) • Ms a) ((i' + 1) • Ms c) := by
    intro a ha c hc hac i i'
    have hle : degreePairing B n (Ms c) * (Ms a).degree ≤
        degreePairing B n (Ms a) * (Ms c).degree := by
      rcases hac.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact h a ha c hc hlt
    have hq : (degreePairing B n (Ms c) : ℚ) * (Ms a).degree ≤
        (degreePairing B n (Ms a) : ℚ) * (Ms c).degree := by exact_mod_cast hle
    show _ * ((((i' + 1) • Ms c).degree : ℕ) : ℚ) ≤ _ * ((((i + 1) • Ms a).degree : ℕ) : ℚ)
    have hheight : ∀ u, Z.height u = -(degreePairing B n u : ℚ) := fun u => rfl
    rw [map_nsmul Z.height, map_nsmul Z.height, hheight, hheight]
    simp only [map_nsmul, smul_eq_mul, nsmul_eq_mul]
    push_cast
    have : (0 : ℚ) ≤ (i + 1) * (i' + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hq this]
  refine List.pairwise_flatMap.2 ⟨fun t ht => ?_, hts.imp_of_mem fun {a c} ha hc hac => ?_⟩
  · exact List.pairwise_map.2 (List.pairwise_of_forall fun i i' => hpair t ht t ht le_rfl i i')
  · intro e he e' he'
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    obtain ⟨i', -, rfl⟩ := List.mem_map.1 he'
    exact hpair a ha c hc hac.le i i'

/-- Across a special point of a hyperplane the exponent in the degree `k + 1` increases by a good
number towards the negative side of `p*(n)`. -/
theorem IsConsistentFamily.exists_isGoodExponent_add (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B (1 : ℚˣ) F) {L : AddSubgroup (ι → ℤ)}
    (hL : ∀ v, wallExponent B v ∈ L) {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ}
    (hy : IsGenericOn (wallNormal n) y) (T : ℝ) (k : ℕ)
    (ih : ∀ (n' : ex →₀ ℕ) (y' : ι → ℝ) (i : ℕ), Finset.univ.gcd n' = 1 →
      IsGenericOn (wallNormal n') y' → (i + 1) * n'.degree < (k + 1) * n.degree →
        IsGoodExponent L n' (eulerExponent (F n' y') i)) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      IsGenericOn (wallNormal n) (y + (T + ε) • exponentPoint B n) →
      IsGenericOn (wallNormal n) (y + (T - ε) • exponentPoint B n) →
        ∃ s, IsGoodExponent L n s ∧
          eulerExponent (F n (y + (T - ε) • exponentPoint B n)) k =
            eulerExponent (F n (y + (T + ε) • exponentPoint B n)) k + s := by
  classical
  set p := exponentPoint B n with hp
  set z := y + T • p with hz
  set N := (k + 1) * n.degree with hN
  have hn0 := ne_zero_of_gcd_eq_one hn
  have hdeg1 : ∀ v : ex →₀ ℕ, v ≠ 0 → (1 : ℝ) ≤ v.degree := fun v hv =>
    Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun e => hv ((Finsupp.degree_eq_zero_iff v).1 e))
  have hnN : n.degree ≤ N := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  have hN1 : (1 : ℝ) ≤ N := (hdeg1 n hn0).trans (Nat.cast_le.2 hnN)
  set D := (finite_degree_le (ex := ex) N).toFinset
  have hD : ∀ v : ex →₀ ℕ, v.degree ≤ N → v ∈ D := fun v hv => by simpa [D] using hv
  set M : ℝ := ∑ v ∈ D, |(degreePairing B n v : ℝ)| with hMdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : ∀ v : ex →₀ ℕ, v.degree ≤ N → |(degreePairing B n v : ℝ)| ≤ M := fun v hv =>
    Finset.single_le_sum (f := fun v => |(degreePairing B n v : ℝ)|)
      (fun _ _ => abs_nonneg _) (hD v hv)
  obtain ⟨δ, hδ, hoff⟩ : ∃ δ > 0, ∀ v : ex →₀ ℕ, v.degree ≤ N →
      intPairing (wallNormal v) z ≠ 0 → δ ≤ |intPairing (wallNormal v) z| := by
    set V := insert (1 : ℝ) ((D.filter fun v => intPairing (wallNormal v) z ≠ 0).image
      fun v => |intPairing (wallNormal v) z|)
    refine ⟨V.min' (Finset.insert_nonempty _ _), ?_, fun v hv hne => V.min'_le _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨hD v hv, hne⟩)))⟩
    rw [gt_iff_lt, Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact one_pos
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      exact abs_pos.2 (Finset.mem_filter.1 hv).2
  set r₀ := δ / (4 * ((N : ℝ) + 1))
  have hr : 0 < r₀ := by positivity
  have hrN : r₀ * (4 * ((N : ℝ) + 1)) = δ := div_mul_cancel₀ _ (by positivity)
  refine ⟨r₀ / (4 * (M + 1)), by positivity, fun ε hε hεle hplus hminus => ?_⟩
  have hεr : ε * (4 * (M + 1)) ≤ r₀ := (le_div_iff₀ (by positivity)).1 hεle
  have hεM0 : 0 ≤ ε * M := mul_nonneg hε.le hM0
  set η := ε / (4 * ((N : ℝ) + 1) ^ 2)
  have hη : 0 < η := by positivity
  have hηN : η * (4 * ((N : ℝ) + 1) ^ 2) = ε := div_mul_cancel₀ _ (by positivity)
  have hηN' : η * (4 * ((N : ℝ) + 1)) ≤ ε := by
    nlinarith [mul_nonneg hη.le (mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1))]
  have hηε : 4 * η ≤ ε := by
    nlinarith [mul_nonneg hη.le (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  -- the two paths
  obtain ⟨b, hbU, hbz⟩ := exists_translate_near z {0, ε • p, (-ε) • p} (D.image wallNormal) hη
  have hb : IsGenericOn 0 b := by simpa using hbU 0 (by simp)
  have hnear : ∀ v : ex →₀ ℕ, v.degree ≤ N →
      |intPairing (wallNormal v) b - intPairing (wallNormal v) z| ≤ η := fun v hv =>
    hbz _ (Finset.mem_image_of_mem _ (hD v hv))
  set e₁ : ι → ℤ := fun _ => 1
  set pz : ι → ℤ := wallExponent B n
  have hnp : wallNormal n ⬝ᵥ pz = 0 := by
    rw [wallNormal_dotProduct]
    exact degreePairing_self hB n
  have hne₁ : wallNormal n ⬝ᵥ e₁ ≠ 0 := by
    rw [wallNormal_dotProduct, wallHeight_one]
    exact Int.natCast_ne_zero.2 fun h => hn0 ((Finsupp.degree_eq_zero_iff n).1 h)
  obtain ⟨ρ, hρl, hρr, hρ⟩ := exists_mem_Ioo_notMem (show r₀ < 2 * r₀ by linarith)
    ((countable_setOf_not_isGenericPath_bent (e := e₁) (p := pz) hb (hbU (ε • p) (by simp))
      hε.ne' hnp hne₁).union
      (countable_setOf_not_isGenericPath_bent (e := e₁) (p := pz) hb (hbU ((-ε) • p) (by simp))
        (neg_ne_zero.2 hε.ne') hnp hne₁))
  have hρ0 : 0 < ρ := hr.trans hρl
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hρ
  let γ : ℝ → ℝ → ι → ℝ := fun s => bentPath b e₁ pz s ρ
  have hgen : ∀ s : ℝ, |s| = ε → IsGenericPath (γ s) := fun s hs => by
    rcases abs_choice s with h | h
    · rw [show s = ε by linarith]
      exact hρ.1 hρ0.ne'
    · rw [show s = -ε by linarith]
      exact hρ.2 hρ0.ne'
  have hval : ∀ (v : ex →₀ ℕ) (s t : ℝ), intPairing (wallNormal v) (γ s t) =
      intPairing (wallNormal v) b + (1 - 2 * t) * ρ * v.degree +
        (1 - (1 - 2 * t) ^ 2) * s * (degreePairing B n v : ℝ) := by
    intro v s t
    simp only [γ, intPairing_bentPath, e₁, wallNormal_dotProduct, wallHeight_one, pz]
    rfl
  have hder : ∀ (v : ex →₀ ℕ) (s t : ℝ), intPairing (wallNormal v) (deriv (γ s) t) =
      -2 * ρ * v.degree + 4 * (1 - 2 * t) * s * (degreePairing B n v : ℝ) := by
    intro v s t
    simp only [γ, intPairing_deriv_bentPath, e₁, wallNormal_dotProduct, wallHeight_one, pz]
    rfl
  -- the crossings
  have hsD : ∀ s : ℝ, |s| = ε → ∀ v : ex →₀ ℕ, v.degree ≤ N →
      |s * (degreePairing B n v : ℝ)| ≤ ε * M := fun s hs v hv => by
    rw [abs_mul, hs]
    exact mul_le_mul_of_nonneg_left (hM v hv) hε.le
  have hcross : ∀ s : ℝ, |s| = ε → ∀ ts (Ms : ℝ → ex →₀ ℕ), IsCrossingTimes (γ s) N ts Ms →
      ∀ t ∈ ts, intPairing (wallNormal (Ms t)) z = 0 ∧ |1 - 2 * t| ≤ 1 / 2 ∧
        intPairing (wallNormal (Ms t)) (deriv (γ s) t) < 0 := by
    intro s hs ts Ms hts t ht
    obtain ⟨⟨ht0, ht1⟩, hp', hdN, h0⟩ := hts.2.1 t ht
    rw [hval, mul_assoc (1 - (1 - 2 * t) ^ 2)] at h0
    rw [hder, mul_assoc _ s]
    exact bent_zero (σ := 1 - 2 * t) (abs_le.2 ⟨by linarith, by linarith⟩)
      (hdeg1 _ (ne_zero_of_gcd_eq_one hp')) (Nat.cast_le.2 hdN) hρl hρr (hnear _ hdN)
      (hsD s hs _ hdN) (by linarith) (by linarith) hrN (hoff _ hdN) h0
  -- the crossing times are determined by the slopes
  have hgap : ∀ s : ℝ, |s| = ε → ∀ ts (Ms : ℝ → ex →₀ ℕ), IsCrossingTimes (γ s) N ts Ms →
      ∀ a ∈ ts, ∀ c ∈ ts, a < c → ∀ u, u = Ms a → ∀ w, w = Ms c →
        0 < intPairing (wallNormal u) b * w.degree - intPairing (wallNormal w) b * u.degree +
            (1 - (1 - 2 * c) ^ 2) * s * ((degreePairing B n u : ℝ) * w.degree -
              (degreePairing B n w : ℝ) * u.degree) → False := by
    intro s hs ts Ms hts a ha c hc hac u hu w hw hpos
    obtain ⟨-, hpa, hda, h0a⟩ := hts.2.1 a ha
    obtain ⟨-, hpc, -, h0c⟩ := hts.2.1 c hc
    subst hu hw
    rw [hval, mul_assoc (1 - (1 - 2 * a) ^ 2)] at h0a
    rw [hval, mul_assoc (1 - (1 - 2 * c) ^ 2)] at h0c
    have := bent_zero_compare (σ := 1 - 2 * a) (τ := 1 - 2 * c) (c := ε * M) (by linarith)
      (hcross s hs ts Ms hts a ha).2.1 (hcross s hs ts Ms hts c hc).2.1
      (hdeg1 _ (ne_zero_of_gcd_eq_one hpa))
      (lt_of_lt_of_le one_pos (hdeg1 _ (ne_zero_of_gcd_eq_one hpc))) hρl (by linarith)
      (hsD s hs _ hda) h0a h0c
    linarith
  have hne : ∀ s : ℝ, |s| = ε → ∀ ts (Ms : ℝ → ex →₀ ℕ), IsCrossingTimes (γ s) N ts Ms →
      ∀ a ∈ ts, ∀ c ∈ ts, a < c → Ms a ≠ Ms c := by
    intro s hs ts Ms hts a ha c hc hac he
    obtain ⟨-, hpa, hda, h0a⟩ := hts.2.1 a ha
    obtain ⟨-, -, -, h0c⟩ := hts.2.1 c hc
    rw [← he, hval, mul_assoc (1 - (1 - 2 * c) ^ 2)] at h0c
    rw [hval, mul_assoc (1 - (1 - 2 * a) ^ 2)] at h0a
    have h1 := hdeg1 _ (ne_zero_of_gcd_eq_one hpa)
    have := bent_zero_compare (σ := 1 - 2 * a) (τ := 1 - 2 * c) (c := ε * M) (by linarith)
      (hcross s hs ts Ms hts a ha).2.1 (hcross s hs ts Ms hts c hc).2.1 h1 (by linarith) hρl
      (by linarith) (hsD s hs _ hda) h0a h0c
    simp at this
  -- the crossing with the hyperplane of `n`
  have hcentre : ∀ s : ℝ, |s| = ε → IsGenericOn (wallNormal n) (y + (T + s) • p) →
      ∀ ts (Ms : ℝ → ex →₀ ℕ), IsCrossingTimes (γ s) N ts Ms → ∃ t ∈ ts, Ms t = n ∧
        eulerExponent (F n (γ s t)) k = eulerExponent (F n (y + (T + s) • p)) k := by
    intro s hs hys ts Ms hts
    have hnd := hdeg1 n hn0
    have hnz : intPairing (wallNormal n) z = 0 := by
      rw [hz, intPairing_add_smul_exponentPoint, hy.1, degreePairing_self hB, Int.cast_zero,
        mul_zero, add_zero]
    have hnb : |intPairing (wallNormal n) b| ≤ η := by
      simpa [hnz] using hnear n hnN
    set σ := -intPairing (wallNormal n) b / (ρ * n.degree) with hσdef
    have hρn : 0 < ρ * (n.degree : ℝ) := mul_pos hρ0 (by linarith)
    have hσn : σ * (ρ * n.degree) = -intPairing (wallNormal n) b := div_mul_cancel₀ _ hρn.ne'
    have hσρ : |σ * ρ| ≤ η := by
      have : |σ * (ρ * n.degree)| ≤ η := by rw [hσn, abs_neg]; exact hnb
      rw [← mul_assoc, abs_mul, abs_of_pos (show (0 : ℝ) < n.degree by linarith)] at this
      nlinarith [abs_nonneg (σ * ρ)]
    have hσhalf : |σ| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hρ0] at hσρ
      nlinarith [abs_nonneg σ]
    obtain ⟨hσ1, hσ2⟩ := abs_le.1 hσhalf
    set t := (1 - σ) / 2 with htdef
    have hσt : 1 - 2 * t = σ := by rw [htdef]; ring
    have hzero : intPairing (wallNormal n) (γ s t) = 0 := by
      rw [hval, hσt, degreePairing_self hB, Int.cast_zero, mul_zero, add_zero]
      linarith
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by rw [htdef]; linarith, by rw [htdef]; linarith⟩
    obtain ⟨htm, c, hc⟩ := hts.2.2 t htI n hn0 hnN hzero
    have hMn : Ms t = n :=
      (eq_of_zsmul_wallNormal (n := Ms t) (n' := n) (hts.2.1 t htm).2.1 hn (a := 1)
        (b := (c : ℤ)) one_ne_zero (by rw [one_smul, hc, wallNormal_nsmul])).symm
    have hgx : IsGenericOn (wallNormal n) (γ s t) :=
      ((hgen s hs).2.2.2.2 t htI _ (wallNormal_ne_zero hn0) hzero).1
    have hσsq : 3 / 4 ≤ 1 - σ ^ 2 := by nlinarith
    have hsigns : ∀ v : ex →₀ ℕ, v.degree ≤ N →
        SignType.sign (intPairing (wallNormal v) (γ s t)) =
          SignType.sign (intPairing (wallNormal v) (y + (T + s) • p)) := by
      intro v hv
      have htarget : intPairing (wallNormal v) (y + (T + s) • p) =
          intPairing (wallNormal v) z + s * (degreePairing B n v : ℝ) := by
        rw [hz, intPairing_add_smul_exponentPoint, intPairing_add_smul_exponentPoint]
        ring
      by_cases h00 : intPairing (wallNormal v) z = 0 ∧ degreePairing B n v = 0
      · rw [h00.1, h00.2, Int.cast_zero, mul_zero, add_zero] at htarget
        obtain ⟨c, rfl⟩ := hys.exists_eq_nsmul hn htarget
        rw [htarget, wallNormal_nsmul, intPairing_zsmul_left, hzero, mul_zero]
      rw [htarget, hval, hσt, mul_assoc (1 - σ ^ 2)]
      refine sign_bent hσhalf hσρ (Nat.cast_nonneg _) (Nat.cast_le.2 hv) (Nat.cast_nonneg _)
        (hnear v hv) (hsD s hs v hv) hr hηN' (by linarith) (by linarith) hrN hε (hoff v hv)
        fun hvz => ?_
      rw [abs_mul, hs]
      refine le_mul_of_one_le_right hε.le ?_
      exact_mod_cast Int.one_le_abs fun hD0 => h00 ⟨hvz, hD0⟩
    refine ⟨t, htm, hMn, (eulerExponent_congr (J := k + 1) fun j hj => ?_).2 k
      (Nat.lt_succ_self k)⟩
    exact hF.coeff_eq_of_sign_eq hn hgx hys hsigns (Nat.mul_le_mul_right _ hj)
  -- the elementary maps of the two sides
  set S := classicalForm hB
  set Z := vanishingSlope hB hn hy T
  set v₀ := (k + 1) • n with hv₀
  have hv₀0 : v₀ ≠ 0 := smul_ne_zero (Nat.succ_ne_zero k) hn0
  have hv₀deg : v₀.degree = N := by rw [hv₀, map_nsmul, smul_eq_mul]
  have hside : ∀ s : ℝ, |s| = ε → IsGenericOn (wallNormal n) (y + (T + s) • p) →
      ∀ ts (Ms : ℝ → ex →₀ ℕ), IsCrossingTimes (γ s) N ts Ms →
      ∃ rest : List ((ex →₀ ℕ) × ℚ),
        MonomialMap.Agree (Set.Iic v₀) (S.prodMap (crossingMaps F (γ s) Ms ts N))
          (S.elem (v₀, eulerExponent (F n (y + (T + s) • p)) k / (k + 1)) * S.prodMap rest) ∧
        (∀ e ∈ rest, e.1 ≠ v₀ ∧ Z.Good L e) ∧ rest.Sublist (crossingMaps F (γ s) Ms ts N) := by
    intro s hs hys ts Ms hts
    obtain ⟨t₀, ht₀, hMt₀, htop⟩ := hcentre s hs hys ts Ms hts
    rw [← htop]
    exact exists_rest_crossingMaps hB hn hy T ih (hgen s hs) hts
      (fun t ht => (hcross s hs ts Ms hts t ht).1) (hne s hs ts Ms hts) ht₀ hMt₀
  -- comparison
  have hε' : |(-ε : ℝ)| = ε := by rw [abs_neg, abs_of_pos hε]
  obtain ⟨ts, Ms, hts⟩ := (hgen ε (abs_of_pos hε)).exists_isCrossingTimes (ex := ex) N
  obtain ⟨ts', Ms', hts'⟩ := (hgen (-ε) hε').exists_isCrossingTimes (ex := ex) N
  rw [sub_eq_add_neg] at hminus
  obtain ⟨lp, hlp, hlpG, -⟩ := hside ε (abs_of_pos hε) hplus ts Ms hts
  obtain ⟨lm, hlm, hlmG, hsub⟩ := hside (-ε) hε' hminus ts' Ms' hts'
  have hagree := hF.agree_crossingMaps hB (hgen ε (abs_of_pos hε)) (hgen (-ε) hε')
    (by simp [γ, bentPath, quadraticPath]) (by simp [γ, bentPath, quadraticPath]; norm_num)
    hts hts' (fun t ht => (hcross ε (abs_of_pos hε) ts Ms hts t ht).2.2)
    (fun t ht => (hcross (-ε) hε' ts' Ms' hts' t ht).2.2) hv₀deg.le
  have hsorted : Z.Sorted (crossingMaps F (γ (-ε)) Ms' ts' N) := by
    refine sorted_crossingMaps hB hn hy T _ hts'.1 N fun a ha c hc hlt => ?_
    by_contra hcon
    obtain ⟨hza, -, -⟩ := hcross (-ε) hε' ts' Ms' hts' a ha
    obtain ⟨hzc, hsc, -⟩ := hcross (-ε) hε' ts' Ms' hts' c hc
    obtain ⟨-, -, hda, -⟩ := hts'.2.1 a ha
    obtain ⟨-, -, hdc, -⟩ := hts'.2.1 c hc
    have h1 : (1 : ℝ) ≤ (degreePairing B n (Ms' c) : ℝ) * (Ms' a).degree -
        (degreePairing B n (Ms' a) : ℝ) * (Ms' c).degree := by
      exact_mod_cast (by omega : (1 : ℤ) ≤ degreePairing B n (Ms' c) * (Ms' a).degree -
        degreePairing B n (Ms' a) * (Ms' c).degree)
    refine hgap (-ε) hε' ts' Ms' hts' a ha c hc hlt _ rfl _ rfl ?_
    rw [mul_assoc (1 - (1 - 2 * c) ^ 2)]
    exact bent_gap hsc hε hηN' (by simpa [hza] using hnear _ hda)
      (by simpa [hzc] using hnear _ hdc) (Nat.cast_nonneg _) (Nat.cast_le.2 hda)
      (Nat.cast_nonneg _) (Nat.cast_le.2 hdc) h1
  obtain ⟨s, hs, hs0, hsI⟩ := Z.exists_add_of_agree_top (L := L) hL (fun v hv => by
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hv
      refine ⟨Pi.single (i : ι) 1, ?_⟩
      rw [classicalForm_normal, wallHeight, single_dotProduct, one_mul, wallNormal_coe]
      simpa using hi)
    hv₀0 (fun e he => (hlpG e he).2)
    (fun e he => ⟨(hlmG e he).2.1, (hlmG e he).2.2.1, (hlmG e he).1⟩) (hsorted.sublist hsub)
    ((hlp.symm.trans hagree).trans hlm)
  refine ⟨s * (k + 1), ⟨mul_nonneg hs0 (by positivity), fun m hm => ?_⟩, ?_⟩
  · obtain ⟨a, ha⟩ := hsI m hm
    refine ⟨a, ?_⟩
    rw [← ha, hv₀, map_nsmul, AddMonoidHom.smul_apply, classicalForm_normal, nsmul_eq_mul]
    push_cast
    ring
  · rw [← sub_eq_add_neg] at hs
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    field_simp at hs
    linarith

end Cluster
