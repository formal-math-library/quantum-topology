/-
Piecewise affine interpolation between two families of markers on a line.
-/
import Canon.Lemmas.DefectTQFT.Gray.FibreInverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Moving markers piecewise linearly

Two weakly increasing families of piecewise affine markers on a line, over a parameter space,
whose gaps are comparable by constants, are carried one to the other by a piecewise affine map
that is strictly increasing and onto in every fibre: in each gap it is the maximum of a flat line
through the left end and a steep one through the right end. Unlike the affine interpolation this
has no division by a gap, so it stays piecewise affine where markers meet.

## Main definitions and results

* `DefectTQFT.markerMap`, `DefectTQFT.MarkerPair`.
* `DefectTQFT.markerMap_marker`, `DefectTQFT.strictMono_markerMap`,
  `DefectTQFT.surjective_markerMap`, `DefectTQFT.isPiecewiseAffine_markerMap`.
-/

open Set

namespace DefectTQFT

variable {E : Type*}

/-- The map up to the `k`th marker. -/
noncomputable def markerPart (p q : ℕ → E → ℝ) (ε M : ℝ) : ℕ → ℝ × E → ℝ
  | 0, z => z.1 - p 0 z.2 + q 0 z.2
  | k + 1, z => if z.1 ≤ p k z.2 then markerPart p q ε M k z
      else max (q k z.2 + ε * (z.1 - p k z.2)) (q (k + 1) z.2 - M * (p (k + 1) z.2 - z.1))

/-- The map carrying the first `N + 1` markers of `p` to those of `q`, a translation outside. -/
noncomputable def markerMap (N : ℕ) (p q : ℕ → E → ℝ) (ε M : ℝ) (z : ℝ × E) : ℝ :=
  if z.1 ≤ p N z.2 then markerPart p q ε M N z else z.1 - p N z.2 + q N z.2

/-- The gaps of `q` lie between fixed positive multiples of those of `p`. -/
structure MarkerPair (N : ℕ) (p q : ℕ → E → ℝ) (ε M : ℝ) : Prop where
  eps_pos : 0 < ε
  bound_pos : 0 < M
  le : ∀ k < N, ∀ e, p k e ≤ p (k + 1) e
  lower : ∀ k < N, ∀ e, ε * (p (k + 1) e - p k e) ≤ q (k + 1) e - q k e
  upper : ∀ k < N, ∀ e, q (k + 1) e - q k e ≤ M * (p (k + 1) e - p k e)

variable {N : ℕ} {p q : ℕ → E → ℝ} {ε M : ℝ}

/-- Two strictly increasing functions joined where they agree. -/
theorem strictMono_ite {F G : ℝ → ℝ} {c : ℝ} (hF : StrictMono F) (hG : StrictMono G)
    (h : F c = G c) : StrictMono fun x => if x ≤ c then F x else G x := by
  intro x y hxy
  by_cases hx : x ≤ c <;> by_cases hy : y ≤ c
  · simp only [hx, hy, if_true]; exact hF hxy
  · simp only [hx, hy, if_true, if_false]
    exact (hF.monotone hx).trans_lt (h ▸ hG (not_le.1 hy))
  · exact absurd (hxy.le.trans hy) hx
  · simp only [hx, hy, if_false]; exact hG hxy

/-- The earlier markers lie to the left of the later ones. -/
theorem MarkerPair.le_of_le (h : MarkerPair N p q ε M) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N)
    (e : E) : p i e ≤ p j e := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.le j (by omega) e)

/-- In a gap the new value starts at the left marker. -/
theorem gap_left (h : MarkerPair N p q ε M) {k : ℕ} (hk : k < N) (e : E) :
    max (q k e + ε * (p k e - p k e)) (q (k + 1) e - M * (p (k + 1) e - p k e)) = q k e := by
  rw [sub_self, mul_zero, add_zero, max_eq_left]
  linarith [h.upper k hk e]

/-- The markers up to the `k`th go to their images. -/
theorem markerPart_marker (h : MarkerPair N p q ε M) :
    ∀ {k : ℕ}, k ≤ N → ∀ {i : ℕ}, i ≤ k → ∀ e, markerPart p q ε M k (p i e, e) = q i e
  | 0, _, i, hi, e => by
    obtain rfl : i = 0 := by omega
    simp [markerPart]
  | k + 1, hk, i, hi, e => by
    rw [markerPart]
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · rw [if_pos (h.le_of_le (by omega) (by omega) e)]
      exact markerPart_marker h (by omega) (by omega) e
    · by_cases hle : p (k + 1) e ≤ p k e
      · have he : p (k + 1) e = p k e := le_antisymm hle (h.le k (by omega) e)
        rw [if_pos hle, he, markerPart_marker h (by omega) le_rfl e]
        have h1 := h.lower k (by omega) e
        have h2 := h.upper k (by omega) e
        rw [he, sub_self, mul_zero] at h1 h2
        linarith
      · rw [if_neg hle]
        show max (q k e + ε * (p (k + 1) e - p k e))
          (q (k + 1) e - M * (p (k + 1) e - p (k + 1) e)) = q (k + 1) e
        rw [sub_self, mul_zero, sub_zero, max_eq_right]
        linarith [h.lower k (by omega) e]

/-- The markers go to their images. -/
theorem markerMap_marker (h : MarkerPair N p q ε M) {i : ℕ} (hi : i ≤ N) (e : E) :
    markerMap N p q ε M (p i e, e) = q i e := by
  rw [markerMap, if_pos (h.le_of_le hi le_rfl e)]
  exact markerPart_marker h le_rfl hi e

/-- Each partial map is increasing. -/
theorem strictMono_markerPart (h : MarkerPair N p q ε M) :
    ∀ {k : ℕ}, k ≤ N → ∀ e, StrictMono fun x => markerPart p q ε M k (x, e)
  | 0, _, e => fun x y hxy => by simp only [markerPart]; linarith
  | k + 1, hk, e => by
    simp only [markerPart]
    refine strictMono_ite (strictMono_markerPart h (by omega) e) (fun x y hxy => ?_) ?_
    · exact max_lt_max (by nlinarith [h.eps_pos]) (by nlinarith [h.bound_pos])
    · rw [markerPart_marker h (by omega) le_rfl e, gap_left h (by omega) e]

/-- The map is increasing in every fibre. -/
theorem strictMono_markerMap (h : MarkerPair N p q ε M) (e : E) :
    StrictMono fun x => markerMap N p q ε M (x, e) := by
  simp only [markerMap]
  refine strictMono_ite (strictMono_markerPart h le_rfl e)
    (fun x y hxy => by linarith) ?_
  rw [markerPart_marker h le_rfl le_rfl e]
  ring

/-- Before the first marker the map is a translation. -/
theorem markerPart_of_le (h : MarkerPair N p q ε M) :
    ∀ {k : ℕ}, k ≤ N → ∀ {x : ℝ} {e : E}, x ≤ p 0 e →
      markerPart p q ε M k (x, e) = x - p 0 e + q 0 e
  | 0, _, x, e, _ => rfl
  | k + 1, hk, x, e, hx => by
    rw [markerPart, if_pos (hx.trans (h.le_of_le (Nat.zero_le k) (by omega) e))]
    exact markerPart_of_le h (by omega) hx

/-- Before the first marker the map is a translation. -/
theorem markerMap_of_le (h : MarkerPair N p q ε M) {x : ℝ} {e : E} (hx : x ≤ p 0 e) :
    markerMap N p q ε M (x, e) = x - p 0 e + q 0 e := by
  rw [markerMap, if_pos (hx.trans (h.le_of_le (Nat.zero_le N) le_rfl e))]
  exact markerPart_of_le h le_rfl hx

/-- After the last marker the map is a translation. -/
theorem markerMap_of_ge (h : MarkerPair N p q ε M) {x : ℝ} {e : E} (hx : p N e ≤ x) :
    markerMap N p q ε M (x, e) = x - p N e + q N e := by
  rcases hx.eq_or_lt with hx | hx
  · rw [← hx, markerMap_marker h le_rfl e]; ring
  · rw [markerMap, if_neg (not_le.2 hx)]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map is piecewise affine. -/
theorem isPiecewiseAffine_markerMap (h : MarkerPair N p q ε M)
    (hp : ∀ k ≤ N, IsPiecewiseAffine (p k)) (hq : ∀ k ≤ N, IsPiecewiseAffine (q k)) :
    IsPiecewiseAffine (markerMap N p q ε M) := by
  have hP : ∀ k ≤ N, IsPiecewiseAffine fun z : ℝ × E => p k z.2 :=
    fun k hk => (hp k hk).comp IsPiecewiseAffine.snd
  have hQ : ∀ k ≤ N, IsPiecewiseAffine fun z : ℝ × E => q k z.2 :=
    fun k hk => (hq k hk).comp IsPiecewiseAffine.snd
  have key : ∀ k ≤ N, IsPiecewiseAffine (markerPart p q ε M k) := by
    intro k hk
    induction k with
    | zero => exact (IsPiecewiseAffine.fst.sub (hP 0 hk)).add (hQ 0 hk)
    | succ k ih =>
      refine IsPiecewiseAffine.if_le (ih (by omega))
        (((hQ k (by omega)).add ((IsPiecewiseAffine.fst.sub (hP k (by omega))).const_mul ε)).max
          ((hQ (k + 1) hk).sub (((hP (k + 1) hk).sub IsPiecewiseAffine.fst).const_mul M)))
        continuous_fst (hP k (by omega)).continuous ?_
      rintro ⟨x, e⟩ (rfl : x = p k e)
      rw [markerPart_marker h (by omega) le_rfl e, gap_left h (by omega) e]
  refine IsPiecewiseAffine.if_le (key N le_rfl)
    ((IsPiecewiseAffine.fst.sub (hP N le_rfl)).add (hQ N le_rfl)) continuous_fst
    (hP N le_rfl).continuous ?_
  rintro ⟨x, e⟩ (rfl : x = p N e)
  rw [markerPart_marker h le_rfl le_rfl e]
  ring

omit [NormedSpace ℝ E] in
/-- The map is onto in every fibre, if it is continuous. -/
theorem surjective_markerMap (h : MarkerPair N p q ε M) (hc : Continuous (markerMap N p q ε M))
    (e : E) : Function.Surjective fun x => markerMap N p q ε M (x, e) := by
  intro y
  set a := min (p 0 e) (y - q 0 e + p 0 e)
  set b := max (p N e) (y - q N e + p N e)
  have hc' : Continuous fun x => markerMap N p q ε M (x, e) :=
    hc.comp (continuous_id.prodMk continuous_const)
  have ha : markerMap N p q ε M (a, e) ≤ y := by
    rw [markerMap_of_le h (min_le_left _ _)]
    linarith [min_le_right (p 0 e) (y - q 0 e + p 0 e)]
  have hb : y ≤ markerMap N p q ε M (b, e) := by
    rw [markerMap_of_ge h (le_max_left _ _)]
    linarith [le_max_right (p N e) (y - q N e + p N e)]
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hc'.continuousOn (Icc_subset_uIcc ⟨ha, hb⟩)
  exact ⟨x, hx⟩

end DefectTQFT
