/-
Braids that carry the half twist of one pair of punctures to that of another carry its curve.
-/
import Canon.Lemmas.Braid.DiscMotion.TripleTwist
import Canon.Lemmas.Braid.HalfTwistCentraliser
import Canon.Lemmas.Braid.PairCircle

/-!
# Curves and half twists

The curves that two homeomorphisms of the punctured disc make of the small circles around two pairs
of neighbouring punctures are isotopic exactly when the half twists of the two pairs, conjugated by
the braids of the homeomorphisms, are equal.

## Main results

* `Braid.carries_iff`: a braid carries the circle of one pair to that of another exactly when it
  carries the half twist.
* `Braid.exists_isotopy_image_pairCircle_iff`: the criterion for isotopic curves.
-/

noncomputable section

open Metric

namespace Braid

open BraidGroup (σ)

/-! ### Whirls with any profile -/

/-- The whirl of the plane about `c`, which rotates the circle of radius `r` by `π q(r)`. -/
def whirl (c : ℂ) (q : ℝ → ℝ) (z : ℂ) : ℂ :=
  c + (z - c) * Complex.exp ((Real.pi * q ‖z - c‖ : ℝ) * Complex.I)

variable {c : ℂ} {q : ℝ → ℝ}

/-- Whirls keep the distance to the centre. -/
theorem norm_whirl_sub (z : ℂ) : ‖whirl c q z - c‖ = ‖z - c‖ := by
  rw [whirl, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Where the profile vanishes nothing moves. -/
theorem whirl_of_eq_zero {z : ℂ} (h : q ‖z - c‖ = 0) : whirl c q z = z := by
  simp [whirl, h]

/-- Where the profile is `1` the whirl is the reflection in the centre. -/
theorem whirl_of_eq_one {z : ℂ} (h : q ‖z - c‖ = 1) : whirl c q z = 2 * c - z := by
  rw [whirl, h, mul_one, Complex.exp_pi_mul_I]
  ring

/-- Where the profile is `-1` the whirl is the reflection in the centre. -/
theorem whirl_of_eq_neg_one {z : ℂ} (h : q ‖z - c‖ = -1) : whirl c q z = 2 * c - z := by
  rw [whirl, h, mul_neg_one, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num
  ring

/-- The whirl with the opposite profile is the inverse. -/
theorem whirl_neg_whirl (z : ℂ) : whirl c (-q) (whirl c q z) = z := by
  rw [whirl, norm_whirl_sub, whirl, add_sub_cancel_left, mul_assoc, ← Complex.exp_add, Pi.neg_apply]
  simp

/-- A continuous family of profiles gives a continuous family of whirls. -/
theorem continuous_whirl {A : Type*} [TopologicalSpace A] {Q : A × ℝ → ℝ} (hQ : Continuous Q) :
    Continuous fun p : A × ℂ => whirl c (fun r => Q (p.1, r)) p.2 := by
  unfold whirl
  fun_prop

/-- A whirl about the middle one of three neighbouring punctures keeps the punctures, when it
exchanges the other two and ends before the next punctures. -/
theorem whirl_mem_punctures {n i : ℕ} (hi : i + 2 < n) {q : ℝ → ℝ}
    (h1 : q (2 / ((n : ℝ) + 1)) = 1 ∨ q (2 / ((n : ℝ) + 1)) = -1)
    (h0 : ∀ r, 4 / ((n : ℝ) + 1) ≤ r → q r = 0) {z : ℂ} (hz : z ∈ punctures (standardPunctures n)) :
    whirl (standardCoord n (i + 1)) q z ∈ punctures (standardPunctures n) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [mem_punctures_standardPunctures] at hz ⊢
  obtain ⟨l, rfl⟩ := hz
  have hd : ‖(standardCoord n l : ℂ) - (standardCoord n (i + 1) : ℂ)‖ =
      |2 * ((l : ℝ) - (i + 1))| / ((n : ℝ) + 1) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, standardCoord, standardCoord,
      ← sub_div, abs_div, abs_of_pos hn]
    congr 2
    push_cast
    ring
  have key : ∀ k : Fin n, (l : ℕ) + k = 2 * (i + 1) → ‖(standardCoord n l : ℂ) -
      (standardCoord n (i + 1) : ℂ)‖ = 2 / ((n : ℝ) + 1) →
      (standardCoord n k : ℂ) = whirl (standardCoord n (i + 1)) q (standardCoord n l) :=
    fun k hk e => by
      have e1 : whirl (standardCoord n (i + 1)) q (standardCoord n l) =
          2 * (standardCoord n (i + 1) : ℂ) - standardCoord n l := by
        rcases h1 with h | h
        · exact whirl_of_eq_one (by rw [e, h])
        · exact whirl_of_eq_neg_one (by rw [e, h])
      have hk' : (l : ℂ) + k = 2 * (i + 1) := by exact_mod_cast hk
      have hn' : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast hn.ne'
      rw [e1, ← sub_eq_zero]
      simp only [standardCoord]
      push_cast
      field_simp
      linear_combination 2 * hk'
  rcases Nat.lt_trichotomy l (i + 1) with h | h | h
  · rcases Nat.lt_or_ge l i with h' | h'
    · refine ⟨l, (whirl_of_eq_zero (h0 _ ?_)).symm⟩
      rw [hd]
      gcongr
      have : (l : ℝ) + 1 ≤ i := by exact_mod_cast h'
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hl : (l : ℕ) = i := by omega
      refine ⟨⟨i + 2, hi⟩, key _ (by simp only; omega) ?_⟩
      rw [hd, hl]
      norm_num
  · refine ⟨l, ?_⟩
    rw [← h, whirl, sub_self, zero_mul, add_zero]
  · rcases Nat.lt_or_ge (i + 2) l with h' | h'
    · refine ⟨l, (whirl_of_eq_zero (h0 _ ?_)).symm⟩
      rw [hd]
      gcongr
      have : (i : ℝ) + 2 + 1 ≤ l := by exact_mod_cast h'
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hl : (l : ℕ) = i + 2 := by omega
      refine ⟨⟨i, by omega⟩, key _ (by simp only; omega) ?_⟩
      rw [hd, hl]
      push_cast
      norm_num

/-- Whirls that end before the boundary keep the disc. -/
theorem norm_whirl_le {ρ : ℝ} (hc : ‖c‖ + ρ ≤ 1) (h0 : ∀ r, ρ ≤ r → q r = 0) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : ‖whirl c q z‖ ≤ 1 := by
  rcases le_total ρ ‖z - c‖ with h | h
  · rwa [whirl_of_eq_zero (h0 _ h)]
  · have h1 := norm_sub_norm_le (whirl c q z) c
    rw [norm_whirl_sub] at h1
    linarith

/-- The whirl about the middle one of three neighbouring punctures, when it exchanges the other two
and ends before the next punctures. -/
def tripleTurn {n i : ℕ} (hi : i + 2 < n) (q : C(ℝ, ℝ)) (h1 : q (2 / ((n : ℝ) + 1)) = 1)
    (h0 : ∀ r, 4 / ((n : ℝ) + 1) ≤ r → q r = 0) : discHomeoGroup (standardPunctures n) :=
  have h0' : ∀ r, 4 / ((n : ℝ) + 1) ≤ r → (-⇑q) r = 0 := fun r hr => by
    rw [Pi.neg_apply, h0 r hr, neg_zero]
  have hb := norm_standardCoord_succ_add_le hi
  ⟨{ toFun := fun z => ⟨whirl (standardCoord n (i + 1)) q z, mem_closedBall_zero_iff.2
        (norm_whirl_le hb h0 (mem_closedBall_zero_iff.1 z.2))⟩
     invFun := fun z => ⟨whirl (standardCoord n (i + 1)) (-q) z, mem_closedBall_zero_iff.2
        (norm_whirl_le hb h0' (mem_closedBall_zero_iff.1 z.2))⟩
     left_inv := fun z => Subtype.ext (whirl_neg_whirl _)
     right_inv := fun z => Subtype.ext <| by
       have := whirl_neg_whirl (c := standardCoord n (i + 1)) (q := -q) (z : ℂ)
       rwa [neg_neg] at this
     continuous_toFun := ((continuous_whirl (A := Unit) (q.continuous.comp continuous_snd)).comp
       (f := fun z : closedBall (0 : ℂ) 1 => ((), (z : ℂ))) (by fun_prop)).subtype_mk _
     continuous_invFun := ((continuous_whirl (A := Unit) (q.continuous.neg.comp
       continuous_snd)).comp (f := fun z : closedBall (0 : ℂ) 1 => ((), (z : ℂ)))
         (by fun_prop)).subtype_mk _ },
    fun z hz => Subtype.ext <| whirl_of_eq_zero <| h0 _ <| by
      have h2 := norm_sub_norm_le (z : ℂ) (standardCoord n (i + 1))
      linarith,
    fun z => ⟨fun h => by
      have h3 := whirl_mem_punctures hi (q := -q) (Or.inr (by rw [Pi.neg_apply, h1])) h0' h
      exact (whirl_neg_whirl (z : ℂ)) ▸ h3, whirl_mem_punctures hi (Or.inl h1) h0⟩⟩

/-- The class of the whirl does not depend on the profile. -/
theorem mk_tripleTurn_eq {n i : ℕ} (hi : i + 2 < n) {q q' : C(ℝ, ℝ)}
    (h1 : q (2 / ((n : ℝ) + 1)) = 1) (h0 : ∀ r, 4 / ((n : ℝ) + 1) ≤ r → q r = 0)
    (h1' : q' (2 / ((n : ℝ) + 1)) = 1) (h0' : ∀ r, 4 / ((n : ℝ) + 1) ≤ r → q' r = 0) :
    (QuotientGroup.mk (tripleTurn hi q h1 h0) : DiscBraidGroup (standardPunctures n)) =
      QuotientGroup.mk (tripleTurn hi q' h1' h0') := by
  let Q : ℝ → C(ℝ, ℝ) := fun t => (1 - t) • q + t • q'
  have hQ1 : ∀ t, Q t (2 / ((n : ℝ) + 1)) = 1 := fun t => by simp [Q, h1, h1']
  have hQ0 : ∀ t r, 4 / ((n : ℝ) + 1) ≤ r → Q t r = 0 := fun t r hr => by
    simp [Q, h0 r hr, h0' r hr]
  have hc : Continuous fun p : ℝ × ℝ => Q p.1 p.2 := by
    change Continuous fun p : ℝ × ℝ => (1 - p.1) * q p.2 + p.1 * q' p.2
    fun_prop
  refine Homeomorph.mk_eq_mk_iff_isotopicThrough.2 <| Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => (tripleTurn hi (Q p.1) (hQ1 p.1) (hQ0 p.1)).1 p.2,
      ((continuous_whirl (c := standardCoord n (i + 1)) hc).comp
        (f := fun p : unitInterval × closedBall (0 : ℂ) 1 => ((p.1 : ℝ), (p.2 : ℂ)))
          (by fun_prop)).subtype_mk _⟩, fun z => ?_, fun z => ?_,
      fun t => ⟨_, (tripleTurn hi (Q t) (hQ1 t) (hQ0 t)).2, fun _ => rfl⟩⟩
  · refine Subtype.ext ?_
    change whirl _ (Q ((0 : unitInterval) : ℝ)) (z : ℂ) = whirl _ q z
    simp [Q]
  · refine Subtype.ext ?_
    change whirl _ (Q ((1 : unitInterval) : ℝ)) (z : ℂ) = whirl _ q' z
    simp [Q]

/-- The profile that is `1` up to the radius `3 / (n + 1)`. -/
def wideProfile (n : ℕ) : C(ℝ, ℝ) :=
  ⟨fun r => max 0 (min 1 (4 - (n + 1) * r)), by fun_prop⟩

/-- The profile is `1` on a disc that contains the circles of both pairs. -/
theorem wideProfile_of_le {n : ℕ} {r : ℝ} (hr : r ≤ 3 / ((n : ℝ) + 1)) : wideProfile n r = 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hn] at hr
  change max 0 (min 1 (4 - ((n : ℝ) + 1) * r)) = 1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The profile vanishes from the next punctures on. -/
theorem wideProfile_of_ge {n : ℕ} (r : ℝ) (hr : 4 / ((n : ℝ) + 1) ≤ r) : wideProfile n r = 0 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hn] at hr
  change max 0 (min 1 (4 - ((n : ℝ) + 1) * r)) = 0
  rw [max_eq_left ((min_le_right _ _).trans (by linarith))]

variable {n : ℕ} (f : BraidGroup n →* DiscBraidGroup (standardPunctures n))

/-- Some homeomorphism with the braid `b` carries the circle of the pair `i` to that of `j`. -/
def Carries (b : BraidGroup n) (i j : Fin (n - 1)) : Prop :=
  ∃ g : discHomeoGroup (standardPunctures n), f b = QuotientGroup.mk g ∧
    g.1 '' pairCircle n i = pairCircle n j

variable {f} {b b' : BraidGroup n} {i j k : Fin (n - 1)}

/-- Composites. -/
theorem Carries.mul (h' : Carries f b' j k) (h : Carries f b i j) : Carries f (b' * b) i k := by
  obtain ⟨g, hg, e⟩ := h
  obtain ⟨g', hg', e'⟩ := h'
  refine ⟨g' * g, by rw [map_mul, hg, hg']; rfl, ?_⟩
  rw [← e', ← e, ← Set.image_comp]
  rfl

/-- Inverses. -/
theorem Carries.inv (h : Carries f b i j) : Carries f b⁻¹ j i := by
  obtain ⟨g, hg, e⟩ := h
  refine ⟨g⁻¹, by rw [map_inv, hg]; rfl, ?_⟩
  change g.1.symm '' pairCircle n j = pairCircle n i
  rw [← e, ← Set.image_comp, Homeomorph.symm_comp_self, Set.image_id]

/-- The identity. -/
theorem Carries.one : Carries f 1 i i :=
  ⟨1, by rw [map_one]; rfl, Set.image_id _⟩

/-- If a homeomorphism maps one circle into another and its inverse does the converse, it carries
the first to the second. -/
theorem image_pairCircle_eq {g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}
    (h : ∀ z, g z ∈ pairCircle n j ↔ z ∈ pairCircle n i) :
    g '' pairCircle n i = pairCircle n j := by
  ext w
  refine ⟨?_, fun hw => ⟨g.symm w, (h _).1 (by rwa [g.apply_symm_apply]), g.apply_symm_apply w⟩⟩
  rintro ⟨z, hz, rfl⟩
  exact (h z).2 hz

variable (hσ : ∀ i, f (σ i) = QuotientGroup.mk (halfTwist n i))

include hσ

/-- A half twist keeps its circle. -/
theorem carries_σ_self (i : Fin (n - 1)) : Carries f (σ i) i i := by
  refine ⟨halfTwist n i, hσ i, image_pairCircle_eq fun z => ?_⟩
  change ‖DiscTwist.rotate _ _ _ (z : ℂ) - _‖ = _ ↔ ‖(z : ℂ) - _‖ = _
  rw [DiscTwist.norm_rotate_sub]

/-- A half twist keeps the circles of distant pairs. -/
theorem carries_σ_far (h : (j : ℕ) + 2 ≤ i ∨ (i : ℕ) + 2 ≤ j) : Carries f (σ j) i i := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨halfTwist n j, hσ j, ?_⟩
  have key : ∀ z ∈ pairCircle n i, (halfTwist n j).1 z = z := fun z hz => Subtype.ext <| by
    change DiscTwist.rotate (standardMid n j) (2 / ((n : ℝ) + 1)) Real.pi z = z
    refine DiscTwist.rotate_of_le (by positivity) _ ?_
    have h1 : ‖(standardMid n i : ℂ) - standardMid n j‖ = |2 * ((i : ℝ) - j)| / ((n : ℝ) + 1) := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, standardMid, standardMid,
        ← sub_div, abs_div, abs_of_pos hn]
      congr 2
      ring
    have h2 : 4 / ((n : ℝ) + 1) ≤ ‖(standardMid n i : ℂ) - standardMid n j‖ := by
      rw [h1]
      gcongr
      rcases h with h | h
      · have : (j : ℝ) + 2 ≤ i := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have : (i : ℝ) + 2 ≤ j := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]
        linarith
    have h3 : ‖(z : ℂ) - standardMid n i‖ = 2 / ((n : ℝ) + 1) := hz
    have h4 : ‖(standardMid n i : ℂ) - standardMid n j‖ ≤
        ‖(z : ℂ) - standardMid n i‖ + ‖(z : ℂ) - standardMid n j‖ := by
      have := norm_sub_le ((z : ℂ) - standardMid n j) (z - standardMid n i)
      rw [sub_sub_sub_cancel_left] at this
      linarith
    have h5 : 4 / ((n : ℝ) + 1) = 2 / ((n : ℝ) + 1) + 2 / ((n : ℝ) + 1) := by ring
    linarith
  rw [Set.image_congr key, Set.image_id']

/-- The half turn of three neighbouring punctures exchanges the circles of the two pairs. -/
theorem carries_tripleTurn (hij : (i : ℕ) + 1 = j) :
    Carries f (σ i * σ j * σ i) i j ∧ Carries f (σ i * σ j * σ i) j i := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hi : (i : ℕ) + 2 < n := by have := j.isLt; omega
  have h23 : 2 / ((n : ℝ) + 1) ≤ 3 / ((n : ℝ) + 1) := by gcongr; norm_num
  let T := tripleTurn hi (wideProfile n) (wideProfile_of_le h23) wideProfile_of_ge
  have hT : f (σ i * σ j * σ i) = QuotientGroup.mk T := by
    rw [map_mul, map_mul, hσ, hσ]
    refine (mk_halfTwist_mul_mul_eq_mk_tripleHalfTwist n i j hij hi).trans ?_
    have h4 : (0 : ℝ) < 4 / ((n : ℝ) + 1) := by positivity
    have e := mk_tripleTurn_eq hi
      (q := ⟨DiscTwist.profile (4 / ((n : ℝ) + 1)), by unfold DiscTwist.profile; fun_prop⟩)
      (DiscTwist.profile_of_le_half h4 (by ring_nf; rfl))
      (fun r hr => DiscTwist.profile_of_le h4 hr) (wideProfile_of_le h23) wideProfile_of_ge
    rw [← e]
    exact congrArg QuotientGroup.mk (Subtype.ext (Homeomorph.ext fun _ => rfl))
  have hc : ((standardMid n i : ℝ) : ℂ) + standardMid n j = 2 * standardCoord n (i + 1) := by
    have hn' : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast hn.ne'
    rw [← hij]
    simp only [standardMid, standardCoord]
    push_cast
    field_simp
    ring
  have hd : ∀ l : Fin (n - 1), l = i ∨ l = j →
      ‖(standardMid n l : ℂ) - standardCoord n (i + 1)‖ = 1 / ((n : ℝ) + 1) := fun l hl => by
    rw [norm_sub_rev, norm_standardCoord_sub_standardMid]
    rcases hl with rfl | rfl
    · push_cast
      norm_num
    · rw [← hij]
      push_cast
      norm_num
  have hle : ∀ l : Fin (n - 1), l = i ∨ l = j → ∀ z ∈ pairCircle n l,
      ‖(z : ℂ) - standardCoord n (i + 1)‖ ≤ 3 / ((n : ℝ) + 1) := fun l hl z hz => by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (z : ℂ) (standardMid n l : ℂ)
      (standardCoord n (i + 1) : ℂ)
    rw [hd l hl, show ‖(z : ℂ) - standardMid n l‖ = 2 / ((n : ℝ) + 1) from hz] at h1
    refine h1.trans (le_of_eq ?_)
    ring
  -- a point of one of the circles is reflected in the middle puncture
  have key : ∀ l : Fin (n - 1), l = i ∨ l = j → ∀ z ∈ pairCircle n l,
      (T.1 z : ℂ) = 2 * standardCoord n (i + 1) - z := fun l hl z hz =>
    whirl_of_eq_one (wideProfile_of_le (hle l hl z hz))
  have hrefl : ∀ l l' : Fin (n - 1), (l = i ∧ l' = j ∨ l = j ∧ l' = i) → ∀ z : ℂ,
      ‖2 * (standardCoord n (i + 1) : ℂ) - z - standardMid n l'‖ = ‖z - standardMid n l‖ :=
    fun l l' hl z => by
      rw [norm_sub_rev z, ← hc]
      congr 1
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  have himg : ∀ l l' : Fin (n - 1), (l = i ∧ l' = j ∨ l = j ∧ l' = i) →
      T.1 '' pairCircle n l = pairCircle n l' := fun l l' hl => by
    have hl1 : l = i ∨ l = j := hl.imp And.left And.left
    have hl2 : l' = i ∨ l' = j := (hl.imp And.right And.right).symm
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      change ‖(T.1 z : ℂ) - standardMid n l'‖ = _
      rw [key l hl1 z hz, hrefl l l' hl]
      exact hz
    · intro hw
      have h1 : ‖2 * (standardCoord n (i + 1) : ℂ) - w‖ ≤ 1 := by
        have h2 := norm_add_le ((standardCoord n (i + 1) : ℂ) - w) (standardCoord n (i + 1))
        have h3 := hle l' hl2 w hw
        have h4 := norm_standardCoord_succ_add_le hi
        have h5 : 3 / ((n : ℝ) + 1) ≤ 4 / ((n : ℝ) + 1) := by gcongr; norm_num
        rw [norm_sub_rev] at h3
        rw [show (standardCoord n (i + 1) : ℂ) - w + standardCoord n (i + 1) =
          2 * standardCoord n (i + 1) - w by ring] at h2
        linarith
      have h2 : (⟨2 * (standardCoord n (i + 1) : ℂ) - w, mem_closedBall_zero_iff.2 h1⟩ :
          closedBall (0 : ℂ) 1) ∈ pairCircle n l := by
        change ‖2 * (standardCoord n (i + 1) : ℂ) - w - standardMid n l‖ = _
        rw [hrefl l' l (hl.symm.imp And.symm And.symm)]
        exact hw
      refine ⟨_, h2, Subtype.ext ?_⟩
      rw [key l hl1 _ h2]
      ring
  exact ⟨⟨T, hT, himg i j (Or.inl ⟨rfl, rfl⟩)⟩, ⟨T, hT, himg j i (Or.inr ⟨rfl, rfl⟩)⟩⟩

/-- The two half twists of three neighbouring punctures carry the circle of one pair to that of the
other. -/
theorem carries_σ_mul_σ (hij : (i : ℕ) + 1 = j) :
    Carries f (σ i * σ j) i j ∧ Carries f (σ j * σ i) j i := by
  have h := carries_tripleTurn hσ hij
  have hb : σ i * σ j * σ i = σ j * σ i * σ j := BraidGroup.σ_braid hij
  refine ⟨?_, ?_⟩
  · have h1 := h.1.mul (carries_σ_self hσ i).inv
    rwa [mul_inv_cancel_right] at h1
  · have h1 := h.2.mul (carries_σ_self hσ j).inv
    rwa [hb, mul_inv_cancel_right] at h1

omit hσ in
/-- Every circle is carried to that of the last pair. -/
theorem exists_carries_last {m : ℕ} {f : BraidGroup (m + 2) →* DiscBraidGroup (standardPunctures _)}
    (hσ : ∀ i, f (σ i) = QuotientGroup.mk (halfTwist (m + 2) i)) (i : Fin (m + 2 - 1)) :
    ∃ t, t * σ i * t⁻¹ = σ (⟨m, by omega⟩ : Fin (m + 2 - 1)) ∧ Carries f t i ⟨m, by omega⟩ := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨d, hd⟩ : ∃ d, i + d = m := ⟨m - i, by omega⟩
  induction d generalizing i with
  | zero =>
    obtain rfl : i = m := by omega
    exact ⟨1, by group, Carries.one⟩
  | succ d ih =>
    obtain ⟨t, ht, h⟩ := ih (i + 1) (by omega) (by omega)
    let a : Fin (m + 2 - 1) := ⟨i, hi⟩
    let b : Fin (m + 2 - 1) := ⟨i + 1, by omega⟩
    have hb : σ a * σ b * σ a = σ b * σ a * σ b := BraidGroup.σ_braid rfl
    refine ⟨t * (σ a * σ b), ?_, h.mul (carries_σ_mul_σ hσ (i := a) (j := b) rfl).1⟩
    rw [← ht]
    calc t * (σ a * σ b) * σ a * (t * (σ a * σ b))⁻¹ =
          t * (σ a * σ b * σ a) * (σ a * σ b)⁻¹ * t⁻¹ := by group
      _ = t * (σ b * σ a * σ b) * (σ a * σ b)⁻¹ * t⁻¹ := by rw [hb]
      _ = t * σ b * t⁻¹ := by group

omit hσ in
/-- A braid that commutes with the last half twist carries the circle of the last pair to itself. -/
theorem carries_of_commute {m : ℕ} {f : BraidGroup (m + 2) →* DiscBraidGroup (standardPunctures _)}
    (hσ : ∀ i, f (σ i) = QuotientGroup.mk (halfTwist (m + 2) i)) {h : BraidGroup (m + 2)}
    (hh : Commute h (σ (⟨m, by omega⟩ : Fin (m + 2 - 1)))) :
    Carries f h ⟨m, by omega⟩ ⟨m, by omega⟩ := by
  rw [← Combing.gen_of_lt (show m < m + 2 - 1 by omega), ← mem_closure_lastPairBraids_iff] at hh
  induction hh using Subgroup.closure_induction with
  | mem b hb =>
    rcases hb with (rfl | ⟨i, hi, rfl⟩) | ⟨k, hk, rfl⟩
    · rw [Combing.gen_of_lt (show m < m + 2 - 1 by omega)]
      exact carries_σ_self hσ _
    · simp only [Set.mem_ofPred_eq] at hi
      rw [Combing.gen_of_lt (show i < m + 2 - 1 by omega)]
      exact carries_σ_far hσ (Or.inl (by simp only; omega))
    · subst hk
      rw [Combing.gen_of_lt (show k < k + 1 + 2 - 1 by omega),
        Combing.gen_of_lt (show k + 1 < k + 1 + 2 - 1 by omega)]
      have h := carries_σ_mul_σ hσ (i := (⟨k, by omega⟩ : Fin (k + 1 + 2 - 1)))
        (j := ⟨k + 1, by omega⟩) rfl
      exact h.1.mul h.2
  | one => exact Carries.one
  | mul a b _ _ ha hb => exact ha.mul hb
  | inv a _ ha => exact ha.inv

/-- A braid carries the circle of one pair to that of another exactly when it carries the half twist
of the first to that of the second. -/
theorem carries_iff : Carries f b i j ↔ b * σ i * b⁻¹ = σ j := by
  refine ⟨fun ⟨g, hg, e⟩ => conj_σ_eq_of_image_pairCircle hσ hg e, fun e => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := i.isLt; omega⟩
  obtain ⟨t, ht, hc⟩ := exists_carries_last hσ i
  obtain ⟨t', ht', hc'⟩ := exists_carries_last hσ j
  have h : Carries f (t' * b * t⁻¹) ⟨m, by omega⟩ ⟨m, by omega⟩ := by
    refine carries_of_commute hσ ?_
    set s := σ (⟨m, by omega⟩ : Fin (m + 2 - 1))
    change t' * b * t⁻¹ * s = s * (t' * b * t⁻¹)
    calc t' * b * t⁻¹ * s = t' * b * t⁻¹ * (t * σ i * t⁻¹) := by rw [ht]
      _ = t' * (b * σ i * b⁻¹) * t'⁻¹ * (t' * b * t⁻¹) := by group
      _ = t' * σ j * t'⁻¹ * (t' * b * t⁻¹) := by rw [e]
      _ = s * (t' * b * t⁻¹) := by rw [ht']
  have h1 := hc'.inv.mul (h.mul hc)
  rwa [show t'⁻¹ * (t' * b * t⁻¹ * t) = b by group] at h1

/-- **Curves around two punctures are isotopic exactly when their half twists are equal.**  Let `g`
and `g'` be homeomorphisms of the punctured disc with the braids `b` and `b'`.  An isotopy carries
the curve that `g` makes of the circle around the punctures `i` and `i + 1` to the one that `g'`
makes of the circle around `j` and `j + 1` if and only if `b σ_i b⁻¹ = b' σ_j b'⁻¹`. -/
theorem exists_isotopy_image_pairCircle_iff {g g' : discHomeoGroup (standardPunctures n)}
    (hb : f b = QuotientGroup.mk g) (hb' : f b' = QuotientGroup.mk g') :
    (∃ h ∈ Homeomorph.isotopicToOne (discHomeoGroup (standardPunctures n)),
        h.1 '' (g.1 '' pairCircle n i) = g'.1 '' pairCircle n j) ↔
      b * σ i * b⁻¹ = b' * σ j * b'⁻¹ := by
  have e : b * σ i * b⁻¹ = b' * σ j * b'⁻¹ ↔ b'⁻¹ * b * σ i * (b'⁻¹ * b)⁻¹ = σ j := by
    rw [show b'⁻¹ * b * σ i * (b'⁻¹ * b)⁻¹ = b'⁻¹ * (b * σ i * b⁻¹) * b' by group]
    constructor
    · intro h
      rw [h]
      group
    · intro h
      rw [← h]
      group
  rw [e, ← carries_iff hσ]
  let q : discHomeoGroup (standardPunctures n) →* DiscBraidGroup (standardPunctures n) :=
    QuotientGroup.mk' _
  have hbb : f (b'⁻¹ * b) = (q g')⁻¹ * q g := by
    rw [map_mul, map_inv, hb, hb']
    rfl
  constructor
  · rintro ⟨h, hh, he⟩
    refine ⟨g'⁻¹ * (h * g), ?_, ?_⟩
    · have h1 : q h = 1 := (QuotientGroup.eq_one_iff h).2 hh
      change _ = q (g'⁻¹ * (h * g))
      rw [hbb, map_mul, map_mul, map_inv, h1, one_mul]
    · change (g'.1.symm ∘ (h.1 ∘ g.1)) '' pairCircle n i = pairCircle n j
      rw [Set.image_comp, Set.image_comp, he, ← Set.image_comp, Homeomorph.symm_comp_self,
        Set.image_id]
  · rintro ⟨k, hk, he⟩
    refine ⟨g' * k * g⁻¹, ?_, ?_⟩
    · have h1 : q k = (q g')⁻¹ * q g := hk.symm.trans hbb
      refine (QuotientGroup.eq_one_iff _).1 (?_ : q (g' * k * g⁻¹) = 1)
      rw [map_mul, map_mul, map_inv, h1, mul_inv_cancel_left, mul_inv_cancel]
    · change (g'.1 ∘ k.1 ∘ g.1.symm) '' (g.1 '' pairCircle n i) = g'.1 '' pairCircle n j
      rw [← Set.image_comp, Function.comp_assoc, Function.comp_assoc, Homeomorph.symm_comp_self,
        Function.comp_id, Set.image_comp, he]

end Braid
