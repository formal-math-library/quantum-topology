import Canon.RingTheory.KTheory.ExtendedBloch
import Canon.Lemmas.ExtendedBloch.FiveTerm
import Mathlib.Analysis.Complex.Cardinality

/-!
# The homomorphism `χ` into the extended pre-Bloch group

Adding `2πi` to the second logarithm of a flattening `(e, f)` changes its class in the extended
pre-Bloch group by an amount that depends on `e` alone and is additive in it, so it is `χ e` for a
homomorphism `χ`.  Any change of both logarithms by periods is then a value of `χ`
(Zickert, Lemma 3.16).

Everything follows from subtracting two lifted five-term relations over the same cross-ratios.
Changing the fifth logarithm, respectively the second and fourth, gives two identities that add up
to the additivity of `χ`; changing the first and third gives the formula for the other period.

## Main results

* `ExtendedBloch.exists_chi`: the homomorphism and the formula for a change of logarithms.
-/

noncomputable section

open Complex Set
open scoped Real

/-- A function on the complement of a countable subset of `ℂ` that is additive where it is defined
extends to a homomorphism. -/
theorem Complex.exists_addMonoidHom_eq_off_countable {A : Type*} [AddCommGroup A] (v : ℂ → A)
    {Λ : Set ℂ} (hΛ : Λ.Countable)
    (h : ∀ x y, x ∉ Λ → y ∉ Λ → x + y ∉ Λ → v (x + y) = v x + v y) :
    ∃ χ : ℂ →+ A, ∀ x ∉ Λ, χ x = v x := by
  have avoid : ∀ (S : Finset ℂ), ∃ t : ℂ, ∀ z ∈ S, z + t ∉ Λ := by
    intro S
    have hc : (⋃ z ∈ S, (fun w => w - z) '' Λ).Countable :=
      S.countable_toSet.biUnion fun z _ => hΛ.image _
    obtain ⟨t, ht⟩ := (Set.ne_univ_iff_exists_notMem _).1 fun he =>
      not_countable_complex (he ▸ hc)
    exact ⟨t, fun z hz hm => ht (Set.mem_biUnion hz ⟨z + t, hm, add_sub_cancel_left z t⟩)⟩
  have key : ∀ z t u, t ∉ Λ → z + t ∉ Λ → u ∉ Λ → z + u ∉ Λ →
      v (z + t) - v t = v (z + u) - v u := by
    intro z t u ht hzt hu hzu
    obtain ⟨w, hw⟩ := avoid {0, z, -t, -u}
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hw
    obtain ⟨hw0, hwz, hwt, hwu⟩ := hw
    rw [zero_add] at hw0
    have step : ∀ s, s ∉ Λ → z + s ∉ Λ → -s + w ∉ Λ →
        v (z + s) - v s = v (z + w) - v w := by
      intro s hs hzs hsw
      have e1 : v (z + w) = v (z + s) + v (-s + w) := by
        rw [← h _ _ hzs hsw (by convert hwz using 2; ring)]
        congr 1
        ring
      have e2 : v w = v s + v (-s + w) := by
        rw [← h _ _ hs hsw (by convert hw0 using 2; ring)]
        congr 1
        ring
      rw [e1, e2]
      abel
    rw [step t ht hzt hwt, step u hu hzu hwu]
  have hex : ∀ z, ∃ t, t ∉ Λ ∧ z + t ∉ Λ := fun z => by
    obtain ⟨t, ht⟩ := avoid {0, z}
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at ht
    exact ⟨t, by simpa using ht.1, ht.2⟩
  choose t ht hzt using hex
  refine ⟨AddMonoidHom.mk' (fun z => v (z + t z) - v (t z)) fun z₁ z₂ => ?_, fun x hx => ?_⟩
  · obtain ⟨u, hu⟩ := avoid {0, z₂, z₁ + z₂}
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hu
    obtain ⟨hu0, hu2, hu12⟩ := hu
    rw [zero_add] at hu0
    rw [key _ _ u (ht _) (hzt _) hu0 hu12,
      key z₁ _ (z₂ + u) (ht _) (hzt _) hu2 (by rwa [← add_assoc]),
      key z₂ _ u (ht _) (hzt _) hu0 hu2, add_assoc]
    abel
  · show v (x + t x) - v (t x) = v x
    rw [h x (t x) hx (ht x) (hzt x), add_sub_cancel_right]

namespace ExtendedBloch

open scoped Classical in
/-- The class of the flattening `(e, f)`, and zero off the cover. -/
def classAt (e f : ℂ) : PreBlochGroup :=
  if h : exp e + exp f = 1 then PreBlochGroup.mk (Finsupp.single ⟨(e, f), h⟩ 1) else 0

/-- On the cover `classAt` is the class of the point. -/
theorem mk_single_eq_classAt (w : Cover) :
    PreBlochGroup.mk (Finsupp.single w 1) = classAt w.1.1 w.1.2 := by
  rw [classAt, dif_pos w.2]

/-- The lifted five-term relation in free logarithms `a, b, c, d, e`. -/
theorem classAt_fiveTerm {a b c d e : ℂ} (h0 : exp a + exp b = 1) (h1 : exp c + exp d = 1)
    (h2 : exp (c - a) + exp e = 1) :
    classAt a b - classAt c d + classAt (c - a) e - classAt (c - a + b - d) (e - d) +
      classAt (b - d) (e - d + a) = 0 := by
  have h3 := RogersSheets.fourth_mem_curve h0 h1 h2
  have h4 := RogersSheets.fifth_mem_curve h0 h1 h2
  let w : Fin 5 → Cover := ![⟨(a, b), h0⟩, ⟨(c, d), h1⟩, ⟨(c - a, e), h2⟩,
    ⟨(c - a + b - d, e - d), h3⟩, ⟨(b - d, e - d + a), h4⟩]
  have hb : exp b = 1 - exp a := eq_sub_of_add_eq' h0
  have hd : exp d = 1 - exp c := eq_sub_of_add_eq' h1
  have hw : IsLiftedFiveTerm w := by
    refine ⟨⟨exp a, exp c, exp_ne_zero a, fun h => exp_ne_zero b (by rw [hb, h, sub_self]),
      exp_ne_zero c, fun h => exp_ne_zero d (by rw [hd, h, sub_self]),
      fun h => exp_ne_zero e ?_, fun i => ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
    · rw [exp_sub, h, div_self (exp_ne_zero c)] at h2
      linear_combination h2
    · have hx := exp_ne_zero a
      have hy := exp_ne_zero c
      have hy' : (1 : ℂ) - exp c ≠ 0 := hd ▸ exp_ne_zero d
      have hy'' : exp c - 1 ≠ 0 := fun h => hy' (by linear_combination -h)
      fin_cases i <;> simp [w, Cover.proj, exp_sub, exp_add, hb, hd]
      field_simp
      ring
  have hm : ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (w i) (1 : ℤ) ∈ fiveTermRelations :=
    AddSubgroup.subset_closure ⟨w, hw, rfl⟩
  have hr : PreBlochGroup.mk (∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (w i) (1 : ℤ)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 hm
  simp only [map_sum, map_zsmul, mk_single_eq_classAt] at hr
  simp [Fin.sum_univ_five, w] at hr
  rw [← hr]
  abel

/-- The change of the class when `2πi` is added to the second logarithm. -/
def verticalShift (e f : ℂ) : PreBlochGroup :=
  classAt e (f + 2 * π * I) - classAt e f

/-- The change of the class when `2πi` is added to the first logarithm. -/
def horizontalShift (e f : ℂ) : PreBlochGroup :=
  classAt (e + 2 * π * I) f - classAt e f

variable {a b c d e : ℂ} (h0 : exp a + exp b = 1) (h1 : exp c + exp d = 1)
  (h2 : exp (c - a) + exp e = 1)
include h0 h1 h2

/-- The vertical shift is additive over a configuration. -/
theorem verticalShift_eq_add :
    verticalShift c d = verticalShift a b + verticalShift (c - a) e := by
  have hP := exp_two_pi_mul_I
  have H := classAt_fiveTerm h0 h1 h2
  have He := classAt_fiveTerm (e := e + 2 * π * I) h0 h1 (by rwa [exp_add, hP, mul_one])
  have Hb := classAt_fiveTerm (b := b + 2 * π * I) (d := d + 2 * π * I) (e := e + 2 * π * I)
    (c := c) (a := a) (by rwa [exp_add, hP, mul_one]) (by rwa [exp_add, hP, mul_one])
    (by rwa [exp_add, hP, mul_one])
  rw [show c - a + (b + 2 * π * I) - (d + 2 * π * I) = c - a + b - d by ring,
    show e + 2 * π * I - (d + 2 * π * I) = e - d by ring,
    show b + 2 * π * I - (d + 2 * π * I) = b - d by ring] at Hb
  simp only [verticalShift]
  rw [← sub_eq_zero]
  calc _ = (classAt a b - classAt c d + classAt (c - a) e -
        classAt (c - a + b - d) (e - d) + classAt (b - d) (e - d + a)) -
        (classAt a (b + 2 * π * I) - classAt c (d + 2 * π * I) +
          classAt (c - a) (e + 2 * π * I) - classAt (c - a + b - d) (e - d) +
          classAt (b - d) (e - d + a)) := by abel
    _ = 0 := by rw [H, Hb, sub_zero]

/-- The horizontal shift changes by a vertical one over a configuration. -/
theorem horizontalShift_eq_add :
    horizontalShift c d = horizontalShift a b + verticalShift (b - d) (e - d + a) := by
  have hP := exp_two_pi_mul_I
  have H := classAt_fiveTerm h0 h1 h2
  have Hac := classAt_fiveTerm (a := a + 2 * π * I) (c := c + 2 * π * I) (b := b) (d := d) (e := e)
    (by rwa [exp_add, hP, mul_one]) (by rwa [exp_add, hP, mul_one])
    (by rwa [show c + 2 * π * I - (a + 2 * π * I) = c - a by ring])
  rw [show c + 2 * π * I - (a + 2 * π * I) = c - a by ring,
    show e - d + (a + 2 * π * I) = e - d + a + 2 * π * I by ring] at Hac
  simp only [horizontalShift, verticalShift]
  rw [← sub_eq_zero]
  calc _ = (classAt a b - classAt c d + classAt (c - a) e -
        classAt (c - a + b - d) (e - d) + classAt (b - d) (e - d + a)) -
        (classAt (a + 2 * π * I) b - classAt (c + 2 * π * I) d + classAt (c - a) e -
          classAt (c - a + b - d) (e - d) + classAt (b - d) (e - d + a + 2 * π * I)) := by abel
    _ = 0 := by rw [H, Hac, sub_zero]

/-- The horizontal shifts of the second, third and fourth points cancel. -/
theorem horizontalShift_cancel :
    horizontalShift (c - a) e = horizontalShift c d + horizontalShift (c - a + b - d) (e - d) := by
  have hP := exp_two_pi_mul_I
  have H := classAt_fiveTerm h0 h1 h2
  have Hc := classAt_fiveTerm (c := c + 2 * π * I) (d := d) (e := e) h0
    (by rwa [exp_add, hP, mul_one])
    (by rwa [show c + 2 * π * I - a = c - a + 2 * π * I by ring, exp_add, hP, mul_one])
  rw [show c + 2 * π * I - a = c - a + 2 * π * I by ring,
    show c - a + 2 * π * I + b - d = c - a + b - d + 2 * π * I by ring] at Hc
  simp only [horizontalShift]
  rw [← sub_eq_zero]
  calc _ = (classAt a b - classAt (c + 2 * π * I) d + classAt (c - a + 2 * π * I) e -
        classAt (c - a + b - d + 2 * π * I) (e - d) + classAt (b - d) (e - d + a)) -
        (classAt a b - classAt c d + classAt (c - a) e -
          classAt (c - a + b - d) (e - d) + classAt (b - d) (e - d + a)) := by abel
    _ = 0 := by rw [H, Hc, sub_zero]

omit h0 h1 h2

/-- A point of the cover over `exp e`, for `exp e ≠ 1`. -/
theorem exp_add_exp_log_one_sub {e : ℂ} (he : exp e ≠ 1) : exp e + exp (log (1 - exp e)) = 1 := by
  rw [exp_log (sub_ne_zero.2 he.symm), add_sub_cancel]

/-- For `exp e ≠ 1` there is `a` with `exp a` different from `1` and from `exp e`. -/
theorem exists_exp_ne (e : ℂ) : ∃ a, exp a ≠ 1 ∧ exp (e - a) ≠ 1 := by
  obtain ⟨z, hz⟩ := (Set.toFinite ({0, 1, exp e} : Set ℂ)).exists_notMem
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz
  refine ⟨log z, by rw [exp_log hz.1]; exact hz.2.1, ?_⟩
  rw [exp_sub, exp_log hz.1, Ne, div_eq_one_iff_eq hz.1]
  exact fun h => hz.2.2 h.symm

/-- The vertical shift depends on the first logarithm only and is a homomorphism in it; the
horizontal shift is minus that homomorphism at the second logarithm. -/
theorem exists_shifts_eq : ∃ χ : ℂ →+ PreBlochGroup, ∀ e f : ℂ, exp e + exp f = 1 →
    verticalShift e f = χ e ∧ horizontalShift e f = -χ f := by
  set v : ℂ → PreBlochGroup := fun e => verticalShift e (log (1 - exp e)) with hv
  have ne_one : ∀ {e f : ℂ}, exp e + exp f = 1 → exp e ≠ 1 := fun {_ f} h h' =>
    exp_ne_zero f (by linear_combination h - h')
  have hindep : ∀ {e f : ℂ}, exp e + exp f = 1 → verticalShift e f = v e := by
    intro e f hef
    obtain ⟨a, ha, hea⟩ := exists_exp_ne e
    have h0 := exp_add_exp_log_one_sub ha
    have h2 := exp_add_exp_log_one_sub hea
    simp only [hv]
    rw [verticalShift_eq_add h0 hef h2,
      verticalShift_eq_add h0 (exp_add_exp_log_one_sub (ne_one hef)) h2]
  have hadd : ∀ x y, x ∉ {z | exp z = 1} → y ∉ {z | exp z = 1} → x + y ∉ {z | exp z = 1} →
      v (x + y) = v x + v y := by
    intro x y hx hy hxy
    have h2 := exp_add_exp_log_one_sub (e := x + y - x) (by rwa [add_sub_cancel_left])
    have := verticalShift_eq_add (exp_add_exp_log_one_sub hx) (exp_add_exp_log_one_sub hxy) h2
    rwa [hindep h2, add_sub_cancel_left] at this
  obtain ⟨χ, hχ⟩ := Complex.exists_addMonoidHom_eq_off_countable v
    ((Set.countable_range fun n : ℤ => (n : ℂ) * (2 * π * I)).mono fun z hz => by
      obtain ⟨n, hn⟩ := exp_eq_one_iff.1 hz
      exact ⟨n, hn.symm⟩) hadd
  have hV : ∀ {e f : ℂ}, exp e + exp f = 1 → verticalShift e f = χ e := fun {e f} hef =>
    (hindep hef).trans (hχ e (ne_one hef)).symm
  refine ⟨χ, fun e f hef => ⟨hV hef, ?_⟩⟩
  have hH : ∀ {a b c d : ℂ}, exp a + exp b = 1 → exp c + exp d = 1 → exp (c - a) ≠ 1 →
      horizontalShift c d + χ d = horizontalShift a b + χ b := by
    intro a b c d hab hcd hca
    have h2 := exp_add_exp_log_one_sub hca
    rw [horizontalShift_eq_add hab hcd h2, hV (RogersSheets.fifth_mem_curve hab hcd h2),
      map_sub, add_assoc, sub_add_cancel]
  have hconst : ∀ {a b c d : ℂ}, exp a + exp b = 1 → exp c + exp d = 1 →
      horizontalShift c d + χ d = horizontalShift a b + χ b := by
    intro a b c d hab hcd
    obtain ⟨z, hz⟩ := (Set.toFinite ({0, 1, exp a, exp c} : Set ℂ)).exists_notMem
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz
    have hm := exp_add_exp_log_one_sub (e := log z) (by rw [exp_log hz.1]; exact hz.2.1)
    refine (hH hm hcd ?_).trans (hH hab hm ?_)
    · rw [exp_sub, exp_log hz.1, Ne, div_eq_one_iff_eq hz.1]
      exact fun h => hz.2.2.2 h.symm
    · rw [exp_sub, exp_log hz.1, Ne, div_eq_one_iff_eq (exp_ne_zero a)]
      exact hz.2.2.1
  obtain ⟨a, ha, hea⟩ := exists_exp_ne e
  have h0 := exp_add_exp_log_one_sub ha
  have h2 := exp_add_exp_log_one_sub hea
  have h3 := RogersSheets.fourth_mem_curve h0 hef h2
  have hsum := horizontalShift_cancel h0 hef h2
  have k2 := hconst hef h2
  have k3 := hconst hef h3
  rw [map_sub] at k3
  refine eq_neg_of_add_eq_zero_left ?_
  calc horizontalShift e f + χ f
      = (horizontalShift e f + χ f) +
          (horizontalShift (e - a + log (1 - exp a) - f) (log (1 - exp (e - a)) - f) +
            (χ (log (1 - exp (e - a))) - χ f)) -
          (horizontalShift (e - a) (log (1 - exp (e - a))) + χ (log (1 - exp (e - a)))) := by
        rw [k3, k2]
        abel
    _ = 0 := by
        rw [hsum]
        abel

/-- **Zickert's lemma.** There is a homomorphism `χ` from `ℂ`, vanishing at `4πi`, such that
adding `2πip` and `2πiq` to the logarithms of a flattening `(e, f)` changes its class by
`χ (qe - pf + 2πipq)`. -/
theorem exists_chi :
    ∃ χ : ℂ →+ PreBlochGroup, χ (4 * π * I) = 0 ∧ ∀ (w w' : Cover) (p q : ℤ),
      w'.1.1 = w.1.1 + 2 * π * I * p → w'.1.2 = w.1.2 + 2 * π * I * q →
        PreBlochGroup.mk (Finsupp.single w' 1) - PreBlochGroup.mk (Finsupp.single w 1) =
          χ (q * w.1.1 - p * w.1.2 + 2 * π * I * p * q) := by
  obtain ⟨χ, hχ⟩ := exists_shifts_eq
  have hexp : ∀ (e : ℂ) (p : ℤ), exp (e + p * (2 * π * I)) = exp e := fun e p => by
    rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hp : ∀ {e f : ℂ}, exp e + exp f = 1 → ∀ p : ℤ,
      classAt (e + p * (2 * π * I)) f - classAt e f = -(p • χ f) := by
    intro e f hef p
    induction p using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hk : exp (e + ((k : ℤ) : ℂ) * (2 * π * I)) + exp f = 1 := by rwa [hexp]
      have h1 := (hχ _ _ hk).2
      rw [horizontalShift, show e + ((k : ℤ) : ℂ) * (2 * π * I) + 2 * π * I =
        e + (((k : ℤ) + 1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring, sub_eq_iff_eq_add] at h1
      rw [h1, add_sub_assoc, ih, add_zsmul, one_zsmul]
      abel
    | pred k ih =>
      have hk : exp (e + (-(k : ℤ) - 1 : ℤ) * (2 * π * I)) + exp f = 1 := by rwa [hexp]
      have h1 := (hχ _ _ hk).2
      rw [horizontalShift, show e + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I) + 2 * π * I =
        e + ((-(k : ℤ) : ℤ) : ℂ) * (2 * π * I) by push_cast; ring, sub_eq_iff_eq_add'] at h1
      rw [h1, add_sub_right_comm] at ih
      rw [eq_sub_of_add_eq ih, sub_zsmul, one_zsmul]
      abel
  have hq : ∀ {e f : ℂ}, exp e + exp f = 1 → ∀ q : ℤ,
      classAt e (f + q * (2 * π * I)) - classAt e f = q • χ e := by
    intro e f hef q
    induction q using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hk : exp e + exp (f + ((k : ℤ) : ℂ) * (2 * π * I)) = 1 := by rwa [hexp]
      have h1 := (hχ _ _ hk).1
      rw [verticalShift, show f + ((k : ℤ) : ℂ) * (2 * π * I) + 2 * π * I =
        f + (((k : ℤ) + 1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring, sub_eq_iff_eq_add] at h1
      rw [h1, add_sub_assoc, ih, add_zsmul, one_zsmul]
      abel
    | pred k ih =>
      have hk : exp e + exp (f + (-(k : ℤ) - 1 : ℤ) * (2 * π * I)) = 1 := by rwa [hexp]
      have h1 := (hχ _ _ hk).1
      rw [verticalShift, show f + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I) + 2 * π * I =
        f + ((-(k : ℤ) : ℤ) : ℂ) * (2 * π * I) by push_cast; ring, sub_eq_iff_eq_add'] at h1
      rw [h1, add_sub_right_comm] at ih
      rw [eq_sub_of_add_eq ih, sub_zsmul, one_zsmul]
      abel
  have hboth : ∀ {e f : ℂ}, exp e + exp f = 1 → ∀ p q : ℤ,
      classAt (e + p * (2 * π * I)) (f + q * (2 * π * I)) - classAt e f =
        χ (q * e - p * f + 2 * π * I * p * q) := by
    intro e f hef p q
    have h' : exp (e + p * (2 * π * I)) + exp f = 1 := by rwa [hexp]
    have e1 := hp hef p
    have e2 := hq h' q
    rw [show q * e - p * f + 2 * π * I * p * q = q • (e + p * (2 * π * I)) - p • f by
      simp only [zsmul_eq_mul]; ring, map_sub, map_zsmul, map_zsmul, ← e2,
      sub_eq_add_neg _ (p • χ f), ← e1]
    abel
  refine ⟨χ, ?_, fun w w' p q h1 h2 => ?_⟩
  · obtain ⟨a, ha, -⟩ := exists_exp_ne 0
    set b := log (1 - exp a)
    have hab : exp a + exp b = 1 := exp_add_exp_log_one_sub ha
    have hab' : exp a + exp (b + ((1 : ℤ) : ℂ) * (2 * π * I)) = 1 := by rwa [hexp]
    have e1 := hboth hab 1 1
    have e2 := hp hab' 1
    have e3 := hq hab 1
    rw [one_zsmul] at e2 e3
    have e4 : χ (((1 : ℤ) : ℂ) * a - ((1 : ℤ) : ℂ) * b +
        2 * π * I * ((1 : ℤ) : ℂ) * ((1 : ℤ) : ℂ)) =
        χ a - χ (b + ((1 : ℤ) : ℂ) * (2 * π * I)) := by
      rw [← e1, ← e3, sub_eq_add_neg (_ - _) (χ _), ← e2]
      abel
    have e5 : χ (a - b + 2 * π * I) = χ (a - (b + 2 * π * I)) := by
      simpa using e4
    rw [show (4 : ℂ) * π * I = (a - b + 2 * π * I) - (a - (b + 2 * π * I)) by ring, map_sub,
      e5, sub_self]
  · rw [mk_single_eq_classAt, mk_single_eq_classAt, h1, h2,
      show w.1.1 + 2 * π * I * p = w.1.1 + p * (2 * π * I) by ring,
      show w.1.2 + 2 * π * I * q = w.1.2 + q * (2 * π * I) by ring]
    exact hboth w.2 p q

end ExtendedBloch

end
