/-
Wick's rule for exponentials with a linear source on the lines.
-/
import Canon.FieldTheory.BVBFV.GaussianPushforward
import Canon.Lemmas.FieldTheory.BVBFV.Product

/-!
# Wick's rule for Gaussian exponentials

Let `f` be an even functional of parameters and of coordinates on lines without a term of second
order in the lines and without constant source, and write `aᵣ = ∂ᵣ f` for its sources.  One
contraction sends `eᶠ` to `H eᶠ` with `H = ∑ q⁻¹ r s (σ aᵣ) aₛ`, and `H` does not depend on the
lines.  Hence the average of `eᶠ` is the restriction of `exp (f + iħ/2 H)` to the parameters.

## Main results

* `BVBFV.mul_comp_map`, `BVBFV.exp_comp_map`: restriction along a map of homogeneous vectors
  that keeps degrees respects products and exponentials.
* `BVBFV.iterate_contraction_exp`, `BVBFV.finite_contraction_exp`: the iterated contractions.
* `BVBFV.gaussianExpectation_exp`: **Wick's rule**.
* `BVBFV.eq_smul_exp_of_mul_exp_lineQuadratic`: the cofactor of the quadratic weight in an
  exponential.
-/

universe u w u'

noncomputable section

namespace BVBFV

section CompMap

variable {W : GradedSpace.{u}} {W' : GradedSpace.{u'}} {R : Type w} [CommRing R]
  (φ : W'.Point → W.Point)

/-- Restriction commutes with twists. -/
theorem twist_comp_map (hφ : ∀ x, W.degree (φ x).1 = W'.degree x.1) (a : ℤ)
    (f : List W.Point → R) :
    (fun l : List W'.Point => twist a f (l.map φ)) =
      twist a fun l : List W'.Point => f (l.map φ) := by
  funext l
  simp [twist, listDegree_map φ hφ]

/-- **Restriction respects products.** -/
theorem mul_comp_map (hφ : ∀ x, W.degree (φ x).1 = W'.degree x.1) (f g : List W.Point → R)
    (l : List W'.Point) :
    mul f g (l.map φ) = mul (fun m => f (m.map φ)) (fun m => g (m.map φ)) l := by
  induction l generalizing f g with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, mul_cons, mul_cons, ih, ih, hφ, twist_comp_map φ hφ]
    rfl

variable [Algebra ℝ R]

/-- **Restriction respects exponentials** of even functionals. -/
theorem exp_comp_map (hφ : ∀ x, W.degree (φ x).1 = W'.degree x.1) {f : List W.Point → R}
    (hf : ∀ b, twist b f = f) (l : List W'.Point) :
    exp f (l.map φ) = exp (fun m : List W'.Point => f (m.map φ)) l := by
  have hev : ∀ b, twist b (fun m : List W'.Point => f (m.map φ)) =
      fun m : List W'.Point => f (m.map φ) := fun b => by
    rw [← twist_comp_map φ hφ, hf]
  refine congrFun (eq_exp hev (E := fun m : List W'.Point => exp f (m.map φ)) (by simp)
    fun x m => ?_) l
  rw [List.map_cons, exp_cons hf, mul_comp_map φ hφ]
  rfl

end CompMap

section Algebra

variable {W : GradedSpace.{u}} {R : Type w} [CommRing R]

/-- Powers of a multiple. -/
theorem pow_const_smul (c : R) (f : List W.Point → R) (k : ℕ) : pow (c • f) k = c ^ k • pow f k := by
  induction k with
  | zero => simp [pow]
  | succ k ih =>
    show mul (c • f) (pow (c • f) k) = _
    rw [ih, smul_mul', mul_smul', smul_smul, pow_succ']
    rfl

/-- A twist is additive. -/
theorem twist_add (a : ℤ) (f g : List W.Point → R) : twist a (f + g) = twist a f + twist a g := by
  funext l
  simp [twist, mul_add]

/-- A twist commutes with scalars. -/
theorem twist_smul (a : ℤ) (c : R) (f : List W.Point → R) : twist a (c • f) = c • twist a f := by
  funext l
  simp [twist, mul_left_comm]

/-- A finite sum moves out of the first factor. -/
theorem finset_sum_mul' {ι : Type*} (s : Finset ι) (p : ι → List W.Point → R)
    (g : List W.Point → R) : mul (∑ i ∈ s, p i) g = ∑ i ∈ s, mul (p i) g :=
  map_sum (AddMonoidHom.mk' (fun h => mul h g) fun h h' => add_mul' h h' g) p s

/-- A finite sum moves out of the second factor. -/
theorem mul_finset_sum' {ι : Type*} (s : Finset ι) (f : List W.Point → R)
    (p : ι → List W.Point → R) : mul f (∑ i ∈ s, p i) = ∑ i ∈ s, mul f (p i) :=
  map_sum (AddMonoidHom.mk' (mul f) (mul_add' f)) p s

end Algebra

variable {m : ℕ} {deg : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ} {ħ : ℝ}
  {W : GradedSpace.{0}} {f g : List (W.prod (lineSpace deg)).Point → ℂ}

/-- A parameter as a vector of parameters times lines. -/
abbrev parameterPoint (deg : Fin m → ℤ) (W : GradedSpace.{0}) (x : W.Point) :
    (W.prod (lineSpace deg)).Point :=
  ⟨Sum.inl x.1, x.2⟩

/-- The unit vector of a line as a vector of parameters times lines. -/
abbrev linePoint (deg : Fin m → ℤ) (W : GradedSpace.{0}) (r : Fin m) :
    (W.prod (lineSpace deg)).Point :=
  ⟨Sum.inr r, (1 : ℝ)⟩

/-- The square of the sources, `∑ q⁻¹ r s (σ ∂ᵣ f) (∂ₛ f)`. -/
def sourceSquare (q : Matrix (Fin m) (Fin m) ℝ)
    (f : List (W.prod (lineSpace deg)).Point → ℂ) :
    List (W.prod (lineSpace deg)).Point → ℂ :=
  ∑ r, ∑ s, (q⁻¹ r s : ℂ) •
    mul (twist (deg s) (insertion (linePoint deg W r) f)) (insertion (linePoint deg W s) f)

/-- A contraction is the second derivative summed against the inverse matrix. -/
theorem contraction_eq_sum (g : List (W.prod (lineSpace deg)).Point → ℂ) :
    contraction deg q W g = ∑ r, ∑ s, (q⁻¹ r s : ℂ) •
      insertion (linePoint deg W s) (insertion (linePoint deg W r) g) := by
  funext l
  simp only [contraction, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- A contraction commutes with scalars. -/
theorem contraction_smul (c : ℂ) (g : List (W.prod (lineSpace deg)).Point → ℂ) :
    contraction deg q W (c • g) = c • contraction deg q W g := by
  funext l
  simp only [contraction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

/-- An iterated contraction commutes with scalars. -/
theorem iterate_contraction_smul (c : ℂ) (g : List (W.prod (lineSpace deg)).Point → ℂ) (k : ℕ) :
    (contraction deg q W)^[k] (c • g) = c • (contraction deg q W)^[k] g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, contraction_smul, ih]

/-- The average commutes with scalars. -/
theorem gaussianExpectation_smul (c : ℂ) (g : List (W.prod (lineSpace deg)).Point → ℂ) :
    gaussianExpectation deg q ħ W (c • g) = c • gaussianExpectation deg q ħ W g := by
  funext l
  simp only [gaussianExpectation, wickTerm, iterate_contraction_smul, Pi.smul_apply, smul_eq_mul,
    mul_left_comm _ c]
  exact tsum_const_smul'' c

/-- The quadratic form on the lines is even when the matrix keeps parity. -/
theorem twist_lineQuadratic (hq : ∀ r s, q r s ≠ 0 → Even (deg r + deg s)) (c : ℂ) (b : ℤ) :
    twist b (lineQuadratic deg q c W) = lineQuadratic deg q c W := by
  funext l
  match l with
  | [] | [_] | _ :: _ :: _ :: _ => simp [twist, lineQuadratic]
  | [⟨Sum.inl _, _⟩, _] | [⟨Sum.inr _, _⟩, ⟨Sum.inl _, _⟩] => simp [twist, lineQuadratic]
  | [⟨Sum.inr r, x⟩, ⟨Sum.inr s, y⟩] =>
    by_cases h : q r s = 0
    · simp [twist, lineQuadratic, h]
    · simp only [twist]
      rw [koszulSign_of_even, one_mul]
      show Even (deg r + (deg s + 0))
      simpa using hq r s h

variable (hf : ∀ b, twist b f = f)
  (hline : ∀ r s, insertion (linePoint deg W s) (insertion (linePoint deg W r) f) = 0)
  (hsrc : ∀ r, f [linePoint deg W r] = 0)
  (hparity : ∀ r s, q⁻¹ r s ≠ 0 → Even (deg r + deg s))

include hf hparity in
/-- The square of the sources is even. -/
theorem twist_sourceSquare (b : ℤ) : twist b (sourceSquare q f) = sourceSquare q f := by
  funext l
  simp only [twist, sourceSquare, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases hrs : q⁻¹ r s = 0
  · simp [hrs]
  have hins : ∀ t, twist b (insertion (linePoint deg W t) f) =
      koszulSign ℂ b (deg t) • insertion (linePoint deg W t) f := fun t => by
    rw [twist_insertion_of_twist (m := 0) (fun c => by rw [hf c, koszulSign_zero_right, one_smul]),
      add_zero]
    rfl
  have h := congrFun (twist_mul b (twist (deg s) (insertion (linePoint deg W r) f))
    (insertion (linePoint deg W s) f)) l
  rw [twist_twist, add_comm b (deg s), ← twist_twist, hins, hins, twist_smul, smul_mul',
    mul_smul', smul_smul, ← koszulSign_add_right, koszulSign_of_even b (hparity r s hrs),
    one_smul] at h
  simp only [twist] at h
  rw [mul_left_comm]
  exact congrArg _ h

include hline in
/-- The square of the sources does not depend on the lines. -/
theorem insertion_sourceSquare (t : Fin m) :
    insertion (linePoint deg W t) (sourceSquare q f) = 0 := by
  funext l
  simp only [insertion, sourceSquare, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
  rw [mul_cons, insertion_twist, hline r t, hline s t]
  simp [twist, mul]

include hsrc in
/-- The square of the sources has no constant term. -/
theorem sourceSquare_nil : sourceSquare q f [] = 0 := by
  simp only [sourceSquare, Finset.sum_apply, Pi.smul_apply, mul_nil, twist, insertion, hsrc,
    mul_zero, smul_zero, Finset.sum_const_zero]

include hf hline in
/-- **One contraction of an exponential.** -/
theorem contraction_exp :
    contraction deg q W (exp f) = mul (sourceSquare q f) (exp f) := by
  have h1 : ∀ x, insertion x (exp f) = mul (insertion x f) (exp f) := fun x =>
    funext fun l => exp_cons hf x l
  rw [contraction_eq_sum, sourceSquare]
  simp only [finset_sum_mul', smul_mul']
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  refine congrArg _ (funext fun l => ?_)
  show _ = mul (mul _ _) _ l
  rw [h1, insertion, mul_cons, hline, zero_mul', h1, mul_assoc']
  simp [GradedSpace.prod, lineSpace]

/-- A contraction passes an even factor that does not depend on the lines. -/
theorem contraction_mul_of_insertion_eq_zero {K : List (W.prod (lineSpace deg)).Point → ℂ}
    (hK : ∀ b, twist b K = K) (hK0 : ∀ t, insertion (linePoint deg W t) K = 0)
    (g : List (W.prod (lineSpace deg)).Point → ℂ) :
    contraction deg q W (mul K g) = mul K (contraction deg q W g) := by
  have h : ∀ t p, insertion (linePoint deg W t) (mul K p) =
      mul K (insertion (linePoint deg W t) p) := fun t p => by
    funext l
    rw [insertion, mul_cons, hK0, zero_mul', hK, Pi.zero_apply, zero_add]
  rw [contraction_eq_sum, contraction_eq_sum]
  simp only [mul_finset_sum', mul_smul', h]

include hf hline hparity in
/-- **The iterated contractions of an exponential.** -/
theorem iterate_contraction_exp (k : ℕ) :
    (contraction deg q W)^[k] (exp f) = mul (pow (sourceSquare q f) k) (exp f) := by
  have hev := twist_sourceSquare hf hparity
  have hpow : ∀ j t, insertion (linePoint deg W t) (pow (sourceSquare q f) j) = 0 := by
    intro j
    cases j with
    | zero => intro t; funext l; simp [insertion, pow, one]
    | succ j => intro t; rw [insertion_pow hev, insertion_sourceSquare hline, zero_mul', smul_zero]
  induction k with
  | zero => exact (one_mul' _).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      contraction_mul_of_insertion_eq_zero (twist_pow hev k) (hpow k), contraction_exp hf hline,
      ← mul_assoc', mul_comm_of_even (twist_pow hev k)]
    rfl

include hf hline hsrc hparity in
/-- Contractions of an exponential beyond the length of the list vanish. -/
theorem iterate_contraction_exp_of_lt {k : ℕ} (l : List (W.prod (lineSpace deg)).Point)
    (hk : l.length < k) : (contraction deg q W)^[k] (exp f) l = 0 := by
  rw [iterate_contraction_exp hf hline hparity]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
  have := (length_and_degree_of_mem_splits hp).1
  rw [pow_apply_of_lt (sourceSquare_nil hsrc) k p.1 (by omega)]
  simp

include hf hline hsrc hparity in
/-- Finitely many contractions of an exponential are non-zero on each list. -/
theorem finite_contraction_exp (l : List (W.prod (lineSpace deg)).Point) :
    {k : ℕ | (contraction deg q W)^[k] (exp f) l ≠ 0}.Finite := by
  refine (Set.finite_Iic l.length).subset fun k hk => ?_
  by_contra h
  exact hk (iterate_contraction_exp_of_lt hf hline hsrc hparity l (not_le.1 h))

include hf hline hsrc hparity in
/-- **Wick's rule**: the average of `eᶠ` is the restriction to the parameters of
`exp (f + iħ/2 H)`, `H` the square of the sources of `f`. -/
theorem gaussianExpectation_exp :
    gaussianExpectation deg q ħ W (exp f) = exp (fun l : List W.Point =>
      (f + (Complex.I * ħ / 2) • sourceSquare q f) (l.map (parameterPoint deg W))) := by
  set c : ℂ := Complex.I * ħ / 2
  have hH := twist_sourceSquare hf hparity
  have hcH : ∀ b, twist b (c • sourceSquare q f) = c • sourceSquare q f := fun b => by
    rw [twist_smul, hH]
  have hsum : ∀ b, twist b (f + c • sourceSquare q f) = f + c • sourceSquare q f := fun b => by
    rw [twist_add, hf, hcH]
  funext l
  rw [← exp_comp_map (parameterPoint deg W) (fun x => rfl) hsum, add_comm f, exp_add hcH hf]
  set l' := l.map (parameterPoint deg W) with hl'
  show ∑' k : ℕ, c ^ k / (k.factorial : ℂ) * (contraction deg q W)^[k] (exp f) l' = _
  rw [tsum_eq_sum (s := Finset.range (l'.length + 1)) fun k hk => mul_eq_zero_of_right _
    (iterate_contraction_exp_of_lt hf hline hsrc hparity (k := k) l'
      (by rw [Finset.mem_range] at hk; omega))]
  have hexp : exp (c • sourceSquare q f) = fun m => ∑ k ∈ Finset.range (m.length + 1),
      c ^ k / (k.factorial : ℂ) * pow (sourceSquare q f) k m := by
    have h0 : (fun k => if k.length = 0 then 0 else (c • sourceSquare q f) k) =
        c • sourceSquare q f := by
      funext k
      rcases k with _ | ⟨y, k⟩
      · simp [sourceSquare_nil hsrc]
      · simp
    funext m
    show ∑ k ∈ Finset.range (m.length + 1), ((k.factorial : ℝ)⁻¹) •
      pow (fun k => if k.length = 0 then 0 else (c • sourceSquare q f) k) k m = _
    rw [h0]
    simp only [pow_const_smul, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  simp only [iterate_contraction_exp hf hline hparity, hexp, mul, Finset.mul_sum, Finset.sum_mul,
    ← List.sum_map_mul_left]
  have hswap : ∀ (F : ℕ → _ → ℂ)
      (L : List (List (W.prod (lineSpace deg)).Point × List (W.prod (lineSpace deg)).Point × ℂ)),
      ∑ k ∈ Finset.range (l'.length + 1), (L.map (F k)).sum =
        (L.map fun p => ∑ k ∈ Finset.range (l'.length + 1), F k p).sum := fun F L => by
    induction L with
    | nil => simp
    | cons p L ih => simp [Finset.sum_add_distrib, ih]
  rw [hswap]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have := (length_and_degree_of_mem_splits hp).1
  rw [← Finset.sum_subset (Finset.range_mono (by omega : p.1.length + 1 ≤ l'.length + 1))
    fun k _ hk => ?_]
  · exact Finset.sum_congr rfl fun k _ => by ring
  · rw [Finset.mem_range] at hk
    simp [pow_apply_of_lt (sourceSquare_nil hsrc) k p.1 (by omega)]

/-- The square of the sources on lists of parameters, from the sources restricted to them. -/
theorem sourceSquare_map (l : List W.Point) :
    sourceSquare q f (l.map (parameterPoint deg W)) = ∑ r, ∑ s, (q⁻¹ r s : ℂ) *
      mul (twist (deg s) fun k : List W.Point =>
          f (linePoint deg W r :: k.map (parameterPoint deg W)))
        (fun k : List W.Point => f (linePoint deg W s :: k.map (parameterPoint deg W))) l := by
  simp only [sourceSquare, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_comp_map (parameterPoint deg W) (fun x => rfl),
    twist_comp_map (parameterPoint deg W) (fun x => rfl)]
  rfl

include hf in
/-- **The average with a quadratic weight**: if `exp (i Q / ħ) g = c exp f`, then `g` is
`c exp (f - i Q / ħ)`, to which Wick's rule applies. -/
theorem eq_smul_exp_of_mul_exp_lineQuadratic (hq : ∀ r s, q r s ≠ 0 → Even (deg r + deg s))
    {c : ℂ} (hg : mul (exp (lineQuadratic deg q (Complex.I / ħ) W)) g = c • exp f) :
    g = c • exp (f - lineQuadratic deg q (Complex.I / ħ) W) := by
  have hh := twist_lineQuadratic (W := W) hq (Complex.I / ħ)
  set h := lineQuadratic deg q (Complex.I / ħ) W
  have hneg : ∀ b, twist b (-h) = -h := fun b => by
    rw [← neg_one_smul ℂ h, twist_smul, hh]
  have h0 : exp (-h + h) = one := by
    rw [neg_add_cancel]
    refine (eq_exp (fun b => by funext l; simp [twist]) (E := one) (by simp [one]) fun x l => ?_).symm
    have e : insertion x (0 : List (W.prod (lineSpace deg)).Point → ℂ) = 0 := rfl
    rw [e, zero_mul']
    simp [one]
  rw [← one_mul' g, ← h0, exp_add hneg hh, mul_assoc', hg, mul_smul', ← exp_add hneg hf,
    neg_add_eq_sub]

end BVBFV
