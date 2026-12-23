/-
The quantum SU(2) invariant at an odd level as a product with the SO(3) invariant.
-/
import Canon.Bridge.Proofs.Export.Invariant.SO3KirbyMelvin
import Canon.Bridge.Proofs.WRT.WittenValueUnique
import Canon.Lemmas.Checks.BracketQuarterTurn
import Canon.Lemmas.Checks.KirbyMelvinFormula
import Canon.Lemmas.WRT.KnotSurgeryTools
import Canon.Lemmas.WRT.OddLevelRoots
import Canon.Lemmas.WRT.SurgeryTransport

/-!
# The splitting of the invariant of Kirby and Melvin at odd levels

For odd `r` a colour `i` on a component of a framed link can be replaced by `r - 2 - i` at the
price of a fourth root of unity, which only depends on the linking matrix and on the parities of the
colours.  So the sum over all colours is the product of a sum over the sublinks with the sum over
the even colours: the `SU(2)` invariant `τ_r` is the product of `τ_3`, or of its conjugate, with the
`SO(3)` invariant.

## Main results

* `Checks.KirbyMelvinSplitting.colouredSum_eq_mul`: the sum over all colours.
* `Checks.KirbyMelvinSplitting.diagramValue_eq_three_mul`: the invariants of a framed diagram.
* `Checks.KirbyMelvinSplitting.isKirbyMelvinValue_iff_eq_mul`: the invariants of a manifold.
-/

noncomputable section

open Complex Finset Function Polynomial WRT
open scoped Manifold ContDiff Matrix Real
open Metric (sphere)

namespace Checks.KirbyMelvinSplitting

open QuarterTurn

section Sum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- A sum over the colours of several components, symmetric under the reflection of each of them
and weighted by the parities, is the sum of the weights times the sum over the even colours. -/
theorem sum_eq_sum_mul_sum_even (hr : Odd r) (T : (ι → ℕ) → ℂ)
    (hT : ∀ j c, j c < r - 1 → T (update j c (r - 2 - j c)) = T j) (g : Finset ι → ℂ) :
    ∑ j ∈ Fintype.piFinset fun _ => range (r - 1), g (univ.filter fun c => Odd (j c)) * T j =
      (∑ s, g s) * ∑ j ∈ Fintype.piFinset fun _ => (range (r - 1)).filter Even, T j := by
  have key : ∀ (S : Finset ι) (j : ι → ℕ), (∀ c, j c < r - 1) →
      T (fun c => if c ∈ S then r - 2 - j c else j c) = T j := fun S j hj => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [← ih, ← hT (fun c => if c ∈ S then r - 2 - j c else j c) a (by simpa [ha] using hj a)]
      refine congrArg T (funext fun c => ?_)
      rcases eq_or_ne c a with rfl | hc
      · simp [ha]
      · simp [hc]
  obtain ⟨N, hN⟩ := hr
  rw [sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun j => (univ.filter fun c => Odd (j c),
      fun c => if Odd (j c) then r - 2 - j c else j c))
    (fun p c => if c ∈ p.1 then r - 2 - p.2 c else p.2 c) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_product, mem_univ, Fintype.mem_piFinset, mem_filter, mem_range, true_and] at hj ⊢
    intro c
    have := hj c
    split_ifs with h
    · rw [Nat.odd_iff] at h
      rw [Nat.even_iff]
      omega
    · exact ⟨this, Nat.not_odd_iff_even.1 h⟩
  · intro p hp
    simp only [mem_product, mem_univ, Fintype.mem_piFinset, mem_filter, mem_range, true_and] at hp ⊢
    intro c
    have := (hp c).1
    split_ifs <;> omega
  · intro j hj
    simp only [Fintype.mem_piFinset, mem_range] at hj
    refine funext fun c => ?_
    have := hj c
    by_cases h : Odd (j c)
    · simp only [mem_filter, mem_univ, true_and, h, if_true]
      omega
    · simp [h]
  · rintro ⟨s, j⟩ hp
    simp only [mem_product, mem_univ, Fintype.mem_piFinset, mem_filter, mem_range, true_and] at hp
    have hodd : ∀ c, Odd (if c ∈ s then r - 2 - j c else j c) ↔ c ∈ s := fun c => by
      have := hp c
      rw [Nat.even_iff] at this
      split_ifs with h
      · simp only [h, iff_true, Nat.odd_iff]
        omega
      · simp only [h, iff_false, Nat.odd_iff]
        omega
    refine Prod.ext (Finset.ext fun c => by simp [hodd]) (funext fun c => ?_)
    have := hp c
    simp only [hodd]
    split_ifs <;> omega
  · intro j hj
    simp only [Fintype.mem_piFinset, mem_range] at hj
    have := key (univ.filter fun c => Odd (j c)) j hj
    simp only [mem_filter, mem_univ, true_and] at this
    rw [this]

end Sum

variable {r n : ℕ} {A u : ℂˣ} {P : Diagram.PD} {o : P.Orientation} {f : P.Component → ℤ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- At a primitive `2r`-th root of unity, `r` odd, the parts of the sum over the colours do not
change when a colour `i` is replaced by `r - 2 - i`. -/
theorem colourTerm_update (hr : Odd r) (h3 : 3 ≤ r) (hA : IsPrimitiveRoot (A : ℂ) (2 * r))
    (hP : P.IsFramedDiagramOfSphere o f L) (j : P.Component → ℕ) (c : P.Component)
    (hc : j c < r - 1) :
    colourTerm P o A f (update j c (r - 2 - j c)) = colourTerm P o A f j := by
  classical
  obtain ⟨M, rfl⟩ := hr
  obtain ⟨K, D, comp, par, e, -, hD, hm, he, hfe⟩ := hP
  obtain ⟨g, hg, hfr⟩ :=
    Canon.SpatialFramedLink.exists_framingNumber_eq_apply K.toPeriodOne L.framing
  have hf : ∀ s, (⟨K.toPeriodOne, g, hg⟩ : Canon.SpatialFramedLink).framingNumber (e s) = f s :=
    fun s => (hfr (e s)).trans (hfe s).symm
  have hreg : ∀ x : ℂ, (((A ^ (2 : ℤ) : ℂˣ) : ℂ) - ((A ^ (-2 : ℤ) : ℂˣ) : ℂ)) * x = 0 → x = 0 :=
    fun x hx => (mul_eq_zero.1 hx).resolve_left fun h => by
      refine hA.pow_ne_one_of_pos_of_lt (l := 4) (by norm_num) (by omega) ?_
      simp [zpow_neg, zpow_ofNat] at h
      field_simp at h
      linear_combination h
  have hA2 : A ^ (2 * (2 * M + 1)) = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, hA.pow_eq_one, Units.val_one])
  let F : Canon.SpatialFramedLink := ⟨K.toPeriodOne, g, hg⟩
  have hval : ∀ k : P.Component → ℕ, colourTerm P o A f k =
      (∏ c, Canon.ProductToSum.circleWeight A (k c)) *
        Canon.Skein.SpaceBracket.threadValue A F.toFramedLink
          fun i : Fin n => Chebyshev.S ℂ (k (e.symm i) : ℤ) := fun k => by
    have h := multiBracketAt_twisted_eq_threadValue A hm hD e he hf (ι := Unit)
      (fun _ _ => 1) fun i _ => k (e.symm i)
    simp only [univ_unique, sum_singleton, Equiv.symm_apply_apply, one_mul, one_smul] at h
    rw [LinkPoly.multiBracketAt_C_mul] at h
    rw [← h, colourTerm, prod_mul_distrib, mul_assoc]
    rfl
  have hr : ((2 * M + 1 - 2 - j c : ℕ) : ℤ) = 2 * (M : ℤ) - 1 - j c := by omega
  rw [hval, hval]
  congr 1
  · refine prod_congr rfl fun a _ => ?_
    rcases eq_or_ne a c with rfl | h
    · rw [update_self, hr]
      exact Canon.ProductToSum.circleWeight_reflect hreg hA2 _
    · rw [update_of_ne h]
  · let Q : Fin n → ℂ[X] := fun i => Chebyshev.S ℂ (j (e.symm i) : ℤ)
    have h := Canon.Skein.SpaceBracket.threadValue_colour_reflect (by omega) hA F.toFramedLink (e c)
      Q (j c)
    have h1 : (fun i : Fin n => Chebyshev.S ℂ (update j c (2 * M + 1 - 2 - j c) (e.symm i) : ℤ)) =
        update Q (e c) (Chebyshev.S ℂ (2 * (M : ℤ) - 1 - j c)) := funext fun i => by
      rcases eq_or_ne i (e c) with rfl | hi
      · rw [e.symm_apply_apply, update_self, update_self, hr]
      · rw [update_of_ne hi, update_of_ne fun h => hi (e.symm_apply_eq.1 h)]
    have h2 : update Q (e c) (Chebyshev.S ℂ (j c : ℤ)) = Q := by
      rw [update_eq_self_iff]
      simp [Q]
    exact (congrArg _ h1).trans (h.trans (congrArg _ h2))

/-- The sum of the powers of `v` by the self-linking numbers of the sublinks of a framed diagram. -/
def sublinkSum (P : Diagram.PD) (o : P.Orientation) (f : P.Component → ℤ) (v : ℂˣ) : ℂ :=
  ∑ S : Finset P.Component, ((v ^ ∑ a ∈ S, ∑ b ∈ S, framedLinkingMatrix P o f a b : ℂˣ) : ℂ)

/-- **The sum over all colours splits.**  At `u A`, with `A` a primitive `2r`-th root of unity for
`r` odd and `u ^ 2 = -1`, it is the product of the sum over the sublinks with the sum over the even
colours. -/
theorem colouredSum_eq_mul (hr : Odd r) (h3 : 3 ≤ r) (hA : IsPrimitiveRoot (A : ℂ) (2 * r))
    (hu : u ^ 2 = -1) (hP : P.IsFramedDiagramOfSphere o f L) :
    colouredSum (u * A) (range (r - 1)) P o f =
      sublinkSum P o f u⁻¹ * colouredSum (u * A) (levelColours r) P o f := by
  classical
  have hB := isSymm_framedLinkingMatrix P o f
  have hpow : ∀ (j : P.Component → ℕ) (S : Finset P.Component), (∀ c, Odd (j c) ↔ c ∈ S) →
      u ^ (-((fun i => (j i : ℤ)) ⬝ᵥ framedLinkingMatrix P o f *ᵥ fun i => (j i : ℤ))) =
        u⁻¹ ^ ∑ a ∈ S, ∑ b ∈ S, framedLinkingMatrix P o f a b := fun j S hS => by
    have h : (fun i => if i ∈ S then (1 : ℤ) else 0) ⬝ᵥ framedLinkingMatrix P o f *ᵥ
        (fun i => if i ∈ S then (1 : ℤ) else 0) =
          ∑ a ∈ S, ∑ b ∈ S, framedLinkingMatrix P o f a b := by
      simp [dotProduct, Matrix.mulVec]
    rw [inv_zpow', ← h]
    refine zpow_eq_of_dvd hu ?_
    rw [neg_sub_neg]
    refine four_dvd_sub hB fun i => ?_
    split_ifs with h
    · have := Nat.odd_iff.1 ((hS i).2 h)
      omega
    · have := Nat.even_iff.1 (Nat.not_odd_iff_even.1 (mt (hS i).1 h))
      omega
  rw [colouredSum_eq_sum, colouredSum_eq_sum, levelColours_of_odd hr]
  have h := sum_eq_sum_mul_sum_even hr (colourTerm P o A f)
    (fun j c => colourTerm_update hr h3 hA hP j c)
    fun S => ((u⁻¹ ^ ∑ a ∈ S, ∑ b ∈ S, framedLinkingMatrix P o f a b : ℂˣ) : ℂ)
  refine Eq.trans (sum_congr rfl fun j _ => ?_)
    (h.trans (congrArg _ (sum_congr rfl fun j hj => ?_)))
  · rw [colourTerm_mul P o hu, hpow j (univ.filter fun c => Odd (j c)) fun c => by simp]
  · rw [colourTerm_mul P o hu, hpow j ∅ fun c => ?_]
    · simp
    · have := (mem_filter.1 (Fintype.mem_piFinset.1 hj c)).2
      simpa using this

/-- The fourth root of unity that takes `-exp (π i / (2 r))`, for `r` odd, to a root of order
`2 r`. -/
def quarter (r : ℕ) : ℂˣ :=
  if r % 4 = 3 then Units.mk0 I I_ne_zero else -Units.mk0 I I_ne_zero

/-- Its square is `-1`. -/
theorem quarter_sq (r : ℕ) : quarter r ^ 2 = -1 := by
  refine Units.ext ?_
  unfold quarter
  split_ifs <;> simp

/-- It takes `-exp (π i / (2 r))`, for `r` odd, to a root of order `2 r`. -/
theorem isPrimitiveRoot_quarter_mul (hr : Odd r) :
    IsPrimitiveRoot ((quarter r * wittenRoot r : ℂˣ) : ℂ) (2 * r) := by
  have h0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.pos.ne'
  have key : ∀ m k : ℕ, Odd m → 2 * m = (2 * k + 1) * r + 1 →
      IsPrimitiveRoot (I ^ (2 * k + 1) * cexp (π * I / (2 * r))) (2 * r) := fun m k hm h => by
    have hz : (2 * m : ℤ) = (2 * k + 1) * r + 1 := by exact_mod_cast h
    have hmr : m.Coprime r :=
      Nat.isCoprime_iff_coprime.1 ⟨2, -(2 * k + 1), by linear_combination hz⟩
    have := Complex.isPrimitiveRoot_exp_of_coprime m (2 * r) (by have := hr.pos; omega)
      (Nat.Coprime.mul_right (Nat.coprime_two_right.2 hm) hmr)
    convert this using 1
    have hI : I ^ (2 * k + 1) = cexp ((2 * k + 1 : ℕ) * (π / 2 * I)) := by
      rw [Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
    rw [hI, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    linear_combination -(by exact_mod_cast h : (2 * m : ℂ) = (2 * k + 1) * r + 1)
  have hw : ((wittenRoot r : ℂˣ) : ℂ) = -cexp (π * I / (2 * r)) := rfl
  obtain ⟨t, ht⟩ := hr
  rw [Units.val_mul, hw, quarter]
  split_ifs with h
  · convert key ((3 * r + 1) / 2) 1 (by rw [Nat.odd_iff]; omega) (by omega) using 1
    rw [Units.val_mk0, show 2 * 1 + 1 = 2 + 1 by rfl, pow_succ, I_sq]
    ring
  · convert key ((r + 1) / 2) 0 (by rw [Nat.odd_iff]; omega) (by omega) using 1
    rw [Units.val_neg, Units.val_mk0]
    ring

/-- The sum over all colours at `-exp (π i / (2 r))`, `r` odd. -/
theorem colouredSum_wittenRoot (hr : Odd r) (h3 : 3 ≤ r) (hP : P.IsFramedDiagramOfSphere o f L) :
    colouredSum (wittenRoot r) (range (r - 1)) P o f =
      sublinkSum P o f (quarter r) * colouredSum (wittenRoot r) (levelColours r) P o f := by
  have h := colouredSum_eq_mul (u := (quarter r)⁻¹) hr h3 (isPrimitiveRoot_quarter_mul hr)
    (by rw [inv_pow, quarter_sq, inv_neg, inv_one]) hP
  rwa [inv_mul_cancel_left, inv_inv] at h

/-- The sum over all colours of the unknot with framing `p`. -/
theorem colouredStabilizer_wittenRoot (hr : Odd r) (h3 : 3 ≤ r) (p : ℤ) :
    colouredStabilizer (wittenRoot r) (range (r - 1)) p =
      (1 + ((quarter r ^ p : ℂˣ) : ℂ)) * colouredStabilizer (wittenRoot r) (levelColours r) p := by
  have hD : LinkPoly.roundCircle.IsFramedDiagramOfSphere LinkPoly.roundCircleOrientation
      (fun _ => p) ⟨(Knot.unlink 1).toSphere, fun _ => p⟩ :=
    Diagram.PD.isFramedDiagramOfSphere_unknot p _
  rw [← colouredSum_roundCircle _ _ LinkPoly.roundCircleOrientation,
    ← colouredSum_roundCircle _ _ LinkPoly.roundCircleOrientation, colouredSum_wittenRoot hr h3 hD]
  congr 1
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1
    (card_component_of_numCrossings_eq_zero LinkPoly.roundCircle rfl)
  have hS : (univ : Finset (Finset LinkPoly.roundCircle.Component)) = {∅, {default}} := by
    rw [← powerset_univ, univ_unique]
    rfl
  rw [sublinkSum, hS, sum_pair (singleton_ne_empty _).symm]
  simp [framedLinkingMatrix]

/-- At `-exp (π i / (2 r))` the constant `η` is `√2` times `√(2/r) sin (π/r)`. -/
theorem eta_wittenRoot (h3 : 3 ≤ r) :
    eta r (wittenRoot r) = (√2 : ℂ) * ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) := by
  have hsq : ((wittenRoot r : ℂˣ) : ℂ) ^ 2 = cexp (π / r * I) :=
    (neg_exp_sq r).trans (congrArg _ (by ring))
  have h0 : (0 : ℝ) < r := by positivity
  have h2 : (√2 : ℝ) * √(2 / r) * √r = 2 := by
    rw [mul_assoc, ← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ h0.ne',
      Real.mul_self_sqrt (by norm_num)]
  have h2' : (√2 : ℂ) * (√(2 / r) : ℝ) * (√r : ℝ) = 2 := by exact_mod_cast h2
  have hs : ((√r : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 h0).ne'
  have he : cexp (π / r * I) - cexp (-(π / r * I)) = 2 * I * Complex.sin (π / r) := by
    rw [Complex.sin, neg_mul]
    linear_combination (cexp (π / r * I) - cexp (-(π / r * I))) * I_sq
  rw [WRT.eta, Units.val_inv_eq_inv_val, inv_pow, hsq, ← Complex.exp_neg, he]
  push_cast
  field_simp
  linear_combination -Complex.sin (π / r) * h2'

/-- **The invariant splits on every framed diagram**: at an odd level it is the product of a number
that only depends on the linking matrix with the SO(3) invariant. -/
theorem diagramValue_eq_mul (hr : Odd r) (h3 : 3 ≤ r) (hP : P.IsFramedDiagramOfSphere o f L) :
    IsKirbyMelvinValue.diagramValue r P o f =
      ((√2 : ℂ)⁻¹ ^ Fintype.card P.Component * ((√2 : ℂ) / (1 + quarter r)) ^
        ((framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).signature *
          sublinkSum P o f (quarter r)) *
        Export.IsSO3KirbyMelvinValue.diagramValue r (wittenRoot r) P o f := by
  have h1 := KirbyMelvinFormula.mul_colouredStabilizer_one (r := r) (by omega)
  have h2 := eta_sq_mul_colouredStabilizer_one_mul_neg_one hr h3 (wittenRoot r)
    (Or.inr (isPrimitiveRoot_neg_exp (by omega)))
  have he := eta_wittenRoot h3
  rw [colouredStabilizer_wittenRoot hr h3, zpow_one] at h1
  have hs : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  rw [KirbyMelvinFormula.diagramValue_eq (by omega), colouredSum_wittenRoot hr h3 hP,
    Export.IsSO3KirbyMelvinValue.diagramValue]
  generalize cexp (-(3 * π * I * ((r : ℂ) - 2) / (4 * r))) = c at h1 ⊢
  generalize ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) = b at h1 he ⊢
  generalize colouredStabilizer (wittenRoot r) (levelColours r) 1 = x at h1 h2
  generalize colouredStabilizer (wittenRoot r) (levelColours r) (-1) = y at h2 ⊢
  have hq : (1 + quarter r : ℂ) ≠ 0 := fun h => by simp [h] at h1
  have hc : c = (√2 : ℂ) / (1 + quarter r) * (WRT.eta r (wittenRoot r) * y) := by
    have hbx : b * x ≠ 0 := fun h => one_ne_zero (α := ℂ) (by
      linear_combination (c * (1 + quarter r)) * h - h1)
    rw [div_mul_eq_mul_div, eq_div_iff hq]
    refine mul_left_cancel₀ hbx ?_
    rw [he] at h2 ⊢
    linear_combination h1 - h2
  rw [hc, he, mul_zpow, mul_pow (√2 : ℂ), inv_pow]
  field_simp

/-- The SO(3) invariant of level three is `1` on every diagram. -/
theorem so3DiagramValue_three (P : Diagram.PD) (o : P.Orientation) (f : P.Component → ℤ) :
    Export.IsSO3KirbyMelvinValue.diagramValue 3 (wittenRoot 3) P o f = 1 := by
  have h : levelColours 3 = range 1 := by decide
  have he : WRT.eta 3 (wittenRoot 3) = 1 := by
    have h1 : √2 * (√(2 / (3 : ℕ)) * Real.sin (π / (3 : ℕ))) = 1 := by
      rw [Nat.cast_ofNat, Real.sin_pi_div_three, ← mul_assoc, ← Real.sqrt_mul (by norm_num),
        ← mul_div_assoc, ← Real.sqrt_mul (by norm_num),
        show (2 * (2 / 3) * 3 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        div_self two_ne_zero]
    rw [eta_wittenRoot le_rfl]
    exact_mod_cast h1
  have hs : colouredStabilizer (wittenRoot 3) (range 1) (-1) = 1 := by
    simp [colouredStabilizer, twistedColor, twistFactor]
  rw [Export.IsSO3KirbyMelvinValue.diagramValue, h, he, hs, colouredSum_range_one]
  simp

/-- **The splitting on a framed diagram.**  For odd `r` the invariant of level `r` is the product of
that of level three, or of its conjugate, with the SO(3) invariant. -/
theorem diagramValue_eq_three_mul (hr : Odd r) (h3 : 3 ≤ r) (hP : P.IsFramedDiagramOfSphere o f L) :
    IsKirbyMelvinValue.diagramValue r P o f =
      (if r % 4 = 3 then IsKirbyMelvinValue.diagramValue 3 P o f
        else starRingEnd ℂ (IsKirbyMelvinValue.diagramValue 3 P o f)) *
          Export.IsSO3KirbyMelvinValue.diagramValue r (wittenRoot r) P o f := by
  have h := diagramValue_eq_mul (by decide : Odd 3) le_rfl hP
  rw [so3DiagramValue_three, mul_one] at h
  rw [diagramValue_eq_mul hr h3 hP]
  congr 1
  split_ifs with hr4
  · rw [h, quarter, if_pos hr4]
    rfl
  · have h4 : quarter 3 = Units.mk0 I I_ne_zero := rfl
    rw [h, quarter, if_neg hr4, h4]
    simp only [sublinkSum, map_mul, map_pow, map_zpow₀, map_div₀, map_inv₀, map_sum, map_add,
      map_one, conj_ofReal, Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_mk0, conj_I]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {oM : Manifold.Orientation J M} {s t z : ℂ}

/-- A value of the SO(3) invariant of a connected manifold is the number of a surgery diagram. -/
theorem exists_isSurgeryDiagram [ConnectedSpace M] {a : ℂˣ}
    (h : Export.IsSO3KirbyMelvinValue r a M oM z) :
    ∃ (P : Diagram.PD) (o : P.Orientation) (f : P.Component → ℤ), IsSurgeryDiagram P o f M oM ∧
      z = Export.IsSO3KirbyMelvinValue.diagramValue r a P o f := by
  obtain ⟨-, k, U, w, hU, hcov, hw, rfl⟩ := h
  obtain rfl : k = 1 := by
    rw [Export.SO3Colours.card_eq_of_components hU hcov]
    exact Nat.card_unique
  obtain ⟨P, o, f, ⟨n, L, hL, hS⟩, hz⟩ := hw 0
  have hmem : ∀ x : M, x ∈ U 0 := fun x => by
    obtain ⟨i, hi, -⟩ := hcov x
    rwa [Subsingleton.elim i 0] at hi
  let φ : U 0 ≃ₜ M :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, hmem x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  refine ⟨P, o, f, ⟨n, L, hL, hS.of_homeomorph φ contMDiff_subtype_val
    (oM.restrictOpens_preserves (U 0))⟩, ?_⟩
  rw [← hz, Fin.prod_univ_one]

/-- **The two invariants of Kirby and Melvin.**  Let `r` be odd.  The invariant of level `r` of a
closed connected oriented 3-manifold at `exp (2 π i / r)` is the product of its invariant of level
three, or of the conjugate number when `r` is `1` modulo four, with its SO(3) invariant. -/
theorem isKirbyMelvinValue_iff_eq_mul [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold J M] (ht : IsKirbyMelvinValue 3 M oM t)
    (hz : Export.IsSO3KirbyMelvinValue r (wittenRoot r) M oM z) :
    IsKirbyMelvinValue r M oM s ↔ s = (if r % 4 = 3 then t else starRingEnd ℂ t) * z := by
  obtain ⟨⟨h3, hr, -⟩, -⟩ := id hz
  have : ConnectedSpace M := by
    obtain ⟨-, -, -, -, ⟨n, L, -, hS⟩, -⟩ := ht
    exact hS.connectedSpace
  obtain ⟨P, o, f, hP, rfl⟩ := exists_isSurgeryDiagram hz
  obtain rfl := ht.unique ⟨le_rfl, P, o, f, hP, rfl⟩
  have h : IsKirbyMelvinValue r M oM _ := ⟨h3, P, o, f, hP, rfl⟩
  obtain ⟨n, L, hL, -⟩ := hP
  rw [diagramValue_eq_three_mul hr h3 hL] at h
  exact ⟨fun hs => hs.unique h, fun hs => hs ▸ h⟩

end Checks.KirbyMelvinSplitting
