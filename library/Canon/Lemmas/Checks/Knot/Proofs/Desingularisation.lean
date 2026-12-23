/-
The desingularisation of a front, and the Thurston–Bennequin number read off it.
-/
import Canon.Knot.Legendrian.Proofs
import Canon.Lemmas.Checks.GenericFront.Fronts

/-!
# The desingularisation of a front

Ng turns the front of a Legendrian link into a link diagram, its desingularisation: the cusps are
smoothed, and every double point becomes a crossing in which the strand of more negative slope
passes over.  The Thurston–Bennequin number is the writhe of this diagram minus half the number of
cusps.

## Main definition

* `Checks.Desingularisation.IsDesingularisation`: a plane diagram is a desingularisation of a front.

## Main results

* `Checks.Desingularisation.exists_isDesingularisation`: every generic front has one, and it is a
  diagram of the link.
* `Checks.Desingularisation.IsDesingularisation.writhe_eq`: its writhe is the signed count of the
  double points of the front.
* `Checks.Desingularisation.isThurstonBennequinNumber_iff`: the Thurston–Bennequin number in these
  terms.
-/

open scoped Manifold ContDiff Topology
open Diagram (PlaneDiagram SameParam planeDet vertProj)
open Filter Set

noncomputable section

namespace Checks.Desingularisation

open GenericFront

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Near every parameter the front stays injective when its height is moved in the direction of
`x' y'`, by amounts that may differ from point to point. -/
theorem exists_nhds_injective (hL : L.HasGenericFront) (i : Fin n) (τ : ℝ) :
    ∃ U ∈ 𝓝 τ, ∀ s ∈ U, ∀ t ∈ U, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → L i s 0 = L i t 0 →
      L i s 2 + a * (deriv (L i) s 0 * deriv (L i) s 1) =
        L i t 2 + b * (deriv (L i) t 0 * deriv (L i) t 1) → s = t := by
  -- between two parameters with the same `x` there is a zero of `x'`
  have hrolle : ∀ {s t : ℝ}, s < t → L i s 0 = L i t 0 → ∃ c ∈ Ioo s t, deriv (L i) c 0 = 0 :=
    fun hlt hx => exists_hasDerivAt_eq_zero hlt (L.contDiff_apply i 0).continuous.continuousOn hx
      fun v _ => L.hasDerivAt_apply i 0 v
  by_cases h0 : deriv (L i) τ 0 = 0
  swap
  · obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff_ball.1
      ((L.contDiff_deriv_apply i 0).continuous.continuousAt.eventually_ne h0)
    refine ⟨Metric.ball τ δ, Metric.ball_mem_nhds _ hδ, fun s hs t ht a b _ _ hx _ => ?_⟩
    by_contra hst
    rw [Real.ball_eq_Ioo] at hs ht hgood
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · obtain ⟨c, hc, h⟩ := hrolle hlt hx
      exact hgood c ⟨hs.1.trans hc.1, hc.2.trans ht.2⟩ h
    · obtain ⟨c, hc, h⟩ := hrolle hgt hx.symm
      exact hgood c ⟨ht.1.trans hc.1, hc.2.trans hs.2⟩ h
  have hb := Knot.Link.deriv_apply_one_ne_zero hL.1 h0
  have ha := hL.2.1 i τ h0
  obtain ⟨V, hV, hinj⟩ := Knot.Link.exists_nhds_frontHeight_injective hL.1 hL.2.1 i τ
  have hA : ∀ᶠ u in 𝓝 τ,
      0 < deriv (fun u => deriv (L i) u 0) τ * deriv (fun u => deriv (L i) u 0) u :=
    continuousAt_const.eventually_lt
      (continuousAt_const.mul (L.continuous_deriv_deriv_apply i 0).continuousAt)
      (mul_self_pos.2 ha)
  have hB : ∀ᶠ u in 𝓝 τ, 0 < deriv (L i) τ 1 * deriv (L i) u 1 :=
    continuousAt_const.eventually_lt
      (continuousAt_const.mul (L.contDiff_deriv_apply i 1).continuous.continuousAt)
      (mul_self_pos.2 hb)
  obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff_ball.1 ((hA.and hB).and hV)
  -- `x'` has the single zero `τ` near `τ`, and changes sign there
  have hmono : StrictMonoOn (fun u => deriv (fun u => deriv (L i) u 0) τ * deriv (L i) u 0)
      (Metric.ball τ δ) := by
    refine strictMonoOn_of_deriv_pos (convex_ball _ _)
      ((L.contDiff_deriv_apply i 0).continuous.const_mul _).continuousOn fun u hu => ?_
    rw [((L.hasDerivAt_deriv_apply i 0 u).const_mul _).deriv]
    exact (hgood u (interior_subset hu)).1.1
  have hτ : τ ∈ Metric.ball τ δ := Metric.mem_ball_self hδ
  have key : ∀ s ∈ Metric.ball τ δ, ∀ t ∈ Metric.ball τ δ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → s < t →
      L i s 0 = L i t 0 → L i s 2 + a * (deriv (L i) s 0 * deriv (L i) s 1) ≠
        L i t 2 + b * (deriv (L i) t 0 * deriv (L i) t 1) := by
    intro s hs t ht a b ha' hb' hlt hx he
    obtain ⟨c, hc, h⟩ := hrolle hlt hx
    have hcb : c ∈ Metric.ball τ δ := by
      rw [Real.ball_eq_Ioo] at hs ht ⊢
      exact ⟨hs.1.trans hc.1, hc.2.trans ht.2⟩
    obtain rfl : c = τ := hmono.injOn hcb hτ (by simp [h, h0])
    have h1 := hmono hs hτ hc.1
    have h2 := hmono hτ ht hc.2
    simp only [h0, mul_zero] at h1 h2
    have hs1 := (hgood s hs).1.2
    have ht1 := (hgood t ht).1.2
    have m1 := mul_neg_of_neg_of_pos h1 hs1
    have m2 := mul_pos h2 ht1
    have hne : ∀ ε : ℝ, 0 ≤ ε → L.frontHeight ε i s ≠ L.frontHeight ε i t := fun ε hε h =>
      hlt.ne (hinj ε hε s (hgood s hs).2 t (hgood t ht).2 hx h)
    set κ := deriv (fun u => deriv (L i) u 0) c * deriv (L i) c 1 with hκ
    set m := deriv (L i) s 0 * deriv (L i) s 1 with hm
    set m' := deriv (L i) t 0 * deriv (L i) t 1 with hm'
    have hκ0 : κ ≠ 0 := mul_ne_zero ha hb
    have m1' : κ * m < 0 := by rw [hκ, hm]; linarith
    have m2' : 0 < κ * m' := by rw [hκ, hm']; linarith
    have hA' : 0 < κ * (L i t 2 - L i s 2) := by
      by_contra hcon
      have hpos : 0 < κ * (m' - m) := by linarith
      have hd : m' - m ≠ 0 := fun h => by rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
      refine hne (-(κ * (L i t 2 - L i s 2)) / (κ * (m' - m)))
        (div_nonneg (by linarith) hpos.le) ?_
      unfold Knot.Link.frontHeight
      rw [← hm, ← hm']
      field_simp
      ring
    have : 0 < κ * (L i t 2 + b * m' - (L i s 2 + a * m)) := by nlinarith
    rw [he, sub_self, mul_zero] at this
    exact lt_irrefl _ this
  refine ⟨Metric.ball τ δ, Metric.ball_mem_nhds _ hδ, fun s hs t ht a b ha' hb' hx he => ?_⟩
  rcases lt_trichotomy s t with h | h | h
  · exact absurd he (key s hs t ht a b ha' hb' h hx)
  · exact h
  · exact absurd he.symm (key t ht s hs b a hb' ha' h hx.symm)

/-- For small `η > 0` a front whose heights are moved in this way by at most `η` has no new double
point, and its double points are far from the cusps. -/
theorem eventually_apart (hL : L.HasGenericFront) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ∀ i j s t, ∀ a b : ℝ, 0 ≤ a → a ≤ η → 0 ≤ b → b ≤ η →
      ¬ SameParam i j s t → L i s 0 = L j t 0 →
      L i s 2 + a * (deriv (L i) s 0 * deriv (L i) s 1) =
        L j t 2 + b * (deriv (L j) t 0 * deriv (L j) t 1) →
      η < |deriv (L i) s 0| ∧ η < |deriv (L j) t 0| := by
  have hev : ∀ i j, ∀ᶠ η in 𝓝 (0 : ℝ), ∀ p ∈ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi),
      ∀ a b : ℝ, 0 ≤ a → a ≤ η → 0 ≤ b → b ≤ η → ¬ SameParam i j p.1 p.2 →
      L i p.1 0 = L j p.2 0 →
      L i p.1 2 + a * (deriv (L i) p.1 0 * deriv (L i) p.1 1) =
        L j p.2 2 + b * (deriv (L j) p.2 0 * deriv (L j) p.2 1) →
      η < |deriv (L i) p.1 0| ∧ η < |deriv (L j) p.2 0| := by
    intro i j
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun p _ => ?_
    by_cases hsp : SameParam i j p.1 p.2
    · obtain ⟨rfl, k, hk⟩ := hsp
      obtain ⟨U, hU, hinj⟩ := exists_nhds_injective hL i p.1
      have h1 : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.1) (𝓝 (0, p)) (𝓝 p.1) :=
        (continuous_fst.comp continuous_snd).tendsto _
      have h2 : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.2 + k * (2 * Real.pi)) (𝓝 (0, p)) (𝓝 p.1) := by
        have h : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 + k * (2 * Real.pi) := by fun_prop
        have hs : p.2 + k * (2 * Real.pi) = p.1 := by linarith
        simpa only [hs] using h.tendsto (0, p)
      filter_upwards [h1 hU, h2 hU] with q hq1 hq2 a b ha _ hb _ hne hx he
      refine absurd ⟨rfl, k, ?_⟩ hne
      have hper : L i (q.2.2 + k * (2 * Real.pi)) = L i q.2.2 := (L.periodic i).int_mul k _
      have hper' : deriv (L i) (q.2.2 + k * (2 * Real.pi)) = deriv (L i) q.2.2 :=
        (L.periodic_deriv i).int_mul k _
      have hs : q.2.1 = q.2.2 + k * (2 * Real.pi) :=
        hinj _ hq1 _ hq2 a b ha hb (by rw [hper, hx]) (by rw [hper, hper', he])
      linarith
    have hx : ∀ l (c : Fin 3) {f : ℝ × ℝ × ℝ → ℝ}, Continuous f → Continuous fun q => L l (f q) c :=
      fun l c _ hf => (L.contDiff_apply l c).continuous.comp hf
    have hd : ∀ l (c : Fin 3) {f : ℝ × ℝ × ℝ → ℝ}, Continuous f →
        Continuous fun q => deriv (L l) (f q) c :=
      fun l c _ hf => (L.contDiff_deriv_apply l c).continuous.comp hf
    have c1 : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := by fun_prop
    have c2 : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := by fun_prop
    by_cases hx0 : L i p.1 0 = L j p.2 0
    swap
    · filter_upwards [(isOpen_ne_fun (hx i 0 c1) (hx j 0 c2)).mem_nhds (x := (0, p)) hx0]
        with q hq _ _ _ _ _ _ _ hx' _
      exact absurd hx' hq
    by_cases hz0 : L i p.1 2 = L j p.2 2
    swap
    · have hc : Continuous fun q : ℝ × ℝ × ℝ =>
          q.1 * (|deriv (L i) q.2.1 0 * deriv (L i) q.2.1 1| +
            |deriv (L j) q.2.2 0 * deriv (L j) q.2.2 1|) :=
        continuous_fst.mul ((((hd i 0 c1).mul (hd i 1 c1)).abs).add
          ((hd j 0 c2).mul (hd j 1 c2)).abs)
      filter_upwards [(isOpen_lt hc ((hx i 2 c1).sub (hx j 2 c2)).abs).mem_nhds (x := (0, p)) (by
        show (0 : ℝ) * _ < |L i p.1 2 - L j p.2 2|
        rw [zero_mul]
        exact abs_pos.2 (sub_ne_zero.2 hz0))] with q hq a b ha haη hb hbη _ _ he
      refine absurd hq (not_lt.2 ?_)
      have e : L i q.2.1 2 - L j q.2.2 2 = b * (deriv (L j) q.2.2 0 * deriv (L j) q.2.2 1) -
          a * (deriv (L i) q.2.1 0 * deriv (L i) q.2.1 1) := by linarith
      rw [Pi.sub_apply, e, mul_add]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul b, abs_mul a, abs_of_nonneg ha, abs_of_nonneg hb, add_comm]
      exact add_le_add (mul_le_mul_of_nonneg_right haη (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hbη (abs_nonneg _))
    have hi := hL.2.2.1 i j p.1 p.2 hx0 hz0 hsp
    have hj := hL.2.2.1 j i p.2 p.1 hx0.symm hz0.symm fun h => hsp h.symm
    filter_upwards [(isOpen_lt continuous_fst (hd i 0 c1).abs).mem_nhds (x := (0, p))
      (abs_pos.2 hi), (isOpen_lt continuous_fst (hd j 0 c2).abs).mem_nhds (x := (0, p))
      (abs_pos.2 hj)] with q h1 h2 _ _ _ _ _ _ _ _ _
    exact ⟨h1, h2⟩
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (hev i)] with η hη i j
  refine Knot.Link.forall_of_forall_mem_Icc (fun s t => ?_) (fun s t => ?_)
    fun s hs t ht => hη i j (s, t) ⟨hs, ht⟩
  · have h : SameParam i j (s + 2 * Real.pi) t ↔ SameParam i j s t :=
      ⟨fun ⟨e, k, hk⟩ => ⟨e, k - 1, by push_cast; linarith⟩,
        fun ⟨e, k, hk⟩ => ⟨e, k + 1, by push_cast; linarith⟩⟩
    simp only [h, L.periodic i s, L.periodic_deriv i s]
  · have h : SameParam i j s (t + 2 * Real.pi) ↔ SameParam i j s t :=
      ⟨fun ⟨e, k, hk⟩ => ⟨e, k + 1, by push_cast; linarith⟩,
        fun ⟨e, k, hk⟩ => ⟨e, k - 1, by push_cast; linarith⟩⟩
    simp only [h, L.periodic j t, L.periodic_deriv j t]

variable (L) in
/-- Where `x'` is small, a cusp is near. -/
theorem eventually_near {r : ℝ} (hr : 0 < r) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ∀ i t, |deriv (L i) t 0| ≤ η → ∃ τ, deriv (L i) τ 0 = 0 ∧ |t - τ| < r := by
  have hev : ∀ i, ∀ᶠ η in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 (2 * Real.pi), |deriv (L i) t 0| ≤ η →
      ∃ τ, deriv (L i) τ 0 = 0 ∧ |t - τ| < r := by
    intro i
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hd : Continuous fun q : ℝ × ℝ => |deriv (L i) q.2 0| :=
      ((L.contDiff_deriv_apply i 0).continuous.comp continuous_snd).abs
    by_cases h0 : deriv (L i) t 0 = 0
    · have hc : Continuous fun q : ℝ × ℝ => |q.2 - t| := by fun_prop
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds (x := ((0 : ℝ), t))
        (show |t - t| < r by simpa using hr)] with q hq _
      exact ⟨t, h0, hq⟩
    · filter_upwards [(isOpen_lt continuous_fst hd).mem_nhds (x := ((0 : ℝ), t)) (abs_pos.2 h0)]
        with q hq h
      exact absurd hq (not_lt.2 h)
  filter_upwards [eventually_all.2 hev] with η hη i t ht
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨τ, h1, h2⟩ := hη i (toIcoMod hp 0 t)
    (Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico hp 0 t))
    (by rwa [toIcoMod, (L.periodic_deriv i).sub_zsmul_eq])
  refine ⟨τ + toIcoDiv hp 0 t • (2 * Real.pi), by rwa [(L.periodic_deriv i).zsmul], ?_⟩
  rw [toIcoMod] at h2
  rwa [← sub_sub, sub_right_comm]

variable (L) in
/-- The slope `dz/dx` of a branch of the front. -/
def slope (i : Fin n) (t : ℝ) : ℝ := deriv (front L i) t 1 / deriv (front L i) t 0

variable (L) in
/-- The cusps of the front: the parameters at which its velocity vanishes. -/
def IsCusp (i : Fin n) (t : ℝ) : Prop := deriv (front L i) t = 0

variable (L) in
/-- The plane diagram `D` is a **desingularisation** of the front of `L`: at the cusps the front is
smoothed, and each double point becomes a crossing in which the strand of more negative slope
passes over.  The cusps are smoothed on the arcs of the parameters nearer than `r` to a cusp; no
double point of the front or of the diagram lies there. -/
structure IsDesingularisation (r : ℝ) (D : PlaneDiagram n) : Prop where
  /-- Away from the cusps the diagram is the front. -/
  eq_front : ∀ i t, (∀ τ, IsCusp L i τ → r ≤ |t - τ|) → D i t = front L i t
  /-- The arcs around the cusps meet no other arc, before and after the smoothing. -/
  lt_abs_sub : ∀ i j s t, D i s = D j t ∨ front L i s = front L j t → ¬ SameParam i j s t →
    ∀ τ, IsCusp L i τ → r < |s - τ|
  /-- The strand of more negative slope passes over. -/
  slope_lt : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t → D.IsOver i s →
    slope L i s < slope L j t

/-- The cusps of the front of a Legendrian link are the zeros of `x'`. -/
theorem isCusp_iff (hL : L.IsLegendrian) {i : Fin n} {t : ℝ} :
    IsCusp L i t ↔ deriv (L i) t 0 = 0 :=
  deriv_front_eq_zero_iff hL

/-- The slope of the front of a Legendrian link is `y`. -/
theorem slope_eq (hL : L.IsLegendrian) {i : Fin n} {t : ℝ} (h : deriv (L i) t 0 ≠ 0) :
    slope L i t = L i t 1 := by
  rw [slope, deriv_front]
  simp [hL i t, h]

/-- Near a parameter far from the cusps the diagram is the front. -/
theorem IsDesingularisation.eventuallyEq {r : ℝ} {D : PlaneDiagram n} (hL : L.IsLegendrian)
    (hD : IsDesingularisation L r D) {i : Fin n} {s : ℝ} (hs : ∀ τ, IsCusp L i τ → r < |s - τ|) :
    D i =ᶠ[𝓝 s] front L i := by
  have hC : IsClosed {τ | IsCusp L i τ} := by
    simp only [isCusp_iff hL]
    exact isClosed_eq (L.contDiff_deriv_apply i 0).continuous continuous_const
  rcases eq_empty_or_nonempty {τ | IsCusp L i τ} with he | hne
  · exact Eventually.of_forall fun u => hD.eq_front i u fun τ hτ =>
      absurd (show τ ∈ {τ | IsCusp L i τ} from hτ) (he ▸ notMem_empty τ)
  · obtain ⟨τ₀, hτ₀, h⟩ := hC.exists_infDist_eq_dist hne s
    have h0 : r < Metric.infDist s {τ | IsCusp L i τ} := by
      rw [h, Real.dist_eq]
      exact hs τ₀ hτ₀
    filter_upwards [(Metric.continuous_infDist_pt _).continuousAt.eventually_const_lt h0]
      with u hu
    exact hD.eq_front i u fun τ hτ =>
      hu.le.trans ((Metric.infDist_le_dist_of_mem (show τ ∈ {τ | IsCusp L i τ} from hτ)).trans_eq
        (Real.dist_eq u τ))

/-- The double points of the front are the crossings of a desingularisation. -/
theorem IsDesingularisation.apply_eq_iff {r : ℝ} {D : PlaneDiagram n}
    (hD : IsDesingularisation L r D) {i j : Fin n} {s t : ℝ} (h : ¬ SameParam i j s t) :
    D i s = D j t ↔ front L i s = front L j t := by
  have h' : ¬ SameParam j i t s := fun h' => h h'.symm
  constructor <;> intro e
  · rw [← hD.eq_front i s fun τ hτ => (hD.lt_abs_sub i j s t (Or.inl e) h τ hτ).le,
      ← hD.eq_front j t fun τ hτ => (hD.lt_abs_sub j i t s (Or.inl e.symm) h' τ hτ).le, e]
  · rw [hD.eq_front i s fun τ hτ => (hD.lt_abs_sub i j s t (Or.inr e) h τ hτ).le,
      hD.eq_front j t fun τ hτ => (hD.lt_abs_sub j i t s (Or.inr e.symm) h' τ hτ).le, e]

/-- **The writhe of the desingularisation** is the signed count of the double points of the front in
the definition of the Thurston–Bennequin number. -/
theorem IsDesingularisation.writhe_eq {r : ℝ} {D : PlaneDiagram n} (hL : L.HasGenericFront)
    (hD : IsDesingularisation L r D) : D.writhe = L.frontWrithe := by
  -- a crossing whose first strand is over
  have key : ∀ i j s t, front L i s = front L j t → ¬ SameParam i j s t → D.IsOver i s →
      D.localWrithe (front L i s) =
        if 0 < deriv (L i) s 0 * deriv (L j) t 0 then 1 else -1 := by
    intro i j s t h hsp ho
    have hsp' : ¬ SameParam j i t s := fun h' => hsp h'.symm
    obtain ⟨hx, hz⟩ := front_eq_iff.1 h
    have e := (hD.apply_eq_iff hsp).2 h
    have hi := hL.2.2.1 i j s t hx hz hsp
    have hj := hL.2.2.1 j i t s hx.symm hz.symm hsp'
    have h1 := hD.eventuallyEq hL.1 (hD.lt_abs_sub i j s t (Or.inr h) hsp)
    have h2 := hD.eventuallyEq hL.1 (hD.lt_abs_sub j i t s (Or.inr h.symm) hsp')
    have hlt := hD.slope_lt i j s t e hsp ho
    rw [slope_eq hL.1 hi, slope_eq hL.1 hj] at hlt
    rw [← h1.eq_of_nhds, D.localWrithe_of_over e hsp ho, h1.deriv_eq, h2.deriv_eq, deriv_front,
      deriv_front]
    refine if_congr ?_ rfl rfl
    have hdet : planeDet !₂[deriv (L i) s 0, deriv (L i) s 2] !₂[deriv (L j) t 0, deriv (L j) t 2] =
        deriv (L i) s 0 * deriv (L j) t 0 * (L j t 1 - L i s 1) := by
      simp only [planeDet, hL.1 i s, hL.1 j t]
      simp
      ring
    rw [hdet, mul_pos_iff_of_pos_right (sub_pos.2 hlt)]
  rw [Knot.Link.frontWrithe_eq_finsum hL (ζ := D.localWrithe) fun i j s t hx hz hsp => ?_]
  · refine finsum_mem_congr (Set.ext fun p => ?_) fun _ _ => rfl
    have h : ∀ i j s t, (D i s = p ∧ D j t = p ∧ ¬ SameParam i j s t) ↔
        front L i s = p ∧ front L j t = p ∧ ¬ SameParam i j s t := by
      intro i j s t
      constructor
      · rintro ⟨rfl, h2, hsp⟩
        have hf := fun τ hτ => (hD.lt_abs_sub i j s t (Or.inl h2.symm) hsp τ hτ).le
        exact ⟨(hD.eq_front i s hf).symm,
          (((hD.apply_eq_iff hsp).1 h2.symm).symm.trans (hD.eq_front i s hf).symm), hsp⟩
      · rintro ⟨rfl, h2, hsp⟩
        have hf := fun τ hτ => (hD.lt_abs_sub i j s t (Or.inr h2.symm) hsp τ hτ).le
        exact ⟨hD.eq_front i s hf,
          ((hD.apply_eq_iff hsp).2 h2.symm).symm.trans (hD.eq_front i s hf), hsp⟩
    exact exists_congr fun i => exists_congr fun j => exists_congr fun s => exists_congr fun t =>
      h i j s t
  · have h := front_eq_iff.2 ⟨hx, hz⟩
    change D.localWrithe (front L i s) = _
    by_cases ho : D.IsOver i s
    · exact key i j s t h hsp ho
    · have e := (hD.apply_eq_iff hsp).2 h
      rw [h, key j i t s h.symm (fun h' => hsp h'.symm)
        (not_not.1 fun h' => ho ((D.isOver_xor e hsp).2 h')), mul_comm]

variable (L) in
/-- The cusps of the front, as points of the plane. -/
def cusps : Set (EuclideanSpace ℝ (Fin 2)) := {p | ∃ i t, IsCusp L i t ∧ front L i t = p}

/-- The cusps of a generic front are counted by their parameters in a period. -/
theorem ncard_cusps (hL : L.HasGenericFront) : (cusps L).ncard = L.frontCuspCount := by
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have he : cusps L = (fun p : Fin n × ℝ => front L p.1 p.2) ''
      {p | p.2 ∈ Ico 0 (2 * Real.pi) ∧ deriv (L p.1) p.2 0 = 0} := by
    ext p
    constructor
    · rintro ⟨i, t, ht, rfl⟩
      refine ⟨(i, toIcoMod hp 0 t), ⟨by simpa using toIcoMod_mem_Ico hp 0 t, ?_⟩, ?_⟩
      · simp only [toIcoMod]
        rw [(L.periodic_deriv i).sub_zsmul_eq]
        exact (isCusp_iff hL.1).1 ht
      · simp only [toIcoMod, front]
        rw [(L.periodic i).sub_zsmul_eq]
    · rintro ⟨⟨i, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨i, t, (isCusp_iff hL.1).2 ht, rfl⟩
  rw [he]
  refine InjOn.ncard_image ?_
  rintro ⟨i, s⟩ ⟨hs, h0⟩ ⟨j, t⟩ ⟨ht, -⟩ h
  obtain ⟨hx, hz⟩ := front_eq_iff.1 h
  have hsp : SameParam i j s t := by_contra fun hsp => hL.2.2.1 i j s t hx hz hsp h0
  obtain ⟨rfl, k, hk⟩ := hsp
  simp only at hs ht hk
  have h1 : (k : ℝ) < 1 := by nlinarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) < k := by nlinarith [hs.1, ht.2]
  obtain rfl : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  rw [Int.cast_zero, zero_mul, sub_eq_zero] at hk
  rw [hk]

/-- The amount by which a point of the front with horizontal velocity `v` is moved: `η` at a cusp,
and nothing where `|v|` is at least `η`. -/
def bump (η v : ℝ) : ℝ := η * Real.smoothTransition (1 - (v / η) ^ 2)

/-- Points are moved in one direction only. -/
theorem bump_nonneg {η : ℝ} (hη : 0 ≤ η) (v : ℝ) : 0 ≤ bump η v :=
  mul_nonneg hη (Real.smoothTransition.nonneg _)

/-- No point is moved by more than `η`. -/
theorem bump_le {η : ℝ} (hη : 0 ≤ η) (v : ℝ) : bump η v ≤ η :=
  mul_le_of_le_one_right hη (Real.smoothTransition.le_one _)

/-- The cusps are moved by `η`. -/
theorem bump_zero (η : ℝ) : bump η 0 = η := by simp [bump]

/-- Points with a large horizontal velocity are not moved. -/
theorem bump_eq_zero {η : ℝ} (hη : 0 < η) {v : ℝ} (h : η ≤ |v|) : bump η v = 0 := by
  have h1 : 1 ≤ (v / η) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity), one_mul, ← sq_abs v]
    exact pow_le_pow_left₀ hη.le h 2
  rw [bump, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The amount of the movement is a smooth function. -/
theorem contDiff_bump (η : ℝ) : ContDiff ℝ ∞ (bump η) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_id.div_const η).pow 2)))

variable (L) in
/-- The link `(x, z, -y)` with its second coordinate moved near the cusps. -/
def lift (η u : ℝ) (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[L i t 0, L i t 2 + u * bump η (deriv (L i) t 0) * (deriv (L i) t 0 * deriv (L i) t 1),
    -L i t 1]

/-- The moved link depends smoothly on the amount and the parameter. -/
theorem contDiff_lift (η : ℝ) (i : Fin n) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => lift L η q.1 i q.2 := by
  have hd : ∀ c, ContDiff ℝ ∞ fun q : ℝ × ℝ => deriv (L i) q.2 c :=
    fun c => (L.contDiff_deriv_apply i c).comp contDiff_snd
  rw [contDiff_euclidean]
  intro c
  fin_cases c
  · exact (L.contDiff_apply i 0).comp contDiff_snd
  · exact ((L.contDiff_apply i 2).comp contDiff_snd).add
      ((contDiff_fst.mul ((contDiff_bump η).comp (hd 0))).mul ((hd 0).mul (hd 1)))
  · exact ((L.contDiff_apply i 1).comp contDiff_snd).neg

/-- The moved curves are closed. -/
theorem periodic_lift (η u : ℝ) (i : Fin n) :
    Function.Periodic (lift L η u i) (2 * Real.pi) := fun t => by
  rw [lift, lift, L.periodic i t, L.periodic_deriv i t]

/-- The double points of a generic front keep a distance from its cusps. -/
theorem eventually_lt_abs_sub (hL : L.HasGenericFront) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i j s t, front L i s = front L j t → ¬ SameParam i j s t →
      ∀ τ, IsCusp L i τ → r < |s - τ| := by
  obtain ⟨η, hη, h0⟩ := (((eventually_apart hL).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hev : ∀ i, ∀ᶠ v in 𝓝 (0 : ℝ), ∀ τ ∈ Icc 0 (2 * Real.pi), deriv (L i) τ 0 = 0 →
      |deriv (L i) (τ + v) 0| < η := by
    intro i
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ => ?_
    have hd : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → Continuous fun q => |deriv (L i) (f q) 0| :=
      fun hf => ((L.contDiff_deriv_apply i 0).continuous.comp hf).abs
    by_cases hτ : deriv (L i) τ 0 = 0
    · filter_upwards [(isOpen_lt (hd (f := fun q => q.2 + q.1) (by fun_prop))
        continuous_const).mem_nhds (x := ((0 : ℝ), τ)) (show |deriv (L i) (τ + 0) 0| < η by
          simpa [hτ] using h0)] with q hq _
      exact hq
    · filter_upwards [(isOpen_lt continuous_const (hd (f := fun q => q.2)
        (by fun_prop))).mem_nhds (x := ((0 : ℝ), τ)) (abs_pos.2 hτ)] with q hq h
      exact absurd hq (by simp [h])
  obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 hev)
  filter_upwards [Iio_mem_nhds hδ] with r hr i j s t h hsp τ hτ
  by_contra hcon
  obtain ⟨hx, hz⟩ := front_eq_iff.1 h
  have h1 := (hη i j s t 0 0 le_rfl (le_of_lt h0) le_rfl (le_of_lt h0) hsp hx (by simpa using hz)).1
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have h2 := hgood (s - τ) (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact (not_lt.1 hcon).trans_lt hr) i (toIcoMod hp 0 τ)
    (Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico hp 0 τ))
    (by rw [toIcoMod, (L.periodic_deriv i).sub_zsmul_eq]; exact (isCusp_iff hL.1).1 hτ)
  rw [toIcoMod, show τ - toIcoDiv hp 0 τ • (2 * Real.pi) + (s - τ) =
    s - toIcoDiv hp 0 τ • (2 * Real.pi) by ring, (L.periodic_deriv i).sub_zsmul_eq] at h2
  exact lt_asymm h1 h2

/-- **Every generic front has a desingularisation**, with arcs around the cusps as small as one
likes, and it is a diagram of the link. -/
theorem exists_isDesingularisation (hL : L.HasGenericFront) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ D : PlaneDiagram n, IsDesingularisation L r D ∧ D.IsDiagramOf L := by
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_abs_sub hL).filter_mono nhdsWithin_le_nhds]
    with r hr hfar
  obtain ⟨η, ⟨hap, hnear⟩, h0⟩ := ((((eventually_apart hL).and
    (eventually_near L hr)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h0' : (0 : ℝ) < η := h0
  -- double points of the moved front are double points of the front, far from the cusps
  have hdbl : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, lift L η u i s 0 = lift L η u j t 0 →
      lift L η u i s 1 = lift L η u j t 1 → ¬ SameParam i j s t →
      η < |deriv (L i) s 0| ∧ η < |deriv (L j) t 0| ∧ front L i s = front L j t := by
    intro u hu i j s t hx hz hsp
    have hamp : ∀ v, 0 ≤ u * bump η v ∧ u * bump η v ≤ η := fun v =>
      ⟨mul_nonneg hu.1 (bump_nonneg h0'.le v),
        (mul_le_of_le_one_left (bump_nonneg h0'.le v) hu.2).trans (bump_le h0'.le v)⟩
    have hx' : L i s 0 = L j t 0 := by simpa [lift] using hx
    have hz' : L i s 2 + u * bump η (deriv (L i) s 0) * (deriv (L i) s 0 * deriv (L i) s 1) =
        L j t 2 + u * bump η (deriv (L j) t 0) * (deriv (L j) t 0 * deriv (L j) t 1) := by
      simpa [lift] using hz
    obtain ⟨h1, h2⟩ := hap i j s t _ _ (hamp _).1 (hamp _).2 (hamp _).1 (hamp _).2 hsp hx' hz'
    rw [bump_eq_zero h0' h1.le, bump_eq_zero h0' h2.le] at hz'
    exact ⟨h1, h2, front_eq_iff.2 ⟨hx', by simpa using hz'⟩⟩
  have hdiff : ∀ u i t, DifferentiableAt ℝ (lift L η u i) t := fun u i t =>
    (((contDiff_lift η i).comp (f := fun v : ℝ => (u, v))
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) t
  have hd0 : ∀ u i t, deriv (lift L η u i) t 0 = deriv (L i) t 0 := fun u i t => by
    rw [deriv_euclidean_apply (hdiff u i t)]
    exact (L.hasDerivAt_apply i 0 t).deriv
  have hd2 : ∀ u i t, deriv (lift L η u i) t 2 = -deriv (L i) t 1 := fun u i t => by
    rw [deriv_euclidean_apply (hdiff u i t)]
    exact (L.hasDerivAt_apply i 1 t).neg.deriv
  have hne : ∀ u i t, deriv (lift L η u i) t ≠ 0 := fun u i t h => by
    have e0 : deriv (L i) t 0 = 0 := by rw [← hd0 u, h]; rfl
    have e1 : -deriv (L i) t 1 = 0 := by rw [← hd2 u, h]; rfl
    exact Knot.Link.deriv_apply_one_ne_zero hL.1 e0 (neg_eq_zero.1 e1)
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, lift L η u i s = lift L η u j t →
      SameParam i j s t := by
    intro u hu i j s t h
    by_contra hsp
    obtain ⟨-, -, hf⟩ := hdbl u hu i j s t (by rw [h]) (by rw [h]) hsp
    obtain ⟨hx, hz⟩ := front_eq_iff.1 hf
    refine Knot.Link.apply_one_ne_of_frontDouble hx hz hsp ?_
    simpa [lift] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  obtain ⟨L', hL'⟩ : ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      ∀ i, L' i = lift L η 1 i :=
    ⟨Knot.Link.ofContDiff (lift L η 1)
      (fun i => (contDiff_lift η i).comp (f := fun v : ℝ => (1, v))
        (contDiff_const.prodMk contDiff_id)) (periodic_lift η 1) (hne 1)
      (hinj 1 (by simp)), fun _ => rfl⟩
  have hiso : L.IsotopicB L' := by
    refine (L.isotopic_mapEquiv_rotX (-(Real.pi / 2))).trans
      (Knot.Link.isotopic_of_curveFamily _ L' (lift L η) (contDiff_lift η)
        (fun u _ i => periodic_lift η u i) (fun u _ i t => hne u i t) hinj ?_ ?_)
    · intro i t
      ext c
      fin_cases c <;> simp [lift]
    · intro i t
      rw [hL']
  have hproj : ∀ {i j s t}, vertProj (L' i s) = vertProj (L' j t) →
      lift L η 1 i s 0 = lift L η 1 j t 0 ∧ lift L η 1 i s 1 = lift L η 1 j t 1 := by
    intro i j s t h
    rw [hL', hL'] at h
    exact ⟨by simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h,
      by simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h⟩
  -- the velocity of the smoothed front at a cusp and away from the cusps
  have hcusp : ∀ i t, deriv (L i) t 0 = 0 → deriv (lift L η 1 i) t 1 ≠ 0 := by
    intro i t ht
    have hb : HasDerivAt (fun v => 1 * bump η (deriv (L i) v 0)) (1 * (deriv (bump η)
        (deriv (L i) t 0) * deriv (fun u => deriv (L i) u 0) t)) t :=
      (((contDiff_bump η).differentiable (by simp) _).hasDerivAt.comp t
        (L.hasDerivAt_deriv_apply i 0 t)).const_mul 1
    have h := (L.hasDerivAt_apply i 2 t).add (hb.mul
      ((L.hasDerivAt_deriv_apply i 0 t).mul (L.hasDerivAt_deriv_apply i 1 t)))
    rw [deriv_euclidean_apply (hdiff 1 i t)]
    refine h.deriv.trans_ne ?_
    simp [ht, hL.1 i t, bump_zero, h0'.ne', hL.2.1 i t ht,
      Knot.Link.deriv_apply_one_ne_zero hL.1 ht]
  have hfaraway : ∀ i t, η < |deriv (L i) t 0| →
      deriv (lift L η 1 i) t 1 = L i t 1 * deriv (L i) t 0 := by
    intro i t ht
    have h : (fun v => lift L η 1 i v 1) =ᶠ[𝓝 t] fun v => L i v 2 := by
      filter_upwards [((L.contDiff_deriv_apply i 0).continuous.abs.continuousAt).eventually_const_lt
        ht] with v hv
      simp [lift, bump_eq_zero h0' hv.le]
    rw [deriv_euclidean_apply (hdiff 1 i t), h.deriv_eq, (L.hasDerivAt_apply i 2 t).deriv, hL.1]
  obtain ⟨D, hD, hDapply⟩ : ∃ D : PlaneDiagram n, D.IsProjectionOf L' ∧
      ∀ i t, D i t = vertProj (L' i t) := by
    refine ⟨PlaneDiagram.ofLink L' (fun i t h => ?_) (fun i j s t h hsp => ?_)
      (fun i j k s t u h h' => ?_), PlaneDiagram.isProjectionOf_ofLink _ _ _ _, fun _ _ => rfl⟩
    · rw [hL'] at h
      have e0 : deriv (lift L η 1 i) t 0 = 0 := by
        simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
      exact hcusp i t (by rw [← hd0 1, e0])
        (by simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h)
    · obtain ⟨h1, h2, hf⟩ := hdbl 1 (by simp) i j s t (hproj h).1 (hproj h).2 hsp
      obtain ⟨hx, hz⟩ := front_eq_iff.1 hf
      have hy := Knot.Link.apply_one_ne_of_frontDouble hx hz hsp
      have hi := abs_pos.1 (h0'.trans h1)
      have hj := abs_pos.1 (h0'.trans h2)
      rw [hL', hL', LinearIndependent.pair_iff]
      intro a b hab
      have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hab
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hab
      simp [vertProj, hd0, hfaraway i s h1, hfaraway j t h2] at e0 e1
      have ha : a * (deriv (L i) s 0 * (L j t 1 - L i s 1)) = 0 := by
        linear_combination L j t 1 * e0 - e1
      have hb : b * (deriv (L j) t 0 * (L j t 1 - L i s 1)) = 0 := by
        linear_combination e1 - L i s 1 * e0
      exact ⟨(mul_eq_zero.1 ha).resolve_right (mul_ne_zero hi (sub_ne_zero.2 hy.symm)),
        (mul_eq_zero.1 hb).resolve_right (mul_ne_zero hj (sub_ne_zero.2 hy.symm))⟩
    · by_contra hcon
      rw [not_or, not_or] at hcon
      obtain ⟨-, -, h1⟩ := hdbl 1 (by simp) i j s t (hproj h).1 (hproj h).2 hcon.1
      obtain ⟨-, -, h2⟩ := hdbl 1 (by simp) j k t u (hproj h').1 (hproj h').2 hcon.2.1
      obtain ⟨hx, hz⟩ := front_eq_iff.1 h1
      obtain ⟨hx', hz'⟩ := front_eq_iff.1 h2
      rcases hL.2.2.2 i j k s t u hx hz hx' hz' with h | h | h
      exacts [hcon.1 h, hcon.2.1 h, hcon.2.2 h]
  have hdblD : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      η < |deriv (L i) s 0| ∧ η < |deriv (L j) t 0| ∧ front L i s = front L j t := by
    intro i j s t h hsp
    rw [hDapply, hDapply] at h
    exact hdbl 1 (by simp) i j s t (hproj h).1 (hproj h).2 hsp
  refine ⟨D, ⟨fun i t h => ?_, fun i j s t h hsp => ?_, fun i j s t h hsp ho => ?_⟩, L', hiso, hD⟩
  · have ht : η < |deriv (L i) t 0| := by
      by_contra hcon
      obtain ⟨τ, hτ, hlt⟩ := hnear i t (not_lt.1 hcon)
      exact absurd hlt (not_lt.2 (h τ ((isCusp_iff hL.1).2 hτ)))
    rw [hDapply, hL']
    simp [vertProj, lift, front, bump_eq_zero h0' ht.le]
  · exact hfar i j s t (h.elim (fun h => (hdblD i j s t h hsp).2.2) id) hsp
  · obtain ⟨h1, h2, -⟩ := hdblD i j s t h hsp
    rw [slope_eq hL.1 (abs_pos.1 (h0'.trans h1)), slope_eq hL.1 (abs_pos.1 (h0'.trans h2))]
    have := (hD.2 i j s t h hsp).1 ho
    rw [hL', hL'] at this
    simpa [lift] using this

/-- **The Thurston–Bennequin number** is the writhe of the desingularisation minus half the number
of cusps, for the generic front of some Legendrian isotopic link. -/
theorem isThurstonBennequinNumber_iff {z : ℤ} :
    L.IsThurstonBennequinNumber z ↔ L.IsLegendrian ∧
      ∃ (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (r : ℝ) (D : PlaneDiagram n),
        L.LegendrianIsotopic L' ∧ L'.HasGenericFront ∧ 0 < r ∧ IsDesingularisation L' r D ∧
          z = D.writhe - ((cusps L').ncard / 2 : ℕ) := by
  refine and_congr_right fun _ => exists_congr fun L' => ?_
  constructor
  · rintro ⟨hiso, hgen, hz⟩
    obtain ⟨r, ⟨D, hD, -⟩, hr⟩ := ((exists_isDesingularisation hgen).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    refine ⟨r, D, hiso, hgen, hr, hD, ?_⟩
    obtain ⟨c, hc⟩ := Knot.Link.even_frontCuspCount L' hgen.2.1
    rw [hD.writhe_eq hgen, ncard_cusps hgen]
    rw [Knot.Link.IsFrontNumber] at hz
    omega
  · rintro ⟨r, D, hiso, hgen, -, hD, hz⟩
    refine ⟨hiso, hgen, ?_⟩
    obtain ⟨c, hc⟩ := Knot.Link.even_frontCuspCount L' hgen.2.1
    rw [hD.writhe_eq hgen, ncard_cusps hgen] at hz
    rw [Knot.Link.IsFrontNumber]
    omega

/-- For a link with a generic front the number is read off its own front, in any of its
desingularisations. -/
theorem IsDesingularisation.isThurstonBennequinNumber {r : ℝ} {D : PlaneDiagram n}
    (hD : IsDesingularisation L r D) (hr : 0 < r) (hL : L.HasGenericFront) :
    L.IsThurstonBennequinNumber (D.writhe - ((cusps L).ncard / 2 : ℕ)) :=
  isThurstonBennequinNumber_iff.2 ⟨hL.1, L, r, D, ⟨Equiv.refl _, fun _ => L,
    fun i => ((L.contDiff i).contMDiff).comp contMDiff_snd, Knot.Link.ext fun _ _ => rfl, rfl,
    fun _ => hL.1⟩, hL, hr, hD, rfl⟩

end Checks.Desingularisation
