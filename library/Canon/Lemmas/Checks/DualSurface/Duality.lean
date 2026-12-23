/-
Surfaces dual to a class of degree one, through intersection numbers.
-/
import Canon.Lemmas.Checks.DualSurface.Crossings
import Canon.Lemmas.CircleFibration.CompactTotalSpace
import Canon.Manifold3.ThurstonNormOfHom
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Dual surfaces and intersection numbers

The Thurston norm of a class `φ` of degree one is the least complexity of a properly embedded
surface that is dual to `φ`.  In the library a dual surface is a fibre of a map to the circle that
induces `φ` (`Manifold3.IsDualSurface`).  Here duality is taken in its geometric form: the surface
is two-sided and `φ` takes on every loop the algebraic number of crossings with it.  The two forms
agree for compact surfaces in Hausdorff spaces.

## Main results

* `Checks.DualSurface.isDualSurface_iff_isDual`: the two forms of duality agree.
* `Checks.DualSurface.thurstonNormOfHom_eq_iInf_isDual`: the Thurston norm is the least complexity
  of a compact orientable surface that is dual in the geometric form.
-/

open Topology unitInterval Set Real

namespace Checks.DualSurface

variable {N : Type*} [TopologicalSpace N] {S : Set N} {x₀ : N}

/-- The subset `S` is dual to the class `φ` through intersection numbers: it has a two-sided collar
for which `φ` takes on every loop the algebraic number of its crossings with `S`. -/
def IsDual (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (S : Set N) : Prop :=
  ∃ c : ↥S × ℝ → N, IsTwoSidedCollar c ∧
    ∀ (y : N) (q : Path x₀ y) (p : Path y y) (n : ℤ), Crosses c p n →
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((q.trans p).trans q.symm))) =
        Multiplicative.ofAdd n

/-- Let the map `f` to the circle take the value `exp a` on `S` alone, with an angle that increases
across `S`.  On a loop that crosses `S` algebraically `n` times, joined to the base point by a path,
`f` has winding number `n`. -/
theorem Crosses.windingNumber_eq {c : ↥S × ℝ → N} {f : C(N, Circle)} {a : ℝ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hpos : ∀ r, 0 < r → ψ r ∈ Ioo 0 π)
    (hneg : ∀ r, r < 0 → ψ r ∈ Ioo (-π) 0) (hf : ∀ x, x ∉ S → f x ≠ Circle.exp a)
    (hc : ∀ s r, f (c (s, r)) = Circle.exp (a + ψ r)) {y : N} (q : Path x₀ y) {p : Path y y} {n : ℤ}
    (h : Crosses c p n) :
    Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((q.trans p).trans q.symm)))) = Multiplicative.ofAdd n := by
  obtain ⟨d, hd⟩ := exists_isTurn f q
  refine IsTurn.windingNumber_eq ?_
  convert (hd.trans (h.isTurn hψ hpos hneg hf hc)).trans hd.symm using 1
  ring

/-- The line is an open interval, through the arctangent. -/
theorem isOpenEmbedding_arctan : IsOpenEmbedding arctan := by
  have := tanPartialHomeomorph.symm.isOpenEmbedding rfl
  rwa [coe_tanPartialHomeomorph_symm] at this

/-- A compact subset with a two-sided collar has one in every neighbourhood. -/
theorem IsTwoSidedCollar.exists_forall_mem (hS : IsCompact S) {c : ↥S × ℝ → N}
    (hc : IsTwoSidedCollar c) {U : Set N} (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ d : ↥S × ℝ → N, IsTwoSidedCollar d ∧ ∀ q, d q ∈ range c ∩ U := by
  have : CompactSpace ↥S := isCompact_iff_compactSpace.1 hS
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℝ))) (hU.preimage hc.isOpenEmbedding.continuous) (by
      rintro ⟨s, r⟩ ⟨-, rfl⟩
      exact hSU (hc.apply_mem_iff.2 rfl))
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  have hk : ε / 2 ≠ 0 := by positivity
  refine ⟨fun q => c (q.1, ε / 2 * arctan q.2), ⟨hc.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap
    ((Homeomorph.mulLeft₀ _ hk).isOpenEmbedding.comp isOpenEmbedding_arctan)), fun s => ?_⟩,
      fun q => ⟨⟨_, rfl⟩, huv ⟨hu (mem_univ _), hεv ?_⟩⟩⟩
  · rw [arctan_zero, mul_zero, hc.apply_zero]
  · rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_of_nonneg (by positivity)]
    have h1 : ‖arctan q.2‖ < π / 2 :=
      abs_lt.2 ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩
    nlinarith [pi_le_four]

/-- The line is an open arc of the circle, through `r ↦ exp (a + k arctan r)` with `0 < k ≤ 2`. -/
theorem isOpenEmbedding_exp_arctan {a k : ℝ} (hk : 0 < k) (hk2 : k ≤ 2) :
    IsOpenEmbedding fun r : ℝ => Circle.exp (a + k * arctan r) := by
  refine .of_continuous_injective_isOpenMap (by fun_prop) (fun r s h => ?_) ?_
  · have h1 : ∀ r, k * arctan r ∈ Ioo (-π) π := fun r =>
      ⟨by nlinarith [neg_pi_div_two_lt_arctan r, pi_pos],
        by nlinarith [arctan_lt_pi_div_two r, pi_pos]⟩
    have h2 : Circle.exp (k * arctan r) = Circle.exp (k * arctan s) := by
      simpa only [Circle.exp_add, mul_right_inj] using h
    have h3 : Complex.arg (Circle.exp (k * arctan r)) = Complex.arg (Circle.exp (k * arctan s)) :=
      congrArg (fun z : Circle => Complex.arg z) h2
    rw [Circle.arg_exp (h1 r).1 (h1 r).2.le, Circle.arg_exp (h1 s).1 (h1 s).2.le] at h3
    exact arctan_injective (mul_left_cancel₀ hk.ne' h3)
  · exact isLocalHomeomorph_circleExp.isOpenMap.comp ((Homeomorph.addLeft a).isOpenMap.comp
      ((Homeomorph.mulLeft₀ k hk.ne').isOpenMap.comp isOpenEmbedding_arctan.isOpenMap))

/-! ### From a map to the circle to a collar -/

/-- **The collar of a fibre.**  The fibre `S` of a map to the circle, over a point `p` near which
the map is a product, has a two-sided collar along which the angle of the map increases.  The map
sends this collar to a given neighbourhood `W` of `p`. -/
theorem exists_isTwoSidedCollar_of_fibre {f : C(N, Circle)} {p : Circle} {U W : Set Circle}
    (h : ↥(f ⁻¹' U) ≃ₜ ↥U × ↥S) (hU : IsOpen U) (hW : IsOpen W) (hWU : W ⊆ U) (hpW : p ∈ W)
    (hS : f ⁻¹' {p} = S) (hfst : ∀ x, ((h x).1 : Circle) = f x) :
    ∃ (c : ↥S × ℝ → N) (a k : ℝ), IsTwoSidedCollar c ∧ Circle.exp a = p ∧ 0 < k ∧ k ≤ 1 ∧
      (∀ s r, f (c (s, r)) = Circle.exp (a + k * arctan r)) ∧ ∀ q, f (c q) ∈ W := by
  have hp := hWU hpW
  obtain ⟨a, ha⟩ : ∃ a, Circle.exp a = p := ⟨_, Circle.exp_arg p⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hW.preimage Circle.exp.continuous) a
    (show Circle.exp a ∈ W by rwa [ha])
  let k := min (δ / 2) 1
  have hk : 0 < k := lt_min (by linarith) one_pos
  have hkδ : k ≤ δ / 2 := min_le_left _ _
  have hmemW : ∀ r, Circle.exp (a + k * arctan r) ∈ W := fun r => hball <| by
    have h1 : |arctan r| < π / 2 := abs_lt.2 ⟨neg_pi_div_two_lt_arctan r, arctan_lt_pi_div_two r⟩
    have h2 : k * |arctan r| ≤ δ / 2 * |arctan r| := by gcongr
    rw [Metric.mem_ball, dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hk]
    nlinarith [pi_le_four]
  obtain ⟨E, hE, hEr⟩ : ∃ E : ℝ → ↥U, IsOpenEmbedding E ∧
      ∀ r, (E r : Circle) = Circle.exp (a + k * arctan r) :=
    ⟨fun r => ⟨Circle.exp (a + k * arctan r), hWU (hmemW r)⟩,
      .of_comp _ hU.isOpenEmbedding_subtypeVal (isOpenEmbedding_exp_arctan hk
        ((min_le_right _ _).trans one_le_two)), fun _ => rfl⟩
  have hfS : ∀ x, x ∈ S ↔ f x = p := fun x => by
    rw [← hS]
    rfl
  obtain ⟨g, hg⟩ : ∃ g : ↥S ≃ₜ ↥S, ∀ s, (h.symm (⟨p, hp⟩, g s) : N) = s := by
    have hmem : ∀ s : ↥S, (s : N) ∈ f ⁻¹' U := fun s => by
      rw [mem_preimage, (hfS s).1 s.2]
      exact hp
    have e : ∀ s : ↥S, h.symm (⟨p, hp⟩, (h ⟨s, hmem s⟩).2) = ⟨s, hmem s⟩ := fun s => by
      rw [h.symm_apply_eq]
      exact Prod.ext (Subtype.ext ((hfst _).trans ((hfS s).1 s.2)).symm) rfl
    refine ⟨{ toFun := fun s => (h ⟨s, hmem s⟩).2
              invFun := fun s => ⟨h.symm (⟨p, hp⟩, s), (hfS _).2 (by
                rw [← hfst, h.apply_symm_apply])⟩
              left_inv := fun s => by
                apply Subtype.ext
                show (h.symm (⟨p, hp⟩, (h ⟨s, hmem s⟩).2) : N) = s
                rw [e]
              right_inv := fun s => by
                simp only [Subtype.coe_eta, h.apply_symm_apply]
              continuous_toFun := by fun_prop
              continuous_invFun := by fun_prop }, fun s => congrArg Subtype.val (e s)⟩
  have hfc : ∀ s r, f (h.symm (E r, g s)) = Circle.exp (a + k * arctan r) := fun s r => by
    rw [← hfst, h.apply_symm_apply, hEr]
  refine ⟨fun z => h.symm (E z.2, g z.1), a, k, ⟨?_, fun s => ?_⟩, ha, hk, min_le_right _ _, hfc,
    fun q => (hfc q.1 q.2).symm ▸ hmemW q.2⟩
  · exact (hU.preimage f.continuous).isOpenEmbedding_subtypeVal.comp (h.symm.isOpenEmbedding.comp
      ((hE.prodMap g.isOpenEmbedding).comp (Homeomorph.prodComm _ _).isOpenEmbedding))
  · have e : E 0 = ⟨p, hp⟩ := Subtype.ext (by rw [hEr, arctan_zero, mul_zero, add_zero, ha])
    show (h.symm (E 0, g s) : N) = s
    rw [e, hg]

/-- A fibre of a map to the circle, over a point near which the map is a product, is dual to the
class of the map through intersection numbers. -/
theorem isDual_of_isDualSurface {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (h : Manifold3.IsDualSurface φ S) : IsDual φ S := by
  obtain ⟨f, p, U, h, hU, hp, hS, hfst, hφ⟩ := h
  obtain ⟨c, a, k, hc, ha, hk, hk1, hfc, -⟩ :=
    exists_isTwoSidedCollar_of_fibre h hU hU Subset.rfl hp hS hfst
  refine ⟨c, hc, fun y q p' n hn => ?_⟩
  rw [← hφ]
  refine Crosses.windingNumber_eq (ψ := fun r => k * arctan r) (by fun_prop) (fun r hr => ?_)
    (fun r hr => ?_) (fun x hx => ?_) hfc q hn
  · exact ⟨mul_pos hk (arctan_pos.2 hr), by nlinarith [arctan_pos.2 hr, arctan_lt_pi_div_two r]⟩
  · exact ⟨by nlinarith [arctan_lt_zero.2 hr, neg_pi_div_two_lt_arctan r],
      mul_neg_of_pos_of_neg hk (arctan_lt_zero.2 hr)⟩
  · rw [ha]
    exact fun h => hx (hS ▸ h)

/-! ### From a collar to a map to the circle -/

/-- The angle of the map to the circle that belongs to a collar tends to `π` at the ends of the
collar. -/
theorem tendsto_exp_arctan :
    Filter.Tendsto (fun r : ℝ => Circle.exp (2 * arctan r)) (Filter.cocompact ℝ)
      (𝓝 (Circle.exp π)) := by
  rw [cocompact_eq_atBot_atTop, Filter.tendsto_sup]
  constructor
  · have e : Circle.exp π = Circle.exp (2 * -(π / 2)) := by
      rw [show 2 * -(π / 2) = π - 2 * π by ring, Circle.exp_sub, Circle.exp_two_pi, div_one]
    rw [e]
    exact (Circle.exp.continuous.tendsto _).comp
      ((tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).const_mul 2)
  · have e : Circle.exp π = Circle.exp (2 * (π / 2)) := by rw [mul_div_cancel₀ _ two_ne_zero]
    rw [e]
    exact (Circle.exp.continuous.tendsto _).comp
      ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2)

/-- A compact subset with a two-sided collar is the fibre of a map to the circle whose angle
increases along the collar. -/
theorem exists_collapse [T2Space N] (hS : IsCompact S) {c : ↥S × ℝ → N} (hc : IsTwoSidedCollar c) :
    ∃ f : C(N, Circle), (∀ s r, f (c (s, r)) = Circle.exp (2 * arctan r)) ∧
      ∀ x, x ∉ range c → f x = Circle.exp π := by
  classical
  have hcS : CompactSpace ↥S := isCompact_iff_compactSpace.1 hS
  have hinj := hc.isOpenEmbedding.injective
  let f : N → Circle := Function.extend c (fun z => Circle.exp (2 * arctan z.2))
    fun _ => Circle.exp π
  have h1 : ∀ z, f (c z) = Circle.exp (2 * arctan z.2) := fun z => hinj.extend_apply _ _ z
  have h2 : ∀ x, x ∉ range c → f x = Circle.exp π := fun x hx =>
    Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => hx ⟨z, hz⟩
  refine ⟨⟨f, continuous_iff_continuousAt.2 fun x => ?_⟩, fun s r => h1 _, h2⟩
  by_cases hx : x ∈ range c
  · obtain ⟨z, rfl⟩ := hx
    rw [← hc.isOpenEmbedding.continuousAt_iff,
      show f ∘ c = fun z => Circle.exp (2 * arctan z.2) from funext h1]
    fun_prop
  · intro V hV
    change V ∈ 𝓝 (f x) at hV
    rw [h2 x hx] at hV
    refine Filter.mem_map.2 ?_
    obtain ⟨K, hK, hKV⟩ := Filter.mem_cocompact.1 (tendsto_exp_arctan hV)
    have hcl : IsClosed (c '' (univ ×ˢ K)) :=
      ((isCompact_univ.prod hK).image hc.isOpenEmbedding.continuous).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨z, _, hz⟩ => hx ⟨z, hz⟩] with y hy
    by_cases hy' : y ∈ range c
    · obtain ⟨z, rfl⟩ := hy'
      show f (c z) ∈ V
      rw [h1]
      exact hKV fun hz => hy ⟨z, ⟨mem_univ _, hz⟩, rfl⟩
    · show f y ∈ V
      rw [h2 y hy']
      exact mem_of_mem_nhds hV

/-- The tangent of half the angle gives the point of the line back. -/
theorem tan_half_arg {z : Circle} (hz : z ≠ Circle.exp π) :
    Circle.exp (2 * arctan (tan (Complex.arg z / 2))) = z ∧
      (z : ℂ) ∈ Complex.slitPlane := by
  have h : Complex.arg z ≠ π := fun h => hz (by rw [← h, Circle.exp_arg])
  have h1 := Complex.neg_pi_lt_arg (z : ℂ)
  have h2 := lt_of_le_of_ne (Complex.arg_le_pi (z : ℂ)) h
  rw [arctan_tan (by linarith) (by linarith), mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg]
  exact ⟨rfl, Complex.mem_slitPlane_iff_arg.2 ⟨h, Circle.coe_ne_zero _⟩⟩

/-- Let the angle of a map to the circle grow from `a - π` to `a + π` along the collar of `S`, and
let the map be constant off the collar.  Then `S` is the fibre over `exp a`, and off the constant
value the map is a product. -/
theorem exists_homeomorph_of_collapse {f : C(N, Circle)} {c : ↥S × ℝ → N} (hc : IsTwoSidedCollar c)
    {a : ℝ} (hf : ∀ s r, f (c (s, r)) = Circle.exp (a + 2 * arctan r))
    (hf' : ∀ x, x ∉ range c → f x = Circle.exp (a + π)) :
    f ⁻¹' {Circle.exp a} = S ∧
      ∃ h : ↥(f ⁻¹' {Circle.exp (a + π)}ᶜ) ≃ₜ ↥({Circle.exp (a + π)}ᶜ : Set Circle) × ↥S,
        ∀ x, ((h x).1 : Circle) = f x := by
  have hlt : ∀ r, 2 * arctan r ∈ Ioo (-π) π := fun r =>
    ⟨by linarith [neg_pi_div_two_lt_arctan r], by linarith [arctan_lt_pi_div_two r]⟩
  have harg : ∀ r, Complex.arg (Circle.exp (2 * arctan r)) = 2 * arctan r := fun r =>
    Circle.arg_exp (hlt r).1 (hlt r).2.le
  have hne' : ∀ r, Circle.exp (2 * arctan r) ≠ Circle.exp π := fun r hr => by
    have h1 := congrArg (fun z : Circle => Complex.arg z) hr
    change Complex.arg (Circle.exp (2 * arctan r)) = Complex.arg (Circle.exp π) at h1
    rw [harg, Circle.arg_exp (by linarith [pi_pos]) le_rfl] at h1
    exact (hlt r).2.ne h1
  have hne : ∀ r, Circle.exp (a + 2 * arctan r) ≠ Circle.exp (a + π) := fun r hr =>
    hne' r (by simpa only [Circle.exp_add, mul_right_inj] using hr)
  have hrange : ∀ x, f x ≠ Circle.exp (a + π) → x ∈ range c := fun x hx => by
    by_contra h
    exact hx (hf' x h)
  have h0 : Circle.exp a ≠ Circle.exp (a + π) := by simpa using hne 0
  -- the height of a point of the circle
  let w : Circle → Circle := fun z => Circle.exp (-a) * z
  have haw : ∀ z, Circle.exp a * w z = z := fun z => by
    rw [← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]
  have hwne : ∀ z, z ≠ Circle.exp (a + π) → w z ≠ Circle.exp π := fun z hz h =>
    hz (by rw [Circle.exp_add, ← h, haw])
  have hw : ∀ z, z ≠ Circle.exp (a + π) →
      Circle.exp (a + 2 * arctan (tan (Complex.arg (w z) / 2))) = z := fun z hz => by
    rw [Circle.exp_add, (tan_half_arg (hwne z hz)).1, haw]
  have hwr : ∀ r, tan (Complex.arg (w (Circle.exp (a + 2 * arctan r))) / 2) = r := fun r => by
    show tan (Complex.arg (Circle.exp (-a) * Circle.exp (a + 2 * arctan r) : Circle) / 2) = r
    rw [← Circle.exp_add, neg_add_cancel_left, harg, mul_div_cancel_left₀ _ two_ne_zero, tan_arctan]
  have hSf : ∀ x, f x = Circle.exp a ↔ x ∈ S := fun x => by
    constructor
    · intro hx
      obtain ⟨⟨s, r⟩, rfl⟩ := hrange x (by rwa [hx])
      have h1 := hwr r
      rw [← hf s, hx] at h1
      have h2 := hwr 0
      rw [arctan_zero, mul_zero, add_zero] at h2
      exact hc.apply_mem_iff.2 (h1.symm.trans h2)
    · intro hx
      have h1 := hf ⟨x, hx⟩ 0
      rwa [hc.apply_zero, arctan_zero, mul_zero, add_zero] at h1
  let e := hc.isOpenEmbedding.isEmbedding.toHomeomorph
  have he : ∀ x (hx : x ∈ range c), c (e.symm ⟨x, hx⟩) = x := fun x hx =>
    congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  have htan : Continuous fun z : ↥({Circle.exp (a + π)}ᶜ : Set Circle) =>
      tan (Complex.arg (w z : ℂ) / 2) := continuous_iff_continuousAt.2 fun z => by
    have h1 := Complex.neg_pi_lt_arg (w z : ℂ)
    have h2 := (tan_half_arg (hwne z z.2)).2
    have h3 := lt_of_le_of_ne (Complex.arg_le_pi (w z : ℂ)) (Complex.mem_slitPlane_iff_arg.1 h2).1
    refine ContinuousAt.comp (g := tan) (continuousAt_tan.2
      (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne') ?_
    exact (ContinuousAt.comp (g := Complex.arg)
      (f := fun z : ↥({Circle.exp (a + π)}ᶜ : Set Circle) => (w z : ℂ))
      (Complex.continuousAt_arg h2) (by fun_prop)).div_const 2
  have hinv : Continuous fun z : ↥({Circle.exp (a + π)}ᶜ : Set Circle) × ↥S =>
      c (z.2, tan (Complex.arg (w z.1 : ℂ) / 2)) :=
    hc.isOpenEmbedding.continuous.comp (continuous_snd.prodMk (htan.comp continuous_fst))
  have hmem : ∀ z : ↥({Circle.exp (a + π)}ᶜ : Set Circle) × ↥S,
      c (z.2, tan (Complex.arg (w z.1 : ℂ) / 2)) ∈ f ⁻¹' {Circle.exp (a + π)}ᶜ := fun z => by
    show f _ ≠ _
    rw [hf]
    exact hne _
  exact ⟨Set.ext hSf,
    { toFun := fun x => (⟨f x, x.2⟩, (e.symm ⟨x, hrange x x.2⟩).1)
      invFun := fun z => ⟨c (z.2, tan (Complex.arg (w z.1 : ℂ) / 2)), hmem z⟩
      left_inv := fun x => Subtype.ext <| by
        have h1 := he x (hrange x x.2)
        have h2 : f x = Circle.exp (a + 2 * arctan (e.symm ⟨x, hrange x x.2⟩).2) := by
          rw [← hf, h1]
        show c (_, tan (Complex.arg (w (f x)) / 2)) = x
        rw [h2, hwr]
        exact h1
      right_inv := fun z => Prod.ext (Subtype.ext ((hf _ _).trans (hw z.1 z.1.2)))
        (congrArg Prod.fst (hc.isOpenEmbedding.injective (he _ _)))
      continuous_toFun := by fun_prop
      continuous_invFun := hinv.subtype_mk hmem }, fun _ => rfl⟩

/-- A compact subset that is dual to a class through intersection numbers is a fibre of a map to the
circle in that class, over a point near which the map is a product. -/
theorem isDualSurface_of_isDual [T2Space N] (hS : IsCompact S)
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (h : IsDual φ S) :
    Manifold3.IsDualSurface φ S := by
  obtain ⟨c, hc, hφ⟩ := h
  obtain ⟨f, hf, hf'⟩ := exists_collapse hS hc
  obtain ⟨hSf, h, hfst⟩ :=
    exists_homeomorph_of_collapse (a := 0) hc (fun s r => by rw [hf, zero_add])
    fun x hx => by rw [hf' x hx, zero_add]
  refine ⟨f, Circle.exp 0, _, h, isOpen_compl_singleton, fun h0 => ?_, hSf, hfst, fun γ => ?_⟩
  · rw [zero_add, Circle.exp_zero] at h0
    exact Circle.exp_pi_ne_one h0.symm
  choose b d hb hd hd' using exists_leg hc
  obtain ⟨q, n, hq, hγ⟩ := exists_crosses_of_legs hc hS.isClosed d hb hd hd' γ
  have key : γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((d x₀).trans q).trans (d x₀).symm)) := by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hγ,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  rw [key, hφ _ _ _ _ hq]
  refine Crosses.windingNumber_eq (a := 0) (ψ := fun r => 2 * arctan r) (by fun_prop)
    (fun r hr => ?_) (fun r hr => ?_) (fun x hx h0 => hx (hSf ▸ h0))
    (fun s r => by rw [hf, zero_add]) _ hq
  · exact ⟨mul_pos two_pos (arctan_pos.2 hr), by linarith [arctan_lt_pi_div_two r]⟩
  · exact ⟨by linarith [neg_pi_div_two_lt_arctan r],
      mul_neg_of_pos_of_neg two_pos (arctan_lt_zero.2 hr)⟩

/-- **Dual surfaces.**  For a compact subset `S` of a Hausdorff space, in particular for a compact
surface in a compact 3-manifold, the condition `Manifold3.IsDualSurface φ S`, which asks for a map
to the circle in the class `φ` with `S` as a fibre, is duality through intersection numbers: `S` has
a two-sided collar for which `φ` takes on every loop the algebraic number of its crossings
with `S`. -/
theorem isDualSurface_iff_isDual [T2Space N] (hS : IsCompact S)
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    Manifold3.IsDualSurface φ S ↔ IsDual φ S :=
  ⟨isDual_of_isDualSurface, isDualSurface_of_isDual hS⟩

/-- **The Thurston norm as on the page.**  The norm of a class `φ` of degree one is the least
complexity `χ₋` of a compact orientable surface in the manifold that is two-sided and on which `φ`
counts the crossings of loops. -/
theorem thurstonNormOfHom_eq_iInf_isDual [T2Space N]
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    Manifold3.thurstonNormOfHom φ =
      ⨅ (S : Set N) (k : ℕ) (_ : IsDual φ S) (_ : Surface.HasChiMinus S k), (k : ℕ∞) := by
  refine iInf_congr fun S => iInf_congr fun k => ?_
  by_cases hk : Surface.HasChiMinus S k
  · have hS : IsCompact S := isCompact_iff_compactSpace.2 hk.compactSpace
    simp only [isDualSurface_iff_isDual hS φ]
  · simp [hk]

end Checks.DualSurface
