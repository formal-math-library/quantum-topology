/-
Lifts through the double covering of the quadratic cone by the complex plane.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts to the double covering of the quadratic cone

The map `(c, d) ↦ (c ^ 2, d ^ 2, c * d)` is a double covering of the cone `u v = m ^ 2` without
its vertex. So a continuous map of a simply connected space to this cone lifts, and the lift is
as smooth as the map.

## Main results

* `Checks.ChernSimonsMetric.exists_continuous_cone_lift`
* `Checks.ChernSimonsMetric.contDiffAt_of_sq`
-/

open Filter Topology

noncomputable section

namespace Checks.ChernSimonsMetric

section Root

variable {X : Type*} {u : X → ℂ} {x₀ x : X} {c₀ : ℂ}

/-- The branch of the square root of `u` near `x₀` with the value `c₀` there. -/
def root (u : X → ℂ) (x₀ : X) (c₀ : ℂ) (x : X) : ℂ :=
  c₀ * Complex.exp (Complex.log (u x / u x₀) / 2)

/-- The branch of the square root of `u` has the prescribed value at the base point. -/
theorem root_self (h : u x₀ ≠ 0) : root u x₀ c₀ x₀ = c₀ := by simp [root, h]

/-- The square of the branch of the square root is `u`, wherever `u` is not zero. -/
theorem root_sq (hc : c₀ ^ 2 = u x₀) (h₀ : u x₀ ≠ 0) (h : u x ≠ 0) : root u x₀ c₀ x ^ 2 = u x := by
  rw [root, mul_pow, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    Complex.exp_log (div_ne_zero h h₀), hc, mul_div_cancel₀ _ h₀]

/-- The branch of the square root is continuous at the base point if `u` is. -/
theorem continuousAt_root [TopologicalSpace X] (hu : ContinuousAt u x₀) (h : u x₀ ≠ 0) :
    ContinuousAt (root u x₀ c₀) x₀ := by
  have h1 : ContinuousAt (fun x => u x / u x₀) x₀ := hu.div_const _
  refine continuousAt_const.mul ((h1.clog ?_).div_const 2).cexp
  simp [h]

end Root

/-- Two points of the plane over one point of the cone are equal or opposite. -/
theorem eq_or_eq_neg_of_sq {y y' : ℂ × ℂ} (h1 : y.1 ^ 2 = y'.1 ^ 2) (h2 : y.2 ^ 2 = y'.2 ^ 2)
    (h3 : y.1 * y.2 = y'.1 * y'.2) : y = y' ∨ y = -y' := by
  obtain ⟨c, d⟩ := y
  obtain ⟨c', d'⟩ := y'
  simp only at h1 h2 h3
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with rfl | rfl
  · rcases eq_or_ne c 0 with rfl | hc
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by simp)
    · exact Or.inl (by rw [mul_left_cancel₀ hc h3])
  · rcases eq_or_ne c' 0 with rfl | hc
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr rfl
    · refine Or.inr (Prod.ext rfl (mul_left_cancel₀ hc ?_))
      show c' * d = c' * -d'
      linear_combination -h3

section Cover

variable {X : Type*} {u v m : X → ℂ}

/-- The points of the double covering over the cone, with the points of `X` below them. -/
def ConeCover (u v m : X → ℂ) : Type _ :=
  {y : X × ℂ × ℂ // y.2.1 ^ 2 = u y.1 ∧ y.2.2 ^ 2 = v y.1 ∧ y.2.1 * y.2.2 = m y.1}

instance [TopologicalSpace X] : TopologicalSpace (ConeCover u v m) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- The two signs exchange the sheets. -/
instance : MulAction ℤˣ (ConeCover u v m) where
  smul s y := ⟨(y.1.1, s • y.1.2.1, s • y.1.2.2), by
    obtain ⟨⟨x, c, d⟩, h1, h2, h3⟩ := y
    rcases Int.units_eq_one_or s with rfl | rfl <;> simpa using ⟨h1, h2, h3⟩⟩
  one_smul y := Subtype.ext (by
    show (y.1.1, (1 : ℤˣ) • y.1.2.1, (1 : ℤˣ) • y.1.2.2) = y.1
    simp)
  mul_smul s t y := Subtype.ext (by
    show (y.1.1, (s * t) • y.1.2.1, (s * t) • y.1.2.2) = (y.1.1, s • t • y.1.2.1, s • t • y.1.2.2)
    simp only [mul_smul])

/-- A sign leaves the point of `X` alone and multiplies both coordinates above it. -/
theorem coe_smul (s : ℤˣ) (y : ConeCover u v m) :
    (s • y).1 = (y.1.1, s • y.1.2.1, s • y.1.2.2) := rfl

/-- Every point of the cone has a point of the plane above it. -/
theorem surjective_fst (h : ∀ x, u x * v x = m x ^ 2) :
    Function.Surjective fun y : ConeCover u v m => y.1.1 := fun x => by
  have hroot : ∀ z : ℂ, ∃ w, w ^ 2 = z := fun z => ⟨_, Complex.cpow_nat_inv_pow z two_ne_zero⟩
  obtain ⟨c, hc⟩ := hroot (u x)
  obtain ⟨d, hd⟩ := hroot (v x)
  have hs : (c * d) ^ 2 = m x ^ 2 := by rw [mul_pow, hc, hd, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with e | e
  · exact ⟨⟨(x, c, d), hc, hd, e⟩, rfl⟩
  · exact ⟨⟨(x, c, -d), hc, by simpa using hd, by simpa [neg_eq_iff_eq_neg] using e⟩, rfl⟩

variable [TopologicalSpace X] (hu : Continuous u) (hv : Continuous v) (hm : Continuous m)
  (h : ∀ x, u x * v x = m x ^ 2) (h₀ : ∀ x, u x ≠ 0 ∨ v x ≠ 0)
include hu hv hm h h₀

/-- The projection of the double covering has a local section through every point. -/
theorem nhds_le_map_fst (y : ConeCover u v m) :
    𝓝 y.1.1 ≤ map (fun y : ConeCover u v m => y.1.1) (𝓝 y) := by
  obtain ⟨⟨x₀, c₀, d₀⟩, hc, hd, hcd⟩ := y
  simp only at hc hd hcd
  -- a local section
  obtain ⟨s, hs, hs₀, hse⟩ : ∃ s : X → ℂ × ℂ, ContinuousAt s x₀ ∧ s x₀ = (c₀, d₀) ∧
      ∀ᶠ x in 𝓝 x₀, (s x).1 ^ 2 = u x ∧ (s x).2 ^ 2 = v x ∧ (s x).1 * (s x).2 = m x := by
    rcases h₀ x₀ with hn | hn
    · have hc₀ : c₀ ≠ 0 := fun h => hn (by rw [← hc, h]; simp)
      have hr := continuousAt_root (c₀ := c₀) hu.continuousAt hn
      refine ⟨fun x => (root u x₀ c₀ x, m x / root u x₀ c₀ x),
        hr.prodMk (hm.continuousAt.div hr (by rwa [root_self hn])), ?_, ?_⟩
      · simp only [root_self hn, ← hcd, mul_div_cancel_left₀ _ hc₀]
      · filter_upwards [hu.continuousAt.eventually_ne hn] with x hx
        have h2 := root_sq hc hn hx
        have h3 : root u x₀ c₀ x ≠ 0 := fun h => hx (by rw [← h2, h]; simp)
        refine ⟨h2, ?_, mul_div_cancel₀ _ h3⟩
        rw [div_pow, h2, ← h x, mul_div_cancel_left₀ _ hx]
    · have hd₀ : d₀ ≠ 0 := fun h => hn (by rw [← hd, h]; simp)
      have hr := continuousAt_root (c₀ := d₀) hv.continuousAt hn
      refine ⟨fun x => (m x / root v x₀ d₀ x, root v x₀ d₀ x),
        (hm.continuousAt.div hr (by rwa [root_self hn])).prodMk hr, ?_, ?_⟩
      · simp only [root_self hn, ← hcd, mul_div_cancel_right₀ _ hd₀]
      · filter_upwards [hv.continuousAt.eventually_ne hn] with x hx
        have h2 := root_sq hd hn hx
        have h3 : root v x₀ d₀ x ≠ 0 := fun h => hx (by rw [← h2, h]; simp)
        refine ⟨?_, h2, div_mul_cancel₀ _ h3⟩
        rw [div_pow, h2, ← h x, mul_div_cancel_right₀ _ hx]
  intro W hW
  obtain ⟨V, hV, hVW⟩ := mem_nhds_induced _ _ _ |>.1 (show _ ∈ 𝓝 _ from hW)
  have h1 : ∀ᶠ x in 𝓝 x₀, (x, s x) ∈ V := by
    have : ContinuousAt (fun x => (x, s x)) x₀ := continuousAt_id.prodMk hs
    refine this.eventually_mem ?_
    rw [hs₀]
    exact hV
  filter_upwards [h1, hse] with x hx hx'
  exact hVW (show (⟨(x, s x), hx'⟩ : ConeCover u v m) ∈ Subtype.val ⁻¹' V from hx)

/-- The projection of the double covering of the cone is a covering map. -/
theorem isCoveringMap_fst : IsCoveringMap fun y : ConeCover u v m => y.1.1 := by
  have hcont : Continuous fun y : ConeCover u v m => y.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have hne : ∀ y : ConeCover u v m, y.1.2 ≠ -y.1.2 := fun ⟨⟨x, c, d⟩, hc, hd, _⟩ e => by
    have h1 : c = 0 := self_eq_neg.1 (congrArg Prod.fst e)
    have h2 : d = 0 := self_eq_neg.1 (congrArg Prod.snd e)
    subst h1 h2
    rcases h₀ x with hx | hx
    · exact hx (by simpa using hc.symm)
    · exact hx (by simpa using hd.symm)
  refine IsQuotientCoveringMap.isCoveringMap (G := ℤˣ) (f := fun y : ConeCover u v m => y.1.1)
    { toIsQuotientMap := (IsOpenMap.of_nhds_le (nhds_le_map_fst hu hv hm h h₀)).isQuotientMap
        hcont (surjective_fst h)
      continuous_const_smul := fun s => ?_
      apply_eq_iff_mem_orbit := ?_
      disjoint := fun y => ?_ }
  · refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun y : ConeCover u v m => y.1 := continuous_subtype_val
    exact (continuous_fst.comp h1).prodMk
      (((continuous_fst.comp (continuous_snd.comp h1)).const_smul s).prodMk
        ((continuous_snd.comp (continuous_snd.comp h1)).const_smul s))
  · intro y y'
    constructor
    · intro hyy
      have hyy : y.1.1 = y'.1.1 := hyy
      have e1 : y.1.2.1 ^ 2 = y'.1.2.1 ^ 2 := by rw [y.2.1, y'.2.1, hyy]
      have e2 : y.1.2.2 ^ 2 = y'.1.2.2 ^ 2 := by rw [y.2.2.1, y'.2.2.1, hyy]
      have e3 : y.1.2.1 * y.1.2.2 = y'.1.2.1 * y'.1.2.2 := by rw [y.2.2.2, y'.2.2.2, hyy]
      have key := eq_or_eq_neg_of_sq e1 e2 e3
      rcases key with e | e
      · exact ⟨1, (one_smul _ _).trans (Subtype.ext (Prod.ext hyy.symm e.symm))⟩
      · refine ⟨-1, Subtype.ext (Prod.ext hyy.symm (Eq.trans ?_ e.symm))⟩
        show ((-1 : ℤˣ) • y'.1.2.1, (-1 : ℤˣ) • y'.1.2.2) = _
        simp
        rfl
    · rintro ⟨s, rfl⟩
      rfl
  · obtain ⟨V, W, hV, hW, hyV, hyW, hVW⟩ := t2_separation (hne y)
    have h2 : Continuous fun y : ConeCover u v m => y.1.2 :=
      continuous_snd.comp continuous_subtype_val
    refine ⟨{z | z.1.2 ∈ V ∧ -z.1.2 ∈ W}, ?_, fun s => ?_⟩
    · exact ((hV.preimage h2).inter (hW.preimage h2.neg)).mem_nhds ⟨hyV, hyW⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, hz'⟩
      rcases Int.units_eq_one_or s with rfl | rfl
      · rfl
      · exfalso
        refine Set.disjoint_left.1 hVW hz'.1 ?_
        convert hz.2 using 1
        show ((-1 : ℤˣ) • z.1.2.1, (-1 : ℤˣ) • z.1.2.2) = _
        simp
        rfl

/-- **Lifts to the plane.** A continuous map of a simply connected space to the cone `u v = m ^ 2`
without its vertex is `(c ^ 2, d ^ 2, c * d)` for continuous functions `c` and `d`. -/
theorem exists_continuous_cone_lift [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] :
    ∃ c d : X → ℂ, Continuous c ∧ Continuous d ∧ ∀ x, c x ^ 2 = u x ∧ d x ^ 2 = v x ∧
      c x * d x = m x := by
  have hcov := isCoveringMap_fst hu hv hm h h₀
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨y₀, hy₀⟩ := surjective_fst h x₀
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀ y₀ hy₀
  have hFx : ∀ x, (F x).1.1 = x := fun x => congrFun hF x
  have hc : Continuous fun x => (F x).1 := continuous_subtype_val.comp F.continuous
  refine ⟨fun x => (F x).1.2.1, fun x => (F x).1.2.2, continuous_fst.comp (continuous_snd.comp hc),
    continuous_snd.comp (continuous_snd.comp hc), fun x => ?_⟩
  have := (F x).2
  rwa [hFx] at this

end Cover

/-- A continuous function with a smooth square is smooth where it does not vanish. -/
theorem contDiffAt_of_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {c u : E → ℂ} {x₀ : E} (hc : ContinuousAt c x₀) (hu : ContDiffAt ℝ n u x₀)
    (hcu : ∀ᶠ x in 𝓝 x₀, c x ^ 2 = u x) (h₀ : c x₀ ≠ 0) : ContDiffAt ℝ n c x₀ := by
  have hx₀ := hcu.self_of_nhds
  have hn : u x₀ ≠ 0 := hx₀ ▸ pow_ne_zero 2 h₀
  have hr := continuousAt_root (c₀ := c x₀) hu.continuousAt hn
  have hsum : ∀ᶠ x in 𝓝 x₀, c x + root u x₀ (c x₀) x ≠ 0 :=
    (hc.add hr).eventually_ne (by
      rw [Pi.add_apply, root_self hn, ← two_mul]
      exact mul_ne_zero two_ne_zero h₀)
  have heq : c =ᶠ[𝓝 x₀] root u x₀ (c x₀) := by
    filter_upwards [hcu, hsum, hu.continuousAt.eventually_ne hn] with x h1 h2 h3
    have h4 := root_sq hx₀ hn h3
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left h2)
    rw [← h1] at h4
    linear_combination -h4
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hlog : ContDiffAt ℝ n (fun x => Complex.log (u x / u x₀)) x₀ :=
    ((Complex.contDiffAt_log (by simp [hn])).restrict_scalars ℝ).comp x₀ (hu.div_const (u x₀))
  exact contDiffAt_const.mul (hlog.div_const 2).cexp

end Checks.ChernSimonsMetric
