/-
Analytic families of matrices that lift analytic families of holonomies.
-/
import Canon.Hyperbolic.DevelopingPair
import Canon.Lemmas.Hyperbolic.LiftedHolonomy
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.GroupTheory.Finiteness

/-!
# Analytic lifts of families of holonomies

A lift to `SL(2, ℂ)` of the holonomy at one parameter extends to the nearby parameters: the signs
of the generators are fixed by continuity, and so are the values of all words in them.

## Main results

* `Hyperbolic.exists_analyticOnNhd_lift`: the lifted family, defined on a disc.
* `Hyperbolic.deriv_im_ne_zero_of_eventually_ne`: an analytic function `v` with `v 0 = 0` whose
  values `v z` are no real multiples of `z` has a derivative at `0` that is not real.
-/

noncomputable section

open Filter Metric Set Topology
open scoped MatrixGroups

namespace Hyperbolic

/-- A map to `SL(2, ℂ)` whose entries are analytic at the points of a set is continuous on it. -/
theorem continuous_domRestrict_of_analyticOnNhd {s : Set ℂ} {A : ℂ → SL(2, ℂ)}
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun z => A z i j) s) : Continuous (s.domRestrict A) :=
  continuous_induced_rng.2 (continuous_matrix fun i j => (hA i j).continuousOn.domRestrict)

/-- Two analytic lifts to `SL(2, ℂ)` of one family of isometries on a disc that agree at the
centre agree on the disc. -/
theorem eqOn_ball_of_moebius_eq {r : ℝ} {A B : ℂ → SL(2, ℂ)}
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun z => A z i j) (ball 0 r))
    (hB : ∀ i j, AnalyticOnNhd ℂ (fun z => B z i j) (ball 0 r))
    (h : ∀ z ∈ ball 0 r, moebius (A z) = moebius (B z)) (h₀ : A 0 = B 0) :
    EqOn A B (ball 0 r) := by
  intro z hz
  have hr : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self (dist_nonneg.trans_lt hz)
  have := Subtype.preconnectedSpace ((convex_ball (0 : ℂ) r).isPreconnected)
  exact congrFun (eq_of_moebius_eq_of_apply_eq (continuous_domRestrict_of_analyticOnNhd hA)
    (continuous_domRestrict_of_analyticOnNhd hB) (fun t => h t.1 t.2) (t₀ := ⟨0, hr⟩) h₀) ⟨z, hz⟩

/-- **Analytic lifts of holonomies.** Let `ρ z` be homomorphisms of a finitely generated group to
the isometries of `H³`, given at each element by matrices that are analytic in `z` near `0`, and
let `L` lift `ρ 0` to `SL(2, ℂ)`. Then on some disc about `0` there are lifts `R z` of `ρ z` with
analytic entries and `R 0 = L`. -/
theorem exists_analyticOnNhd_lift {G : Type*} [Group G] [Group.FG G]
    (ρ : ℂ → G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hρ : ∀ γ, ∃ A : ℂ → SL(2, ℂ), (∀ i j, AnalyticAt ℂ (fun z => A z i j) 0) ∧
      ∀ᶠ z in 𝓝 0, ρ z γ = moebius (A z))
    (L : G →* SL(2, ℂ)) (hL : ∀ γ, moebius (L γ) = ρ 0 γ) :
    ∃ r > 0, ∃ R : ℂ → G →* SL(2, ℂ), R 0 = L ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ γ, moebius (R z γ) = ρ z γ) ∧
      ∀ γ i j, AnalyticOnNhd ℂ (fun z => R z γ i j) (ball 0 r) := by
  classical
  obtain ⟨s, hs⟩ := Group.fg_def.1 ‹Group.FG G›
  have hgen : ∀ γ, ∃ A : ℂ → SL(2, ℂ), A 0 = L γ ∧
      ∀ᶠ z in 𝓝 0, moebius (A z) = ρ z γ ∧ ∀ i j, AnalyticAt ℂ (fun z => A z i j) z := by
    intro γ
    obtain ⟨A, hA, hAρ⟩ := hρ γ
    obtain ⟨B, hB0, hB, hBA⟩ : ∃ B : ℂ → SL(2, ℂ), B 0 = L γ ∧
        (∀ i j, AnalyticAt ℂ (fun z => B z i j) 0) ∧ ∀ z, moebius (B z) = moebius (A z) := by
      rcases eq_or_eq_neg_of_moebius_eq ((hL γ).trans hAρ.self_of_nhds) with h | h
      · exact ⟨A, h.symm, hA, fun _ => rfl⟩
      · exact ⟨fun z => -A z, h.symm, fun i j => (hA i j).neg, fun z => moebius_neg _⟩
    refine ⟨B, hB0, hAρ.mp ?_⟩
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j =>
      (hB i j).eventually_analyticAt] with z hz hz'
    exact ⟨(hBA z).trans hz'.symm, hz⟩
  choose A hA0 hA using hgen
  obtain ⟨r, hr, hball⟩ := eventually_nhds_iff_ball.1 ((Finset.eventually_all s).2 fun γ _ => hA γ)
  let lifted : Subgroup G :=
    { carrier := {γ | ∃ B : ℂ → SL(2, ℂ), B 0 = L γ ∧
        (∀ z ∈ ball (0 : ℂ) r, moebius (B z) = ρ z γ) ∧
        ∀ i j, AnalyticOnNhd ℂ (fun z => B z i j) (ball 0 r)}
      one_mem' := ⟨fun _ => 1, by simp, fun z _ => by simp, fun i j => analyticOnNhd_const⟩
      mul_mem' := by
        rintro a b ⟨B, hB0, hB, hBa⟩ ⟨C, hC0, hC, hCa⟩
        refine ⟨fun z => B z * C z, by simp [hB0, hC0], fun z hz => ?_, fun i j => ?_⟩
        · rw [map_mul, hB z hz, hC z hz, map_mul]
        · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
          exact ((hBa i 0).mul (hCa 0 j)).add ((hBa i 1).mul (hCa 1 j))
      inv_mem' := by
        rintro a ⟨B, hB0, hB, hBa⟩
        refine ⟨fun z => (B z)⁻¹, by simp [hB0], fun z hz => ?_, fun i j => ?_⟩
        · rw [map_inv, hB z hz, map_inv]
        · simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
          fin_cases i <;> fin_cases j
          · simpa using hBa 1 1
          · exact (hBa 0 1).neg
          · exact (hBa 1 0).neg
          · simpa using hBa 0 0 }
  have htop : lifted = ⊤ := top_le_iff.1 (hs.symm.le.trans ((Subgroup.closure_le _).2
    fun γ hγ => ⟨A γ, hA0 γ, fun z hz => (hball z hz γ hγ).1,
      fun i j z hz => (hball z hz γ hγ).2 i j⟩))
  choose B hB0 hB hBa using fun γ => (htop.ge (Subgroup.mem_top γ) : γ ∈ lifted)
  have hmul : ∀ z ∈ ball (0 : ℂ) r, ∀ a b, B (a * b) z = B a z * B b z := by
    intro z hz a b
    refine eqOn_ball_of_moebius_eq (hBa _) (B := fun z => B a z * B b z) (fun i j => ?_)
      (fun w hw => ?_) (by simp [hB0]) hz
    · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      exact ((hBa a i 0).mul (hBa b 0 j)).add ((hBa a i 1).mul (hBa b 1 j))
    · rw [map_mul, hB _ w hw, hB _ w hw, hB _ w hw, map_mul]
  let R : ℂ → G →* SL(2, ℂ) := fun z =>
    if hz : z ∈ ball (0 : ℂ) r then MonoidHom.mk' (fun γ => B γ z) (hmul z hz) else L
  have hR : ∀ z ∈ ball (0 : ℂ) r, ∀ γ, R z γ = B γ z := fun z hz γ => by
    simp only [R, dif_pos hz]
    rfl
  refine ⟨r, hr, R, MonoidHom.ext fun γ => (hR 0 (mem_ball_self hr) γ).trans (hB0 γ),
    fun z hz γ => by rw [hR z hz, hB γ z hz], fun γ i j => ?_⟩
  exact (hBa γ i j).congr isOpen_ball fun z hz => by simp only [hR z hz]

/-- An analytic function `v` with `v 0 = 0` whose value at a small `z ≠ 0` is no real multiple of
`z` has a derivative at `0` that is not real. -/
theorem deriv_im_ne_zero_of_eventually_ne {v : ℂ → ℂ} (hv : AnalyticAt ℂ v 0) (h₀ : v 0 = 0)
    (h : ∀ᶠ z in 𝓝[≠] 0, ∀ t : ℝ, v z ≠ t * z) : (deriv v 0).im ≠ 0 := by
  intro him
  obtain ⟨p, hp⟩ := hv
  set f := dslope v 0 with hf
  have hfa : AnalyticAt ℂ f 0 := ⟨_, hp.has_fpower_series_dslope_fslope⟩
  have hf0 : f 0 = ((deriv v 0).re : ℂ) := by
    rw [hf, dslope_same]
    exact Complex.ext rfl (by simpa using him)
  have hmul : ∀ z, v z = z * f z := fun z => by
    have := sub_smul_dslope v 0 z
    simpa [h₀, hf] using this.symm
  rw [eventually_nhdsWithin_iff] at h
  rcases hfa.eventually_constant_or_nhds_le_map_nhds with hc | hn
  · obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := ((h.and hc).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin |>.exists
    exact hz1 hz0 (deriv v 0).re (by rw [hmul, hz2, hf0, mul_comm])
  · have hw : f '' {z | z ∈ ({0}ᶜ : Set ℂ) → ∀ t : ℝ, v z ≠ t * z} ∈ 𝓝 (f 0) :=
      hn (image_mem_map h)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hw
    obtain ⟨z, hz, hfz⟩ := hball (show f 0 + (ε / 2 : ℝ) ∈ ball (f 0) ε by
      rw [mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      linarith)
    refine hz ?_ ((deriv v 0).re + ε / 2) ?_
    · rintro (rfl : z = 0)
      exact (half_pos hε).ne' (Complex.ofReal_inj.1 ((left_eq_add.1 hfz).trans
        Complex.ofReal_zero.symm))
    · rw [hmul, hfz, hf0]
      push_cast
      ring

end Hyperbolic

end
