/-
The Poincaré lemma for the Hodge filtration of complex forms.
-/
import Canon.Lemmas.Analysis.StarConvexPrimitive
import Canon.Lemmas.DeligneWeight.Dolbeault.Operator

/-!
# The Poincaré lemma for the Hodge filtration

Near a point of `ℂ^d` a closed smooth form with at least `a` holomorphic factors is the exterior
derivative of such a form if its degree is greater than `a`.

The antiholomorphic factors `dz̄_j` of a form are removed one after the other by exact forms, with
the Cauchy transforms in the coordinates `z_j`.  This is done for the form and then for a primitive
of the form that is left.

## Main results

* `FurtherNotions.DeligneWeight.exists_forall_mem_barKer`: the removal of antiholomorphic factors.
* `FurtherNotions.DeligneWeight.exists_extDeriv_eq_of_mem_holFiltration`: the Poincaré lemma.
-/

open Complex Filter Metric Set Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FurtherNotions.DeligneWeight

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {s : Set E}

theorem contDiffOn_extDeriv {u : E → E [⋀^Fin n]→L[ℝ] ℂ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ ∞ u s) : ContDiffOn ℝ ∞ (extDeriv u) s :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).contDiff.comp_contDiffOn
    (hu.fderiv_of_isOpen hs (by simp))

/-- The exterior derivative does not change by exact forms. -/
theorem extDeriv_sub_extDeriv {w : E → E [⋀^Fin (n + 1)]→L[ℝ] ℂ} {u : E → E [⋀^Fin n]→L[ℝ] ℂ}
    (hs : IsOpen s) (hw : ContDiffOn ℝ ∞ w s) (hu : ContDiffOn ℝ ∞ u s) {z : E} (hz : z ∈ s) :
    extDeriv (fun y => w y - extDeriv u y) z = extDeriv w z := by
  have h1 := (hw.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have h2 := ((contDiffOn_extDeriv hs hu).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have h3 : extDeriv (extDeriv u) z = 0 :=
    extDeriv_extDeriv_apply (hu.contDiffAt (hs.mem_nhds hz))
      (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  rw [extDeriv] at h3 ⊢
  rw [fderiv_fun_sub h1 h2, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_sub,
    ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
    ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, h3, sub_zero, extDeriv]

end

variable {d n : ℕ}

/-- The multiplication by `i` on `ℂ^d`, as a real linear map. -/
abbrev mulI (d : ℕ) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ := .lsmul ℝ ℂ I

/-- **Removal of antiholomorphic factors**: if the exterior derivative of a form has no
antiholomorphic factors, an exact form removes those of the coordinates in `s`. -/
theorem exists_forall_mem_barKer (x : Fin d → ℂ) (s : Finset (Fin d)) {r R : ℝ} (hr : 0 < r)
    (hR : r < R) {w : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ}
    (hw : ContDiffOn ℝ ∞ w (ball x R))
    (hdw : ∀ z ∈ ball x R, ∀ v, barContract (mulI d) v (extDeriv w z) = 0) :
    ∃ u : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ, ContDiffOn ℝ ∞ u (ball x r) ∧
      (∀ b, (∀ z ∈ ball x R, w z ∈ antiLT (mulI d) (b + 1) (n + 1)) →
        ∀ z ∈ ball x r, u z ∈ antiLT (mulI d) b n) ∧
      ∀ i ∈ s, ∀ z ∈ ball x r, w z - extDeriv u z ∈ barKer (mulI d) (Pi.single i 1) (n + 1) := by
  induction s using Finset.induction_on generalizing r with
  | empty => exact ⟨0, contDiffOn_const, fun b _ _ _ => zero_mem _, by simp⟩
  | insert j s hj ih =>
    obtain ⟨u, hu, hub, hus⟩ := ih (r := (r + R) / 2) (by linarith) (by linarith)
    have hρ : ball x ((r + R) / 2) ⊆ ball x R := ball_subset_ball (by linarith)
    let w₁ : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ := fun z => w z - extDeriv u z
    have hw₁ : ContDiffOn ℝ ∞ w₁ (ball x ((r + R) / 2)) :=
      (hw.mono hρ).sub (contDiffOn_extDeriv isOpen_ball hu)
    have hdw₁ : ∀ z ∈ ball x ((r + R) / 2), ∀ v, barContract (mulI d) v (extDeriv w₁ z) = 0 := by
      intro z hz v
      rw [extDeriv_sub_extDeriv isOpen_ball (hw.mono hρ) hu hz, hdw z (hρ hz)]
    have hf : ContDiffOn ℝ ∞ (fun z => barContract (mulI d) (Pi.single j 1) (w₁ z))
        (ball x ((r + R) / 2)) :=
      ((barContract (mulI d) (Pi.single j 1)).restrictScalars ℝ).contDiff.comp_contDiffOn hw₁
    obtain ⟨g, hg, hgj, hgi, hgS⟩ := exists_dbarDeriv_eq x j hr (by linarith) hf
    have hrρ : ball x r ⊆ ball x ((r + R) / 2) := ball_subset_ball (by linarith)
    have hgker : ∀ i, (i = j ∨ i ∈ s) → ∀ z ∈ ball x ((r + R) / 2),
        g z ∈ barKer (mulI d) (Pi.single i 1) n :=
      fun i hi => hgS _ (isClosed_barKer _ n) fun z hz =>
        barContract_mem_barKer (hi.imp (fun h => by rw [h]) fun h => hus i h z hz)
    have hdg : ∀ i, (i = j ∨ i ∈ s) → ∀ z ∈ ball x ((r + R) / 2),
        barContract (mulI d) (Pi.single i 1) (extDeriv g z) =
          dbarDeriv (mulI d) (Pi.single i 1) g z := fun i hi z hz =>
      barContract_extDeriv (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (hgker i hi))
    have hdu : ∀ z ∈ ball x r, w z - extDeriv (fun y => u y + g y) z = w₁ z - extDeriv g z := by
      intro z hz
      have h1 := hrρ hz
      rw [extDeriv_fun_add ((hu.contDiffAt (isOpen_ball.mem_nhds h1)).differentiableAt (by simp))
        ((hg.contDiffAt (isOpen_ball.mem_nhds h1)).differentiableAt (by simp)), sub_add_eq_sub_sub]
    refine ⟨fun z => u z + g z, (hu.add hg).mono hrρ, fun b hb z hz => ?_, fun i hi z hz => ?_⟩
    · refine add_mem (hub b hb z (hrρ hz))
        (hgS _ (isClosed_antiLT (mulI d) b n) (fun y hy => ?_) z (hrρ hz))
      exact mem_antiLT_succ.1 (sub_mem (hb y (hρ hy)) (extDeriv_mem_antiLT
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) (hub b hb)))) _
    · rw [hdu z hz]
      refine LinearMap.mem_ker.2 ?_
      rw [ContinuousLinearMap.coe_coe, map_sub]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hdg i (.inl rfl) z (hrρ hz), hgj z hz, sub_self]
      · have h1 : barContract (mulI d) (Pi.single i 1) (w₁ z) = 0 := hus i hi z (hrρ hz)
        rw [h1, hdg i (.inr hi) z (hrρ hz),
          hgi i (fun h => hj (h ▸ hi)) (fun y hy => ?_) z (hrρ hz), sub_zero]
        rw [dbarDeriv_clm _ ((hw₁.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)),
          ← barContract_extDeriv (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) (hus i hi)),
          hdw₁ y hy, map_zero]

/-- A form whose contractions with the antiholomorphic coordinate vectors vanish has no
antiholomorphic factors. -/
theorem mem_antiLT_one_of_forall_single {η : (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ}
    (h : ∀ i, η ∈ barKer (mulI d) (Pi.single i 1) (n + 1)) : η ∈ antiLT (mulI d) 1 (n + 1) := by
  refine mem_antiLT_succ.2 fun v => mem_antiLT_zero.2 ?_
  have h1 : ∀ i, barContract (mulI d) (Pi.single i (v i)) η = 0 := fun i => by
    have h2 := barContract_smul (v i) (Pi.single i 1) η
    rw [← Pi.single_smul, smul_eq_mul, mul_one,
      show barContract (mulI d) (Pi.single i 1) η = 0 from h i] at h2
    exact h2.trans (by ext; simp)
  rw [← Finset.univ_sum_single v, barContract_apply, map_sum, map_sum, map_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => h1 i

/-- **The Poincaré lemma for the Hodge filtration**, on balls. -/
theorem exists_extDeriv_eq_of_mem_antiLT (x : Fin d → ℂ) {r R : ℝ} (hr : 0 < r) (hR : r < R) {b : ℕ}
    {w : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ} (hw : ContDiffOn ℝ ∞ w (ball x R))
    (hdw : ∀ z ∈ ball x R, extDeriv w z = 0)
    (hwb : ∀ z ∈ ball x R, w z ∈ antiLT (mulI d) (b + 2) (n + 1)) :
    ∃ u : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ, ContDiffOn ℝ ∞ u (ball x r) ∧
      (∀ z ∈ ball x r, u z ∈ antiLT (mulI d) (b + 1) n) ∧ ∀ z ∈ ball x r, extDeriv u z = w z := by
  obtain ⟨u, hu, hub, hus⟩ := exists_forall_mem_barKer x .univ (r := (r + R) / 2) (by linarith)
    (by linarith) hw fun z hz v => by rw [hdw z hz, map_zero]
  have hρ : ball x ((r + R) / 2) ⊆ ball x R := ball_subset_ball (by linarith)
  have hrρ : ball x r ⊆ ball x ((r + R) / 2) := ball_subset_ball (by linarith)
  obtain ⟨θ, hθ, hdθ⟩ := StarConvexPrimitive.exists_extDeriv_eq_of_starConvex isOpen_ball
    ((convex_ball x ((r + R) / 2)).starConvex (mem_ball_self (by linarith)))
    ((hw.mono hρ).sub (contDiffOn_extDeriv isOpen_ball hu)) fun z hz => by
      rw [extDeriv_sub_extDeriv isOpen_ball (hw.mono hρ) hu hz, hdw z (hρ hz)]
  obtain ⟨η, hη, hη1, hdη⟩ : ∃ η : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ,
      ContDiffOn ℝ ∞ η (ball x r) ∧ (∀ z ∈ ball x r, η z ∈ antiLT (mulI d) 1 n) ∧
        ∀ z ∈ ball x r, extDeriv η z = w z - extDeriv u z := by
    cases n with
    | zero => exact ⟨θ, hθ.mono hrρ, fun z _ => mem_antiLT_succ_zero _, fun z hz => hdθ z (hrρ hz)⟩
    | succ n =>
      obtain ⟨φ, hφ, -, hφs⟩ := exists_forall_mem_barKer x .univ hr (by linarith) hθ
        fun z hz v => by
          rw [hdθ z hz]
          exact mem_antiLT_zero.1 (mem_antiLT_succ.1
            (mem_antiLT_one_of_forall_single fun i => hus i (Finset.mem_univ i) z hz) v)
      exact ⟨fun z => θ z - extDeriv φ z, (hθ.mono hrρ).sub (contDiffOn_extDeriv isOpen_ball hφ),
        fun z hz => mem_antiLT_one_of_forall_single fun i => hφs i (Finset.mem_univ i) z hz,
        fun z hz => (extDeriv_sub_extDeriv isOpen_ball (hθ.mono hrρ) hφ hz).trans (hdθ z (hrρ hz))⟩
  refine ⟨fun z => u z + η z, (hu.mono hrρ).add hη, fun z hz => add_mem (hub _ hwb z (hrρ hz))
    (antiLT_mono (mulI d) n (Nat.le_add_left 1 b) (hη1 z hz)), fun z hz => ?_⟩
  rw [extDeriv_fun_add
    ((hu.contDiffAt (isOpen_ball.mem_nhds (hrρ hz))).differentiableAt (by simp))
    ((hη.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)), hdη z hz,
    add_sub_cancel]

/-- **The Poincaré lemma for the Hodge filtration**: near a point of `ℂ^d` a closed smooth form of
degree greater than `a` with at least `a` holomorphic factors is the exterior derivative of such a
form. -/
theorem exists_extDeriv_eq_of_mem_holFiltration {I' : (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hI : ∀ v, I' v = I • v) {a : ℤ} (ha : a ≤ n) {c : Fin d → ℂ}
    {w : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ} (hw : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ w z)
    (hdw : ∀ᶠ z in 𝓝 c, extDeriv w z = 0)
    (hwa : ∀ᶠ z in 𝓝 c, w z ∈ holFiltration I' a (n + 1)) :
    ∃ u : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ, ∀ᶠ z in 𝓝 c,
      ContDiffAt ℝ ∞ u z ∧ u z ∈ holFiltration I' a n ∧ extDeriv u z = w z := by
  obtain rfl : I' = mulI d := ContinuousLinearMap.ext hI
  obtain ⟨R, hR, h⟩ := eventually_nhds_iff_ball.1 (hw.and (hdw.and hwa))
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 ha)
  have h1 : (n + 1 - a : ℤ).toNat = b + 1 := by omega
  have h2 : ((n + 1 : ℕ) + 1 - a : ℤ).toNat = b + 2 := by omega
  rw [holFiltration, h1]
  rw [holFiltration, h2] at h
  obtain ⟨u, hu, hub, hdu⟩ := exists_extDeriv_eq_of_mem_antiLT c (half_pos hR) (half_lt_self hR)
    (fun z hz => (h z hz).1.contDiffWithinAt) (fun z hz => (h z hz).2.1) fun z hz => (h z hz).2.2
  exact ⟨u, eventually_of_mem (ball_mem_nhds c (half_pos hR)) fun z hz =>
    ⟨hu.contDiffAt (isOpen_ball.mem_nhds hz), hub z hz, hdu z hz⟩⟩

end FurtherNotions.DeligneWeight

end
