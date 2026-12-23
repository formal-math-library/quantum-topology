import Canon.Lemmas.CobordismLow.Generic.Section
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Choices of small generic values over a simplex

When for every smooth map into a normed space the apices of cones on it that consist of generic
points are dense, small values in an open set containing all small generic ones extend from the
boundary of a cube by a cone on a smooth approximation.  Hence an open set of parameters and small
values, containing the small generic values at every parameter and zero over the boundary of a
simplex, contains the graph of a choice of values vanishing on the boundary.

## Main results

* `CobordismLow.exists_radial`: radial coordinates on a cube.
* `CobordismLow.cubeExtends_const_of_dense`: extensions by cones with generic apices.
* `CobordismLow.exists_cube_stdSimplex`: a simplex as a retract of a cube.
* `CobordismLow.exists_extension_stdSimplex`: choices over a simplex, zero on the boundary.
-/

open Set Filter Metric
open scoped Topology unitInterval

namespace CobordismLow

variable {S : Type*} [TopologicalSpace S] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A]

/-- Values of norm at most `M` on a closed subset extend to values of norm at most `M`. -/
theorem exists_extension_norm_le {X : Type*} [TopologicalSpace X] [NormalSpace X] {C : Set X}
    (hC : IsClosed C) {f : X → A} (hf : ContinuousOn f C) {M : ℝ} (hM : 0 < M)
    (hfM : ∀ x ∈ C, ‖f x‖ ≤ M) : ∃ φ : C(X, A), (∀ x, ‖φ x‖ ≤ M) ∧ EqOn φ f C := by
  have := Metric.instTietzeExtensionClosedBall ℝ (0 : A) hM
  obtain ⟨φ, hφ, hφf⟩ := ContinuousMap.exists_forall_mem_restrict_eq hC
    (⟨C.domRestrict f, hf.domRestrict⟩ : C(C, A)) (t := closedBall 0 M)
    fun x => mem_closedBall_zero_iff.2 (hfM x.1 x.2)
  exact ⟨φ, fun x => mem_closedBall_zero_iff.1 (hφ x),
    fun x hx => congrArg (fun h => h.1 ⟨x, hx⟩) hφf⟩

/-- The cube retracts radially onto its boundary outside half its size: there are a radius, one
on the boundary, and a map of the cube to itself, the identity on the boundary and into it where
the radius is at least one half. -/
theorem exists_radial (N : Type) [Fintype N] :
    ∃ (ρ : C(I^N, ℝ)) (w : C(I^N, I^N)), (∀ u, ρ u ∈ Icc 0 1) ∧
      (∀ u ∈ Cube.boundary N, ρ u = 1 ∧ w u = u) ∧
      ∀ u, 1 / 2 ≤ ρ u → w u ∈ Cube.boundary N := by
  let v : (I^N) → N → ℝ := fun u i => (u i : ℝ) - 1 / 2
  let ρ : (I^N) → ℝ := fun u => 2 * ‖v u‖
  let w : (I^N) → N → ℝ := fun u i => 1 / 2 + (max (ρ u) (1 / 2))⁻¹ * v u i
  have hv : Continuous v := by fun_prop
  have hρ : Continuous ρ := continuous_const.mul hv.norm
  have hρ1 : ∀ u, ρ u ≤ 1 := fun u => by
    have : ‖v u‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> simp only [v] <;> linarith [(u i).2.1, (u i).2.2]
    simp only [ρ]
    linarith
  have hρb : ∀ u ∈ Cube.boundary N, ρ u = 1 := fun u ⟨i, hi⟩ => by
    refine le_antisymm (hρ1 u) ?_
    have := norm_le_pi_norm (v u) i
    rcases hi with hi | hi <;>
      · simp only [ρ]
        simp only [v, hi, Icc.coe_zero, Icc.coe_one, Real.norm_eq_abs] at this ⊢
        norm_num at this
        linarith
  have hw : Continuous w := continuous_pi fun i => continuous_const.add
    (((hρ.max continuous_const).inv₀ fun u => (lt_max_of_lt_right (by norm_num)).ne').mul
      ((continuous_apply i).comp hv))
  refine ⟨⟨ρ, hρ⟩, ⟨fun u i => projIcc 0 1 zero_le_one (w u i), by fun_prop⟩,
    fun u => ⟨mul_nonneg zero_le_two (norm_nonneg _), hρ1 u⟩,
    fun u hu => ⟨hρb u hu, funext fun i => ?_⟩, fun u hu => ?_⟩
  · have : w u i = u i := by simp only [w, hρb u hu, v]; norm_num
    simp [this]
  · have hu : 1 / 2 ≤ ρ u := hu
    have hv0 : 0 < ‖v u‖ := by simp only [ρ] at hu; linarith
    have : Nonempty N := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hv0.ne' (by rw [Subsingleton.elim (v u) 0, norm_zero])
    obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v u i‖)
      Finset.univ_nonempty
    have hi : ‖v u i‖ = ‖v u‖ := le_antisymm (norm_le_pi_norm _ i)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hmax j (Finset.mem_univ j))
    refine ⟨i, ?_⟩
    have hρ0 : ρ u ≠ 0 := by simp only [ρ]; positivity
    rw [Real.norm_eq_abs] at hi
    rcases abs_choice (v u i) with hs | hs
    · right
      have : w u i = 1 := by
        simp only [w, max_eq_left hu, hs.symm.trans hi]
        simp only [ρ] at hρ0 ⊢
        field_simp
        norm_num
      simp [this]
    · left
      have : w u i = 0 := by
        simp only [w, max_eq_left hu, (by linarith : v u i = -‖v u‖)]
        simp only [ρ] at hρ0 ⊢
        field_simp
        norm_num
      simp [this]

/-- If small generic values lie in the open set and apices of generic cones on smooth maps are
dense, then small values on the boundary of a cube extend over it. -/
theorem cubeExtends_const_of_dense {G : Set (S × A)} (hG : IsOpen G) {s : S} {ε : ℝ} (hε : 0 < ε)
    (hsub : ∀ a, (s, a) ∈ G → ‖a‖ < ε) {T : Set A} (hT : ∀ a ∈ T, ‖a‖ < ε → (s, a) ∈ G)
    (N : Type) [Fintype N]
    (hgen : ∀ g : (N → ℝ) → A, ContDiff ℝ 1 g →
      Dense {x | ∀ (w : N → ℝ) (θ : ℝ), θ ∈ Ioc (0 : ℝ) 1 → θ • x + (1 - θ) • g w ∈ T}) :
    CubeExtends G (ContinuousMap.const (I^N) s) := by
  intro f hf hfG
  have hK : IsCompact (f '' Cube.boundary N) :=
    (isClosed_cubeBoundary N).isCompact.image_of_continuousOn hf
  obtain ⟨M, ⟨hM0, hMε⟩, hM⟩ := exists_pos_lt_subset_ball hε hK.isClosed
    (by rintro _ ⟨u, hu, rfl⟩; exact mem_ball_zero_iff.2 (hsub _ (hfG u hu)))
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open
    (hG.preimage (Continuous.prodMk_right s)) (by rintro _ ⟨u, hu, rfl⟩; exact hfG u hu)
  -- a small smooth map close to a bounded extension of the given values
  obtain ⟨φ, hφM, hφf⟩ := exists_extension_norm_le (isClosed_cubeBoundary N) hf hM0
    fun u hu => (mem_ball_zero_iff.1 (hM ⟨u, hu, rfl⟩)).le
  let clamp : (N → ℝ) → I^N := fun w i => projIcc 0 1 zero_le_one (w i)
  obtain ⟨g, hg, hgφ, -⟩ := (φ.continuous.comp (by fun_prop : Continuous clamp))
    |>.exists_contDiff_approx 1 (ε := fun _ => min δ (ε - M)) continuous_const
    fun _ => lt_min hδ (sub_pos.2 hMε)
  let γ : (I^N) → A := fun z => g fun i => (z i : ℝ)
  have hγc : Continuous γ := hg.continuous.comp (by fun_prop)
  have hγ : ∀ z, dist (γ z) (φ z) < min δ (ε - M) := fun z => by
    simpa [γ, clamp] using hgφ fun i => (z i : ℝ)
  have hγε : ∀ z, ‖γ z‖ < ε := fun z => by
    linarith [norm_le_norm_add_norm_sub' (γ z) (φ z), hφM z,
      (dist_eq_norm (γ z) (φ z) ▸ hγ z).trans_le (min_le_right _ _)]
  obtain ⟨x, hx, hxε⟩ := (hgen g hg).exists_mem_open isOpen_ball ⟨0, mem_ball_self hε⟩
  rw [mem_ball_zero_iff] at hxε
  obtain ⟨ρ, w, hρ, hρb, hwb⟩ := exists_radial N
  let h : (I^N) → A := fun u => if 1 / 2 ≤ ρ u
    then (2 * ρ u - 1) • φ (w u) + (2 - 2 * ρ u) • γ (w u)
    else (1 - 2 * ρ u) • x + (1 - (1 - 2 * ρ u)) • γ (w u)
  have hhc : Continuous h := Continuous.if_le (by fun_prop) (by fun_prop) continuous_const
    ρ.continuous fun u hu => by rw [← hu]; norm_num
  refine ⟨⟨h, hhc⟩, fun u hu => ?_, fun u => ?_⟩
  · obtain ⟨h1, hwu⟩ := hρb u hu
    simp only [ContinuousMap.coe_mk, h, h1, hwu]
    norm_num
    exact hφf hu
  · simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, h]
    obtain ⟨hρ0, hρ1⟩ := hρ u
    split_ifs with hu
    · refine hthick (mem_thickening_iff.2 ⟨φ (w u), ?_, ?_⟩)
      · rw [hφf (hwb u hu)]
        exact mem_image_of_mem f (hwb u hu)
      · have e : (2 * ρ u - 1) • φ (w u) + (2 - 2 * ρ u) • γ (w u) - φ (w u) =
            (2 - 2 * ρ u) • (γ (w u) - φ (w u)) := by module
        rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - 2 * ρ u)]
        calc (2 - 2 * ρ u) * ‖γ (w u) - φ (w u)‖ ≤ 1 * ‖γ (w u) - φ (w u)‖ := by
              gcongr; linarith
          _ < δ := by
              rw [one_mul, ← dist_eq_norm]
              exact (hγ _).trans_le (min_le_left _ _)
    · rw [not_le] at hu
      have hθ : 1 - 2 * ρ u ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine hT _ (hx _ _ hθ) (mem_ball_zero_iff.1 ?_)
      exact convex_ball (0 : A) ε (mem_ball_zero_iff.2 hxε) (mem_ball_zero_iff.2 (hγε _)) hθ.1.le
        (by linarith [hθ.2]) (by ring)

end CobordismLow

namespace CobordismLow

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- Scaling that is bounded by the point is continuous. -/
private theorem continuous_smul_of_norm_le {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {y : X → E} {r : X → ℝ} {C : ℝ} (hy : Continuous y)
    (hr : ∀ x, y x ≠ 0 → ContinuousAt r x) (hb : ∀ x, ‖r x • y x‖ ≤ C * ‖y x‖) :
    Continuous fun x => r x • y x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases h : y x = 0
  · rw [ContinuousAt, h, smul_zero]
    exact squeeze_zero_norm hb
      (by simpa [h] using ((hy.norm.const_mul C).tendsto x))
  · exact (hr x h).smul hy.continuousAt

/-- A nonzero point of the orthant has positive sum. -/
private theorem sum_pos_of_ne_zero {l : ℕ} {y : Fin l → ℝ} (hy : ∀ i, 0 ≤ y i) (hne : y ≠ 0) :
    0 < ∑ i, y i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  exact Finset.sum_pos' (fun j _ => hy j) ⟨i, Finset.mem_univ i, (hy i).lt_of_ne' hi⟩

/-- A point of the orthant scaled to have its norm as sum, continuously. -/
private theorem continuous_norm_div_sum_smul {X : Type*} [TopologicalSpace X] {l : ℕ}
    {y : X → Fin l → ℝ} (hy : Continuous y) (h0 : ∀ x i, 0 ≤ y x i) :
    Continuous fun x => (‖y x‖ / ∑ i, y x i) • y x :=
  continuous_smul_of_norm_le (C := 1) hy
    (fun x h => hy.norm.continuousAt.div
      ((continuous_finsetSum _ fun i _ => (continuous_apply i).comp hy).continuousAt)
      (sum_pos_of_ne_zero (h0 x) h).ne')
    fun x => by
      have hle : ‖y x‖ ≤ ∑ i, y x i :=
        (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => h0 x i)).2 fun i => by
          rw [Real.norm_eq_abs, abs_of_nonneg (h0 x i)]
          exact Finset.single_le_sum (fun j _ => h0 x j) (Finset.mem_univ i)
      rw [norm_smul, one_mul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => h0 x i))]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (div_le_one_of_le₀ hle (Finset.sum_nonneg fun i _ => h0 x i))

/-- A point of the orthant scaled to have its sum as norm is no longer than its sum. -/
private theorem norm_sum_div_norm_smul_le {l : ℕ} {y : Fin l → ℝ} (hy : ∀ i, 0 ≤ y i) :
    ‖((∑ i, y i) / ‖y‖) • y‖ ≤ ∑ i, y i := by
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => hy i) (norm_nonneg _))]
  by_cases h : ‖y‖ = 0
  · simpa [h] using Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hy i
  · rw [div_mul_cancel₀ _ h]

/-- The two scalings of the orthant are inverse to one another. -/
private theorem norm_div_sum_smul_sum_div_norm_smul {l : ℕ} {y : Fin l → ℝ}
    (hy : ∀ i, 0 ≤ y i) :
    (‖((∑ i, y i) / ‖y‖) • y‖ / ∑ i, (((∑ i, y i) / ‖y‖) • y) i) • ((∑ i, y i) / ‖y‖) • y = y := by
  by_cases h : y = 0
  · simp [h]
  · have hn := norm_pos_iff.2 h
    have hS := sum_pos_of_ne_zero hy h
    simp only [norm_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, smul_smul]
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hS hn)]
    convert one_smul ℝ y using 2
    field_simp

/-- The cube maps onto the simplex, its boundary into the boundary, with a section that takes the
boundary into the boundary. -/
theorem exists_cube_stdSimplex (l : ℕ) :
    ∃ (q : C(I^(Fin l), stdSimplex ℝ (Fin (l + 1)))) (p : C(stdSimplex ℝ (Fin (l + 1)), I^(Fin l))),
      (∀ u ∈ Cube.boundary (Fin l), ∃ j, q u j = 0) ∧ (∀ s, q (p s) = s) ∧
      ∀ s, (∃ j, s j = 0) → p s ∈ Cube.boundary (Fin l) := by
  let u₀ : (I^(Fin l)) → Fin l → ℝ := fun u i => u i
  let x₀ : stdSimplex ℝ (Fin (l + 1)) → Fin l → ℝ := fun s i => s i.succ
  have hx₀ : Continuous x₀ :=
    continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val
  let x : (I^(Fin l)) → Fin l → ℝ := fun u => (‖u₀ u‖ / ∑ i, u₀ u i) • u₀ u
  let y : stdSimplex ℝ (Fin (l + 1)) → Fin l → ℝ := fun s => ((∑ i, x₀ s i) / ‖x₀ s‖) • x₀ s
  have hu_nn : ∀ u i, 0 ≤ u₀ u i := fun u i => (u i).2.1
  have hs_nn : ∀ s i, 0 ≤ x₀ s i := fun s i => s.2.1 _
  have hu_one : ∀ u, ‖u₀ u‖ ≤ 1 := fun u => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn u i)]
    exact (u i).2.2
  have hx_sum : ∀ u, ∑ i, x u i = ‖u₀ u‖ := fun u => by
    simp only [x, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    by_cases h : u₀ u = 0
    · simp [h]
    · rw [div_mul_cancel₀ _ (sum_pos_of_ne_zero (hu_nn u) h).ne']
  have hxc : Continuous x := continuous_norm_div_sum_smul (by fun_prop) hu_nn
  have hsum : ∀ s, ∑ i, x₀ s i = 1 - s 0 := fun s => by
    have := s.2.2
    rw [Fin.sum_univ_succ] at this
    exact eq_sub_of_add_eq' this
  have hyn : ∀ s, ‖y s‖ ≤ ∑ i, x₀ s i := fun s => norm_sum_div_norm_smul_le (hs_nn s)
  have hyc : Continuous y := continuous_smul_of_norm_le (C := l) hx₀
    (fun s h => ((continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp hx₀).continuousAt).div hx₀.norm.continuousAt (norm_ne_zero_iff.2 h))
    fun s => (hyn s).trans <| (Finset.sum_le_sum fun i _ =>
      (le_abs_self _).trans (norm_le_pi_norm (x₀ s) i)).trans (by simp)
  have hy01 : ∀ s i, y s i ∈ Icc (0 : ℝ) 1 := fun s i =>
    ⟨mul_nonneg (div_nonneg (Finset.sum_nonneg fun j _ => hs_nn s j) (norm_nonneg _)) (hs_nn s i),
      ((le_abs_self _).trans (norm_le_pi_norm (y s) i)).trans ((hyn s).trans
        (by rw [hsum]; exact sub_le_self _ (s.2.1 0)))⟩
  refine ⟨⟨fun u => ⟨Fin.cons (1 - ∑ i, x u i) (x u), fun j => ?_, by simp [Fin.sum_univ_succ]⟩,
      Continuous.subtype_mk (continuous_pi fun j => ?_) _⟩,
    ⟨fun s i => ⟨y s i, hy01 s i⟩,
      continuous_pi fun i => ((continuous_apply i).comp hyc).subtype_mk _⟩, ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.cons_zero, hx_sum, sub_nonneg]
      exact hu_one u
    · rw [Fin.cons_succ]
      exact mul_nonneg (div_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ => hu_nn u j))
        (hu_nn u i)
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero]
      exact continuous_const.sub
        (continuous_finsetSum _ fun i _ => (continuous_apply i).comp hxc)
    · simp only [Fin.cons_succ]
      exact (continuous_apply i).comp hxc
  · rintro u ⟨i, hi | hi⟩
    · refine ⟨i.succ, ?_⟩
      change x u i = 0
      simp [x, u₀, hi]
    · refine ⟨0, ?_⟩
      change 1 - ∑ j, x u j = 0
      have h1 : ‖u₀ u‖ = 1 :=
        le_antisymm (hu_one u) (by simpa [u₀, hi] using norm_le_pi_norm (u₀ u) i)
      simp [hx_sum, h1]
  · intro s
    have e : (‖y s‖ / ∑ i, y s i) • y s = x₀ s := norm_div_sum_smul_sum_div_norm_smul (hs_nn s)
    refine Subtype.ext (funext fun j => Fin.cases ?_ (fun i => ?_) j)
    · change 1 - ∑ i, ((‖y s‖ / ∑ i, y s i) • y s) i = s 0
      rw [e, hsum, sub_sub_cancel]
    · change ((‖y s‖ / ∑ i, y s i) • y s) i = s i.succ
      rw [e]
  · rintro s ⟨j, hj⟩
    revert hj
    refine Fin.cases (fun hj => ?_) (fun i hj => ?_) j
    · have h1 : ∑ i, x₀ s i = 1 := by rw [hsum, hj, sub_zero]
      obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (x₀ s)
        (Finset.nonempty_of_sum_ne_zero (h1.trans_ne one_ne_zero))
      have hn : ‖x₀ s‖ = x₀ s i := le_antisymm
        ((pi_norm_le_iff_of_nonneg (hs_nn s i)).2 fun k => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hs_nn s k)]
          exact hi k (Finset.mem_univ k))
        ((le_abs_self _).trans (norm_le_pi_norm (x₀ s) i))
      have hne : x₀ s i ≠ 0 := fun h => by
        rw [Finset.sum_eq_zero fun k _ =>
          le_antisymm (h ▸ hi k (Finset.mem_univ k)) (hs_nn s k)] at h1
        exact zero_ne_one h1
      refine ⟨i, Or.inr (Subtype.ext ?_)⟩
      simp only [y, ContinuousMap.coe_mk, h1, hn, Pi.smul_apply, smul_eq_mul, Icc.coe_one]
      field_simp
    · exact ⟨i, Or.inl (Subtype.ext (by simp [y, x₀, hj]))⟩

/-- An open set of parameters in a simplex and values, with extensions over constant cubes and
with zero over the boundary, contains the graph of a continuous choice that vanishes on the
boundary. -/
theorem exists_extension_stdSimplex {l : ℕ} {G : Set (stdSimplex ℝ (Fin (l + 1)) × A)}
    (hG : IsOpen G)
    (hconst : ∀ (s : stdSimplex ℝ (Fin (l + 1))) (N : Type) [Fintype N], Fintype.card N ≤ l →
      CubeExtends G (ContinuousMap.const (I^N) s))
    (h0 : ∀ s : stdSimplex ℝ (Fin (l + 1)), (∃ i, s i = 0) → (s, 0) ∈ G) :
    ∃ a : C(stdSimplex ℝ (Fin (l + 1)), A),
      (∀ s, (∃ i, s i = 0) → a s = 0) ∧ ∀ s, (s, a s) ∈ G := by
  obtain ⟨q, p, hqb, hqp, hpb⟩ := exists_cube_stdSimplex l
  obtain ⟨h, hh, hhG⟩ := cubeExtends_of_const hG hconst (N := Fin l) (by simp) q (fun _ => 0)
    continuousOn_const fun u hu => h0 _ (hqb u hu)
  exact ⟨h.comp p, fun s hs => hh (hpb s hs), fun s => by simpa [hqp] using hhG (p s)⟩

end CobordismLow
