/-
Zeros of nearby quasilinear equations that are uniformly close are close in the Sobolev norm.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.PointwiseOperator
import Canon.Lemmas.FloerAnalysis.GLUB.QuasilinearMap
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.RingTheory.Artinian.Module

/-!
# Uniformly close zeros are close in the Sobolev norm

An operator with finite-dimensional kernel and closed range, together with an increasing
sequence of maps that separates its kernel, bounds the norm from one member of the sequence on.
For the linearisation of a quasilinear map the restrictions of the values to an exhaustion by
sets of finite measure are such a sequence, and they are controlled by the bound of the values.
So when the coefficients converge, zeros that converge in the bound of the values converge in
the norm of the space of sections.  No surjectivity is used.

## Main results

* `FloerAnalysis.exists_norm_le_add_of_separating`: the estimate.
* `FloerAnalysis.exists_norm_le_add_family_sup`, `FloerAnalysis.exists_norm_le_add_sup`: the same
  with a bound of the values.
* `FloerAnalysis.tendsto_zero_of_op_eq_zero`: the convergence of zeros.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace FloerAnalysis

/-- An operator with finite-dimensional kernel and closed range, and an increasing sequence of
maps without common zero in its kernel, bound the norm from one member of the sequence on. -/
theorem exists_norm_le_add_of_separating {W F G : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (D : W →L[ℝ] F) (P : ℕ → W →L[ℝ] G)
    [FiniteDimensional ℝ (LinearMap.ker (D : W →ₗ[ℝ] F))] (hD : IsClosed (Set.range D))
    (hmono : ∀ m n, m ≤ n → ∀ x, P n x = 0 → P m x = 0)
    (hsep : ∀ x, D x = 0 → (∀ n, P n x = 0) → x = 0) :
    ∃ (n : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ x, ‖x‖ ≤ M * (‖D x‖ + ‖P n x‖) := by
  set K := LinearMap.ker (D : W →ₗ[ℝ] F)
  set N : ℕ → Submodule ℝ K := fun n => LinearMap.ker ((P n : W →ₗ[ℝ] G).comp K.subtype)
  have hN : Antitone N := fun m n h x hx => hmono m n h _ hx
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := ℝ) (M := K) ⟨N, hN⟩
  have hinj : Function.Injective ((P n).comp K.subtypeL) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (hsep x x.2 fun m => ?_)
    rcases le_total m n with h | h
    · exact hmono m n h _ hx
    · have hxn : x ∈ N n := hx
      have hxm : x ∈ N m := by
        have := hn m h
        exact (show N n = N m from this) ▸ hxn
      exact hxm
  obtain ⟨b, hb, hbK⟩ := ((P n).comp K.subtypeL).injective_iff_antilipschitz.1 hinj
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional K
  set C := LinearMap.ker (π : W →ₗ[ℝ] K)
  have : CompleteSpace C := π.isClosed_ker.completeSpace_coe
  have hsplit : ∀ x : W, x - π x ∈ C := fun x => by
    show π (x - π x) = 0
    rw [map_sub, hπ, sub_self]
  have hinjC : Function.Injective (D.comp C.subtypeL) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
    have h1 : π x = ⟨x, hx⟩ := hπ ⟨x, hx⟩
    have h2 : π x = 0 := x.2
    simpa using congrArg Subtype.val (h1.symm.trans h2)
  have hrange : Set.range (D.comp C.subtypeL) = Set.range D := by
    refine Subset.antisymm (fun _ ⟨x, hx⟩ => ⟨x, hx⟩) ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨x - π x, hsplit x⟩, ?_⟩
    show D (x - π x) = D x
    rw [map_sub, show D (π x) = 0 from (π x).2, sub_zero]
  obtain ⟨a, ha⟩ := (D.comp C.subtypeL).antilipschitz_of_injective_of_isClosed_range
    hinjC (by rw [hrange]; exact hD)
  refine ⟨n, a + b * (1 + ‖P n‖ * a), by positivity, fun x => ?_⟩
  have hc : ‖x - π x‖ ≤ a * ‖D x‖ := by
    have := ha.le_mul_norm (map_zero _) ⟨x - π x, hsplit x⟩
    simpa [map_sub, show D (π x) = 0 from (π x).2] using this
  have hk : ‖(π x : W)‖ ≤ b * ‖P n (π x)‖ := by
    simpa using hbK.le_mul_norm (map_zero _) (π x)
  have hP : ‖P n (π x)‖ ≤ ‖P n x‖ + ‖P n‖ * (a * ‖D x‖) := by
    have h := norm_sub_le (P n x) (P n (x - π x))
    rw [map_sub, sub_sub_cancel] at h
    refine h.trans (add_le_add le_rfl ?_)
    rw [← map_sub]
    exact ((P n).le_opNorm _).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
  have hx := norm_add_le (x - π x) (π x : W)
  rw [sub_add_cancel] at hx
  have ha0 : (0 : ℝ) ≤ a := a.2
  have hb0 : (0 : ℝ) ≤ b := b.2
  nlinarith [mul_le_mul_of_nonneg_left hP hb0, norm_nonneg (D x), norm_nonneg (P n x),
    norm_nonneg (P n), mul_nonneg hb0 (norm_nonneg (D x)),
    mul_nonneg ha0 (norm_nonneg (P n x)),
    mul_nonneg (mul_nonneg hb0 (mul_nonneg (norm_nonneg (P n)) ha0)) (norm_nonneg (P n x))]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The values of two quasilinear maps with uniformly close coefficients are close. -/
theorem norm_op_sub_op_le (J : GLUB.Jets μ p V W) {c c' : GLUB.Coefficients μ p V} {w : W}
    {r ε : ℝ} (hε : 0 ≤ ε) (hr0 : 0 ≤ r) (hr : r ≤ c.radius) (hr' : r ≤ c'.radius)
    (hw : ∀ᵐ ω ∂μ, ‖J.val w ω‖ ≤ r)
    (hclose : ∀ᵐ ω ∂μ, ∀ z ∈ closedBall (0 : V) r,
      ‖c'.a ω z - c.a ω z‖ ≤ ε ∧ ‖c'.Db ω z - c.Db ω z‖ ≤ ε) :
    ‖c'.op J w - c.op J w‖ ≤ ε * ‖J.dt w‖ + ε * ‖J.val w‖ +
      (eLpNorm (fun ω => c'.b ω 0 - c.b ω 0) p μ).toReal := by
  have hb := c'.memLp_b_zero.sub c.memLp_b_zero
  have hball : closedBall (0 : V) r ⊆ closedBall 0 c.radius ∧
      closedBall (0 : V) r ⊆ closedBall 0 c'.radius :=
    ⟨closedBall_subset_closedBall hr, closedBall_subset_closedBall hr'⟩
  have hin : c.InBall J w := hw.mono fun ω h => hball.1 (mem_closedBall_zero_iff.2 h)
  have hin' : c'.InBall J w := hw.mono fun ω h => hball.2 (mem_closedBall_zero_iff.2 h)
  refine (GLUB.Lp_norm_le_sum_of_ae_le (c := ![ε, ε, 1])
    (g := ![J.dt w, J.val w, hb.toLp _]) ?_ ?_).trans ?_
  · intro i
    fin_cases i <;> simp [hε]
  · filter_upwards [Lp.coeFn_sub (c'.op J w) (c.op J w), c.coeFn_op J hin, c'.coeFn_op J hin',
      hb.coeFn_toLp, hw, hclose, c.ae_hasFDeriv_b, c'.ae_hasFDeriv_b]
      with ω h₁ h₂ h₃ h₄ hx hcl hB hB'
    have hS := convex_closedBall (0 : V) r
    have hd : ∀ z ∈ closedBall (0 : V) r, HasFDerivWithinAt (fun z => c'.b ω z - c.b ω z)
        (c'.Db ω z - c.Db ω z) (closedBall 0 r) z := fun z hz =>
      ((hB' z (hball.2 hz)).mono hball.2).sub ((hB z (hball.1 hz)).mono hball.1)
    have hx' : J.val w ω ∈ closedBall (0 : V) r := mem_closedBall_zero_iff.2 hx
    have h5 : ‖(c'.b ω (J.val w ω) - c.b ω (J.val w ω)) - (c'.b ω 0 - c.b ω 0)‖ ≤
        ε * ‖J.val w ω‖ := by
      simpa using hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hd (fun z hz => (hcl z hz).2)
        (mem_closedBall_self hr0) hx'
    have h6 := ((c'.a ω (J.val w ω) - c.a ω (J.val w ω))).le_of_opNorm_le (hcl _ hx').1 (J.dt w ω)
    simp only [Fin.sum_univ_three, Matrix.cons_val, h₁, Pi.sub_apply, h₂, h₃, h₄, one_mul,
      GLUB.Coefficients.opFun, GLUB.quasilinear]
    have h7 := norm_le_norm_sub_add (c'.b ω (J.val w ω) - c.b ω (J.val w ω))
      (c'.b ω 0 - c.b ω 0)
    have h8 := norm_add_le ((c'.a ω (J.val w ω) - c.a ω (J.val w ω)) (J.dt w ω))
      (c'.b ω (J.val w ω) - c.b ω (J.val w ω))
    have e : (J.ds w ω + c'.a ω (J.val w ω) (J.dt w ω) + c'.b ω (J.val w ω)) -
        (J.ds w ω + c.a ω (J.val w ω) (J.dt w ω) + c.b ω (J.val w ω)) =
        (c'.a ω (J.val w ω) - c.a ω (J.val w ω)) (J.dt w ω) +
          (c'.b ω (J.val w ω) - c.b ω (J.val w ω)) := by
      rw [sub_apply]; abel
    rw [e]
    linarith
  · simp [Fin.sum_univ_three, Lp.norm_toLp, Pi.sub_def]

variable [CompleteSpace W] [SigmaFinite μ]

/-- An operator with finite-dimensional kernel and closed range bounds the norm by its value and a
bound of a finite family of values, when the values are jointly injective. -/
theorem exists_norm_le_add_family_sup {κ F : Type*} [Fintype κ] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (val : κ → W →L[ℝ] Lp V p μ)
    (hval : ∀ x, (∀ i, val i x = 0) → x = 0) (D : W →L[ℝ] F)
    [FiniteDimensional ℝ (LinearMap.ker (D : W →ₗ[ℝ] F))] (hrange : IsClosed (Set.range D)) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ (x : W) (m : ℝ), 0 ≤ m →
      (∀ i, ∀ᵐ ω ∂μ, ‖val i x ω‖ ≤ m) → ‖x‖ ≤ M * (‖D x‖ + L * m) := by
  classical
  set S : ℕ → Set Ω := spanningSets μ
  set f : ℕ → Ω → V →L[ℝ] V := fun n => (S n).indicator fun _ => ContinuousLinearMap.id ℝ V
  have hf : ∀ n, GLUA.IsBoundedField μ (f n) := fun n => GLUA.IsBoundedField.of_bound
    ((stronglyMeasurable_const.indicator (measurableSet_spanningSets μ n)).aestronglyMeasurable)
    1 fun ω => (norm_indicator_le_norm_self _ _).trans ContinuousLinearMap.norm_id_le
  set P : ℕ → W →L[ℝ] (κ → Lp V p μ) := fun n =>
    ContinuousLinearMap.pi fun i => (GLUA.pointwiseOperator (f n) (hf n)).comp (val i)
  have hP : ∀ n x i, P n x i =ᵐ[μ] (S n).indicator (val i x) := fun n x i => by
    filter_upwards [GLUA.coeFn_pointwiseOperator (f n) (hf n) (val i x)] with ω hω
    rw [show P n x i ω = GLUA.pointwiseOperator (f n) (hf n) (val i x) ω from rfl, hω]
    by_cases h : ω ∈ S n <;> simp [f, h]
  have hzeroP : ∀ n x, P n x = 0 ↔ ∀ i, ∀ᵐ ω ∂μ, ω ∈ S n → val i x ω = 0 := fun n x => by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [Pi.zero_apply, Lp.eq_zero_iff_ae_eq_zero]
    constructor <;> intro h <;> filter_upwards [h, hP n x i] with ω h₁ h₂
    · intro hω; simpa [h₂, hω] using h₁
    · by_cases hω : ω ∈ S n <;> simp [h₂, hω, h₁]
  obtain ⟨n, M, hM, hest⟩ := exists_norm_le_add_of_separating (D) P hrange
    (fun m k hmk x hx => (hzeroP m x).2 fun i => ((hzeroP k x).1 hx i).mono fun ω h hω =>
      h (monotone_spanningSets μ hmk hω))
    (fun x _ hx => hval x fun i => by
      rw [Lp.eq_zero_iff_ae_eq_zero]
      filter_upwards [ae_all_iff.2 fun k => (hzeroP k x).1 (hx k) i] with ω h
      exact h (spanningSetsIndex μ ω) (mem_spanningSetsIndex μ ω))
  set L : ℝ := ((μ (S n)) ^ (1 / p.toReal)).toReal
  have hPL : ∀ x (m : ℝ), 0 ≤ m → (∀ i, ∀ᵐ ω ∂μ, ‖val i x ω‖ ≤ m) → ‖P n x‖ ≤ L * m := by
    intro x m hm hx
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg ENNReal.toReal_nonneg hm)).2 fun i => ?_
    have hS : μ.restrict (S n) univ = μ (S n) := by simp
    have h1 : eLpNorm (val i x) p (μ.restrict (S n)) ≤
        μ.restrict (S n) univ ^ p.toReal⁻¹ * ENNReal.ofReal m :=
      eLpNorm_le_of_ae_bound (ae_restrict_of_ae (hx i))
    rw [Lp.norm_def, eLpNorm_congr_ae (hP n x i),
      eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_spanningSets μ n)]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (inv_nonneg.2 ENNReal.toReal_nonneg) (hS ▸ (measure_spanningSets_lt_top μ n).ne))
      ENNReal.ofReal_ne_top) h1).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm, hS, ← one_div]
  exact ⟨M, L, hM, ENNReal.toReal_nonneg, fun x m hm hx =>
    (hest x).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hPL x m hm hx)) hM)⟩

variable [CompleteSpace V]

/-- An operator on the domain of the jets with finite-dimensional kernel and closed range bounds
the norm by its value and a bound of the values, when the values are injective. -/
theorem exists_norm_le_add_sup (J : GLUB.Jets μ p V W) (hval : Function.Injective J.val)
    (D : W →L[ℝ] Lp V p μ) [FiniteDimensional ℝ (LinearMap.ker (D : W →ₗ[ℝ] Lp V p μ))]
    (hrange : IsClosed (Set.range D)) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ (x : W) (m : ℝ), 0 ≤ m → (∀ᵐ ω ∂μ, ‖J.val x ω‖ ≤ m) →
      ‖x‖ ≤ M * (‖D x‖ + L * m) := by
  obtain ⟨M, L, hM, hL, h⟩ := exists_norm_le_add_family_sup (fun _ : Unit => J.val)
    (fun x hx => hval ((hx ()).trans (map_zero _).symm)) D hrange
  exact ⟨M, L, hM, hL, fun x m hm hx => h x m hm fun _ => hx⟩

/-- Zeros of converging quasilinear maps whose values converge in the bound to those of a zero
of the limit converge in the norm, when the linearisation at the limit has finite-dimensional
kernel and closed range. -/
theorem tendsto_zero_of_op_eq_zero {ι : Type*} {l : Filter ι} (J : GLUB.Jets μ p V W)
    (hval : Function.Injective J.val) (c : GLUB.Coefficients μ p V)
    (cn : ι → GLUB.Coefficients μ p V) {ξ : W} {δ : ι → W} {r r₀ : ℝ} (hr₀ : 0 < r₀)
    (hξr : ∀ᵐ ω ∂μ, ‖J.val ξ ω‖ + r₀ ≤ r) (hr0 : 0 ≤ r) (hr : r ≤ c.radius)
    (hrn : ∀ i, r ≤ (cn i).radius) (hξ : c.InBall J ξ) (hzero : c.op J ξ = 0)
    [FiniteDimensional ℝ (LinearMap.ker (c.deriv J hξ : W →ₗ[ℝ] Lp V p μ))]
    (hrange : IsClosed (Set.range (c.deriv J hξ)))
    (hclose : ∀ ε > 0, ∀ᶠ i in l, ∀ᵐ ω ∂μ, ∀ z ∈ closedBall (0 : V) r,
      ‖(cn i).a ω z - c.a ω z‖ ≤ ε ∧ ‖(cn i).Db ω z - c.Db ω z‖ ≤ ε)
    (hb : Tendsto (fun i => eLpNorm (fun ω => (cn i).b ω 0 - c.b ω 0) p μ) l (𝓝 0))
    (hsup : ∀ m > 0, ∀ᶠ i in l, ∀ᵐ ω ∂μ, ‖J.val (δ i) ω‖ ≤ m)
    (hn : ∀ᶠ i in l, (cn i).op J (ξ + δ i) = 0) :
    Tendsto δ l (𝓝 0) := by
  obtain ⟨M, L, hM, -, hest⟩ := exists_norm_le_add_sup J hval (c.deriv J hξ) hrange
  set A := ‖J.dt ξ‖ + ‖J.val ξ‖
  set B := ‖J.dt‖ + J.supConst * ‖J.dt ξ‖ + ‖J.val‖
  set β : ι → ℝ := fun i => (eLpNorm (fun ω => (cn i).b ω 0 - c.b ω 0) p μ).toReal
  have hβ : Tendsto β l (𝓝 0) := by
    simpa [β, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hb
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro η hη
  have hκ : Tendsto (fun m : ℝ => M * (c.bound * (m * B) + L * m)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun m : ℝ => M * (c.bound * (m * B) + L * m) := by fun_prop
    simpa using this.tendsto 0
  have hκ' : Tendsto (fun m : ℝ => M * (c.bound * (m * B))) (𝓝 0) (𝓝 0) := by
    have : Continuous fun m : ℝ => M * (c.bound * (m * B)) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨m, ⟨hm₁, hm₂, hm₃⟩, hm : 0 < m⟩ := (((hκ'.eventually_le_const (show (0 : ℝ) < 1 / 4
    by norm_num)).and ((hκ.eventually_le_const (show 0 < η / 8 by positivity)).and
      (eventually_le_nhds hr₀))).filter_mono nhdsWithin_le_nhds |>.and
        (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hε₀ : Tendsto (fun e : ℝ => M * (e * (‖J.dt‖ + ‖J.val‖)) ⊔ M * (e * A)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun e : ℝ => M * (e * (‖J.dt‖ + ‖J.val‖)) ⊔ M * (e * A) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨e, he, he0 : 0 < e⟩ := (((hε₀.eventually_le_const (show 0 < min (1 / 4) (η / 16) by
    positivity)).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨hs₁, hs₂⟩ := max_le_iff.1 he
  have hsmall : ∀ᶠ i in l, M * β i ≤ η / 16 :=
    Tendsto.eventually_le_const (by positivity : 0 < η / 16) (by simpa using hβ.const_mul M)
  filter_upwards [hsup m hm, hn, hclose e he0, hsmall] with i hi hzi hci hs₃
  replace hs₁ := hs₁.trans (min_le_left _ _)
  replace hs₂ := hs₂.trans (min_le_right _ _)
  have hval' : ∀ᵐ ω ∂μ, ‖J.val (ξ + δ i) ω‖ ≤ r := by
    filter_upwards [hξr, hi, (J.val.map_add ξ (δ i)) ▸ Lp.coeFn_add (J.val ξ) (J.val (δ i))]
      with ω h₁ h₂ h₃
    rw [h₃, Pi.add_apply]
    exact (norm_add_le _ _).trans (by linarith)
  have h1 := c.norm_op_add_sub_deriv_le J hm.le hξ
    (hval'.mono fun ω h => mem_closedBall_zero_iff.2 (h.trans hr)) hi
  have h2 := norm_op_sub_op_le J (c := c) (c' := cn i) he0.le hr0 hr (hrn i) hval' hci
  rw [hzi, zero_sub, norm_neg] at h2
  rw [hzero, sub_zero] at h1
  have h3 : ‖c.deriv J hξ (δ i)‖ ≤
      c.bound * (m * B) * ‖δ i‖ + e * (‖J.dt‖ + ‖J.val‖) * ‖δ i‖ + (e * A + β i) := by
    have h4 := norm_le_norm_sub_add (c.deriv J hξ (δ i)) (c.op J (ξ + δ i))
    rw [norm_sub_rev] at h4
    have h5 : ‖J.dt (ξ + δ i)‖ ≤ ‖J.dt ξ‖ + ‖J.dt‖ * ‖δ i‖ := by
      rw [map_add]; exact (norm_add_le _ _).trans (add_le_add le_rfl (J.dt.le_opNorm _))
    have h6 : ‖J.val (ξ + δ i)‖ ≤ ‖J.val ξ‖ + ‖J.val‖ * ‖δ i‖ := by
      rw [map_add]; exact (norm_add_le _ _).trans (add_le_add le_rfl (J.val.le_opNorm _))
    have h7 := mul_le_mul_of_nonneg_left (add_le_add h5 h6) he0.le
    linear_combination h4 + h1 + h2 + h7
  have h8 := (hest (δ i) m hm.le hi).trans
    (mul_le_mul_of_nonneg_left (add_le_add h3 le_rfl) hM)
  have h9 := mul_le_mul_of_nonneg_right hm₁ (norm_nonneg (δ i))
  have h10 := mul_le_mul_of_nonneg_right hs₁ (norm_nonneg (δ i))
  have h11 : M * (L * m) ≤ η / 8 := by
    have := mul_nonneg hM (mul_nonneg c.bound_nonneg (mul_nonneg hm.le
      (add_nonneg (add_nonneg (norm_nonneg J.dt) (mul_nonneg J.supConst_nonneg
        (norm_nonneg (J.dt ξ)))) (norm_nonneg J.val))))
    linarith
  linarith

end FloerAnalysis
