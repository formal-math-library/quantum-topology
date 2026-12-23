import Canon.AlgebraicTopology.Operad.Commutative
import Canon.AlgebraicTopology.Operad.Commutative.Sanity
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.UniformSpace.UniformApproximation

open CoordinateFree
open scoped RealInnerProductSpace

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Operad.Commutative

/-- `ℓ²`, the separable infinite-dimensional real Hilbert space (the universe). -/
abbrev H : Type := lp (fun _ : ℕ => ℝ) 2

/-- The standard basis vector `eₖ` of `ℓ²`. -/
def e (k : ℕ) : H := lp.single 2 k (1 : ℝ)

theorem inner_e (k l : ℕ) : ⟪e k, e l⟫ = if k = l then 1 else 0 := by
  rw [e, lp.inner_single_left, e, lp.single_apply]
  by_cases h : k = l
  · subst h; simp
  · simp [h]

theorem orthonormal_e_comp {φ : ℕ → ℕ} (hφ : Function.Injective φ) :
    Orthonormal ℝ fun k => e (φ k) :=
  orthonormal_iff_ite.2 fun k l => by
    rw [inner_e]
    exact if_congr hφ.eq_iff rfl rfl

/-- The linear isometry `ℓ² → ℓ²`, `a ↦ ∑ aₖ vₖ`, of an orthonormal sequence `v`. -/
def iso {v : ℕ → H} (hv : Orthonormal ℝ v) : H →ₗᵢ[ℝ] H :=
  hv.orthogonalFamily.linearIsometry

theorem hasSum_iso {v : ℕ → H} (hv : Orthonormal ℝ v) (a : H) :
    HasSum (fun k => a k • v k) (iso hv a) := by
  have := hv.orthogonalFamily.hasSum_linearIsometry a
  simp only [LinearIsometry.toSpanSingleton_apply] at this
  exact this

theorem iso_single {v : ℕ → H} (hv : Orthonormal ℝ v) (k : ℕ) (c : ℝ) :
    iso hv (lp.single 2 k c) = c • v k := by
  classical
  have := hv.orthogonalFamily.linearIsometry_apply_single (i := k) c
  rw [LinearIsometry.toSpanSingleton_apply] at this
  exact this

theorem iso_congr {v w : ℕ → H} (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w) (h : v = w)
    (a : H) : iso hv a = iso hw a := by
  subst h; rfl

/-- Isometries of mutually orthogonal orthonormal sequences have orthogonal ranges. -/
theorem inner_iso_iso {v w : ℕ → H} (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w)
    (h : ∀ k l, ⟪v k, w l⟫ = 0) (a b : H) : ⟪iso hv a, iso hw b⟫ = 0 := by
  have hk : ∀ k, ⟪v k, iso hw b⟫ = 0 := fun k => by
    have hs := (hasSum_iso hw b).mapL (innerSL ℝ (v k))
    have h0 : (fun l => innerSL ℝ (v k) (b l • w l)) = fun _ => (0 : ℝ) := funext fun l => by
      rw [innerSL_apply_apply, inner_smul_right, h, mul_zero]
    rw [h0, innerSL_apply_apply] at hs
    exact hs.unique hasSum_zero
  have hs := (hasSum_iso hv a).mapL (innerSL ℝ (iso hw b))
  have h0 : (fun k => innerSL ℝ (iso hw b) (a k • v k)) = fun _ => (0 : ℝ) := funext fun k => by
    rw [innerSL_apply_apply, inner_smul_right, real_inner_comm, hk, mul_zero]
  rw [h0, innerSL_apply_apply] at hs
  rw [real_inner_comm]
  exact hs.unique hasSum_zero

/-- The progress `∈ [0, 1]` of the `k`-th move at time `t` (affine on `[1/(k+2), 1/(k+1)]`). -/
def prog (k : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (((k : ℝ) + 1) * ((k : ℝ) + 2) * t - ((k : ℝ) + 1)))

/-- `cos θₖ(t)`. -/
def cs (k : ℕ) (t : ℝ) : ℝ := Real.cos (Real.pi / 2 * prog k t)

/-- `sin θₖ(t)`. -/
def sn (k : ℕ) (t : ℝ) : ℝ := Real.sin (Real.pi / 2 * prog k t)

theorem continuous_prog (k : ℕ) : Continuous (prog k) := by
  unfold prog; fun_prop

theorem prog_zero (k : ℕ) : prog k 0 = 0 := by
  unfold prog
  exact max_eq_left (min_le_of_right_le (by linarith))

theorem prog_one (k : ℕ) : prog k 1 = 1 := by
  unfold prog
  have : (1 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) * 1 - ((k : ℝ) + 1) := by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    nlinarith
  rw [min_eq_left this, max_eq_right zero_le_one]

/-- While the `k`-th move is under way (`sin θₖ ≠ 0`), every later move is complete. -/
theorem cs_mul_sn {k l : ℕ} (hkl : k < l) (t : ℝ) : cs l t * sn k t = 0 := by
  by_cases h0 : prog k t = 0
  · simp [sn, h0]
  have hpos : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) * t - ((k : ℝ) + 1) := by
    by_contra hc
    exact h0 (max_eq_left (min_le_of_right_le (not_lt.1 hc)))
  have hl : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have ht : 1 < ((k : ℝ) + 2) * t := by nlinarith
  have ht0 : 0 < t := by nlinarith
  have hA : ((k : ℝ) + 3) * t ≤ ((l : ℝ) + 2) * t := by nlinarith
  have hB : 0 < ((l : ℝ) + 2) * t - 1 := by nlinarith
  have hC : ((k : ℝ) + 2) * (((l : ℝ) + 2) * t - 1) ≤ ((l : ℝ) + 1) * (((l : ℝ) + 2) * t - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hB.le
  have hD : 1 ≤ ((k : ℝ) + 2) * (((l : ℝ) + 2) * t - 1) := by nlinarith
  have h1 : (1 : ℝ) ≤ ((l : ℝ) + 1) * ((l : ℝ) + 2) * t - ((l : ℝ) + 1) := by nlinarith
  have : prog l t = 1 := by
    unfold prog
    rw [min_eq_left h1, max_eq_right zero_le_one]
  simp [cs, this]

/-- The `k`-th vector of the hotel frame at time `t`. -/
def hv (t : ℝ) (k : ℕ) : H := cs k t • e k + sn k t • e (2 * k + 1)

theorem inner_hv (t : ℝ) (k l : ℕ) : ⟪hv t k, hv t l⟫ = if k = l then 1 else 0 := by
  simp only [hv, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_e]
  have c1 := fun l => cs_mul_sn (show l < 2 * l + 1 by omega) t
  split_ifs
  all_goals first
    | omega
    | (subst_vars
       simp only [mul_one, mul_zero, add_zero, zero_add]
       all_goals first
         | rfl
         | linarith [c1 k]
         | linarith [c1 l]
         | (simp only [cs, sn]
            nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 2 * prog l t)]))

theorem orthonormal_hv (t : ℝ) : Orthonormal ℝ (hv t) :=
  orthonormal_iff_ite.2 (inner_hv t)

/-- The hotel isometry `V t` of `ℓ²`. -/
def V (t : ℝ) : H →ₗᵢ[ℝ] H := iso (orthonormal_hv t)

theorem hv_zero (k : ℕ) : hv 0 k = e k := by
  simp [hv, cs, sn, prog_zero]

theorem hv_one (k : ℕ) : hv 1 k = e (2 * k + 1) := by
  simp [hv, cs, sn, prog_one]

theorem V_zero (a : H) : V 0 a = a := by
  refine (hasSum_iso (orthonormal_hv 0) a).unique ?_
  have := lp.hasSum_single (E := fun _ : ℕ => ℝ) (p := 2) ENNReal.ofNat_ne_top a
  convert this using 1
  funext k
  rw [hv_zero, e, ← lp.single_smul, smul_eq_mul, mul_one]

/-- The odd-coordinate isometry `eₖ ↦ e₂ₖ₊₁`. -/
def odd : H →ₗᵢ[ℝ] H := iso (orthonormal_e_comp (φ := fun k => 2 * k + 1) (by
  intro a b h; simp only at h; omega))

/-- The even-coordinate isometry `eₖ ↦ e₂ₖ`. -/
def even : H →ₗᵢ[ℝ] H := iso (orthonormal_e_comp (φ := fun k => 2 * k) (by
  intro a b h; simp only at h; omega))

theorem V_one (a : H) : V 1 a = odd a := by
  exact iso_congr _ _ (funext hv_one) a

theorem inner_odd_even (a b : H) : ⟪odd a, even b⟫ = 0 :=
  inner_iso_iso _ _ (fun k l => by rw [inner_e]; exact if_neg (by omega)) a b

/-- The hotel path is strongly continuous: `t ↦ V t a` is the uniform limit of the continuous
`t ↦ V t (∑_{k<K} aₖ eₖ) = ∑_{k<K} aₖ (cos θₖ(t) eₖ + sin θₖ(t) e₂ₖ₊₁)`. -/
theorem continuous_V_apply (a : H) : Continuous fun t : ℝ => V t a := by
  let S : ℕ → H := fun K => ∑ k ∈ Finset.range K, lp.single 2 k (a k)
  have hS : Filter.Tendsto S Filter.atTop (nhds a) :=
    (lp.hasSum_single (E := fun _ : ℕ => ℝ) (p := 2) ENNReal.ofNat_ne_top a).tendsto_sum_nat
  refine TendstoUniformly.continuous (F := fun K t => V t (S K)) (p := Filter.atTop) ?_
    (Filter.Frequently.of_forall fun K => ?_)
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hS ε hε] with K hK t
    rw [(V t).isometry.dist_eq, dist_comm]
    exact hK
  · simp only [S, map_sum, V, iso_single]
    refine continuous_finsetSum _ fun k _ => ?_
    have hp := continuous_prog k
    simp only [hv, cs, sn]
    fun_prop

/-- `(t, a) ↦ V t a` is jointly continuous (the `V t` are isometries). -/
theorem continuous_V : Continuous fun p : ℝ × H => V p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => Metric.tendsto_nhds.2 fun ε hε => ?_
  have h₁ : ∀ᶠ q in nhds p, dist (V q.1 p.2) (V p.1 p.2) < ε / 2 :=
    Metric.tendsto_nhds.1 (((continuous_V_apply p.2).comp continuous_fst).tendsto p) _
      (half_pos hε)
  have h₂ : ∀ᶠ q in nhds p, dist q.2 p.2 < ε / 2 :=
    Metric.tendsto_nhds.1 (continuous_snd.tendsto p) _ (half_pos hε)
  filter_upwards [h₁, h₂] with q hq₁ hq₂
  calc dist (V q.1 q.2) (V p.1 p.2)
      ≤ dist (V q.1 q.2) (V q.1 p.2) + dist (V q.1 p.2) (V p.1 p.2) := dist_triangle ..
    _ < ε := by rw [(V q.1).isometry.dist_eq]; linarith

theorem pair_injective (i : ℕ) : Function.Injective fun k => Nat.pair k i :=
  fun _ _ h => (Nat.pair_eq_pair.1 h).1

/-- The `i`-th of countably many mutually orthogonal copies of `ℓ²` in `ℓ²`, `eₖ ↦ e⟨k, i⟩`. -/
def J (i : ℕ) : H →ₗᵢ[ℝ] H := iso (orthonormal_e_comp (pair_injective i))

theorem orthogonalFamily_J (n : ℕ) :
    OrthogonalFamily ℝ (fun _ : Fin n => H) fun i => J i := fun i j hij a b =>
  inner_iso_iso _ _ (fun k l => by
    rw [inner_e]
    exact if_neg fun h => hij (Fin.ext (Nat.pair_eq_pair.1 h).2)) a b

instance : Nontrivial H :=
  ⟨⟨e 0, 0, fun h => by
    have := congrArg (fun x : H => x 0) h
    simp [e] at this⟩⟩

end HT.Witnesses.AlgebraicTopology.Operad.Commutative
