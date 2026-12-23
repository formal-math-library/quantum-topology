/-
Joint bounds for products of pointwise bounded families of functionals.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Closure
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.Smoothly
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.SmoothlyMaps
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.BoundedValues
import Canon.Lemmas.FieldTheory.BV.ObservableMul

/-!
# Products of bounded families

If two families of functionals with supports in compact sets are bounded on each smooth array,
their tensor products are bounded on each smooth array jointly: else rescaled members would give
functionals that tend to zero on arrays that tend to zero smoothly, with values away from zero.

## Main results

* `BVTheory.exists_bound_tensor`: tensor products.
* `BVTheory.exists_bound_observableMul`: products of observables.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {k l : ℕ}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Constants that tend to zero do so smoothly. -/
theorem tendstoSmoothly_zero_const {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    TendstoSmoothly (𝓡 n) (fun j (_ : M) => c j) fun _ => (0 : ℝ) := by
  refine ⟨fun j => contMDiff_const, contMDiff_const, fun r L hL C hC => ?_⟩
  have h1 : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun _ : M => (1 : ℝ) := contMDiff_const
  have e : ∀ a : ℝ, L (fun _ => a) = a • L fun _ => 1 := fun a => by
    rw [← hL.map_smul a _ h1]
    exact congrArg L (funext fun _ => (mul_one a).symm)
  obtain ⟨b, hb⟩ := hC.exists_bound_of_continuousOn (hL.contMDiff_apply _ h1).continuous.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hc (ε / (|b| + 1)) (by positivity)] with j hj x hx
  rw [dist_eq_norm, e 0, e (c j), zero_smul, Pi.zero_apply, zero_sub, norm_neg, Pi.smul_apply,
    norm_smul]
  rw [dist_zero_right] at hj
  calc ‖c j‖ * ‖L (fun _ => (1 : ℝ)) x‖ ≤ ‖c j‖ * (|b| + 1) :=
        mul_le_mul_of_nonneg_left ((hb x hx).trans (by linarith [le_abs_self b])) (norm_nonneg _)
    _ < ε := (lt_div_iff₀ (by positivity)).1 hj

variable {ι κ : Type*} {S : Set ι} {S' : Set κ} {F : ι → Functional E k} {G : κ → Functional E l}

/-- **Tensor products of bounded families are bounded jointly.** -/
theorem exists_bound_tensor (hF : ∀ b ∈ S, IsDistribution (F b)) {KF : Set (Fin k → M)}
    (hKF : IsCompact KF) (hFK : ∀ b ∈ S, distSupport (F b) ⊆ KF)
    (hFb : ∀ v, IsSmoothKernel v → ∃ c : ℝ, ∀ b ∈ S, |F b v| ≤ c)
    (hG : ∀ b ∈ S', IsDistribution (G b)) {DG : Set M} (hDG : IsCompact DG)
    (hGK : ∀ b ∈ S', distSupport (G b) ⊆ univ.pi fun _ => DG)
    (hGb : ∀ v, IsSmoothKernel v → ∃ c : ℝ, ∀ b ∈ S', |G b v| ≤ c)
    {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    ∃ c : ℝ, ∀ b ∈ S, ∀ b' ∈ S', |tensor (F b) (G b') s| ≤ c := by
  have hsl : ∀ b' ∈ S', IsSmoothKernel (fun x α => G b' (tensorSlice x α s) : Kernel E k) :=
    fun b' hb' => isSmoothKernel_apply_tensorSlice (hG b' hb')
      ((isCompact_univ_pi fun _ => hDG).of_isClosed_subset (isClosed_distSupport _) (hGK b' hb')) hs
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- with no points the slices are one constant array
    rcases S'.eq_empty_or_nonempty with rfl | -
    · exact ⟨0, fun _ _ _ h => absurd h (notMem_empty _)⟩
    obtain ⟨c, hc⟩ := hFb ((fun _ _ => (1 : ℝ)) : Kernel E 0)
      (contMDiff_pi_space.2 fun _ => contMDiff_const)
    obtain ⟨c', hc'⟩ := hGb (tensorSlice (Fin.elim0) (Fin.elim0) s) (hs.tensorSlice _ _)
    refine ⟨|c'| * |c|, fun b hb b' hb' => ?_⟩
    have e : (fun x α => G b' (tensorSlice x α s) : Kernel E 0) =
        G b' (tensorSlice Fin.elim0 Fin.elim0 s) • ((fun _ _ => (1 : ℝ)) : Kernel E 0) := by
      funext x α
      simp [Subsingleton.elim x Fin.elim0, Subsingleton.elim α Fin.elim0]
    rw [tensor_apply, e, (hF b hb).map_smul _ _ ((isAdmissible_iff
      (hKF.of_isClosed_subset (isClosed_distSupport _) (hFK b hb))).2
      (contMDiff_pi_space.2 fun _ => contMDiff_const)), abs_mul]
    exact mul_le_mul ((hc' b' hb').trans (le_abs_self _)) ((hc b hb).trans (le_abs_self _))
      (abs_nonneg _) (abs_nonneg _)
  by_contra hn
  push Not at hn
  choose b hb b' hb' hlt using fun j : ℕ => hn (((j : ℝ) + 1) ^ 2)
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hzero : ∀ {f : ℕ → ℝ}, (∃ c, ∀ j, |f j| ≤ c) →
      Tendsto (fun j => ε j * f j) atTop (𝓝 0) := fun {f} ⟨c, hc⟩ =>
    squeeze_zero_norm (a := fun j => ε j * c) (fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ ε j by simp only [ε]; positivity)]
      exact mul_le_mul_of_nonneg_left (hc j) (by simp only [ε]; positivity))
      (by simpa using hε.mul_const c)
  have hsupp : ∀ {k : ℕ} {H : Functional E k} {C : Set M}, IsCompact C →
      distSupport H ⊆ (univ.pi fun _ => C) → HasCompactSupportIn H univ := fun {_ _ C} hC h =>
    ⟨C, subset_univ _, hC, h⟩
  have hH : ∀ j, IsDistribution (ε j • G (b' j)) := fun j =>
    ((hG _ (hb' j)).smul_spec (hsupp hDG (hGK _ (hb' j))) (ε j)).1
  have hsub : ∀ {k : ℕ} {H : Functional E k} (c : ℝ), distSupport (c • H) ⊆ distSupport H :=
    fun {k H} c x hx W hW hxW =>
      let ⟨v, hv, hvW, hne⟩ := hx W hW hxW
      ⟨v, hv, hvW, fun h0 => hne (by simp [h0])⟩
  -- the rescaled slices tend to zero smoothly
  have harr : TendstoSmoothly (powModel n k)
      (fun j => (fun x α => (ε j • G (b' j)) (tensorSlice x α s) : Kernel E k)) 0 := by
    refine tendstoSmoothly_pi fun α => ?_
    have hσ : ContMDiff ((powModel n k).prod (powModel n l)) 𝓘(ℝ, (Fin l → Fin E.size) → ℝ) ∞
        fun q : (Fin k → M) × (Fin l → M) => tensorSlice q.1 α s q.2 :=
      contMDiff_pi_space.2 fun β => contMDiff_const.mul
        ((contMDiff_pi_space.1 hs (Fin.append α β)).comp contMDiff_append)
    have h := TendstoSmoothly.apply_family (H := fun j (_ : M) => ε j • G (b' j))
      (H₀ := fun _ => (0 : Functional E l)) (fun j _ => hH j)
      (fun _ => (observableTerms E l (univ : Set M) 0).zero_mem.1)
      (fun _ _ => ⟨univ.pi fun _ => DG, isCompact_univ_pi fun _ => hDG, fun _ _ =>
        ⟨fun j => (hsub _).trans (hGK _ (hb' j)), by rw [distSupport_zero]; exact empty_subset _⟩⟩)
      (fun v hv => by
        obtain ⟨c, hc⟩ := hGb v hv
        exact tendstoSmoothly_zero_const (hzero ⟨c, fun j => hc _ (hb' j)⟩))
      (⟨0, hk⟩ : Fin k) (σ := fun _ x => tensorSlice x α s) (σ₀ := fun x => tensorSlice x α s)
      (tendstoSmoothly_const hσ)
    exact h
  have hlim := tendsto_apply_of_tendstoSmoothly (F := fun j => ε j • F (b j))
    (F₀ := (0 : Functional E k)) (K := KF) (fun j => ?_)
    (observableTerms E k (univ : Set M) 0).zero_mem.1 hKF
    (fun j => (hsub _).trans (hFK _ (hb j))) (by rw [distSupport_zero]; exact empty_subset _)
    (fun v hv => by
      obtain ⟨c, hc⟩ := hFb v hv
      exact hzero ⟨c, fun j => hc _ (hb j)⟩) harr
  swap
  · exact ((hF _ (hb j)).smul_spec (hsupp
      (isCompact_iUnion fun a => hKF.image (continuous_apply a))
      fun x hx a _ => mem_iUnion.2 ⟨a, x, hFK _ (hb j) hx, rfl⟩) (ε j)).1
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.1 hlim 1 one_pos).exists
  have e : (fun x α => (ε j • G (b' j)) (tensorSlice x α s) : Kernel E k) =
      ε j • fun x α => G (b' j) (tensorSlice x α s) := rfl
  rw [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs, e, Pi.smul_apply, smul_eq_mul,
    (hF _ (hb j)).map_smul _ _ ((isAdmissible_iff
      (hKF.of_isClosed_subset (isClosed_distSupport _) (hFK _ (hb j)))).2 (hsl _ (hb' j))),
    ← mul_assoc, abs_mul, ← tensor_apply (F (b j)) (G (b' j)) s] at hj
  have hlt' := mul_lt_mul_of_pos_left (hlt j) (show 0 < |ε j * ε j| by simp only [ε]; positivity)
  have h1 : |ε j * ε j| * ((j : ℝ) + 1) ^ 2 = 1 := by
    rw [abs_of_pos (by simp only [ε]; positivity)]
    simp only [ε]
    field_simp
  linarith

/-- **Products of bounded families of Taylor sequences are bounded jointly** on smooth arrays. -/
theorem exists_bound_observableMul {A : ι → Jet E} {B : κ → Jet E}
    (hA : ∀ b ∈ S, ∀ i, IsDistribution (A b i)) (hB : ∀ b ∈ S', ∀ i, IsDistribution (B b i))
    (m : ℕ)
    (hAK : ∀ i ≤ m, ∃ D : Set M, IsCompact D ∧ ∀ b ∈ S, distSupport (A b i) ⊆ univ.pi fun _ => D)
    (hBK : ∀ i ≤ m, ∃ D : Set M, IsCompact D ∧ ∀ b ∈ S', distSupport (B b i) ⊆ univ.pi fun _ => D)
    (hAb : ∀ i ≤ m, ∀ v : Kernel E i, IsSmoothKernel v → ∃ c : ℝ, ∀ b ∈ S, |A b i v| ≤ c)
    (hBb : ∀ i ≤ m, ∀ v : Kernel E i, IsSmoothKernel v → ∃ c : ℝ, ∀ b ∈ S', |B b i v| ≤ c)
    {s : Kernel E m} (hs : IsSmoothKernel s) :
    ∃ c : ℝ, ∀ b ∈ S, ∀ b' ∈ S', |observableMul (A b) (B b') m s| ≤ c := by
  simp only [observableMul, onSmooth_apply _ hs, jetMul, Finset.sum_apply]
  obtain ⟨c, hc⟩ := exists_bound_sum (S := S ×ˢ S') (Finset.univ : Finset (Finset.antidiagonal m))
    (f := fun p q => castFunctional (Finset.mem_antidiagonal.mp p.2)
      (shuffleProduct (A q.1 p.1.1) (B q.2 p.1.2)) s) fun p _ => by
    have hp := Finset.mem_antidiagonal.mp p.2
    obtain ⟨D, hD, hDs⟩ := hAK p.1.1 (by omega)
    obtain ⟨D', hD', hDs'⟩ := hBK p.1.2 (by omega)
    obtain ⟨c, hc⟩ := exists_bound_sum (S := S ×ˢ S') (shuffles p.1.1 p.1.2)
      (f := fun π q => tensor (A q.1 p.1.1) (B q.2 p.1.2) (reindex π (castKernel hp.symm s)))
      fun π _ => by
      obtain ⟨c, hc⟩ := exists_bound_tensor (S := S) (S' := S') (fun b hb => hA b hb p.1.1)
        (isCompact_univ_pi fun _ => hD) hDs (hAb _ (by omega)) (fun b hb => hB b hb p.1.2) hD' hDs'
        (hBb _ (by omega)) ((hs.castKernel hp.symm).reindex π)
      exact ⟨c, fun q hq => hc _ hq.1 _ hq.2⟩
    exact ⟨c, fun q hq => by
      simpa [castFunctional, shuffleProduct] using hc q hq⟩
  exact ⟨c, fun b hb b' hb' => hc (b, b') ⟨hb, hb'⟩⟩

end BVTheory
