/-
Functions prescribed along finitely many embedded closed curves of a normed space.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extending functions from embedded closed curves

A smooth function given along finitely many pairwise disjoint embedded closed curves of a
finite-dimensional normed space extends to a smooth function on the space.

## Main results

* `Skein.OtherBridge.eventually_parameter_near`, `Skein.OtherBridge.exists_contDiff_along`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

variable {n : ℕ}

/-- Near a point of finitely many disjoint embedded closed curves, all parameters are near the
parameters of that point. -/
theorem eventually_parameter_near {X : Type*} [TopologicalSpace X] [T2Space X]
    {c : Fin n → ℝ → X} (hc : ∀ i, Continuous (c i)) (hper : ∀ i, Periodic (c i) 1)
    (hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, t = s + k) (i : Fin n) (t₀ : ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ z in 𝓝 (c i t₀), ∀ k t, c k t = z → k = i ∧ ∃ m : ℤ, |t - m - t₀| < η := by
  classical
  let A : Fin n → Set ℝ := fun k => if k = i then Icc (t₀ + η) (t₀ + 1 - η) else Icc 0 1
  have hA : IsCompact (⋃ k, c k '' A k) := isCompact_iUnion fun k => by
    by_cases hk : k = i <;> simp only [A, hk, ↓reduceIte] <;> exact isCompact_Icc.image (hc _)
  have hnot : c i t₀ ∉ ⋃ k, c k '' A k := by
    intro hmem
    obtain ⟨k, t, ht, heq⟩ := mem_iUnion.1 hmem
    obtain ⟨hki, m, hm⟩ := hinj k i t t₀ heq
    subst hki
    simp only [A, ↓reduceIte] at ht
    have h1 : ((m : ℝ)) < 0 := by linarith [ht.1]
    have h2 : (-1 : ℝ) < m := by linarith [ht.2]
    have h1' : m < 0 := by exact_mod_cast h1
    have h2' : (-1 : ℤ) < m := by exact_mod_cast h2
    omega
  filter_upwards [hA.isClosed.isOpen_compl.mem_nhds hnot] with z hz k t hkt
  by_cases hk : k = i
  · subst hk
    refine ⟨rfl, ?_⟩
    by_contra hfar
    push Not at hfar
    refine hz (mem_iUnion.2 ⟨k, toIcoMod one_pos t₀ t, ?_, ?_⟩)
    · simp only [A, ↓reduceIte]
      have hI := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) t₀ t
      have hdec := self_sub_toIcoDiv_zsmul (one_pos : (0 : ℝ) < 1) t₀ t
      rw [zsmul_eq_mul, mul_one] at hdec
      have ha := hfar (toIcoDiv one_pos t₀ t)
      have hb := hfar (toIcoDiv one_pos t₀ t + 1)
      push_cast at hb
      rw [hdec, abs_of_nonneg (sub_nonneg.2 hI.1)] at ha
      rw [abs_of_nonpos (by linarith [hI.2])] at hb
      exact ⟨le_sub_iff_add_le'.1 ha, by linarith⟩
    · rw [← hkt]
      conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul (one_pos : (0 : ℝ) < 1) t₀ t]
      exact ((hper k).zsmul _ _).symm
  · refine (hz (mem_iUnion.2 ⟨k, Int.fract t, ?_, ?_⟩)).elim
    · simp only [A, hk, ↓reduceIte]
      exact ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    · rw [← hkt]
      have h := (hper k).sub_int_mul_eq (x := t) ⌊t⌋
      simpa only [mul_one, Int.self_sub_floor] using h

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Extension.**  A smooth periodic function of the parameters of finitely many disjoint
embedded closed curves is the restriction of a smooth function of the space. -/
theorem exists_contDiff_along {c : Fin n → ℝ → V} (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hper : ∀ i, Periodic (c i) 1)
    (hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, t = s + k)
    (hne : ∀ i t, deriv (c i) t ≠ 0) {f : Fin n → ℝ → F} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hfper : ∀ i, Periodic (f i) 1) :
    ∃ G : V → F, ContDiff ℝ ∞ G ∧ ∀ i t, G (c i t) = f i t := by
  let T : V → Set F := fun z => {y | ∀ i t, c i t = z → y = f i t}
  have hT : ∀ z, Convex ℝ (T z) := by
    intro z a ha b hb p q _ _ hpq i t h
    rw [ha i t h, hb i t h, ← add_smul, hpq, one_smul]
  have hclosed : IsClosed (⋃ i, range (c i)) := by
    refine isClosed_iUnion_of_finite fun i => ?_
    rw [← (hper i).image_Icc one_pos 0]
    exact (isCompact_Icc.image (hc i).continuous).isClosed
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞))
    (I := 𝓘(ℝ, V)) hT fun z => by
    by_cases hz : z ∈ ⋃ i, range (c i)
    · obtain ⟨i, t₀, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) (hne i t₀)
      set g : ℝ → ℝ := fun u => l (c i u) with hg
      have hgs : ContDiff ℝ ∞ g := l.contDiff.comp (hc i)
      have hg1 : HasDerivAt g 1 t₀ := hl ▸ l.hasFDerivAt.comp_hasDerivAt t₀
        ((hc i).differentiable (by simp) t₀).hasDerivAt
      have hgd : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) t₀ :=
        hg1.hasFDerivAt.congr_fderiv (by ext; simp)
      set P := hgs.contDiffAt.toOpenPartialHomeomorph g hgd (by simp) with hP
      have hPg : (P : ℝ → ℝ) = g := rfl
      have ht₀ : t₀ ∈ P.source := hgs.contDiffAt.mem_toOpenPartialHomeomorph_source hgd (by simp)
      let O : Set ℝ := P.target ∩ P.symm ⁻¹' {u | deriv g u ≠ 0}
      have hO : IsOpen O := P.symm.continuousOn.isOpen_inter_preimage P.open_target
        (isOpen_ne.preimage (hgs.continuous_deriv (by simp)))
      have hmem : g t₀ ∈ O := by
        refine ⟨hPg ▸ P.map_source ht₀, ?_⟩
        show deriv g (P.symm (g t₀)) ≠ 0
        rw [← hPg, P.left_inv ht₀, hPg, hg1.deriv]
        exact one_ne_zero
      have hψU : ContDiffOn ℝ ∞ (fun z => P.symm (l z)) (l ⁻¹' O) := by
        intro z hz'
        refine ((P.contDiffAt_symm_deriv hz'.2 hz'.1
          (hgs.differentiable (by simp) _).hasDerivAt hgs.contDiffAt).comp z
            l.contDiff.contDiffAt).contDiffWithinAt
      have hleft : ∀ᶠ u in 𝓝 t₀, P.symm (l (c i u)) = u := by
        filter_upwards [P.open_source.mem_nhds ht₀] with u hu
        show P.symm (g u) = u
        rw [← hPg, P.left_inv hu]
      obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hleft
      refine ⟨l ⁻¹' O ∩ {z | ∀ k t, c k t = z → k = i ∧ ∃ m : ℤ, |t - m - t₀| < η},
        inter_mem ((hO.preimage l.continuous).mem_nhds hmem)
          (eventually_parameter_near (fun i => (hc i).continuous) hper hinj i t₀ hη),
        fun z => f i (P.symm (l z)),
        ((hf i).comp_contDiffOn (hψU.mono inter_subset_left)).contMDiffOn, ?_⟩
      rintro z ⟨-, hz'⟩ k t hkt
      obtain ⟨rfl, m, hm⟩ := hz' k t hkt
      have h1 : c k (t - m) = z := by
        rw [← hkt]
        simpa using (hper k).sub_int_mul_eq (x := t) m
      show f k (P.symm (l z)) = f k t
      rw [← h1, hball (by rwa [Real.dist_eq])]
      simpa using (hfper k).sub_int_mul_eq (x := t) m
    · exact ⟨(⋃ i, range (c i))ᶜ, hclosed.isOpen_compl.mem_nhds hz, fun _ => 0, contMDiffOn_const,
        fun y hy i t h => (hy (mem_iUnion.2 ⟨i, t, h⟩)).elim⟩
  exact ⟨G, G.contMDiff.contDiff, fun i t => hG (c i t) i t rfl⟩

end Skein.OtherBridge
