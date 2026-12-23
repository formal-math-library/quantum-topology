/-
Squares and curves of a surface placed in space.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.FlatGraph.GeneralPosition
import Canon.Lemmas.DefectTQFT.RTDefect.FlatGraph.Squares

/-!
# Squares and curves of a surface in space

A closed surface with disjoint squares and finitely many curves is mapped to space so that it is
immersed along them, they are embedded, and the squares stand upright.

## Main results

* `FieldTheoryResults.RTDefect.FlatGraph.exists_immersion`
-/

open Set Filter Topology Module Function
open RibbonGraphB (unitSquare openCube)
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect.FlatGraph

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M]

/-- **Placing squares and curves in space.** -/
theorem exists_immersion {N E : Type*} [Finite N] [Finite E] {κ : N → ℝ × ℝ → M} {c : E → ℝ → M}
    (hκ : ∀ n, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (κ n))
    (hinj : ∀ n n', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, κ n q = κ n' q' → n = n' ∧ q = q')
    (hbij : ∀ n, ∀ q ∈ unitSquare, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (κ n) q))
    (hc : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (c i)) :
    ∃ f : M → ℝ × ℝ × ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f ∧
      InjOn f ((⋃ n, κ n '' unitSquare) ∪ ⋃ i, c i '' Icc 0 1) ∧
      (∀ x ∈ (⋃ n, κ n '' unitSquare) ∪ ⋃ i, c i '' Icc 0 1,
        f x ∈ openCube ∧ Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) f x)) ∧
      ∀ n, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (f ∘ κ n) q (0, 1)).2.2 := by
  set S : Set M := ⋃ n, κ n '' unitSquare with hS
  have hSc : IsCompact S := isCompact_iUnion fun n => isCompact_unitSquare.image (hκ n).continuous
  obtain ⟨χ, hχs, hχ, hχ0⟩ :=
    hSc.isClosed.isOpen_compl.exists_contMDiff_support_eq (n := ⊤) (𝓡 2)
  have hz : ∀ x, χ x = 0 ↔ x ∈ S := fun x => by
    rw [← notMem_support, hχs, notMem_compl_iff]
  obtain ⟨m, ⟨ν⟩⟩ := Finite.exists_equiv_fin N
  let G : N → ℝ × ℝ → ℝ × ℝ × ℝ := fun n q => (2 * (ν n : ℝ) + q.1, 0, q.2)
  have hG : ∀ n q, HasFDerivAt (G n) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) q := fun n q =>
    (hasFDerivAt_fst.const_add _).prodMk ((hasFDerivAt_const _ _).prodMk hasFDerivAt_snd)
  obtain ⟨g, hg, hgκ⟩ := exists_extension hκ hinj hbij (g := G) fun n => by fun_prop
  have hf₀ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun x => ((g x).1, (0 : ℝ), (g x).2.2) :=
    (contDiff_fst.contMDiff.comp hg).prodMk_space (contMDiff_const.prodMk_space
      ((contDiff_snd.comp contDiff_snd).contMDiff.comp hg))
  obtain ⟨h, hh, hpos, hmeet, himm⟩ := exists_generic hχ hf₀ hc
  set F : M → ℝ × ℝ × ℝ := fun x => ((g x).1, (0 : ℝ), (g x).2.2) + χ x • h x with hF
  have hFs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F := hf₀.add (hχ.smul hh)
  have hFS : ∀ n, ∀ q ∈ unitSquare, F (κ n q) = G n q := fun n q hq => by
    have := (hgκ n).self_of_nhdsSet q hq
    simp [hF, this, (hz _).2 (mem_iUnion.2 ⟨n, mem_image_of_mem _ hq⟩), G]
  have hd : ∀ n, ∀ q ∈ unitSquare, HasFDerivAt (F ∘ κ n) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) q := fun n q hq => by
    have h0 : χ (κ n q) = 0 := (hz _).2 (mem_iUnion.2 ⟨n, mem_image_of_mem _ hq⟩)
    have h1 : HasFDerivAt (χ ∘ κ n) (0 : ℝ × ℝ →L[ℝ] ℝ) q := by
      have hd := (((hχ.comp (hκ n)).contDiff).differentiable (by simp) q).hasFDerivAt
      rwa [IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => by
        rw [comp_apply, h0]; exact hχ0 _)] at hd
    have h2 := (((hh.comp (hκ n)).contDiff).differentiable (by simp) q).hasFDerivAt
    have h3 := (hG n q).add (h1.smul h2)
    refine (h3.congr_of_eventuallyEq ?_).congr_fderiv (by simp [h0])
    filter_upwards [(hgκ n).filter_mono (nhds_le_nhdsSet hq)] with y hy
    simp [hF, hy, G]
  have hFi : ∀ x ∈ S ∪ ⋃ i, c i '' Icc 0 1, Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) F x) := by
    intro x hx
    by_cases hxS : x ∈ S
    · obtain ⟨n, q, hq, rfl⟩ := mem_iUnion.1 hxS
      have hcomp := mfderiv_comp q (hFs.mdifferentiableAt (by simp))
        ((hκ n).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv, (hd n q hq).fderiv] at hcomp
      intro v w hvw
      obtain ⟨v, rfl⟩ := (hbij n q hq).2 v
      obtain ⟨w, rfl⟩ := (hbij n q hq).2 w
      have e := (DFunLike.congr_fun hcomp v).trans (hvw.trans (DFunLike.congr_fun hcomp w).symm)
      exact congrArg _ (Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) e)
        (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e))
    · obtain ⟨i, s, -, rfl⟩ := mem_iUnion.1 (hx.resolve_left hxS)
      exact himm i s (mt (hz _).1 hxS)
  have hoff : ∀ x ∉ S, 0 < (F x).2.1 := fun x hx => by
    simpa [hF] using mul_pos ((hχ0 x).lt_of_ne' (mt (hz x).1 hx)) (hpos x)
  have hon : ∀ x ∈ S, (F x).2.1 = 0 := fun x hx => by simp [hF, (hz x).2 hx]
  have hFj : InjOn F (S ∪ ⋃ i, c i '' Icc 0 1) := by
    intro x hx y hy hxy
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · obtain ⟨n, q, hq, rfl⟩ := mem_iUnion.1 hxS
      obtain ⟨n', q', hq', rfl⟩ := mem_iUnion.1 hyS
      rw [hFS n q hq, hFS n' q' hq'] at hxy
      have h1 : 2 * (ν n : ℝ) + q.1 = 2 * (ν n' : ℝ) + q'.1 := congrArg Prod.fst hxy
      have h2 : q.2 = q'.2 := congrArg (fun p => p.2.2) hxy
      have h3 : (ν n : ℕ) = ν n' := by
        have h4 := hq.1
        have h5 := hq'.1
        rcases lt_trichotomy (ν n : ℕ) (ν n') with h | h | h
        · have : (ν n : ℝ) + 1 ≤ ν n' := by exact_mod_cast h
          linarith [h4.2, h5.1]
        · exact h
        · have : (ν n' : ℝ) + 1 ≤ ν n := by exact_mod_cast h
          linarith [h4.1, h5.2]
      obtain rfl := ν.injective (Fin.ext h3)
      rw [Prod.ext (add_left_cancel h1) h2]
    · exact absurd (congrArg (fun p => p.2.1) hxy) ((hon x hxS).trans_lt (hoff y hyS)).ne
    · exact absurd (congrArg (fun p => p.2.1) hxy) ((hon y hyS).trans_lt (hoff x hxS)).ne'
    · obtain ⟨i, s, -, rfl⟩ := mem_iUnion.1 (hx.resolve_left hxS)
      obtain ⟨j, t, -, rfl⟩ := mem_iUnion.1 (hy.resolve_left hyS)
      exact hmeet i j s t (mt (hz _).1 hxS) (mt (hz _).1 hyS) hxy
  obtain ⟨R, hR⟩ := (isCompact_range hFs.continuous).isBounded.exists_norm_le
  let r : ℝ := (2 * (|R| + 1))⁻¹
  have hr : 0 < r := by positivity
  let A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (1 / 2, 1 / 2, 1 / 2) + r • p
  have hA : ∀ p, HasFDerivAt A (r • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p := fun p =>
    ((hasFDerivAt_id p).const_smul r).const_add _
  have hAs : ContDiff ℝ ∞ A := by fun_prop
  refine ⟨A ∘ F, hAs.contMDiff.comp hFs,
    fun x hx y hy e => hFj hx hy ?_, fun x hx => ⟨?_, ?_⟩, fun n q hq => ?_⟩
  · exact smul_right_injective _ hr.ne' (add_left_cancel e)
  · have h1 : ‖r • F x‖ < 1 / 2 := by
      have h2 := (hR _ (mem_range_self x)).trans (le_abs_self R)
      rw [norm_smul, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ (by positivity)]
      linarith
    have h2 := max_lt_iff.1 h1
    have h3 := max_lt_iff.1 h2.2
    have h4 := abs_lt.1 h2.1
    have h5 := abs_lt.1 h3.1
    have h6 := abs_lt.1 h3.2
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [A, comp_apply, Prod.fst_add, Prod.snd_add] <;> linarith
  · rw [mfderiv_comp x (hA _).differentiableAt.mdifferentiableAt (hFs.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, (hA _).fderiv]
    exact (smul_right_injective _ hr.ne').comp (hFi x hx)
  · rw [comp_assoc, ((hA _).comp q (hd n q hq)).fderiv]
    simpa using hr

end FieldTheoryResults.RTDefect.FlatGraph
