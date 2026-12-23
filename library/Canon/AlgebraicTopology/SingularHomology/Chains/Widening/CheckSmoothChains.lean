import Canon.AlgebraicTopology.SingularHomology.Chains
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Abs


open CategoryTheory Simplicial Opposite
open scoped Manifold ContDiff

noncomputable section

namespace TopCat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

variable {M} in
def IsSmoothSimplex {n : ℕ} (σ : (toSSet.obj (TopCat.of M)) _⦋n⦌) : Prop :=
  ∃ U : Set (Fin (n + 1) → ℝ), IsOpen U ∧ stdSimplex ℝ (Fin (n + 1)) ⊆ U ∧
    ∃ g : (Fin (n + 1) → ℝ) → M, ContMDiffOn 𝓘(ℝ, Fin (n + 1) → ℝ) I ∞ g U ∧
      ∀ x : stdSimplex ℝ (Fin (n + 1)), g x = (TopCat.of M).toSSetObjEquiv _ σ x

def smoothSingularChain (n : ℕ) : Submodule ℤ ((TopCat.of M).SingularChain n) :=
  Finsupp.supported ℤ ℤ {σ | IsSmoothSimplex I σ}

variable {I M}

theorem IsSmoothSimplex.δ {n : ℕ} {σ : (toSSet.obj (TopCat.of M)) _⦋n + 1⦌}
    (hσ : IsSmoothSimplex I σ) (i : Fin (n + 2)) :
    IsSmoothSimplex I ((toSSet.obj (TopCat.of M)).δ i σ) := by
  obtain ⟨U, hU, hΔU, g, hg, hgσ⟩ := hσ
  let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) := FunOnFinite.linearMap ℝ ℝ i.succAbove
  have hL : ContMDiff 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, Fin (n + 2) → ℝ) ∞ L :=
    (LinearMap.toContinuousLinearMap L).contDiff.contMDiff
  refine ⟨L ⁻¹' U, hU.preimage (FunOnFinite.continuous_linearMap ℝ ℝ i.succAbove), ?_,
    g ∘ L, hg.comp hL.contMDiffOn fun x hx => hx, fun x => ?_⟩
  · intro x hx
    exact hΔU (stdSimplex.image_linearMap i.succAbove ⟨x, hx, rfl⟩)
  · have h := hgσ (stdSimplex.map i.succAbove x)
    exact h

theorem singularBoundary_mem_smoothSingularChain (n : ℕ)
    (c : (TopCat.of M).SingularChain (n + 1)) (hc : c ∈ smoothSingularChain I M (n + 1)) :
    (TopCat.of M).singularBoundary n c ∈ smoothSingularChain I M n := by
  have hle : (smoothSingularChain I M (n + 1)).map ((TopCat.of M).singularBoundary n) ≤
      smoothSingularChain I M n := by
    rw [smoothSingularChain, Finsupp.supported_eq_span_single, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    simp only [singularBoundary, Finsupp.linearCombination_single, one_smul, SetLike.mem_coe]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℤ 1 (IsSmoothSimplex.δ hσ i))
  exact hle (Submodule.mem_map_of_mem hc)

def unitIntervalSimplex : (toSSet.obj (TopCat.of ℝ)) _⦋1⦌ :=
  ((TopCat.of ℝ).toSSetObjEquiv _).symm
    ⟨fun x => x.1 1, (continuous_apply 1).comp continuous_subtype_val⟩

theorem unitIntervalSimplex_smooth_boundary_ne_zero :
    Finsupp.single unitIntervalSimplex 1 ∈ smoothSingularChain 𝓘(ℝ, ℝ) ℝ 1 ∧
      (TopCat.of ℝ).singularBoundary 0 (Finsupp.single unitIntervalSimplex 1) ∈
        smoothSingularChain 𝓘(ℝ, ℝ) ℝ 0 ∧
      (TopCat.of ℝ).singularBoundary 0 (Finsupp.single unitIntervalSimplex 1) ≠ 0 := by
  have hs : IsSmoothSimplex 𝓘(ℝ, ℝ) unitIntervalSimplex :=
    ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun x => x 1,
      (contDiff_apply ℝ ℝ (1 : Fin 2)).contMDiff.contMDiffOn, fun x => by
        rw [unitIntervalSimplex, Equiv.apply_symm_apply]
        rfl⟩
  have h1 : Finsupp.single unitIntervalSimplex 1 ∈ smoothSingularChain 𝓘(ℝ, ℝ) ℝ 1 :=
    Finsupp.single_mem_supported ℤ 1 hs
  refine ⟨h1, singularBoundary_mem_smoothSingularChain 0 _ h1, ?_⟩
  obtain ⟨z⟩ : Nonempty (stdSimplex ℝ (Fin 1)) := inferInstance
  have ev : ∀ i : Fin 2, (TopCat.of ℝ).toSSetObjEquiv _
      ((toSSet.obj (TopCat.of ℝ)).δ i unitIntervalSimplex) z =
        ∑ j ∈ Finset.univ.filter (fun j : Fin 1 => i.succAbove j = 1), (z : Fin 1 → ℝ) j := by
    intro i
    change (TopCat.of ℝ).toSSetObjEquiv _ unitIntervalSimplex (stdSimplex.map i.succAbove z) = _
    rw [unitIntervalSimplex, Equiv.apply_symm_apply]
    change (stdSimplex.map i.succAbove z : Fin 2 → ℝ) 1 = _
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have e0 : (TopCat.of ℝ).toSSetObjEquiv _
      ((toSSet.obj (TopCat.of ℝ)).δ 0 unitIntervalSimplex) z = 1 := by
    rw [ev]
    simp
    decide
  have e1 : (TopCat.of ℝ).toSSetObjEquiv _
      ((toSSet.obj (TopCat.of ℝ)).δ 1 unitIntervalSimplex) z = 0 := by
    rw [ev]
    simp
  have hne : (toSSet.obj (TopCat.of ℝ)).δ 0 unitIntervalSimplex ≠
      (toSSet.obj (TopCat.of ℝ)).δ 1 unitIntervalSimplex := by
    intro h
    have h' := e0
    rw [h, e1] at h'
    exact zero_ne_one h'
  have hb : (TopCat.of ℝ).singularBoundary 0 (Finsupp.single unitIntervalSimplex 1) =
      Finsupp.single ((toSSet.obj (TopCat.of ℝ)).δ 0 unitIntervalSimplex) 1 -
        Finsupp.single ((toSSet.obj (TopCat.of ℝ)).δ 1 unitIntervalSimplex) 1 := by
    simp [singularBoundary, Fin.sum_univ_succ, sub_eq_add_neg]
  rw [hb, Ne, sub_eq_zero]
  intro h
  exact hne (Finsupp.single_left_injective one_ne_zero h)

def cornerSimplex : (toSSet.obj (TopCat.of ℝ)) _⦋1⦌ :=
  ((TopCat.of ℝ).toSSetObjEquiv _).symm
    ⟨fun x => |x.1 1 - 1 / 2|,
      (((continuous_apply 1).comp continuous_subtype_val).sub continuous_const).abs⟩

theorem cornerSimplex_not_smooth :
    ¬ IsSmoothSimplex 𝓘(ℝ, ℝ) cornerSimplex ∧
      Finsupp.single cornerSimplex 1 ∉ smoothSingularChain 𝓘(ℝ, ℝ) ℝ 1 := by
  have hns : ¬ IsSmoothSimplex 𝓘(ℝ, ℝ) cornerSimplex := by
    rintro ⟨U, hU, hΔU, g, hg, hgσ⟩
    let p : ℝ → (Fin 2 → ℝ) := fun t => ![1 / 2 - t, 1 / 2 + t]
    have hp : Differentiable ℝ p := by
      rw [differentiable_pi]
      intro i
      fin_cases i
      · exact (differentiable_const _).sub differentiable_id
      · exact (differentiable_const _).add differentiable_id
    have hpΔ : ∀ t : ℝ, |t| ≤ 1 / 2 → p t ∈ stdSimplex ℝ (Fin 2) := by
      intro t ht
      rw [abs_le] at ht
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · simp only [p]
          simp
          linarith
        · simp only [p]
          simp
          linarith
      · simp [p, Fin.sum_univ_two]
        ring
    have hg' : ContDiffOn ℝ ∞ g U := contMDiffOn_iff_contDiffOn.1 hg
    have hgd : DifferentiableAt ℝ g (p 0) :=
      (hg'.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds (hΔU (hpΔ 0 (by norm_num))))
    have hh : DifferentiableAt ℝ (g ∘ p) 0 := hgd.comp 0 (hp 0)
    have heq : (g ∘ p) =ᶠ[nhds 0] (abs : ℝ → ℝ) := by
      have hI : Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∈ nhds (0 : ℝ) :=
        Icc_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [hI] with t ht
      have key : g (p t) = abs (p t 1 - 1 / 2 : ℝ) := by
        have h := hgσ ⟨p t, hpΔ t (abs_le.2 ht)⟩
        rw [cornerSimplex, Equiv.apply_symm_apply] at h
        exact h
      rw [Function.comp_apply, key]
      simp [p]
    exact not_differentiableAt_abs_zero (hh.congr_of_eventuallyEq heq.symm)
  refine ⟨hns, fun h => hns ?_⟩
  rw [smoothSingularChain, Finsupp.mem_supported] at h
  exact h (by simp)

end TopCat
