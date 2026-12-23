/-
Functions on the square torus with one pole.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusState.Coordinates
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Functions on the square torus with one pole

The functions on `ℂ / (ℤ + iℤ)` that are holomorphic off the point `0` are the constants plus the
combinations of the derivatives of `ζ`. So are their expansions at `0`.

## Main definitions

* `ComplementaryLemmas.TorusState.IsMode`: the Laurent series `a w + d + γ E + ∑ b_k E^(k)`.

## Main results

* `ComplementaryLemmas.TorusState.isMode_of_mem_functionsRegularAway`: the expansions of these functions.
-/

open Complex EynardOrantin.Torus Filter Manifold Manifold.SquareTorus Set
open TopologicalRecursion TopologicalRecursion.SquareTorusCurve
open scoped ContDiff Real Topology

noncomputable section

namespace ComplementaryLemmas.TorusState

attribute [local instance] EynardOrantin.Torus.riemannSurface

/-- The series `a w + d + γ E` plus a combination of the derivatives of `E`. -/
def IsMode (E : LaurentSeries ℂ) (a γ : ℂ) (G : LaurentSeries ℂ) : Prop :=
  ∃ (d : ℂ) (N : ℕ) (b : ℕ → ℂ), b 0 = γ ∧ G = HahnSeries.single 1 a + HahnSeries.single 0 d +
    ∑ k ∈ Finset.range (N + 1), b k • (LaurentSeries.derivative ℂ)^[k] E

/-- The iterated derivatives in a multiple of the coordinate. -/
theorem iterate_deriv_comp_mul_left (s : ℂ) (f : ℂ → ℂ) (k : ℕ) :
    deriv^[k] (fun w => f (s * w)) = fun w => s ^ k * deriv^[k] f (s * w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    funext w
    rw [Function.iterate_succ_apply', ih, deriv_const_mul_field, deriv_comp_mul_left,
      Function.iterate_succ_apply', smul_eq_mul, pow_succ]
    ring

/-- Multiples of the coordinate avoid the periods near `0`. -/
theorem tendsto_mul_nhdsNE {s : ℂ} (hs : s ≠ 0) : Tendsto (fun w => s * w) (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul s).tendsto' 0 0 (mul_zero s)).mono_left
    nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0) using mul_ne_zero hs hw⟩

/-- The expansion of a linear function plus a combination of the derivatives of `ζ`. -/
theorem exists_isMode {s : ℂ} (hs : s ≠ 0) {E : LaurentSeries ℂ}
    (hE : HasLaurentSeriesAt (fun w => thetaLogDeriv (s * w)) E 0) {Φ : ℂ → ℂ} {a d : ℂ} {N : ℕ}
    {b : ℕ → ℂ} (hΦ : ∀ z ∉ periods.lattice,
      Φ z = a * z + d + ∑ k ∈ Finset.range (N + 1), b k * deriv^[k] thetaLogDeriv z) :
    ∃ G, HasLaurentSeriesAt (fun w => Φ (s * w)) G 0 ∧ IsMode E (a * s) (b 0) G := by
  refine ⟨_, Laurent.congr (Laurent.add (Laurent.add
    (Laurent.hasLaurentSeriesAt_single (x := 0) 1 (a * s)) (Laurent.hasLaurentSeriesAt_single 0 d))
      (Laurent.sum (Finset.range (N + 1)) fun k _ => Laurent.smul (b k * (s ^ k)⁻¹)
        (Laurent.hasLaurentSeriesAt_iterate hE k))) ?_, d, N, fun k => b k * (s ^ k)⁻¹, by simp,
        rfl⟩
  filter_upwards [(tendsto_mul_nhdsNE hs).eventually
    (FloerAnalysis.PairFunction.eventually_notMem_lattice 0)] with w hw
  rw [hΦ _ hw, sub_zero, zpow_one, zpow_zero, mul_one, mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iterate_deriv_comp_mul_left]
  field_simp

/-- The values at the points of a torus near `0`. -/
theorem tendsto_proj : Tendsto proj (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2
    ⟨(isLocalHomeomorph_proj.continuous.tendsto' 0 0 proj_zero).mono_left nhdsWithin_le_nhds, by
      filter_upwards [FloerAnalysis.PairFunction.eventually_notMem_lattice 0] with z hz h
      exact hz (mem_lattice_iff.2 h)⟩

/-- A function of `H⁰(Σ - Q)` on the torus lifts to an elliptic function. -/
theorem exists_elliptic {f : SquareTorus → ℂ}
    (hf : (f : Germ (codiscrete SquareTorus) ℂ) ∈ RiemannSurface.functionsRegularAway 0) :
    ∃ H : ℂ → ℂ, (∀ z, ∀ l ∈ periods.lattice, H (z + l) = H z) ∧
      (∀ z ∉ periods.lattice, AnalyticAt ℂ H z) ∧ MeromorphicAt H 0 ∧
        H =ᶠ[𝓝[≠] 0] fun z => f (proj z) := by
  have hdir : Directed (· ≤ ·) fun n : ℕ =>
      RiemannSurface.riemannRochSpace (Finsupp.single (0 : SquareTorus) (n : ℤ)) := by
    refine Monotone.directed_le fun m n hmn => ?_
    rintro _ ⟨g, rfl, hg, hgD⟩
    refine ⟨g, rfl, hg, fun P => (hgD P).trans ?_⟩
    gcongr
    classical
    simp only [Finsupp.single_apply]
    split_ifs
    · exact_mod_cast hmn
    · exact le_rfl
  obtain ⟨n, g, hgf, hg, hgD⟩ := (Submodule.mem_iSup_of_directed _ hdir).1 hf
  have hper : ∀ l ∈ periods.lattice, (g ∘ proj) ∘ (· + l) = g ∘ proj := fun l hl =>
    funext fun z => by
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, proj_add,
        mem_lattice_iff.1 hl, add_zero]
  -- the point in the chart over a point of the plane
  have hpt : ∀ z, ∃ l ∈ periods.lattice, chartAt ℂ (proj z) (proj z) = z + l := fun z => by
    obtain ⟨a, b, he⟩ := exists_int_of_proj_eq (z := z) (proj_chartAt_self (proj z)).symm
    exact ⟨_, int_add_int_mem_lattice a b, he⟩
  have hm : MeromorphicOn (g ∘ proj) univ := fun z _ => by
    obtain ⟨l, hl, he⟩ := hpt z
    have h1 : _root_.MeromorphicAt (g ∘ (chartAt ℂ (proj z)).symm) (chartAt ℂ (proj z) (proj z)) :=
      hg (proj z) trivial
    rw [chartAt_symm, he] at h1
    have h2 := h1.comp_analyticAt (g := (· + l)) (by fun_prop)
    rwa [← hper l hl]
  have ho : ∀ z ∉ periods.lattice, 0 ≤ meromorphicOrderAt (g ∘ proj) z := fun z hz => by
    obtain ⟨l, hl, he⟩ := hpt z
    have h1 := hgD (proj z)
    rw [Finsupp.single_eq_of_ne (fun h => hz (mem_lattice_iff.2 h)), RiemannSurface.order,
      chartAt_symm, he, ← meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, hper l hl] at h1
    simpa using h1
  have h1 := meromorphicNFOn_toMeromorphicNFOn (g ∘ proj) univ
  have h2 : ∀ z, toMeromorphicNFOn (g ∘ proj) univ =ᶠ[𝓝[≠] z] g ∘ proj := fun z =>
    hm.toMeromorphicNFOn_eq_self_on_nhdsNE trivial
  refine ⟨toMeromorphicNFOn (g ∘ proj) univ, fun z l hl => ?_, fun z hz => ?_,
    (h1 (mem_univ 0)).meromorphicAt, (h2 0).trans ?_⟩
  · have h3 := h1 (mem_univ (z + l))
    rw [← meromorphicNFAt_comp_add_const_iff_meromorphicNFAt] at h3
    refine ((h3.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (h1 (mem_univ z))).1 ?_).self_of_nhds
    have ht : Tendsto (· + l) (𝓝[≠] z) (𝓝[≠] (z + l)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_add_const l).tendsto' z _ rfl).mono_left
        nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ z)
          using fun h => ht (add_right_cancel h)⟩
    filter_upwards [ht.eventually (h2 (z + l)), h2 z] with t h4 h5
    rw [Function.comp_apply, h4, h5]
    exact congrFun (hper l hl) t
  · rw [← (h1 (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_congr (h2 z)]
    exact ho z hz
  · have h3 : ∀ᶠ q in 𝓝[≠] (0 : SquareTorus), g q = f q := by
      have h4 : ∀ᶠ q in codiscrete SquareTorus, g q = f q := Germ.coe_eq.1 hgf
      have h5 := disjoint_principal_right.1 (mem_codiscrete.1 h4 0)
      rwa [compl_compl] at h5
    exact tendsto_proj.eventually h3

/-- **The expansion of a function of `H⁰(Σ - Q)`** on the torus: a constant plus a combination of
the derivatives of `E`. -/
theorem isMode_of_mem_functionsRegularAway {c : BoundaryCoordinates SquareTorus 1} {s : ℂ}
    (hs : s ≠ 0) (h0 : c.point 0 = 0) (hc : ∀ w, (c.coord 0).symm w = proj (s * w))
    {E : LaurentSeries ℂ} (hE : HasLaurentSeriesAt (fun w => thetaLogDeriv (s * w)) E 0)
    {f : SquareTorus → ℂ}
    (hf : (f : Germ (codiscrete SquareTorus) ℂ) ∈ RiemannSurface.functionsRegularAway (c.point 0))
    {F : LaurentSeries ℂ} (hF : HasLaurentSeriesAt (f ∘ (c.coord 0).symm) F 0) :
    IsMode E 0 0 F := by
  rw [h0] at hf
  obtain ⟨H, hper, ha, hm, hH⟩ := exists_elliptic hf
  obtain ⟨d, N, b, hb⟩ := exists_eq_add_sum (fun z _ => hper z 1 one_mem)
    (fun z _ => hper z I I_mem) ha hm
  obtain ⟨G, hG, h1⟩ := exists_isMode hs hE (Φ := H) (a := 0) (d := d) (N := N + 1)
    (b := fun k => if k = 0 then 0 else b (k - 1)) fun z hz => by
      rw [hb z hz, Finset.sum_range_succ' _ (N + 1)]
      simp
  rw [Laurent.eq_of_hasLaurentSeriesAt hF hG (by
    filter_upwards [(tendsto_mul_nhdsNE hs).eventually hH] with w hw
    rw [hw, Function.comp_apply, hc])]
  simpa using h1

end ComplementaryLemmas.TorusState

end
