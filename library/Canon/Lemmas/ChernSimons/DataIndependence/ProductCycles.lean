/-
Three-cycles of the product of the bundles of two universal data.
-/
import Canon.Lemmas.ChernSimons.UniversalClass.Independence
import Canon.Lemmas.FurtherTheory.ChernSimons.Caps
import Canon.Lemmas.Geometry.Manifold.ChainPrism
import Canon.Lemmas.Geometry.Manifold.LowDimensionalCycles

/-!
# Three-cycles of the product of two universal bundles

The product of the total spaces of the bundles of two universal data has smooth extensions, and
smooth maps of manifolds of dimension at most three into it are homotopic to constant maps.  So an
additive function on its three-chains that vanishes on boundaries vanishes on cycles.

## Main results

* `ChernSimons.UniversalData.hasSmoothExtensions_prod`: the extensions.
* `ChernSimons.UniversalData.map_eq_zero_of_chainBoundary_eq_zero`: the vanishing on cycles.
-/

open Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

/-- A product of two manifolds with smooth extensions has smooth extensions. -/
theorem Manifold.HasSmoothExtensions.prod {E E' H H' : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'} {N N' : Type}
    [TopologicalSpace N] [ChartedSpace H N] [TopologicalSpace N'] [ChartedSpace H' N']
    (h : HasSmoothExtensions J N) (h' : HasSmoothExtensions J' N') :
    HasSmoothExtensions (J.prod J') (N × N') := by
  intro X _ _ _ hX W K hW hK hKW g hg
  obtain ⟨f, hf, hfg⟩ := h X hX W K hW hK hKW (fun x => (g x).1) (contMDiff_fst.comp_contMDiffOn hg)
  obtain ⟨f', hf', hfg'⟩ :=
    h' X hX W K hW hK hKW (fun x => (g x).2) (contMDiff_snd.comp_contMDiffOn hg)
  exact ⟨fun x => (f x, f' x), hf.prodMk hf', fun x hx => Prod.ext (hfg x hx) (hfg' x hx)⟩

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D D' : UniversalData I G ξ lam)

/-- The product of the total spaces of two universal bundles has smooth extensions. -/
theorem hasSmoothExtensions_prod :
    HasSmoothExtensions (D.IP.prod D'.IP) (D.bundle.E × D'.bundle.E) :=
  D.hasSmoothExtensions.prod D'.hasSmoothExtensions

variable {A : Type*} [AddCommGroup A]
  {T : (SmoothSimplex (D.IP.prod D'.IP) (D.bundle.E × D'.bundle.E) 3 →₀ ℤ) →+ A}
  (hT : ∀ w, T (chainBoundary 3 w) = 0)

include hT

/-- An additive function that vanishes on boundaries vanishes on the image of a cycle of a manifold
of dimension at most three. -/
theorem map_pushChain_eq_zero_prod {EM HM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace HM M]
    [IsManifold IM ∞ M] (hdim : Module.finrank ℝ EM ≤ 3) {g : M → D.bundle.E × D'.bundle.E}
    (hg : ContMDiff IM (D.IP.prod D'.IP) ∞ g) {x : SmoothSimplex IM M 3 →₀ ℤ}
    (hx : chainBoundary 2 x = 0) : T (pushChain hg 3 x) = 0 := by
  obtain ⟨e⟩ := D.nonempty_total
  obtain ⟨e'⟩ := D'.nonempty_total
  obtain ⟨K, hK, hK0, hK1⟩ := D.exists_nullHomotopy hdim (contMDiff_fst.comp hg) e
  obtain ⟨K', hK', hK0', hK1'⟩ := D'.exists_nullHomotopy hdim (contMDiff_snd.comp hg) e'
  obtain ⟨w, hw⟩ := exists_chainBoundary_eq_of_homotopy (hK.prodMk hK') hg
    (contMDiff_const (c := (e, e'))) (fun m => Prod.ext (hK0 m) (hK0' m))
    (fun m => Prod.ext (hK1 m) (hK1' m)) hx
  have hc : ∀ y : SmoothSimplex IM M 3 →₀ ℤ,
      T (pushChain (f := fun _ : M => (e, e')) contMDiff_const 3 y) = 0 := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | single σ n =>
      have h := congrArg T (chainBoundary_const (D.IP.prod D'.IP) 1 (e, e'))
      rw [hT] at h
      rw [← Finsupp.smul_single_one σ n, map_smul, map_zsmul, pushChain_single]
      exact (congrArg (n • ·) h.symm).trans (smul_zero n)
  have h := hT w
  rw [hw, map_sub, hc, zero_sub, neg_eq_zero] at h
  exact h

/-- **An additive function on the three-chains of the product of two universal bundles that vanishes
on boundaries vanishes on cycles.** -/
theorem map_eq_zero_of_chainBoundary_eq_zero
    {c : SmoothSimplex (D.IP.prod D'.IP) (D.bundle.E × D'.bundle.E) 3 →₀ ℤ}
    (hc : chainBoundary 2 c = 0) : T c = 0 := by
  obtain ⟨e⟩ := D.nonempty_total
  obtain ⟨e'⟩ := D'.nonempty_total
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact eq_zero_of_chainBoundary_eq_zero (D.hasSmoothExtensions_prod D') T
    (fun g hg x hx => D.map_pushChain_eq_zero_prod D' hT (by simp) hg hx)
    (fun g hg x hx => D.map_pushChain_eq_zero_prod D' hT (by simp) hg hx) (e, e') hc

end ChernSimons.UniversalData
