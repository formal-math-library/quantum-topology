/-
Small windows in an open set.
-/
import Canon.Lemmas.BareCurves.Exact.BranchFunctions
import Canon.Lemmas.BareCurves.Sheets.WindowCover

/-!
# Small windows in an open set

## Main result

* `BareCurves.Sheets.exists_isWindowSystem`: a compact part of an open set is covered by finitely
  many small windows in this set.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}

/-- **Small windows** in the open set `O` cover the compact set `K`.  The functions `ζ l` are a
partition of unity, and the functions `β l` are one where `ζ l` is not zero. -/
theorem exists_isWindowSystem (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
    (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {O : Set X}
    (hO : IsOpen O) (hOi : Disjoint O (range i)) {K : Set X} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ C, IsCompact C ∧ C ⊆ O ∧ ∀ δ > 0, ∃ (N : ℕ) (a κ ζ β : Fin N → X → ℝ),
      IsWindowSystem σ J (range i) a κ ζ ∧ (∀ l x, a l x < -2 → 0 < κ l x) ∧
      (∀ l x, a l x < 0 → ∀ y, a l y < 0 → ‖w x - w y‖ ≤ δ) ∧
      (∀ l, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (ζ l)) ∧ (∀ l x, ζ l x ≠ 0 → x ∈ C) ∧
      (∀ l, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (β l) ∧ ∀ x, β l x ∈ Icc (0 : ℝ) 1 ∧
        (a l x ≤ -4 → β l x = 1) ∧ (-31 / 8 ≤ a l x → β l x = 0)) ∧
      (∀ x, ∑ l, ζ l x ≤ 1) ∧ ∀ x ∈ K, ∑ l, ζ l x = 1 := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  have hwi := hw.isEmbedding.isInducing
  obtain ⟨C, hC, hKC, hCO⟩ := exists_compact_between hK hO hKO
  obtain ⟨U, hU, hUC⟩ := hwi.isOpen_iff.1 (isOpen_interior (s := C))
  obtain ⟨d, hd, hdU⟩ := (hK.image hwi.continuous).exists_thickening_subset_open hU
    (image_subset_iff.2 (hUC ▸ hKC))
  refine ⟨C, hC, hCO, fun δ hδ => ?_⟩
  obtain ⟨N, a, κ, ζ, h, hζ1, hζK⟩ := exists_windows hw hJ hσ hi hc hK (hOi.mono_left hKO)
    (lt_min hδ (half_pos hd))
  have hβ (l) : ∃ β : X → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ β ∧ ∀ x, β x ∈ Icc (0 : ℝ) 1 ∧
      (a l x ≤ -4 → β x = 1) ∧ (-31 / 8 ≤ a l x → β x = 0) := by
    have ha := (h l).1.continuous_left
    obtain ⟨β, h0, h1, hβ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, E)
      (isClosed_le (continuous_const (y := (-31 / 8 : ℝ))) ha)
      (isClosed_le ha (continuous_const (y := (-4 : ℝ))))
      (disjoint_left.2 fun p (h1 : -31 / 8 ≤ a l p) (h2 : a l p ≤ -4) => by linarith)
    exact ⟨β, β.contMDiff, fun x => ⟨hβ x, fun hx => h1 hx, fun hx => h0 hx⟩⟩
  choose β hβ using hβ
  -- only windows that meet `K` are needed
  classical
  let ζ' (l : Fin N) (x : X) : ℝ := if ∃ y ∈ K, ζ l y ≠ 0 then ζ l x else 0
  have hζ' (l) : ζ' l = ζ l ∨ ζ' l = 0 := by
    by_cases hl : ∃ y ∈ K, ζ l y ≠ 0
    exacts [.inl (funext fun x => if_pos hl), .inr (funext fun x => if_neg hl)]
  have hle (l x) : 0 ≤ ζ' l x ∧ ζ' l x ≤ ζ l x := by
    have h1 := (h l).2.2.2.2.2.2.1 x
    rcases hζ' l with h2 | h2
    · exact (congrFun h2 x).symm ▸ ⟨h1, le_rfl⟩
    · exact (congrFun h2 x).symm ▸ ⟨le_rfl, h1⟩
  have hne {l x} (hx : ζ' l x ≠ 0) : (∃ y ∈ K, ζ l y ≠ 0) ∧ a l x ≤ -4 := by
    by_cases hl : ∃ y ∈ K, ζ l y ≠ 0
    · exact ⟨hl, (h l).2.2.2.2.2.2.2 x (by rwa [← show ζ' l x = ζ l x from if_pos hl])⟩
    · exact (hx (if_neg hl)).elim
  have hsm (l) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (ζ' l) := by
    rcases hζ' l with h1 | h1
    exacts [h1 ▸ (h l).2.2.2.2.2.1, h1 ▸ contMDiff_const]
  have hsum (x) : ∑ l, ζ' l x ≤ 1 := (Finset.sum_le_sum fun l _ => (hle l x).2).trans (hζ1 x)
  refine ⟨N, a, κ, ζ', β, ⟨fun l => (h l).1, fun l => (h l).2.2.1, fun l => (hsm l).continuous,
    fun l x => ⟨(hle l x).1, (Finset.single_le_sum (f := fun l => ζ' l x) (fun l _ => (hle l x).1)
      (Finset.mem_univ l)).trans (hsum x)⟩, fun l x hx => (hne hx).2⟩, fun l => (h l).2.1,
    fun l x hx y hy => ((h l).2.2.2.1 x hx y hy).trans (min_le_left _ _), hsm, fun l x hx => ?_, hβ,
    hsum, fun x hx => (Finset.sum_congr rfl fun l _ => ?_).trans (hζK x hx)⟩
  · obtain ⟨⟨y, hy, hyl⟩, hxl⟩ := hne hx
    have h1 := (h l).2.2.2.1 x (hxl.trans_lt (by norm_num)) y
      (((h l).2.2.2.2.2.2.2 y hyl).trans_lt (by norm_num))
    have h2 : x ∈ w ⁻¹' U := hdU (Metric.mem_thickening_iff.2 ⟨w y, mem_image_of_mem w hy,
      (dist_eq_norm _ _).trans_lt ((h1.trans (min_le_right _ _)).trans_lt (half_lt_self hd))⟩)
    exact interior_subset (hUC ▸ h2)
  · by_cases hl : ζ l x = 0
    · exact ((hle l x).1.antisymm' (hl ▸ (hle l x).2)).trans hl.symm
    · exact if_pos ⟨x, hx, hl⟩

end BareCurves.Sheets
