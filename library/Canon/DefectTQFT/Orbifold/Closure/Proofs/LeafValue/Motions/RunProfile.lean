/-
The profiles of the runs of two layers.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingStagger
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Shapes

/-!
# The profiles of the runs

The level of a layer rests about the strands of its own triangles, climbs elsewhere from a place
before all strands to a top beyond them all, comes down a little and stays.  The rims of the
layers are farther across than all of this.

## Main definitions

* `FurtherProofs.Orbifold.IsRunProfile`: what is asked of the profiles of the two layers.

## Main results

* `FurtherProofs.Orbifold.eventually_exists_runProfile`: profiles for a small width.
-/

open Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- **The profiles of the runs of the two layers**, for the width `w` of the crossings and `gap`
of the strands, all strands being within `B` of the middle across: they climb from `start` to the
top at `top` and stay from `stop` on; `first` and `last` are places outside all strands. -/
structure IsRunProfile (g : ℕ) (w gap B start first last top stop : ℝ) (φ : Fin 2 → ℝ → ℝ) :
    Prop where
  bound : ∀ s : RegionStrand g, |rayPlace s - 1 / 2| ≤ B
  attained : ∃ s : RegionStrand g, |rayPlace s - 1 / 2| = B
  smooth : ∀ i, ContDiff ℝ ∞ (φ i)
  range : ∀ i v, φ i v ∈ Icc (-1 : ℝ) 1
  flat : ∀ (x : RegionIndex g) v, |v - rayPlace (.inl x)| ≤ 3 / 2 * w →
    deriv (φ (layerOf x)) v = 0
  before : ∀ i v, v ≤ start → deriv (φ i) v = 0
  beyond : ∀ i v, stop ≤ v → deriv (φ i) v = 0
  nonneg : ∀ i v, v ≤ top → 0 ≤ deriv (φ i) v
  climbs : ∀ i, ∀ v ∈ Ioo start top,
    (∀ x : RegionIndex g, layerOf x = i → 2 * w ≤ |v - rayPlace (.inl x)|) → 0 < deriv (φ i) v
  down : ∀ i, ∀ v ∈ Ioo top stop, deriv (φ i) v < 0
  turn : ∀ i, deriv (φ i) top = 0 ∧ deriv (deriv (φ i)) top < 0
  low : ∀ i, φ i stop < φ i last
  start_lt : start < first
  first_lt : ∀ s : RegionStrand g, first + gap < rayPlace s
  lt_last : ∀ s : RegionStrand g, rayPlace s + gap < last
  last_lt : last < top
  top_lt : top < stop
  inside : 1 / 2 - (B + gap + straightScale (g + 2) / 15) ≤ start ∧
    stop ≤ 1 / 2 + (B + gap + straightScale (g + 2) / 15)
  clear : ∀ v, v ≤ first ∨ last ≤ v → ∀ x : RegionIndex g, 4 * w < |v - rayPlace (.inl x)|

variable {g : ℕ}

/-- **Profiles for every small width.** -/
theorem eventually_exists_runProfile (g : ℕ) : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ gap, w < gap →
    ∃ (B start first last top stop : ℝ) (φ : Fin 2 → ℝ → ℝ),
      IsRunProfile g w gap B start first last top stop φ := by
  classical
  set σ := straightScale (g + 2) / 15 with hσ
  have hσ0 : 0 < σ := div_pos (straightScale_pos _) (by norm_num)
  have hev : ∀ᶠ w in 𝓝[>] (0 : ℝ), 24 * w < σ :=
    ((continuous_const.mul continuous_id).continuousAt.eventually
      (eventually_lt_nhds (by simpa using hσ0))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev, self_mem_nhdsWithin] with w hwσ (hw : 0 < w) gap hgap
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_max_image (Finset.univ : Finset (RegionStrand g))
    (fun s => |rayPlace s - 1 / 2|) ⟨.inl (.inr (0, false)), Finset.mem_univ _⟩
  set B := |rayPlace s₀ - 1 / 2|
  have hB : ∀ s : RegionStrand g, |rayPlace s - 1 / 2| ≤ B := fun s => hs₀ s (Finset.mem_univ s)
  have hB0 : 0 ≤ B := abs_nonneg _
  set start := 1 / 2 - (B + gap + 2 * σ / 3)
  set top := 1 / 2 + (B + gap + σ / 3)
  set stop := 1 / 2 + (B + gap + 2 * σ / 3)
  have hsep : ∀ v : ℝ, ∀ s : RegionStrand g, ∀ d, v ≤ 1 / 2 - (B + d) ∨ 1 / 2 + (B + d) ≤ v →
      d ≤ |v - rayPlace s| := fun v s d hv => by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (hB s)
    rcases hv with h | h
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)
  have hprof : ∀ i : Fin 2, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ u, φ u ∈ Icc (-1 : ℝ) 1) ∧
      (∀ x : {x : RegionIndex g // layerOf x = i}, ∀ u,
        |u - rayPlace (.inl x.1)| ≤ 3 / 2 * w → deriv φ u = 0) ∧
      (∀ u, u ≤ start ∨ stop ≤ u → deriv φ u = 0) ∧
      (∀ u ∈ Icc start top, 0 ≤ deriv φ u) ∧ (∀ u ∈ Icc top stop, deriv φ u ≤ 0) ∧
      (∀ u ∈ Ioo start top, (∀ x : {x : RegionIndex g // layerOf x = i},
        2 * w ≤ |u - rayPlace (.inl x.1)|) → 0 < deriv φ u) ∧
      (∀ u ∈ Ioo top stop, (∀ x : {x : RegionIndex g // layerOf x = i},
        2 * w ≤ |u - rayPlace (.inl x.1)|) → deriv φ u < 0) ∧
      deriv φ top = 0 ∧ deriv (deriv φ) top < 0 := fun i =>
    exists_stairProfile (fun x : {x : RegionIndex g // layerOf x = i} => rayPlace (.inl x.1))
      (by simp only [start, top]; linarith) (by simp only [top, stop]; linarith)
      (by linarith) (by linarith)
      (fun x => by
        linarith [hsep top (.inl x.1) (gap + σ / 3) (.inr (by simp only [top]; linarith))])
  choose φ hφs hφr hflat hout hnn hnp hpos hneg hz h2 using hprof
  have hdown : ∀ i, ∀ v ∈ Ioo top stop, deriv (φ i) v < 0 := fun i v hv => hneg i v hv fun x => by
    linarith [hsep v (.inl x.1) (gap + σ / 3) (.inr (by simp only [top] at hv; linarith [hv.1]))]
  have hlow : ∀ i, φ i stop < φ i top := fun i =>
    strictAntiOn_of_deriv_neg (convex_Icc top stop) (hφs i).continuous.continuousOn
      (fun v hv => hdown i v (by rwa [interior_Icc] at hv))
      (left_mem_Icc.2 (by simp only [top, stop]; linarith))
      (right_mem_Icc.2 (by simp only [top, stop]; linarith))
      (by simp only [top, stop]; linarith)
  obtain ⟨last, hlast, hl₀, hl₁⟩ : ∃ last, (∀ i, φ i stop < φ i last) ∧
      1 / 2 + (B + gap + σ / 6) < last ∧ last < top :=
    ((((eventually_all.2 fun i => ((hφs i).continuous.tendsto top).eventually
      (eventually_gt_nhds (hlow i))).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT
        (show 1 / 2 + (B + gap + σ / 6) < top by simp only [top]; linarith))).exists).imp
        fun v hv => ⟨hv.1, hv.2.1, hv.2.2⟩
  refine ⟨B, start, 1 / 2 - (B + gap + σ / 3), last, top, stop, φ, hB, ⟨s₀, rfl⟩, hφs, hφr,
    fun x v hv => hflat _ ⟨x, rfl⟩ v hv, fun i v hv => hout i v (.inl hv),
    fun i v hv => hout i v (.inr hv), fun i v hv => ?_,
    fun i v hv hx => hpos i v hv fun x => hx _ x.2,
    hdown, fun i => ⟨hz i, h2 i⟩, hlast, by simp only [start]; linarith, fun s => ?_, fun s => ?_,
    hl₁, by simp only [top, stop]; linarith, ⟨?_, ?_⟩, fun v hv x => ?_⟩
  · rcases le_total v start with h | h
    · exact (hout i v (.inl h)).ge
    · exact hnn i v ⟨h, hv⟩
  · linarith [(abs_le.1 (hB s)).1]
  · linarith [(abs_le.1 (hB s)).2]
  · simp only [start, σ]; linarith
  · simp only [stop, σ]; linarith
  · linarith [hsep v (.inl x) (gap + σ / 6) (hv.imp (fun h => by linarith) fun h => by linarith)]

end FurtherProofs.Orbifold

end
