/-
Points of holomorphic curves over the strip near the ends.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.Ends
import Canon.Lemmas.FloerAnalysis.SheetCurves.TotallyRealTorus
import Mathlib.Analysis.Complex.Hadamard

/-!
# Points of curves near the ends of the strip

Let a map of the strip to the symmetric product of a surface give the points of a curve that tends
to a tuple at an end.  Then the map tends to this tuple off the edges, and near an edge there is one
point near each circle.

## Main results

* `FloerAnalysis.IsEndOf.eventually_map_mem`
* `FloerAnalysis.IsEndOf.eventually_frequently_mem`
-/

open Complex Filter HeegaardFloer Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {g : ℕ} {a b : Fin g → Circle → S} {N : ℂ → S → ℕ∞}
  {l : Filter ℝ} {x : SymmetricProductSpace S g} {v : ℂ → SymmetricProductSpace S g}

/-- The half turn of the strip exchanges its edges and its ends. -/
theorem IsEndOf.halfTurn (h : IsEndOf a b N l x) :
    IsEndOf b a (fun ζ => N (1 - ζ)) (l.map Neg.neg) x := by
  have h1 (s t : ℝ) : 1 - (s + ((-t : ℝ) : ℂ) * I) = ((1 - s : ℝ) : ℂ) + t * I := by
    push_cast
    ring
  refine ⟨fun U hU δ hδ => eventually_map.2 ?_, fun B hB hs => ?_, fun B hB hs => ?_⟩
  · filter_upwards [h.eventually_mem U hU δ hδ] with t ht s hs
    rw [h1]
    exact ht (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · obtain ⟨δ, hδ, h2⟩ := h.exists_upper B hB hs
    refine ⟨δ, hδ, eventually_map.2 ?_⟩
    filter_upwards [h2] with t ht s hs
    rw [h1]
    exact ht (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · obtain ⟨δ, hδ, h2⟩ := h.exists_lower B hB hs
    refine ⟨δ, hδ, eventually_map.2 ?_⟩
    filter_upwards [h2] with t ht s hs
    rw [h1]
    exact ht (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- A point of the strip. -/
theorem add_mul_I_mem_verticalStrip {s t : ℝ} :
    (s + t * I : ℂ) ∈ verticalStrip 0 1 ↔ s ∈ Ioo 0 1 := by
  simp [verticalStrip]

section Sheets

variable [DecidableEq S] (hv : ∀ ζ ∈ verticalStrip 0 1, (∃ p, N ζ p ≠ ⊤) →
  ∀ p, ((points (v ζ)).count p : ℕ∞) = N ζ p)
include hv

/-- If there are no sheets off the set `B`, the points of the map lie in `B`. -/
theorem forall_mem_points_of_eq_zero {ζ : ℂ} (hζ : ζ ∈ verticalStrip 0 1) {B : Set S}
    (h : ∀ p ∉ B, N ζ p = 0) : ∀ p ∈ points (v ζ), p ∈ B := fun p hp => by
  by_contra hB
  have h1 := hv ζ hζ ⟨p, by simp [h p hB]⟩ p
  rw [h p hB, Nat.cast_eq_zero, Multiset.count_eq_zero] at h1
  exact h1 hp

/-- At an end the map tends to the tuple, off the edges. -/
theorem IsEndOf.eventually_map_mem (h : IsEndOf a b N l x) {U : Set (SymmetricProductSpace S g)}
    (hU : U ∈ 𝓝 x) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in l, ∀ s ∈ Icc δ (1 - δ), v (s + t * I) ∈ U := by
  filter_upwards [h.eventually_mem U hU δ hδ] with t ht s hs
  obtain ⟨w, hw, h1⟩ := ht s hs
  convert hw
  refine SymmetricProductSpace.ext (Multiset.ext.2 fun p => Nat.cast_injective (R := ℕ∞) ?_)
  rw [hv _ (add_mul_I_mem_verticalStrip.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    ⟨p, by simp [h1]⟩, h1]
  congr!

/-- At an end the points of the map lie near the circles of the lower edge, near this edge. -/
theorem IsEndOf.exists_forall_mem_points (h : IsEndOf a b N l x) {B : Set S} (hB : IsOpen B)
    (hs : Manifold3.circleSet b ⊆ B) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ᶠ t : ℝ in l, ∀ s ∈ Ioo 0 δ, ∀ p ∈ points (v (s + t * I)), p ∈ B := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_lower B hB hs
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, ?_⟩
  filter_upwards [h1] with t ht s hs
  exact forall_mem_points_of_eq_zero hv
    (add_mul_I_mem_verticalStrip.2 ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩)
    (ht s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩)

/-- At an end there are points of the map near each circle of the lower edge, near this edge. -/
theorem IsEndOf.eventually_frequently_mem [T2Space S] [CompactSpace S] (h : IsEndOf a b N l x)
    (hx : x ∈ torus fun j => range (b j)) (hb : ∀ j, Continuous (b j))
    (hd : Pairwise (Function.onFun Disjoint (range ∘ b)))
    (hvc : ContinuousOn v (verticalStrip 0 1))
    (h0 : ∀ (t : ℝ) (U : Set S), IsOpen U → Manifold3.circleSet b ⊆ U →
      ∀ᶠ ζ in 𝓝[verticalStrip 0 1] (t * I), ∀ p ∈ points (v ζ), p ∈ U) :
    ∀ᶠ t : ℝ in l, ∀ (j : Fin g) (U : Set S), IsOpen U → range (b j) ⊆ U →
      ∃ᶠ ζ in 𝓝[verticalStrip 0 1] (t * I), ∃ p ∈ points (v ζ), p ∈ U := by
  have hcl (j) : IsClosed (range (b j)) := (isCompact_range (hb j)).isClosed
  obtain ⟨W, hW, hWd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun j => 𝓝ˢ (range (b j)))
    fun i j hij => disjoint_nhdsSet_nhdsSet (hcl i) (hcl j) (hd hij)
  have hbW (j : Fin g) : range (b j) ⊆ interior (W j) := subset_interior_iff_mem_nhdsSet.2 (hW j)
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨δ, hδ, hδ1, h1⟩ := h.exists_forall_mem_points hv
    (isOpen_iUnion fun j => isOpen_interior (s := W j))
    (iUnion_mono hbW)
  have h2 := h.eventually_map_mem hv ((isOpenQuotientMap_mk.isOpenMap _
    (isOpen_set_pi finite_univ fun j _ => isOpen_interior (s := W j))).mem_nhds
      ⟨p, fun j _ => hbW j (hp j), rfl⟩) (half_pos hδ)
  filter_upwards [h1, h2] with t h1 h2 j U hU hjU
  -- the segment at the height `t`
  have hδΩ : Ioo 0 δ ×ℂ {t} ⊆ verticalStrip 0 1 := fun ζ hζ => ⟨hζ.1.1, hζ.1.2.trans_le hδ1⟩
  have hclo {s : ℝ} (hs : s ∈ Icc 0 δ) : (s + t * I : ℂ) ∈ closure (Ioo 0 δ ×ℂ {t}) := by
    rw [closure_reProdIm, closure_Ioo hδ.ne, closure_singleton, mem_reProdIm]
    simpa using hs
  have hVo : IsOpen (⋃ (i) (_ : i ≠ j), interior (W i)) :=
    isOpen_biUnion fun i _ => isOpen_interior
  have hdis : Disjoint (interior (W j)) (⋃ (i) (_ : i ≠ j), interior (W i)) :=
    disjoint_iUnion₂_right.2 fun i hi => (hWd hi.symm).mono interior_subset interior_subset
  have hsplit (A : Fin g → Set S) : ⋃ i, A i = A j ∪ ⋃ (i) (_ : i ≠ j), A i :=
    iSup_split_single A j
  have h3 := eventually_exists_mem_points (γ := fun s : ℝ => ((max 0 (min s δ) : ℝ) : ℂ) + t * I)
    (t₀ := δ / 2) (((convex_Ioo 0 δ).linear_preimage reLm).inter
      ((convex_singleton t).linear_preimage imLm)) (hvc.mono hδΩ) (by fun_prop)
    (fun s => hclo ⟨le_max_left _ _, max_le hδ.le (min_le_right _ _)⟩) isOpen_interior hVo hdis
    (fun s => ?_) ?_ 0
  · have h4 := h0 t (U ∩ interior (W j) ∪ ⋃ (i) (_ : i ≠ j), interior (W i))
      ((hU.inter isOpen_interior).union hVo) ?_
    · have hne : (𝓝[Ioo 0 δ ×ℂ {t}] (t * I : ℂ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (by simpa using hclo ⟨le_rfl, hδ.le⟩)
      have h5 : ((max 0 (min 0 δ) : ℝ) : ℂ) + t * I = t * I := by simp [hδ.le]
      rw [h5] at h3
      refine Frequently.filter_mono (Eventually.frequently ?_) (nhdsWithin_mono _ hδΩ)
      filter_upwards [h3, h4.filter_mono (nhdsWithin_mono _ hδΩ)] with ζ ⟨q, hq, hqW⟩ h7
      exact ⟨q, hq, ((h7 q hq).resolve_right (disjoint_left.1 hdis hqW)).1⟩
    · rw [Manifold3.circleSet, hsplit]
      exact union_subset_union (subset_inter hjU (hbW j)) (iUnion₂_mono fun i _ => hbW i)
  · filter_upwards [self_mem_nhdsWithin] with ζ hζ q hq
    rw [← hsplit fun i => interior (W i)]
    refine h1 ζ.re hζ.1 q ?_
    rwa [← show ζ.im = t from hζ.2, re_add_im]
  · have h4 : ((max 0 (min (δ / 2) δ) : ℝ) : ℂ) + t * I = ((δ / 2 : ℝ) : ℂ) + t * I := by
      rw [min_eq_left (half_le_self hδ.le), max_eq_right (half_pos hδ).le]
    rw [h4]
    obtain ⟨q, hq, hqp⟩ := h2 (δ / 2) ⟨le_rfl, by linarith⟩
    refine fun h5 => h5.self_of_nhdsWithin ?_ ⟨q j, ?_, hq j trivial⟩
    · simp [hδ]
    · exact hqp ▸ mem_points_mk.2 ⟨j, rfl⟩

end Sheets

end FloerAnalysis
