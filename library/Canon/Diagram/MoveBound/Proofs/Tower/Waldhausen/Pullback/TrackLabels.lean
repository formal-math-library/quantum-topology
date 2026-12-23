/-
Labels for tracks from points of the boundary of a cut target.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CollapseLift
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.SurfaceSides
import Mathlib.Analysis.Convex.Join

/-!
# Vertices on the side of a label

The map that closes the bands is one to one on every tetrahedron of the cut of a target.  A point
of the cut with a label on its side has a vertex of its carrier with the label on its side.

## Main results

* `LowDimensionalTopology.Tower.IsBandCollapse.injOn_member`: the map back on a tetrahedron.
* `LowDimensionalTopology.Tower.IsBandCollapse.exists_vertex_sideLabel`: a vertex for a label.
* `LowDimensionalTopology.Tower.exists_eq_segment_of_notMem`: a point of a simplex off the face of a vertex.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A point of a hull off the hull of the other points is on a segment from the vertex. -/
theorem exists_eq_segment_of_notMem {E : Type*} [AddCommGroup E] [Module ℝ E] {t : Set E}
    {z v : E} (hz : z ∈ t) (hv : v ∈ convexHull ℝ t) (hn : v ∉ convexHull ℝ (t \ {z})) :
    ∃ r ∈ convexHull ℝ t, ∃ μ ∈ Ioc (0 : ℝ) 1, v = μ • z + (1 - μ) • r := by
  rcases (t \ {z}).eq_empty_or_nonempty with h | h
  · rw [subset_antisymm (fun x hx => by_contra fun hne => h.subset ⟨hx, hne⟩)
      (singleton_subset_iff.2 hz), convexHull_singleton, mem_singleton_iff] at hv
    exact ⟨z, subset_convexHull ℝ t hz, 1, ⟨zero_lt_one, le_rfl⟩, by simp [hv]⟩
  · rw [← insert_sdiff_self_of_mem hz, convexHull_insert h] at hv
    obtain ⟨_, rfl, r, hr, hvr⟩ := mem_convexJoin.1 hv
    obtain ⟨μ, μ', hμ, hμ', hsum, rfl⟩ := hvr
    obtain rfl : μ' = 1 - μ := by linarith
    refine ⟨r, convexHull_mono sdiff_subset hr, μ, ⟨hμ.lt_of_ne fun e => hn ?_, by linarith⟩, rfl⟩
    rw [← e]
    simpa using hr

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {y : Fin (tetraList d).length × Fin 10 → ℕ} {s j : ℕ} {dZ : ℕ × List (List ℕ)}
  {L Q : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  (hc : IsBandCollapse d V y dZ L Q)
include hc

/-- **The map back is one to one on a tetrahedron.** -/
theorem IsBandCollapse.injOn_member {m : List ℕ} (hm : m ∈ dZ.2) :
    InjOn Q {u | u ∈ stdSimplex ℝ (Fin (dZ.1 + 1)) ∧
      ∀ i : Fin (dZ.1 + 1), (i : ℕ) ∉ m → u i = 0} := by
  intro a ha b hb hab
  have hS : ∀ {u}, u ∈ {u | u ∈ stdSimplex ℝ (Fin (dZ.1 + 1)) ∧
      ∀ i : Fin (dZ.1 + 1), (i : ℕ) ∉ m → u i = 0} → u ∈ tetrahedraSpace dZ :=
    fun hu => NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨m, hm, hu.1, hu.2⟩
  by_contra hne
  by_cases hband : Q a ∈ placedBand V y {0}
  · set c := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b with hcdef
    have hc' : c ∈ tetrahedraSpace dZ := hS
      ⟨convex_stdSimplex ℝ _ ha.1 hb.1 (by norm_num) (by norm_num) (by norm_num),
        fun i hi => by simp [c, ha.2 i hi, hb.2 i hi]⟩
    have hsub : ({a, b, c} : Set (Fin (dZ.1 + 1) → ℝ)) ⊆ tetrahedraSpace dZ ∩ Q ⁻¹' {Q a} := by
      rintro x (rfl | rfl | rfl)
      exacts [⟨hS ha, rfl⟩, ⟨hS hb, hab.symm⟩,
        ⟨hc', show Q _ = Q a by rw [map_add, map_smul, map_smul, ← hab, ← add_smul]; norm_num⟩]
    have hfin : (tetrahedraSpace dZ ∩ Q ⁻¹' {Q a}).Finite :=
      Set.finite_of_ncard_ne_zero (by rw [hc.two _ hband]; norm_num)
    have hac : a ≠ c := fun e => hne (by
      funext i
      have := congrFun e i
      simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith)
    have hbc : b ≠ c := fun e => hne (by
      funext i
      have := congrFun e i
      simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith)
    have := Set.ncard_le_ncard hsub hfin
    rw [hc.two _ hband, Set.ncard_eq_three.2 ⟨a, b, c, hne, hac, hbc, rfl⟩] at this
    omega
  · exact hne (hc.injOn ⟨hS ha, hband⟩ ⟨hS hb, show Q b ∉ _ from hab ▸ hband⟩ hab)

variable (hd : IsTetrahedronList d) (hy : IsTargetCut s j d V y)
include hd hy

/-- **A vertex for a label on the side of a point.** -/
theorem IsBandCollapse.exists_vertex_sideLabel {u : Fin (dZ.1 + 1) → ℝ}
    (hu : u ∈ tetrahedraSpace dZ) {i : Fin (d.1 + 1)}
    (hi : IsSideLabel (placedBand V y {0}) (L u) i) :
    ∃ c, u c ≠ 0 ∧ (c : ℕ) ∈ dZ.2.flatten ∧ L (Pi.single c 1) i ≠ 0 ∧
      IsSideLabel (placedBand V y {0}) (L (Pi.single c 1)) i := by
  classical
  obtain ⟨m, hm, hu1, hum⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hu
  have hflat : ∀ c, u c ≠ 0 → (c : ℕ) ∈ m := fun c h => not_not.1 fun hn => h (hum c hn)
  have hvert : ∀ c, u c ≠ 0 → Pi.single c (1 : ℝ) ∈ tetrahedraSpace dZ := fun c h =>
    NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨m, hm, single_mem_stdSimplex ℝ c,
      fun v hv => Pi.single_eq_of_ne (M := fun _ => ℝ) (fun e : v = c => hv (e ▸ hflat c h)) _⟩
  have hexp : ∀ k, L u k = ∑ c, u c * L (Pi.single c 1) k := fun k => by
    conv_lhs => rw [pi_eq_sum_univ' u]
    simp [map_sum, Finset.sum_apply]
  have hnn : ∀ k c, 0 ≤ u c * L (Pi.single c 1) k := fun k c => by
    rcases eq_or_ne (u c) 0 with h | h
    · simp [h]
    · obtain ⟨-, -, h1, -⟩ :=
        NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 (hc.place_mem hd hy.label (hvert c h)).2
      exact mul_nonneg (hu1.1 c) (h1.1 k)
  obtain ⟨c, -, hc0⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hexp i).symm.trans_ne hi.1)
  have huc : u c ≠ 0 := left_ne_zero_of_mul hc0
  refine ⟨c, huc, List.mem_flatten.2 ⟨m, hm, hflat c huc⟩, right_ne_zero_of_mul hc0, ?_⟩
  obtain ⟨hcut, hmem⟩ := hc.place_mem hd hy.label hu
  obtain ⟨t, ht⟩ := hy.exists_carrier hd hmem
  obtain ⟨hcutc, hmemc⟩ := hc.place_mem hd hy.label (hvert c huc)
  have htc : ∀ k, L (Pi.single c 1) k ≠ 0 → k ∈ range (V t) := fun k hk => ht k fun h0 =>
    mul_ne_zero huc hk ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => hnn k v).1
      ((hexp k).symm.trans h0) c (Finset.mem_univ c))
  obtain ⟨b, rfl⟩ := ht i hi.1
  refine (isSideLabel_iff hd hy hmemc htc).2 ⟨right_ne_zero_of_mul hc0, fun k hk => ?_⟩
  obtain ⟨h₁, h₂⟩ := ((isSideLabel_iff hd hy hmem ht).1 hi).2 k hk
  set e := (Pi.single c 1 : Fin (dZ.1 + 1) → ℝ)
  -- the segment to the vertex stays in the cut
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1,
      separatedWeight V t k (L ((1 - r) • u + r • e)) ≤ 3 / 8 ∨
        5 / 8 ≤ separatedWeight V t k (L ((1 - r) • u + r • e)) := fun r hr => by
    have hp : (1 - r) • u + r • e ∈ tetrahedraSpace dZ :=
      NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨m, hm,
        convex_stdSimplex ℝ _ hu1 (single_mem_stdSimplex ℝ c) (by linarith [hr.2]) hr.1 (by ring),
        fun v hv => by
          simp [e, hum v hv, Pi.single_eq_of_ne (M := fun _ => ℝ)
            (fun h : v = c => hv (h ▸ hflat c huc))]⟩
    obtain ⟨hpc, hpm⟩ := hc.place_mem hd hy.label hp
    refine (mem_cutComplement_iff hy hpm fun v hv => ?_).1 hpc k hk
    by_contra hn
    exact hv (by simp [map_add, map_smul, not_not.1 fun h => hn (ht v h),
      not_not.1 fun h => hn (htc v h)])
  set α := separatedWeight V t k (L u) with hα
  set β := separatedWeight V t k (L e) with hβ
  have hlin : ∀ r : ℝ,
      separatedWeight V t k (L ((1 - r) • u + r • e)) = (1 - r) * α + r * β := fun r => by
    simp [map_add, map_smul, α, β]
  have hα' := hseg 0 ⟨le_rfl, zero_le_one⟩
  have hβ' := hseg 1 ⟨zero_le_one, le_rfl⟩
  rw [hlin] at hα' hβ'
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at hα' hβ'
  have key : ∀ {a b : ℝ}, a ≤ 3 / 8 → 5 / 8 ≤ b → ∀ r : ℝ, r = (1 / 2 - a) / (b - a) →
      r ∈ Icc (0 : ℝ) 1 ∧ (1 - r) * a + r * b = 1 / 2 := by
    intro a b ha hb r hr
    have hpos : 0 < b - a := by linarith
    subst hr
    refine ⟨⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩, ?_⟩
    field_simp
    ring
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · by_contra hlt
    obtain ⟨hr, hhalf⟩ := key (hβ'.resolve_right fun h => hlt (by linarith))
      (hα'.resolve_left fun h => by linarith [h₁ hb]) _ rfl
    rcases hseg (1 - (1 / 2 - β) / (α - β)) ⟨by linarith [hr.2], by linarith [hr.1]⟩ with h | h <;>
      rw [hlin] at h <;> nlinarith
  · by_contra hlt
    obtain ⟨hr, hhalf⟩ := key (hα'.resolve_right fun h => by linarith [h₂ hb])
      (hβ'.resolve_left fun h => hlt (by linarith)) _ rfl
    rcases hseg _ hr with h | h <;> rw [hlin] at h <;> linarith

end LowDimensionalTopology.Tower
