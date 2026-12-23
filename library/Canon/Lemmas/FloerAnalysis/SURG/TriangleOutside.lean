/-
Points of the torus off two curves are joined to the outside of the cross.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleComplements
import Canon.Lemmas.FloerAnalysis.SURG.TriangleLocal

/-!
# Joining to the outside of the bands and the cross

In the plane the lines `u = m` and the translates `v = d u + k` of a graph cut out cells, each of
which reaches outside a thin cross.  So on the surface of a frame a point of the cross off two
curves whose lifts are such lines is joined, off the curves, to the outside of the inner bands and
the inner cross, which is connected and holds the basepoint; so is a point of an inner band that
is above or below two graphs.

## Main definitions

* `FloerAnalysis.Surgery.graphGrid`: the lines.

## Main results

* `FloerAnalysis.Surgery.exists_cell`, `FloerAnalysis.Surgery.exists_cell_swap`: the cells.
* `FloerAnalysis.Surgery.TriangleFrame.base_mem_component_torus`,
  `FloerAnalysis.Surgery.TriangleFrame.base_mem_component_band`: the points are joined.
-/

open scoped Manifold Topology
open Set Function Manifold

noncomputable section

namespace FloerAnalysis.Surgery

/-- The vertical lines through integers and the integer translates of the graph of `d`. -/
def graphGrid (d : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {x | (∃ m : ℤ, x.1 = m) ∨ ∃ k : ℤ, x.2 - d x.1 = k}

/-- The lines form a closed set. -/
theorem isClosed_graphGrid {d : ℝ → ℝ} (hd : Continuous d) : IsClosed (graphGrid d) := by
  have h := Int.isClosedEmbedding_coe_real.isClosed_range
  convert (h.preimage continuous_fst).union (h.preimage
    (continuous_snd.sub (hd.comp continuous_fst))) using 1
  ext x
  simp [graphGrid, eq_comm]

/-- Each point off the lines has a connected set around it, off the lines, that reaches outside
the cross of width `r / 2`. -/
theorem exists_cell {d : ℝ → ℝ} (hd : Continuous d) {r : ℝ} (hr : r < 1 / 2) {x : ℝ × ℝ}
    (hx : x ∉ graphGrid d) :
    ∃ C, IsPreconnected C ∧ x ∈ C ∧ C ⊆ (graphGrid d)ᶜ ∧ ∃ y ∈ C, y ∉ cross (r / 2) := by
  have hx₁ : ∀ m : ℤ, x.1 ≠ m := fun m h => hx (Or.inl ⟨m, h⟩)
  have hx₂ : ∀ k : ℤ, x.2 - d x.1 ≠ k := fun k h => hx (Or.inr ⟨k, h⟩)
  set m := ⌊x.1⌋
  set k := ⌊x.2 - d x.1⌋
  have hint : ∀ {a : ℝ} {n : ℤ}, (n : ℝ) < a → a < n + 1 → ∀ j : ℤ, a ≠ j := by
    intro a n h₁ h₂ j e
    subst e
    have a' : n < j := by exact_mod_cast h₁
    have b' : j < n + 1 := by exact_mod_cast h₂
    omega
  refine ⟨(fun p : ℝ × ℝ => (p.1, d p.1 + p.2)) ''
    (Ioo (m : ℝ) (m + 1) ×ˢ Ioo (k : ℝ) (k + 1)), ?_, ⟨(x.1, x.2 - d x.1), ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact ((isPreconnected_Ioo.prod isPreconnected_Ioo)).image _ (by fun_prop)
  · exact ⟨(Int.floor_le _).lt_of_ne (hx₁ m).symm, Int.lt_floor_add_one _⟩
  · exact ⟨(Int.floor_le _).lt_of_ne (hx₂ k).symm, Int.lt_floor_add_one _⟩
  · simp
  · rintro _ ⟨⟨u, τ⟩, ⟨hu, hτ⟩, rfl⟩ (⟨j, hj⟩ | ⟨j, hj⟩)
    · exact hint hu.1 hu.2 j hj
    · exact hint hτ.1 hτ.2 j (by simpa using hj)
  · set u : ℝ := m + 1 / 2 with hu
    -- a height in an interval of length one whose distance from the integers is a third or more
    obtain ⟨v, ⟨hv₁, hv₂⟩, hv⟩ : ∃ v ∈ Ioo (d u + k) (d u + k + 1), ∀ j : ℤ, 1 / 3 ≤ |v - j| := by
      set n := ⌈d u + k - 1 / 3⌉
      have hn₁ := Int.le_ceil (d u + k - 1 / 3)
      have hn₂ := Int.ceil_lt_add_one (d u + k - 1 / 3)
      have key : ∀ j : ℤ, 1 / 3 ≤ |(n : ℝ) + 1 / 3 - j| ∧ 1 / 3 ≤ |(n : ℝ) + 2 / 3 - j| := fun j =>
        by
        rcases le_or_gt j n with h | h
        · have : (j : ℝ) ≤ n := by exact_mod_cast h
          rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
          constructor <;> linarith
        · have : (n : ℝ) + 1 ≤ j := by exact_mod_cast h
          rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
          constructor <;> linarith
      rcases eq_or_lt_of_le (by linarith : d u + k ≤ n + 1 / 3) with h | h
      · exact ⟨_, ⟨by linarith, by linarith⟩, fun j => (key j).2⟩
      · exact ⟨_, ⟨h, by linarith⟩, fun j => (key j).1⟩
    refine ⟨(u, v), ⟨(u, v - d u), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by simp⟩,
      fun h => ?_⟩
    rcases mem_cross.1 h with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp only at hj
    · rcases le_or_gt j m with h' | h'
      · have : (j : ℝ) ≤ m := by exact_mod_cast h'
        rw [abs_of_pos (by linarith)] at hj
        linarith
      · have : (m : ℝ) + 1 ≤ j := by exact_mod_cast h'
        rw [abs_of_neg (by linarith)] at hj
        linarith
    · linarith [hv j]

/-- Exchanging the coordinates keeps the cross. -/
theorem swap_mem_cross {r : ℝ} {x : ℝ × ℝ} : x.swap ∈ cross r ↔ x ∈ cross r := by
  simp only [mem_cross, Prod.fst_swap, Prod.snd_swap, or_comm]

/-- The cells with the coordinates exchanged. -/
theorem exists_cell_swap {d : ℝ → ℝ} (hd : Continuous d) {r : ℝ} (hr : r < 1 / 2) {x : ℝ × ℝ}
    (hx : x ∉ Prod.swap ⁻¹' graphGrid d) :
    ∃ C, IsPreconnected C ∧ x ∈ C ∧ C ⊆ (Prod.swap ⁻¹' graphGrid d)ᶜ ∧
      ∃ y ∈ C, y ∉ cross (r / 2) := by
  obtain ⟨C, hC, hxC, hsub, y, hy, hyr⟩ := exists_cell hd hr (x := x.swap) hx
  refine ⟨Prod.swap '' C, hC.image _ continuous_swap.continuousOn, ⟨_, hxC, Prod.swap_swap x⟩, ?_,
    _, mem_image_of_mem _ hy, fun h => hyr (swap_mem_cross.1 h)⟩
  rintro _ ⟨z, hz, rfl⟩ h
  exact hsub hz (by simpa using h)

namespace TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The inner cross lies in the cross. -/
theorem cross_half_subset : cross (F.radius / 2) ⊆ cross F.radius := fun x hx => by
  have := F.radius_pos
  exact mem_cross.2 ((mem_cross.1 hx).imp (fun ⟨m, hm⟩ => ⟨m, hm.trans_le (half_le_self this.le)⟩)
    fun ⟨m, hm⟩ => ⟨m, hm.trans_le (half_le_self this.le)⟩)

/-- A point of the cross off the inner cross is outside. -/
theorem torus_mem_outside {x : ℝ × ℝ} (hx : x ∈ cross F.radius)
    (hx' : x ∉ cross (F.radius / 2)) :
    F.torus x ∈ ((⋃ i, F.band i '' {p | |p.2| < 1 / 2}) ∪ F.torus '' cross (F.radius / 2))ᶜ := by
  rintro (h | ⟨y, hy, he⟩)
  · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
    exact F.band_ne_torus i p (lt_trans hp (by norm_num)) x hx he
  · obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective y (F.cross_half_subset hy) x hx he
    refine hx' (mem_cross.2 ((mem_cross.1 hy).imp ?_ ?_)) <;> rintro ⟨j, hj⟩
    · exact ⟨j - m, by rwa [Int.cast_sub, ← hm, show x.1 - (j - (y.1 - x.1)) = y.1 - j by ring]⟩
    · exact ⟨j - n, by rwa [Int.cast_sub, ← hn, show x.2 - (j - (y.2 - x.2)) = y.2 - j by ring]⟩

/-- The edge of an inner band is outside. -/
theorem band_mem_outside (i : Fin t) {p : ℝ × ℝ} (hp : |p.2| = 1 / 2) :
    F.band i p ∈ ((⋃ i, F.band i '' {p | |p.2| < 1 / 2}) ∪ F.torus '' cross (F.radius / 2))ᶜ := by
  have hp1 : |p.2| < 1 := by rw [hp]; norm_num
  rintro (h | ⟨y, hy, he⟩)
  · obtain ⟨j, p', hp', he⟩ := mem_iUnion.1 h
    have hp1' : |p'.2| < 1 := lt_trans hp' (by norm_num)
    obtain rfl := F.band_disjoint j i p' p hp1' hp1 he
    rw [mem_ofPred_eq, ((F.isBand j).injective p' p hp1' hp1 he).1, hp] at hp'
    exact lt_irrefl _ hp'
  · exact F.band_ne_torus i p hp1 y (F.cross_half_subset hy) he.symm

variable {X : Set S}
  (hX : ((⋃ i, F.band i '' {p | |p.2| < 1 / 2}) ∪ F.torus '' cross (F.radius / 2))ᶜ ⊆ X)
include hX

/-- The basepoint is joined to the points outside. -/
theorem base_mem_component_outside {x : S}
    (hx : x ∈ ((⋃ i, F.band i '' {p | |p.2| < 1 / 2}) ∪ F.torus '' cross (F.radius / 2))ᶜ) :
    F.base ∈ connectedComponentIn X x :=
  F.outside_isPreconnected.subset_connectedComponentIn hx hX F.base_outside

/-- **A point of an inner band** on a vertical segment in `X` up to the edge is joined to the
basepoint. -/
theorem base_mem_component_band (i : Fin t) {s y e : ℝ} (he : |e| = 1 / 2)
    (hseg : ∀ τ ∈ uIcc y e, F.band i (s, τ) ∈ X) :
    F.base ∈ connectedComponentIn X (F.band i (s, y)) := by
  have h1 : F.band i (s, e) ∈ connectedComponentIn X (F.band i (s, y)) :=
    (isPreconnected_uIcc.image (fun τ => F.band i (s, τ)) (((F.isBand i).contMDiff.continuous.comp
      (by fun_prop : Continuous fun τ : ℝ => (s, τ))).continuousOn)).subset_connectedComponentIn
      ⟨y, left_mem_uIcc, rfl⟩ (image_subset_iff.2 hseg) ⟨e, right_mem_uIcc, rfl⟩
  rw [connectedComponentIn_eq h1]
  exact F.base_mem_component_outside hX (F.band_mem_outside i he)

/-- **A point of the cross** off a closed set `Z` is joined to the basepoint, when the coordinates
send the cross off `Z` into `X` and every point off `Z` has a connected set around it, off `Z`,
that reaches outside the inner cross. -/
theorem base_mem_component_torus {Z : Set (ℝ × ℝ)} (hZ : IsClosed Z)
    (hZX : ∀ z ∈ cross F.radius, z ∉ Z → F.torus z ∈ X)
    (hcell : ∀ z ∉ Z, ∃ C, IsPreconnected C ∧ z ∈ C ∧ C ⊆ Zᶜ ∧ ∃ y ∈ C, y ∉ cross (F.radius / 2))
    {x : ℝ × ℝ} (hx : x ∈ cross F.radius) (hxZ : x ∉ Z) :
    F.base ∈ connectedComponentIn X (F.torus x) := by
  set J : ℝ × ℝ → Prop := fun z => F.base ∈ connectedComponentIn X (F.torus z)
  have hO : IsOpen (cross F.radius \ Z) := (isOpen_cross _).sdiff hZ
  have hloc : ∀ z ∈ cross F.radius \ Z, ∀ᶠ w in 𝓝 z,
      w ∈ cross F.radius \ Z ∧ (J w ↔ J z) := by
    intro z hz
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO z hz
    filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
    refine ⟨hball hw, ?_⟩
    have hc : ContinuousOn F.torus (Metric.ball z δ) := fun v hv =>
      (F.torus_isLocalDiffeomorphAt v (hball hv).1).contMDiffAt.continuousAt.continuousWithinAt
    show _ ∈ connectedComponentIn X (F.torus w) ↔ _ ∈ connectedComponentIn X (F.torus z)
    rw [connectedComponentIn_eq (((convex_ball z δ).isPreconnected.image _ hc).subset_connectedComponentIn
      ⟨z, Metric.mem_ball_self hδ, rfl⟩ (image_subset_iff.2 fun v hv => hZX v (hball hv).1 (hball hv).2)
      ⟨w, hw, rfl⟩)]
  have hout : ∀ z ∈ cross F.radius, z ∉ cross (F.radius / 2) → J z := fun z h h' =>
    F.base_mem_component_outside hX (F.torus_mem_outside h h')
  by_contra hxJ
  obtain ⟨C, hC, hxC, hCZ, y, hy, hy'⟩ := hcell x hxZ
  set P := {z | z ∈ cross F.radius \ Z ∧ ¬ J z}
  set P' := {z | z ∉ Z ∧ (z ∈ cross F.radius → J z)}
  have hP : IsOpen P := isOpen_iff_mem_nhds.2 fun z hz => by
    filter_upwards [hloc z hz.1] with w hw using ⟨hw.1, fun h => hz.2 (hw.2.1 h)⟩
  have hP' : IsOpen P' := isOpen_iff_mem_nhds.2 fun z hz => by
    by_cases hzr : z ∈ cross F.radius
    · filter_upwards [hloc z ⟨hzr, hz.1⟩] with w hw using ⟨hw.1.2, fun _ => hw.2.2 (hz.2 hzr)⟩
    · filter_upwards [hZ.isOpen_compl.mem_nhds hz.1,
        Metric.ball_mem_nhds z (half_pos F.radius_pos)] with w hwZ hw
      refine ⟨hwZ, fun hwr => hout w hwr fun h => hzr ?_⟩
      rw [Metric.mem_ball, dist_comm, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hw
      exact mem_cross.2 ((mem_cross.1 h).imp
        (fun ⟨m, hm⟩ => ⟨m, by linarith [abs_sub_le z.1 w.1 m]⟩)
        fun ⟨m, hm⟩ => ⟨m, by linarith [abs_sub_le z.2 w.2 m]⟩)
  have hsub : C ⊆ P := hC.subset_left_of_subset_union hP hP'
    (disjoint_left.2 fun z hz hz' => hz.2 (hz'.2 hz.1.1))
    (fun z hz => by
      by_cases h : z ∈ cross F.radius ∧ ¬ J z
      · exact Or.inl ⟨⟨h.1, hCZ hz⟩, h.2⟩
      · exact Or.inr ⟨hCZ hz, fun hr => not_not.1 fun hn => h ⟨hr, hn⟩⟩)
    ⟨x, hxC, ⟨hx, hxZ⟩, hxJ⟩
  exact (hsub hy).2 (hout y (hsub hy).1.1 hy')

end TriangleFrame

end FloerAnalysis.Surgery
