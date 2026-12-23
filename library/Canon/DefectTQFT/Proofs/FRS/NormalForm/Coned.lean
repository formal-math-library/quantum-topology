/-
Networks with their points in some discs replaced by stars.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Settled
import Canon.Lemmas.DefectTQFT.FRS.Net.Substar
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.DiscPart

/-!
# Stars in the discs of a network

If near the circles of disjoint discs a network runs along rays, replacing its points inside by
stars with these rays gives a closed set which is a star in each disc and has the points of the
network outside the cores.

## Main definitions

* `DefectTQFT.Net.Disc.starSet`: the star of given rays in a disc.
* `DefectTQFT.FRS.Network.HasRays`: a network runs along rays outside the core of a disc.
* `DefectTQFT.FRS.Network.starred`: its points with stars in the discs.

## Main results

* `DefectTQFT.FRS.Network.HasRays.isStar`: the set is a star in each disc.
* `DefectTQFT.FRS.Network.mem_starred_iff`: it has the points of the network outside the cores.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The star of the rays `θ` in a disc. -/
def _root_.DefectTQFT.Net.Disc.starSet {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] (U : Net.Disc X) {n : ℕ} (θ : Fin n → ℝ → ℝ) :
    Set X :=
  U.coord.symm '' Net.rays U.centre θ U.radius

/-- In the interior disc `U`, outside the core of radius `R`, the network runs along the rays
`θ`, which are straight there. -/
structure HasRays (N : Network X) (U : Net.Disc X.carrier) (R : ℝ) {n : ℕ}
    (θ : Fin n → ℝ → ℝ) : Prop where
  pos : 0 < n
  radius : 0 < R
  lt : R < U.radius
  interior : U.radius < U.centre 0
  smooth : ∀ j, ContDiff ℝ ∞ (θ j)
  separated : ∀ ρ, Function.Injective fun j => Net.dir (θ j ρ)
  straight : ∀ j ρ, R ≤ ρ → θ j ρ = θ j R
  trace_iff : ∀ x ∈ U.carrier, R ≤ dist (U.coord x) U.centre →
    (x ∈ N.trace ↔ ∃ j, U.coord x = Net.polar U.centre (dist (U.coord x) U.centre) (θ j R))

/-- The points of the network with stars in the discs. -/
def starred {J : Type*} (N : Network X) (U : J → Net.Disc X.carrier) {n : J → ℕ}
    (θ : ∀ i, Fin (n i) → ℝ → ℝ) : Set X.carrier :=
  (N.trace \ ⋃ i, (U i).openPart) ∪ ⋃ i, (U i).starSet (θ i)

namespace HasRays

variable {N : Network X} {U : Net.Disc X.carrier} {R : ℝ} {n : ℕ} {θ : Fin n → ℝ → ℝ}
  (h : N.HasRays U R θ)
include h

theorem rays_subset_upper : Net.rays U.centre θ U.radius ⊆ Net.upper := by
  intro z hz
  have hd : dist z U.centre ≤ U.radius :=
    Net.rays_subset_closedBall _ _ U.radius_pos.le hz
  have h1 : dist (z 0) (U.centre 0) ≤ dist z U.centre := PiLp.dist_apply_le z U.centre 0
  rw [Real.dist_eq] at h1
  show 0 ≤ z 0
  linarith [(abs_le.1 (h1.trans hd)).1, h.interior]

theorem coord_image : U.coord '' U.starSet θ = Net.rays U.centre θ U.radius := by
  rw [Net.Disc.starSet, image_image]
  refine (image_congr fun z hz => ?_).trans (image_id' _)
  exact U.coord.right_inv (U.mem_target (Net.rays_subset_closedBall _ _ U.radius_pos.le hz)
    (h.rays_subset_upper hz))

theorem starSet_subset : U.starSet θ ⊆ U.carrier := by
  rintro _ ⟨z, hz, rfl⟩
  have hb := Net.rays_subset_closedBall _ _ U.radius_pos.le hz
  have ht := U.mem_target hb (h.rays_subset_upper hz)
  exact ⟨U.coord_source ▸ U.coord.map_target ht,
    show U.coord (U.coord.symm z) ∈ closedBall U.centre U.radius by
      rw [U.coord.right_inv ht]; exact hb⟩

theorem mem_starSet_iff {x : X.carrier} (hx : x ∈ U.carrier) :
    x ∈ U.starSet θ ↔ U.coord x ∈ Net.rays U.centre θ U.radius := by
  refine ⟨fun hs => h.coord_image ▸ mem_image_of_mem _ hs, fun hr => ⟨_, hr, ?_⟩⟩
  exact U.coord.left_inv (by rw [U.coord_source]; exact hx.1)

theorem isClosed_starSet : IsClosed (U.starSet θ) := by
  refine (((isCompact_closedBall _ _).of_isClosed_subset
    (Net.isClosed_rays fun j => (h.smooth j).continuous)
    (Net.rays_subset_closedBall _ _ U.radius_pos.le)).image_of_continuousOn
    (U.continuousOn_coord_symm.mono ?_)).isClosed
  exact subset_inter (Net.rays_subset_closedBall _ _ U.radius_pos.le) h.rays_subset_upper

/-- The star is a star, in a set which has only its points in the disc. -/
theorem isStar {G : Set X.carrier} (hG : G ∩ U.carrier = U.starSet θ) : Net.IsStar G U θ :=
  ⟨h.pos, fun j => (h.smooth j).continuous, fun j => (h.smooth j).contDiffOn,
    fun ρ _ => h.separated ρ, hG ▸ h.coord_image⟩

/-- Outside the core the star is the network. -/
theorem mem_starSet_iff_trace {x : X.carrier} (hx : x ∈ U.carrier)
    (hd : R ≤ dist (U.coord x) U.centre) : x ∈ U.starSet θ ↔ x ∈ N.trace := by
  rw [h.mem_starSet_iff hx, h.trace_iff x hx hd]
  constructor
  · intro hr
    rcases mem_insert_iff.1 hr with he | hr
    · rw [he, dist_self] at hd
      linarith [h.radius]
    · obtain ⟨j, ρ, hρ, he⟩ := mem_iUnion.1 hr
      have hρd : dist (U.coord x) U.centre = ρ := by
        rw [← he, Net.dist_polar, abs_of_nonneg hρ.1]
      exact ⟨j, by rw [hρd, ← h.straight j ρ (hρd ▸ hd)]; exact he.symm⟩
  · rintro ⟨j, he⟩
    rw [he]
    refine mem_insert_of_mem _ (mem_iUnion.2 ⟨j, _, ⟨dist_nonneg, hx.2⟩, ?_⟩)
    show Net.polar U.centre _ (θ j (dist (U.coord x) U.centre)) = _
    rw [h.straight j _ hd]

end HasRays

variable {J : Type*} {N : Network X} {U : J → Net.Disc X.carrier} {n : J → ℕ} {R : J → ℝ}
  {θ : ∀ i, Fin (n i) → ℝ → ℝ}

variable (hU : ∀ i, N.HasRays (U i) (R i) (θ i))
  (hd : Pairwise fun i j => Disjoint (U i).carrier (U j).carrier)
include hU

theorem isClosed_starred [Finite J] : IsClosed (N.starred U θ) :=
  (N.isClosed_trace.sdiff (isOpen_iUnion fun i => (U i).isOpen_openPart)).union
    (isClosed_iUnion_of_finite fun i => (hU i).isClosed_starSet)

include hd

/-- In each disc the set is the star. -/
theorem starred_inter_carrier (i : J) : N.starred U θ ∩ (U i).carrier = (U i).starSet (θ i) := by
  refine Subset.antisymm ?_ fun x hx =>
    ⟨Or.inr (mem_iUnion.2 ⟨i, hx⟩), (hU i).starSet_subset hx⟩
  rintro x ⟨⟨hT, hout⟩ | hs, hxi⟩
  · refine ((hU i).mem_starSet_iff_trace hxi ?_).2 hT
    by_contra hlt
    exact hout (mem_iUnion.2 ⟨i, hxi.1, (not_le.1 hlt).trans (hU i).lt⟩)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hs
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ((hU j).starSet_subset hj) hxi
    exact hj

/-- Outside the cores the set has the points of the network. -/
theorem mem_starred_iff {x : X.carrier}
    (hx : ∀ i, x ∈ (U i).carrier → R i ≤ dist ((U i).coord x) (U i).centre) :
    x ∈ N.starred U θ ↔ x ∈ N.trace := by
  by_cases h : ∃ i, x ∈ (U i).carrier
  · obtain ⟨i, hi⟩ := h
    rw [← (hU i).mem_starSet_iff_trace hi (hx i hi), ← starred_inter_carrier hU hd i]
    exact ⟨fun hs => ⟨hs, hi⟩, fun hs => hs.1⟩
  · have h' := not_exists.1 h
    refine ⟨?_, fun hT => Or.inl ⟨hT, ?_⟩⟩
    · rintro (⟨hT, -⟩ | hs)
      · exact hT
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hs
        exact absurd ((hU j).starSet_subset hj) (h' j)
    · intro ho
      obtain ⟨j, hj⟩ := mem_iUnion.1 ho
      exact h' j ((U j).openPart_subset_carrier hj)

/-- Near every point outside the cores the set has the points of the network. -/
theorem eventually_starred_iff [Finite J] {x : X.carrier}
    (hx : ∀ i, x ∈ (U i).carrier → R i < dist ((U i).coord x) (U i).centre) :
    ∀ᶠ y in 𝓝 x, y ∈ N.starred U θ ↔ y ∈ N.trace := by
  have hev : ∀ i, ∀ᶠ y in 𝓝 x, y ∈ (U i).carrier → R i ≤ dist ((U i).coord y) (U i).centre := by
    intro i
    by_cases hi : x ∈ (U i).carrier
    · filter_upwards [((U i).chart.continuousAt_extend hi.1).eventually
        ((continuous_id.dist continuous_const).continuousAt.eventually_mem
          (Ioi_mem_nhds (hx i hi)))] with y hy _ using le_of_lt hy
    · filter_upwards [(U i).isClosed_carrier.isOpen_compl.mem_nhds hi] with y hy h using absurd h hy
  filter_upwards [Filter.eventually_all.2 hev] with y hy using mem_starred_iff hU hd hy

end DefectTQFT.FRS.Network

end
