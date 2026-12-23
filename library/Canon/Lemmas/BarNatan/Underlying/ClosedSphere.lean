/-
The closed components of genus zero of surfaces in the cylinder.
-/
import Canon.BarNatan.EmbeddedSphereRelation
import Canon.Lemmas.BarNatan.Underlying.Surface
import Canon.Lemmas.FurtherTheory.HandleCycles.Existence
import Canon.Lemmas.FurtherNotions.AnnularCobordism.NeckValue

/-!
# The closed spheres of a surface in the cylinder

A component of a surface in the cylinder that stays off the boundary of the cylinder is a closed
orientable surface.  So it is a sphere exactly if its Euler characteristic is two.

## Main results

* `BarNatan.Underlying.nonempty_homeomorph_sphere_iff`
* `BarNatan.Reading.IsUnderlying.zero_mem_closed_iff`: the cobordism underlying a surface has a
  closed component of genus zero exactly if the surface has a closed sphere.
-/

open Set Metric Topology Function FurtherNotions AlgebraicTopology
open scoped ContDiff

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism EmbeddedCob3

/-- A smooth surface off the boundary of the cylinder is a hypersurface of space. -/
theorem isHypersurface_of_subset {P : Set (ℂ × ℝ)} (hP : IsNeatSurface P)
    (hs : P ⊆ ball 0 1 ×ˢ Ioo 0 1) : IsHypersurface P := fun p hp => by
  obtain ⟨U, g, hU, hpU, hg, hv, h⟩ := hP p hp
  refine ⟨U ∩ ball 0 1 ×ˢ Ioo 0 1, g, hU.inter (isOpen_ball.prod isOpen_Ioo), ⟨hpU, hs hp⟩,
    hg.contDiffOn, fun q hq => ?_, fun h0 => ?_⟩
  · have hq' : q ∈ solidCylinder :=
      prod_mono ball_subset_closedBall Ioo_subset_Icc_self hq.2
    have := Set.ext_iff.1 h q
    exact ⟨fun hqP => (this.1 ⟨hqP, hq.1⟩).2.2, fun hq0 => (this.2 ⟨hq.1, hq', hq0⟩).1⟩
  · obtain ⟨v, -, hv⟩ := hv p hpU
    exact hv (by rw [h0]; rfl)

/-- **A closed surface off the boundary of the cylinder** is a sphere exactly if its Euler
characteristic is two. -/
theorem nonempty_homeomorph_sphere_iff {P : Set (ℂ × ℝ)} (hP : IsNeatSurface P) (hc : IsCompact P)
    (hn : IsConnected P) (hs : P ⊆ ball 0 1 ×ˢ Ioo 0 1) :
    Nonempty (P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔ eulerCharacteristic P = 2 := by
  constructor
  · rintro ⟨e⟩
    have h := Surface.isOfType_of_homeomorph_standard
      (e.trans (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm))
    simpa using h.eulerCharacteristic_eq_of_compact.2
  · intro hχ
    obtain ⟨x, hx⟩ := hn.nonempty
    obtain ⟨g, hg⟩ := (isHypersurface_of_subset hP hs).exists_isOfType (by simp) hc ⟨x, hx⟩
    have := isConnected_iff_connectedSpace.1 hn
    have e : ↥(connectedComponent (⟨x, hx⟩ : P)) ≃ₜ P :=
      (Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ _)).trans
        (Homeomorph.Set.univ P)
    have hg := hg.of_homeomorph e
    have h := hg.eulerCharacteristic_eq_of_compact.2
    obtain rfl : g = 0 := by push_cast at h; omega
    obtain ⟨f⟩ := FurtherTheory.nonempty_homeomorph_standard hg
    exact ⟨f.trans (Homeomorph.setCongr Surface.standard_zero_eq_sphere)⟩

/-- **The closed components of genus zero** of the cobordism underlying a surface are the closed
spheres of the surface. -/
theorem IsUnderlying.zero_mem_closed_iff {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C : Set (ℂ × ℝ)}
    {hb : StrictMono fun i => (b i).arg} {hS : IsSmoothing (range b) S}
    {hS' : IsSmoothing (range b) S'} {X : Cobordism (smoothing hb hS) (smoothing hb hS')}
    (hX : IsUnderlying hb hS hS' C X) (hC : IsCobordism (range b) S' S C) :
    0 ∈ X.closed ↔ HasSphereComponent C := by
  have := locallyConnectedSpace_of_isNeatSurface hC.2.2.2.2.1 hC.2.2.1.isClosed hC.2.2.2.1
  have hfin := (finite_pieces hC.2.2.1).subset fun P (h : P ∈ {P ∈ closedPieces C |
    eulerCharacteristic P = 2 - 2 * ((0 : ℕ) : ℤ)}) => h.1.1
  rw [← Multiset.count_pos, hX.count_closed, Set.ncard_pos hfin]
  have key : ∀ p ∈ C, connectedComponentIn C p ⊆ ball 0 1 ×ˢ Ioo 0 1 →
      (Nonempty (connectedComponentIn C p ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔
        eulerCharacteristic (connectedComponentIn C p) = 2) := fun p hp hs => by
    have hK : connectedComponentIn C p ∈ pieces C := ⟨p, hp, rfl⟩
    exact nonempty_homeomorph_sphere_iff
      (isNeatSurface_of_isClosed_sdiff hC.2.2.2.2.1 (subset_of_mem_pieces hK)
        (isClosed_sdiff_of_mem_pieces hC.2.2.1.isClosed hK))
      (hC.2.2.1.of_isClosed_subset (isClosed_of_mem_pieces hC.2.2.1.isClosed hK)
        (subset_of_mem_pieces hK))
      (isConnected_connectedComponentIn_iff.2 hp) hs
  constructor
  · rintro ⟨_, ⟨⟨p, hp, rfl⟩, hs⟩, hχ⟩
    exact ⟨p, hp, hs, (key p hp hs).2 (by simpa using hχ)⟩
  · rintro ⟨p, hp, hs, he⟩
    exact ⟨_, ⟨⟨p, hp, rfl⟩, hs⟩, by simpa using (key p hp hs).1 he⟩

end BarNatan.Underlying

end
