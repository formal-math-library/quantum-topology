/-
Plane charts and walls of decorated two-spheres.
-/
import Canon.Lemmas.DefectTQFT.Bord.Framed
import Canon.Lemmas.DefectTQFT.SmoothSphere.SurfaceOrientation

/-!
# The walls of a decorated sphere

A decorated sphere of dimension two is a surface.  The simplices outside the regions lie on edges in
the walls, apart from the points without walls.

## Main results

* `DefectTQFT.StratifiedComplex.IsDefectSphere.exists_plane_chart`
* `DefectTQFT.StratifiedComplex.IsDefectSphere.exists_wall_edge`
-/

open DefectTQFT.RTDefect SignedModel Topology
open scoped OnePoint

universe u

namespace DefectTQFT.StratifiedComplex.IsDefectSphere

variable {D : DefectData.{u} 3} {X : StratifiedComplex D.Label 1}

/-- A decorated sphere of dimension two has a plane chart at each point. -/
theorem exists_plane_chart (hX : IsDefectSphere D.adjacency (i := 0) X) (x : X.Space) :
    ∃ e : OpenPartialHomeomorph X.Space (EuclideanSpace ℝ (Fin 2)), x ∈ e.source := by
  obtain ⟨c⟩ := nonempty_homeomorph_onePoint hX
  obtain ⟨m, hm⟩ := exists_homeomorph_eq_infty ((0 : ℂ) : OnePoint ℂ)
  obtain ⟨k, hk⟩ := exists_homeomorph_eq_infty (c x)
  let h := c.trans (k.trans m.symm)
  let φ := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hj : IsOpenEmbedding fun z : EuclideanSpace ℝ (Fin 2) => h.symm (φ.symm z : ℂ) :=
    h.symm.isOpenEmbedding.comp (OnePoint.isOpenEmbedding_coe.comp φ.symm.isOpenEmbedding)
  refine ⟨(hj.toOpenPartialHomeomorph _).symm, φ 0, trivial, h.symm_apply_eq.2 ?_⟩
  rw [φ.symm_apply_apply]
  exact (m.symm_apply_eq.2 (hk.trans hm.symm)).symm

/-- Each simplex outside the regions lies on an edge in a wall, unless it is a point without
walls. -/
theorem exists_wall_edge (hX : IsDefectSphere D.adjacency (i := 0) X) {s : Finset ℕ}
    (hs : s ∈ X.faces) (hl : ∀ y, X.label s ≠ some ⟨Fin.last 3, y⟩)
    (hb : ∀ x : X.Space, X.support x.1 = s → ¬ X.IsBareAt x) :
    ∃ t ∈ X.faces, s ⊆ t ∧ 2 ≤ t.card ∧ ∀ y, X.label t ≠ some ⟨Fin.last 3, y⟩ := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
  have h1 := X.card_le hy
  have h0 := Finset.card_pos.2 (nonempty_of_mem_faces hs)
  rcases lt_or_ge s.card 2 with h2 | h2
  swap
  · exact ⟨s, hs, subset_rfl, h2, hl⟩
  have hlast {z : Σ i, D.Label i} {t : Finset ℕ} (ht : X.label t = some z) (hz : (z.1 : ℕ) = 2)
      (w) : X.label t ≠ some ⟨Fin.last 3, w⟩ := fun h => by
    rw [ht, Option.some_inj] at h
    rw [h] at hz
    simp at hz
  obtain h3 | h3 | h3 : (y.1 : ℕ) = 1 ∨ (y.1 : ℕ) = 2 ∨ (y.1 : ℕ) = 3 := by
    have := y.1.isLt
    omega
  · -- a point on a line that meets walls
    obtain ⟨x, hx⟩ := exists_support_eq hs
    have h4 := hb x hx
    rw [IsBareAt, labelAt, hx] at h4
    push Not at h4
    obtain ⟨t, z, hst, ht, hz⟩ := h4 y hy h3
    refine ⟨t, by rw [mem_faces, ht]; rfl, hst, ?_, hlast ht hz⟩
    by_contra! h5
    have h6 := Finset.eq_of_subset_of_card_le hst (by omega)
    rw [← h6, hy, Option.some_inj] at ht
    rw [ht] at h3
    omega
  · -- a point in a wall
    obtain ⟨a, b, -, hab, -⟩ := isClosedFacets_of_isModelledAt D.exists_isDefectSphere X hX.1 s y hy
      (by omega)
    obtain ⟨ha, hal⟩ := (hab a).2 (.inl rfl)
    rw [hy] at hal
    exact ⟨insert a s, by rw [mem_faces, hal]; rfl, Finset.subset_insert a s,
      by rw [Finset.card_insert_of_notMem ha]; omega, hlast hal h3⟩
  · obtain ⟨i, l⟩ := y
    obtain rfl : i = Fin.last 3 := Fin.ext h3
    exact absurd hy (hl l)

end DefectTQFT.StratifiedComplex.IsDefectSphere
