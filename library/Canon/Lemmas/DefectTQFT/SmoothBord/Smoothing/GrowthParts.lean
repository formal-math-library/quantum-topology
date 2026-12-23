/-
Families of functions that grow with the coordinates of a triangulated space made of two parts.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.Growth
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedParts
import Canon.Lemmas.Triangulation.CommonPieces

/-!
# Growth with the coordinates of a triangulated space made of two parts

A family of functions on a triangulated space that is the union of two subcomplexes grows with the
barycentric coordinates if it does so on each of the two parts.

## Main results

* `TriangulationB.IsPiece.exists_le_sum`: the growth at the points of one part.
* `TriangulationB.IsPiece.growsWithAt`: the growth in the union.
-/

open Set Filter Topology Function
open DefectTQFT (coordinates)
open Manifold (GrowsWithAt)
open FieldTheoryResults.Orbifold (continuous_coordinates)

/-- A family of numbers that vanishes outside the range of an injective map, restricted and extended
again. -/
theorem FunOnFinite.linearMap_comp_self {n N : ℕ} {g : Fin n → Fin N} (hg : Injective g)
    {c : Fin N → ℝ} (hc : ∀ v, c v ≠ 0 → v ∈ range g) : linearMap ℝ ℝ g (c ∘ g) = c := by
  rw [linearMap_eq_extend hg]
  funext v
  by_cases hv : v ∈ range g
  · obtain ⟨u, rfl⟩ := hv
    rw [hg.extend_apply, comp_apply]
  · rw [extend_apply' _ _ _ hv, Pi.zero_apply, not_ne_iff.1 (mt (hc v) hv)]

namespace TriangulationB

variable {X P Q : Type*} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Q]
  {T : TriangulationB X} {S : TriangulationB P} {S' : TriangulationB Q} {j : P → X} {j' : Q → X}
  {g : Fin S.numVertices → Fin T.numVertices} {g' : Fin S'.numVertices → Fin T.numVertices}
  {N : ℕ} {e : Fin T.numVertices → Fin N} {F : X → Fin N → ℝ} {ε : ℝ} {x : X}

theorem IsPiece.coordinates_eq (h : T.IsPiece S j g) (z : P) :
    coordinates T (j z) = FunOnFinite.linearMap ℝ ℝ g (coordinates S z) := by
  rw [FunOnFinite.linearMap_eq_extend h.injective]
  exact coordinates_eq_extend h.injective h.mem h.apply z

theorem IsPiece.coordinates_apply (h : T.IsPiece S j g) (z : P) (u : Fin S.numVertices) :
    coordinates T (j z) (g u) = coordinates S z u := by
  rw [coordinates_eq_extend h.injective h.mem h.apply, h.injective.extend_apply]

theorem IsPiece.mem_range (h : T.IsPiece S j g) {z : P} {v : Fin T.numVertices}
    (hv : 0 < coordinates T (j z) v) : v ∈ range g := by
  rw [coordinates_eq_extend h.injective h.mem h.apply] at hv
  by_contra h1
  rw [extend_apply' _ _ _ h1] at hv
  exact hv.false

/-- When the positive coordinates of a point of a subcomplex are changed, the new point lies in the
subcomplex, too. -/
theorem IsPiece.exists_eq (h : T.IsPiece S j g) {z : P} {y : X} {c : Fin T.numVertices → ℝ} {t : ℝ}
    (hy : coordinates T y = coordinates T (j z) + t • c) (h0 : ∑ v, c v = 0)
    (hc : ∀ v, c v ≠ 0 → 0 < coordinates T (j z) v) :
    ∃ z', j z' = y ∧ coordinates S z' = coordinates S z + t • (c ∘ g) := by
  obtain ⟨s, hs, hz⟩ := exists_coordinates_mem (T := S) z
  have hcg := FunOnFinite.linearMap_comp_self h.injective fun v hv => h.mem_range (hc v hv)
  obtain ⟨z', hz'⟩ := exists_coordinates_eq hs (add_mem_closedFace hz (v := t • (c ∘ g))
    (fun u hu => by_contra fun h1 => (hc (g u) fun h => h1 (by simp [h])).ne' (by
      rw [h.coordinates_apply, hz.2 u hu])) (by
        have h1 := FunOnFinite.sum_linearMap_mul g (c ∘ g) 1
        simp only [hcg, Pi.one_apply, mul_one, h0] at h1
        simp only [Pi.smul_apply, ← Finset.smul_sum, ← h1, smul_zero]) fun u _ => by
          rw [← h.coordinates_apply]
          exact (coordinates_nonneg y (g u)).trans_eq (congrFun hy (g u)))
  refine ⟨z', injective_coordinates (T := T) ?_, hz'⟩
  rw [hy, h.coordinates_eq, h.coordinates_eq, hz', map_add, map_smul, hcg]

/-- A family that grows with the coordinates of a part grows with those of the whole space, as long
as the points lie in the part. -/
theorem IsPiece.exists_le_sum (h : T.IsPiece S j g) (hj : IsClosedEmbedding j) (hε : 0 < ε)
    (hF : ∀ z, j z = x → GrowsWithAt (coordinates S) (e ∘ g) ε (F ∘ j) z)
    {c : Fin T.numVertices → ℝ} (hc : FunOnFinite.linearMap ℝ ℝ e c ≠ 0) (h0 : ∑ v, c v = 0)
    (hl : ∀ v, c v ≠ 0 → ε ≤ coordinates T x v) : ∃ κ > (0 : ℝ), ∀ᶠ p : X × X in 𝓝 (x, x),
      p.1 ∈ range j → ∀ t > (0 : ℝ), coordinates T p.2 = coordinates T p.1 + t • c →
        κ * t ≤ ∑ v, c v * (F p.2 (e v) - F p.1 (e v)) := by
  by_cases hx : x ∈ range j
  · obtain ⟨z, rfl⟩ := hx
    have hcg := FunOnFinite.linearMap_comp_self h.injective fun v hv =>
      h.mem_range (hε.trans_le (hl v hv))
    obtain ⟨κ, hκ, h1⟩ := (hF z rfl).exists_le_sum (c ∘ g)
      (by rwa [FunOnFinite.linearMap_comp, LinearMap.comp_apply, hcg])
      (by simpa [hcg, h0] using (FunOnFinite.sum_linearMap_mul g (c ∘ g) 1).symm)
      fun u hu => (hl _ hu).trans_eq (h.coordinates_apply z u)
    rw [(hj.isEmbedding.prodMap hj.isEmbedding).isInducing.nhds_eq_comap, eventually_comap] at h1
    have h2 : ∀ᶠ y in 𝓝 (j z), ∀ v, c v ≠ 0 → 0 < coordinates T y v := eventually_all.2 fun v => by
      by_cases hv : c v = 0
      · exact .of_forall fun _ h => absurd hv h
      · exact (((continuous_apply v).comp continuous_coordinates).continuousAt.eventually
          (lt_mem_nhds (hε.trans_le (hl v hv)))).mono fun _ h _ => h
    refine ⟨κ, hκ, ?_⟩
    filter_upwards [h1, continuous_fst.continuousAt.eventually h2]
    rintro ⟨_, y⟩ h3 h4 ⟨z₁, rfl⟩ t ht hy
    obtain ⟨z₂, rfl, h5⟩ := h.exists_eq hy h0 h4
    have h6 := FunOnFinite.sum_linearMap_mul g (c ∘ g) fun v => F (j z₂) (e v) - F (j z₁) (e v)
    rw [hcg] at h6
    exact (h3 (z₁, z₂) rfl t ht h5).trans_eq h6.symm
  · have h1 : ∀ᶠ y in 𝓝 x, y ∉ range j := hj.isClosed_range.isOpen_compl.mem_nhds hx
    exact ⟨1, one_pos, (continuous_fst.continuousAt.eventually h1).mono fun p hp h => absurd h hp⟩

/-- A family that grows with the coordinates of two parts grows with those of their union. -/
theorem IsPiece.growsWithAt (h : T.IsPiece S j g) (h' : T.IsPiece S' j' g')
    (hj : IsClosedEmbedding j) (hj' : IsClosedEmbedding j') (hX : range j ∪ range j' = univ)
    (hF : ∀ z, j z = x → GrowsWithAt (coordinates S) (e ∘ g) ε (F ∘ j) z)
    (hF' : ∀ z, j' z = x → GrowsWithAt (coordinates S') (e ∘ g') ε (F ∘ j') z) :
    GrowsWithAt (coordinates T) e ε F x := by
  have hn : ‖F x - FunOnFinite.linearMap ℝ ℝ e (coordinates T x)‖ < ε := by
    rcases hX.superset (mem_univ x) with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [h.coordinates_eq, ← LinearMap.comp_apply, ← FunOnFinite.linearMap_comp]
      exact (hF z rfl).norm_sub_lt
    · rw [h'.coordinates_eq, ← LinearMap.comp_apply, ← FunOnFinite.linearMap_comp]
      exact (hF' z rfl).norm_sub_lt
  have hε := (norm_nonneg _).trans_lt hn
  refine ⟨hn, fun c hc h0 hl => ?_⟩
  obtain ⟨κ, hκ, h1⟩ := h.exists_le_sum hj hε hF hc h0 hl
  obtain ⟨κ', hκ', h2⟩ := h'.exists_le_sum hj' hε hF' hc h0 hl
  refine ⟨min κ κ', lt_min hκ hκ', ?_⟩
  filter_upwards [h1, h2] with p h3 h4 t ht hp
  rcases hX.superset (mem_univ p.1) with h5 | h5
  · exact (mul_le_mul_of_nonneg_right (min_le_left κ κ') ht.le).trans (h3 h5 t ht hp)
  · exact (mul_le_mul_of_nonneg_right (min_le_right κ κ') ht.le).trans (h4 h5 t ht hp)

end TriangulationB
