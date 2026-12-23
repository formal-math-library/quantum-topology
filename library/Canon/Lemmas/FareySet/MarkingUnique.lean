/-
The universal cover of an ideal triangulation of a Farey set is determined by its labelled pairs.
-/
import Canon.Lemmas.FareySet.LiftRigid

/-!
# The universal cover is determined by the labelled pairs

An ideal triangulation `FareySet.IdealTriangulation G p cusp ι` is recorded in a universal cover
`p : E → S` of a surface, with the neighbourhoods `cusp c` of its cusps.  This file shows that the
surface, the universal cover, the action of the group on it and the position of the cusps in it
are determined by the labelled pairs of cusps: two ideal triangulations with the same labelled
pairs, in two universal covers of two surfaces, differ by a homeomorphism of the surfaces and a
homeomorphism of the universal covers over it which commutes with the group and carries every
cusp of the first to the cusp of the second with the same name.

## Main statement

* `FareySet.IdealTriangulation.exists_homeomorph_of_label_eq`: two universal covers that carry
  the same labelled pairs are isomorphic, over a homeomorphism of the surfaces.
-/

open Surface Filter Topology

namespace FareySet

namespace IdealTriangulation

variable {S S' E E' : Type*} [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace E]
  [TopologicalSpace E'] {G : Type*} {C : Type*} [Group G] [CircularOrder C] [MulAction G C]
  [MulAction G E] [MulAction G E'] [SimplyConnectedSpace E] [SimplyConnectedSpace E']
  {p : E → S} {p' : E' → S'} {cusp : C → Filter E} {cusp' : C → Filter E'} {ι : Type*}

/-- **The universal cover is determined by the labelled pairs.**  Let `T` be an ideal
triangulation of a surface `S` recorded in the universal cover `p : E → S` with the cusps `cusp`,
and `T'` an ideal triangulation of a surface `S'` recorded in the universal cover `p' : E' → S'`
with the cusps `cusp'`, for the same group, the same Farey set and the same indices.  If they
have the same labelled pairs of cusps, then there are homeomorphisms `Φ : S ≃ₜ S'` and
`Φ' : E ≃ₜ E'` with `p' ∘ Φ' = Φ ∘ p`, such that `Φ'` commutes with the action of the group and
carries the cusp `c` of `E` to the cusp `c` of `E'`, for every `c`: the image of the filter
`cusp c` meets the filter `cusp' c`. -/
theorem exists_homeomorph_of_label_eq (T : IdealTriangulation G p cusp ι)
    (T' : IdealTriangulation G p' cusp' ι) (h : T.label = T'.label) :
    ∃ (Φ : S ≃ₜ S') (Φ' : E ≃ₜ E'), (∀ e, p' (Φ' e) = Φ (p e)) ∧
      (∀ (g : G) (e : E), Φ' (g • e) = g • Φ' e) ∧
      ∀ c : C, (map Φ' (cusp c) ⊓ cusp' c).NeBot := by
  have := T.isFareyAction
  obtain ⟨n, T₀, π, h1, h2, h3, h4, h5⟩ := T.exists_surface
  obtain ⟨n', T₀', π', h1', h2', h3', h4', h5'⟩ := T'.exists_surface
  rw [← h] at h1' h2' h3' h4' h5'
  obtain ⟨Φ, Φ', hp, hsmul, -, hface⟩ := exists_homeomorph_lift_of_corner_maps
    T.isQuotientCoveringMap T.disjoint_cusp T.map_smul_cusp T'.isQuotientCoveringMap
    T'.disjoint_cusp T'.map_smul_cusp T.label_smul T.label_eq_none_of_isDiag T.not_crosses
    T.finite_crosses T.exists_crosses T₀ T₀' π π' h1 h2 h3 h4 h5 h1' h2' h3' h4' h5'
  refine ⟨Φ, Φ', hp, hsmul, fun c => ?_⟩
  -- a lift of a face with a vertex at `c` runs into `cusp c`, and its image into `cusp' c`
  have key : ∀ (L : idealTriangle → E) (j : Fin 3),
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 (1 : ℝ))) (cusp c) →
      Tendsto (fun z => Φ' (L z)) (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 (1 : ℝ)))
        (cusp' c) → (map Φ' (cusp c) ⊓ cusp' c).NeBot := by
    intro L j hL hL'
    have := neBot_comap_coord j
    refine NeBot.mono (f := map (fun z => Φ' (L z))
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 (1 : ℝ)))) inferInstance
      (le_inf ?_ hL')
    exact (Filter.map_map (f := comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 (1 : ℝ)))
      (m := L) (m' := Φ')).symm.le.trans (map_mono hL)
  obtain ⟨v, x, y, hvxy, hc⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
    T.exists_crosses T.exists_three c
  obtain ⟨L, hLc, hLp, t1, t2, t3⟩ := h5 v x y hvxy
  obtain ⟨t1', t2', t3'⟩ := (hface v x y hvxy).2 L hLc hLp t1 t2
  rcases hc with rfl | rfl | rfl
  · exact key L _ t1 t1'
  · exact key L _ t2 t2'
  · exact key L _ t3 t3'

end IdealTriangulation

end FareySet
