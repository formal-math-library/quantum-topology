/-
Smoothed barycentric coordinates on a part of a triangulated space.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedCoordinates
import Canon.Lemmas.Triangulation.Amalgam

/-!
# Smoothed coordinates on a subcomplex

When a triangulated space lies in another one as a subcomplex, smoothed coordinates of the part,
with the value zero for the other vertices, satisfy the conditions at its points in the whole space.

## Main results

* `TriangulationB.coordinates_eq_extend`
* `TriangulationB.IsSmoothedAt.of_part`
-/

open Set Filter Topology Function AbstractSimplicialComplex
open DefectTQFT (coordinates)

namespace TriangulationB

variable {X X₀ : Type*} [TopologicalSpace X] [TopologicalSpace X₀] {T : TriangulationB X}
  {T₀ : TriangulationB X₀} {j : X₀ → X} {g : Fin T₀.numVertices → Fin T.numVertices}
  (hg : Injective g) (hmem : ∀ s ∈ T₀.faces, s.image g ∈ T.faces)
  (happly : ∀ (y : T₀.complex.stdRealization) (y' : T.complex.stdRealization),
    (∀ v, (y' : Fin T.numVertices → ℝ) (g v) = (y : Fin T₀.numVertices → ℝ) v) →
      T.toHomeomorph y' = j (T₀.toHomeomorph y))
include hg hmem happly

/-- The barycentric coordinates of the points of a subcomplex. -/
theorem coordinates_eq_extend (x : X₀) :
    coordinates T (j x) = extend g (coordinates T₀ x) 0 := by
  obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 (T₀.toHomeomorph.symm x).2
  let y' : T.complex.stdRealization :=
    ⟨_, closedFace_subset_realization T.complex (hmem s hs) (extend_mem_closedFace hg hy)⟩
  have h := happly (T₀.toHomeomorph.symm x) y' fun v => hg.extend_apply _ _ v
  rw [T₀.toHomeomorph.apply_symm_apply] at h
  rw [← h]
  exact congrArg Subtype.val (T.toHomeomorph.symm_apply_apply y')

/-- Smoothed coordinates of a subcomplex satisfy the conditions in the whole space. -/
theorem IsSmoothedAt.of_part {ε : ℝ} (hε : 0 < ε) {l₀ : X₀ → Fin T₀.numVertices → ℝ}
    {l : X → Fin T.numVertices → ℝ} (hl : ∀ x, l (j x) = extend g (l₀ x) 0) {x : X₀}
    (h : T₀.IsSmoothedAt ε l₀ x) : T.IsSmoothedAt ε l (j x) where
  norm_sub_lt := by
    rw [hl, coordinates_eq_extend hg hmem happly]
    refine (pi_norm_lt_iff hε).2 fun v => ?_
    by_cases hv : ∃ u, g u = v
    · obtain ⟨u, rfl⟩ := hv
      rw [Pi.sub_apply, hg.extend_apply, hg.extend_apply]
      exact (norm_le_pi_norm (l₀ x - coordinates T₀ x) u).trans_lt h.norm_sub_lt
    · rw [Pi.sub_apply, extend_apply' _ _ _ hv, extend_apply' _ _ _ hv, sub_self, norm_zero]
      exact hε
  deriv_pos c hc hs hv γ hγ := by
    have hco := coordinates_eq_extend hg hmem happly
    obtain ⟨s, hs', hy⟩ := mem_iUnion₂.1 (T₀.toHomeomorph.symm x).2
    have hcg : ∀ v, c v ≠ 0 → ∃ u, g u = v := fun v hv' => by
      by_contra hn
      have := hv v hv'
      rw [hco, extend_apply' _ _ _ hn] at this
      exact hε.not_ge this
    have hsum (f : Fin T.numVertices → ℝ) : ∑ v, c v * f v = ∑ u, c (g u) * f (g u) :=
      (Fintype.sum_of_injective g hg _ _ (fun v hv' => by
        rw [not_not.1 (mt (hcg v) (by simpa using hv')), zero_mul]) fun _ => rfl).symm
    have hge : ∀ u, c (g u) ≠ 0 → ε ≤ coordinates T₀ x u := fun u hu =>
      (hv _ hu).trans_eq (by rw [hco, hg.extend_apply])
    have hp : ∀ᶠ a in 𝓝 (0 : ℝ), coordinates T₀ x + a • (c ∘ g) ∈ closedFace s := by
      have h1 (u) : ∀ᶠ a in 𝓝 (0 : ℝ), 0 ≤ coordinates T₀ x u + a * c (g u) := by
        by_cases hu : c (g u) = 0
        · exact Eventually.of_forall fun a => by
            rw [hu, mul_zero, add_zero]
            exact hy.1.1 u
        · have : Tendsto (fun a : ℝ => coordinates T₀ x u + a * c (g u)) (𝓝 0)
              (𝓝 (coordinates T₀ x u)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
          exact (this.eventually_const_lt (hε.trans_le (hge u hu))).mono fun a ha => ha.le
      filter_upwards [eventually_all.2 h1] with a ha
      refine ⟨⟨ha, ?_⟩, fun u hu => ?_⟩
      · have h2 := hsum 1
        simp only [Pi.one_apply, mul_one, hs] at h2
        simp only [Pi.add_apply, Pi.smul_apply, comp_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← h2, mul_zero, add_zero]
        exact hy.1.2
      · have h2 : coordinates T₀ x u = 0 := hy.2 u hu
        have h3 : c (g u) = 0 := by
          by_contra h3
          exact hε.not_ge ((hge u h3).trans_eq h2)
        simp [h2, h3]
    classical
    let γ₀ (a : ℝ) : X₀ := if h : coordinates T₀ x + a • (c ∘ g) ∈ T₀.complex.stdRealization then
      T₀.toHomeomorph ⟨_, h⟩ else x
    have hγ₀ : ∀ᶠ a in 𝓝 (0 : ℝ),
        coordinates T₀ (γ₀ a) = coordinates T₀ x + a • (c ∘ g) ∧ γ a = j (γ₀ a) := by
      filter_upwards [hp, hγ] with a ha ha'
      have h1 := closedFace_subset_realization T₀.complex hs' ha
      refine ⟨?_, ?_⟩
      · simp only [γ₀, dif_pos h1]
        exact congrArg Subtype.val (T₀.toHomeomorph.symm_apply_apply _)
      · simp only [γ₀, dif_pos h1]
        refine (T.toHomeomorph.apply_symm_apply _).symm.trans (happly _ _ fun u => ?_)
        refine (congrFun ha' (g u)).trans ?_
        rw [Pi.add_apply, hco, hg.extend_apply]
        rfl
    have h0 := h.deriv_pos (c ∘ g) (fun h0 => hc (funext fun v => ?_)) ?_ (fun u hu => hge u hu) γ₀
      (hγ₀.mono fun a ha => ha.1)
    · refine h0.trans_eq (EventuallyEq.deriv_eq (hγ₀.mono fun a ha => ?_))
      simp only [hsum, ha.2, hl, hg.extend_apply, comp_apply]
    · by_contra hv'
      obtain ⟨u, rfl⟩ := hcg v hv'
      exact hv' (congrFun h0 u)
    · simpa [hs] using (hsum 1).symm

end TriangulationB
