/-
Every relative vector field is homologous to a smooth one.
-/
import Canon.Lemmas.EulerStructure.Correspondence.Smoothing

/-!
# Smooth relative vector fields

Relative vector fields are continuous.  On a compact manifold each of them is homologous to a smooth
one, so smooth fields have the same Euler structures: near every point the constant field of a chart
makes an acute angle with the given one and points outwards as it does, and these conditions are
convex.

## Main results

* `SmoothEulerStructure.IsRelativeVectorField.exists_contMDiff_homologous`: the smooth field.
-/

open Set Filter Bundle VectorFieldTrace
open scoped Manifold Topology ContDiff InnerProductSpace

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- **Smooth fields are enough**: on a compact manifold every relative vector field is homologous to
a smooth one. -/
theorem IsRelativeVectorField.exists_contMDiff_homologous {u : ∀ x : M, TangentSpace I x}
    (hu : IsRelativeVectorField I u) :
    ∃ v : ∀ x : M, TangentSpace I x, IsRelativeVectorField I v ∧
      ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)) ∧ Homologous I u v := by
  obtain ⟨n, e, hes, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 e := hes.of_le (by simp)
  let C (x : M) : Set (TangentSpace I x) :=
    {v | 0 < ⟪push I e x (u x), push I e x v⟫_ℝ ∧ (x ∈ I.boundary M → IsOutward I x v)}
  have hC (x : M) : Convex ℝ (C x) := fun v hv w hw a b ha hb hab => by
    refine ⟨?_, fun hx => convex_setOf_isOutward x (hv.2 hx) (hw.2 hx) ha hb hab⟩
    have h1 := (innerₛₗ ℝ (push I e x (u x))).isLinear
    have h := convex_halfSpace_gt h1 0 hv.1 hw.1 ha hb hab
    rwa [← map_smul, ← map_smul, ← map_add] at h
  have hu0 (x : M) : 0 < ⟪push I e x (u x), push I e x (u x)⟫_ℝ := by
    refine real_inner_self_pos.2 fun h => hu.2.1 x (hinj x ?_)
    exact h.trans (map_zero (push I e x)).symm
  have hloc (x : M) : ∃ U ∈ 𝓝 x, ∃ w : ∀ x : M, TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle I M)) U ∧
        ∀ y ∈ U, w y ∈ C y := by
    let c : E := u x
    have hs := contMDiffOn_constField (I := I) (c := x) (s := c)
    have h0 : constField I x c x = u x :=
      tangentCoordChange_self (I := I) (v := c) (mem_extChartAt_source x)
    have hc : ContinuousOn (fun y => push I e y (constField I x c y)) (extChartAt I x).source := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_push he (p := fun y : (extChartAt I x).source => (y : M))
        (continuousOn_iff_continuous_domRestrict.1 hs.continuousOn)
    have h1 : ∀ᶠ y in 𝓝 x, 0 < ⟪push I e y (u y), push I e y (constField I x c y)⟫_ℝ :=
      continuousAt_const.eventually_lt ((continuous_push he (p := id) hu.1).continuousAt.inner
        (hc.continuousAt (extChartAt_source_mem_nhds x))) (by simpa only [h0] using hu0 x)
    exact ⟨_, inter_mem (extChartAt_source_mem_nhds (I := I) x)
      (h1.and (eventually_isOutward_constField (hu.2.2 x))), _, hs.mono inter_subset_left,
      fun y hy => hy.2⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (F_fiber := E) (n := ⊤)
    (TangentSpace I : M → Type _) C hC hloc
  have hne {x : M} {v : TangentSpace I x} (hv : v ∈ C x) : v ≠ 0 := by
    rintro rfl
    exact hv.1.ne' (by rw [map_zero, inner_zero_right])
  refine ⟨s, ⟨s.contMDiff.continuous, fun x => hne (hs x), fun x => (hs x).2⟩, s.contMDiff,
    fun x => ⟨fun t y => (1 - t) • u y + t • s y, ?_, fun t ht y _ => ?_, fun y _ => by simp⟩⟩
  · exact (Manifold.continuous_tangent_smul_add_smul (p := Prod.snd) (hu.1.comp continuous_snd)
      (s.contMDiff.continuous.comp continuous_snd) (by fun_prop) (by fun_prop)).continuousOn
  · have h := hC y ⟨hu0 y, hu.2.2 y⟩ (hs y) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
    exact ⟨hne h, h.2⟩

end SmoothEulerStructure
