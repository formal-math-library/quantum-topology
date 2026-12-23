import Canon.Geometry.Manifold.NormalVectorField
import Canon.Geometry.Manifold.QuotientNormalBundle.Sanity
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for normal vector fields on a submanifold

A normal vector field is a continuous section of the normal bundle, and the class of a smooth
vector field along the inclusion is one. On the first axis of the plane the normal vector
fields are the classes of the vector fields `x ↦ (0, f x)` with `f` smooth: the absolute
value gives none. On the unit sphere the outward unit normal is a normal vector field that
vanishes nowhere.
-/

namespace Manifold.SmoothNormalVectorField.Sanity

open Bundle Topology Metric
open scoped Manifold ContDiff InnerProductSpace EuclideanSpace
open quotientNormalBundle.Sanity (Total cls)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {V : Type*} [TopologicalSpace V] [ChartedSpace H V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold J 1 M] (i : V → M)

/-- A normal vector field is a section of the normal bundle: its value at `x` lies in the
fibre over `x`. -/
theorem apply_toFun (s : SmoothNormalVectorField I J i) (x : V) :
    (quotientNormalBundle I J i).2 (s.toFun x) = x := by
  obtain ⟨U, hU, w, -, hs⟩ := s.smooth' x
  rw [hs x (mem_of_mem_nhds hU)]
  rfl

/-- A normal vector field is a continuous map to the total space of the normal bundle. -/
theorem continuous_toFun (s : SmoothNormalVectorField I J i) : Continuous s.toFun := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨U, hU, w, hw, hs⟩ := s.smooth' x₀
  have h1 : ContinuousOn
      (fun x => (⟨x, w x⟩ : TotalSpace F (i *ᵖ (TangentSpace J : M → Type _)))) U := by
    rw [(inducing_pullbackTotalSpaceEmbedding F (TangentSpace J) i).continuousOn_iff]
    exact continuousOn_id.prodMk hw.continuousOn
  have h2 : ContinuousOn s.toFun U :=
    ((quotientNormalBundle.Sanity.isQuotientMap_mk I J i).continuous.comp_continuousOn
      h1).congr hs
  exact h2.continuousAt hU

/-- The class of a smooth vector field along `i` is a normal vector field. -/
theorem exists_eq_mk (w : ∀ x : V, TangentSpace J (i x))
    (hw : ContMDiff I J.tangent ∞ (fun x => (⟨i x, w x⟩ : TangentBundle J M))) :
    ∃ s : SmoothNormalVectorField I J i,
      ∀ x, s.toFun x = cls I J i x (w x) :=
  ⟨⟨fun x => cls I J i x (w x), fun _ =>
    ⟨Set.univ, Filter.univ_mem, w, hw.contMDiffOn, fun _ _ => rfl⟩⟩, fun _ => rfl⟩

end General

/-! ### The first axis of the plane -/

/-- On the first axis of the plane, the normal vector fields are the classes of the vector
fields `x ↦ (0, f x)` with `f` smooth. -/
theorem exists_axis_iff_contDiff (f : ℝ → ℝ) :
    (∃ s : SmoothNormalVectorField 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((t, 0) : ℝ × ℝ)),
      ∀ x, s.toFun x = cls 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun t : ℝ => ((t, 0) : ℝ × ℝ)) x ((0, f x) : ℝ × ℝ)) ↔ ContDiff ℝ ∞ f := by
  constructor
  · rintro ⟨s, hs⟩
    refine contDiff_iff_contDiffAt.2 fun x₀ => ?_
    obtain ⟨U, hU, w, hw, hsw⟩ := s.smooth' x₀
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x => (w x : ℝ × ℝ)) U :=
      (contMDiffOn_tangentBundle_modelSpace_mk_iff.1 hw).2
    have h2 : ContDiffOn ℝ ∞ (fun x => (w x : ℝ × ℝ).2) U :=
      (contMDiffOn_iff_contDiffOn.1 h1).snd
    have h3 : ∀ x ∈ U, f x = (w x : ℝ × ℝ).2 := fun x hx =>
      (quotientNormalBundle.Sanity.mk_axis_eq_mk_iff x (0, f x) (w x)).1
        ((hs x).symm.trans (hsw x hx))
    exact (h2.congr h3).contDiffAt hU
  · intro hf
    refine exists_eq_mk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((t, 0) : ℝ × ℝ))
      (fun x => ((0, f x) : ℝ × ℝ)) ?_
    rw [← contMDiffOn_univ]
    refine contMDiffOn_tangentBundle_modelSpace_mk_iff.2 ⟨?_, ?_⟩
    · exact (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)).contMDiffOn
    · exact (contMDiff_iff_contDiff.2 (contDiff_const.prodMk hf)).contMDiffOn

/-- On the first axis of the plane, the classes of the vectors `(0, |x|)` do not form a normal
vector field: the absolute value is not smooth. -/
theorem not_exists_axis_abs :
    ¬ ∃ s : SmoothNormalVectorField 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((t, 0) : ℝ × ℝ)),
      ∀ x, s.toFun x = cls 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun t : ℝ => ((t, 0) : ℝ × ℝ)) x ((0, |x|) : ℝ × ℝ) := by
  rw [exists_axis_iff_contDiff]
  intro h
  exact not_differentiableAt_abs_zero ((h.differentiable (by simp)) 0)

/-! ### The unit sphere -/

/-- The outward unit normal of the unit sphere `Sᵏ ⊆ ℝᵏ⁺¹` is a normal vector field, and it
vanishes nowhere. -/
theorem exists_sphere (k : ℕ) :
    ∃ s : SmoothNormalVectorField (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → _),
      (∀ x, s.toFun x = cls (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        Subtype.val x (x : EuclideanSpace ℝ (Fin (k + 1)))) ∧
      ∀ x, s.toFun x ≠ cls (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        Subtype.val x (0 : EuclideanSpace ℝ (Fin (k + 1))) := by
  have hc : ContMDiff (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → _) := contMDiff_coe_sphere
  obtain ⟨s, hs⟩ := exists_eq_mk (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
    (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → _)
    (fun x => (x : EuclideanSpace ℝ (Fin (k + 1)))) (by
      rw [← contMDiffOn_univ]
      exact contMDiffOn_tangentBundle_modelSpace_mk_iff.2 ⟨hc.contMDiffOn, hc.contMDiffOn⟩)
  refine ⟨s, hs, fun x h => ?_⟩
  rw [hs x] at h
  obtain ⟨u, hu⟩ := (quotientNormalBundle.Sanity.mk_eq_mk_iff _ _ _ x _ _).1 h
  have h1 := (quotientNormalBundle.Sanity.mem_tangent_sphere_iff k x
    ((x : EuclideanSpace ℝ (Fin (k + 1))) - 0)).1 ⟨u, hu⟩
  rw [sub_zero, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at h1
  norm_num at h1

end Manifold.SmoothNormalVectorField.Sanity
