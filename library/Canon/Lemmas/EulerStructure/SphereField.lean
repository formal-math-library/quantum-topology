/-
Vector fields without zeros of the 3-sphere, written in the quaternion frame, are homologous.
-/
import Canon.EulerStructure.Smooth
import Canon.Lemmas.Manifold.QuaternionFrame
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Vector fields without zeros of the 3-sphere are homologous

The tangent bundle of the 3-sphere of unit quaternions is trivialised by the quaternion frame
`x ↦ (x i, x j, x k)` (`Manifold.quatFrame`), so a vector field is a map to `ℝ³`, its
coefficients, and it has no zeros when the coefficients do not vanish together.  The complement
of a point of the sphere is contractible and the space of non-zero vectors of `ℝ³` is
path-connected; hence on the complement of any point the coefficients of two fields without
zeros are homotopic through maps without zeros, and the two fields are joined by a homotopy of
fields without zeros: they are homologous in the sense of Turaev.

## Main results

* `SmoothEulerStructure.homotopic_sphere_compl_singleton`: two maps from the complement of a
  point of the 3-sphere to the non-zero vectors of `ℝ³` are homotopic.
* `SmoothEulerStructure.exists_homotopy_quatFrame`: two fields with continuous coefficients
  without common zero are joined, on the complement of any point, by a homotopy of fields
  without zeros.
* `Manifold3.isRelativeVectorField_quatFrame_single`: the field `x ↦ x i` is a relative vector
  field of the sphere.
-/

open scoped Manifold ContDiff
open Set Metric

namespace SmoothEulerStructure

/-- The complement of a point of the 3-sphere is contractible: the stereographic projection from
the point is a homeomorphism onto a vector space. -/
theorem contractibleSpace_sphere_compl_singleton (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ContractibleSpace ↥({x}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := norm_eq_of_mem_sphere x
  have e := (stereographic hx).toHomeomorphSourceTarget
  rw [stereographic_target] at e
  have hs : (stereographic hx).source =
      ({x}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := stereographic_source hx
  rw [hs] at e
  exact (e.trans (Homeomorph.Set.univ _)).contractibleSpace

/-- The space of non-zero vectors of `ℝ³` is path-connected. -/
theorem pathConnectedSpace_compl_zero :
    PathConnectedSpace ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  refine isPathConnected_compl_singleton_of_one_lt_rank ?_ 0
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- Two continuous maps from the complement of a point of the 3-sphere to the non-zero vectors
of `ℝ³` are homotopic. -/
theorem homotopic_sphere_compl_singleton (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (f g : C(↥({x}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))))) : f.Homotopic g := by
  have := contractibleSpace_sphere_compl_singleton x
  have := pathConnectedSpace_compl_zero
  have hne : -x ≠ x := by
    intro h
    have h1 : -(x : EuclideanSpace ℝ (Fin 4)) = x := congrArg Subtype.val h
    have h2 : (2 : ℝ) • (x : EuclideanSpace ℝ (Fin 4)) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      exact neg_add_cancel _
    exact ne_zero_of_mem_unit_sphere x ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  have : Nonempty ↥({x}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    ⟨⟨-x, hne⟩⟩
  obtain ⟨a, ha⟩ := (id_nullhomotopic _).comp_right f
  obtain ⟨b, hb⟩ := (id_nullhomotopic _).comp_right g
  rw [ContinuousMap.comp_id] at ha hb
  exact ha.trans ((ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined a b)).trans
    hb.symm)

/-- Two vector fields of the 3-sphere whose coefficients in the quaternion frame are continuous
and do not vanish together are joined, on the complement of any point `x`, by a homotopy of
vector fields without zeros: the complement is contractible, so the coefficients are homotopic as
maps to the non-zero vectors of `ℝ³`. -/
theorem exists_homotopy_quatFrame {c c' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
    EuclideanSpace ℝ (Fin 3)} (hc : Continuous c) (hc' : Continuous c') (h0 : ∀ x, c x ≠ 0)
    (h0' : ∀ x, c' x ≠ 0) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ F : ℝ → ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y,
      ContinuousOn (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
        (univ ×ˢ ({x}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) ∧
      (∀ (t : ℝ) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), y ≠ x → F t y ≠ 0) ∧
      ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, y ≠ x →
        F 0 y = Manifold.quatFrame y (c y) ∧ F 1 y = Manifold.quatFrame y (c' y) := by
  let f : C(↥({x}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨fun y => ⟨c y, h0 y⟩, (hc.comp continuous_subtype_val).subtype_mk _⟩
  let g : C(↥({x}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨fun y => ⟨c' y, h0' y⟩, (hc'.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨H⟩ := homotopic_sphere_compl_singleton x f g
  let F : ℝ → ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y :=
    fun t y => if hy : y ∈ ({x}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) then
      Manifold.quatFrame y (H (projIcc 0 1 zero_le_one t, ⟨y, hy⟩) : EuclideanSpace ℝ (Fin 3))
    else 0
  have hF : ∀ (t : ℝ) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (hy : y ∈ ({x}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))), F t y =
        Manifold.quatFrame y
          (H (projIcc 0 1 zero_le_one t, ⟨y, hy⟩) : EuclideanSpace ℝ (Fin 3)) :=
    fun t y hy => dif_pos hy
  refine ⟨F, ?_, fun t y hy => ?_, fun y hy => ⟨?_, ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hr : ((univ : Set ℝ) ×ˢ
        ({x}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).domRestrict
        (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (⟨p.2, F p.1 p.2⟩ :
            TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) =
        fun p => (⟨p.1.2, Manifold.quatFrame p.1.2
          (H (projIcc 0 1 zero_le_one p.1.1, ⟨p.1.2, p.2.2⟩) : EuclideanSpace ℝ (Fin 3))⟩ :
            TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
      funext p
      rw [domRestrict_apply, hF _ _ p.2.2]
    rw [hr]
    exact Manifold.continuous_quatFrame.comp
      ((continuous_snd.comp continuous_subtype_val).prodMk
        (continuous_subtype_val.comp (H.continuous.comp
          ((continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))))
  · rw [hF t y hy]
    intro h
    exact (H (projIcc 0 1 zero_le_one t, ⟨y, hy⟩)).2
      ((Manifold.quatFrame y).map_eq_zero_iff.1 h)
  · rw [hF 0 y hy, projIcc_left]
    change Manifold.quatFrame y
      (H ((0 : unitInterval), ⟨y, hy⟩) : EuclideanSpace ℝ (Fin 3)) = _
    rw [H.apply_zero]
    rfl
  · rw [hF 1 y hy, projIcc_right]
    change Manifold.quatFrame y
      (H ((1 : unitInterval), ⟨y, hy⟩) : EuclideanSpace ℝ (Fin 3)) = _
    rw [H.apply_one]
    rfl

end SmoothEulerStructure

namespace Manifold3

open SmoothEulerStructure

/-- The field `x ↦ x i` of the 3-sphere of unit quaternions is a relative vector field: it is
continuous and has no zeros, and the sphere has no boundary. -/
theorem isRelativeVectorField_quatFrame_single :
    IsRelativeVectorField (𝓡 3) (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      Manifold.quatFrame x (EuclideanSpace.single 0 1)) := by
  refine ⟨Manifold.continuous_quatFrame.comp (continuous_id.prodMk continuous_const),
    fun x h => ?_, fun x hx => ?_⟩
  · have h1 := (Manifold.quatFrame x).map_eq_zero_iff.1 h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h1
    simp at h2
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)

end Manifold3
