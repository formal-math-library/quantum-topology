/-
The model identity cylinder of a decorated surface.
-/
import Canon.Lemmas.CGP.CylinderCobordism
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# The model identity cylinder

The model mapping cylinder of the identity of a decorated surface `S`: the cylinder over `S`
with the vertical ribbons over the marked points, the pull-back of the class of `S` along the
projection, and the weight `0`.  Its two ends are the bottom and the top of the cylinder, and
the vertical segment over a base point is a path of the complement of the graph, from a base
point of the incoming end to a base point of the outgoing end.

## Main definitions and results

* `CGP.MarkedPoint.map_refl`: the identity carries a marked point to itself.
* `CGP.MarkDiscs.identityCylinder`: the model identity cylinder.
* `CGP.MarkDiscs.identityCylinder_inEnd`, `CGP.MarkDiscs.identityCylinder_outEnd`: its ends.
* `CGP.MarkDiscs.exists_verticalPath`: the vertical paths over the base points.
* `CGP.MarkDiscs.identityCylinder_cohomologyClass`: its class vanishes when the class of `S`
  does.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP

variable {r : ℕ}

/-- The image of a marked point under the identity is the marked point. -/
theorem MarkedPoint.map_refl (S : ClosedOrientedManifold 2) (p : MarkedPoint r S) :
    MarkedPoint.map (Diffeomorph.refl (𝓡 2) S.carrier ∞) p = p := by
  obtain ⟨pt, positive, vec, hvec, colour, degree, hdeg⟩ := p
  simp only [MarkedPoint.map, Diffeomorph.coe_refl, id_eq]
  congr 1
  rw [mfderiv_id]
  rfl

/-- The identity of a decorated surface pulls its class back to itself. -/
theorem DecoratedSurface.isPullbackOn_refl (S : DecoratedSurface r) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) S.cohomologyClass S.cohomologyClass := by
  have hid : MapsTo (ContinuousMap.id ↥(MarkedPoint.pt '' S.marks)ᶜ)
      (Subtype.val ⁻¹' range S.base) (Subtype.val ⁻¹' range S.base) := fun _ hx => hx
  exact ⟨ContinuousMap.id _, hid, fun _ => rfl, by
    rw [relativeCohomology.map_id, LinearMap.id_apply]⟩

namespace MarkDiscs

variable [NeZero r] {S : DecoratedSurface r} {n : ℕ} (D : MarkDiscs S n)

omit [NeZero r] in
/-- The identity of a decorated surface preserves its orientation. -/
theorem preserves_refl (S : DecoratedSurface r) :
    S.surface.orientation.Preserves S.surface.orientation
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) :=
  Manifold.Orientation.Preserves.id _

omit [NeZero r] in
/-- The identity carries the marked points of a decorated surface onto themselves. -/
theorem map_refl_image_marks (S : DecoratedSurface r) :
    MarkedPoint.map (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) '' S.marks = S.marks := by
  rw [image_congr fun p _ => MarkedPoint.map_refl S.surface p, image_id']

/-- The **model identity cylinder** of the decorated surface `S`: the cylinder over `S` with
the vertical ribbons over the marked points, the pull-back of the class of `S` along the
projection, and the weight `0`. -/
def identityCylinder : DecoratedCobordism S S :=
  D.mappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (preserves_refl S)
    (map_refl_image_marks S) (fun i => ⟨i, rfl⟩) S.isPullbackOn_refl

/-- The incoming end of the model identity cylinder is the bottom of the cylinder. -/
theorem identityCylinder_inEnd (x : S.surface.carrier) :
    D.identityCylinder.toBordismB.inEnd x = cylinderPoint S.surface 0 x :=
  relabelIn_cylinder_inEnd (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (preserves_refl S) x

/-- The outgoing end of the model identity cylinder is the top of the cylinder. -/
theorem identityCylinder_outEnd (x : S.surface.carrier) :
    D.identityCylinder.toBordismB.outEnd x = cylinderPoint S.surface 1 x :=
  relabelIn_cylinder_outEnd (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (preserves_refl S) x

/-- A path of the complement of the graph of the model identity cylinder which runs along the
vertical segment over a point `x` of the surface starts at the point `x` of the incoming end
and ends at the point `x` of the outgoing end. -/
theorem identityCylinder_ends {y₀ y₁ : ↥(D.identityCylinder.graph.support)ᶜ} (γ : Path y₀ y₁)
    {x : S.surface.carrier}
    (hγ : ∀ t : unitInterval, (γ t : D.identityCylinder.toBordismB.carrier) =
      (cylinderDiffeomorph S.surface).symm (t, x)) :
    D.identityCylinder.toBordismB.inEnd x = (y₀ : D.identityCylinder.toBordismB.carrier) ∧
      D.identityCylinder.toBordismB.outEnd x = (y₁ : D.identityCylinder.toBordismB.carrier) := by
  constructor
  · rw [← γ.source, hγ 0, identityCylinder_inEnd]
    show (cylinderDiffeomorph _).symm (projIcc (0 : ℝ) 1 zero_le_one 0, x) = _
    rw [projIcc_left]
    rfl
  · rw [← γ.target, hγ 1, identityCylinder_outEnd]
    show (cylinderDiffeomorph _).symm (projIcc (0 : ℝ) 1 zero_le_one 1, x) = _
    rw [projIcc_right]
    rfl

/-- In the model identity cylinder, the vertical segment over the `i`-th base point is a path
of the complement of the graph, from the `i`-th base point of the incoming end to the `i`-th
base point of the outgoing end. -/
theorem exists_verticalPath (i : Fin S.numComponentsB) :
    ∃ (y₀ y₁ : ↥(D.identityCylinder.graph.support)ᶜ)
      (_ : y₀ ∈ D.identityCylinder.graph.basePoints)
      (_ : y₁ ∈ D.identityCylinder.graph.basePoints) (γ : Path y₀ y₁),
      ∀ t : unitInterval, (γ t : D.identityCylinder.toBordismB.carrier) =
        (cylinderDiffeomorph S.surface).symm (t, S.base i) := by
  have hnot : ∀ t : unitInterval, (cylinderDiffeomorph S.surface).symm (t, S.base i) ∉
      D.identityCylinder.graph.support := by
    intro t ht
    have h1 := (D.mem_support_cylinderGraph (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (preserves_refl S) (map_refl_image_marks S) _).1 ht
    rw [cylinderProj, Diffeomorph.apply_symm_apply] at h1
    exact S.base_notMem i h1
  let γ : Path (⟨_, hnot 0⟩ : ↥(D.identityCylinder.graph.support)ᶜ) ⟨_, hnot 1⟩ :=
    { toFun := fun t => ⟨(cylinderDiffeomorph S.surface).symm (t, S.base i), hnot t⟩
      continuous_toFun :=
        ((cylinderDiffeomorph S.surface).symm.continuous.comp
          (continuous_id.prodMk continuous_const)).subtype_mk _
      source' := rfl
      target' := rfl }
  have hends := D.identityCylinder_ends γ (x := S.base i) fun t => rfl
  exact ⟨_, _, Or.inl ⟨S.base i, ⟨i, rfl⟩, hends.1⟩, Or.inr ⟨S.base i, ⟨i, rfl⟩, hends.2⟩, γ,
    fun t => rfl⟩

/-- The class of the model identity cylinder of a decorated surface with the zero class is
zero. -/
theorem identityCylinder_cohomologyClass (hS : S.cohomologyClass = 0) :
    D.identityCylinder.cohomologyClass = 0 := by
  show relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 _ _ S.cohomologyClass = 0
  rw [hS, map_zero]

end MarkDiscs

end CGP
