/-
The mapping cylinder of a composite of diffeomorphisms of oriented bordisms is a vertical
composite of the two mapping cylinders.
-/
import Canon.Bordism.TwoGluing
import Canon.Bordism.TwoMappingCylinder
import Canon.Lemmas.Bordism.TwoCylinderUnit

/-!
# Mapping cylinders of composites

For orientation-preserving diffeomorphisms `φ : S ≃ T` and `χ : T ≃ U` of oriented bordisms from
`M` to `N` which respect the collars near the boundary, the class of the mapping cylinder of
`χ ∘ φ` is a vertical composite of the classes of the mapping cylinders of `φ` and of `χ`.

The three classes are represented on the one manifold `[0, 1] × T`: the cylinder over `T` with
its source read from `S` through `φ` is equivalent to the mapping cylinder of `φ`; with its
target read from `U` through `χ` it is the mapping cylinder of `χ`; with both, it is equivalent
to the mapping cylinder of `χ ∘ φ`.  The right unit law for the first of them, with the target
of its cylinder and of the composite read through `χ`, is then the gluing.

## Main results

* `BordismB.TwoBordism.IsVerticalGluing.relabelTarget`: reading the target of the upper piece
  and of the whole through a diffeomorphism keeps a vertical gluing.
* `BordismB.TwoBordism.relabelSource_cylinder_relabelTarget_equiv`: the cylinder over `T` read
  through `φ` and `χ` is equivalent to the mapping cylinder of `χ ∘ φ`.
* `BordismB.TwoBordism.Class.isVComp_mk_mappingCylinder`: the composition law on classes.
-/

open scoped Manifold ContDiff
open Set

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T U U' : BordismB M N}

/-- A vertical gluing stays one when the target of the upper piece and the target of the whole
are read through the same diffeomorphism `χ : U ≃ U'`. -/
theorem IsVerticalGluing.relabelTarget {W₁ : TwoBordism S T} {W₂ : TwoBordism T U}
    {X : TwoBordism S U} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : IsVerticalGluing W₁ W₂ X j₁ j₂)
    (χ : U.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ U'.carrier)
    (hχ : U.orientation.Preserves U'.orientation χ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      χ (U.inCollar p) = U'.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      χ (U.outCollar p) = U'.outCollar p) :
    IsVerticalGluing W₁ (W₂.relabelTarget χ hχ hin hout) (X.relabelTarget χ hχ hin hout)
      j₁ j₂ := by
  obtain ⟨hseam, hs, ⟨ε, hε, ht⟩, hside⟩ := h
  exact ⟨hseam, hs, ⟨ε, hε, fun p hp => ht (p.1, χ.symm p.2) hp⟩, hside⟩

variable (φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
  (hφ : S.orientation.Preserves T.orientation φ)
  (hφin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
    φ (S.inCollar p) = T.inCollar p)
  (hφout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
    φ (S.outCollar p) = T.outCollar p)
  (χ : T.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ U.carrier)
  (hχ : T.orientation.Preserves U.orientation χ)
  (hχin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
    χ (T.inCollar p) = U.inCollar p)
  (hχout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
    χ (T.outCollar p) = U.outCollar p)
  (hφχ : S.orientation.Preserves U.orientation (φ.trans χ))
  (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
    (φ.trans χ) (S.inCollar p) = U.inCollar p)
  (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
    (φ.trans χ) (S.outCollar p) = U.outCollar p)

include hφχ hin hout in
/-- The cylinder over `T` whose source is read from `S` through `φ : S ≃ T` and whose target is
read from `U` through `χ : T ≃ U` is equivalent to the mapping cylinder of `χ ∘ φ`, by the
diffeomorphism `(u, q) ↦ (u, φ⁻¹ q)`. -/
theorem relabelSource_cylinder_relabelTarget_equiv :
    (((cylinder T).relabelSource φ hφ hφin hφout).relabelTarget χ hχ hχin hχout).Equiv
      (mappingCylinder (φ.trans χ) hφχ hin hout) := by
  obtain ⟨ε₁, hε₁, hin'⟩ := hφin
  obtain ⟨ε₂, hε₂, hout'⟩ := hφout
  have hφs : T.orientation.Preserves S.orientation φ.symm :=
    hφ.of_inverse φ.apply_symm_apply (φ.mdifferentiable (by simp))
      (φ.symm.mdifferentiable (by simp))
  refine ⟨(Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr φ.symm,
    Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id _) hφs
      mdifferentiable_id (φ.symm.mdifferentiable (by simp)),
    min ε₁ ε₂, lt_min hε₁ hε₂, fun p _ => ?_, fun p _ => rfl, fun p hp => ?_, fun p hp => ?_⟩
  · exact Prod.ext rfl (φ.symm_apply_apply p.2)
  · refine Prod.ext rfl ?_
    show φ.symm (T.inCollar (p.1, ((cylinderDiffeomorph M) p.2).2)) = _
    rw [← hin' (p.1, ((cylinderDiffeomorph M) p.2).2) (lt_of_lt_of_le hp (min_le_left _ _)),
      φ.symm_apply_apply]
    rfl
  · refine Prod.ext rfl ?_
    show φ.symm (T.outCollar (p.1, ((cylinderDiffeomorph N) p.2).2)) = _
    rw [← hout' (p.1, ((cylinderDiffeomorph N) p.2).2) (lt_of_lt_of_le hp (min_le_right _ _)),
      φ.symm_apply_apply]
    rfl

/-- The cylinder over `T` whose source is read from `S` through `φ : S ≃ T` is equivalent to
the mapping cylinder of `φ`, by the diffeomorphism `(u, q) ↦ (u, φ⁻¹ q)`. -/
theorem relabelSource_cylinder_equiv :
    ((cylinder T).relabelSource φ hφ hφin hφout).Equiv (mappingCylinder φ hφ hφin hφout) := by
  obtain ⟨ε₁, hε₁, hin'⟩ := hφin
  obtain ⟨ε₂, hε₂, hout'⟩ := hφout
  have hφs : T.orientation.Preserves S.orientation φ.symm :=
    hφ.of_inverse φ.apply_symm_apply (φ.mdifferentiable (by simp))
      (φ.symm.mdifferentiable (by simp))
  refine ⟨(Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr φ.symm,
    Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id _) hφs
      mdifferentiable_id (φ.symm.mdifferentiable (by simp)),
    min ε₁ ε₂, lt_min hε₁ hε₂, fun p _ => ?_, fun p _ => rfl, fun p hp => ?_, fun p hp => ?_⟩
  · exact Prod.ext rfl (φ.symm_apply_apply p.2)
  · refine Prod.ext rfl ?_
    show φ.symm (T.inCollar (p.1, ((cylinderDiffeomorph M) p.2).2)) = _
    rw [← hin' (p.1, ((cylinderDiffeomorph M) p.2).2) (lt_of_lt_of_le hp (min_le_left _ _)),
      φ.symm_apply_apply]
    rfl
  · refine Prod.ext rfl ?_
    show φ.symm (T.outCollar (p.1, ((cylinderDiffeomorph N) p.2).2)) = _
    rw [← hout' (p.1, ((cylinderDiffeomorph N) p.2).2) (lt_of_lt_of_le hp (min_le_right _ _)),
      φ.symm_apply_apply]
    rfl

namespace Class

include hφχ hin hout in
/-- **Mapping cylinders compose.**  For orientation-preserving diffeomorphisms `φ : S ≃ T` and
`χ : T ≃ U` of bordisms, the class of the mapping cylinder of `χ ∘ φ` is a vertical composite
of the class of the mapping cylinder of `φ`, below, and the class of the mapping cylinder of
`χ`, above. -/
theorem isVComp_mk_mappingCylinder :
    IsVComp (mk (mappingCylinder φ hφ hφin hφout)) (mk (mappingCylinder χ hχ hχin hχout))
      (mk (mappingCylinder (φ.trans χ) hφχ hin hout)) := by
  obtain ⟨j₁, j₂, h⟩ :=
    ((cylinder T).relabelSource φ hφ hφin hφout).exists_isVerticalGluing_cylinder_right
  exact ⟨(cylinder T).relabelSource φ hφ hφin hφout, mappingCylinder χ hχ hχin hχout,
    ((cylinder T).relabelSource φ hφ hφin hφout).relabelTarget χ hχ hχin hχout, j₁, j₂,
    mk_eq_mk_iff.2 (relabelSource_cylinder_equiv φ hφ hφin hφout), rfl,
    mk_eq_mk_iff.2
      (relabelSource_cylinder_relabelTarget_equiv φ hφ hφin hφout χ hχ hχin hχout hφχ hin hout),
    h.relabelTarget χ hχ hχin hχout⟩

end Class

end TwoBordism

end BordismB
