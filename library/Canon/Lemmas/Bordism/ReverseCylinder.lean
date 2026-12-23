/-
The reverse of a cylinder and of the bordism attached to a diffeomorphism.
-/
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.Relabel
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Reversed cylinders

The flip of the interval identifies the reverse of the cylinder over `M` with the cylinder, and
so the reverse of the bordism attached to a diffeomorphism with the bordism attached to its
inverse.

## Main results

* `BordismB.cylinder_reverse_equiv`: the reversed cylinder is equivalent to the cylinder.
* `BordismB.ofDiffeo_reverse_equiv`: the reverse of the bordism of `f` is equivalent to the
  bordism of the inverse of `f`.
-/

noncomputable section

namespace BordismB

open scoped Manifold ContDiff

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The map `s ↦ 1 - s` of the unit interval. -/
private def revCylFlipFun (t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 - (t : ℝ), sub_nonneg.2 t.2.2, sub_le_self _ t.2.1⟩

private theorem contMDiff_revCylFlipFun :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ revCylFlipFun := by
  have h0 : ContDiff ℝ ∞ (fun x : ℝ => 1 - x) := by fun_prop
  have h2 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun t : Set.Icc (0 : ℝ) 1 => 1 - (t : ℝ)) :=
    h0.contMDiff.comp contMDiff_subtype_coe_Icc
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (Set.projIcc (0 : ℝ) 1 zero_le_one)
      (Set.Icc (0 : ℝ) 1) := contMDiffOn_projIcc
  have h3 : revCylFlipFun = Set.projIcc (0 : ℝ) 1 zero_le_one ∘
      (fun t : Set.Icc (0 : ℝ) 1 => 1 - (t : ℝ)) :=
    funext fun t => (Set.projIcc_of_mem zero_le_one (revCylFlipFun t).2).symm
  rw [h3]
  exact contMDiffOn_univ.1
    (hp.comp h2.contMDiffOn (fun t _ => Set.mem_preimage.2 (revCylFlipFun t).2))

/-- The flip `s ↦ 1 - s` of the unit interval, as a diffeomorphism. -/
private def revCylFlip : Set.Icc (0 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Set.Icc (0 : ℝ) 1 where
  toFun := revCylFlipFun
  invFun := revCylFlipFun
  left_inv t := Subtype.ext (sub_sub_cancel 1 (t : ℝ))
  right_inv t := Subtype.ext (sub_sub_cancel 1 (t : ℝ))
  contMDiff_toFun := contMDiff_revCylFlipFun
  contMDiff_invFun := contMDiff_revCylFlipFun

private theorem coe_revCylFlip (t : Set.Icc (0 : ℝ) 1) :
    ((revCylFlip t : Set.Icc (0 : ℝ) 1) : ℝ) = 1 - (t : ℝ) := rfl

/-- The reversed cylinder is equivalent to the cylinder: the flip `(s, x) ↦ (1 - s, x)` of
`[0, 1] × M` exchanges the collars of the two ends. -/
theorem cylinder_reverse_equiv (M : ClosedOrientedManifold m) :
    (cylinder M).reverse.Equiv (cylinder M) := by
  let e : (cylinder M).reverse.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯
      (Set.Icc (0 : ℝ) 1 × M.carrier) :=
    (cylinderDiffeomorph M).trans (revCylFlip.prodCongr (Diffeomorph.refl (𝓡 m) M.carrier ∞))
  refine equiv_cylinder_of_diffeomorph (cylinder M).reverse e (fun p => ?_) (fun p => ?_)
  · refine Prod.ext (Subtype.ext ?_) rfl
    change ((revCylFlip (cylinderOutCollar M.carrier p).1 : Set.Icc (0 : ℝ) 1) : ℝ) = _
    rw [coe_revCylFlip, cylinderOutCollar_fst, cylinderInCollar_fst]
    exact sub_sub_cancel _ _
  · refine Prod.ext (Subtype.ext ?_) rfl
    change ((revCylFlip (cylinderInCollar M.carrier p).1 : Set.Icc (0 : ℝ) 1) : ℝ) = _
    rw [coe_revCylFlip, cylinderOutCollar_fst, cylinderInCollar_fst]

/-- Reversing the bordism attached to a diffeomorphism `f` gives, up to equivalence, the bordism
attached to the inverse of `f`. -/
theorem ofDiffeo_reverse_equiv (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    (ofDiffeo f hf).reverse.Equiv (ofDiffeo f.symm (preserves_symm f hf)) := by
  have h1 : (ofDiffeo f hf).reverse =
      (cylinder M).reverse.relabelIn f.symm (preserves_symm f hf) := rfl
  rw [h1]
  exact ((cylinder_reverse_equiv M).relabelIn f.symm (preserves_symm f hf)).trans
    (ofDiffeo_equiv_relabelIn_cylinder f.symm (preserves_symm f hf)).symm

end BordismB
