/-
The extended mapping class group consists of weighted mapping cylinders.
-/
import Canon.Lemmas.Bordism.MappingCylinderMap

/-!
# Weighted mapping cylinders and the extended mapping class group

In the category of extended bordisms the mapping cylinders of a surface, with any weight, are closed
under gluing, and their gluing is the product of the extended mapping class group.

## Main results

* `BordismB.ExtendedBordismB.IsGluing.mul_mappingCylinder`: a gluing of two weighted mapping
  cylinders is the weighted mapping cylinder of the product.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace BordismB.ExtendedBordismB

open ClosedOrientedManifold

variable {S : ExtendedSurface}

/-- **A gluing of two weighted mapping cylinders is the weighted mapping cylinder of the product**
in the extended mapping class group: let `X` be a gluing of the mapping cylinders of `f` and `g`
with the weights of two elements `a` and `b` of that group, whose classes are those of `f` and `g`.
Then the bordism of `X` is the mapping cylinder of `f` followed by `g`, up to diffeomorphisms that
respect the ends, and the product `b * a` is the class of `f` followed by `g` with the weight of
`X`. -/
theorem IsGluing.mul_mappingCylinder {a b : S.extendedMappingClassGroup}
    {f g : OrientedDiffeo S.surface S.surface} (hf : IsotopyClass.mk f = a.1)
    (hg : IsotopyClass.mk g = b.1) {X : ExtendedBordismB S S} {j₁ j₂}
    (h : IsGluing ⟨(mappingCylinder f.1 f.2).toBordismB, a.2⟩
      ⟨(mappingCylinder g.1 g.2).toBordismB, b.2⟩ X j₁ j₂) :
    Hom.mk X.toBordismB = Hom.mk
        (mappingCylinder (f.trans g).1 (f.trans g).2 : ExtendedBordismB S S).toBordismB ∧
      b * a = (IsotopyClass.mk (f.trans g), X.weight) := by
  obtain ⟨a, n⟩ := a
  obtain ⟨b, k⟩ := b
  subst hf hg
  obtain ⟨h, β, hβ, hX⟩ := h
  obtain rfl : β = S.intersectionForm :=
    ClosedOrientedManifold.IsCupPairing.eq (k := 1) hβ S.isIntersectionForm_intersectionForm
  refine ⟨?_, Prod.ext rfl ?_⟩
  · refine (Hom.mk_comp_mk_eq_of_isGluing h).symm.trans
      (((congr_arg₂ Hom.comp (ExtendedTQFTB.mk_mappingCylinder_toBordismB f.2)
        (ExtendedTQFTB.mk_mappingCylinder_toBordismB g.2)).trans
          (Hom.ofDiffeo_comp_ofDiffeo f.1 f.2 g.1 g.2)).trans
            (ExtendedTQFTB.mk_mappingCylinder_toBordismB (f.trans g).2).symm)
  · have hw := maslovIndexB_mappingCylinder S f g
    refine Eq.trans ?_ hX.symm
    refine Eq.trans (b := n + k - -_) ?_ (congr_arg (n + k - ·) hw.symm)
    rw [sub_neg_eq_add, add_comm n k]
    rfl

end BordismB.ExtendedBordismB
