/-
Tests for the identity cobordisms.
-/
import Canon.FiniteTypeFoundations.Cobordism.Identity
import Canon.Lemmas.FiniteTypeFoundations.CobordismClassLaws
import Canon.Lemmas.FiniteTypeFoundations.Examples.MappingCylinder
import Canon.Lemmas.FiniteTypeFoundations.Examples.ProductOrientation
import Canon.Lemmas.FiniteTypeFoundations.Examples.TwistedIdentity
import Canon.Lemmas.FiniteTypeFoundations.IdentityCobordism

/-!
# Tests for the identity cobordisms

* The two ends, the side and the orientation of the product, and its first homology.
* It is a unit for the composition of cobordisms.
* Non-example: the product with its top twisted along a handle is another cobordism.
-/

noncomputable section

namespace FiniteTypeFoundations.IdentitySanity

open AlgebraicTopology Set Topology TopManifold

variable {g f : ℕ}

/-- **The product is a unit for composition**: stacked on `M` or under it, it gives `M` up to
equivalence. -/
theorem equivalent_of_isComposite_identity {M P : Cobordism g f}
    (h : Cobordism.IsComposite (Cobordism.identity g) M P ∨
      Cobordism.IsComposite M (Cobordism.identity f) P) : P.Equivalent M :=
  Cobordism.equivalent_of_mk_eq <| h.elim
    (fun h => (CobordismClass.comp_mk h).symm.trans (CobordismClass.identity_comp _))
    fun h => (CobordismClass.comp_mk h).symm.trans (CobordismClass.comp_identity _)

/-- The top is the surface at height `1`. -/
theorem top_apply (x : standardSurface g) :
    (Cobordism.identity g).top x = (x, (⟨1, by norm_num⟩ : Icc (-1 : ℝ) 1)) :=
  productParam_top x

/-- The bottom is the surface at height `-1`. -/
theorem bottom_apply (x : standardSurface g) :
    (Cobordism.identity g).bottom x = (x, (⟨-1, by norm_num⟩ : Icc (-1 : ℝ) 1)) :=
  productParam_bottom x

/-- The side keeps the height and lies over the rim. -/
theorem side_apply (p : sideFaces) :
    (((Cobordism.identity g).side p).2 : ℝ) = (p : Space) 2 ∧
      (((Cobordism.identity g).side p).1 : Space) = p - (p : Space) 2 • vertical := by
  refine ⟨productHeight_side p.2, ?_⟩
  show (p : Space) - productHeight p • vertical = _
  rw [productHeight_side p.2]

/-- The two ends are disjoint. -/
theorem top_ne_bottom (x y : standardSurface g) :
    (Cobordism.identity g).top x ≠ (Cobordism.identity g).bottom y := fun e => by
  rw [top_apply, bottom_apply] at e
  have := congrArg (fun z : standardSurface g × Icc (-1 : ℝ) 1 => (z.2 : ℝ)) e
  norm_num at this

/-- The only orientation preserved by the parametrisation is that of the identity cobordism. -/
theorem orientation_unique (o : TopManifold.Orientation 3 (standardSurface g × Icc (-1 : ℝ) 1))
    (ho : PreservesBoundaryOrientation o (productParam g)) :
    (Cobordism.identity g).orientation.PreservesOn o
      (id : standardSurface g × Icc (-1 : ℝ) 1 → standardSurface g × Icc (-1 : ℝ) 1) univ :=
  preservesOn_of_param (isTopologicalManifold_product g) (isTopologicalManifold_product g)
    (Cobordism.identity g).preservesBoundaryOrientation ho (Homeomorph.refl _) fun _ => rfl

/-- The product has the standard orientation of three-space all along the interval over the patch
of the square: the surface, oriented by the third axis, followed by the interval.  So the
parametrisation keeps the orientation at the bottom end also, the model having there the opposite
of the orientation of the surface. -/
theorem orientation_standard (g : ℕ) :
    ∃ (φ : Space → (Cobordism.identity g).carrier)
      (hφ : ContinuousOn φ {q | q 0 ∈ Ioo (-1) 1 ∧ q 1 ∈ Ioo (1 / 2) 1 ∧ q 2 ∈ Ioc (-1) 1}),
      ∀ q : Space, q 0 ∈ Ioo (-1) 1 → q 1 ∈ Ioo (1 / 2) 1 → q 2 ∈ Ioo (-1) 1 →
        (((φ q).1 : Space) = !₂[q 0, q 1, 0] ∧ ((φ q).2 : ℝ) = q 2) ∧
        ∃ h : φ q ∈ manifoldInterior 3 (Cobordism.identity g).carrier,
          HasSimplexClass hφ (φ q) spaceOrientation
            ((homologyAlong.map ℤ
              (Subtype.val : manifoldInterior 3 (Cobordism.identity g).carrier → _)
              continuous_subtype_val Subtype.val_injective ⟨φ q, h⟩ 3).hom
              ((Cobordism.identity g).orientation.toFun ⟨φ q, h⟩).val) :=
  Cobordism.identity_orientation_standard g

/-- The two ends induce the same map on the first homology. -/
theorem firstHomologyMap_top_eq_bottom (g : ℕ) :
    firstHomologyMap (Cobordism.identity g).top = firstHomologyMap (Cobordism.identity g).bottom :=
  (Cobordism.firstHomologyMap_identity_ends g).2.2

/-- **The identity has the first homology of the surface.** -/
theorem bijective_firstHomologyMap_top (g : ℕ) :
    Function.Bijective (firstHomologyMap (Cobordism.identity g).top) :=
  (Cobordism.firstHomologyMap_identity_ends g).1

/-- **The identity is Lagrangian.** -/
theorem isLagrangian_identity (g : ℕ) : (Cobordism.identity g).IsLagrangian :=
  Cobordism.isLagrangian_identity g

/-- **The product with its top twisted along a handle is another cobordism**, on the same
manifold. -/
theorem exists_twisted_ne_identity (i : Fin g) :
    ∃ (N : Cobordism g g) (_ : (Cobordism.identity g).carrier ≃ₜ N.carrier),
      CobordismClass.mk N ≠ CobordismClass.mk (Cobordism.identity g) := by
  obtain ⟨N, e, hN⟩ := exists_twisted_not_equivalent i
  exact ⟨N, e, fun h => hN (Cobordism.equivalent_of_mk_eq h)⟩

end FiniteTypeFoundations.IdentitySanity

end
