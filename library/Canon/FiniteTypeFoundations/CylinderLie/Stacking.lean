/-
The monoid of homology cylinders under stacking.
-/
import Canon.FiniteTypeFoundations.Cobordism.Composition
import Canon.FiniteTypeFoundations.Cobordism.Identity
import Canon.FiniteTypeFoundations.CylinderLie.Cylinder
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Composite
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Identity
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeAssoc
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeUnits

/-!
# The monoid of homology cylinders

A composite of two homology cylinders over `F_g` is a homology cylinder and so is the product
`F_g × [-1, 1]`.  So stacking makes the set `C` of classes a monoid, the first factor below.

## Main definitions

* `FiniteTypeFoundations.CylinderLie.stackingMonoid g`: the monoid structure on `Cylinder g`.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g : ℕ}

/-- The composite of the classes of two homology cylinders has such a representative. -/
theorem exists_representative_comp (x y : Cylinder g) :
    ∃ M : Cobordism g g, Quot.mk _ M = CobordismClass.comp y.1 x.1 ∧ M.IsHomologyCylinder := by
  obtain ⟨M, hMe, hM⟩ := x.2
  obtain ⟨N, hNe, hN⟩ := y.2
  obtain ⟨P, hP⟩ := Cobordism.exists_isComposite N M
  refine ⟨P, ?_, hP.isHomologyCylinder hN hM⟩
  rw [← hMe, ← hNe]
  exact (CobordismClass.comp_mk hP).symm

/-- The **monoid `C` of homology cylinders** over `F_g`: the product `x * y` is the composite
`x ∘ y` of cobordisms, in which the top of `x` is glued to the bottom of `y`, and the unit is the
class of `F_g × [-1, 1]`.

See more: chm-functorial-lmo-invariant p.43 ; chm-functorial-lmo-invariant p.9
Convention: the first factor is below; this is the composite of classes with the second factor as the first arrow. -/
instance stackingMonoid (g : ℕ) : Monoid (Cylinder g) where
  mul x y := ⟨CobordismClass.comp y.1 x.1, exists_representative_comp x y⟩
  one := Cylinder.mk (Cobordism.identity g) (Cobordism.firstHomologyMap_identity_ends g)
  mul_assoc x y z := Subtype.ext (by
    show CobordismClass.comp z.1 (CobordismClass.comp y.1 x.1) =
      CobordismClass.comp (CobordismClass.comp z.1 y.1) x.1
    obtain ⟨M, hM, -⟩ := x.2
    obtain ⟨N, hN, -⟩ := y.2
    obtain ⟨K, hK, -⟩ := z.2
    rw [← hM, ← hN, ← hK]
    obtain ⟨P₁, hP₁⟩ := Cobordism.exists_isComposite K N
    obtain ⟨P, hP⟩ := Cobordism.exists_isComposite P₁ M
    obtain ⟨Q₁, hQ₁⟩ := Cobordism.exists_isComposite N M
    obtain ⟨Q, hQ⟩ := Cobordism.exists_isComposite K Q₁
    show CobordismClass.comp (CobordismClass.mk K)
        (CobordismClass.comp (CobordismClass.mk N) (CobordismClass.mk M)) =
      CobordismClass.comp (CobordismClass.comp (CobordismClass.mk K) (CobordismClass.mk N))
        (CobordismClass.mk M)
    rw [CobordismClass.comp_mk hP₁, CobordismClass.comp_mk hP, CobordismClass.comp_mk hQ₁,
      CobordismClass.comp_mk hQ]
    exact (Quot.sound (hP₁.assoc hP hQ₁ hQ)).symm)
  one_mul x := Subtype.ext (by
    obtain ⟨M, hM, -⟩ := x.2
    show CobordismClass.comp x.1 (CobordismClass.mk (Cobordism.identity g)) = x.1
    rw [← hM]
    obtain ⟨P, hP⟩ := Cobordism.exists_isComposite M (Cobordism.identity g)
    exact (CobordismClass.comp_mk hP).trans (Quot.sound hP.equivalent_of_identity_right))
  mul_one x := Subtype.ext (by
    obtain ⟨M, hM, -⟩ := x.2
    show CobordismClass.comp (CobordismClass.mk (Cobordism.identity g)) x.1 = x.1
    rw [← hM]
    obtain ⟨P, hP⟩ := Cobordism.exists_isComposite (Cobordism.identity g) M
    exact (CobordismClass.comp_mk hP).trans (Quot.sound hP.equivalent_of_identity_left))

end FiniteTypeFoundations.CylinderLie

end
