import Canon.ClassicalLanglands.DeRhamCohomology
import Canon.Lemmas.ClassicalLanglands.DeRham.SheafInjective
import Canon.Lemmas.ClassicalLanglands.DeRham.SheafLinear

/-!
# De Rham cohomology is the hypercohomology of the de Rham complex

For a smooth scheme `X` over a field of characteristic zero the groups `Extᵐ(O_X, M)` of left
`D_X`-modules are the hypercohomology of the de Rham complex of `M`, naturally in `M` and
compatibly with the connecting maps.

## Main definitions

* `ClassicalLanglands.deRhamComparison`: the isomorphisms.

## Main results

* `ClassicalLanglands.existsUnique_deRhamCohomology_iso_hypercohomology`: the comparison.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian DerivedGeometry Opposite

noncomputable section

namespace ClassicalLanglands

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sheafLinear hasExt_differentialOperatorSheaf

/-- The class of the function `1` in the hypercohomology of the de Rham complex of `O_X`. -/
def hypercohomologyOne :
    (hypercohomology k X.left.toTopCat 0).obj ((deRhamSheaf X).obj (structureModule X)) :=
  (homToHypercohomology X).app (structureModule X) (𝟙 (structureModule X))

variable {X} in
/-- The image of this class under a map out of `O_X`. -/
theorem map_hypercohomologyOne {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (f : structureModule X ⟶ M) :
    ((hypercohomology k X.left.toTopCat 0).map ((deRhamSheaf X).map f)).hom (hypercohomologyOne X) =
      ((homToHypercohomology X).app M).hom f := by
  have h := congrArg (fun φ => φ.hom (𝟙 (structureModule X)))
    ((homToHypercohomology X).naturality f)
  refine Eq.trans h.symm ?_
  change ((homToHypercohomology X).app M).hom (𝟙 _ ≫ f) = _
  rw [Category.id_comp]

variable [CharZero k] [Smooth X.hom]

/-- **De Rham cohomology is the hypercohomology of the de Rham complex.** Exactly one family of
natural isomorphisms carries the identity of `O_X` to the class of the function `1` and commutes
with the connecting maps. -/
theorem existsUnique_deRhamCohomology_iso_hypercohomology :
    ∃! e : ∀ m : ℕ, deRhamCohomology X m ≅ deRhamSheaf X ⋙ hypercohomology k X.left.toTopCat m,
      ((e 0).hom.app (structureModule X)).hom (Ext.mk₀ (𝟙 (structureModule X))) =
        hypercohomologyOne X ∧
      ∀ {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))} (hS : S.ShortExact)
        (m : ℕ) (x : Ext (structureModule X) S.X₃ m),
        ((e (m + 1)).hom.app S.X₁).hom (x.comp hS.extClass rfl) =
          (hypercohomologyδ k X.left.toTopCat (S := S.map (deRhamSheaf X))
            (shortExact_map_deRhamSheaf hS) m (m + 1 : ℕ) rfl).hom
            (((e m).hom.app S.X₃).hom x) := by
  have := SheafOfModules.isGrothendieckAbelian (R := differentialOperatorSheaf X)
  have : EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    IsGrothendieckAbelian.enoughInjectives
  refine existsUnique_ext_iso_hypercohomology (T := deRhamSheaf X)
    (fun hS => shortExact_map_deRhamSheaf hS)
    (fun M => inferInstanceAs (CochainComplex.IsStrictlyGE
      (((deRhamSheafNat X).obj M).extend ComplexShape.embeddingUpNat) 0)) (fun I _ => ?_)
    isZero_hypercohomology_deRhamSheaf_of_injective
  have := isIso_homToHypercohomology_app I
  have h := (ConcreteCategory.isIso_iff_bijective ((homToHypercohomology X).app I)).1 this
  exact ⟨fun f g e => h.1 ((map_hypercohomologyOne f).symm.trans
    (e.trans (map_hypercohomologyOne g))), fun y => (h.2 y).imp fun f e =>
      (map_hypercohomologyOne f).trans e⟩

/-- The isomorphisms of de Rham cohomology with the hypercohomology of the de Rham complex. -/
def deRhamComparison (m : ℕ) :
    deRhamCohomology X m ≅ deRhamSheaf X ⋙ hypercohomology k X.left.toTopCat m :=
  (existsUnique_deRhamCohomology_iso_hypercohomology X).choose m

end ClassicalLanglands

end
