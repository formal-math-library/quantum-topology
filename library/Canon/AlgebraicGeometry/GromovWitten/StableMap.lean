/-
Stable maps to the complex projective line.
-/
import Canon.ClassicalLanglands.CoherentCohomology
import Canon.ClassicalLanglands.ProjectiveLine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Analysis.Complex.Basic

/-!
# Stable maps to the projective line

The domain of a stable map is a connected complex projective curve with any number of components
and no singularities but nodes. The map may be constant on some of them, as long as it has only
finitely many automorphisms. The moduli stack of stable maps is given by its families.

## Main definitions

* `StatementNotions.GromovWitten.IsStableMap`: a stable map of genus `g` and degree `d`.
* `StatementNotions.GromovWitten.IsStableFamily`: a family of stable maps.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits MvPolynomial

namespace StatementNotions.GromovWitten

/-- The union `x y = 0` of the two axes of the complex plane. -/
def planeAxes : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap ℂ (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) ℂ)}))))

/-- A **stable map of genus `g` and degree `d`** to the complex projective line: the domain `C` is
a connected proper curve, perhaps reducible, that is étale locally a line or the union of two axes,
so has at most nodes; its arithmetic genus is `g`; the map has degree `d` over the generic point,
and only finitely many automorphisms.

See more: Fulton–Pandharipande, Notes on stable maps and quantum cohomology (1997), §1.1
Convention: without marked points, over ℂ; the class in H₂(ℙ¹) is the degree; a smooth point has an étale chart to the union of the axes as well; the arithmetic genus is h¹(O_C), C being connected. -/
structure IsStableMap {C : Scheme.{0}} (φ : C ⟶ (projectiveLine ℂ).left) (g d : ℕ) : Prop where
  isProper : IsProper (φ ≫ (projectiveLine ℂ).hom)
  connectedSpace : ConnectedSpace C
  exists_etale : ∀ x : C, ∃ (U : Scheme.{0}) (i : U ⟶ C) (j : U ⟶ planeAxes.left),
    Etale i ∧ Etale j ∧ x ∈ Set.range i ∧ i ≫ φ ≫ (projectiveLine ℂ).hom = j ≫ planeAxes.hom
  genus : ∀ [HasDerivedCategory.{1} C.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)],
    Module.finrank ℂ (Scheme.Modules.cohomologyModule (φ ≫ (projectiveLine ℂ).hom)
      (SheafOfModules.unit C.ringCatSheaf) 1) = g
  degree : ∀ η : (projectiveLine ℂ).left, IsGenericPoint η Set.univ → φ.finrank η = d
  finite_automorphisms : Finite {e : C ≅ C // e.hom ≫ φ = φ}

/-- A **family of stable maps** of genus `g` and degree `d` over the spectrum of a finitely
generated algebra `A`, that is an object of the moduli stack `M̄_g(ℙ¹, d)`: the family of curves
`π` is proper and flat, and on the fibre over every point the map `f` is a stable map.

See more: Fulton–Pandharipande, Notes on stable maps and quantum cohomology (1997), §1.1
Convention: over affine schemes of finite type over ℂ, where it is enough to look at the fibres over the closed points; `π` is the universal curve and `f` the universal map of the family. -/
structure IsStableFamily {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}
    (π : C ⟶ Spec (CommRingCat.of A)) (f : C ⟶ (projectiveLine ℂ).left) (g d : ℕ) : Prop where
  finiteType : Algebra.FiniteType ℂ A
  isProper : IsProper π
  flat : Flat π
  comp_hom : f ≫ (projectiveLine ℂ).hom = π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))
  isStableMap : ∀ p : A →ₐ[ℂ] ℂ,
    IsStableMap (pullback.fst π (Spec.map (CommRingCat.ofHom (p : A →+* ℂ))) ≫ f) g d

end StatementNotions.GromovWitten
