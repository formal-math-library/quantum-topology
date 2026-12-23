/-
Weak equivalences and homotopy pullback squares of simplicial sets, compared with those of spaces.
-/
import Canon.Lemmas.ComplementaryLemmas.TopologicalFibreProduct
import Canon.Lemmas.FoundationalLemmas.OmegaExamples.SingularWeakEquivalence
import Canon.Models.FurtherNotions.RealizationWeakEquivalence

/-!
# Homotopy fibre products of topological spaces

Lurie, Section 2.1, forms the homotopy fibre product of continuous maps `f : X ⟶ Z` and
`g : Y ⟶ Z` from the triples `(x, y, p)` of two points and a path `p` in `Z` from `f x` to `g y`,
and calls a commuting square a homotopy pullback square when its corner maps to that space by a weak
homotopy equivalence.  The notions for simplicial sets are these, on singular complexes.

## Main statements

* `Checks.TopologicalSpaces.isWeakEquivalence_iff`: a map of simplicial sets is a weak equivalence
  when its realization induces bijections on all homotopy groups.
* `Checks.TopologicalSpaces.isWeakEquivalence_iff_isHomotopyEquiv`: equivalently, when its
  realization is a homotopy equivalence.
* `Checks.TopologicalSpaces.isIso_comparison`: the singular complex of the homotopy fibre product of
  spaces is that of simplicial sets.
* `Checks.TopologicalSpaces.isHomotopyPullback_iff`: homotopy pullback squares.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open CobordismProgram.Realization
open scoped unitInterval

namespace Checks.TopologicalSpaces

/-- **Weak equivalences.** A map of simplicial sets is a weak equivalence exactly when its geometric
realization is a bijection on path components and on all homotopy groups at all points. -/
theorem isWeakEquivalence_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsWeakEquivalence f ↔ (SSet.toTop.map f).hom.IsWeakHomotopyEquiv :=
  (SSet.Ulift.isWeakEquivalence_iff_higherCat f).symm.trans
    (FurtherNotions.isWeakEquivalence_iff_isWeakHomotopyEquiv_toTop f)

/-- A map of simplicial sets is a weak equivalence exactly when its geometric realization has an
inverse up to homotopy. -/
theorem isWeakEquivalence_iff_isHomotopyEquiv {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsWeakEquivalence f ↔ (SSet.toTop.map f).hom.IsHomotopyEquiv := by
  refine ⟨isHomotopyEquiv_toTop_map, fun h => ?_⟩
  refine (isWeakEquivalence_sSetTopAdj_unit Y).of_comp_right ?_
  rw [show f ≫ sSetTopAdj.unit.app Y = sSetTopAdj.unit.app X ≫ TopCat.toSSet.map (SSet.toTop.map f)
    from sSetTopAdj.unit.naturality f]
  exact (isWeakEquivalence_sSetTopAdj_unit X).comp
    (isWeakEquivalence_toSSet_map_of_isHomotopyEquiv _ h)

variable {X Y Z : TopCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The constant paths. -/
def paths.const : Z ⟶ paths Z := TopCat.ofHom ⟨fun z => .const I z, by fun_prop⟩

/-- The correspondence keeps constant paths. -/
theorem pathsEquiv_const {K : SSet.{u}} (φ : K ⟶ TopCat.toSSet.obj Z) :
    pathsEquiv Z K (φ ≫ pathSpace.const _) = φ ≫ TopCat.toSSet.map paths.const := by
  have h₁ : (β_ Δ[1] K).inv ≫ MonoidalClosed.uncurry (φ ≫ pathSpace.const _) =
      CartesianMonoidalCategory.fst K Δ[1] ≫ φ := by
    rw [MonoidalClosed.uncurry_natural_left, pathSpace.const, MonoidalClosed.uncurry_curry]
    rfl
  have h₂ (h : SSet.toTop.obj K ⟶ Z) : homotopyEquiv Z K
      (SSet.toTop.map (CartesianMonoidalCategory.fst K Δ[1]) ≫ h) = h ≫ paths.const := by
    ext p r
    exact congrArg (fun q : SSet.toTop.obj K × I => h q.1)
      ((prodInterval K).apply_symm_apply (p, r))
  change sSetTopAdj.homEquiv _ _ (homotopyEquiv Z K ((sSetTopAdj.homEquiv _ _).symm
    ((β_ Δ[1] K).inv ≫ MonoidalClosed.uncurry (φ ≫ pathSpace.const _)))) = _
  rw [h₁, Adjunction.homEquiv_naturality_left_symm, h₂, Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply]

/-- The comparison map of a commuting square into the homotopy fibre product, by constant paths. -/
def fibreProduct.lift {W : TopCat.{u}} {a : W ⟶ X} {b : W ⟶ Y} (w : a ≫ f = b ≫ g) :
    W ⟶ fibreProduct f g :=
  TopCat.ofHom ⟨fun x => ⟨(a x, b x, .const I (f (a x))), rfl, ConcreteCategory.congr_hom w x⟩,
    by fun_prop⟩

/-- On singular complexes it is the comparison map by constant paths. -/
theorem map_lift_comp_comparison {W : TopCat.{u}} {a : W ⟶ X} {b : W ⟶ Y} (w : a ≫ f = b ≫ g)
    (w' : TopCat.toSSet.map a ≫ TopCat.toSSet.map f = TopCat.toSSet.map b ≫ TopCat.toSSet.map g) :
    TopCat.toSSet.map (fibreProduct.lift f g w) ≫ comparison f g = hoPullback.lift w' := by
  refine hoPullback.hom_ext ?_ ?_ ((pathsEquiv Z _).injective ?_)
  · rw [Category.assoc, comparison, hoPullback.mk_fst, hoPullback.lift_fst, ← Functor.map_comp]
    rfl
  · rw [Category.assoc, comparison, hoPullback.mk_snd, hoPullback.lift_snd, ← Functor.map_comp]
    rfl
  · rw [Category.assoc, comparison, hoPullback.mk_path, hoPullback.lift_path, pathsEquiv_comp,
      Equiv.apply_symm_apply, ← Category.assoc, pathsEquiv_const, ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_comp]
    rfl

/-- **Homotopy pullback squares.** A commuting square of spaces is a homotopy pullback square when
its comparison map into the homotopy fibre product, by constant paths, is a weak homotopy
equivalence. -/
theorem isHomotopyPullback_iff {W X Y Z : TopCat.{0}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (w : a ≫ f = b ≫ g) :
    IsHomotopyPullback (TopCat.toSSet.map a) (TopCat.toSSet.map b) (TopCat.toSSet.map f)
      (TopCat.toSSet.map g) ↔ (fibreProduct.lift f g w).hom.IsWeakHomotopyEquiv := by
  have w' : TopCat.toSSet.map a ≫ TopCat.toSSet.map f =
      TopCat.toSSet.map b ≫ TopCat.toSSet.map g := by
    rw [← Functor.map_comp, ← Functor.map_comp, w]
  have := isIso_comparison f g
  rw [HigherCat.isHomotopyPullback_iff w', ← map_lift_comp_comparison f g w w']
  refine ⟨fun h => FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_of_singular _
    ((isWeakEquivalence_of_isIso (comparison f g)).of_comp_right h), fun h => ?_⟩
  exact ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    (FurtherNotions.isWeakEquivalence_toSSet_map h)).comp (isWeakEquivalence_of_isIso _)

end Checks.TopologicalSpaces
