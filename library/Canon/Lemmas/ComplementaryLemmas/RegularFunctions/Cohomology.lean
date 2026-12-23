/-
The cohomology of a complex of algebraic representations.
-/
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Subquotient
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# The cohomology of a complex of algebraic representations

Let an affine group `K`, given by its regular functions, act on a complex of vector spaces by chain
maps.  If the representation in degree `i` is algebraic and its derivative is given by chain maps, the
cohomology in degree `i` is algebraic, with the derivative that these chain maps induce.

## Main results

* `ComplementaryLemmas.RegularFunctions.IsAlgebraic.homology`
* `ComplementaryLemmas.homologyMap_eq_zero_of_δ`: a chain map that is the boundary of a cochain of degree `-1`
  acts by zero on cohomology.
-/

open CategoryTheory HopfAlgebra HomologicalComplex

universe w

namespace ComplementaryLemmas

/-- A chain map that is the boundary of a cochain of degree `-1` acts by zero on cohomology. -/
theorem homologyMap_eq_zero_of_δ {A : Type*} [Category A] [Preadditive A] [CategoryWithHomology A]
    {C D : CochainComplex A ℤ} {f : C ⟶ D} {z : CochainComplex.HomComplex.Cochain C D (-1)}
    (h : CochainComplex.HomComplex.δ (-1) 0 z = CochainComplex.HomComplex.Cochain.ofHom f) (n : ℤ) :
    homologyMap f n = 0 := by
  have e := (CochainComplex.HomComplex.Cochain.equivHomotopy f 0).symm
    ⟨z, by rw [h, CochainComplex.HomComplex.Cochain.ofHom_zero, add_zero]⟩
  rw [e.homologyMap_eq, homologyMap_zero]

namespace RegularFunctions

variable {k K : Type*} [Field k] [Group K] {S : RegularFunctions k K} {ι : Type*}
  {c : ComplexShape ι} {C : HomologicalComplex (ModuleCat.{w} k) c} {i : ι}
  {ρ : Representation k K (C.X i)} {a : PointDerivation k S.Ring → Module.End k (C.X i)}

/-- **The cohomology of a complex of algebraic representations.**  Let `K` act on the complex `C` by
the chain maps `r x`, so that the representation in degree `i` is algebraic and its derivative is given
by chain maps `d ξ`.  Then the representation on the cohomology in degree `i` is algebraic, and its
derivative is given by the maps that the `d ξ` induce. -/
theorem IsAlgebraic.homology (h : S.IsAlgebraic ρ a) {r : K → (C ⟶ C)}
    (hr : ∀ x v, ρ x v = ((r x).f i).hom v) {d : PointDerivation k S.Ring → (C ⟶ C)}
    (hd : ∀ ξ v, a ξ v = ((d ξ).f i).hom v) {σ : Representation k K (C.homology i)}
    (hσ : ∀ x v, σ x v = (homologyMap (r x) i).hom v)
    {b : PointDerivation k S.Ring → Module.End k (C.homology i)}
    (hb : ∀ ξ v, b ξ v = (homologyMap (d ξ) i).hom v) : S.IsAlgebraic σ b := by
  have hi : Function.Injective (C.iCycles i).hom := (ModuleCat.mono_iff_injective _).1 inferInstance
  have hcyc (f : C ⟶ C) (v : C.cycles i) :
      (C.iCycles i).hom ((cyclesMap f i).hom v) = (f.f i).hom ((C.iCycles i).hom v) :=
    congrArg (fun g => ModuleCat.Hom.hom g v) (cyclesMap_i f i)
  let τ : Representation k K (C.cycles i) :=
    { toFun x := (cyclesMap (r x) i).hom
      map_one' := LinearMap.ext fun v => hi (by
        rw [hcyc, ← hr, map_one, Module.End.one_apply, Module.End.one_apply])
      map_mul' x y := LinearMap.ext fun v => hi (by
        rw [hcyc, ← hr, map_mul, Module.End.mul_apply, Module.End.mul_apply, hcyc, hcyc, ← hr, ← hr]) }
  have hτ : S.IsAlgebraic τ fun ξ => (cyclesMap (d ξ) i).hom :=
    h.of_injective (C.iCycles i).hom hi (fun x v => (hcyc (r x) v).trans (hr x _).symm)
      fun ξ v => (hcyc (d ξ) v).trans (hd ξ _).symm
  have hπ (f : C ⟶ C) (v : C.cycles i) :
      (C.homologyπ i).hom ((cyclesMap f i).hom v) =
        (homologyMap f i).hom ((C.homologyπ i).hom v) :=
    congrArg (fun g => ModuleCat.Hom.hom g v) (homologyπ_naturality f i).symm
  exact hτ.of_surjective (C.homologyπ i).hom ((ModuleCat.epi_iff_surjective _).1 inferInstance)
    (fun x v => (hπ (r x) v).trans (hσ x _).symm) fun ξ v => (hπ (d ξ) v).trans (hb ξ _).symm

end RegularFunctions

end ComplementaryLemmas
