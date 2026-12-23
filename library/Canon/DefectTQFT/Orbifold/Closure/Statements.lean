/-
Generalised orbifolds of Reshetikhin–Turaev theories are Reshetikhin–Turaev theories.
-/
import Canon.DefectTQFT.Orbifold.CrossingCategory
import Canon.DefectTQFT.Orbifold.ReshetikhinTuraev

/-!
# Reshetikhin–Turaev theories close under generalised orbifolds

* `DefectTQFT.orbifold_reshetikhinTuraev_isReshetikhinTuraev`: the orbifold of the theory of a
  modular category by a simple special orbifold datum is the theory of the category of bimodules
  with crossings of that datum.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace DefectTQFT

/-- **Generalised orbifolds of Reshetikhin–Turaev theories are again Reshetikhin–Turaev theories.**

Let `C` be a modular category over an algebraically closed field `k` of characteristic zero, `r` a
square root of its dimension and `D` a simple special orbifold datum in `C`.  Then the category
`C_A` of bimodules with crossings has the monoidal, braided and ribbon structure of the bubble
diagrams, with which it is modular; `r / (φ⁴ tr ψ⁴)` is a square root of its dimension; both
categories have Reshetikhin–Turaev theories; and for each of these theories the orbifold of the
one of `C` exists, has finite-dimensional spaces and is isomorphic, as a symmetric monoidal
functor of extended surfaces and bordisms, to the one of `C_A`.

Catalogue: qt-thm-w-generalised-orbifolds-of-reshetikhinturaev-theor
Convention: theories of a category, and the orbifold of one, are quantified over all data satisfying their descriptions, existence being claimed; the functors are those on surfaces without marked points and bordisms without graphs.
First proved or stated (we believe): Mulevičius, Runkel (2020), Constructing modular categories from orbifold data (modularity); Carqueville, Mulevičius, Runkel, Schaumann, Scherl (2021), Reshetikhin–Turaev TQFTs close under generalised orbifolds (isomorphism of TQFTs). -/
theorem orbifold_reshetikhinTuraev_isReshetikhinTuraev {k : Type v} [Field k] [IsAlgClosed k]
    [CharZero k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hC : TensorCat.IsModular k θ) (r : k)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (D : SpecialOrbifoldDatum k θ)
    (hD : D.IsSimple) :
    ∃ (_ : MonoidalCategory D.CrossingObject) (_ : BraidedCategory D.CrossingObject)
      (_ : RightRigidCategory D.CrossingObject) (θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject)
      (L : (SpecialOrbifoldDatum.CrossingObject.forget D).LaxMonoidal),
      D.IsCanonicalStructure θ' L ∧ TensorCat.IsModular k θ' ∧
      D.sqrtDim r ≠ 0 ∧ D.sqrtDim r ^ 2 = TensorCat.premodularDim k θ' ∧
      Nonempty (RTTheory k θ r) ∧ Nonempty (RTTheory k θ' (D.sqrtDim r)) ∧
      ∀ (Z : RTTheory k θ r) (Z' : RTTheory k θ' (D.sqrtDim r)),
        Nonempty (OrbifoldRTTheory D Z) ∧ ∀ O : OrbifoldRTTheory D Z,
          (∀ S, Module.Finite k (O.obj S)) ∧ O.IsMonoidallyIsomorphic Z' :=
  sorry

end DefectTQFT
