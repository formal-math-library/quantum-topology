import Canon.Lemmas.ComplementaryLemmas.EInfinityRing.Corepresented

/-!
# Free `E∞`-algebras

The free `E∞`-algebra on `n` generators over an `E∞`-ring `R` corepresents the functor that sends an
`E∞`-algebra `C` over `R` to the space `(Ω^∞C)ⁿ`.
-/

universe u

open CategoryTheory

open ComplementaryLemmas.EInfinityRing

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} (R : EInfinityRingSpace P) (n : ℕ)

/-- The functor `C ↦ (Ω^∞C)ⁿ` on `E∞`-algebras `C` over `R`.
See more: Lurie, Elliptic Cohomology II, Warning 1.4.2 (embedded definition).
Catalogue: ht-con-free-commutative-algebra. -/
def pointsPow : Under R ⥤ TopCat.{u} where
  obj C := TopCat.of (Fin n → C.right.carrier)
  map g := TopCat.ofHom ⟨fun c i => Hom.toContinuousMap g.right (c i), by fun_prop⟩

/-- The *free `E∞`-algebra* `R{t₁, …, tₙ}` over `R`: an `E∞`-algebra with a weak homotopy equivalence
`Map_{CAlg_R}(R{t₁, …, tₙ}, C) → (Ω^∞C)ⁿ`, natural in the `E∞`-algebra `C` over `R`. `R{t}` (`n = 1`)
is `A{X}`; `R{} = R`; `R{t} ≄ R[t]` unless `ℚ ⊆ π₀R`.
See more: Lurie, Elliptic Cohomology II, Warning 1.4.2 (embedded definition).
Catalogue: ht-con-free-commutative-algebra. -/
structure FreeAlgebra where
  /-- The `E∞`-algebra `R{t₁, …, tₙ}`. -/
  obj : Under R
  /-- Evaluation at the generators. -/
  eval : spec obj ⟶ pointsPow R n
  isWeakHomotopyEquiv_eval (C : Under R) : (eval.app C).hom.IsWeakHomotopyEquiv

variable {R n}

/-- The generators `tᵢ` of `R{t₁, …, tₙ}`, the values of the identity.
See more: Lurie, Elliptic Cohomology II, Warning 1.4.2 (embedded definition).
Catalogue: ht-con-free-commutative-algebra. -/
noncomputable def FreeAlgebra.gen (F : R.FreeAlgebra n) : Fin n → F.obj.right.carrier :=
  (F.eval.app F.obj).hom (specIdentity F.obj)

end EInfinityRingSpace
