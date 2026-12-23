import Canon.AlgebraicGeometry.DModule.LocalCohomology
import Canon.AlgebraicGeometry.DModule.CharacteristicVariety
import Canon.AlgebraicGeometry.DModule.LocalizationTransfer
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.AlgebraicGeometry.Noetherian

noncomputable section

open CategoryTheory TopologicalSpace

universe u w

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- The support `supp V` of a sheaf of modules `V` over a sheaf of rings `R` on `X` (for
`R = D_λ` on the flag variety, of a `D_λ`-module): the set of points `x` of `X` whose stalk
`V_x` is nonzero.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §9,
unnumbered (p. 77, before Lemma 9.4).
Catalogue: rt-def-support-coherent-sheaf. -/
def support (M : SheafOfModules.{u} R) : Set X :=
  TopCat.Presheaf.stalkSupport (X := X) M.val.presheaf

end SheafOfModules

namespace DerivedCategory

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]

/-- The support `supp V· = ⋃_{p ∈ ℤ} supp Hᵖ(V·)` of a complex `V·` of sheaves of modules over a
sheaf of rings `R` (for `R = D_λ`, of an object of `D^b(D_λ)`).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §9,
unnumbered (p. 77, prose, before Lemma 9.4).
Catalogue: rt-def-support-object-derived-category. -/
def sheafSupport (K : DerivedCategory (SheafOfModules.{u} R)) : Set X :=
  ⋃ p : ℤ, ((homologyFunctor (SheafOfModules.{u} R) p).obj K).support

end DerivedCategory

namespace DModule

variable (k : Type*) [Field k] [CharZero k] (n : ℕ)

/-- The singular support `sing supp(M) = {x ∈ kⁿ | (x, ξ) ∈ Ch(M) for some ξ ≠ 0}` of a
`D(n)`-module `M`, where the `k`-point `(x, ξ)` of `T*𝔸ⁿ` is the prime `ker(ev_{(x, ξ)})`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §7, unnumbered, p. 27.
Catalogue: rt-def-singular-support. -/
def singSupp (F : Type*) [AddCommGroup F] [Module (Algebra.diffOp k (MvPolynomial (Fin n) k)) F] :
    Set (Fin n → k) :=
  {x | ∃ ξ : Fin n → k, ξ ≠ 0 ∧
    (⟨RingHom.ker (MvPolynomial.eval (Sum.elim x ξ)), RingHom.ker_isPrime _⟩ :
      PrimeSpectrum (CotangentCoordRing k n)) ∈ singularSupport k n F}

end DModule

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- `Coh_Y(X)`: the coherent (finitely presented) sheaves on the locally Noetherian scheme `X`
supported set-theoretically on the closed subset `Y`, i.e. with `supp F ⊆ Y`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §0.1, unnumbered.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §1.2.3,
unnumbered.
Catalogue: rt-def-coherent-sheaves-set-theoretically-supported-closed-subschem. -/
def coherentSupportedIn [IsLocallyNoetherian X] (Y : Closeds X) : ObjectProperty X.Modules :=
  fun F => SheafOfModules.IsFinitePresentation F ∧ SheafOfModules.support F ⊆ Y

variable {X} {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (α : X.ringCatSheaf ⟶ A)

/-- `mod^c(A)`: the coherent `A`-modules, for a sheaf of rings `A` with `α : 𝒪_X → A` on a
locally Noetherian scheme `X`: those whose underlying `𝒪_X`-module is coherent.
See more: Bezrukavnikov–Mirković–Rumynin, *Localization of modules for a semisimple Lie algebra
in prime characteristic*, §3.1.7, unnumbered.
Catalogue: rt-def-categories-coherent-modules-sheaf-algebras-support-subscheme. -/
def coherentModulesOver [IsLocallyNoetherian X] : ObjectProperty (SheafOfModules.{u} A) :=
  fun M => SheafOfModules.IsFinitePresentation ((SheafOfModules.restrictScalars α).obj M)

/-- `mod^c_Y(A)`: the coherent `A`-modules supported set-theoretically in the closed subset `Y`,
i.e. whose underlying `𝒪_X`-module lies in `Coh_Y(X)`.
See more: Bezrukavnikov–Mirković–Rumynin, *Localization of modules for a semisimple Lie algebra
in prime characteristic*, §3.1.7, unnumbered.
Catalogue: rt-def-categories-coherent-modules-sheaf-algebras-support-subscheme. -/
def coherentModulesOverSupportedIn [IsLocallyNoetherian X] (Y : Closeds X) :
    ObjectProperty (SheafOfModules.{u} A) :=
  fun M => X.coherentSupportedIn Y ((SheafOfModules.restrictScalars α).obj M)

end AlgebraicGeometry.Scheme
