import Canon.AlgebraicTopology.Spectrum.Symmetric.Homology
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Opposite.Mon

universe w v v' u u'

open CategoryTheory MonoidalCategory MonObj MonoidalOpposite

namespace SymmetricSpectrum.SymmetricSpherePairingData

open HomotopySetting SpherePairingData

variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C} {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] {L : C ⥤ D} [L.IsLocalization S.stableEquivalence] [SymmetricCategory D]
  (P : SymmetricSpherePairingData S L) (E : D) [MonObj E]

/-- The exterior product in `E`-homology `× : E_k(X) ⊗ E_l(Y) → E_{k+l}(X ∧^L Y)`, (6.7):
`x × y = (µ ∧ X ∧ Y)_*((E ∧ τ̄_{X,E} ∧ Y)_*(x · y))`, `·` the pairing (4.13) and
`E ∧ τ̄_{X,E} ∧ Y` Mathlib's `tensorμ`.
See more: Schwede, Symmetric spectra, Construction 6.6.
Catalogue: ht-con-exterior-product-in-generalized-homology-and-cohomology. -/
noncomputable def homologyCross {X Y : D} {k l : ℤ} (x : (S.trueHomotopyLift L k).obj (E ⊗ X))
    (y : (S.trueHomotopyLift L l).obj (E ⊗ Y)) : (S.trueHomotopyLift L (k + l)).obj (E ⊗ (X ⊗ Y)) :=
  (S.trueHomotopyLift L (k + l)).map (tensorμ E X E Y ≫ (μ[E] ▷ (X ⊗ Y))) (P.derivedPairing x y)

/-- The exterior product in `E`-cohomology, (6.8), on `[X, E]_n × [Y, E]_{n'}` (`n = -k`,
`n' = -l`): `f × g = µ ∘ (f ∧ g)`, `∧` the graded smash pairing (4.7).
See more: Schwede, Symmetric spectra, Construction 6.6.
Catalogue: ht-con-exterior-product-in-generalized-homology-and-cohomology. -/
noncomputable def cohomologyCross {X Y : D} {n n' : ℤ} (f : S.gradedHom L n X E)
    (g : S.gradedHom L n' Y E) : S.gradedHom L (n + n') (X ⊗ Y) E :=
  P.gradedSmash f g ≫ μ[E]

/-- The product of `π_*E = [S, E]_*`, `a · b = µ_*(a · b)` with `·` the pairing (4.13).
See more: Schwede, Symmetric spectra, Construction 6.6.
Catalogue: ht-con-exterior-product-in-generalized-homology-and-cohomology. -/
noncomputable def homotopyMul {l l' : ℤ} (a : (S.trueHomotopyLift L l).obj E)
    (b : (S.trueHomotopyLift L l').obj E) : (S.trueHomotopyLift L (l + l')).obj E :=
  (S.trueHomotopyLift L (l + l')).map μ[E] (P.derivedPairing a b)

/-- The right action (6.12) of `π_*E` on `E_*(X)`, `x · a = x × a` through
`E_l(S) ≅ π_l E` (`ρ_E`) and `X ∧ S ≅ X` (`ρ_X`).
See more: Schwede, Symmetric spectra, Construction 6.6.
Catalogue: ht-con-exterior-product-in-generalized-homology-and-cohomology. -/
noncomputable def homologyActRight {X : D} {j l : ℤ} (x : (S.trueHomotopyLift L j).obj (E ⊗ X))
    (a : (S.trueHomotopyLift L l).obj E) : (S.trueHomotopyLift L (j + l)).obj (E ⊗ X) :=
  (S.trueHomotopyLift L (j + l)).map (E ◁ (ρ_ X).hom)
    (P.homologyCross E x ((S.trueHomotopyLift L l).map (ρ_ E).inv a))

/-- The identity class `Id_E ∈ E^0(E) = [E, E]_0`, `S⁰ ∧ E ≅ 𝟙 ∧ E ≅ E`.
See more: Schwede, Symmetric spectra, Construction 6.13.
Catalogue: ht-con-kronecker-pairing-between-homology-and-cohomology. -/
noncomputable def idClass : S.gradedHom L 0 E E := (P.unitIso.hom ▷ E) ≫ (λ_ E).hom

/-- `E × f = Id_E × f ∈ [E ∧ X, E]_n` for `f ∈ [X, E]_n`, moved along `n = 0 + n`.
See more: Schwede, Symmetric spectra, Construction 6.13.
Catalogue: ht-con-kronecker-pairing-between-homology-and-cohomology. -/
noncomputable def idCross {X : D} {n : ℤ} (f : S.gradedHom L n X E) : S.gradedHom L n (E ⊗ X) E :=
  (eqToHom (congrArg (S.sphereObj L) (zero_add n).symm) ▷ (E ⊗ X)) ≫
    P.cohomologyCross E (P.idClass E) f

/-- The Kronecker pairing (6.14) `⟨f, w⟩ = ((E × f) ∧ Y)_*(w)` for `f ∈ [X, E]_n = E^{-n}(X)` and
`w ∈ E_j(X ∧ Y)`, in `E_{n+j}(Y)` (`k = -n`, `m = n + j`): the action of
`(E × f) ∧ Y ∈ [E ∧ X ∧ Y, E ∧ Y]_n` on `π_j`.
See more: Schwede, Symmetric spectra, Construction 6.13.
Catalogue: ht-con-kronecker-pairing-between-homology-and-cohomology. -/
noncomputable def kroneckerPairing {X Y : D} {n j : ℤ} (f : S.gradedHom L n X E)
    (w : (S.trueHomotopyLift L j).obj (E ⊗ (X ⊗ Y))) :
    (S.trueHomotopyLift L (n + j)).obj (E ⊗ Y) :=
  P.gradedAction ((α_ (S.sphereObj L n) (E ⊗ X) Y).inv ≫ (P.idCross E f ▷ Y))
    ((S.trueHomotopyLift L j).map (α_ E X Y).inv w)

/-- A class `f ∈ E^{-n}(X) = [X, E]_n` is central if `f × E = τ̄_{X,E}^*(E × f)` in
`[X ∧ E, E]_n` (after `n = n + 0`): `f × Id_E = (E × f) ∘ (Sⁿ ∧ τ̄_{X,E})`.
See more: Schwede, Symmetric spectra, Construction 6.13, unnumbered definition (p. 274).
Catalogue: ht-def-central-e-cohomology-class. -/
def IsCentral {X : D} {n : ℤ} (f : S.gradedHom L n X E) : Prop :=
  (eqToHom (congrArg (S.sphereObj L) (add_zero n).symm) ▷ (X ⊗ E)) ≫
      P.cohomologyCross E f (P.idClass E) =
    (S.sphereObj L n ◁ (β_ X E).hom) ≫ P.idCross E f

/-- The Kronecker pairing at `Y = S`, (6.16): `⟨f, x⟩ = (E × f)_*(x) ∈ π_{n+j}E` for
`x ∈ E_j(X)`, (6.14) through `X ≅ X ∧ S` and `E ∧ S ≅ E`.
See more: Schwede, Symmetric spectra, (6.16), unnumbered (p. 277).
Catalogue: ht-con-kronecker-pairing-between-homology-and-cohomology-2. -/
noncomputable def kroneckerPairingSphere {X : D} {n j : ℤ} (f : S.gradedHom L n X E)
    (x : (S.trueHomotopyLift L j).obj (E ⊗ X)) : (S.trueHomotopyLift L (n + j)).obj E :=
  (S.trueHomotopyLift L (n + j)).map (ρ_ E).hom
    (P.kroneckerPairing E (Y := 𝟙_ D) f ((S.trueHomotopyLift L j).map (E ◁ (ρ_ X).inv) x))

/-- The graded right `π_*E`-module homomorphisms `E_*(X) → π_*E` (the `Hom_{π_*E}` of (6.19)):
degreewise additive families `φ_j : E_j(X) → π_j E` with `φ_{j+l}(x · a) = φ_j(x) · a`.
See more: Schwede, Symmetric spectra, (6.19), p. 277.
Catalogue: ht-con-adjoint-of-the-kronecker-pairing-cohomology-to-homology-dual. -/
def IsRightLinear {X : D}
    (φ : ∀ j, (S.trueHomotopyLift L j).obj (E ⊗ X) → (S.trueHomotopyLift L j).obj E) : Prop :=
  (∀ (j : ℤ) (x x' : (S.trueHomotopyLift L j).obj (E ⊗ X)), φ j (x + x') = φ j x + φ j x') ∧
    ∀ (j l : ℤ) (x : (S.trueHomotopyLift L j).obj (E ⊗ X)) (a : (S.trueHomotopyLift L l).obj E),
      φ (j + l) (P.homologyActRight E x a) = P.homotopyMul E (φ j x) a

/-- The adjoint (6.19) of the Kronecker pairing, `E^0(X) → Hom_{π_*E}(E_*(X), π_*E)`,
`f ↦ ⟨f, −⟩`, on CENTRAL `f ∈ [X, E]_0`, with `⟨f, x⟩ ∈ π_{0+j}E = π_j E`. The source, as we read it, states
(6.19) for every `f`, citing (6.18) with `g = ι`; as we formalise them, (6.18) and Prop. 6.15(v) need the first
factor `f` central, and for non-central `f` the map `⟨f, −⟩` is not right `π_*E`-linear, so the
claim read for all `f` fails in Lean; the text asks it for central `f` only. If `E` is homotopy commutative, every
class is central, so nothing is lost there.
See more: Schwede, Symmetric spectra, (6.19), p. 277.
Catalogue: ht-con-adjoint-of-the-kronecker-pairing-cohomology-to-homology-dual. -/
noncomputable def kroneckerAdjoint {X : D} (f : {f : S.gradedHom L 0 X E // P.IsCentral E f})
    (j : ℤ) (x : (S.trueHomotopyLift L j).obj (E ⊗ X)) : (S.trueHomotopyLift L j).obj E :=
  (eqToHom (congrArg (fun i => (S.trueHomotopyLift L i).obj E) (zero_add j)))
    (P.kroneckerPairingSphere E f.1 x)

end SymmetricSpectrum.SymmetricSpherePairingData

namespace CategoryTheory.ModObj

attribute [local instance] MonoidalCategory.MonoidalLeftAction.monoidalOppositeLeftAction

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (E : D) [MonObj E]

/-- The free homotopy `E`-module on `X`: `X ∧ E` with action `X ∧ µ : X ∧ E ∧ E → X ∧ E`
(a right module, `ModObj (mop E)`), left adjoint to the forgetful functor through
`f ↦ f ∘ (X ∧ ι)`.
See more: Schwede, Symmetric spectra, p. 278, prose (within the proof of Proposition 6.20).
Catalogue: ht-def-free-module-over-a-ring-spectrum. -/
@[instance_reducible]
def freeRight (X : D) : ModObj (mop E) (X ⊗ E) where
  smul := (α_ X E E).hom ≫ (X ◁ μ[E])
  one_smul := by
    change (X ⊗ E) ◁ η[E] ≫ (α_ X E E).hom ≫ X ◁ μ[E] = (ρ_ (X ⊗ E)).hom
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, MonObj.mul_one]
    monoidal
  mul_smul := by
    change (X ⊗ E) ◁ μ[E] ≫ (α_ X E E).hom ≫ X ◁ μ[E] =
      (α_ (X ⊗ E) E E).inv ≫ ((α_ X E E).hom ≫ X ◁ μ[E]) ▷ E ≫ (α_ X E E).hom ≫ X ◁ μ[E]
    have h : X ◁ (μ[E] ▷ E) ≫ X ◁ μ[E] = X ◁ ((α_ E E E).hom ≫ E ◁ μ[E] ≫ μ[E]) := by
      rw [← MonoidalCategory.whiskerLeft_comp, MonObj.mul_assoc]
    rw [comp_whiskerRight_assoc, associator_naturality_middle_assoc, h]
    monoidal

end CategoryTheory.ModObj
