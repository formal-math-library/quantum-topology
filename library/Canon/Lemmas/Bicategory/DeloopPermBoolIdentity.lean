/-
The identity homomorphism, transformation and modification data on the double delooping of
`ℤ/2`, the first examples in the tests of `Monoidal.Homomorphism`.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.Lemmas.Bicategory.DeloopPermBoolSymmetric

/-!
# Identity data on the double delooping of `ℤ/2`

On the symmetric monoidal bicategory `Deloop` (2-cells `Perm Bool`, pentagonator `swap`) the
identity pseudofunctor with identity structure cells gives monoidal, braided, sylleptic and
symmetric monoidal homomorphism data; the identity transformation with `Π = 1`, `M = 1` gives
monoidal and braided monoidal transformation data, and the identity modification is a monoidal
modification of it.

The declarations stay in the namespace in which the tests of `Monoidal.Homomorphism` use them.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.HomomorphismSanity

open PrepWitness

/-- The identity monoidal homomorphism data of the double delooping `Deloop` of `ℤ/2` (2-cells
`Perm Bool`, pentagonator `swap`): the identity homomorphism with identity `χ`, `ι`, `ω`, `γ`,
`δ` (the source's standing example `id_M`). -/
def monoidalHomId_prepWitness : MonoidalHomomorphismData tensorUnitDeloop tensorUnitDeloop where
  toPseudofunctor := Pseudofunctor.id Deloop
  χ := trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  ι := Bicategory.Equivalence.id pt
  ω _ _ _ := isoOf 1
  ω_naturality _ _ _ := rfl
  γ _ := isoOf 1
  γ_naturality _ := rfl
  δ _ := isoOf 1
  δ_naturality _ := rfl

/-- The identity braided monoidal homomorphism data of `braidedDeloop`, with `u = 1`. -/
def braidedHomId_prepWitness : BraidedMonoidalHomomorphismData braidedDeloop braidedDeloop where
  toMonoidalHomomorphismData := monoidalHomId_prepWitness
  u _ _ := isoOf 1
  u_naturality _ _ := rfl

/-- The identity sylleptic monoidal homomorphism data of `syllepticDeloop`; (SHA1) holds. -/
def syllepticHomId_prepWitness :
    SyllepticMonoidalHomomorphismData syllepticDeloop syllepticDeloop where
  toBraidedMonoidalHomomorphismData := braidedHomId_prepWitness
  sha1 _ _ := rfl

/-- The identity symmetric monoidal homomorphism data of `symmetricDeloop`. -/
def symHomId_prepWitness : SymmetricMonoidalHomomorphismData symmetricDeloop symmetricDeloop :=
  syllepticHomId_prepWitness

/-- The identity monoidal transformation data `monoidalHomId_prepWitness ⇒ itself`: the identity
transformation with `Π = 1`, `M = 1`. -/
def monoidalTransId_prepWitness :
    MonoidalTransformationData monoidalHomId_prepWitness monoidalHomId_prepWitness where
  toStrongTrans := Pseudofunctor.StrongTrans.id _
  tensorMod _ _ := isoOf 1
  tensorMod_naturality _ _ := rfl
  unitMod := isoOf 1

/-- The identity braided monoidal transformation data `braidedHomId_prepWitness ⇒ itself`;
(BTA1) holds. -/
def braidedTransId_prepWitness :
    BraidedMonoidalTransformationData braidedHomId_prepWitness braidedHomId_prepWitness where
  toMonoidalTransformationData := monoidalTransId_prepWitness
  bta1 _ _ := rfl

/-- The identity monoidal modification `monoidalTransId_prepWitness ⇛ itself` (Figs. 2.14,
2.15 hold). -/
def monoidalModId_prepWitness :
    MonoidalModification monoidalTransId_prepWitness monoidalTransId_prepWitness where
  toModification := Pseudofunctor.StrongTrans.Modification.id _
  tensor_comm _ _ := rfl
  unit_comm := rfl

end CategoryTheory.Bicategory.HomomorphismSanity
