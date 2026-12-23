/-
The double delooping of `ℤ/2` with its two symmetric monoidal structures, and a symmetric
monoidal homomorphism between them: examples shared by the tests of the modules above
`SymmetricHomomorphism`.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.Bicategory.Deloop
import Mathlib.Data.Fintype.Perm

namespace CategoryTheory.Bicategory.SymmetricHomomorphismSanity

open CategoryTheory Bicategory BraidedHomomorphismAxiomsSanity
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-- Monoidal homomorphism cells on the identity of `Deloop` with identity `χ`, `ι`, `δ = 1` and
`ω = w`, `γ = g`. -/
def homData (w g : Equiv.Perm Bool) :
    MonoidalHomomorphismData tensorUnitDeloop tensorUnitDeloop where
  toPseudofunctor := Pseudofunctor.id Deloop
  χ := trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  ι := Bicategory.Equivalence.id pt
  ω _ _ _ := isoOf w
  ω_naturality _ _ _ := permBool_mul_comm _ _
  γ _ := isoOf g
  γ_naturality _ := permBool_mul_comm _ _
  δ _ := isoOf 1
  δ_naturality _ := permBool_mul_comm _ _

/-- Braided cells `braidedDeloop → braidedDeloopOne` on `homData w g`, with `u = v`. -/
def braidedData (w g v : Equiv.Perm Bool) :
    BraidedMonoidalHomomorphismData braidedDeloop braidedDeloopOne where
  toMonoidalHomomorphismData := homData w g
  u _ _ := isoOf v
  u_naturality _ _ := permBool_mul_comm _ _

/-- The identity syllepsis `v = 1` on the braiding of `Deloop`. -/
def syllepsisDeloop : Syllepsis braidingDeloop := ⟨fun _ _ => isoOf 1, fun _ _ => rfl⟩

/-- The symmetric monoidal bicategory `Deloop` with `π = λ = ρ = swap`, `μ = 1` and identity
braiding, hexagonators and syllepsis. -/
def deloopSwap : SymMonBicat.{0, 0, 0} where
  carrier := Deloop
  monoidal := monoidalSwap
  sylleptic :=
    { toBraidedMonoidalBicategory := braidedDeloop
      syllepsis := syllepsisDeloop
      compatR := fun A B C => by
        cases A; cases B; cases C
        exact Equiv.ext fun b => by cases b <;> decide +kernel
      compatS := fun A B C => by
        cases A; cases B; cases C
        exact Equiv.ext fun b => by cases b <;> decide +kernel }
  isSymmetric := fun _ _ => Equiv.ext fun b => by cases b <;> rfl

/-- The symmetric monoidal bicategory `Deloop` with all structure cells identities. -/
def deloopOne : SymMonBicat.{0, 0, 0} where
  carrier := Deloop
  monoidal := monoidalOne
  sylleptic :=
    { toBraidedMonoidalBicategory := braidedDeloopOne
      syllepsis := syllepsisDeloop
      compatR := fun A B C => by
        cases A; cases B; cases C
        exact Equiv.ext fun b => by cases b <;> decide +kernel
      compatS := fun A B C => by
        cases A; cases B; cases C
        exact Equiv.ext fun b => by cases b <;> decide +kernel }
  isSymmetric := fun _ _ => Equiv.ext fun b => by cases b <;> rfl

/-- The two bundles differ: the pentagonator of `deloopSwap` is `swap`, that of `deloopOne` is
the identity. -/
theorem deloopSwap_pentagonator_ne :
    (show Equiv.Perm Bool from (deloopSwap.monoidal.pentagonator.app pt pt pt pt).hom) ≠
      (show Equiv.Perm Bool from (deloopOne.monoidal.pentagonator.app pt pt pt pt).hom) :=
  swap_ne_one

/-- The bundle keeps the structure: the old bundle under `deloopSwap` has the same tensor,
pentagonator and symmetric structure. -/
theorem deloopSwap_toSymmetricMonoidalBicat :
    deloopSwap.toSymmetricMonoidalBicat.pentagonator = pentagonatorSwap ∧
      deloopSwap.toSymmetricMonoidalBicat.unitors = twoUnitorsSwap ∧
        deloopSwap.toSymmetricMonoidalBicat.str = deloopSwap.symmetric :=
  ⟨rfl, rfl, rfl⟩

/-- Sylleptic homomorphism data `deloopSwap → deloopOne` on `braidedData w g v`: (SHA1)
holds for every value of `u = v`, the two copies of `u` cancelling. -/
def syllepticData (w g v : Equiv.Perm Bool) :
    SyllepticMonoidalHomomorphismData deloopSwap.symmetric.toSyllepticMonoidalBicategory
      deloopOne.symmetric.toSyllepticMonoidalBicategory where
  toBraidedMonoidalHomomorphismData := braidedData w g v
  sha1 A B := by
    cases A; cases B
    refine Equiv.ext fun b => ?_
    revert w g v b
    decide +kernel

/-- (HTA1) from `π = swap` to `π′ = 1` holds for the data with `ω = w` exactly when
`w = swap = π π′⁻¹`: the axiom sees the two pentagonators and `ω`. -/
theorem hta1_iff (w g : Equiv.Perm Bool) :
    (homData w g).HTA1 monoidalSwap monoidalOne ↔ w = sw := by
  constructor
  · intro h
    have h' := congrArg (fun x => (show Equiv.Perm Bool from x) false) (h pt pt pt pt)
    clear h
    revert h'
    revert w g
    decide +kernel
  · rintro rfl A B C D
    cases A; cases B; cases C; cases D
    refine Equiv.ext fun b => ?_
    revert g b
    decide +kernel

/-- (HTA2) between the same structures holds exactly when `γ = ω`. -/
theorem hta2_iff (w g : Equiv.Perm Bool) :
    (homData w g).HTA2 monoidalSwap monoidalOne ↔ g = w := by
  constructor
  · intro h
    have h' := congrArg (fun x => (show Equiv.Perm Bool from x) false) (h pt pt)
    clear h
    revert h'
    revert w g
    decide +kernel
  · rintro rfl A B
    cases A; cases B
    refine Equiv.ext fun b => ?_
    revert g b
    decide +kernel

/-- (BHA1) between the same braided structures holds exactly when `u = ω`. -/
theorem bha1_iff (w g v : Equiv.Perm Bool) : (braidedData w g v).BHA1 ↔ v = w := by
  constructor
  · intro h
    have h' := congrArg (fun x => (show Equiv.Perm Bool from x) false) (h pt pt pt)
    clear h
    revert h'
    revert w g v
    decide +kernel
  · rintro rfl A B C
    cases A; cases B; cases C
    refine Equiv.ext fun b => ?_
    revert g v b
    decide +kernel

/-- (BHA2) between the same braided structures holds exactly when `u = ω`. -/
theorem bha2_iff (w g v : Equiv.Perm Bool) : (braidedData w g v).BHA2 ↔ v = w := by
  constructor
  · intro h
    have h' := congrArg (fun x => (show Equiv.Perm Bool from x) false) (h pt pt pt)
    clear h
    revert h'
    revert w g v
    decide +kernel
  · rintro rfl A B C
    cases A; cases B; cases C
    refine Equiv.ext fun b => ?_
    revert g v b
    decide +kernel

/-- A symmetric monoidal homomorphism `deloopSwap → deloopOne` that is not made of
identity cells: the identity homomorphism of `Deloop` with `ω = γ = u = swap`, which carry the
pentagonator `π = swap` of the source to the pentagonator `π′ = 1` of the target. -/
def symHomSwap : SymmetricMonoidalHomomorphism deloopSwap deloopOne where
  __ := syllepticData sw sw sw
  hta1 := (hta1_iff sw sw).2 rfl
  hta2 := (hta2_iff sw sw).2 rfl
  bha1 := (bha1_iff sw sw sw).2 rfl
  bha2 := (bha2_iff sw sw sw).2 rfl

end CategoryTheory.Bicategory.SymmetricHomomorphismSanity
