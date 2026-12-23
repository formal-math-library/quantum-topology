/-
Tests of braided and sylleptic monoidal homomorphisms: the homomorphisms between the double
deloopings of `ℤ/4` with all their cells, braided monoidal functors between braided monoidal
categories, monotone additive maps of ordered commutative monoids, the bilinear pairings of
`ℤ/4`, which are braided and not sylleptic, bilinear signs as braiding cells in the model of
integers with multiplied values, the values of (BHA1), (BHA2) on discrete deloopings, the
modification law in the connected model of integers, the invariant pairings of an ordered
commutative monoid, and the comparisons among braided, sylleptic and symmetric monoidal
homomorphisms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.BraidedHomomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism.Sanity
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.Bicategory.ConnectedIntegerModel
import Canon.Lemmas.Bicategory.DeloopFourPairing
import Canon.Lemmas.Bicategory.DiscDeloopPairing
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.Lemmas.Bicategory.ProductModelIdentity
import Canon.Lemmas.Bicategory.ThinSymmetric
import Mathlib.Algebra.Group.PUnit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CategoryTheory.Bicategory.BraidedHomomorphismSanity

universe w v u w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section Forget

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}

variable
  {Sy : SyllepticMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}
  {Sy' : SyllepticMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
    MB'.tensorUnit MB'.twoUnitors}

/-- Symmetric monoidal homomorphisms are the sylleptic monoidal homomorphisms between the
sylleptic monoidal bicategories under two symmetric monoidal bicategories: symmetry of the
bicategories adds neither data nor axioms to a homomorphism. -/
def symmetricEquiv (N : SymMonBicat.{w₁, v₁, u₁}) (N' : SymMonBicat.{w₂, v₂, u₂}) :
    SymmetricMonoidalHomomorphism N N' ≃
      SyllepticMonoidalBicategory.Homomorphism (MB := N.monoidal) (MB' := N'.monoidal)
        N.symmetric.toSyllepticMonoidalBicategory N'.symmetric.toSyllepticMonoidalBicategory where
  toFun H := H.toSylleptic
  invFun H := { __ := H }
  left_inv _ := rfl
  right_inv _ := rfl

end Forget

section Pairing

/-- The identity with `u = 0` satisfies (SHA1) for the syllepsis of any pairing, symmetric or
not: each full twist is `v a b` at `(a, b)`. -/
theorem component_sha1_pairing_id (v : ℤ × ℤ →+ ℤ × ℤ →+ ℤ) :
    TensorComparison.SyllepsisCompatible (Sy := DiscDeloop.syllepticOfPairing v)
      (Sy' := DiscDeloop.syllepticOfPairing v) (DiscDeloop.idComparison (ℤ × ℤ) ℤ).hom
      (fun _ _ => DiscDeloop.isoOf 0) := by
  intro X Y
  apply DiscDeloop.val_injective
  have key : ∀ a c : ℤ, (a + c) + 0 = 0 + (0 + (0 + (0 + (0 + ((0 + ((a + c) + 0)) + 0))))) :=
    fun a c => by omega
  exact key (v X.pt Y.pt) _

/-- The identity of the delooping of `ℤ × ℤ` with 2-cells in `ℤ`, with zero cells. -/
def pairingHom : MonoidalHomomorphism (DiscDeloop.strictMonoidal (ℤ × ℤ) ℤ)
    (DiscDeloop.strictMonoidal (ℤ × ℤ) ℤ) where
  toPseudofunctor := Pseudofunctor.id _
  χ := DiscDeloop.idComparison (ℤ × ℤ) ℤ
  ι := Bicategory.Equivalence.id (⟨0⟩ : DiscDeloop (ℤ × ℤ) ℤ)
  ω _ _ _ := DiscDeloop.isoOf 0
  ω_naturality _ _ _ := DiscDeloop.val_injective rfl
  γ _ := DiscDeloop.isoOf 0
  γ_naturality _ := DiscDeloop.val_injective rfl
  δ _ := DiscDeloop.isoOf 0
  δ_naturality _ := DiscDeloop.val_injective rfl
  hta1 _ _ _ _ := DiscDeloop.val_injective rfl
  hta2 _ _ := DiscDeloop.val_injective rfl

/-- The identity is a sylleptic homomorphism for the syllepsis of every pairing, symmetric or
not, with zero cells `u`. -/
theorem exists_syllepticHomomorphism_pairing_id (v : ℤ × ℤ →+ ℤ × ℤ →+ ℤ) :
    ∃ H : SyllepticMonoidalBicategory.Homomorphism
        (MB := DiscDeloop.strictMonoidal (ℤ × ℤ) ℤ) (MB' := DiscDeloop.strictMonoidal (ℤ × ℤ) ℤ)
        (DiscDeloop.syllepticOfPairing v) (DiscDeloop.syllepticOfPairing v),
      H.toMonoidalHomomorphism = pairingHom ∧ ∀ a b, DiscDeloop.val ℤ (H.u a b).hom = 0 :=
  ⟨{ toMonoidalHomomorphism := pairingHom
     u := fun _ _ => DiscDeloop.isoOf 0
     u_naturality := fun _ _ => DiscDeloop.val_injective rfl
     bha1 := fun _ _ _ => DiscDeloop.val_injective rfl
     bha2 := fun _ _ _ => DiscDeloop.val_injective rfl
     sha1 := component_sha1_pairing_id v }, rfl, fun _ _ => rfl⟩

/-- A braided monoidal homomorphism need not be sylleptic: the identity with zero cells, from the
zero syllepsis to that of the pairing `(a, b) ↦ a₁ b₂` on the same braiding, violates (SHA1). -/
theorem exists_braided_not_sylleptic :
    ∃ H : BraidedMonoidalHomomorphism
        (DiscDeloop.syllepticOfPairing (G := ℤ × ℤ) (A := ℤ) 0).toBraidedMonoidalBicategory
        (DiscDeloop.syllepticOfPairing DiscDeloop.upperPairing).toBraidedMonoidalBicategory,
      H.toMonoidalHomomorphism = pairingHom ∧
      ¬ ∃ K : SyllepticMonoidalBicategory.Homomorphism
          (MB := DiscDeloop.strictMonoidal (ℤ × ℤ) ℤ) (MB' := DiscDeloop.strictMonoidal (ℤ × ℤ) ℤ)
          (DiscDeloop.syllepticOfPairing (G := ℤ × ℤ) (A := ℤ) 0)
          (DiscDeloop.syllepticOfPairing DiscDeloop.upperPairing),
        K.toBraidedMonoidalHomomorphism = H := by
  refine ⟨{ toMonoidalHomomorphism := pairingHom
            u := fun _ _ => DiscDeloop.isoOf 0
            u_naturality := fun _ _ => DiscDeloop.val_injective rfl
            bha1 := fun _ _ _ => DiscDeloop.val_injective rfl
            bha2 := fun _ _ _ => DiscDeloop.val_injective rfl }, rfl, ?_⟩
  rintro ⟨⟨K, sha⟩, hK⟩
  subst hK
  exact absurd (congrArg (DiscDeloop.val ℤ) (sha ⟨(1, 0)⟩ ⟨(0, 1)⟩)) (by decide +kernel)

/-- (SHA1) binds every pair of objects: the identity with zero cells, from the zero syllepsis to
that of the alternating pairing `(a, b) ↦ a₁ b₂ - a₂ b₁`, is braided, and it is not sylleptic,
although the two syllepses agree at every pair `(a, a)`. -/
theorem exists_braided_not_sylleptic_alternating :
    ∃ H : BraidedMonoidalHomomorphism
        (DiscDeloop.syllepticOfPairing (G := ℤ × ℤ) (A := ℤ) 0).toBraidedMonoidalBicategory
        (DiscDeloop.syllepticOfPairing
          (DiscDeloop.upperPairing - DiscDeloop.upperPairing.flip)).toBraidedMonoidalBicategory,
      H.toMonoidalHomomorphism = pairingHom ∧ (∀ a b, DiscDeloop.val ℤ (H.u a b).hom = 0) ∧
      ¬ ∃ K : SyllepticMonoidalBicategory.Homomorphism
          (MB := DiscDeloop.strictMonoidal (ℤ × ℤ) ℤ) (MB' := DiscDeloop.strictMonoidal (ℤ × ℤ) ℤ)
          (DiscDeloop.syllepticOfPairing (G := ℤ × ℤ) (A := ℤ) 0)
          (DiscDeloop.syllepticOfPairing (DiscDeloop.upperPairing - DiscDeloop.upperPairing.flip)),
        K.toBraidedMonoidalHomomorphism = H := by
  refine ⟨{ toMonoidalHomomorphism := pairingHom
            u := fun _ _ => DiscDeloop.isoOf 0
            u_naturality := fun _ _ => DiscDeloop.val_injective rfl
            bha1 := fun _ _ _ => DiscDeloop.val_injective rfl
            bha2 := fun _ _ _ => DiscDeloop.val_injective rfl }, rfl, fun _ _ => rfl, ?_⟩
  rintro ⟨⟨K, sha⟩, hK⟩
  subst hK
  exact absurd (congrArg (DiscDeloop.val ℤ) (sha ⟨(1, 0)⟩ ⟨(0, 1)⟩)) (by decide +kernel)

end Pairing

section Deloop

open DeloopFour

/-- The double delooping of `ℤ/4` (one object `pt`, one 1-cell, 2-cells the elements of `ℤ/4`
under addition, tensor product of 2-cells their sum) as a sylleptic monoidal bicategory, with
pentagonator `π = p`, 2-unitors `λ⁻¹ = ρ⁻¹ = p` and `μ⁻¹ = m`, zero braiding cells, hexagonators
`R = 2p + y` and `S = y`, and syllepsis `-(R + S)`. -/
abbrev syllepticDeloop (p m y : ZMod 4) :
    SyllepticMonoidalBicategory (monoidal p m).toTensorAssociator (monoidal p m).pentagonator
      (monoidal p m).associahedron (monoidal p m).tensorUnit (monoidal p m).twoUnitors :=
  (symmetricOver p m y).toSyllepticMonoidalBicategory

/-- The braided monoidal bicategory under `syllepticDeloop p m y`: hexagonators `R = 2p + y`
and `S = y`. -/
abbrev braidedDeloop (p m y : ZMod 4) :
    BraidedMonoidalBicategory (monoidal p m).toTensorAssociator (monoidal p m).pentagonator
      (monoidal p m).associahedron (monoidal p m).tensorUnit (monoidal p m).twoUnitors :=
  (symmetricOver p m y).toBraidedMonoidalBicategory

/-- The sylleptic monoidal homomorphism `syllepticDeloop p m y → syllepticDeloop p' m' y'` on
the data of `deloopHom`. -/
def deloopSyllepticHom (p m y p' m' y' k g : ZMod 4) :
    (syllepticDeloop p m y).Homomorphism (syllepticDeloop p' m' y') where
  __ :=
    syllepticData p m y p' m' y' k (k * p - p') g (k * p - p' - k * m + m' - g)
      (k * y - y' + (k * p - p')) (by revert p y p' y' k; decide)
  hta1 := (hta1_iff p m p' m' k _ g _).2 rfl
  hta2 := (hta2_iff p m p' m' k _ g _).2 (by ring)
  bha1 := (bha1_iff p m y p' m' y' k _ g _ _).2 (by ring)
  bha2 := (bha2_iff p m y p' m' y' k _ g _ _).2 rfl

/-- (BHA2) in the double delooping: the two pastings through the hexagonators `S` agree for
every braided monoidal homomorphism. -/
theorem deloop_bha2 (p m y p' m' y' : ZMod 4)
    (H : BraidedMonoidalHomomorphism
      (MB := monoidal p m) (MB' := monoidal p' m')
      (symmetric p p m p y).toBraidedMonoidalBicategory
      (symmetric p' p' m' p' y').toBraidedMonoidalBicategory) :
    (TensorComparison.bha2a H.χ.hom H.ω H.u pt pt pt).hom =
      (TensorComparison.bha2b H.χ.hom H.ω H.u pt pt pt).hom :=
  H.bha2 pt pt pt

/-- (BHA2), read from the components alone: `u = kS - S′ + ω`, each cell in the direction of
its field. -/
theorem component_bha2_iff (p m y p' m' y' k w v : ZMod 4) :
    (∀ A B C,
      (TensorComparison.bha2a (Br := (symmetric p p m p y).toBraidedMonoidalBicategory)
          (Br' := (symmetric p' p' m' p' y').toBraidedMonoidalBicategory) (scaleComparison k).hom
          (fun _ _ _ => isoOf w) (fun _ _ => isoOf v) A B C).hom =
        (TensorComparison.bha2b (Br := (symmetric p p m p y).toBraidedMonoidalBicategory)
          (Br' := (symmetric p' p' m' p' y').toBraidedMonoidalBicategory) (scaleComparison k).hom
          (fun _ _ _ => isoOf w) (fun _ _ => isoOf v) A B C).hom) ↔ v = k * y - y' + w :=
  DeloopFour.bha2_iff p m y p' m' y' k w 0 0 v

/-- The identity of the double delooping of `ℤ/4` with zero pentagonator and middle 2-unitor,
as a monoidal homomorphism with zero cells. -/
def zeroHom : MonoidalHomomorphism (monoidal 0 0) (monoidal 0 0) where
  toPseudofunctor := scale 1
  χ := scaleComparison 1
  ι := Bicategory.Equivalence.id pt
  ω _ _ _ := isoOf 0
  γ _ := isoOf 0
  δ _ := isoOf 0
  ω_naturality {A B C A' B' C'} f g h := by
    cases A; cases B; cases C; cases A'; cases B'; cases C'; cases f; cases g; cases h
    decide +kernel
  γ_naturality {A A'} f := by
    cases A; cases A'; cases f
    decide +kernel
  δ_naturality {A A'} f := by
    cases A; cases A'; cases f
    decide +kernel
  hta1 A B C D := by
    cases A; cases B; cases C; cases D
    decide +kernel
  hta2 A B := by
    cases A; cases B
    decide +kernel

/-- On the identity with zero cells, from the hexagonators `R = S = y` to `R = S = y′`, the
braiding cell of every braided monoidal homomorphism is `y - y′`, read from `b′, χ` to
`χ, H b`. -/
theorem val_u_zeroHom (y y' : ZMod 4)
    (H : BraidedMonoidalHomomorphism (MB := monoidal 0 0) (MB' := monoidal 0 0)
      (symmetric 0 0 0 0 y).toBraidedMonoidalBicategory
      (symmetric 0 0 0 0 y').toBraidedMonoidalBicategory)
    (h : H.toMonoidalHomomorphism = zeroHom) : val (H.u pt pt).hom = y - y' := by
  obtain ⟨H, u, un, b1, b2⟩ := H
  subst h
  obtain ⟨v, rfl⟩ : ∃ v : ZMod 4, u = fun _ _ => isoOf v :=
    ⟨val (u pt pt).hom, funext fun A => funext fun B => by cases A; cases B; exact Iso.ext rfl⟩
  have e := (component_bha2_iff 0 0 y 0 0 y' 1 0 v).1 b2
  show v = y - y'
  simpa using e

/-- (SHA1), read from the components alone: twice `u` is the difference of the full twists of
the two bicategories. -/
theorem component_sha1_iff (p m y p' m' y' k v : ZMod 4) :
    TensorComparison.SyllepsisCompatible
      (Sy := (symmetric p p m p y).toSyllepticMonoidalBicategory)
      (Sy' := (symmetric p' p' m' p' y').toSyllepticMonoidalBicategory)
      (scaleComparison k).hom (fun _ _ => isoOf v) ↔ 2 * v = 2 * (k * (p + y) + p' + y') := by
  have key : (2 * (p' + y') = 2 * v + 2 * (k * (p + y))) ↔
      2 * v = 2 * (k * (p + y) + p' + y') := by
    revert p y p' y' k v
    decide
  refine ⟨fun h => ?_, fun h => (syllepticData p m y p' m' y' k 0 0 0 v h).sha1⟩
  exact key.1 ((sha1Left_val p m y p' m' y' k 0 0 0 v).symm.trans
    ((congrArg val (h pt pt)).trans (sha1Right_val p m y p' m' y' k 0 0 0 v)))

/-- (SHA1) in the double delooping: the braiding constraint `u = v` of a sylleptic monoidal
homomorphism on multiplication by `k` satisfies `2v = 2(k(π + S) + π′ + S′)`: twice `u` is
the difference of the full twists of the two bicategories. -/
theorem two_mul_u_of_syllepticHomomorphism (p m y p' m' y' k w g d v : ZMod 4)
    (H : (syllepticDeloop p m y).Homomorphism (syllepticDeloop p' m' y'))
    (hH : H.toBraidedMonoidalHomomorphismData = braidedData p m y p' m' y' k w g d v) :
    2 * v = 2 * (k * (p + y) + p' + y') := by
  have hs : TensorComparison.SyllepsisCompatible (Sy := syllepticDeloop p m y)
      (Sy' := syllepticDeloop p' m' y') H.toBraidedMonoidalHomomorphismData.χ.hom
      H.toBraidedMonoidalHomomorphismData.u := H.sha1
  rw [hH] at hs
  have e := (sha1Left_val p m y p' m' y' k w g d v).symm.trans
    ((congrArg val (hs pt pt)).trans (sha1Right_val p m y p' m' y' k w g d v))
  have key : ∀ a p' y' v : ZMod 4, 2 * (p' + y') = 2 * v + 2 * a → 2 * v = 2 * (a + p' + y') := by
    decide
  exact key _ p' y' v e

/-- Between double deloopings of `ℤ/4` multiplication by `k` with the cells `ω = w`, `γ = g`,
`δ = d`, `u = v` is a sylleptic monoidal homomorphism exactly when `w` carries the pentagonator
`p` to `p'`, `g + d` carries `m` to `m'`, and `v` carries the hexagonator `y` to `y'`. -/
theorem exists_syllepticHomomorphism_iff :
    ∀ (p m y p' m' y' k w g d v : ZMod 4),
      (∃ H : (syllepticDeloop p m y).Homomorphism (syllepticDeloop p' m' y'),
          H.toBraidedMonoidalHomomorphismData = braidedData p m y p' m' y' k w g d v) ↔
        w = k * p - p' ∧ g + d = w - k * m + m' ∧ v = k * y - y' + w := by
  intro p m y p' m' y' k w g d v
  constructor
  · rintro ⟨H, hH⟩
    have h1 : H.toBraidedMonoidalHomomorphismData.toMonoidalHomomorphismData.HTA1 (monoidal p m)
        (monoidal p' m') := H.hta1
    have h2 : H.toBraidedMonoidalHomomorphismData.toMonoidalHomomorphismData.HTA2 (monoidal p m)
        (monoidal p' m') := H.hta2
    have h4 : H.toBraidedMonoidalHomomorphismData.BHA2 := H.bha2
    rw [hH] at h1 h2 h4
    exact ⟨(hta1_iff p m p' m' k w g d).1 h1, (hta2_iff p m p' m' k w g d).1 h2,
      (bha2_iff p m y p' m' y' k w g d v).1 h4⟩
  · rintro ⟨hw, hgd, hv⟩
    refine ⟨.ofData (syllepticData p m y p' m' y' k w g d v (by
        subst hw hv
        clear hgd g d m m'
        revert p y p' y' k
        decide))
      ((hta1_iff p m p' m' k w g d).2 hw) ((hta2_iff p m p' m' k w g d).2 hgd)
      ((bha1_iff p m y p' m' y' k w g d v).2 (by subst hw hv; ring))
      ((bha2_iff p m y p' m' y' k w g d v).2 hv), rfl⟩

end Deloop

section Product

open ProductModel

/-- The braided monoidal bicategory of the model. -/
abbrev modelBraided : BraidedMonoidalBicategory prodSym.monoidal.toTensorAssociator
    prodSym.monoidal.pentagonator prodSym.monoidal.associahedron prodSym.monoidal.tensorUnit
    prodSym.monoidal.twoUnitors :=
  pSm.toBraidedMonoidalBicategory

set_option maxHeartbeats 1600000 in
/-- (BHA1) on the identity of the model with trivial associativity cells: the braiding cells
are multiplicative in the second variable. -/
theorem braidingCell_mul_right
    (H : BraidedMonoidalHomomorphism (MB := prodSym.monoidal) (MB' := prodSym.monoidal)
      modelBraided modelBraided)
    (h : H.toMonoidalHomomorphism = oneHom) (A B C : PModel) :
    val (H.u A ⟨B.n + C.n⟩).hom = val (H.u A B).hom * val (H.u A C).hom := by
  obtain ⟨H, u, un, b1, b2⟩ := H
  subst h
  have e := congrArg val (b1 A B C)
  dsimp only [TensorComparison.bha1a, TensorComparison.bha1b] at e
  show val (u A (pS.tensorObj B C)).hom = val (u A B).hom * val (u A C).hom
  rcases eq_signIso (u A (pS.tensorObj B C)) with h₁ | h₁ <;>
    rcases eq_signIso (u A B) with h₂ | h₂ <;>
    rcases eq_signIso (u A C) with h₃ | h₃ <;>
    (rw [h₁, h₂, h₃] at e ⊢; exact e)

set_option maxHeartbeats 1600000 in
/-- (BHA2) on the identity of the model with trivial associativity cells: the braiding cells
are multiplicative in the first variable. -/
theorem braidingCell_mul_left
    (H : BraidedMonoidalHomomorphism (MB := prodSym.monoidal) (MB' := prodSym.monoidal)
      modelBraided modelBraided)
    (h : H.toMonoidalHomomorphism = oneHom) (A B C : PModel) :
    val (H.u ⟨A.n + B.n⟩ C).hom = val (H.u A C).hom * val (H.u B C).hom := by
  obtain ⟨H, u, un, b1, b2⟩ := H
  subst h
  have e := congrArg val (b2 A B C)
  dsimp only [TensorComparison.bha2a, TensorComparison.bha2b] at e
  show val (u (pS.tensorObj A B) C).hom = val (u A C).hom * val (u B C).hom
  rcases eq_signIso (u (pS.tensorObj A B) C) with h₁ | h₁ <;>
    rcases eq_signIso (u A C) with h₂ | h₂ <;>
    rcases eq_signIso (u B C) with h₃ | h₃ <;>
    (rw [h₁, h₂, h₃] at e ⊢; exact e)

/-- The sign: `-1` at two odd integers, and `1` elsewhere. -/
def bothOdd (A B : PModel) :
    TensorComparison.BraidingCell oneHom.χ.hom modelBraided modelBraided A B :=
  if A.n % 2 = 1 ∧ B.n % 2 = 1 then signIso rfl (-1) rfl else signIso rfl 1 rfl

/-- The sign is a modification. -/
theorem bothOdd_natural :
    TensorComparison.BraidingCellNatural oneHom.χ.hom bothOdd := by
  intro A B A' B' f g
  obtain ⟨a⟩ := A; obtain ⟨b⟩ := B; obtain ⟨a'⟩ := A'; obtain ⟨b'⟩ := B'
  obtain rfl : a = a' := PCell₁.eq f
  obtain rfl : b = b' := PCell₁.eq g
  apply hom₂_ext
  by_cases h : a % 2 = 1 ∧ b % 2 = 1
  · simp only [bothOdd, if_pos h]; rfl
  · simp only [bothOdd, if_neg h]; rfl

set_option maxHeartbeats 1600000 in
/-- The sign satisfies (BHA1): it is linear in the second variable. -/
theorem bothOdd_bha1 (A B C : PModel) :
    (TensorComparison.bha1a oneHom.χ.hom oneHom.ω bothOdd A B C).hom =
      (TensorComparison.bha1b oneHom.χ.hom oneHom.ω bothOdd A B C).hom := by
  apply hom₂_ext
  have key : ((pS.tensorObj B C).n % 2 = 1 ↔ (B.n % 2 = 1 ↔ ¬ C.n % 2 = 1)) := by
    show (B.n + C.n) % 2 = 1 ↔ _
    omega
  dsimp only [TensorComparison.bha1a, TensorComparison.bha1b]
  by_cases hA : A.n % 2 = 1 <;> by_cases hB : B.n % 2 = 1 <;> by_cases hC : C.n % 2 = 1 <;>
    simp only [bothOdd, key, hA, hB, hC, not_true_eq_false, not_false_eq_true, iff_false,
      iff_true, false_iff, true_iff, and_self, and_true, and_false, false_and, if_true, if_false] <;>
    rfl

set_option maxHeartbeats 1600000 in
/-- The sign satisfies (BHA2): it is linear in the first variable. -/
theorem bothOdd_bha2 (A B C : PModel) :
    (TensorComparison.bha2a oneHom.χ.hom oneHom.ω bothOdd A B C).hom =
      (TensorComparison.bha2b oneHom.χ.hom oneHom.ω bothOdd A B C).hom := by
  apply hom₂_ext
  have key : ((pS.tensorObj A B).n % 2 = 1 ↔ (A.n % 2 = 1 ↔ ¬ B.n % 2 = 1)) := by
    show (A.n + B.n) % 2 = 1 ↔ _
    omega
  dsimp only [TensorComparison.bha2a, TensorComparison.bha2b]
  by_cases hA : A.n % 2 = 1 <;> by_cases hB : B.n % 2 = 1 <;> by_cases hC : C.n % 2 = 1 <;>
    simp only [bothOdd, key, hA, hB, hC, not_true_eq_false, not_false_eq_true, iff_false,
      iff_true, false_iff, true_iff, and_self, and_true, and_false, false_and, if_true, if_false] <;>
    rfl

/-- The identity of the model carries a braiding cell other than the trivial one: the sign
`-1` at two odd integers, which is linear in either variable. -/
theorem exists_braidedHomomorphism_sign :
    ∃ H : BraidedMonoidalHomomorphism (MB := prodSym.monoidal) (MB' := prodSym.monoidal)
        modelBraided modelBraided,
      H.toMonoidalHomomorphism = oneHom ∧ val (H.u ⟨1⟩ ⟨1⟩).hom = -1 :=
  ⟨{ toMonoidalHomomorphism := oneHom
     u := bothOdd
     u_naturality := bothOdd_natural
     bha1 := bothOdd_bha1
     bha2 := bothOdd_bha2 }, rfl, rfl⟩

end Product

section Disc

open DiscDeloop

variable {G : Type} {A : Type} [AddCommMonoid G] [AddCommGroup A]

/-- The identity comparison of `DiscDeloop G A` has naturality cells `0`. -/
@[simp] private theorem idComparison_discDeloop_val {X X' : DiscDeloop G A × DiscDeloop G A} (f : X ⟶ X') :
    val A ((idComparison G A).hom.naturality f).hom = 0 := rfl

/-- (BHA1) on the identity of `DiscDeloop G A`, read from the components alone: with cells
`ω = w` and `u = v` it ties the failure of `v` to be additive in the second variable to `w`. -/
theorem component_bha1_discDeloop_iff (w : G → G → G → A) (v : G → G → A) :
    (∀ a b c : DiscDeloop G A,
      (TensorComparison.bha1a (Br := braided G A) (Br' := braided G A) (idComparison G A).hom
          (fun a b c => DiscDeloop.isoOf (w a.pt b.pt c.pt))
          (fun a b => DiscDeloop.isoOf (v a.pt b.pt)) a b c).hom =
        (TensorComparison.bha1b (Br := braided G A) (Br' := braided G A) (idComparison G A).hom
          (fun a b c => DiscDeloop.isoOf (w a.pt b.pt c.pt))
          (fun a b => DiscDeloop.isoOf (v a.pt b.pt)) a b c).hom) ↔
      ∀ a b c, v a (b + c) + w b a c = v a b + v a c + (w a b c + w b c a) := by
  have key : ∀ a b c : DiscDeloop G A,
      val A (TensorComparison.bha1a (Br := braided G A) (Br' := braided G A) (idComparison G A).hom
          (fun a b c => DiscDeloop.isoOf (w a.pt b.pt c.pt))
          (fun a b => DiscDeloop.isoOf (v a.pt b.pt)) a b c).hom =
        w a.pt b.pt c.pt - v a.pt (b.pt + c.pt) + w b.pt c.pt a.pt ∧
      val A (TensorComparison.bha1b (Br := braided G A) (Br' := braided G A) (idComparison G A).hom
          (fun a b c => DiscDeloop.isoOf (w a.pt b.pt c.pt))
          (fun a b => DiscDeloop.isoOf (v a.pt b.pt)) a b c).hom =
        -v a.pt b.pt + w b.pt a.pt c.pt - v a.pt c.pt := by
    intro a b c
    constructor
    · simp [TensorComparison.bha1a, braided, whiskerLeftIso, whiskerRightIso]
      set_option backward.isDefEq.respectTransparency false in
        simp [Pseudofunctor.mapComp₃, add_assoc, sub_eq_add_neg]
    · simp [TensorComparison.bha1b, tensorComparisonNat, braided, whiskerLeftIso, whiskerRightIso]
      set_option backward.isDefEq.respectTransparency false in
        simp [add_assoc, sub_eq_add_neg]
  constructor
  · intro h a b c
    have e := congrArg (val A) (h ⟨a⟩ ⟨b⟩ ⟨c⟩)
    rw [(key ⟨a⟩ ⟨b⟩ ⟨c⟩).1, (key ⟨a⟩ ⟨b⟩ ⟨c⟩).2] at e
    linear_combination (norm := abel) -e
  · intro h a b c
    apply DiscDeloop.val_injective
    rw [(key a b c).1, (key a b c).2]
    linear_combination (norm := abel) -(h a.pt b.pt c.pt)

/-- (BHA2) on the identity of `DiscDeloop G A`, read from the components alone: with cells
`ω = w` and `u = v` it ties the failure of `v` to be additive in the first variable to the mates
of `w`. -/
theorem component_bha2_discDeloop_iff (w : G → G → G → A) (v : G → G → A) :
    (∀ a b c : DiscDeloop G A,
      (TensorComparison.bha2a (Br := braided G A) (Br' := braided G A) (idComparison G A).hom
          (fun a b c => DiscDeloop.isoOf (w a.pt b.pt c.pt))
          (fun a b => DiscDeloop.isoOf (v a.pt b.pt)) a b c).hom =
        (TensorComparison.bha2b (Br := braided G A) (Br' := braided G A) (idComparison G A).hom
          (fun a b c => DiscDeloop.isoOf (w a.pt b.pt c.pt))
          (fun a b => DiscDeloop.isoOf (v a.pt b.pt)) a b c).hom) ↔
      ∀ a b c, v (a + b) c + (w a b c + w c a b) = v a c + v b c + w a c b := by
  have key : ∀ a b c : DiscDeloop G A,
      val A (TensorComparison.bha2a (Br := braided G A) (Br' := braided G A) (idComparison G A).hom
          (fun a b c => DiscDeloop.isoOf (w a.pt b.pt c.pt))
          (fun a b => DiscDeloop.isoOf (v a.pt b.pt)) a b c).hom =
        -w a.pt b.pt c.pt - v (a.pt + b.pt) c.pt - w c.pt a.pt b.pt ∧
      val A (TensorComparison.bha2b (Br := braided G A) (Br' := braided G A) (idComparison G A).hom
          (fun a b c => DiscDeloop.isoOf (w a.pt b.pt c.pt))
          (fun a b => DiscDeloop.isoOf (v a.pt b.pt)) a b c).hom =
        -v b.pt c.pt - w a.pt c.pt b.pt - v a.pt c.pt := by
    intro a b c
    constructor
    · simp [TensorComparison.bha2a, TensorComparison.ωStar, braided, whiskerLeftIso,
        whiskerRightIso]
      set_option backward.isDefEq.respectTransparency false in
        simp [Pseudofunctor.mapComp₃, add_assoc, sub_eq_add_neg]
    · simp [TensorComparison.bha2b, TensorComparison.ωStar, tensorComparisonNat, braided,
        whiskerLeftIso, whiskerRightIso]
      set_option backward.isDefEq.respectTransparency false in
        simp [add_assoc, sub_eq_add_neg]
  constructor
  · intro h a b c
    have e := congrArg (val A) (h ⟨a⟩ ⟨b⟩ ⟨c⟩)
    rw [(key ⟨a⟩ ⟨b⟩ ⟨c⟩).1, (key ⟨a⟩ ⟨b⟩ ⟨c⟩).2] at e
    linear_combination (norm := abel) -e
  · intro h a b c
    apply DiscDeloop.val_injective
    rw [(key a b c).1, (key a b c).2]
    linear_combination (norm := abel) -(h a.pt b.pt c.pt)

/-- The identity of `DiscDeloop ℤ ℤ` whose associativity cell at `(a, b, c)` is the cocycle
`2abc`. -/
def cocycleHom : MonoidalHomomorphism (strictMonoidal ℤ ℤ) (strictMonoidal ℤ ℤ) where
  toPseudofunctor := Pseudofunctor.id _
  χ := idComparison ℤ ℤ
  ι := Bicategory.Equivalence.id (⟨0⟩ : DiscDeloop ℤ ℤ)
  ω a b c := isoOf (2 * (a.pt * b.pt * c.pt))
  ω_naturality {a b c a' b' c'} f g h := by
    obtain rfl : a = a' := f.eq; obtain rfl : b = b' := g.eq; obtain rfl : c = c' := h.eq
    apply val_injective
    change 2 * (a.pt * b.pt * c.pt) + 0 = 0 + 2 * (a.pt * b.pt * c.pt)
    simp
  γ _ := isoOf 0
  γ_naturality _ := val_injective rfl
  δ _ := isoOf 0
  δ_naturality _ := val_injective rfl
  hta1 a b c d := val_injective (by
    set_option backward.isDefEq.respectTransparency false in
      simp [TensorComparison.hta1Left, TensorComparison.hta1Right, TensorComparison.ωFig,
        TensorComparison.χNat, tensorComparisonNat, strictMonoidal, bicategoricalComp,
        TensorAssociator.tensorIso33, Pseudofunctor.mapComp₃, whiskerLeftIso]
    ring)
  hta2 a b := val_injective (by
    set_option backward.isDefEq.respectTransparency false in
      simp [TensorComparison.hta2Left, TensorComparison.hta2Right, TensorComparison.ωFig,
        TensorComparison.γFig, TensorComparison.δFig, 
        TensorComparison.χNat, tensorComparisonNat, strictMonoidal, bicategoricalComp,
        TensorAssociator.tensorIso13, Pseudofunctor.mapComp₃, whiskerLeftIso, whiskerRightIso]
    have h₁ : ∀ x, val ℤ ((tensorUnit ℤ ℤ).rCounitIso x).hom = 0 := fun _ => rfl
    have h₂ : ∀ x, val ℤ ((tensorUnit ℤ ℤ).rUnitIso x).hom = 0 := fun _ => rfl
    simp [h₁, h₂]
    rfl)

/-- (BHA2) with the cocycle as associativity cell: in the first variable the braiding cell fails
to be additive by `-2abc`. -/
theorem val_u_add_left
    (H : BraidedMonoidalHomomorphism (MB := strictMonoidal ℤ ℤ) (MB' := strictMonoidal ℤ ℤ)
      (braided ℤ ℤ) (braided ℤ ℤ))
    (h : H.toMonoidalHomomorphism = cocycleHom) (a b c : DiscDeloop ℤ ℤ) :
    val ℤ (H.u ⟨a.pt + b.pt⟩ c).hom + 2 * (a.pt * b.pt * c.pt) =
      val ℤ (H.u a c).hom + val ℤ (H.u b c).hom := by
  obtain ⟨H, u, un, b1, b2⟩ := H
  subst h
  obtain ⟨v, rfl⟩ : ∃ v : ℤ → ℤ → ℤ, u = fun a b => isoOf (v a.pt b.pt) :=
    ⟨fun a b => val ℤ (u ⟨a⟩ ⟨b⟩).hom, funext fun a => funext fun b => Iso.ext rfl⟩
  have e := (component_bha2_discDeloop_iff (fun a b c : ℤ => 2 * (a * b * c)) v).1 b2 a.pt b.pt c.pt
  show v (a.pt + b.pt) c.pt + 2 * (a.pt * b.pt * c.pt) = v a.pt c.pt + v b.pt c.pt
  linarith

/-- A braided monoidal homomorphism can have associativity cells other than zero: the cocycle
`2abc` goes with the braiding cell `ab(b - a)`. -/
theorem exists_braidedHomomorphism_cocycle :
    ∃ H : BraidedMonoidalHomomorphism (MB := strictMonoidal ℤ ℤ) (MB' := strictMonoidal ℤ ℤ)
      (braided ℤ ℤ) (braided ℤ ℤ), H.toMonoidalHomomorphism = cocycleHom :=
  ⟨{ toMonoidalHomomorphism := cocycleHom
     u := fun a b => isoOf (a.pt * b.pt * (b.pt - a.pt))
     u_naturality := fun {a b a' b'} f g => by
       obtain rfl : a = a' := f.eq
       obtain rfl : b = b' := g.eq
       apply val_injective
       change a.pt * b.pt * (b.pt - a.pt) + 0 = 0 + a.pt * b.pt * (b.pt - a.pt)
       simp
     bha1 := (component_bha1_discDeloop_iff (fun a b c : ℤ => 2 * (a * b * c))
       (fun a b => a * b * (b - a))).2 fun _ _ _ => by ring
     bha2 := (component_bha2_discDeloop_iff (fun a b c : ℤ => 2 * (a * b * c))
       (fun a b => a * b * (b - a))).2 fun _ _ _ => by ring }, rfl⟩

end Disc

section Connected

open ConnectedIntegerModel

/-- The identity of the connected model of integers, with zero cells. -/
def connectedHom : MonoidalHomomorphism kM kM where
  toPseudofunctor := Pseudofunctor.id KObj
  χ := kχ
  ι := Bicategory.Equivalence.id (⟨0⟩ : KObj)
  ω _ _ _ := iso₀ rfl
  ω_naturality _ _ _ := hom₂_ext rfl
  γ _ := iso₀ rfl
  γ_naturality _ := hom₂_ext rfl
  δ _ := iso₀ rfl
  δ_naturality _ := hom₂_ext rfl
  hta1 _ _ _ _ := hom₂_ext rfl
  hta2 _ _ := hom₂_ext rfl

/-- The braided monoidal bicategory of the connected model of integers. -/
abbrev connectedBraided : BraidedMonoidalBicategory kM.toTensorAssociator kM.pentagonator
    kM.associahedron kM.tensorUnit kM.twoUnitors :=
  kSm.toBraidedMonoidalBicategory

/-- The values of the cells of `connectedHom` and of the braided structure: all `0`, and the
tensor of 2-cells adds values. -/
theorem val_cells_connectedHom :
    (∀ {a b c d : KObj} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d), val (α_ f g h).hom = 0) ∧
    (∀ {a b c : KObj} (f : a ⟶ b) (g : b ⟶ c), val (connectedHom.mapComp f g).hom = 0) ∧
    (∀ {a b : KObj} {f g : a ⟶ b} (η : f ⟶ g), val (connectedHom.map₂ η) = val η) ∧
    (∀ A B C, val (connectedHom.ω A B C).hom = 0) ∧
    (∀ A B C, val (connectedBraided.hexagonators.hexR A B C).inv = 0) ∧
    (∀ {A B A' B' : KObj} (f : A ⟶ A') (g : B ⟶ B'),
      val (connectedBraided.braiding.bNat f g).hom = 0) ∧
    (∀ A B C, val (connectedBraided.hexagonators.hexR A B C).hom = 0) ∧
    (∀ {X Y : KObj × KObj} (f : X ⟶ Y), val (connectedHom.χ.hom.naturality f).hom = 0) ∧
    (∀ A, val (connectedHom.mapId A).hom = 0) ∧
    (∀ {a b c d : KObj} {f f' : a ⟶ b} {g g' : c ⟶ d} (σ : f ≅ f') (τ : g ≅ g'),
      val (kM.tensorHomIso σ τ).hom = val σ.hom + val τ.hom) ∧
    (∀ {a b a' b' c d c' d' : KObj} {u : a ⟶ a'} {u' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
      {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'} (σ : u ≫ x' ≅ x ≫ u')
      (τ : v ≫ y' ≅ y ≫ v'),
      val (kM.tensorNat σ τ).hom = 0 + ((val σ.hom + val τ.hom) + 0)) :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- On the connected model a braiding cell, being natural along the 1-cells between any two
objects, is constant, so (BHA1) makes it `0`. -/
theorem val_u_connectedHom
    (H : BraidedMonoidalHomomorphism (MB := kM) (MB' := kM) connectedBraided connectedBraided)
    (h : H.toMonoidalHomomorphism = connectedHom) (A B : KObj) : val (H.u A B).hom = 0 := by
  obtain ⟨H, u, un, b1, b2⟩ := H
  subst h
  have const : ∀ A' B' : KObj, val (u A' B').hom = val (u A B).hom := fun A' B' => by
    have e := congrArg val (un (oneCell A A' 0) (oneCell B B' 0))
    change val (u A' B').hom + 0 = 0 + val (u A B).hom at e
    simpa using e
  obtain ⟨v, hv⟩ : ∃ v, ∀ A B, val (u A B).hom = v := ⟨val (u A B).hom, const⟩
  have e := congrArg val (b1 A B B)
  set_option backward.isDefEq.respectTransparency false in
    simp [TensorComparison.bha1a, TensorComparison.bha1b, tensorComparisonNat, val_inv, hv,
      whiskerLeftIso, whiskerRightIso, Pseudofunctor.mapComp₃, val_cells_connectedHom] at e
  exact (hv A B).trans e

end Connected

section Category

open MonoidalCategory LocallyDiscrete

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- The braiding of `LocallyDiscrete C` for a braided monoidal category `C`: the braiding of
`C`. -/
def categoryBraiding : Braiding (monoidalBicategory C).toTensorAssociator :=
  equivOfNatIso (fun X => β_ X.1.as X.2.as) (fun f => by
    exact BraidedCategory.braiding_naturality f.1.as f.2.as)

/-- The hexagonators of `LocallyDiscrete C`: the two hexagon identities of `C`. -/
def categoryHexagonators : Hexagonators (categoryBraiding C) where
  hexR A B D := isoOfEq (by
    show (α_ A.as B.as D.as).hom ≫ (β_ A.as (B.as ⊗ D.as)).hom ≫ (α_ B.as D.as A.as).hom =
      ((β_ A.as B.as).hom ⊗ₘ 𝟙 D.as) ≫ (α_ B.as A.as D.as).hom ≫ (𝟙 B.as ⊗ₘ (β_ A.as D.as).hom)
    rw [tensorHom_id, id_tensorHom, BraidedCategory.hexagon_forward])
  hexR_naturality := by intros; exact Subsingleton.elim _ _
  hexS A B D := isoOfEq (by
    show (α_ A.as B.as D.as).inv ≫ (β_ (A.as ⊗ B.as) D.as).hom ≫ (α_ D.as A.as B.as).inv =
      (𝟙 A.as ⊗ₘ (β_ B.as D.as).hom) ≫ (α_ A.as D.as B.as).inv ≫ ((β_ A.as D.as).hom ⊗ₘ 𝟙 B.as)
    rw [tensorHom_id, id_tensorHom, BraidedCategory.hexagon_reverse])
  hexS_naturality := by intros; exact Subsingleton.elim _ _

/-- The braided monoidal bicategory of a braided monoidal category `C`, symmetric or not: the
objects and morphisms of `C` with only identity 2-cells, and the tensor product, unit,
associator, unitors and braiding of `C`. -/
def ofCategory : BraidedMonoidalBicategory (monoidalBicategory C).toTensorAssociator
    (monoidalBicategory C).pentagonator (monoidalBicategory C).associahedron
    (monoidalBicategory C).tensorUnit (monoidalBicategory C).twoUnitors where
  braiding := categoryBraiding C
  hexagonators := categoryHexagonators C
  shuffleOneThree _ _ _ _ := Subsingleton.elim _ _
  shuffleThreeOne _ _ _ _ := Subsingleton.elim _ _
  shuffleTwoTwo _ _ _ _ := Subsingleton.elim _ _
  breenPolytope _ _ _ := Subsingleton.elim _ _

variable {C} {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

open Functor.LaxMonoidal Functor.Monoidal

/-- A braided monoidal functor between braided monoidal categories, symmetric or not, is a braided
monoidal homomorphism of their bicategories. -/
def ofBraidedFunctor (F : C ⥤ D) [F.Braided] :
    BraidedMonoidalHomomorphism (ofCategory C) (ofCategory D) where
  __ := monoidalHomomorphismData F
  hta1 := LocallyDiscrete.hta1 F
  hta2 := LocallyDiscrete.hta2 F
  u A B := isoOfEq (by
    show (β_ (F.obj A.as) (F.obj B.as)).hom ≫ μ F B.as A.as =
      μ F A.as B.as ≫ F.map (β_ A.as B.as).hom
    rw [Functor.LaxBraided.braided])
  u_naturality _ _ := Subsingleton.elim _ _
  bha1 _ _ _ := Subsingleton.elim _ _
  bha2 _ _ _ := Subsingleton.elim _ _

/-- Conversely a monoidal functor carries a braided monoidal homomorphism only if it respects the
braidings. -/
theorem braided_of_homomorphism (F : C ⥤ D) [F.Monoidal]
    (H : BraidedMonoidalHomomorphism (ofCategory C) (ofCategory D))
    (h : H.toMonoidalHomomorphism =
      { __ := monoidalHomomorphismData F
        hta1 := LocallyDiscrete.hta1 F
        hta2 := LocallyDiscrete.hta2 F }) (X Y : C) :
    (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X = μ F X Y ≫ F.map (β_ X Y).hom := by
  obtain ⟨H, u, un, b1, b2⟩ := H
  subst h
  exact congrArg Discrete.as (LocallyDiscrete.eq_of_hom (u ⟨X⟩ ⟨Y⟩).hom)

end Category

section Thin

variable {P Q : Type u} [AddCommMonoid P] [PartialOrder P] [IsOrderedAddMonoid P]
  [AddCommMonoid Q] [PartialOrder Q] [IsOrderedAddMonoid Q]

variable (P) in
/-- The sylleptic monoidal bicategory of an ordered commutative monoid `P`: objects the
elements of `P`, a 1-cell `a ⟶ b` exactly when `a ≤ b`, only identity 2-cells, and addition as
tensor product. -/
abbrev thin : SyllepticMonoidalBicategory (ThinModel.monoidal P).toTensorAssociator
    (ThinModel.monoidal P).pentagonator (ThinModel.monoidal P).associahedron
    (ThinModel.monoidal P).tensorUnit (ThinModel.monoidal P).twoUnitors :=
  (ThinModel.symmetric P).toSyllepticMonoidalBicategory

/-- A monotone additive map `f : P → Q` is a sylleptic monoidal homomorphism
`thin P → thin Q`. -/
def thinHom (f : P →+o Q) : (thin P).Homomorphism (thin Q) where
  __ := ThinModel.syllepticData f
  hta1 := ThinModel.hta1 f
  hta2 := ThinModel.hta2 f
  bha1 := ThinModel.bha1 f
  bha2 := ThinModel.bha2 f

/-- `thinHom f` is `f` on objects. -/
theorem thinHom_obj (f : P →+o Q) (a : P) : ((thinHom f).obj ⟨a⟩).as = f a :=
  rfl

end Thin

section Ordered

open DiscDeloop

variable (P : Type) [AddCommMonoid P] [PartialOrder P] [IsOrderedAddMonoid P]

/-- The homomorphism of bicategories from an ordered commutative monoid `P` to the double
delooping of `ℤ` (one object, one 1-cell, 2-cells the integers under addition) that sends
everything to an identity. -/
def trivialFunctor : LocallyDiscrete P ⥤ᵖ DiscDeloop PUnit.{1} ℤ where
  obj _ := ⟨PUnit.unit⟩
  map _ := 𝟙 _
  map₂ _ := 𝟙 _
  mapId _ := isoOf 0
  mapComp _ _ := isoOf 0

/-- `trivialFunctor P` compares the two tensor products by identities. -/
def trivialComparison :
    Bicategory.Equivalence (((trivialFunctor P).prod (trivialFunctor P)).comp (tensor PUnit.{1} ℤ))
      ((ThinModel.tensor P).comp (trivialFunctor P)) :=
  equivOfEq _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

/-- The monoidal homomorphism on `trivialFunctor P` with zero cells. -/
def trivialHom : MonoidalHomomorphism (ThinModel.monoidal P) (strictMonoidal PUnit.{1} ℤ) where
  toPseudofunctor := trivialFunctor P
  χ := trivialComparison P
  ι := Bicategory.Equivalence.id _
  ω _ _ _ := isoOf 0
  ω_naturality _ _ _ := val_injective rfl
  γ _ := isoOf 0
  γ_naturality _ := val_injective rfl
  δ _ := isoOf 0
  δ_naturality _ := val_injective rfl
  hta1 _ _ _ _ := val_injective rfl
  hta2 _ _ := val_injective rfl

variable {P}

/-- The cells of `trivialHom P` are zero. -/
theorem val_cells_trivialHom :
    (∀ {a b : LocallyDiscrete P} {f g : a ⟶ b} (η : f ⟶ g), val ℤ ((trivialHom P).map₂ η) = 0) ∧
    (∀ {a b c : LocallyDiscrete P} (f : a ⟶ b) (g : b ⟶ c),
      val ℤ ((trivialHom P).mapComp f g).hom = 0) ∧
    (∀ a, val ℤ ((trivialHom P).mapId a).hom = 0) ∧
    (∀ {X Y : LocallyDiscrete P × LocallyDiscrete P} (f : X ⟶ Y),
      val ℤ ((trivialHom P).χ.hom.naturality f).hom = 0) ∧
    ∀ a b c, val ℤ ((trivialHom P).ω a b c).hom = 0 :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- On the trivial homomorphism from an ordered commutative monoid `P` to the double delooping of
`ℤ` the braiding cells are the pairings `v : P × P → ℤ`, additive in either variable, that are
constant along the inequalities of `P` in either variable. -/
theorem exists_braidedHomomorphism_trivial_iff (v : P → P → ℤ) :
    (∃ H : BraidedMonoidalHomomorphism (MB := ThinModel.monoidal P)
        (MB' := strictMonoidal PUnit.{1} ℤ)
        (ThinModel.symmetric P).toBraidedMonoidalBicategory (braided PUnit.{1} ℤ),
      H.toMonoidalHomomorphism = trivialHom P ∧ ∀ a b : P, val ℤ (H.u ⟨a⟩ ⟨b⟩).hom = v a b) ↔
      (∀ a b c, v a (b + c) = v a b + v a c) ∧ (∀ a b c, v (a + b) c = v a c + v b c) ∧
        ∀ a a' b b', a ≤ a' → b ≤ b' → v a b = v a' b' := by
  have nat : TensorComparison.BraidingCellNatural
      (Br := (ThinModel.symmetric P).toBraidedMonoidalBicategory) (Br' := braided PUnit.{1} ℤ)
      (trivialHom P).χ.hom (fun a b => isoOf (v a.as b.as)) ↔
        ∀ a a' b b', a ≤ a' → b ≤ b' → v a b = v a' b' := by
    constructor
    · intro h a a' b b' ha hb
      have e := congrArg (val ℤ) (h (A := ⟨a⟩) (A' := ⟨a'⟩) (B := ⟨b⟩) (B' := ⟨b'⟩)
        (ThinModel.ofLE ha) (ThinModel.ofLE hb))
      change v a' b' + 0 = 0 + v a b at e
      simpa using e.symm
    · intro h a b a' b' f g
      apply val_injective
      change v a'.as b'.as + 0 = 0 + v a.as b.as
      simpa using (h _ _ _ _ (ThinModel.le_of_hom f) (ThinModel.le_of_hom g)).symm
  have b1 : ∀ a b c : LocallyDiscrete P,
      val ℤ (TensorComparison.bha1a (Br := (ThinModel.symmetric P).toBraidedMonoidalBicategory)
        (Br' := braided PUnit.{1} ℤ) (trivialHom P).χ.hom (trivialHom P).ω
        (fun a b => isoOf (v a.as b.as)) a b c).hom = -v a.as (b.as + c.as) ∧
      val ℤ (TensorComparison.bha1b (Br := (ThinModel.symmetric P).toBraidedMonoidalBicategory)
        (Br' := braided PUnit.{1} ℤ) (trivialHom P).χ.hom (trivialHom P).ω
        (fun a b => isoOf (v a.as b.as)) a b c).hom = -v a.as b.as + -v a.as c.as := by
    intro a b c
    constructor
    · set_option backward.isDefEq.respectTransparency false in
        simp [TensorComparison.bha1a, braided, whiskerLeftIso, whiskerRightIso,
          Pseudofunctor.mapComp₃, val_cells_trivialHom]
      rfl
    · set_option backward.isDefEq.respectTransparency false in
        simp [TensorComparison.bha1b, tensorComparisonNat, braided, strictMonoidal, whiskerLeftIso,
          whiskerRightIso, val_cells_trivialHom]
  have b2 : ∀ a b c : LocallyDiscrete P,
      val ℤ (TensorComparison.bha2a (Br := (ThinModel.symmetric P).toBraidedMonoidalBicategory)
        (Br' := braided PUnit.{1} ℤ) (trivialHom P).χ.hom (trivialHom P).ω
        (fun a b => isoOf (v a.as b.as)) a b c).hom = -v (a.as + b.as) c.as ∧
      val ℤ (TensorComparison.bha2b (Br := (ThinModel.symmetric P).toBraidedMonoidalBicategory)
        (Br' := braided PUnit.{1} ℤ) (trivialHom P).χ.hom (trivialHom P).ω
        (fun a b => isoOf (v a.as b.as)) a b c).hom = -v b.as c.as + -v a.as c.as := by
    intro a b c
    constructor
    · set_option backward.isDefEq.respectTransparency false in
        simp [TensorComparison.bha2a, TensorComparison.ωStar, braided, strictMonoidal,
          whiskerLeftIso, whiskerRightIso, Pseudofunctor.mapComp₃, val_cells_trivialHom]
      rfl
    · set_option backward.isDefEq.respectTransparency false in
        simp [TensorComparison.bha2b, TensorComparison.ωStar, tensorComparisonNat, braided,
          strictMonoidal, whiskerLeftIso, whiskerRightIso, val_cells_trivialHom]
  constructor
  · rintro ⟨⟨H, u, un, h1, h2⟩, hH, hu⟩
    dsimp only at hH
    subst hH
    obtain rfl : u = fun a b => isoOf (v a.as b.as) :=
      funext fun a => funext fun b => Iso.ext (hu a.as b.as)
    refine ⟨fun a b c => ?_, fun a b c => ?_, nat.1 un⟩
    · have e : -v a (b + c) = -v a b + -v a c :=
        (b1 ⟨a⟩ ⟨b⟩ ⟨c⟩).1.symm.trans ((congrArg (val ℤ) (h1 ⟨a⟩ ⟨b⟩ ⟨c⟩)).trans
          (b1 ⟨a⟩ ⟨b⟩ ⟨c⟩).2)
      omega
    · have e : -v (a + b) c = -v b c + -v a c :=
        (b2 ⟨a⟩ ⟨b⟩ ⟨c⟩).1.symm.trans ((congrArg (val ℤ) (h2 ⟨a⟩ ⟨b⟩ ⟨c⟩)).trans
          (b2 ⟨a⟩ ⟨b⟩ ⟨c⟩).2)
      omega
  · rintro ⟨h1, h2, h⟩
    refine ⟨⟨trivialHom P, fun a b => isoOf (v a.as b.as), nat.2 h, fun a b c => ?_,
      fun a b c => ?_⟩, rfl, fun _ _ => rfl⟩
    · have e : -v a.as (b.as + c.as) = -v a.as b.as + -v a.as c.as := by rw [h1, neg_add]
      exact val_injective ((b1 a b c).1.trans (e.trans (b1 a b c).2.symm))
    · have e : -v (a.as + b.as) c.as = -v b.as c.as + -v a.as c.as := by rw [h2, neg_add_rev]
      exact val_injective ((b2 a b c).1.trans (e.trans (b2 a b c).2.symm))

end Ordered

end CategoryTheory.Bicategory.BraidedHomomorphismSanity
