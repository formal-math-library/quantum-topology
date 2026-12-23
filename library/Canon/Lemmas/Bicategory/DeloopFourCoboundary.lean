/-
Symmetric monoidal homomorphism data from the discrete symmetric monoidal bicategory of `ℤ/4` to
the double delooping of `ℤ/4` whose only cell is the associativity constraint, a coboundary.
-/
import Canon.Lemmas.Bicategory.DeloopFourPairing

/-!
# Coboundaries as associativity constraints

For `t : ZMod 4` let `ψ_t` be the symmetric normalised 2-cochain of `ℤ/4` with value `t` at
`(1, 1)` and zero elsewhere.

* `coboundary t`: its coboundary `ψ_t(b, c) - ψ_t(a + b, c) + ψ_t(a, b + c) - ψ_t(a, b)`.
* `coboundarySyllepticData t`: the sylleptic monoidal homomorphism data
  `LocallyDiscrete Disc → Deloop` with `ω = coboundary t` and every other cell zero.
* (HTA1) holds as a coboundary is a cocycle, (HTA2) as `ψ_t` is normalised, (BHA1) and (BHA2) as
  `ψ_t` is symmetric, and (SHA1) as `u = 0`.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DeloopFour

/-- The coboundary of the 2-cochain with value `t` at `(1, 1)` and zero elsewhere. -/
def coboundary (t a b c : ZMod 4) : ZMod 4 :=
  let ψ : ZMod 4 → ZMod 4 → ZMod 4 := fun x y => if x = 1 ∧ y = 1 then t else 0
  ψ b c - ψ (a + b) c + ψ a (b + c) - ψ a b

/-- Monoidal homomorphism data on `constPt` with `ω = coboundary t` and zero `χ`, `ι`, `γ`,
`δ`. -/
def coboundaryHomData (t : ZMod 4) :
    MonoidalHomomorphismData (ThinModel.tensorUnit Disc) tensorUnit where
  toPseudofunctor := constPt
  χ := trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  ι := Bicategory.Equivalence.id pt
  ω A B C := isoOf (coboundary t A.as.toZMod B.as.toZMod C.as.toZMod)
  ω_naturality {A B C A' B' C'} f g h := by
    obtain ⟨a⟩ := A
    obtain ⟨b⟩ := B
    obtain ⟨c⟩ := C
    obtain ⟨a'⟩ := A'
    obtain ⟨b'⟩ := B'
    obtain ⟨c'⟩ := C'
    have ha : a = a' := ThinModel.le_of_hom f
    have hb : b = b' := ThinModel.le_of_hom g
    have hc : c = c' := ThinModel.le_of_hom h
    subst ha hb hc
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    obtain rfl : h = 𝟙 _ := Subsingleton.elim _ _
    revert t a b c
    decide +kernel
  γ _ := isoOf 0
  γ_naturality _ := rfl
  δ _ := isoOf 0
  δ_naturality _ := rfl

/-- Braided monoidal homomorphism data on `coboundaryHomData t` with `u = 0`. -/
def coboundaryData (t : ZMod 4) :
    BraidedMonoidalHomomorphismData (ThinModel.symmetric Disc).toBraidedMonoidalBicategory
      (symmetricOver 0 0 0).toBraidedMonoidalBicategory where
  toMonoidalHomomorphismData := coboundaryHomData t
  u _ _ := isoOf 0
  u_naturality _ _ := rfl

/-- (HTA1) for `coboundaryHomData t`: a coboundary is a cocycle. -/
theorem coboundary_hta1 (t : ZMod 4) :
    (coboundaryHomData t).HTA1 (ThinModel.monoidal Disc) (monoidal 0 0) := by
  rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
  revert t a b c d
  decide +kernel

/-- (HTA2) for `coboundaryHomData t`: the coboundary vanishes with the middle variable zero. -/
theorem coboundary_hta2 (t : ZMod 4) :
    (coboundaryHomData t).HTA2 (ThinModel.monoidal Disc) (monoidal 0 0) := by
  rintro ⟨a⟩ ⟨b⟩
  revert t a b
  decide +kernel

/-- (BHA1) for `coboundaryData t`: the cochain is symmetric. -/
theorem coboundary_bha1 (t : ZMod 4) : (coboundaryData t).BHA1 := by
  rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
  revert t a b c
  decide +kernel

/-- (BHA2) for `coboundaryData t`: the cochain is symmetric. -/
theorem coboundary_bha2 (t : ZMod 4) : (coboundaryData t).BHA2 := by
  rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
  revert t a b c
  decide +kernel

/-- Sylleptic monoidal homomorphism data on `coboundaryData t`. -/
def coboundarySyllepticData (t : ZMod 4) :
    SyllepticMonoidalHomomorphismData (ThinModel.symmetric Disc).toSyllepticMonoidalBicategory
      (symmetricOver 0 0 0).toSyllepticMonoidalBicategory where
  toBraidedMonoidalHomomorphismData := coboundaryData t
  sha1 A B := by
    obtain ⟨a⟩ := A
    obtain ⟨b⟩ := B
    revert t a b
    decide +kernel

end CategoryTheory.Bicategory.DeloopFour
