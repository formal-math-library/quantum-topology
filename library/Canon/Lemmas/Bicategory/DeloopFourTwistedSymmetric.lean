/-
Symmetric monoidal homomorphisms of the double delooping of `ℤ/4` with non-zero constraint
cells and non-zero naturality cells of `χ`.
-/
import Canon.Lemmas.Bicategory.DeloopFourSymmetric
import Canon.Lemmas.Bicategory.DeloopFourTwisted

/-!
# Twisted symmetric monoidal endomorphisms of the double delooping of `ℤ/4`

`DeloopFour.symHomTw k i g` lies over `scaleTw k i`: it has the unit constraint `i`, the
composition constraint `-i`, naturality cells of `χ` of value `i`, and the cells `ω = i`,
`γ = g`, `δ = -g`, `u = -i`.  For `i = 0` these are the values of
`symHom 0 0 0 0 0 0 k g`.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DeloopFour

/-- Braided homomorphism data on `homDataTw k i i g (-g)`, with `u = -i`. -/
def braidedDataTw (k i g : ZMod 4) :
    BraidedMonoidalHomomorphismData (symmetricOver 0 0 0).toBraidedMonoidalBicategory
      (symmetricOver 0 0 0).toBraidedMonoidalBicategory where
  toMonoidalHomomorphismData := homDataTw k i i g (-g)
  u _ _ := isoOf (-i)
  u_naturality {A B A' B'} f g' := by
    cases A; cases B; cases A'; cases B'; cases f; cases g'
    revert k i g
    decide +kernel

/-- Sylleptic homomorphism data on `braidedDataTw`. -/
def syllepticDataTw (k i g : ZMod 4) :
    SyllepticMonoidalHomomorphismData (symmetricOver 0 0 0).toSyllepticMonoidalBicategory
      (symmetricOver 0 0 0).toSyllepticMonoidalBicategory where
  toBraidedMonoidalHomomorphismData := braidedDataTw k i g
  sha1 A B := by
    cases A; cases B
    change @Eq (ZMod 4) _ _
    revert k i g
    decide +kernel

/-- (BHA1) and (BHA2) hold for `braidedDataTw`. -/
theorem bha_tw (k i g : ZMod 4) :
    (braidedDataTw k i g).BHA1 ∧ (braidedDataTw k i g).BHA2 := by
  have core : ∀ k i g : ZMod 4,
      val ((braidedDataTw k i g).bha1a pt pt pt).hom =
          val ((braidedDataTw k i g).bha1b pt pt pt).hom ∧
        val ((braidedDataTw k i g).bha2a pt pt pt).hom =
          val ((braidedDataTw k i g).bha2b pt pt pt).hom := by
    decide +kernel
  exact ⟨fun A B C => by cases A; cases B; cases C; exact (core k i g).1,
    fun A B C => by cases A; cases B; cases C; exact (core k i g).2⟩

/-- The symmetric monoidal endomorphism `(k; i; g)` of `sym 0 0 0` with non-zero constraint
cells: `H 1 ≅ 1` of value `i`, naturality cells of `χ` of value `i`, and `ω = i`, `γ = g`,
`δ = -g`, `u = -i`. -/
def symHomTw (k i g : ZMod 4) : SymmetricMonoidalHomomorphism (sym 0 0 0) (sym 0 0 0) where
  __ := syllepticDataTw k i g
  hta1 := (hta1_tw_iff 0 0 0 0 k i i g (-g)).2 (by ring)
  hta2 := (hta2_tw_iff 0 0 0 0 k i i g (-g)).2 (by ring)
  bha1 := (bha_tw k i g).1
  bha2 := (bha_tw k i g).2

end CategoryTheory.Bicategory.DeloopFour
