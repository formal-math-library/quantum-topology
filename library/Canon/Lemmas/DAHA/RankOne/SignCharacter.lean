/-
Characters of the crossed product at a root `q = 1` of the coefficients.
-/
import Canon.DAHA.RankOne.CrossedProduct
import Canon.Lemmas.DAHA.RankOne.PolynomialsInX
import Canon.Lemmas.Skein.QuantumTorus

/-!
# Characters of the crossed product

Where `q` maps to `1` the crossed product has the characters that send every monomial of the
torus to `1` and the involution to a square root of `1`.

## Main results

* `DAHA.RankOne.exists_character`
-/

open Skein

noncomputable section

namespace DAHA.RankOne

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]

/-- Where `q` maps to `1`, every square root `ε` of `1` gives a character of the crossed product
that sends the monomials to `1` and the involution to `ε`. -/
theorem exists_character (q : Rˣ) (hq : algebraMap R S q = 1) (ε : S) (hε : ε * ε = 1) :
    ∃ f : CrossedProduct R q →ₐ[R] S,
      f (s q) = ε ∧ ∀ a, f (ofTorus q (QuantumTorus.e q detForm a)) = 1 := by
  have hu : Units.map (algebraMap R S : R →* S) q = 1 := Units.ext hq
  have hz : ∀ n : ℤ, algebraMap R S ((q ^ n : Rˣ) : R) = 1 := fun n => by
    rw [show algebraMap R S ((q ^ n : Rˣ) : R) = (Units.map (algebraMap R S : R →* S) (q ^ n) : S)
      from rfl, map_zpow, hu, one_zpow, Units.val_one]
  let χ : QuantumTorus R q detForm →ₐ[R] S :=
    QuantumTorus.lift (fun _ => (1 : S))
      (fun a b => by simp [Algebra.smul_def, hz]) rfl
  have hχ : ∀ a, χ (QuantumTorus.e q detForm a) = 1 := fun a => QuantumTorus.lift_e _ _ _ _
  have hcases : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := fun a =>
    (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) a.toAdd
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  let g : Multiplicative (ZMod 2) →* S :=
    { toFun := fun x => if x = 1 then 1 else ε
      map_one' := if_pos rfl
      map_mul' := fun x y => by
        rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl
        · simp
        · simp
        · simp
        · rw [if_pos (by decide), if_neg hne, hε] }
  have hinv : ∀ (y : Multiplicative (ZMod 2)) z, χ (y • z) = χ z := fun y z => by
    rcases hcases y with rfl | rfl
    · rw [one_smul]
    · exact LinearMap.congr_fun
        (f := χ.toLinearMap.comp (QuantumTorus.sigma q detForm).toLinearMap) (g := χ.toLinearMap)
        (QuantumTorus.linearMap_ext fun a => by simp [QuantumTorus.sigma_e, hχ]) z
  let F : CrossedProduct R q →ₐ[R] S :=
    SkewMonoidAlgebra.liftNCAlgHom χ g fun {x y} => by rw [hinv, mul_comm]
  have hF : ∀ x a, F (SkewMonoidAlgebra.single x a) = χ a * g x := fun x a => by
    simp [F, SkewMonoidAlgebra.liftNCAlgHom, SkewMonoidAlgebra.liftNCRingHom]
  refine ⟨F, ?_, fun a => ?_⟩
  · rw [s, hF, map_one, one_mul]
    show (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then (1 : S) else ε) = ε
    rw [if_neg hne]
  · rw [ofTorus_apply, hF, hχ, one_mul, map_one]

end DAHA.RankOne

end
