import Canon.Lemmas.ComplementaryLemmas.GBundle.Character
import Canon.Lemmas.ComplementaryLemmas.GBundle.Conic
import Canon.Lemmas.ComplementaryLemmas.GBundle.TwistFunctor
import Canon.Lemmas.NumberTheory.CyclotomicIrreducible
import Canon.RingTheory.WittVector.Isocrystal.Kottwitz

/-!
# A `𝔾_m`-bundle whose line bundle is not free

The conic `y² = p (x² - 1)` over `L = K(p, k)`, with its involution, twists the trivial
`𝔾_m`-bundle over the ring `R` of even functions: the value of the twisted bundle at the standard
representation of `𝔾_m` is a line bundle over `R` that is not free.
-/

open CategoryTheory TensorProduct WittVector.FractionRing Published2.GroupFunctor
open scoped Isocrystal

noncomputable section

namespace ComplementaryLemmas.GaloisTwist

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

/-- The prime `p` is not a square in `L`. -/
theorem not_isSquare_prime : ¬ IsSquare (p : K(p, k)) := by
  rintro ⟨x, hx⟩
  have hint : IsIntegral (WittVector p k) x :=
    ⟨Polynomial.X ^ 2 - Polynomial.C (p : WittVector p k),
      Polynomial.monic_X_pow_sub_C _ two_ne_zero, by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_natCast, hx]
        ring⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hy : (p : WittVector p k) = y * y := IsFractionRing.injective (WittVector p k) K(p, k) (by
    rw [map_natCast, map_mul, hx])
  have hirr := WittVector.irreducible p (k := k)
  rcases hirr.isUnit_or_isUnit hy with h | h
  · exact hirr.not_isUnit (hy ▸ h.mul h)
  · exact hirr.not_isUnit (hy ▸ h.mul h)

section Line

variable (F : Type) [Field F]

/-- The inclusion of `±1` in the multiplicative group. -/
def signUnit : Conic.Sign →* (unitsFunctor F).obj (CommAlgCat.of F F) :=
  (Units.map (Int.castRingHom F).toMonoidHom : ℤˣ →* Fˣ)

/-- On the standard line of `𝔾_m` the group `±1` acts by its sign. -/
theorem pullRep_characterLine (u : Conic.Sign) :
    pullRep (signUnit F) (characterLine F 1).obj u (1 : F) = Conic.sign F u :=
  (congrArg (TensorProduct.lid F F) (weightHom_one_tmul F 1 (signUnit F u : Fˣ) (1 : F))).trans
    ((mul_one _).trans (congrArg Units.val (zpow_one (signUnit F u : Fˣ))))

end Line

/-- Frobenius fixes the prime `p`. -/
theorem frobenius_prime : frobeniusAlgEquiv p k (p : K(p, k)) = p := map_natCast _ p

instance : NeZero (2 : K(p, k)) :=
  have : CharZero (WittVector p k) := WittVector.charZero
  have : CharZero K(p, k) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (WittVector p k) K(p, k))
  inferInstance

instance : NeZero (Fintype.card Conic.Sign : frobeniusFixedField p k) := ⟨fun h => by
  have h2 : ((2 : ℕ) : frobeniusFixedField p k) = 0 := Fintype.card_units_int ▸ h
  exact two_ne_zero (α := K(p, k)) (Nat.cast_ofNat.symm.trans <| (map_natCast (algebraMap
    (frobeniusFixedField p k) K(p, k)) 2).symm.trans ((congrArg _ h2).trans (map_zero _)))⟩

/-- The tensor functor from the representations of `𝔾_m` to `φ`-modules over the even functions on
the conic that the double cover by the conic twists. -/
abbrev conicFunctor : FinRep (unitsFunctor (frobeniusFixedField p k)) ⥤
    PhiBundle (Conic.evenFrobenius _ (frobenius_prime p k)) :=
  twistFunctor (signUnit _) (Conic.isGaloisCover (p_nonzero p k)) _
    (Conic.frobenius _ (frobenius_prime p k)) (fun _ _ => Conic.frobenius_smul _ _ _ _)
    (fun _ => rfl)

/-- Its value at the standard representation is a line bundle that is not free. -/
theorem not_free_conicFunctor : ¬ Module.Free (Conic.Even (p : K(p, k)))
    ((conicFunctor p k).obj (characterLine (frobeniusFixedField p k) 1)).carrier :=
  Conic.not_free_twist (not_isSquare_prime p k) _ (pullRep_characterLine _)

end ComplementaryLemmas.GaloisTwist
