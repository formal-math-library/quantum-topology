/-
Cyclic groups of roots of unity in larger cyclic groups.
-/
import Canon.Lemmas.CassonGordon.Gadget.BallCentre.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The character of the roots of unity

For a unit `e` and an injective homomorphism `ι` of `ℤ/d` the `d`-th roots of unity embed by
sending `exp (2 π i / d)` to `ι e`, and the standard character of `ℤ/d` at `e` is that of
`ℤ/(m d)` at `e m`.

## Main results

* `CassonGordon.exists_rootEmbedding`, `CassonGordon.stdAddChar_mul`.
-/

open Function

noncomputable section

namespace CassonGordon

/-- The standard character of `ℤ/d` is a value of that of `ℤ/(m d)`. -/
theorem stdAddChar_mul {d N : ℕ} [NeZero d] [NeZero N] {m : ℕ} (hN : m * d = N) (e : ℤ) :
    ZMod.stdAddChar ((e * (m : ℤ) : ℤ) : ZMod N) = ZMod.stdAddChar (e : ZMod d) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h => NeZero.ne N (by rw [← hN, h, zero_mul])
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [← hN]
  push_cast
  field_simp

/-- **The roots of unity embed.**  See the module docstring. -/
theorem exists_rootEmbedding {d M : ℕ} [NeZero d] (ι : ZMod d →+ ZMod M) (hι : Injective ι)
    {e : ZMod d} (he : IsUnit e) :
    ∃ f : rootsOfUnity d ℂ →* Multiplicative (ZMod M), Injective f ∧
      ∀ ζ : rootsOfUnity d ℂ, BallCentre.twist ζ = Circle.exp (2 * Real.pi / d) →
        f ζ = Multiplicative.ofAdd (ι e) := by
  let φ : Multiplicative (ZMod d) →* rootsOfUnity d ℂ :=
    MonoidHom.mk' (fun x => ⟨Circle.toUnits (ZMod.toCircle x.toAdd), by
        rw [_root_.mem_rootsOfUnity, ← map_pow, ← AddChar.map_nsmul_eq_pow]
        simp⟩)
      fun x y => Subtype.ext (by
        show Circle.toUnits (ZMod.toCircle (x.toAdd + y.toAdd)) = _
        rw [AddChar.map_add_eq_mul, map_mul]; rfl)
  have hinj : Injective φ := fun x y h => Multiplicative.toAdd.injective (ZMod.injective_toCircle
    (Circle.ext (congrArg (fun g : rootsOfUnity d ℂ => ((g : ℂˣ) : ℂ)) h)))
  have hbij : Bijective φ :=
    ⟨hinj, (hinj.bijective_of_nat_card_le (by
      rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity, Nat.card_eq_fintype_card,
        Fintype.card_multiplicative, ZMod.card])).2⟩
  let ψ : ZMod d →+ ZMod M := ι.comp (AddMonoidHom.mulRight e)
  refine ⟨(AddMonoidHom.toMultiplicative ψ).comp (MulEquiv.ofBijective φ hbij).symm.toMonoidHom,
    ?_, fun ζ hζ => ?_⟩
  · exact Injective.comp (g := AddMonoidHom.toMultiplicative ψ)
      (fun (x y : Multiplicative (ZMod d)) h => Multiplicative.toAdd.injective
        (he.mul_left_injective (hι (congrArg Multiplicative.toAdd h)))) (MulEquiv.injective _)
  · have h1 : (MulEquiv.ofBijective φ hbij).symm ζ = Multiplicative.ofAdd 1 := by
      refine (MulEquiv.ofBijective φ hbij).injective ?_
      rw [MulEquiv.apply_symm_apply]
      refine Subtype.ext (Units.ext ?_)
      show ((ζ : ℂˣ) : ℂ) = (ZMod.toCircle (1 : ZMod d) : ℂ)
      rw [show ((ζ : ℂˣ) : ℂ) = (BallCentre.twist ζ : ℂ) from rfl, hζ, Circle.coe_exp,
        ← Int.cast_one (R := ZMod d), ZMod.toCircle_intCast]
      congr 1
      push_cast
      ring
    show Multiplicative.ofAdd (ι (((MulEquiv.ofBijective φ hbij).symm ζ).toAdd * e)) = _
    rw [h1, toAdd_ofAdd, one_mul]

end CassonGordon

end
