import Canon.CategoryTheory.Monoidal.Fusion.Symmetric

universe u

namespace TannakaDuality.FiniteGroup

variable {k G : Type u} [CommRing k] [Group G]

/-- Left translation moves the delta functions by left multiplication:
`g • δ_h = δ_{gh}`, since `(g • f)(t) = f (g⁻¹ * t)`.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.1.4,
unnumbered.
Catalogue: qt-def-regular-representation-as-an-algebra-object. -/
theorem leftRegular_single [DecidableEq G] (g h : G) :
    leftRegular (k := k) g (Pi.single h 1 : G → k) = Pi.single (g * h) 1 := by
  funext t
  simp only [leftRegular_apply, Pi.single_apply, inv_mul_eq_iff_eq_mul]

/-- For a finite group, a representation of `G` on `G → k` is Mathlib's `leftRegular` exactly
when every `g` sends each delta function `δ_h` to `δ_{gh}`: the left translations determine
the action.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.1.4,
unnumbered.
Catalogue: qt-def-regular-representation-as-an-algebra-object. -/
theorem eq_leftRegular_iff [Finite G] [DecidableEq G] (ρ : Representation k G (G → k)) :
    ρ = leftRegular ↔ ∀ g h : G, ρ g (Pi.single h 1) = Pi.single (g * h) 1 := by
  constructor
  · rintro rfl g h
    exact leftRegular_single g h
  · intro hρ
    ext g : 1
    refine LinearMap.pi_ext fun h c => ?_
    have hc : (Pi.single h c : G → k) = c • Pi.single h 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul, hρ, leftRegular_single]

/-- The right translations `(g • f)(t) = f (t * g)` are not the left translations: over `ℚ`
on the cyclic group of order three the two representations differ.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.1.4,
unnumbered.
Catalogue: qt-def-regular-representation-as-an-algebra-object. -/
theorem leftRegular_ne_rightRegular :
    (leftRegular : Representation ℚ (Multiplicative (ZMod 3)) _) ≠ rightRegular := by
  intro h
  have h1 := congrArg (fun ρ : Representation ℚ (Multiplicative (ZMod 3)) _ =>
    ρ (Multiplicative.ofAdd 1) (Pi.single (Multiplicative.ofAdd 1) 1)
      (Multiplicative.ofAdd 2)) h
  simp only [leftRegular_apply, rightRegular_apply, Pi.single_apply] at h1
  revert h1
  decide

end TannakaDuality.FiniteGroup
