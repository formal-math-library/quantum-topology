/-
The Pontryagin-Whitehead function of the semions.
-/
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.ComplementaryLemmas.PontryaginWhitehead.Classes
import Mathlib.Tactic.Ring

/-!
# The Pontryagin-Whitehead function of the semions

Let `t` be an element of an abelian group `M` with `t ^ 4 = 1`.  The cyclic abelian 3-cocycle of
`t` on the group of order 2 has the braiding `c(a, b) = t ^ (a * b)` and the associator
`ω(a, b, c) = t ^ (2 * a * b * c)`; for `t = i` and `t = -i` it belongs to the two semions.

Two homomorphisms `p` and `q` from a group `G` to the group of order 2 have a cup product
`L(f, g) = p(f) q(g)`, a 2-cocycle.  For `G` of order 2 and `p = q = 1` it is the cocycle of the
cyclic group of order 4, and for the Klein four-group and its two projections that of the dihedral
group of order 8.

## Main results

* `ComplementaryLemmas.PontryaginWhitehead.semion_apply`: where `p` and `q` take the value 1 the
  4-cocycle of the cup product takes the value `t`.
* `ComplementaryLemmas.PontryaginWhitehead.semion_ne_coboundary`: its class is not trivial for `t ^ 2 ≠ 1`
  and independent `p` and `q`.
* `ComplementaryLemmas.PontryaginWhitehead.semion_braiding_ne_one`: the braiding of the values of the cup
  product, without the associators, is then not a 4-cocycle.
-/

namespace ComplementaryLemmas.PontryaginWhitehead

open groupCohomology Multiplicative

variable {G M : Type*} [Group G] [CommGroup M] {p q : G →* Multiplicative (ZMod 2)} {a b : G}

/-- A coboundary of degree 4, for the trivial action, is trivial on a cycle that two commuting
elements `a` and `b`, the second of order 2, give. -/
theorem coboundary_shuffle (hab : a * b = b * a) (hb : b * b = 1) (ζ : (Fin 3 → G) → M)
    {x : (Fin 4 → G) → M} (hx : mulAutCoboundary (1 : G →* MulAut M) 3 ζ = x) :
    x ![a, b, b, b] * x ![b, b, a, b] * (x ![a, 1, 1, b] * x ![a, b, 1, 1] * x ![1, 1, a, b]) =
      x ![b, a, b, b] * x ![b, b, b, a] * (x ![b, 1, 1, a] * x ![b, a, 1, 1] * x ![1, 1, b, a]) := by
  apply Additive.ofMul.injective
  simp only [← hx, coboundary_three_apply, hb, hab, mul_one, one_mul, ofMul_mul, ofMul_div]
  abel

/-- The cup product of two homomorphisms to the group of order 2 is a 2-cocycle. -/
theorem cup_cocycle (p q : G →* Multiplicative (ZMod 2)) :
    mulAutCoboundary (1 : G →* MulAut (Multiplicative (ZMod 2))) 2
      (fun x => ofAdd ((p (x 0)).toAdd * (q (x 1)).toAdd)) = 1 := by
  rw [coboundary_two_eq_one_iff]
  intro f g h
  apply toAdd.injective
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, toAdd_mul, toAdd_ofAdd, map_mul]
  ring

/-- **The braiding alone does not give a 4-cocycle.**  For `t ^ 2 ≠ 1` and the cup product `L` of
two independent homomorphisms to the group of order 2, the function `c(L(f, g), L(h, k))` of four
elements is not a 4-cocycle. -/
theorem semion_braiding_ne_one {t : M} (ht : t ^ 2 ≠ 1) (hpa : p a = ofAdd 1) (hpb : p b = 1)
    (hqa : q a = 1) (hqb : q b = ofAdd 1) :
    mulAutCoboundary (1 : G →* MulAut M) 4 (fun x =>
      cyclicBraid t (ofAdd ((p (x 0)).toAdd * (q (x 1)).toAdd))
        (ofAdd ((p (x 2)).toAdd * (q (x 3)).toAdd))) ≠ 1 := by
  intro h
  have key := congrFun h ![a, b, b, a, b]
  rw [coboundary_four_apply] at key
  have key : t⁻¹ * t⁻¹ = 1 := by
    simpa [cyclicBraid, hpa, hpb, hqa, hqb, show (1 + 1 : ZMod 2) = 0 from rfl, ZMod.val_one]
      using key
  exact ht (by rw [pow_two, ← inv_inj, mul_inv, key, inv_one])

variable {ν : (Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → M) →
    (Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → M) →
    ((Fin 2 → G) → Multiplicative (ZMod 2)) → (Fin 4 → G) → M}
  (hν : ∀ ω c L f g h k, ν ω c L ![f, g, h, k] = c (L ![f, g]) (L ![h, k]) *
    (ω (L ![f, g * h * k]) (L ![g * h, k]) (L ![g, h]) /
      ω (L ![f * g * h, k]) (L ![f, g * h]) (L ![g, h])) *
    (ω (L ![f * g, h * k]) (L ![f, g]) (L ![h, k]) /
      ω (L ![f, g * h * k]) (L ![g, h * k]) (L ![h, k])) *
    (ω (L ![f * g * h, k]) (L ![f * g, h]) (L ![f, g]) /
      ω (L ![f * g, h * k]) (L ![h, k]) (L ![f, g])))

include hν

/-- The 4-cocycle of the cup product takes the value `t` at a quadruple of equal elements at which
both homomorphisms are not trivial. -/
theorem semion_apply (t : M) (hpa : p a = ofAdd 1) (hqa : q a = ofAdd 1) :
    ν (cyclicAssoc t) (cyclicBraid t) (fun x => ofAdd ((p (x 0)).toAdd * (q (x 1)).toAdd))
      ![a, a, a, a] = t := by
  simp [hν, cyclicAssoc, cyclicBraid, hpa, hqa, show (1 + 1 : ZMod 2) = 0 from rfl, ZMod.val_one]

/-- **The class of the 4-cocycle of a semion need not be trivial.**  For `t ^ 2 ≠ 1` and two
homomorphisms `p` and `q` to the group of order 2 that are independent on two commuting elements
`a` and `b`, the second of order 2, the 4-cocycle of the cup product of `p` and `q` is not a
coboundary. -/
theorem semion_ne_coboundary {t : M} (ht : t ^ 2 ≠ 1) (hab : a * b = b * a) (hb : b * b = 1)
    (hpa : p a = ofAdd 1) (hpb : p b = 1) (hqa : q a = 1) (hqb : q b = ofAdd 1)
    (ζ : (Fin 3 → G) → M) :
    ν (cyclicAssoc t) (cyclicBraid t) (fun x => ofAdd ((p (x 0)).toAdd * (q (x 1)).toAdd)) ≠
      mulAutCoboundary (1 : G →* MulAut M) 3 ζ := by
  intro h
  have key := coboundary_shuffle hab hb ζ h.symm
  exact ht (by simpa [hν, cyclicAssoc, cyclicBraid, hpa, hpb, hqa, hqb,
    show (1 + 1 : ZMod 2) = 0 from rfl, ZMod.val_one] using key)

end ComplementaryLemmas.PontryaginWhitehead
