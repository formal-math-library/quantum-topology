/-
Khovanov homology of links in space is monoidal on separated links.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Split.MulAssoc
import Canon.Lasagna.KhovanovTheory.Proofs.Split.MulUnit

/-!
# The split product of Khovanov homology

Over a field of characteristic zero the product of Khovanov homology on separated links, with the
class of the empty link, has all properties of a split product.

## Main definitions and results

* `Lasagna.GlTwo.map_splitMul_assoc`: the product is associative.
* `Lasagna.GlTwo.khovanovSplitProduct`: the split product.
-/

noncomputable section

open scoped TensorProduct DirectSum

namespace Lasagna.GlTwo

variable (so : StateOrders) (k : Type) [Field k]

/-- **The product is associative.** -/
theorem map_splitMul_assoc [Module.Flat ℤ k] {L K M : SpaceLink} (hLK : IsSeparated L K)
    (hKM : IsSeparated K M) (h₁ : IsSeparated (L.join K hLK) M)
    (h₂ : IsSeparated L (K.join M hKM))
    (C : Knot.LinkCobordism ((L.join K hLK).join M h₁).2 (L.join (K.join M hKM) h₂).2)
    (hC : IsProductOver C) {a b c ab bc n : ℤ} (hab : a + b = ab) (hbc : b + c = bc)
    (h₃ : ab + c = n) (h₄ : a + bc = n) (x : (khovanovSpace so k).space L a)
    (y : (khovanovSpace so k).space K b) (z : (khovanovSpace so k).space M c) :
    (khovanovSpace so k).map C n (splitMul so k h₁ h₃ (splitMul so k hLK hab x y) z) =
      splitMul so k h₂ h₄ x (splitMul so k hKM hbc y z) := by
  obtain ⟨p, q, P₀, P₁, Q₀, Q₁, e⟩ :=
    SidePair.exists_map_mul_assoc so k hLK hKM h₁ h₂ C hC hab hbc h₃ h₄ x y z
  rw [splitMul_eq so k P₀, splitMul_eq so k P₁, splitMul_eq so k Q₀, splitMul_eq so k Q₁, e]

/-- **Khovanov homology in space is monoidal**: its split product over a field of characteristic
zero. -/
def khovanovSplitProduct [CharZero k] : SplitProduct (khovanovSpace so k) where
  mul h _ _ _ hc := splitMul so k h hc
  one L hL := emptyClass so k L hL
  one_spans' _ hL := emptyClass_spans so k hL
  mul_part' h _ _ _ hc i j _ _ hx hy :=
    (SidePair.exists_of_lt (h := h) h.choose_spec.1 h.choose_spec.2).some.mul_mem_part so k hc i j
      hx hy
  mul_natural' _ _ _ _ _ _ hS hS' hT _ _ _ hc x y := map_splitMul so k hS hS' hT hc x y
  mul_bijective' h c :=
    (SidePair.exists_of_lt (h := h) h.choose_spec.1 h.choose_spec.2).some.bijective_mul so k c
  one_mul' hL h _ hc C hC y := splitMul_emptyClass so k hL h hc C hC y
  mul_assoc' hLK hKM h₁ h₂ C hC _ _ _ _ _ _ hab hbc h₃ h₄ x y z :=
    map_splitMul_assoc so k hLK hKM h₁ h₂ C hC hab hbc h₃ h₄ x y z
  mul_comm' h h' _ _ _ _ hSL hSK hS _ _ _ hab hba x y :=
    map_splitMul_turn so k h h' hSL hSK hS hab hba x y

end Lasagna.GlTwo

end
