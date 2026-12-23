/-
Defects pulled back along the padding of bicoloured intervals.
-/
import Canon.Lemmas.ConformalNet.Dual.Double
import Canon.ConformalNet.Defect

/-!
# Padded defects

A defect pulled back along the padding of bicoloured intervals at the colour change is a functor of
the same kind. The fusion of an identity defect with a defect is the defect padded on the side of
that identity.

## Main definitions

* `ConformalNet.BicolouredNet.padded`: the pulled back defect.
-/

open VonNeumannAlgebra
open scoped NNReal

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace BicolouredNet

variable {A B : Net}

open BiInterval

/-- The functor whose value is that of `D` on the padded interval. -/
def padded (D : BicolouredNet A B) (a b : ℝ≥0) : BicolouredNet A B where
  alg I := D.alg (I.pad a b)
  map f := D.map (f.pad a b)
  white g := D.white (g.pad a b)
  black g := D.black (g.pad a b)
  map_oriented f := D.map_oriented (f.pad a b)
  white_oriented g := by
    rw [← WhiteEmb.isPreserving_pad (a := a) (b := b)]
    exact D.white_oriented (g.pad a b)
  black_oriented g := by
    rw [← BlackEmb.isPreserving_pad (a := a) (b := b)]
    exact D.black_oriented (g.pad a b)
  map_injective f := D.map_injective (f.pad a b)
  map_id I x := by rw [Emb.pad_id]; exact D.map_id _ x
  map_comp g f x := by rw [Emb.pad_comp]; exact D.map_comp _ _ x
  white_comp g f x := D.white_comp (g.pad a b) f x
  black_comp g f x := D.black_comp (g.pad a b) f x
  map_white f g x := by rw [Emb.compWhite_pad]; exact D.map_white _ _ x
  map_black f g x := by rw [Emb.compBlack_pad]; exact D.map_black _ _ x

end BicolouredNet

end ConformalNet
