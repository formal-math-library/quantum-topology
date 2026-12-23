/-
Elements of the two factors of a tensor product of nets.
-/
import Canon.Lemmas.ConformalNet.HomLinear
import Canon.Lemmas.ConformalNet.TensorDefect

/-!
# Elements of the two factors of a tensor product of nets

Elements of a tensor product of nets that come from one of the two factors: the maps of the nets
carry them into each other, and they fix the oriented homomorphisms out of the tensor product.

## Main definitions

* `ConformalNet.Net.TensorProduct.IsLeft`, `ConformalNet.Net.TensorProduct.IsRight`: an element
  comes from an element of the first or of the second factor.

## Main results

* `ConformalNet.Net.TensorProduct.ext_factors`: oriented homomorphisms that agree on these elements
  are equal.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet.Net.TensorProduct

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B T : Net} {I J : Interval}

/-- An element of the tensor product comes from an element of the first factor. -/
def IsLeft (τ : TensorProduct A B T) (z : (T.alg I).Elements) (a : (A.alg I).Elements) : Prop :=
  τ.iso I z = leftFactor _ a

/-- An element of the tensor product comes from an element of the second factor. -/
def IsRight (τ : TensorProduct A B T) (z : (T.alg I).Elements) (b : (B.alg I).Elements) : Prop :=
  τ.iso I z = rightFactor _ b

variable {τ : TensorProduct A B T} {z z' : (T.alg I).Elements} {a : (A.alg I).Elements}
  {b : (B.alg I).Elements}

/-- The maps of the nets carry elements of the first factor into each other. -/
theorem IsLeft.map (h : τ.IsLeft z a) (f : Interval.Emb I J) : τ.IsLeft (T.map f z) (A.map f a) :=
  τ.map_left f z a h

/-- The maps of the nets carry elements of the second factor into each other. -/
theorem IsRight.map (h : τ.IsRight z b) (f : Interval.Emb I J) :
    τ.IsRight (T.map f z) (B.map f b) :=
  τ.map_right f z b h

/-- An element of the first factor gives one element of the tensor product. -/
theorem IsLeft.unique (h : τ.IsLeft z a) (h' : τ.IsLeft z' a) : z = z' :=
  (τ.bijective I).1 (h.trans h'.symm)

/-- An element of the second factor gives one element of the tensor product. -/
theorem IsRight.unique (h : τ.IsRight z b) (h' : τ.IsRight z' b) : z = z' :=
  (τ.bijective I).1 (h.trans h'.symm)

/-- **Oriented homomorphisms out of a tensor product that agree on the elements of the two factors
are equal.** -/
theorem ext_factors (τ : TensorProduct A B T) {N : VonNeumannAlgCat.{0}} {p : Prop}
    {Φ Ψ : (T.alg I).Elements →ₗ[ℂ] N.Elements} (hΦ : IsOrientedHom p Φ) (hΨ : IsOrientedHom p Ψ)
    (hl : ∀ z a, τ.IsLeft z a → Φ z = Ψ z) (hr : ∀ z b, τ.IsRight z b → Φ z = Ψ z) : Φ = Ψ :=
  τ.hom_ext hΦ hΨ hl hr

end ConformalNet.Net.TensorProduct

end
