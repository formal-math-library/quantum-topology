/-
Exchange of the factors of tensor products of nets and of defects.
-/
import Canon.ConformalNet.Dual
import Canon.Lemmas.ConformalNet.Coercions
import Canon.Lemmas.VonNeumann.SpatialTensor.Swap

/-!
# Exchanging the factors of tensor products of nets

Reading every product backwards exchanges the two zigzags of a duality: the second zigzag of `A`
and `B` is the first one of `B` and `A` for the exchanged products.

## Main definitions

* `ConformalNet.Net.TensorProduct.swap`, `ConformalNet.BicolouredNet.TensorProduct.swap`: the
factors
  exchanged.

## Main results

* `ConformalNet.Net.TensorProduct.IsAssociated.of_swap`: association read backwards.
* `ConformalNet.Net.SatisfiesZigzag.of_swap`: the second zigzag from the first.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net.TensorProduct

variable {A B T : Net}

/-- The tensor product with the factors exchanged. -/
def swap (τ : Net.TensorProduct A B T) : Net.TensorProduct B A T where
  iso I := (exchangeHom (A.alg I).alg (B.alg I).alg).comp (τ.iso I)
  bijective I := (bijective_exchangeHom _ _).comp (τ.bijective I)
  map_left f z x h := exchangeHom_eq_leftFactor_iff.2
    (τ.map_right f z x (exchangeHom_eq_leftFactor_iff.1 h))
  map_right f z y h := exchangeHom_eq_rightFactor_iff.2
    (τ.map_left f z y (exchangeHom_eq_rightFactor_iff.1 h))

variable (τ : Net.TensorProduct A B T) {I : Interval} {z : (T.alg I).Elements}

/-- The new first factor is the old second one. -/
theorem swap_iso_eq_leftFactor_iff {y : (B.alg I).Elements} :
    τ.swap.iso I z = leftFactor _ y ↔ τ.iso I z = rightFactor _ y :=
  exchangeHom_eq_leftFactor_iff

/-- The new second factor is the old first one. -/
theorem swap_iso_eq_rightFactor_iff {x : (A.alg I).Elements} :
    τ.swap.iso I z = rightFactor _ x ↔ τ.iso I z = leftFactor _ x :=
  exchangeHom_eq_rightFactor_iff

/-- Bracketings that agree for the exchanged products agree after reading backwards. -/
theorem IsAssociated.of_swap {C U P : Net} {τ : Net.TensorProduct A B T}
    {σ : Net.TensorProduct B C U} {π : Net.TensorProduct U A P} {π' : Net.TensorProduct C T P}
    (h : σ.swap.IsAssociated τ.swap π π') : τ.IsAssociated σ π'.swap π.swap := fun I =>
  ⟨fun x a p ha hp => by
    obtain ⟨q, hq⟩ := (π.bijective I).2 (rightFactor _ x)
    have h' := (h I).2.2 x q a hq ((τ.swap_iso_eq_rightFactor_iff).2 ha)
    obtain rfl : p = q := (π'.bijective I).1
      (((π'.swap_iso_eq_leftFactor_iff).1 hp).trans h'.symm)
    exact (π.swap_iso_eq_leftFactor_iff).2 hq,
  fun y a p b ha hp hb => by
    obtain ⟨q, hq⟩ := (π.bijective I).2 (leftFactor _ b)
    have h' := (h I).2.1 y b q a ((σ.swap_iso_eq_rightFactor_iff).2 hb) hq
      ((τ.swap_iso_eq_leftFactor_iff).2 ha)
    obtain rfl : p = q := (π'.bijective I).1
      (((π'.swap_iso_eq_leftFactor_iff).1 hp).trans h'.symm)
    exact (π.swap_iso_eq_rightFactor_iff).2 hq,
  fun z p b hp hb => by
    obtain ⟨q, hq⟩ := (π.bijective I).2 (leftFactor _ b)
    have h' := (h I).1 z b q ((σ.swap_iso_eq_leftFactor_iff).2 hb) hq
    obtain rfl : p = q := (π'.bijective I).1
      (((π'.swap_iso_eq_rightFactor_iff).1 hp).trans h'.symm)
    exact (π.swap_iso_eq_rightFactor_iff).2 hq⟩

end Net.TensorProduct

namespace BicolouredNet.TensorProduct

variable {A A' B B' P Q : Net} {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
  {D : BicolouredNet A B} {E : BicolouredNet A' B'} {F : BicolouredNet P Q}

/-- The tensor product of defects with the factors exchanged. -/
def swap (t : BicolouredNet.TensorProduct τ σ D E F) :
    BicolouredNet.TensorProduct τ.swap σ.swap E D F where
  iso I := (exchangeHom (D.alg I).alg (E.alg I).alg).comp (t.iso I)
  bijective I := (bijective_exchangeHom _ _).comp (t.bijective I)
  map_left f z x h := exchangeHom_eq_leftFactor_iff.2
    (t.map_right f z x (exchangeHom_eq_leftFactor_iff.1 h))
  map_right f z y h := exchangeHom_eq_rightFactor_iff.2
    (t.map_left f z y (exchangeHom_eq_rightFactor_iff.1 h))
  white_left g z x h := exchangeHom_eq_leftFactor_iff.2
    (t.white_right g z x (exchangeHom_eq_leftFactor_iff.1 h))
  white_right g z y h := exchangeHom_eq_rightFactor_iff.2
    (t.white_left g z y (exchangeHom_eq_rightFactor_iff.1 h))
  black_left g z x h := exchangeHom_eq_leftFactor_iff.2
    (t.black_right g z x (exchangeHom_eq_leftFactor_iff.1 h))
  black_right g z y h := exchangeHom_eq_rightFactor_iff.2
    (t.black_left g z y (exchangeHom_eq_rightFactor_iff.1 h))

end BicolouredNet.TensorProduct

namespace Net

variable {A B T T' : Net} {τ : TensorProduct A B T} {τ' : TensorProduct B A T'}
  {r : BicolouredNet T trivial} {s : BicolouredNet trivial T'}

/-- **The second zigzag is the first, read backwards.** -/
theorem SatisfiesZigzag.of_swap (h : SatisfiesZigzag τ.swap τ'.swap r s) :
    SatisfiesZigzag' τ τ' r s := by
  obtain ⟨P, ρ, κ, π, π', X, Y, tX, tY, F, φ, H, hρ, hκ, hass, hF, hH⟩ := h
  exact ⟨P, ρ.swap, κ.swap, π'.swap, π.swap, X, Y, tX.swap, tY.swap, F, φ, H,
    fun I x => ρ.swap_iso_eq_rightFactor_iff.2 (hρ I x),
    fun I x => κ.swap_iso_eq_leftFactor_iff.2 (hκ I x),
    TensorProduct.IsAssociated.of_swap hass, hF, hH⟩

end Net

end ConformalNet
