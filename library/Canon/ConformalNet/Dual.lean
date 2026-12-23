/-
Tensor products of defects and duality of nets.
-/
import Canon.ConformalNet.Duality

/-!
# Duality of nets

An evaluation defect from `A ⊗ B` to the trivial net and a coevaluation defect from the trivial
net to `B ⊗ A` make `B` a dual of `A` when their two zigzag composites are defects equivalent to
the identity defects of `A` and of `B`. The zigzags are fusions, over the threefold tensor
products, of tensor products of these defects with identity defects.

## Main definitions

* `ConformalNet.BicolouredNet.TensorProduct`: the tensor product of two defects.
* `ConformalNet.Sector.IsInvertible`: invertible sectors.
* `ConformalNet.Net.IsDuality`: the two duality equations.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- `F` is the tensor product of the defects `D` and `E`, taken objectwise: identifications of
`F(I)` with `D(I) ⊗̄ E(I)` under which the maps of all three kinds of embeddings are those of `D`
on the first factor and those of `E` on the second.

See more: bdh-conformal-nets-iv p.8
Convention: white and black intervals carry given tensor products of the nets; the product is determined up to a unique isomorphism, so it is a relation, not a choice of spaces; the three are taken as functors, and that the product of defects is a defect is not asked. -/
structure BicolouredNet.TensorProduct {A A' B B' P Q : Net} (τ : Net.TensorProduct A A' P)
    (σ : Net.TensorProduct B B' Q) (D : BicolouredNet A B) (E : BicolouredNet A' B')
    (F : BicolouredNet P Q) where
  /-- The identification. -/
  iso : ∀ I, NormalStarAlgHom (F.alg I).alg (spatialTensor (D.alg I).alg (E.alg I).alg)
  /-- It is bijective. -/
  bijective : ∀ I, Function.Bijective (iso I).toStarAlgHom
  /-- Naturality on the first factor. -/
  map_left : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) z x, iso I z = leftFactor _ x →
    iso J (F.map f z) = leftFactor _ (D.map f x)
  /-- Naturality on the second factor. -/
  map_right : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) z y, iso I z = rightFactor _ y →
    iso J (F.map f z) = rightFactor _ (E.map f y)
  /-- A white interval, on the first factor. -/
  white_left : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I) z x,
    τ.iso K z = leftFactor _ x → iso I (F.white g z) = leftFactor _ (D.white g x)
  /-- A white interval, on the second factor. -/
  white_right : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I) z y,
    τ.iso K z = rightFactor _ y → iso I (F.white g z) = rightFactor _ (E.white g y)
  /-- A black interval, on the first factor. -/
  black_left : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I) z x,
    σ.iso K z = leftFactor _ x → iso I (F.black g z) = leftFactor _ (D.black g x)
  /-- A black interval, on the second factor. -/
  black_right : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I) z y,
    σ.iso K z = rightFactor _ y → iso I (F.black g z) = rightFactor _ (E.black g y)

/-- A sector is invertible when some sector in the opposite direction gives vacuum sectors under
vertical fusion on either side.

See more: bdh-conformal-nets-iv p.16 -/
def Sector.IsInvertible {A B : Net} {D E : BicolouredNet A B} (H : Sector D E) : Prop :=
  ∃ (K : Sector E D) (V : Sector D D) (W : Sector E E),
    (Sector.IsVerticalFusion H K V ∧ V.IsVacuum) ∧ Sector.IsVerticalFusion K H W ∧ W.IsVacuum

namespace Net

variable {A B C AB BA BC ABC : Net}

/-- The two ways `ABC` is the tensor product of `A`, `B` and `C`, with the first two or with the
last two of them taken together, agree on each of the three factors. -/
def TensorProduct.IsAssociated (τ : TensorProduct A B AB) (σ : TensorProduct B C BC)
    (firstTwo : TensorProduct AB C ABC) (lastTwo : TensorProduct A BC ABC) : Prop :=
  ∀ I,
    (∀ x a p, τ.iso I a = leftFactor _ x → firstTwo.iso I p = leftFactor _ a →
      lastTwo.iso I p = leftFactor _ x) ∧
    (∀ y a p b, τ.iso I a = rightFactor _ y → firstTwo.iso I p = leftFactor _ a →
      σ.iso I b = leftFactor _ y → lastTwo.iso I p = rightFactor _ b) ∧
    ∀ z p b, firstTwo.iso I p = rightFactor _ z → σ.iso I b = rightFactor _ z →
      lastTwo.iso I p = rightFactor _ b

/-- The zigzag at `A`: the fusion of `1 ⊗ s`, from `A` to `A ⊗ (B ⊗ A)`, with `r ⊗ 1`, from
`(A ⊗ B) ⊗ A` to `A`, is a defect equivalent to the identity. -/
def SatisfiesZigzag (τ : TensorProduct A B AB) (σ : TensorProduct B A BA)
    (r : BicolouredNet AB trivial) (s : BicolouredNet trivial BA) : Prop :=
  ∃ (ABA : Net) (unitRight : TensorProduct A trivial A) (unitLeft : TensorProduct trivial A A)
    (firstTwo : TensorProduct AB A ABA) (lastTwo : TensorProduct A BA ABA)
    (X : BicolouredNet A ABA) (Y : BicolouredNet ABA A)
    (_ : BicolouredNet.TensorProduct unitRight lastTwo (BicolouredNet.identity A) s X)
    (_ : BicolouredNet.TensorProduct firstTwo unitLeft r (BicolouredNet.identity A) Y)
    (F : BicolouredNet A A) (_ : BicolouredNet.Fusion X Y F)
    (H : Sector F (BicolouredNet.identity A)),
    (∀ I x, unitRight.iso I x = leftFactor _ x) ∧ (∀ I x, unitLeft.iso I x = rightFactor _ x) ∧
      τ.IsAssociated σ firstTwo lastTwo ∧ F.IsDefect ∧ H.IsInvertible

/-- The zigzag at `B`: the fusion of `s ⊗ 1`, from `B` to `(B ⊗ A) ⊗ B`, with `1 ⊗ r`, from
`B ⊗ (A ⊗ B)` to `B`, is a defect equivalent to the identity. -/
def SatisfiesZigzag' (τ : TensorProduct A B AB) (σ : TensorProduct B A BA)
    (r : BicolouredNet AB trivial) (s : BicolouredNet trivial BA) : Prop :=
  ∃ (BAB : Net) (unitLeft : TensorProduct trivial B B) (unitRight : TensorProduct B trivial B)
    (firstTwo : TensorProduct BA B BAB) (lastTwo : TensorProduct B AB BAB)
    (X : BicolouredNet B BAB) (Y : BicolouredNet BAB B)
    (_ : BicolouredNet.TensorProduct unitLeft firstTwo s (BicolouredNet.identity B) X)
    (_ : BicolouredNet.TensorProduct lastTwo unitRight (BicolouredNet.identity B) r Y)
    (F : BicolouredNet B B) (_ : BicolouredNet.Fusion X Y F)
    (H : Sector F (BicolouredNet.identity B)),
    (∀ I x, unitLeft.iso I x = rightFactor _ x) ∧ (∀ I x, unitRight.iso I x = leftFactor _ x) ∧
      σ.IsAssociated τ firstTwo lastTwo ∧ F.IsDefect ∧ H.IsInvertible

/-- The counit `r`, from `A ⊗ B` to the trivial net, and the unit `s`, from the trivial net to
`B ⊗ A`, exhibit `B` as the right dual of `A`: they are defects, and both zigzags are defects
equivalent to identity defects, by invertible sectors.

See more: bdh-conformal-nets-v p.32
See more: bdh-conformal-nets-v p.5
Convention: the net tensored with the trivial one is itself, by `x ↦ x ⊗ 1`, `y ↦ 1 ⊗ y`; threefold products are bracketed compatibly; the nets need not be finite. -/
def IsDuality (τ : TensorProduct A B AB) (σ : TensorProduct B A BA)
    (r : BicolouredNet AB trivial) (s : BicolouredNet trivial BA) : Prop :=
  SatisfiesZigzag τ σ r s ∧ SatisfiesZigzag' τ σ r s ∧ r.IsDefect ∧ s.IsDefect

end Net

end ConformalNet
