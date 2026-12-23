/-
Quasi-bialgebras and quasi-Hopf algebras: associators, antipodes, twists and twist
equivalence.
-/
import Canon.Hopf.TwistedQuasiBialgebra
import Canon.Lemmas.Hopf.TensorLegs

/-!
# Quasi-bialgebras and quasi-Hopf algebras

A quasi-bialgebra over a commutative ring `k` is an algebra `H` with a comultiplication
`Δ : H → H ⊗ H` and a counit `ε : H → k`, both algebra maps, where `Δ` is coassociative
only up to conjugation by an invertible element `Φ` of `H ⊗ H ⊗ H`, the associator. The
category of modules over a quasi-bialgebra is monoidal, with associativity constraint the
action of `Φ`.

Triple and fourfold tensor powers are bracketed to the left, `(H ⊗ H) ⊗ H` and
`((H ⊗ H) ⊗ H) ⊗ H`; maps that naturally land in another bracketing are followed by the
reassociation isomorphism.

## Main definitions

* `Hopf.QuasiBialgebra k H`: comultiplication, counit and associator on the algebra `H`.
* `Hopf.QuasiBialgebra.IsHom`: an algebra map that preserves the three.
* `Hopf.QuasiBialgebra.IsAntipode`, `Hopf.QuasiBialgebra.IsQuasiHopf`: antipodes
  `(S, α, β)`, and quasi-bialgebras that have one with `S` bijective.
* `Hopf.QuasiBialgebra.IsTwist`, `Hopf.QuasiBialgebra.IsTwistBy`,
  `Hopf.QuasiBialgebra.IsTwistEquivalent`: twists `J`, also for a completed tensor product, the
  twisted quasi-bialgebra `H^J` as a relation, and twist equivalence up to isomorphism, also for
  quasi-bialgebras for a completed tensor product.
-/

open TensorProduct

namespace Hopf

universe u v w

/-- A quasi-bialgebra structure on a `k`-algebra `H`: algebra maps `Δ : H → H ⊗ H` (the
comultiplication) and `ε : H → k` (the counit) and an invertible element `Φ` of
`H ⊗ H ⊗ H` (the associator) such that `(id ⊗ Δ)(Δ h) = Φ (Δ ⊗ id)(Δ h) Φ⁻¹` for all `h`,
`(id ⊗ id ⊗ Δ)(Φ) (Δ ⊗ id ⊗ id)(Φ) = (1 ⊗ Φ) (id ⊗ Δ ⊗ id)(Φ) (Φ ⊗ 1)`,
`(ε ⊗ id)(Δ h) = h = (id ⊗ ε)(Δ h)` and `(id ⊗ ε ⊗ id)(Φ) = 1 ⊗ 1`.

A bialgebra is the case `Φ = 1`.

See more: egno-tensor-categories p.128 -/
structure QuasiBialgebra (k : Type u) (H : Type v) [CommRing k] [Ring H] [Algebra k H] where
  /-- The comultiplication `Δ`. -/
  comul : AlgHom k H (H ⊗[k] H)
  /-- The counit `ε`. -/
  counit : AlgHom k H k
  /-- The associator `Φ`, an invertible element of `(H ⊗ H) ⊗ H`. -/
  associator : Units ((H ⊗[k] H) ⊗[k] H)
  /-- Quasi-coassociativity: `(id ⊗ Δ)(Δ h) Φ = Φ (Δ ⊗ id)(Δ h)`. -/
  comul_associator : ∀ h : H, comulLast H comul (comul h) * associator.val =
    associator.val * Algebra.TensorProduct.map comul (AlgHom.id k H) (comul h)
  /-- The pentagon identity
  `(id ⊗ id ⊗ Δ)(Φ) (Δ ⊗ id ⊗ id)(Φ) = (1 ⊗ Φ) (id ⊗ Δ ⊗ id)(Φ) (Φ ⊗ 1)`. -/
  pentagon : comulLast (H ⊗[k] H) comul associator.val *
      Algebra.TensorProduct.map (Algebra.TensorProduct.map comul (AlgHom.id k H))
        (AlgHom.id k H) associator.val =
    Algebra.TensorProduct.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
        (AlgHom.id k H) associator.val *
      Algebra.TensorProduct.map (comulLast H comul) (AlgHom.id k H) associator.val *
      associator.val ⊗ₜ[k] (1 : H)
  /-- Left counit law: `(ε ⊗ id)(Δ h) = h`. -/
  counit_comul : ∀ h : H, Algebra.TensorProduct.lid k H
    (Algebra.TensorProduct.map counit (AlgHom.id k H) (comul h)) = h
  /-- Right counit law: `(id ⊗ ε)(Δ h) = h`. -/
  comul_counit : ∀ h : H, Algebra.TensorProduct.rid k k H
    (Algebra.TensorProduct.map (AlgHom.id k H) counit (comul h)) = h
  /-- Normalisation of the associator: `(id ⊗ ε ⊗ id)(Φ) = 1 ⊗ 1`. -/
  counit_associator : Algebra.TensorProduct.map
    ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) counit)) (AlgHom.id k H) associator.val = 1

namespace QuasiBialgebra

variable {k : Type u} {H : Type v} {H' : Type w} [CommRing k] [Ring H] [Algebra k H]
  [Ring H'] [Algebra k H']

/-- An algebra map `f : H → H'` is a homomorphism of quasi-bialgebras when it preserves the
comultiplication, `Δ' (f x) = (f ⊗ f)(Δ x)`, the counit, `ε' (f x) = ε x`, and the
associator, `(f ⊗ f ⊗ f)(Φ) = Φ'`.

See more: egno-tensor-categories p.128 -/
def IsHom (Q : QuasiBialgebra k H) (Q' : QuasiBialgebra k H') (f : AlgHom k H H') : Prop :=
  (∀ x : H, Q'.comul (f x) = Algebra.TensorProduct.map f f (Q.comul x)) ∧
  (∀ x : H, Q'.counit (f x) = Q.counit x) ∧
  Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f Q.associator.val =
    Q'.associator.val

/-- An antipode of a quasi-bialgebra: a linear map `S : H → H` with `S 1 = 1` and
`S (a * b) = S b * S a`, and elements `α`, `β` of `H`, such that for `Δ a = ∑ a₁ ⊗ a₂`,
`Φ = ∑ Φ¹ ⊗ Φ² ⊗ Φ³` and `Φ⁻¹ = ∑ Φ̄¹ ⊗ Φ̄² ⊗ Φ̄³`:
`∑ S a₁ * α * a₂ = ε a • α`, `∑ a₁ * β * S a₂ = ε a • β`,
`∑ Φ¹ * β * S Φ² * α * Φ³ = 1` and `∑ S Φ̄¹ * α * Φ̄² * β * S Φ̄³ = 1`.

See more: egno-tensor-categories p.130 -/
def IsAntipode (Q : QuasiBialgebra k H) (S : H →ₗ[k] H) (α β : H) : Prop :=
  S 1 = 1 ∧ (∀ a b : H, S (a * b) = S b * S a) ∧
  (∀ a : H, mulInsertTwo S α LinearMap.id (Q.comul a) = Q.counit a • α) ∧
  (∀ a : H, mulInsertTwo LinearMap.id β S (Q.comul a) = Q.counit a • β) ∧
  mulInsertThree LinearMap.id β S α LinearMap.id Q.associator.val = 1 ∧
  mulInsertThree S α LinearMap.id β S Q.associator⁻¹.val = 1

/-- A quasi-bialgebra is a quasi-Hopf algebra when it has an antipode `(S, α, β)` whose
map `S` is bijective.

See more: egno-tensor-categories p.130 -/
def IsQuasiHopf (Q : QuasiBialgebra k H) : Prop :=
  ∃ (S : H →ₗ[k] H) (α β : H), Q.IsAntipode S α β ∧ Function.Bijective S

/-- A condition on the invertible elements of the tensor square of a quasi-bialgebra with
underlying algebra `H`, for the algebraic and for the completed tensor products: a condition on `Q`
and `J` for the quasi-bialgebras `Q` over `k` and the invertible elements `J` of `H ⊗ H`, and one
on `ε` and `J` for the counits `ε : H → k` and the invertible elements `J` of the tensor product
`H ⊗̂ H` completed at an ideal `I` of `k`. -/
def SquareCondition (k : Type u) (H : Type v) [CommRing k] [Ring H] [Algebra k H] :
    Type (max u v) :=
  (QuasiBialgebra k H → (H ⊗[k] H)ˣ → Prop) ×
    ∀ I : Ideal k, (H →ₐ[k] k) → (AdicAlgebra.completion I (H ⊗[k] H))ˣ → Prop

/-- For a quasi-bialgebra `Q` over `k` the condition `P` is written `P Q J`. -/
instance SquareCondition.coeFun :
    CoeFun (SquareCondition k H) fun _ => QuasiBialgebra k H → (H ⊗[k] H)ˣ → Prop :=
  ⟨Prod.fst⟩

/-- For the counit `ε` of a quasi-bialgebra for a completed tensor product the condition `P` is
written `P.completed ε J`. -/
def SquareCondition.completed (P : SquareCondition k H) {I : Ideal k} (ε : H →ₐ[k] k)
    (J : (AdicAlgebra.completion I (H ⊗[k] H))ˣ) : Prop :=
  P.2 I ε J

/-- A twist for a quasi-bialgebra `H` with counit `ε`: an invertible element `J` of `H ⊗ H` with
`(ε ⊗ id)(J) = 1` and `(id ⊗ ε)(J) = 1`, where `⊗` is the tensor product for which `H` is a
quasi-bialgebra.

For a quasi-bialgebra `Q` over `k` this is the algebraic tensor product, and the condition is
written `Q.IsTwist J`. For a topological quasi-bialgebra over `k = K⟦ℏ⟧` it is the `ℏ`-adically
completed one, and the condition is written `IsTwist.completed ε J`: then `J` need not be a finite
sum of tensors, and the two equations hold in the completion of `H`. More generally the tensor
product may be completed at an ideal `I` of `k`.

Convention: the source has a field `k` and the tensor product over `k`; here `k` is a commutative ring, and the tensor product may be completed at an ideal of `k`, such as `(ℏ)` in `K⟦ℏ⟧`; for a completed tensor product only the counit of the quasi-bialgebra is given, the one part of it that the condition uses.

See more: egno-tensor-categories p.128 -/
def IsTwist : SquareCondition k H where
  fst Q J :=
    Algebra.TensorProduct.lid k H
      (Algebra.TensorProduct.map Q.counit (AlgHom.id k H) J.val) = 1 ∧
    Algebra.TensorProduct.rid k k H
      (Algebra.TensorProduct.map (AlgHom.id k H) Q.counit J.val) = 1
  snd I ε J :=
    AdicAlgebra.map I ((Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.map ε (AlgHom.id k H))) J.val = 1 ∧
    AdicAlgebra.map I ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) ε)) J.val = 1

/-- The twisted associator
`Φ^J = (1 ⊗ J)⁻¹ * (id ⊗ Δ)(J)⁻¹ * Φ * (Δ ⊗ id)(J) * (J ⊗ 1)`. -/
def twistAssociator (Q : QuasiBialgebra k H) (J : Units (H ⊗[k] H)) :
    Units ((H ⊗[k] H) ⊗[k] H) :=
  (Units.map (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)).toMonoidHom J)⁻¹ *
    (Units.map (comulLast H Q.comul).toMonoidHom J)⁻¹ * Q.associator *
    Units.map (Algebra.TensorProduct.map Q.comul (AlgHom.id k H)).toMonoidHom J *
    Units.map (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).toMonoidHom J

/-- `Q'` is the twist `H^J` of the quasi-bialgebra `Q` by `J`: the element `J` is a twist
for `Q`, and `Q'` is the quasi-bialgebra on the same algebra with the same counit, the
comultiplication `Δ^J x = J⁻¹ * Δ x * J` and the associator
`Φ^J = (1 ⊗ J)⁻¹ * (id ⊗ Δ)(J)⁻¹ * Φ * (Δ ⊗ id)(J) * (J ⊗ 1)`.

See more: egno-tensor-categories p.128 -/
def IsTwistBy (Q : QuasiBialgebra k H) (J : Units (H ⊗[k] H)) (Q' : QuasiBialgebra k H) :
    Prop :=
  Q.IsTwist J ∧ Q'.counit = Q.counit ∧
  (∀ x : H, Q'.comul x = J⁻¹.val * Q.comul x * J.val) ∧
  Q'.associator = Q.twistAssociator J

/-- A relation between the quasi-bialgebras with underlying algebra `H` and those with underlying
algebra `H'`, for the algebraic and for the completed tensor products: a relation between the
quasi-bialgebras over `k`, and for each ideal `I` of `k` one between the quasi-bialgebras for the
tensor product completed at `I`. -/
def PairRelation (k : Type u) (H : Type v) (H' : Type w) [CommRing k] [Ring H] [Algebra k H]
    [Ring H'] [Algebra k H'] : Type (max u v w) :=
  (QuasiBialgebra k H → QuasiBialgebra k H' → Prop) ×
    ∀ I : Ideal k, AdicQuasiBialgebra I H → AdicQuasiBialgebra I H' → Prop

/-- For quasi-bialgebras `Q` and `Q'` over `k` the relation `R` is written `R Q Q'`. -/
instance PairRelation.coeFun :
    CoeFun (PairRelation k H H') fun _ => QuasiBialgebra k H → QuasiBialgebra k H' → Prop :=
  ⟨Prod.fst⟩

/-- For quasi-bialgebras `Q` and `Q'` for a completed tensor product the relation `R` is written
`R.completed Q Q'`. -/
def PairRelation.completed (R : PairRelation k H H') {I : Ideal k} (Q : AdicQuasiBialgebra I H)
    (Q' : AdicQuasiBialgebra I H') : Prop :=
  R.2 I Q Q'

/-- Two quasi-bialgebras for the same tensor product are twist equivalent when the second is
isomorphic, as a quasi-bialgebra, to a twist `H^J` of the first.

For quasi-bialgebras `Q` and `Q'` over `k` the tensor product is the algebraic one, and the relation
is written `Q.IsTwistEquivalent Q'`. For topological quasi-bialgebras over `k = K⟦ℏ⟧` it is the
`ℏ`-adically completed one, and the relation is written `IsTwistEquivalent.completed Q Q'`: then the
comultiplications, the associators and the twist `J` need not be finite sums of tensors. More
generally the tensor product may be completed at an ideal `I` of `k`.

Convention: twist equivalence is taken up to isomorphism of quasi-bialgebras, as in the source's classification statements (Corollary 9.14.6, p.331); the twist itself keeps the algebra fixed; `k` is a commutative ring instead of a field, and the tensor product over `k` may be completed at an ideal of `k`.

See more: egno-tensor-categories p.128 -/
def IsTwistEquivalent : PairRelation k H H' where
  fst Q Q' := ∃ (J : Units (H ⊗[k] H)) (QJ : QuasiBialgebra k H) (e : H ≃ₐ[k] H'),
    Q.IsTwistBy J QJ ∧ QJ.IsHom Q' e.toAlgHom
  snd I Q Q' := ∃ (J : (AdicAlgebra.completion I (H ⊗[k] H))ˣ) (QJ : AdicQuasiBialgebra I H)
      (e : H ≃ₐ[k] H'),
    Q.IsTwistedBy J QJ.comul QJ.associator.val ∧ QJ.counit = Q.counit ∧
    (∀ x : H, Q'.comul (e x) =
      AdicAlgebra.map I (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) (QJ.comul x)) ∧
    (∀ x : H, Q'.counit (e x) = QJ.counit x) ∧
    AdicAlgebra.map I (Algebra.TensorProduct.map
      (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) e.toAlgHom) QJ.associator.val =
        Q'.associator.val

end QuasiBialgebra

end Hopf
