import Canon.AlgebraicGeometry.RanSpace.FactorizationAlgebra

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.CommFactorizationAlgebra
variable {k : Type u} [CommRing k] {P : Type u} [DecidableEq P]

/-- The *augmentation ideal* (factorization ideal) of a morphism `ε : A ⟶ B` of commutative
factorization algebras over the discrete Ran space of `P`: at a finite set `S`, the product over
the points `x ∈ S` of the images of the point ideals `ker(ε_{x} : A_{x} → B_{x})` under the
unital maps `A_{x} → A_S`. Over a field and for `A_S = ⨂_{x ∈ S} A_{x}` this is the image of
`⨂_{x ∈ S} ker ε_{x}`, the non-unital factorization algebra attached to the chiral algebra
`ker ε`; at `S = ∅` it is the whole of `A_∅ = k` (the empty product).
See more: Gaitsgory, The contractibility of the space of rational maps, §5.4.2, unnumbered.
Catalogue: rt-con-factorization-algebra-augmentation-ideal-cohomology-bg. -/
noncomputable def augmentationIdeal {A B : CommFactorizationAlgebra k P} (ε : A ⟶ B)
    (S : Finset P) : Ideal (A.toFunctor.obj S) :=
  ∏ x ∈ S.attach, Ideal.map
    (A.toFunctor.map (homOfLE (Finset.singleton_subset_iff.2 x.2))).hom
    (RingHom.ker (NatTrans.app ε {x.1}).hom)

variable (P) in
/-- The factorization algebra `Ā` of the augmentation ideal of `A = p_X^!(H)`, for `H = H^•(BG)`
with the augmentation `ε : H → k` given by the unit point `pt → BG`: inside
`A_S = ⨂_{x ∈ S} H` (the factorization envelope of the constant family `H`), the ideal
`Ā_S = ⨂_{x ∈ S} ker ε`, the augmentation ideal of the morphism `p_X^!(ε) : A → p_X^!(k)`.
See more: Gaitsgory, The contractibility of the space of rational maps, §5.4.2, unnumbered.
Catalogue: rt-con-factorization-algebra-augmentation-ideal-cohomology-bg. -/
noncomputable def pullbackAugmentationIdeal {H : CommAlgCat.{u} k} (ε : H ⟶ CommAlgCat.of k k)
    (S : Finset P) : Ideal ((factorizationEnvelopeObj fun _ : P => H).toFunctor.obj S) :=
  augmentationIdeal (A := factorizationEnvelopeObj fun _ : P => H)
    (B := factorizationEnvelopeObj fun _ : P => CommAlgCat.of k k)
    ((factorizationEnvelope k P).map fun _ => ε) S

end AlgebraicGeometry.CommFactorizationAlgebra
