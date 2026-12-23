import Canon.BMW.TangleAlgebra.Statements
import Canon.Lemmas.BMW.TangleInjective
import Canon.Lemmas.BMW.TangleSurjective
import Canon.Lemmas.FurtherNotions.UndirectedTangle.KauffmanRelations

/-!
# The theorem of Morton and Wassermann: proof
-/

open FurtherNotions

namespace BWMAlgebra

/-- Route: Goodman and Hauschild state the result without proof, citing Morton and Wassermann
(their reference [10]).  Framed tangles in a box are their diagrams up to framed Turaev moves, and
in the Kauffman tangle algebra curls are scalars, so the algebra of framed tangles is the algebra of
diagrams up to regular isotopy (`FurtherNotions.FramedTangleAlgebra.diagramEquiv`).  The defining
relations hold between diagrams, giving the homomorphism (`BWMAlgebra.toTangle`, from
`BWMAlgebra.relations_tangle`), which is determined by the values on the generators
(`BWMAlgebra.algHom_ext`).  It is onto because the crossings and the cups over caps generate the
tangle algebra when `δ` is a unit (`BWMAlgebra.toTangle_surjective`: a sliced diagram is widened to
constant width and closed again).  It is one-to-one (`BWMAlgebra.toTangle_injective`): the normal
words span (`BWMAlgebra.span_normalWord_eq_top`), the state sums of the odd orthogonal braiding data
represent the tangle algebra (`BMW.Datum.exists_tangleRep`), their tensor representations are
faithful on the algebra of Birman and Wenzl (`BMW.rep_injective_of_real`), there the normal words
are independent (`BMWAlgebraB.linearIndependent_normalWord`, from the Gram matrix of the Markov form
of Kauffman's polynomial, which exists by `LinkPoly.exists_isKauffmanLambda`), and these parameters
separate the generic ring (`BWMAlgebra.GenericRing.eq_zero_of_forall_point`).  Departures: Morton
and Wassermann show a basis of descending tangles with connectors independent by means of the
Kauffman polynomial; here that polynomial gives the independence of normal words in the algebra of
generators and relations, and the passage to tangles is by evaluations at quantum orthogonal
parameters.  Turaev's existence proof for the polynomial by orthogonal `R`-matrices is not used, but
one by induction on the crossings.  Their spanning set comes from a double induction, over all
strands and over those that run through, with Artin's presentation of the braid group and positive
permutation braids; here one induction over the strands puts every product of generators into normal
form (`BMWAlgebraB.IsFamily.mem_leftSpan_sup_rightSpan`). -/
theorem mortonWassermann_bijective_proved (n : ℕ) (_hn : 1 ≤ n) :
    ∃ f : BWMAlgebra GenericRing GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z n
        →ₐ[GenericRing]
          FramedTangleAlgebra GenericRing GenericRing.lam (GenericRing.delta : GenericRing)
            GenericRing.z n,
      (∀ i, f (g GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z i) =
          FramedTangleAlgebra.G GenericRing.lam (GenericRing.delta : GenericRing)
            GenericRing.z i ∧
        f (e GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z i) =
          FramedTangleAlgebra.E GenericRing.lam (GenericRing.delta : GenericRing)
            GenericRing.z i) ∧
      Function.Bijective f ∧
      ∀ f', (∀ i, f' (g GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z i) =
          FramedTangleAlgebra.G GenericRing.lam (GenericRing.delta : GenericRing)
            GenericRing.z i ∧
        f' (e GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z i) =
          FramedTangleAlgebra.E GenericRing.lam (GenericRing.delta : GenericRing)
            GenericRing.z i) → f' = f := by
  let Φ := FramedTangleAlgebra.diagramEquiv GenericRing.lam (GenericRing.delta : GenericRing)
    GenericRing.z (n := n)
  let f := Φ.symm.toAlgHom.comp
    (toTangle GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z n)
  have hg : ∀ i, f (g GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z i) =
      FramedTangleAlgebra.G GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z i :=
    fun i => Φ.symm_apply_eq.2
      ((toTangle_g _ _ _ n i).trans (FramedTangleAlgebra.diagramEquiv_G _ _ _ i).symm)
  have he : ∀ i, f (e GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z i) =
      FramedTangleAlgebra.E GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z i :=
    fun i => Φ.symm_apply_eq.2
      ((toTangle_e _ _ _ n i).trans (FramedTangleAlgebra.diagramEquiv_E _ _ _ i).symm)
  exact ⟨f, fun i => ⟨hg i, he i⟩, Φ.symm.bijective.comp
    ⟨toTangle_injective n, toTangle_surjective _ _ _ n GenericRing.delta.isUnit⟩, fun f' hf' =>
      algHom_ext (fun i => (hf' i).1.trans (hg i).symm) fun i => (hf' i).2.trans (he i).symm⟩

end BWMAlgebra
