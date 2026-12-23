import Canon.Lemmas.Braid.DiscMotion.BraidHom
import Canon.Lemmas.Braid.DiscMotion.BraidRelation
import Canon.Lemmas.Braid.DiscMotion.Generation

/-!
# The Artin braid group maps onto the braid group of the punctured disc

The classes of the half twists `σ_1, …, σ_{n-1}` in the braid group of the disc with its `n`
standard punctures satisfy the braid relations and generate the group; hence there is a
surjective homomorphism from the Artin braid group that sends each generator to the class of
the corresponding half twist.

The two inputs are the homotopy between the two threefold products of rotation paths
(`Braid.rotPath_braid_homotopic`) and the fact that every path between standard
configurations is a product of rotation paths (`Braid.isRotWord_of_path`); the passage from
paths of configurations to classes of homeomorphisms is
`Braid.exists_braidGroup_hom_surjective_of`.

## Main results

* `Braid.mk_halfTwist_braid`: the braid relation between the classes of neighbouring half
  twists.
* `Braid.exists_braidGroup_hom_surjective`: the surjection from the Artin braid group.
-/

namespace Braid

/-- **The braid relation for half twists.**  In the braid group of the disc with its standard
punctures, the classes of the half twists about two neighbouring pairs of punctures satisfy
`σ_i σ_j σ_i = σ_j σ_i σ_j`. -/
theorem mk_halfTwist_braid (n : ℕ) (i j : Fin (n - 1)) (hij : i.val + 1 = j.val) :
    (QuotientGroup.mk (halfTwist n i) * QuotientGroup.mk (halfTwist n j) *
        QuotientGroup.mk (halfTwist n i) : ↥(discHomeoGroup (standardPunctures n)) ⧸
          Homeomorph.isotopicToOne (discHomeoGroup (standardPunctures n))) =
      QuotientGroup.mk (halfTwist n j) * QuotientGroup.mk (halfTwist n i) *
        QuotientGroup.mk (halfTwist n j) :=
  mk_halfTwist_braid_of_homotopic n i j 1 (stdConf_adjSwap_braid n i j hij 1)
    (rotPath_braid_homotopic n i j hij true 1 (stdConf_adjSwap_braid n i j hij 1))

/-- **The Artin braid group maps onto the braid group of the disc.**  There is a surjective
homomorphism from the Artin braid group on `n` strands to the braid group of the disc with its
`n` standard punctures which sends the generator `σ i` to the class of the half twist about
the `i`-th and the next puncture. -/
theorem exists_braidGroup_hom_surjective (n : ℕ) :
    ∃ f : BraidGroup n →* DiscBraidGroup (standardPunctures n),
      Function.Surjective f ∧ ∀ i, f (BraidGroup.σ i) = QuotientGroup.mk (halfTwist n i) :=
  exists_braidGroup_hom_surjective_of (isRotWord_of_path n) (mk_halfTwist_braid n)

end Braid
