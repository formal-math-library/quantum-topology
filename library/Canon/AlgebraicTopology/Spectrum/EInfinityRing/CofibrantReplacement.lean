import Canon.Lemmas.ComplementaryLemmas.EInfinityRing.InitialFilledRing
import Canon.Lemmas.ComplementaryLemmas.EInfinityRing.PathComponents

/-!
# Functorial cofibrant replacement of `E∞` ring spaces

Strict maps `A → B` of `E∞` ring spaces are not the points of the mapping space `Map(A, B)` of the
`∞`-category of `E∞`-rings: replacing `B` by an equivalent ring can change whether there are any.
The points of `Map(A, B)` are the strict maps `Q A → B`, for a cofibrant `E∞` ring space `Q A`
equivalent to `A`.

## Main definitions

* `ComplementaryLemmas.EInfinityRing.cofibrantReplacement`: the map `Q A → A`, with chosen lifts of cubes.
* `ComplementaryLemmas.EInfinityRing.cofibrantReplacementMap`: the map `Q A → Q B` induced by `A → B`.
* `ComplementaryLemmas.EInfinityRing.FilledRing.pi0Ring`: the ring `π₀ A`, read as the ring `π₀ (Q A)`.
-/

universe u

open CategoryTheory.Limits

noncomputable section

namespace ComplementaryLemmas.EInfinityRing

variable {P : Operad.EInfinityPair.{u}} {A B : EInfinityRingSpace P}

variable (A) in
/-- The *cofibrant replacement* `Q A → A` of an `E∞` ring space `A`: the initial one among the maps
`E → A` of `E∞` ring spaces with chosen lifts of cubes. It is a weak equivalence, and maps from
`Q A` lift along every map of `E∞` ring spaces that lifts cubes. -/
def cofibrantReplacement : FilledRing A := ⊥_ (FilledRing A)

/-- The map `Q f : Q A → Q B` induced by `f : A → B`: the only map of `E∞` ring spaces over `f` that
sends chosen lifts to chosen lifts. -/
def cofibrantReplacementMap (f : EInfinityRingSpace.Hom A B) :
    FilledRing.HomOver f (cofibrantReplacement A) (cofibrantReplacement B) :=
  FilledRing.exists_unique_homOver.choose

/-- The bijection `π₀ E → π₀ A` of a map `E → A` that lifts cubes. -/
def FilledRing.pi0Equiv (E : FilledRing A) :
    ZerothHomotopy E.ring.carrier ≃ ZerothHomotopy A.carrier :=
  .ofBijective E.proj.toContinuousMap.onPathComponents E.isPiBijective_proj.1

/-- The ring `π₀ A`, read as the ring `π₀ E` for a map `E → A` that lifts cubes. -/
def FilledRing.pi0Ring (E : FilledRing A) (R : A.Pi0Ring) : E.ring.Pi0Ring where
  ring := R.ring
  equiv := R.equiv.trans E.pi0Equiv.symm
  map_add x y := E.pi0Equiv.injective <| (E.pi0Equiv.apply_symm_apply _).trans <|
    (R.map_add x y).trans <| ((onPathComponents_pi0Add E.proj _ _).trans <|
      congrArg₂ A.pi0Add (E.pi0Equiv.apply_symm_apply _) (E.pi0Equiv.apply_symm_apply _)).symm
  map_mul x y := E.pi0Equiv.injective <| (E.pi0Equiv.apply_symm_apply _).trans <|
    (R.map_mul x y).trans <| ((onPathComponents_pi0Mul E.proj _ _).trans <|
      congrArg₂ A.pi0Mul (E.pi0Equiv.apply_symm_apply _) (E.pi0Equiv.apply_symm_apply _)).symm

end ComplementaryLemmas.EInfinityRing
