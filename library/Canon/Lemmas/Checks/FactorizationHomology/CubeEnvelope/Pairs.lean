/-
Little cubes with an active map, as a simplicial category.
-/
import Canon.Lemmas.FactorizationHomology.CubeFamiliesEnvelope
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration

/-!
# Little cubes with an active map

An object of the symmetric monoidal envelope of the little cubes is a number of cubes with an
active map to a pointed finite set.  The cubes over each point make a union of cubes, so such an
object is a family of unions of cubes with its cubes numbered.  The morphisms are those of the
families; forgetting the families gives a simplicial functor to the little cubes.

## Main definitions and results

* `Checks.CubeEnvelope.Pair n`: the simplicial category of these objects.
* `Checks.CubeEnvelope.toFamilies n`: the functor to families of unions of cubes, surjective on
  objects and an isomorphism on simplicial sets of morphisms.
* `Checks.CubeEnvelope.toCubes n`: the functor to the little cubes.
-/

open CategoryTheory MonoidalCategory InfinityCat FactorizationHomology

noncomputable section

namespace Checks.CubeEnvelope

variable {n : ℕ}

/-- A number of cubes with a map to a finite set: an object of the little cubes with an active
map. -/
structure Pair (n : ℕ) : Type 1 where
  /-- The number of points of the finite set. -/
  card : ℕ
  /-- The number of cubes. -/
  size : ℕ
  /-- The map. -/
  index : Fin size → Fin card

namespace Pair

/-- The family of unions of cubes: the cubes over each point. -/
def family (X : Pair n) : CubeObj.Families n :=
  ⟨X.card, fun i => ⟨Fintype.card {c // X.index c = i}⟩⟩

/-- The numbering of the cubes of the family. -/
def number (X : Pair n) : (Σ i : Fin X.family.1, Fin (X.family.2 i).down) ≃ Fin X.size :=
  (Equiv.sigmaCongrRight fun i => (Fintype.equivFin {c // X.index c = i}).symm).trans
    (Equiv.sigmaFiberEquiv X.index)

/-- The cubes of a union lie over its point. -/
theorem index_number (X : Pair n) (z : Σ i : Fin X.family.1, Fin (X.family.2 i).down) :
    X.index (X.number z) = z.1 := by
  obtain ⟨(i : Fin X.card), a⟩ := z
  exact ((Fintype.equivFin {c // X.index c = i}).symm a).2

/-- A cube belongs to the union of its point. -/
theorem number_symm_fst (X : Pair n) (c : Fin X.size) : (X.number.symm c).1 = X.index c := by
  rw [← index_number, Equiv.apply_symm_apply]

/-- The morphisms are those of the families. -/
instance category : Category.{0} (Pair n) where
  Hom X Y := X.family ⟶ Y.family
  id X := 𝟙 X.family
  comp f g := f ≫ g

/-- The simplicial sets of morphisms are those of the families. -/
instance simplicialCategory : SimplicialCategory (Pair n) where
  Hom X Y := X.family ⟶[SSet.{0}] Y.family
  id X := eId SSet.{0} X.family
  comp X Y Z := eComp SSet.{0} X.family Y.family Z.family
  id_comp X Y := e_id_comp SSet.{0} X.family Y.family
  comp_id X Y := e_comp_id SSet.{0} X.family Y.family
  assoc W X Y Z := e_assoc SSet.{0} W.family X.family Y.family Z.family
  homEquiv {X Y} := eHomEquiv SSet.{0} (X := X.family) (Y := Y.family)
  homEquiv_id X := eHomEquiv_id SSet.{0} X.family
  homEquiv_comp {X Y Z} f g :=
    eHomEquiv_comp SSet.{0} (X := X.family) (Y := Y.family) (Z := Z.family) f g

end Pair

/-- The functor to families of unions of cubes. -/
def toFamilies (n : ℕ) : EnrichedFunctor SSet.{0} (Pair n) (CubeObj.Families n) where
  obj := Pair.family
  map X Y := 𝟙 (X.family ⟶[SSet.{0}] Y.family)
  map_id _ := Category.comp_id _
  map_comp X Y Z := (Category.comp_id _).trans
    ((congrArg (· ≫ eComp SSet.{0} X.family Y.family Z.family)
      (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm

/-- Every family of unions of cubes comes from its cubes, numbered. -/
theorem surjective_family : Function.Surjective (Pair.family (n := n)) := by
  rintro ⟨m, k⟩
  let e := finSigmaFinEquiv (n := fun i => (k i).down)
  refine ⟨⟨m, ∑ i, (k i).down, fun c => (e.symm c).1⟩, congrArg (Sigma.mk m) (funext fun i => ?_)⟩
  refine ULift.ext _ _ ?_
  have h : {c // (e.symm c).1 = i} ≃ Fin (k i).down :=
    (e.symm.subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype i)
  exact (Fintype.card_congr h).trans (Fintype.card_fin _)

/-- On coherent nerves the functor to families of unions of cubes is a trivial fibration. -/
theorem rlp_mapOfEnriched_toFamilies :
    (MorphismProperty.monomorphisms SSet.{1}).rlp
      (CoherentNerve.mapOfEnriched (toFamilies n)) :=
  CoherentNerve.rlp_monomorphisms_mapOfEnriched _ surjective_family fun X Y =>
    MorphismProperty.rlp_of_isIso _ (𝟙 (X.family ⟶[SSet.{0}] Y.family))

/-- The cubes of an object, as an object of the little cubes. -/
abbrev Pair.cubes (X : Pair n) : CubeFam n :=
  X.size

/-- The morphism of little cubes of a morphism. -/
def forgetMap (X Y : Pair n) :
    TopCat.of (X.family ⟶ Y.family) ⟶ TopCat.of (X.cubes ⟶ Y.cubes) :=
  TopCat.ofHom ⟨CubeObj.forget X.number Y.number, CubeObj.continuous_forget _ _⟩

/-- The functor to the little cubes: it forgets to which unions the cubes belong. -/
def toCubes (n : ℕ) : EnrichedFunctor SSet.{0} (Pair n) (CubeFam n) where
  obj := Pair.cubes
  map X Y := TopCat.toSSet.map (forgetMap X Y)
  map_id X := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext u
    exact CubeObj.forget_id _
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext p
    exact CubeObj.forget_comp _ _ _ p.1 p.2

end Checks.CubeEnvelope
