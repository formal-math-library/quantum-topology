import Canon.Braid.Homological.Representation
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.SingularHomology.RelativeFunctor

/-!
# Relative homology of the Lawrence–Krammer cover as a module over the group ring

For a set `B` of configurations the part `Braid.LKCover.over P B` of the cover `Braid.LKCover P`
above `B` is preserved by the covering transformations.  Hence the covering group `ℤ × ℤ` acts
on the relative homology `H_k(LKCover P, over B; ℤ)`, on the homology `H_k(over B; ℤ)` of the
part above `B` and on the homology of the whole cover, and these groups are modules over the
group ring `Λ = ℤ[ℤ × ℤ]`.  The maps of the long exact sequence of the pair are `Λ`-linear, and
so are the maps induced by continuous self-maps of the cover that commute with the covering
transformations.

## Main definitions

* `Braid.LKCover.over P B`: the part of the cover above `B`.
* `Braid.LKCover.relHomology P B k`, `Braid.LKCover.subHomology P B k`,
  `Braid.LKCover.totHomology P k`: the three homology groups as `Λ`-modules.
* `Braid.LKCover.relMap`: the `Λ`-linear map of relative homology groups induced by a continuous
  self-map of the cover that commutes with the covering transformations.
* `Braid.LKCover.fromCover`, `Braid.LKCover.bdry`, `Braid.LKCover.subToCover`: the maps of the
  long exact sequence of the pair.

## Main statements

* `Braid.LKCover.of_smul_relHomology`: a group element acts on the relative homology by the map
  that its covering transformation induces.
* `Braid.LKCover.relMap_fromCover`: the map from the homology of the cover to the relative
  homology is natural.
* `Braid.LKCover.exists_fromCover_eq_smul`, `Braid.LKCover.smul_eq_zero_of_fromCover_eq_zero`:
  the two consequences of exactness for an element of the group ring that kills the homology of
  the part above `B`.
-/

open CategoryTheory AlgebraicTopology

namespace Braid

namespace LKCover

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The part of the cover above a set `B` of configurations. -/
def over (B : Set (PairConfig P)) : Set (LKCover P) :=
  proj P ⁻¹' B

/-- The part of the cover above a set of configurations grows with the set. -/
theorem over_mono {B B' : Set (PairConfig P)} (h : B ⊆ B') : over P B ⊆ over P B' :=
  Set.preimage_mono h

/-- A covering transformation, as a continuous map. -/
noncomputable def deckMap (g : Multiplicative (ℤ × ℤ)) : C(LKCover P, LKCover P) :=
  ((deck P g : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P))

/-- The covering transformation of the unit element is the identity map. -/
theorem deckMap_one : deckMap P 1 = ContinuousMap.id (LKCover P) := by
  ext x
  show deck P 1 x = x
  rw [map_one]
  rfl

/-- The covering transformation of a product is the composite of the covering transformations of the
factors. -/
theorem deckMap_mul (g g' : Multiplicative (ℤ × ℤ)) :
    deckMap P (g * g') = (deckMap P g).comp (deckMap P g') := by
  ext x
  show deck P (g * g') x = deck P g (deck P g' x)
  rw [map_mul]
  rfl

/-- The covering transformations preserve the part of the cover above a set. -/
theorem mapsTo_deckMap_over (B : Set (PairConfig P)) (g : Multiplicative (ℤ × ℤ)) :
    Set.MapsTo (deckMap P g) (over P B) (over P B) := fun _ hx => hx

/-- The identity map preserves the part of the cover above a set. -/
theorem mapsTo_id_over (B : Set (PairConfig P)) :
    Set.MapsTo (ContinuousMap.id (LKCover P)) (over P B) (over P B) := fun _ hx => hx

/-! ### The maps induced on the three homology groups -/

section Ring

variable (R : Type) [CommRing R]

/-- The map induced on the relative homology of the cover modulo the parts above two sets by a
continuous self-map of the cover. -/
noncomputable def relMapLin (f : C(LKCover P, LKCover P)) {B B' : Set (PairConfig P)}
    (hf : Set.MapsTo f (over P B) (over P B')) (k : ℕ) :
    relativeHomology R (Set.univ : Set (LKCover P)) (over P B) (Set.subset_univ _) k →ₗ[R]
      relativeHomology R (Set.univ : Set (LKCover P)) (over P B') (Set.subset_univ _) k :=
  (relativeHomology.map R f (Set.subset_univ _) (Set.subset_univ _) (Set.mapsTo_univ _ _) hf
    k).hom

/-- The identity map of the cover induces the identity on the relative homology. -/
theorem relMapLin_id (B : Set (PairConfig P)) (k : ℕ) :
    relMapLin P R (ContinuousMap.id (LKCover P)) (mapsTo_id_over P B) k = LinearMap.id := by
  unfold relMapLin
  rw [relativeHomology.map_id]
  rfl

/-- The map induced on the relative homology by a composite of two self-maps of the cover is the
composite of the induced maps. -/
theorem relMapLin_comp (f g : C(LKCover P, LKCover P)) {B B' B'' : Set (PairConfig P)}
    (hf : Set.MapsTo f (over P B) (over P B')) (hg : Set.MapsTo g (over P B') (over P B''))
    (k : ℕ) :
    relMapLin P R (g.comp f) (hg.comp hf) k = relMapLin P R g hg k ∘ₗ relMapLin P R f hf k := by
  unfold relMapLin
  rw [relativeHomology.map_comp R f g (Set.subset_univ _) (Set.subset_univ _) (Set.subset_univ _)
    (Set.mapsTo_univ _ _) hf (Set.mapsTo_univ _ _) hg k]
  rfl

/-- Equal self-maps of the cover induce the same map on the relative homology. -/
theorem relMapLin_congr {f g : C(LKCover P, LKCover P)} (hfg : f = g) {B B' : Set (PairConfig P)}
    (hf : Set.MapsTo f (over P B) (over P B')) (k : ℕ) :
    relMapLin P R f hf k = relMapLin P R g (hfg ▸ hf) k := by
  subst hfg
  rfl

/-- The map induced on the homology of the parts of the cover above two sets by a continuous
self-map of the cover. -/
noncomputable def subMapLin (f : C(LKCover P, LKCover P)) {B B' : Set (PairConfig P)}
    (hf : Set.MapsTo f (over P B) (over P B')) (k : ℕ) :
    (singularChainComplexB R (over P B)).homology k →ₗ[R]
      (singularChainComplexB R (over P B')).homology k :=
  (HomologicalComplex.homologyMap (singularChainMap R (restrictPair f hf)) k).hom

/-- The identity map of the cover induces the identity on the homology of the part above a set. -/
theorem subMapLin_id (B : Set (PairConfig P)) (k : ℕ) :
    subMapLin P R (ContinuousMap.id (LKCover P)) (mapsTo_id_over P B) k = LinearMap.id := by
  unfold subMapLin
  rw [restrictPair_id, singularChainMap_id, HomologicalComplex.homologyMap_id]
  rfl

/-- The map induced on the homology of the parts above sets by a composite of two self-maps of the
cover is the composite of the induced maps. -/
theorem subMapLin_comp (f g : C(LKCover P, LKCover P)) {B B' B'' : Set (PairConfig P)}
    (hf : Set.MapsTo f (over P B) (over P B')) (hg : Set.MapsTo g (over P B') (over P B''))
    (k : ℕ) :
    subMapLin P R (g.comp f) (hg.comp hf) k = subMapLin P R g hg k ∘ₗ subMapLin P R f hf k := by
  unfold subMapLin
  rw [restrictPair_comp, singularChainMap_comp, HomologicalComplex.homologyMap_comp]
  rfl

/-- Equal self-maps of the cover induce the same map on the homology of the parts above two sets. -/
theorem subMapLin_congr {f g : C(LKCover P, LKCover P)} (hfg : f = g) {B B' : Set (PairConfig P)}
    (hf : Set.MapsTo f (over P B) (over P B')) (k : ℕ) :
    subMapLin P R f hf k = subMapLin P R g (hfg ▸ hf) k := by
  subst hfg
  rfl

/-- The map induced on the homology of the cover, taken as the homology of the subspace `univ`,
by a continuous self-map of the cover. -/
noncomputable def totMapLin (f : C(LKCover P, LKCover P)) (k : ℕ) :
    (singularChainComplexB R (Set.univ : Set (LKCover P))).homology k →ₗ[R]
      (singularChainComplexB R (Set.univ : Set (LKCover P))).homology k :=
  (HomologicalComplex.homologyMap
    (singularChainMap R (restrictPair f (Set.mapsTo_univ f Set.univ))) k).hom

/-- The identity map of the cover induces the identity on the homology of the cover. -/
theorem totMapLin_id (k : ℕ) : totMapLin P R (ContinuousMap.id (LKCover P)) k = LinearMap.id := by
  unfold totMapLin
  rw [restrictPair_id, singularChainMap_id, HomologicalComplex.homologyMap_id]
  rfl

/-- The map induced on the homology of the cover by a composite of two self-maps is the composite of
the induced maps. -/
theorem totMapLin_comp (f g : C(LKCover P, LKCover P)) (k : ℕ) :
    totMapLin P R (g.comp f) k = totMapLin P R g k ∘ₗ totMapLin P R f k := by
  unfold totMapLin
  rw [restrictPair_comp f g (Set.mapsTo_univ f Set.univ) (Set.mapsTo_univ g Set.univ),
    singularChainMap_comp, HomologicalComplex.homologyMap_comp]
  rfl

/-! ### The maps of the long exact sequence -/

/-- The map from the homology of the cover to the relative homology modulo the part above a
set. -/
noncomputable def fromTotLin (B : Set (PairConfig P)) (k : ℕ) :
    (singularChainComplexB R (Set.univ : Set (LKCover P))).homology k →ₗ[R]
      relativeHomology R (Set.univ : Set (LKCover P)) (over P B) (Set.subset_univ _) k :=
  (relativeHomology.fromAbsolute R Set.univ (over P B) (Set.subset_univ _) k).hom

/-- The connecting map from the relative homology to the homology of the part above a set. -/
noncomputable def bdryLin (B : Set (PairConfig P)) (k : ℕ) :
    relativeHomology R (Set.univ : Set (LKCover P)) (over P B) (Set.subset_univ _) (k + 1) →ₗ[R]
      (singularChainComplexB R (over P B)).homology k :=
  (relativeHomology.boundary R Set.univ (over P B) (Set.subset_univ _) k).hom

/-- The map from the homology of the part above a set to the homology of the cover. -/
noncomputable def subToTotLin (B : Set (PairConfig P)) (k : ℕ) :
    (singularChainComplexB R (over P B)).homology k →ₗ[R]
      (singularChainComplexB R (Set.univ : Set (LKCover P))).homology k :=
  (inclusionHomologyMap R Set.univ (over P B) (Set.subset_univ _) k).hom

/-- The map from the homology of the cover to the relative homology commutes with the maps induced
by a continuous self-map of the cover. -/
theorem relMapLin_fromTotLin (f : C(LKCover P, LKCover P)) {B B' : Set (PairConfig P)}
    (hf : Set.MapsTo f (over P B) (over P B')) (k : ℕ)
    (z : (singularChainComplexB R (Set.univ : Set (LKCover P))).homology k) :
    relMapLin P R f hf k (fromTotLin P R B k z) = fromTotLin P R B' k (totMapLin P R f k z) := by
  have h := relativeHomology.fromAbsolute_naturality R f (Set.subset_univ (over P B))
    (Set.subset_univ (over P B')) (Set.mapsTo_univ _ _) hf k
  exact congrArg (fun φ => φ.hom z) h

/-- The connecting map of the pair commutes with the maps induced by a continuous self-map of the
cover. -/
theorem bdryLin_relMapLin (f : C(LKCover P, LKCover P)) {B B' : Set (PairConfig P)}
    (hf : Set.MapsTo f (over P B) (over P B')) (k : ℕ)
    (w : relativeHomology R (Set.univ : Set (LKCover P)) (over P B) (Set.subset_univ _) (k + 1)) :
    bdryLin P R B' k (relMapLin P R f hf (k + 1) w) = subMapLin P R f hf k (bdryLin P R B k w) := by
  have h := relativeHomology.boundary_naturality R f (Set.subset_univ (over P B))
    (Set.subset_univ (over P B')) (Set.mapsTo_univ _ _) hf k
  exact (congrArg (fun φ => φ.hom w) h).symm

/-- The map from the homology of the part above a set to the homology of the cover commutes with the
maps induced by a continuous self-map of the cover. -/
theorem totMapLin_subToTotLin (f : C(LKCover P, LKCover P)) {B B' : Set (PairConfig P)}
    (hf : Set.MapsTo f (over P B) (over P B')) (k : ℕ)
    (y : (singularChainComplexB R (over P B)).homology k) :
    totMapLin P R f k (subToTotLin P R B k y) = subToTotLin P R B' k (subMapLin P R f hf k y) := by
  have h := congrArg (fun φ => HomologicalComplex.homologyMap φ k)
    (inclusionChainMap_naturality R f (Set.subset_univ (over P B))
      (Set.subset_univ (over P B')) (Set.mapsTo_univ _ _) hf)
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact congrArg (fun φ => φ.hom y) h

/-- Exactness at the relative homology: a relative class has vanishing boundary exactly when it
comes from the homology of the cover. -/
theorem bdryLin_eq_zero_iff (B : Set (PairConfig P)) (k : ℕ)
    (w : relativeHomology R (Set.univ : Set (LKCover P)) (over P B) (Set.subset_univ _)
      (k + 1)) :
    bdryLin P R B k w = 0 ↔ ∃ z, fromTotLin P R B (k + 1) z = w :=
  relativeHomology.boundary_eq_zero_iff R Set.univ (over P B) (Set.subset_univ _) k w

/-- Exactness at the homology of the cover: a class dies in the relative homology exactly when
it comes from the part above the set. -/
theorem fromTotLin_eq_zero_iff (B : Set (PairConfig P)) (k : ℕ)
    (z : (singularChainComplexB R (Set.univ : Set (LKCover P))).homology k) :
    fromTotLin P R B k z = 0 ↔ ∃ y, subToTotLin P R B k y = z :=
  relativeHomology.fromAbsolute_eq_zero_iff R Set.univ (over P B) (Set.subset_univ _) k z

/-! ### The representations of the covering group -/

/-- The action of the covering group on the relative homology of the cover modulo the part
above a set. -/
noncomputable def relRep (B : Set (PairConfig P)) (k : ℕ) :
    Representation R (Multiplicative (ℤ × ℤ))
      (relativeHomology R (Set.univ : Set (LKCover P)) (over P B) (Set.subset_univ _) k) where
  toFun g := relMapLin P R (deckMap P g) (mapsTo_deckMap_over P B g) k
  map_one' := by
    rw [relMapLin_congr P R (deckMap_one P)]
    exact relMapLin_id P R B k
  map_mul' g g' := by
    rw [relMapLin_congr P R (deckMap_mul P g g')]
    exact relMapLin_comp P R _ _ _ _ k

/-- The action of the covering group on the homology of the part of the cover above a set. -/
noncomputable def subRep (B : Set (PairConfig P)) (k : ℕ) :
    Representation R (Multiplicative (ℤ × ℤ))
      ((singularChainComplexB R (over P B)).homology k) where
  toFun g := subMapLin P R (deckMap P g) (mapsTo_deckMap_over P B g) k
  map_one' := by
    rw [subMapLin_congr P R (deckMap_one P)]
    exact subMapLin_id P R B k
  map_mul' g g' := by
    rw [subMapLin_congr P R (deckMap_mul P g g')]
    exact subMapLin_comp P R _ _ _ _ k

/-- The action of the covering group on the homology of the cover, taken as the homology of the
subspace `univ`. -/
noncomputable def totRep (k : ℕ) :
    Representation R (Multiplicative (ℤ × ℤ))
      ((singularChainComplexB R (Set.univ : Set (LKCover P))).homology k) where
  toFun g := totMapLin P R (deckMap P g) k
  map_one' := by
    rw [deckMap_one]
    exact totMapLin_id P R k
  map_mul' g g' := by
    rw [deckMap_mul]
    exact totMapLin_comp P R _ _ k

/-- A group element acts on the relative homology by the map that its covering transformation
induces. -/
theorem single_smul_relRep (B : Set (PairConfig P)) (k : ℕ) (g : Multiplicative (ℤ × ℤ))
    (w : (relRep P R B k).asModule) :
    MonoidAlgebra.single g (1 : R) • w =
      relMapLin P R (deckMap P g) (mapsTo_deckMap_over P B g) k w := by
  rw [Representation.single_smul, one_smul]
  rfl

/-- The map induced on relative homology by a continuous self-map of the cover that commutes
with the covering transformations, as a map that is linear over the group ring. -/
noncomputable def relMapAux (f : C(LKCover P, LKCover P))
    (hf : ∀ g x, f (deck P g x) = deck P g (f x)) {B B' : Set (PairConfig P)}
    (hB : Set.MapsTo f (over P B) (over P B')) (k : ℕ) :
    (relRep P R B k).asModule →ₗ[MonoidAlgebra R (Multiplicative (ℤ × ℤ))]
      (relRep P R B' k).asModule :=
  MonoidAlgebra.equivariantOfLinearOfComm (R := R) (M := Multiplicative (ℤ × ℤ))
    (V := (relRep P R B k).asModule) (W := (relRep P R B' k).asModule)
    (show (relRep P R B k).asModule →ₗ[R] (relRep P R B' k).asModule from relMapLin P R f hB k)
    (fun g v => by
      have h : f.comp (deckMap P g) = (deckMap P g).comp f := ContinuousMap.ext fun x => hf g x
      have h1 := relMapLin_comp P R (deckMap P g) f (mapsTo_deckMap_over P B g) hB k
      have h2 := relMapLin_comp P R f (deckMap P g) hB (mapsTo_deckMap_over P B' g) k
      rw [relMapLin_congr P R h] at h1
      rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul]
      exact (LinearMap.congr_fun h1 v).symm.trans (LinearMap.congr_fun h2 v))

/-- The map induced on the homology of the cover, linear over the group ring. -/
noncomputable def totMapAux (f : C(LKCover P, LKCover P))
    (hf : ∀ g x, f (deck P g x) = deck P g (f x)) (k : ℕ) :
    (totRep P R k).asModule →ₗ[MonoidAlgebra R (Multiplicative (ℤ × ℤ))]
      (totRep P R k).asModule :=
  MonoidAlgebra.equivariantOfLinearOfComm (R := R) (M := Multiplicative (ℤ × ℤ))
    (V := (totRep P R k).asModule) (W := (totRep P R k).asModule)
    (show (totRep P R k).asModule →ₗ[R] (totRep P R k).asModule from totMapLin P R f k)
    (fun g v => by
      have h : f.comp (deckMap P g) = (deckMap P g).comp f := ContinuousMap.ext fun x => hf g x
      have h1 := totMapLin_comp P R (deckMap P g) f k
      have h2 := totMapLin_comp P R f (deckMap P g) k
      rw [h] at h1
      rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul]
      exact (LinearMap.congr_fun h1 v).symm.trans (LinearMap.congr_fun h2 v))

/-- The map from the homology of the cover to the relative homology, linear over the group
ring. -/
noncomputable def fromTotAux (B : Set (PairConfig P)) (k : ℕ) :
    (totRep P R k).asModule →ₗ[MonoidAlgebra R (Multiplicative (ℤ × ℤ))]
      (relRep P R B k).asModule :=
  MonoidAlgebra.equivariantOfLinearOfComm (R := R) (M := Multiplicative (ℤ × ℤ))
    (V := (totRep P R k).asModule) (W := (relRep P R B k).asModule)
    (show (totRep P R k).asModule →ₗ[R] (relRep P R B k).asModule from fromTotLin P R B k)
    (fun g v => by
      rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul]
      exact (relMapLin_fromTotLin P R (deckMap P g) (mapsTo_deckMap_over P B g) k v).symm)

/-- The connecting map, linear over the group ring. -/
noncomputable def bdryAux (B : Set (PairConfig P)) (k : ℕ) :
    (relRep P R B (k + 1)).asModule →ₗ[MonoidAlgebra R (Multiplicative (ℤ × ℤ))]
      (subRep P R B k).asModule :=
  MonoidAlgebra.equivariantOfLinearOfComm (R := R) (M := Multiplicative (ℤ × ℤ))
    (V := (relRep P R B (k + 1)).asModule) (W := (subRep P R B k).asModule)
    (show (relRep P R B (k + 1)).asModule →ₗ[R] (subRep P R B k).asModule from bdryLin P R B k)
    (fun g v => by
      rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul]
      exact bdryLin_relMapLin P R (deckMap P g) (mapsTo_deckMap_over P B g) k v)

/-- The map from the homology of the part above a set to the homology of the cover, linear over
the group ring. -/
noncomputable def subToTotAux (B : Set (PairConfig P)) (k : ℕ) :
    (subRep P R B k).asModule →ₗ[MonoidAlgebra R (Multiplicative (ℤ × ℤ))]
      (totRep P R k).asModule :=
  MonoidAlgebra.equivariantOfLinearOfComm (R := R) (M := Multiplicative (ℤ × ℤ))
    (V := (subRep P R B k).asModule) (W := (totRep P R k).asModule)
    (show (subRep P R B k).asModule →ₗ[R] (totRep P R k).asModule from subToTotLin P R B k)
    (fun g v => by
      rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul]
      exact (totMapLin_subToTotLin P R (deckMap P g) (mapsTo_deckMap_over P B g) k v).symm)

/-! ### The comparison with the homology of the cover as a space -/

/-- The inclusion of the cover into itself as the subspace `univ`. -/
def toUniv : C(LKCover P, (Set.univ : Set (LKCover P))) :=
  ⟨fun x => ⟨x, Set.mem_univ x⟩, by fun_prop⟩

/-- The subspace `univ` of the cover is the cover. -/
def ofUniv : C((Set.univ : Set (LKCover P)), LKCover P) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The cover and its subspace `univ` are isomorphic spaces. -/
noncomputable def univIso : TopCat.of (LKCover P) ≅ TopCat.of (Set.univ : Set (LKCover P)) where
  hom := TopCat.ofHom (toUniv P)
  inv := TopCat.ofHom (ofUniv P)
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The isomorphism between the homology of the cover with coefficients in `R`, as it enters
`Braid.coverHomology`, and the homology of the subspace `univ` of the cover in the form that the
long exact sequence of a pair uses. -/
noncomputable def totIso (k : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).obj
        (TopCat.of (LKCover P)) ≅
      (singularChainComplexB R (Set.univ : Set (LKCover P))).homology k :=
  ((singularHomologyFunctor (ModuleCat.{0} R) k).mapIso
      (ULift.moduleEquiv (R := R) (M := R)).symm.toModuleIso).app (TopCat.of (LKCover P)) ≪≫
    ((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R (ULift.{0} R))).mapIso
      (univIso P)

/-- The composite of the two maps that make up the comparison isomorphism, the change of
coefficients and the passage to the subspace `univ`, commutes with the maps induced by a continuous
self-map of the cover. -/
theorem totIso_naturality_aux (f : C(LKCover P, LKCover P)) (k : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).map (TopCat.ofHom f) ≫
        ((singularHomologyFunctor (ModuleCat.{0} R) k).map
            (ULift.moduleEquiv (R := R) (M := R)).symm.toModuleIso.hom).app
              (TopCat.of (LKCover P)) ≫
          ((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R (ULift.{0} R))).map
            (TopCat.ofHom (toUniv P)) =
      (((singularHomologyFunctor (ModuleCat.{0} R) k).map
            (ULift.moduleEquiv (R := R) (M := R)).symm.toModuleIso.hom).app
              (TopCat.of (LKCover P)) ≫
          ((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R (ULift.{0} R))).map
            (TopCat.ofHom (toUniv P))) ≫
        ((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R (ULift.{0} R))).map
          (TopCat.ofHom (restrictPair f (Set.mapsTo_univ f Set.univ))) := by
  rw [NatTrans.naturality_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- The comparison isomorphism commutes with the maps induced by a continuous self-map of the
cover. -/
theorem totIso_naturality (f : C(LKCover P, LKCover P)) (k : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).map (TopCat.ofHom f) ≫
        (totIso P R k).hom =
      (totIso P R k).hom ≫ HomologicalComplex.homologyMap
        (singularChainMap R (restrictPair f (Set.mapsTo_univ f Set.univ))) k :=
  totIso_naturality_aux P R f k

/-- The comparison of the two forms of the homology of the cover, as a map that is linear over
the group ring of the covering group. -/
noncomputable def totEquivAux (k : ℕ) :
    (deckRep P R k).asModule ≃ₗ[MonoidAlgebra R (Multiplicative (ℤ × ℤ))]
      (totRep P R k).asModule :=
  { MonoidAlgebra.equivariantOfLinearOfComm (R := R) (M := Multiplicative (ℤ × ℤ))
      (V := (deckRep P R k).asModule) (W := (totRep P R k).asModule)
      (show (deckRep P R k).asModule →ₗ[R] (totRep P R k).asModule from (totIso P R k).hom.hom)
      (fun g v => by
        rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul]
        exact congrArg (fun φ => φ.hom v) (totIso_naturality P R (deckMap P g) k)) with
    invFun := (totIso P R k).inv.hom
    left_inv := fun v => congrArg (fun φ => φ.hom v) (totIso P R k).hom_inv_id
    right_inv := fun v => congrArg (fun φ => φ.hom v) (totIso P R k).inv_hom_id }

/-- The comparison commutes with the maps induced by a continuous self-map of the cover that
commutes with the covering transformations. -/
theorem totEquivAux_coverHomologyLinearMap (f : C(LKCover P, LKCover P))
    (hf : ∀ g x, f (deck P g x) = deck P g (f x)) (k : ℕ) (z : (deckRep P R k).asModule) :
    totEquivAux P R k (coverHomologyLinearMap P R k f hf z) =
      totMapAux P R f hf k (totEquivAux P R k z) :=
  congrArg (fun φ => φ.hom z) (totIso_naturality P R f k)

end Ring

/-! ### Integer coefficients: the modules over `ℤ[ℤ × ℤ]` -/

noncomputable section

/-- The relative homology `H_k(LKCover P, over B; ℤ)` of the cover modulo its part above a set
`B` of configurations, as a module over the group ring `ℤ[ℤ × ℤ]` of the covering group: a group
element acts by the map that its covering transformation induces. -/
def relHomology (B : Set (PairConfig P)) (k : ℕ) : Type :=
  (relRep P ℤ B k).asModule
deriving AddCommGroup, Module (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))

/-- The homology `H_k(over B; ℤ)` of the part of the cover above a set `B` of configurations,
as a module over the group ring of the covering group. -/
def subHomology (B : Set (PairConfig P)) (k : ℕ) : Type :=
  (subRep P ℤ B k).asModule
deriving AddCommGroup, Module (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))

/-- The homology of the cover, taken as the homology of the subspace `univ`, as a module over the
group ring of the covering group. -/
def totHomology (k : ℕ) : Type :=
  (totRep P ℤ k).asModule
deriving AddCommGroup, Module (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))

/-- The map induced on relative homology by a continuous self-map `f` of the cover that commutes
with the covering transformations and maps the part above `B` into the part above `B'`. -/
def relMap (f : C(LKCover P, LKCover P)) (hf : ∀ g x, f (deck P g x) = deck P g (f x))
    {B B' : Set (PairConfig P)} (hB : Set.MapsTo f (over P B) (over P B')) (k : ℕ) :
    relHomology P B k →ₗ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] relHomology P B' k :=
  relMapAux P ℤ f hf hB k

/-- The comparison of the homology of the cover with the homology of its subspace `univ`. -/
def totEquiv (k : ℕ) :
    coverHomology P k ≃ₗ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] totHomology P k :=
  totEquivAux P ℤ k

/-- The map from the homology of the cover to the relative homology modulo the part above a set
`B` of configurations. -/
def fromCover (B : Set (PairConfig P)) (k : ℕ) :
    coverHomology P k →ₗ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] relHomology P B k :=
  fromTotAux P ℤ B k ∘ₗ (totEquiv P k).toLinearMap

/-- The connecting map from the relative homology to the homology of the part above `B`. -/
def bdry (B : Set (PairConfig P)) (k : ℕ) :
    relHomology P B (k + 1) →ₗ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] subHomology P B k :=
  bdryAux P ℤ B k

/-- The map from the homology of the part above `B` to the homology of the cover. -/
def subToCover (B : Set (PairConfig P)) (k : ℕ) :
    subHomology P B k →ₗ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology P k :=
  (totEquiv P k).symm.toLinearMap ∘ₗ subToTotAux P ℤ B k

end

variable {P}

/-- The group element `g` acts on the relative homology by the map that the covering
transformation `g` induces. -/
theorem of_smul_relHomology {B : Set (PairConfig P)} {k : ℕ} (g : Multiplicative (ℤ × ℤ))
    (w : relHomology P B k) :
    MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) g • w =
      relMap P (deckMap P g) (fun a x => by
        show deck P g (deck P a x) = deck P a (deck P g x)
        rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← map_mul, ← map_mul, mul_comm])
        (mapsTo_deckMap_over P B g) k w := by
  exact single_smul_relRep P ℤ B k g w

/-- The map from the homology of the cover to the relative homology is natural. -/
theorem relMap_fromCover (f : C(LKCover P, LKCover P))
    (hf : ∀ a x, f (deck P a x) = deck P a (f x)) {B B' : Set (PairConfig P)}
    (hB : Set.MapsTo f (over P B) (over P B')) (k : ℕ) (z : coverHomology P k) :
    relMap P f hf hB k (fromCover P B k z) =
      fromCover P B' k (coverHomologyLinearMap P ℤ k f hf z) := by
  have h1 := relMapLin_fromTotLin P ℤ f hB k (totEquivAux P ℤ k z)
  have h2 := totEquivAux_coverHomologyLinearMap P ℤ f hf k z
  show relMapLin P ℤ f hB k (fromTotLin P ℤ B k (totEquivAux P ℤ k z)) =
    fromTotLin P ℤ B' k (totEquivAux P ℤ k (coverHomologyLinearMap P ℤ k f hf z))
  rw [h1, h2]
  rfl

/-- If `lam` kills the homology of degree `k` of the part of the cover above `B`, then `lam`
times any relative class of degree `k + 1` comes from the homology of the cover. -/
theorem exists_fromCover_eq_smul {B : Set (PairConfig P)} {k : ℕ}
    {lam : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))}
    (h : ∀ y : subHomology P B k, lam • y = 0) (w : relHomology P B (k + 1)) :
    ∃ z : coverHomology P (k + 1), fromCover P B (k + 1) z = lam • w := by
  have h1 : bdry P B k (lam • w) = 0 := by rw [map_smul]; exact h _
  obtain ⟨z, hz⟩ : ∃ z : totHomology P (k + 1), fromTotAux P ℤ B (k + 1) z = lam • w :=
    (bdryLin_eq_zero_iff P ℤ B k (lam • w)).1 h1
  refine ⟨(totEquiv P (k + 1)).symm z, ?_⟩
  have h2 : (totEquiv P (k + 1)) ((totEquiv P (k + 1)).symm z) = z :=
    LinearEquiv.apply_symm_apply _ _
  show fromTotAux P ℤ B (k + 1) ((totEquiv P (k + 1)) ((totEquiv P (k + 1)).symm z)) = lam • w
  rw [h2]
  exact hz

/-- If `lam` kills the homology of degree `k` of the part of the cover above `B`, then `lam`
kills every class of the cover of degree `k` that dies in the relative homology. -/
theorem smul_eq_zero_of_fromCover_eq_zero {B : Set (PairConfig P)} {k : ℕ}
    {lam : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))}
    (h : ∀ y : subHomology P B k, lam • y = 0) {z : coverHomology P k}
    (hz : fromCover P B k z = 0) : lam • z = 0 := by
  obtain ⟨y, hy⟩ : ∃ y : subHomology P B k, subToTotAux P ℤ B k y = totEquiv P k z :=
    (fromTotLin_eq_zero_iff P ℤ B k (totEquiv P k z)).1 hz
  have h2 : subToCover P B k y = z := by
    show (totEquiv P k).symm (subToTotAux P ℤ B k y) = z
    rw [hy]
    exact LinearEquiv.symm_apply_apply _ _
  rw [← h2, ← map_smul, h, map_zero]

end LKCover

end Braid
