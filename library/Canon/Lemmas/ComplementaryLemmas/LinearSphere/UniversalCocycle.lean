import Canon.Lemmas.ComplementaryLemmas.MultiCocycle.Equivalence
import Canon.Lemmas.ComplementaryLemmas.MultiCocycle.Realization
import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.TangleGeneral.Fibration.Anodyne

/-!
# The universal cocycle on the linear combinations of points of a sphere

The singular simplices of the space of linear combinations of points of the `n`-sphere contain the
simplices of multicocycles, and the inclusion is anodyne. So the map from the multicocycles to the
ordinary cocycles extends to all singular simplices, which gives a cocycle of degree `n`.

## Main definitions and results

* `ComplementaryLemmas.LinearSphere.classify`: the map from the singular simplices to the cocycles, a weak
  homotopy equivalence.
* `ComplementaryLemmas.LinearSphere.universal`: the universal cocycle.
-/

open CategoryTheory HigherCat Opposite Simplicial

noncomputable section

namespace ComplementaryLemmas

namespace MultiCocycle

universe u

variable (A : Type u) [AddCommGroup A] (n : ℕ)

/-- The map from the multicocycles to the ordinary cocycles is a weak homotopy equivalence. -/
theorem isWeakEquivalence_toCocycleSpace : IsWeakEquivalence (toCocycleSpace A n) := by
  have := SSet.cocycleSpace.kanComplex A n
  have : SSet.KanComplex (space A n) := SSet.kanComplex_of_addCommGroup _ fun _ _ _ => rfl
  exact (isMooreEquivalence_toCocycleGroup A n).isWeakEquivalence_underlyingSetMap

end MultiCocycle

namespace LinearSphere

open MultiCocycle

variable (A : Type) [AddCommGroup A] (n : ℕ) {N : ℕ}

/-- The singular simplices of the space of linear combinations that come from multicocycles. -/
def ofCocycles : space A n ⟶ TopCat.toSSet.obj (TopCat.of (LinearSphere A n)) :=
  sSetTopAdj.unit.app _ ≫ (TopCat.toSSet.mapIso (TopCat.isoOfHomeo
    (X := SSet.toTop.obj (space A n)) (Y := TopCat.of (LinearSphere A n)) (realization A n))).hom

variable {A n} in
/-- The singular simplex of a multicocycle sends a point of the simplex to the linear combination
given by the two. -/
theorem ofCocycles_app (c : (space A n) _⦋N⦌) : (ofCocycles A n).app _ c =
    (TopCat.toSSetObjEquiv _ (op ⦋N⦌)).symm (pointMap c) :=
  congrArg (TopCat.toSSetObjEquiv (TopCat.of (LinearSphere A n)) (op ⦋N⦌)).symm
    (ContinuousMap.ext (f := (realizationMap A n).comp (SSet.simplexMap c)) (g := pointMap c)
      (realizationMap_simplexMap c))

/-- A multicocycle is determined by its singular simplex. -/
instance mono_ofCocycles : Mono (ofCocycles A n) := by
  have (k : SimplexCategoryᵒᵖ) : Mono ((ofCocycles A n).app k) := by
    obtain ⟨⟨N⟩⟩ := k
    refine (mono_iff_injective _).2 fun c d h => ?_
    have h' := (ofCocycles_app c).symm.trans (h.trans (ofCocycles_app d))
    refine point_injective (t := stdSimplex.barycenter) (fun j => ?_)
      (DFunLike.congr_fun ((TopCat.toSSetObjEquiv _ _).symm.injective h') _)
    exact inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  exact NatTrans.mono_of_mono_app _

/-- The inclusion of the multicocycles is anodyne. -/
theorem anodyneExtensions_ofCocycles : SSet.anodyneExtensions (ofCocycles A n) :=
  TangleGeneral.anodyneExtensions_of_isWeakEquivalence
    ((CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit _).comp
      (@isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_hom _)))

/-- The map from the multicocycles to the ordinary cocycles extends to the singular simplices. -/
theorem exists_classify : ∃ u : TopCat.toSSet.obj (TopCat.of (LinearSphere A n)) ⟶
    SSet.cocycleSpace A n, ofCocycles A n ≫ u = toCocycleSpace A n :=
  have := SSet.cocycleSpace.kanComplex A n
  exists_extension_of_anodyneExtensions (anodyneExtensions_ofCocycles A n) _

/-- The map from the singular simplices of the space of linear combinations to the cocycles. -/
def classify : TopCat.toSSet.obj (TopCat.of (LinearSphere A n)) ⟶ SSet.cocycleSpace A n :=
  (exists_classify A n).choose

/-- The map to the cocycles is a weak homotopy equivalence. -/
theorem isWeakEquivalence_classify : IsWeakEquivalence (classify A n) := by
  refine IsWeakEquivalence.of_comp_left
    (IsWeakEquivalence.of_anodyneExtensions (anodyneExtensions_ofCocycles A n)) ?_
  rw [classify, (exists_classify A n).choose_spec]
  exact isWeakEquivalence_toCocycleSpace A n

/-- The universal cocycle: the value of a singular simplex is that of the cocycle to which it
belongs. -/
def universal : (TopCat.toSSet.obj (TopCat.of (LinearSphere A n))) _⦋n⦌ → A :=
  SSet.pullCochain (classify A n) SSet.cocycleSpace.gen

/-- The universal cocycle is a cocycle. -/
theorem coboundary_universal : SSet.coboundary (universal A n) = 0 :=
  SSet.cocycleSpace.coboundary_pullCochain_gen _

variable {A n} in
/-- On a simplex of multicocycles the universal cocycle is the value at the pairs of successive
vertices. -/
theorem universal_pointMap (c : (space A n) _⦋n⦌) :
    universal A n ((TopCat.toSSetObjEquiv _ (op ⦋n⦌)).symm (pointMap c)) = steps c := by
  have h := congrFun (SSet.cocycleSpace.pullCochain_lift (X := space A n) (fun c => steps c)
    coboundary_steps) c
  have h' : SSet.pullCochain (ofCocycles A n ≫ classify A n) SSet.cocycleSpace.gen c = steps c := by
    rw [classify, (exists_classify A n).choose_spec]
    exact h
  rw [← ofCocycles_app]
  exact h'

end LinearSphere

end ComplementaryLemmas
