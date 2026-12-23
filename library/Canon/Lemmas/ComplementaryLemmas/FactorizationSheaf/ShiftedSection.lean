import Canon.AlgebraicGeometry.RanSpace.FactorizationSheaf
import Canon.Lemmas.ComplementaryLemmas.FactorizationSheaf.ShiftedTuples
import Canon.Lemmas.LanglandsSpectral.SL.UnitAlgebraSection

/-!
# The shifted algebras as a section of the family of modules

Over the tuples of disjoint non-empty finite sets of points of a scheme, the tuples
`(R[m], …, R[m])` of modules form a map to the family of modules that lies over the algebras and
the numbers of sets.

## Main definitions and results

* `ComplementaryLemmas.Shifted.toModules m X`: the map;
* `ComplementaryLemmas.Shifted.toModules_comp_proj`: what it lies over.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Koszul InfinityCat
open LanglandsSpectral.UnitPower (indexMap pathMap)

noncomputable section

namespace ComplementaryLemmas.Shifted

variable {k : Type u} [CommRing k] (m : ℤ)

/-- The identity has no empty fibres. -/
theorem nonempty_fibre_id {p : ℕ} (j : Fin p) :
    (fibre (𝟙 (FinPtd.of.{u} p) : FinPtd.of.{u} p ⟶ FinPtd.of p) j).Nonempty :=
  ⟨j, mem_fibre.2 rfl⟩

/-- A simplex of maps of algebras and a pointed map give one of maps of the shifted tuples. -/
def mapsPart (R S : {A : CommDGAlgCat.{u} k // IsSemifree A}) {p q : ℕ}
    (γ : FinPtd.of.{u} p ⟶ FinPtd.of q) (hγ : ∀ j, (fibre γ j).Nonempty) :
    sHom (tensorForms R.1) (tensorForms S.1) ⟶ sHom (tuple m R p).forms (tuple m S q).forms where
  app d := ↾fun G =>
    { app := fun n θ => levelHom m (G.app n θ) γ
      naturality := fun {n n'} f θ => by
        show (tuple m R p).levelMap f ≫ levelHom m (G.app n' (θ ≫ f)) γ =
          levelHom m (G.app n θ) γ ≫ (tuple m S q).levelMap f
        rw [levelMap_eq_levelHom, levelMap_eq_levelHom, levelHom_comp m _ _ nonempty_fibre_id,
          levelHom_comp m _ _ hγ, Category.id_comp, Category.comp_id]
        exact congrArg (fun σ => levelHom m σ γ) (G.naturality f θ) }
  naturality _ _ _ := rfl

/-- The maps of shifted tuples of a simplex of maps of semifree algebras. -/
def maps (R S : {A : CommDGAlgCat.{u} k // IsSemifree A}) {p q : ℕ}
    (γ : FinPtd.of.{u} p ⟶ FinPtd.of q) (hγ : ∀ j, (fibre γ j).Nonempty) :
    (mapsUnderForms R.1 S.1 : SSet.{u}) ⟶ tupleMaps (tuple m R p) (tuple m S q) :=
  SSet.Subcomplex.lift ((mapsUnderForms R.1 S.1).ι ≫ mapsPart m R S γ hγ) (by
    rintro d _ ⟨⟨G, hG⟩, rfl⟩
    exact hG)

section

variable {J : Type u} [LinearOrder J]
  (T : EnrichedFunctor SSet.{u} (SimplicialThickening J) (semifreeAlgebras k).Obj)
  (y : J ⥤ FinPtd.{u + 1}) (hy : ∀ {a b : J} (f : a ⟶ b) j, (fibre (y.map f) j).Nonempty)

/-- The simplicial functor of shifted tuples of a simplex of algebras and a chain of pointed
sets. -/
def simplex : EnrichedFunctor SSet.{u} (SimplicialThickening J) (moduleTuples k).Obj where
  obj i := tuple m (T.obj i) (y.obj i.as).card
  map i j :=
    { app := fun d => ↾fun σ => (maps m _ _ (pathMap y σ) (hy _)).app d ((T.map i j).app d σ)
      naturality := fun {d d'} φ => by
        ext σ
        exact congrArg ((maps m _ _ _ _).app d') (NatTrans.naturality_apply (T.map i j) φ σ) }
  map_id i := by
    ext d ⟨⟩
    refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
    have hT := congrArg (fun φ => φ.app d PUnit.unit) (T.map_id i)
    change levelHom m (((T.map i i).app d ((eId SSet i).app d PUnit.unit)).1.app n θ) _ = _
    rw [show ((T.map i i).app d ((eId SSet i).app d PUnit.unit)) = _ from hT]
    exact (congrArg (fun γ => levelHom m _ (indexMap γ)) (y.map_id i.as)).trans (levelHom_id m)
  map_comp i j l := by
    ext d ⟨σ, τ⟩
    refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
    have hT := congrArg (fun φ => φ.app d (σ, τ)) (T.map_comp i j l)
    change levelHom m (((T.map i l).app d ((eComp SSet i j l).app d (σ, τ))).1.app n θ) _ =
      levelHom m (((T.map i j).app d σ).1.app n θ) (pathMap y σ) ≫
        levelHom m (((T.map j l).app d τ).1.app n θ) (pathMap y τ)
    refine Eq.trans ?_ (levelHom_comp m _ (pathMap y σ) (hy _) _ (pathMap y τ)).symm
    rw [show ((T.map i l).app d ((eComp SSet i j l).app d (σ, τ))) = _ from hT]
    exact congrArg (fun γ => levelHom m _ (indexMap γ)) (y.map_comp _ _)

end

variable (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))

/-- A map of tuples of disjoint sets has no empty fibres, the sets being non-empty. -/
theorem nonempty_fibre_toIndex {x y : DisjointSubsets X} (f : x ⟶ y) (j : Fin y.index.card) :
    (fibre ((DisjointSubsets.toIndex X).map f) j).Nonempty := by
  obtain ⟨b, hb⟩ := (y.subset j).2.2
  obtain ⟨i, hi, -⟩ := (DisjointSubsets.Hom.mem_iff f j b).1 hb
  exact ⟨i, mem_fibre.2 hi⟩

/-- The shifted tuples over the algebras and the tuples of disjoint sets. -/
def toModules : nerve (DisjointSubsets X) ⊗ DGAlgebra k ⟶ moduleFamily k where
  app d := ↾fun x => simplex m (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) (semifreeAlgebras k).Obj from x.2)
    (CoherentNerve.down.{u} _ ⋙ (show ComposableArrows (DisjointSubsets X) d.unop.len from x.1) ⋙
      DisjointSubsets.toIndex X) fun _ => nonempty_fibre_toIndex X _
  naturality d d' g := by
    ext x
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
    rfl

/-- The algebra of a shifted tuple. -/
theorem toModules_toAlgebra : toModules m X ≫ moduleFamilyToAlgebra k = snd _ _ := by
  ext d x
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => (Category.comp_id _).trans ?_)
  ext d σ
  rfl

/-- The number of positions of a shifted tuple. -/
theorem toModules_toNFin :
    toModules m X ≫ moduleFamilyToNFin k = fst _ _ ≫ DisjointSubsets.toNFin X := by
  ext d x
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (moduleTuplesToFinPtd k).map ((CoherentNerve.underlying
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (moduleTuples k).Obj from (toModules m X).app d x)).map
    (CoherentNerve.edgePath _ _
      (show ULift.up.{u} i ≤ ULift.up j from ULift.up_le.mpr (leOfHom f)))) = _
  rw [CoherentNerve.underlying_map]
  rfl

/-- The shifted tuples over the tuples of disjoint points. -/
theorem toModules_comp_proj :
    (disjointPoints X).ι ≫ toModules m X ≫ moduleFamilyProj k = disjointPoints.proj X := by
  refine congrArg _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, moduleFamilyProj, lift_fst, toModules_toAlgebra, lift_fst]
  · rw [Category.assoc, moduleFamilyProj, lift_snd, toModules_toNFin, lift_snd]

end ComplementaryLemmas.Shifted
