import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomFibre
import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConeOfStrictCone
import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConeSpaceFibration

/-!
# Cones with a given apex from a space of maps and a strict cone

Over a vertex `x` of a homotopy coherent nerve the space of maps from `x` to `a` maps to the fibre
of the slice over `a` by a weak equivalence.  Followed by the map of a strict cone `U` from `a` it
gives a map to the cones with apex `x`.  If all of these are weak equivalences, the image of the
identity of `a` is a limit cone.

## Main definitions and results

* `CoherentNerve.fibreUnit`, `CoherentNerve.isWeakEquivalence_fibreUnit`
* `CoherentNerve.StrictCone.toConeFibre`, natural in the shape (`toConeFibre_comp_coneSpaceMap`)
  and in the apex of the strict cone (`toConeFibre_precomp`).
* `CoherentNerve.StrictCone.isLimitOfDiagram_of_isWeakEquivalence_toConeFibre`

See more: Lurie, *Higher topos theory*, Propositions 2.2.4.1 and 4.4.4.5.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet Limits
open SSet.coneSlice (point homSpace fibreIso value)

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Simplices of mapping objects that are equal as dependent values are equal with their ends. -/
theorem sigma_of_heq {A A' B B' : C} (hA : A = A') (hB : B = B') {d : SimplexCategoryᵒᵖ}
    {w : (sHom A B).obj d} {w' : (sHom A' B').obj d} (h : w ≍ w') :
    (⟨A, B, w⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨A', B', w'⟩ := by
  subst hA hB
  rw [eq_of_heq h]

/-- A map as a simplex of the fibre of a slice, constant on the paths with a given last vertex. -/
noncomputable def fibreUnit (x y : (SimplicialNerve C) _⦋0⦌) :
    homSpace x y ⟶ (vertexFibre (overVertex.forget y) (yonedaEquiv.symm x) : SSet.{max u v}) :=
  Canon.coherentNerve.cubeUnit _ ≫ (fibreIso x y).inv

/-- The space of maps models the fibre of the slice. -/
theorem isWeakEquivalence_fibreUnit (x y : (SimplicialNerve C) _⦋0⦌) [KanComplex (homSpace x y)] :
    Canon.IsWeakEquivalence (fibreUnit x y) :=
  Canon.coherentNerve.isWeakEquivalence_cubeUnit.comp (.of_isIso _)

namespace StrictCone

variable {K K' : SSet.{v}} {p : SSet.uliftFunctor.{max u v, v}.obj K ⟶ SimplicialNerve C}

/-- A strict cone composed with a morphism into its apex. -/
noncomputable def precomp {b b' : C} (g : b ⟶ b') (U : StrictCone p b') : StrictCone p b where
  app {_} σ j {d} s := sComp (constSimplex g d) (U.app σ j s)
  app_map {_} σ j {_ _} θ s := by rw [U.app_map, sComp_map, map_constSimplex]
  app_comp {_} σ i j {_} s w := by rw [U.app_comp, sComp_assoc]
  app_push {_ _} φ σ j {d} s :=
    congrArg (fun w : Σ c : C, (sHom b' c).obj d =>
      (⟨w.1, sComp (constSimplex g d) w.2⟩ : Σ c : C, (sHom b c).obj d)) (U.app_push φ σ j s)

variable {a a' : (SimplicialNerve C) _⦋0⦌}

/-- The map from a space of maps to the cones with a given apex given by a strict cone. -/
noncomputable def toConeFibre (U : StrictCone p (a.obj ⟨⟨0⟩⟩)) (x : (SimplicialNerve C) _⦋0⦌) :
    homSpace x a ⟶ (vertexFibre (pullback.snd _ _ : coneSpace p ⟶ SimplicialNerve C)
      (yonedaEquiv.symm x) : SSet.{max u v}) :=
  Subcomplex.lift (fibreUnit x a ≫ Subcomplex.ι _ ≫ U.coneMap) (by
    rintro m - ⟨z, rfl⟩
    obtain ⟨t, ht⟩ := ((fibreUnit x a).app m z).2
    exact ⟨t, ht.trans (ConcreteCategory.congr_hom (NatTrans.congr_app U.coneMap_snd m) _).symm⟩)

theorem toConeFibre_ι (U : StrictCone p (a.obj ⟨⟨0⟩⟩)) (x : (SimplicialNerve C) _⦋0⦌) :
    U.toConeFibre x ≫ Subcomplex.ι _ = fibreUnit x a ≫ Subcomplex.ι _ ≫ U.coneMap :=
  Subcomplex.lift_ι _ _

/-- The map to cones with a given apex is natural in the shape. -/
theorem toConeFibre_comp_coneSpaceMap (U : StrictCone p (a.obj ⟨⟨0⟩⟩))
    (x : (SimplicialNerve C) _⦋0⦌) (f : K' ⟶ K) :
    U.toConeFibre x ≫ Subcomplex.ι _ ≫
        ShapeIso.coneSpaceMap (SSet.uliftFunctor.{max u v, v}.map f) p =
      (U.restrict f).toConeFibre x ≫ Subcomplex.ι _ := by
  rw [← Category.assoc, toConeFibre_ι, toConeFibre_ι, Category.assoc, Category.assoc,
    coneMap_comp_coneSpaceMap]

/-- The map to cones with a given apex is natural in the apex of the strict cone. -/
theorem toConeFibre_precomp (U : StrictCone p (a'.obj ⟨⟨0⟩⟩)) (x : (SimplicialNerve C) _⦋0⦌)
    (g : a.obj ⟨⟨0⟩⟩ ⟶ a'.obj ⟨⟨0⟩⟩) (f : sHom (point x) (point a) ⟶ sHom (point x) (point a'))
    (hf : ∀ (d : SimplexCategoryᵒᵖ) (w : (sHom (point x) (point a)).obj d),
      f.app d w = sComp w (constSimplex g d)) :
    (U.precomp g).toConeFibre x = SSet.uliftFunctor.{u, v}.map f ≫ U.toConeFibre x := by
  rw [← cancel_mono (Subcomplex.ι _), Category.assoc, toConeFibre_ι, toConeFibre_ι]
  refine coneSpace_hom_ext_cylinder ?_ ?_
  · simp only [coneSpaceCylinder_comp, coneSpaceCylinder_coneMap]
    ext e ⟨⟨z, σ⟩, τ⟩
    let m : (overVertex a).obj e := ((fibreUnit x a).app e z).1
    let m' : (overVertex a').obj e :=
      ((fibreUnit x a').app e ((SSet.uliftFunctor.{u, v}.map f).app e z)).1
    change ((U.precomp g).joinData ((m, σ), τ)).functor = (U.joinData ((m', σ), τ)).functor
    refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d s => ?_
    let cut : ULift.{v} (Fin (e.unop.len + 1)) →o Fin 2 :=
      (stdSimplex.objEquiv τ).toOrderHom.comp ⟨ULift.down, fun _ _ h => h⟩
    have hle : cut i ≤ cut j := cut.monotone (Chains.le_of_chain s)
    change (⟨_, _, (((U.precomp g).joinData ((m, σ), τ)).functor.map ⟨i⟩ ⟨j⟩).app d s⟩ :
      Σ X Y : C, (sHom X Y).obj d) = _
    rcases Fin.exists_fin_two.1 ⟨cut i, rfl⟩ with hi | hi <;>
      rcases Fin.exists_fin_two.1 ⟨cut j, rfl⟩ with hj | hj
    · refine (ConeJoin.functor_sigma _ i j le_rfl hi hj s).trans
        (Eq.trans ?_ (ConeJoin.functor_sigma _ i j le_rfl hi hj s).symm)
      have hF : (overVertex.forget a).app e m = (overVertex.forget a').app e m' :=
        ((coneSlice.mem_vertexFibre_iff m).1 ((fibreUnit x a).app e z).2).trans
          ((coneSlice.mem_vertexFibre_iff m').1
            ((fibreUnit x a').app e ((SSet.uliftFunctor.{u, v}.map f).app e z)).2).symm
      exact congrArg (fun F : (SimplicialNerve C).obj e =>
        (⟨(show EnrichedFunctor SSet.{v}
            (SimplicialThickening (ULift.{v} (Fin (e.unop.len + 1)))) C from F).obj ⟨i⟩,
          (show EnrichedFunctor SSet.{v}
            (SimplicialThickening (ULift.{v} (Fin (e.unop.len + 1)))) C from F).obj ⟨j⟩,
          ((show EnrichedFunctor SSet.{v}
            (SimplicialThickening (ULift.{v} (Fin (e.unop.len + 1)))) C from F).map ⟨i⟩ ⟨j⟩).app
              d s⟩ : Σ X Y : C, (sHom X Y).obj d)) hF
    · refine (ConeJoin.functor_sigma _ i j (Fin.zero_le _) hi hj s).trans
        (Eq.trans ?_ (ConeJoin.functor_sigma _ i j (Fin.zero_le _) hi hj s).symm)
      obtain ⟨i⟩ := i
      obtain ⟨j⟩ := j
      let D := (U.precomp g).joinData ((m, σ), τ)
      let P : SimplicialNerve.HornFilling.Chain.{v} i.castSucc (Fin.last (e.unop.len + 1)) d :=
        D.lowerPart hi s
      let w : (sHom (point x) (point a)).obj d :=
        ((yonedaEquiv.symm z).app d ((Canon.coherentNerve.lastVertex.app e.unop).app d
          (coneSlice.chainOf P))).down
      have hw : (⟨_, _, castTarget D.apex_eq (value m.1 P)⟩ : Σ X Y : C, (sHom X Y).obj d) =
          ⟨point x, point a, w⟩ :=
        (sigma_castTarget _ _).trans (sigma_of_heq (coneSlice.ofCube_obj _ i)
          (coneSlice.last_obj m) (coneSlice.endsHom_heq_of_eq (coneSlice.endOf_castSucc i)
            (coneSlice.endOf_last _) _))
      have hw' : (⟨_, _, castTarget (U.joinData ((m', σ), τ)).apex_eq (value m'.1 P)⟩ :
          Σ X Y : C, (sHom X Y).obj d) = ⟨point x, point a', f.app d w⟩ := by
        refine ((sigma_castTarget _ _).trans (sigma_of_heq (coneSlice.ofCube_obj _ i)
          (coneSlice.last_obj m') (coneSlice.endsHom_heq_of_eq (coneSlice.endOf_castSucc i)
            (coneSlice.endOf_last _) _))).trans ?_
        refine congrArg (fun w => (⟨point x, point a', w⟩ : Σ X Y : C, (sHom X Y).obj d)) ?_
        exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app
          (yonedaEquiv_symm_comp z (SSet.uliftFunctor.{u, v}.map f)) d) _).symm
      refine Eq.trans ?_ (sigma_sComp_congr hw'.symm rfl)
      refine (sigma_sComp_congr hw rfl).trans ?_
      refine congrArg (fun w => (⟨point x, _, w⟩ : Σ X Y : C, (sHom X Y).obj d)) ?_
      rw [hf]
      exact (sComp_assoc _ _ _).symm
    · exact absurd hle (by rw [hi, hj]; decide)
    · refine (ConeJoin.functor_sigma _ i j le_rfl hi hj s).trans (Eq.trans ?_
        (ConeJoin.functor_sigma (U.joinData ((m', σ), τ)) i j le_rfl hi hj s).symm)
      rfl
  · simp only [Category.assoc, coneMap_snd]
    ext e z
    exact ((coneSlice.mem_vertexFibre_iff _).1 ((fibreUnit x a).app e z).2).trans
      ((coneSlice.mem_vertexFibre_iff _).1
        ((fibreUnit x a').app e ((SSet.uliftFunctor.{u, v}.map f).app e z)).2).symm

/-- If a strict cone gives weak equivalences from the spaces of maps to the cones with each apex,
the image of the identity of its apex is a limit cone. -/
theorem isLimitOfDiagram_of_isWeakEquivalence_toConeFibre [Quasicategory (SimplicialNerve C)]
    (U : StrictCone p (a.obj ⟨⟨0⟩⟩)) [∀ x, KanComplex (homSpace x a)]
    (h : ∀ x, Canon.IsWeakEquivalence (U.toConeFibre x)) :
    IsLimitOfDiagram p (U.coneMap.app _ (overVertex.idVertex a)) := by
  refine isLimitOfDiagram_app_idVertex p U.coneMap U.coneMap_snd fun σ => ?_
  obtain ⟨x, rfl⟩ := yonedaEquiv.symm.surjective σ
  let π : coneSpace p ⟶ SimplicialNerve C := pullback.snd _ _
  let V := vertexFibre π (yonedaEquiv.symm x)
  let k : (vertexFibre (overVertex.forget a) (yonedaEquiv.symm x) : SSet.{max u v}) ⟶
      (V.preimage U.coneMap : SSet.{max u v}) :=
    Subcomplex.lift (Subcomplex.ι _) (by
      rintro m - ⟨z, rfl⟩
      obtain ⟨t, ht⟩ := z.2
      exact ⟨t, ht.trans (ConcreteCategory.congr_hom (NatTrans.congr_app U.coneMap_snd m) _).symm⟩)
  have : IsIso k := ⟨Subcomplex.lift (Subcomplex.ι _) (by
      rintro m - ⟨z, rfl⟩
      obtain ⟨t, ht⟩ := z.2
      exact ⟨t, ht.trans (ConcreteCategory.congr_hom (NatTrans.congr_app U.coneMap_snd m) _)⟩),
    rfl, rfl⟩
  have e : (fibreUnit x a ≫ k) ≫ V.fromPreimage U.coneMap = U.toConeFibre x := rfl
  refine (Canon.IsWeakEquivalence.comp_iff_right ((isWeakEquivalence_fibreUnit x a).comp
    (.of_isIso k))).1 ?_
  rw [e]
  exact h x

end StrictCone

end CoherentNerve
