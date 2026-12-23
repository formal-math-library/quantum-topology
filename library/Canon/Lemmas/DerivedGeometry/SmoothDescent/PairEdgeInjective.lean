import Canon.Lemmas.DerivedGeometry.FlatDescent.VertexModules

/-!
# The edge of a map of pairs determines it

A pair of a semifree algebra and a semifree module is determined by its vertex of the family of
modules, and a map of pairs by its edge.

## Main results

* `DerivedGeometry.SemifreePair.tuple_injective`;
* `DerivedGeometry.SemifreePair.map_injective`;
* `DerivedGeometry.SemifreePair.arrowMk_eq_of_edge_eq`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat CoherentNerve SimplicialCategory
  DerivedGeometry.Koszul

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [CommRing k]

/-- A pair is determined by its tuple. -/
theorem tuple_injective {X Y : SemifreePair k} (h : X.tuple = Y.tuple) : X = Y := by
  obtain ⟨A, M⟩ := X
  obtain ⟨B, N⟩ := Y
  obtain rfl : A = B := congrArg SemifreeTuple.alg h
  have h' : (fun _ : Fin 1 => M) = fun _ => N := by
    injection h with _ _ h'
  obtain rfl : M = N := congrFun h' 0
  rfl

variable {X Y : SemifreePair k}

/-- The map of tuples with forms of a map of pairs determines it. -/
theorem map_injective {f g : X ⟶ Y}
    (h : (toTuples k ⋙ tupleConstantForms k).map f = (toTuples k ⋙ tupleConstantForms k).map g) :
    f = g := by
  have h0 : tupleExtension (tupleHom f) (op ⦋0⦌) = tupleExtension (tupleHom g) (op ⦋0⦌) :=
    congrArg (fun m : (show (moduleTuples k).Obj from X.tuple) ⟶ Y.tuple => m.1.app (op ⦋0⦌)) h
  have halg : DGModuleOver.Hom.algHom f = DGModuleOver.Hom.algHom g := by
    have e : formsMap (algMap f) (op ⦋0⦌) = formsMap (algMap g) (op ⦋0⦌) :=
      ((tupleExtension_algHom (tupleHom f) _).symm.trans
        (congrArg (fun G => G.algHom) h0)).trans (tupleExtension_algHom (tupleHom g) _)
    have e' : algMap f ≫ (constIncl Y.alg.1).app (op ⦋0⦌) =
        algMap g ≫ (constIncl Y.alg.1).app (op ⦋0⦌) :=
      ((constIncl_formsMap (algMap f) _).symm.trans (congrArg (_ ≫ ·) e)).trans
        (constIncl_formsMap (algMap g) _)
    exact DGAlgCat.Hom.ext (AlgHom.ext fun a => DGModule.constIncl_zero_bijective.1
      (congrArg (fun φ : X.alg.1 ⟶ _ => φ.hom.toAlgHom a) e'))
  refine DGModuleOver.hom_ext halg fun x => ?_
  have hom : ∀ (e : ℤ) (u : X.module.toDGModule.carrier), u ∈ X.module.toDGModule.deg e →
      DGModuleOver.Hom.apply f u = DGModuleOver.Hom.apply g u := fun e u hu => by
    have hne : fibre (tupleExtension (tupleHom f) (op ⦋0⦌)).indexHom (0 : Fin 1) =
        ({(0 : Fin 1)} : Finset (Fin 1)) := by
      rw [tupleExtension_indexHom]
      exact ModuleTuple.fibre_id.{u} (0 : Fin 1)
    have hg := coe_onDegree_tupleExtension g (op ⦋0⦌) 0 (h0 ▸ hne) hu
    have hf := coe_onDegree_tupleExtension f (op ⦋0⦌) 0 hne hu
    refine congrArg Subtype.val ((Y.tuple.constantAt_bijective (0 : Fin 1) e).1 (Subtype.ext
      (?_ : _ = _)) : (⟨_, DGModuleOver.Hom.apply_mem f hu⟩ : Y.module.toDGModule.deg e) =
        ⟨_, DGModuleOver.Hom.apply_mem g hu⟩)
    refine hf.symm.trans (Eq.trans ?_ hg)
    exact congrArg Subtype.val
      (DFunLike.congr_fun (ModuleTuple.onDegree_congr _ _ e h0 (h0 ▸ hne)) _)
  obtain ⟨y, rfl⟩ := X.module.toDGModule.isInternal.2 x
  induction y using DirectSum.induction_on with
  | zero => simpa using hom 0 0 (zero_mem _)
  | of e u => simpa [DirectSum.coeAddMonoidHom_of] using hom e u u.2
  | add a b ha hb => rw [map_add, DGModuleOver.Hom.apply_add, DGModuleOver.Hom.apply_add, ha, hb]

/-- Maps of pairs with one edge are equal, sources and targets included. -/
theorem arrowMk_eq_of_edge_eq {X' Y' : SemifreePair k} (f : X ⟶ Y) (g : X' ⟶ Y')
    (h : edge f = edge g) : Arrow.mk f = Arrow.mk g := by
  have hX : X = X' := tuple_injective (congrArg (fun S : EnrichedFunctor SSet.{u}
    (SimplicialThickening (ULift.{u} (Fin 2))) (moduleTuples k).Obj =>
      (show SemifreeTuple k from S.obj ⟨⟨0⟩⟩)) h)
  have hY : Y = Y' := tuple_injective (congrArg (fun S : EnrichedFunctor SSet.{u}
    (SimplicialThickening (ULift.{u} (Fin 2))) (moduleTuples k).Obj =>
      (show SemifreeTuple k from S.obj ⟨⟨1⟩⟩)) h)
  subst hX hY
  refine congrArg Arrow.mk (map_injective ?_)
  have key : ∀ f : X ⟶ Y,
      ((show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
        (moduleTuples k).Obj from edge f).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
          (Chains.edge (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _) =
      homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map f) := fun f => by
    have h := underlying_ofOrderFunctor_map_edgePath
      (CoherentNerve.down.{u} 1 ⋙
        ComposableArrows.mk₁ ((toTuples k ⋙ tupleConstantForms k).map f))
      (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :)
    rw [underlying_map] at h
    refine Eq.trans ?_ ((homEquiv' _ _).symm_apply_eq.1 h)
    exact congrArg (((show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (moduleTuples k).Obj from edge f).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  refine (homEquiv' _ _).injective ((key f).symm.trans (Eq.trans ?_ (key g)))
  have hh : ∀ {S S' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (moduleTuples k).Obj}, S = S' → HEq
        ((S.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
          (Chains.edge (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _))
        ((S'.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
          (Chains.edge (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _)) := by
    rintro S _ rfl
    rfl
  exact eq_of_heq (hh h)

end DerivedGeometry.SemifreePair
