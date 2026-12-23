import Canon.Lemmas.InfinityCat.CatLimits.ConeJoin
import Canon.Lemmas.InfinityCat.CatLimits.ConeSpaceCylinder
import Canon.Lemmas.InfinityCat.CatLimits.ConeLegCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexTerminal

/-!
# The map from a slice to the space of cones given by a strict cone

A strict cone `U` from the object of a vertex `a` over a diagram `p` in a homotopy coherent nerve
gives a map over the nerve from the slice over `a` to the space of cones over `p`: a simplex that
ends at `a` is glued along `U` to the values of `p`.

## Main definitions and results

* `CoherentNerve.StrictCone.restrict`: restriction along a map of shapes.
* `CoherentNerve.StrictCone.coneMap`: the map from the slice to the space of cones, over the nerve
  (`coneMap_snd`), natural in the shape (`coneMap_comp_coneSpaceMap`); the legs of the image of
  the identity are the values of the strict cone (`coneLeg_coneMap_idVertex`).
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet Limits

namespace CoherentNerve.StrictCone

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K K' : SSet.{v}}
  {p : SSet.uliftFunctor.{max u v, v}.obj K ⟶ SimplicialNerve C}

/-- A strict cone restricted along a map of shapes. -/
def restrict {b : C} (U : StrictCone p b) (f : K' ⟶ K) :
    StrictCone (SSet.uliftFunctor.{max u v, v}.map f ≫ p) b where
  app {e} σ j {_} s := U.app (f.app e σ) j s
  app_map {e} σ j {_ _} θ s := U.app_map (f.app e σ) j θ s
  app_comp {e} σ i j {_} s w := U.app_comp (f.app e σ) i j s w
  app_push {e e'} φ σ j {d} s := by
    change (⟨_, U.app (f.app e' (K'.map φ σ)) j s⟩ : Σ b' : C, (sHom b b').obj d) = _
    rw [NatTrans.naturality_apply]
    exact U.app_push φ (f.app e σ) j s

variable {a : (SimplicialNerve C) _⦋0⦌} (U : StrictCone p (a.obj ⟨⟨0⟩⟩))

/-- The gluing at a simplex of the slice, a simplex of the shape and a cut. -/
noncomputable def joinData {e : SimplexCategoryᵒᵖ}
    (z : ((overVertex a ⊗ SSet.uliftFunctor.{max u v, v}.obj K) ⊗ Δ[1]).obj e) :
    ConeJoin C (ULift.{v} (Fin (e.unop.len + 1))) (ULift.{v} (Fin (e.unop.len + 2))) where
  src := z.1.1.1
  tgt := p.app e z.1.2
  incl := (overVertex.initialFace e.unop).toOrderHom.uliftMap
  top := ⟨Fin.last _⟩
  incl_le _ := ULift.up_le.2 (Fin.le_last _)
  cut := (stdSimplex.objEquiv z.2).toOrderHom.comp ⟨ULift.down, fun _ _ h => h⟩
  apex := a.obj ⟨⟨0⟩⟩
  apex_eq := congrArg (fun F : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin 1))) C => F.obj ⟨⟨0⟩⟩) z.1.1.2
  cone j {_} s := U.app z.1.2.down j s
  cone_map j {_ _} θ s := U.app_map z.1.2.down j θ s
  cone_comp i j {_} s w := U.app_comp z.1.2.down i j s w

/-- The gluings are compatible with the simplicial operators. -/
theorem joinData_map {e e' : SimplexCategoryᵒᵖ} (θ : e ⟶ e')
    (z : ((overVertex a ⊗ SSet.uliftFunctor.{max u v, v}.obj K) ⊗ Δ[1]).obj e) :
    (U.joinData (((overVertex a ⊗ SSet.uliftFunctor.{max u v, v}.obj K) ⊗ Δ[1]).map θ z)).functor =
      (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).comp SSet
        (U.joinData z).functor := by
  refine ConeJoin.functor_comap _ _ _ (overVertex.extendLast θ.unop).toOrderHom.uliftMap
    (fun k => ULift.ext _ _ (overVertex.extendLast_castSucc _ k.down))
    (ULift.ext _ _ (overVertex.extendLast_last _)) (fun _ => rfl) (fun _ _ _ _ => rfl) ?_ ?_
  · intro i j d s
    exact congrArg (fun F : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin (e'.unop.len + 1)))) C =>
        (⟨F.obj ⟨i⟩, F.obj ⟨j⟩, (F.map ⟨i⟩ ⟨j⟩).app d s⟩ : Σ X Y : C, (sHom X Y).obj d))
      (NatTrans.naturality_apply p θ z.1.2)
  · intro j d s
    exact congrArg (fun w : Σ b : C, (sHom (a.obj ⟨⟨0⟩⟩) b).obj d =>
      (⟨_, w.1, w.2⟩ : Σ X Y : C, (sHom X Y).obj d)) (U.app_push θ z.1.2.down j s)

/-- The legs of the family of cones over the slice. -/
noncomputable def cylinder :
    (overVertex a ⊗ SSet.uliftFunctor.{max u v, v}.obj K) ⊗ Δ[1] ⟶ SimplicialNerve C where
  app _ := ↾fun z => (U.joinData z).functor
  naturality e e' θ := by
    ext z
    exact U.joinData_map θ z

theorem ι₀_cylinder : ι₀ ≫ U.cylinder = fst _ _ ≫ overVertex.forget a := by
  ext e z
  exact ((U.joinData ((ι₀ : overVertex a ⊗ _ ⟶ _).app e z)).functor_of_zero fun _ => rfl)

theorem ι₁_cylinder : ι₁ ≫ U.cylinder = snd _ _ ≫ p := by
  ext e z
  exact ((U.joinData ((ι₁ : overVertex a ⊗ _ ⟶ _).app e z)).functor_of_one fun _ => rfl)

/-- The map from the slice to the space of cones given by a strict cone. -/
noncomputable def coneMap : overVertex a ⟶ coneSpace p :=
  (exists_coneSpaceCylinder_eq U.cylinder (overVertex.forget a) U.ι₀_cylinder
    U.ι₁_cylinder).choose

theorem coneSpaceCylinder_coneMap : coneSpaceCylinder U.coneMap = U.cylinder :=
  (exists_coneSpaceCylinder_eq U.cylinder (overVertex.forget a) U.ι₀_cylinder
    U.ι₁_cylinder).choose_spec.1

/-- The map to the space of cones is over the nerve. -/
theorem coneMap_snd : U.coneMap ≫ pullback.snd _ _ = overVertex.forget a :=
  (exists_coneSpaceCylinder_eq U.cylinder (overVertex.forget a) U.ι₀_cylinder
    U.ι₁_cylinder).choose_spec.2

/-- The map to the space of cones is natural in the shape. -/
theorem coneMap_comp_coneSpaceMap (f : K' ⟶ K) :
    U.coneMap ≫ ShapeIso.coneSpaceMap (SSet.uliftFunctor.{max u v, v}.map f) p =
      (U.restrict f).coneMap := by
  refine coneSpace_hom_ext_cylinder ?_ ?_
  · rw [coneSpaceCylinder_comp_coneSpaceMap, coneSpaceCylinder_coneMap,
      coneSpaceCylinder_coneMap]
    rfl
  · rw [Category.assoc, coneSpaceMap_comp_snd, coneMap_snd, coneMap_snd]

/-- The leg at `k` of the image of the identity, on the chain without intermediate vertex, is the
value of the strict cone at `k`. -/
theorem coneLeg_coneMap_idVertex (k : K _⦋0⦌) (d : SimplexCategoryᵒᵖ) :
    (fun F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C =>
      (⟨F.obj ⟨⟨0⟩⟩, F.obj ⟨⟨1⟩⟩, (F.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d
        (Chains.edge (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)) d)⟩ :
          Σ X Y : C, (sHom X Y).obj d))
      (InfinityCat.coneLeg (U.coneMap.app _ (overVertex.idVertex a)) (⟨k⟩ :
        (SSet.uliftFunctor.{max u v, v}.obj K) _⦋0⦌)).edge =
    ⟨a.obj ⟨⟨0⟩⟩, (p.app _ ⟨k⟩).obj ⟨⟨0⟩⟩,
      U.app k ⟨0⟩ (Chains.edge (⊥ : WithBot (ULift.{v} (Fin 1))) ↑(⟨0⟩ : ULift.{v} (Fin 1))
        bot_le d)⟩ := by
  have hc : coneSpaceCylinder (yonedaEquiv.symm (U.coneMap.app _ (overVertex.idVertex a))) =
      ((yonedaEquiv.symm (overVertex.idVertex a) ▷ _) ▷ Δ[1]) ≫ U.cylinder :=
    (congrArg coneSpaceCylinder (yonedaEquiv_symm_comp _ _).symm).trans
      ((coneSpaceCylinder_comp _ _).trans (congrArg _ U.coneSpaceCylinder_coneMap))
  refine (congrArg (fun F : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin 2))) C =>
      (⟨F.obj ⟨⟨0⟩⟩, F.obj ⟨⟨1⟩⟩, (F.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d
        (Chains.edge (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)) d)⟩ :
          Σ X Y : C, (sHom X Y).obj d))
    ((InfinityCat.coneLeg_edge _ _).trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app hc (op ⦋1⦌)) _))).trans ?_
  change (⟨_, _, ((U.joinData (((overVertex a).σ 0 (overVertex.idVertex a),
    (SSet.uliftFunctor.{max u v, v}.obj K).σ 0 ⟨k⟩), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      ).functor.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d _⟩ : Σ X Y : C, (sHom X Y).obj d) = _
  have : Subsingleton (ULift.{v} (Fin ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len + 1))) :=
    ⟨fun x y => ULift.ext _ _ (@Subsingleton.elim (Fin 1) _ x.down y.down)⟩
  rw [ConeJoin.functor_sigma _ _ _ (ε := 0) (ε' := 1) (Fin.zero_le _) rfl rfl]
  refine (sigma_sComp_congr ((sigma_castTarget _ _).trans ?_) ?_).trans
    (congrArg (fun w => (⟨_, _, w⟩ : Σ X Y : C, (sHom X Y).obj d)) (sId_comp _))
  · refine Eq.trans ?_ (congrArg (fun w => (⟨_, _, w⟩ : Σ X Y : C, (sHom X Y).obj d))
      (map_app_id a ⟨0⟩ d))
    exact map_app_sigma_congr a _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _) fun i =>
      Set.ext fun x => ⟨fun _ => Subsingleton.elim ⟨0⟩ x ▸ ((Chains.id _ d).obj i).left,
        fun _ => Subsingleton.elim _ x ▸ (Chains.push _ _ |>.obj i).left⟩
  · exact congrArg (fun w : Σ b : C, (sHom (a.obj ⟨⟨0⟩⟩) b).obj d =>
      (⟨_, w.1, w.2⟩ : Σ X Y : C, (sHom X Y).obj d))
        ((U.app_push (SimplexCategory.σ (0 : Fin 1)).op k ⟨1⟩ _).trans (congrArg
          (fun s => (⟨_, U.app k ⟨0⟩ s⟩ : Σ b : C, (sHom (a.obj ⟨⟨0⟩⟩) b).obj d))
          (Chains.eq_edge bot_le (fun x hx => by
            induction x with
            | bot => exact absurd hx (lt_irrefl _)
            | coe x => exact WithBot.coe_le_coe.2 (ULift.up_le.2 (Fin.zero_le _))) _)))

end CoherentNerve.StrictCone
