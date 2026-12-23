import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.StrictModelArrows
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.UnitSection
import Canon.Lemmas.DerivedGeometry.DeRhamLine.TowerMaps
import Canon.Lemmas.InfinityCat.Proofs.TowerModelCriterion
import Canon.Lemmas.InfinityCat.TransformationComponents

/-!
# The free crystal over a point and its thickenings

Over the diagram of a point of finite type and its thickenings the generators of the free
connection, transported from the point, give a map from the free module on them to the free
crystal, invertible at the point.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.generatorCycle y j`: the transported generators;
* `DerivedGeometry.DeRhamLine.exists_generatorsToCrystal`: the map to the crystal, invertible at
  the point.

The exponential map `expHom y n` acts on arrows and values by
`DerivedGeometry.StrictModels.mapArrow` and `DerivedGeometry.StrictModels.precompValues`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.Monadicity (objVertex)
open InfinityCat.sectionArrows (objPoint)

namespace DerivedGeometry

namespace SemifreeTuples

variable {k : Type u} [CommRing k] {J : Type (u + 1)} [SmallCategory J]
  {F G : J ⥤ SemifreeTuples k} (τ : F ⟶ G)

/-- At an object the section of a transformation is the edge of its component. -/
theorem cylinder_objPoint_transformationSection
    {η : nerve J ⟶ sectionArrows (moduleFamilyProj k)
      (CoherentNerve.nerveToCoherent (F ⋙ tupleConstantForms k))
      (CoherentNerve.nerveToCoherent (G ⋙ tupleConstantForms k))}
    (hη : sectionArrows.arrow η =
      CoherentNerve.transformationCylinder (Functor.whiskerRight τ (tupleConstantForms k)))
    (i : J) :
    sectionArrows.cylinder (objPoint i ≫ η) =
      snd _ _ ≫ SSet.yonedaEquiv.symm (edge (τ.app i)) := by
  refine (sectionArrows.cylinder_comp _ _).trans
    ((congrArg (fun g => objPoint i ▷ Δ[1] ≫ (β_ _ _).hom ≫ g) hη).trans
      ((CoherentNerve.vertex_transformationCylinder _ i).trans (congrArg (fun x =>
        snd _ _ ≫ SSet.yonedaEquiv.symm ((CoherentNerve.ofNerve (moduleTuples k).Obj).app _ x))
          (ComposableArrows.ext₁ rfl rfl ?_))))
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end SemifreeTuples

namespace DeRhamLine

variable {k : Type u} [Field k] [CharZero k] (y : (finitePoints k).FullSubcategory)

/-- The points of the diagram of the tower. -/
abbrev towerPoints : TowerIndex.{u} ⥤ LinePoint k :=
  towerDiagram y ⋙ (finitePoints k).ι

/-- The map from the point. -/
abbrev fromPoint (j : TowerIndex.{u}) : y.obj ⟶ (towerPoints y).obj j :=
  (towerPoints y).map (WithInitial.starInitial.to j)

/-- The generators of the free connection, transported from the point. -/
def generatorCycle (j : TowerIndex.{u}) (l : ULift.{u} ℕ) :
    (weylGenerator k).toSemifree.basis →₀ ((towerPoints y).obj j).alg :=
  pushLin (weylGenerator k) (fromPoint y j).toAlgHom ((towerPoints y).obj j).pt
    (displacement (fromPoint y j))
    (evalLin (weylGenerator k) y.obj.pt (weylGen (MvPolynomial (Fin 1) k) l.down))

/-- The transported generators have degree zero. -/
theorem generatorCycle_mem (j : TowerIndex.{u}) (l : ULift.{u} ℕ) :
    generatorCycle y j l ∈
      (fibreAt (weylGenerator k) ((towerPoints y).obj j).pt).toDGModule.deg 0 :=
  Set.mem_of_eq_of_mem
    (pushLin_evalLin _ (isNilpotent_displacement _) (apply_pt (fromPoint y j)) _)
    (transportGen_mem _ (isNilpotent_displacement _)
      ((weylGenerator k).toSemifree.single_mem (CommDGAlgCat.mem_degreeZeroDeg_zero _) rfl))

/-- The transported generators correspond under transport. -/
theorem pushLin_generatorCycle {i j : TowerIndex.{u}} (g : i ⟶ j) (l : ULift.{u} ℕ) :
    pushLin (weylGenerator k) ((towerPoints y).map g).toAlgHom ((towerPoints y).obj j).pt
        (displacement ((towerPoints y).map g)) (generatorCycle y i l) =
      generatorCycle y j l := by
  refine (pushLin_pushLin (weylGenerator k) _ _ _).trans ?_
  have h : fromPoint y i ≫ (towerPoints y).map g = fromPoint y j :=
    ((towerPoints y).map_comp _ _).symm.trans
      (congrArg (towerPoints y).map (WithInitial.starInitial.to_comp g))
  exact congrArg (fun p : y.obj ⟶ (towerPoints y).obj j =>
    pushLin (weylGenerator k) p.toAlgHom ((towerPoints y).obj j).pt (displacement p)
      (evalLin (weylGenerator k) y.obj.pt (weylGen (MvPolynomial (Fin 1) k) l.down))) h

/-- At the point the transported generators are the generators. -/
theorem generatorCycle_star (l : ULift.{u} ℕ) :
    generatorCycle y WithInitial.star l = weylGen y.obj.alg l.down := by
  have h : fromPoint y WithInitial.star = 𝟙 y.obj := by
    rw [fromPoint, show WithInitial.starInitial.to (WithInitial.star : TowerIndex.{u}) = 𝟙 _ from
      WithInitial.starInitial.hom_ext _ _]
    exact (towerPoints y).map_id _
  refine (congrArg (fun p : y.obj ⟶ y.obj => pushLin (weylGenerator k) p.toAlgHom y.obj.pt
    (displacement p) (evalLin (weylGenerator k) y.obj.pt
      (weylGen (MvPolynomial (Fin 1) k) l.down))) h).trans ?_
  rw [pushLin_evalLin _ (isNilpotent_displacement _) (apply_pt (𝟙 y.obj)),
    show displacement (𝟙 y.obj) = 0 by simp [displacement], transportGen_zero, evalLin_weylGen]

/-- The map to the crystal at a point given by cycles gives an invertible edge when its map of
modules is a quasi-isomorphism. -/
theorem isInvertibleEdge_edge_crystalHom {W : ConnectionModule (lineDerivation k)}
    {R : CommDGAlgCat.{u} k} {ι : Type u} (z : LinePoint k)
    (ψ : R ⟶ ((pointsModel k).obj z).1) (v : ι → W.toSemifree.basis →₀ z.alg)
    (hv : ∀ i, v i ∈ (fibreAt W z.pt).toDGModule.deg 0)
    (hd : ∀ i, (fibreAt W z.pt).toDGModule.d (v i) = 0)
    (hq : ∀ a, DGModule.quasiIsomorphisms _ (crystalLift W z ψ v hv hd a)) :
    (moduleFamily k).IsInvertibleEdge (SemifreeTuples.edge (crystalHom W z ψ v hv hd)) := by
  let X : SemifreeOperators ((pointsModel k).obj z).1 :=
    ⟨FinPtd.of 1, fun _ => (freeModule R ι).baseChange ψ.hom⟩
  let Y : SemifreeOperators ((pointsModel k).obj z).1 :=
    ⟨FinPtd.of 1, fun a => crystalModule W z a⟩
  let G : X ⟶ Y := ⟨ModuleTuple.unaryHom (X := X.toModuleTuple) (Y := Y.toModuleTuple) (𝟙 _)
    (𝟙 _) id (fun j => ModuleTuple.fibre_id j)
    fun a => ModuleTuple.toRestrictId (crystalLift W z ψ v hv hd a), rfl⟩
  exact SemifreeTuples.isInvertibleEdge_edge (R := (pointsModel k).obj z) G
    (isQuasiIso_unaryHom_id (n := FinPtd.of 1) (crystalLift W z ψ v hv hd) hq)

/-- At the point the generators go to the free crystal by a quasi-isomorphism. -/
theorem quasiIsomorphisms_crystalLift_star (a : Fin 1) :
    DGModule.quasiIsomorphisms _ (crystalLift (weylGenerator k)
      ((towerPoints y).obj WithInitial.star) ((towerStructureMap y).app WithInitial.star)
      (generatorCycle y WithInitial.star) (generatorCycle_mem y _)
      (fun _ => d_fibreAt_weylGenerator k _ _) a) := by
  let A := CommDGAlgCat.ofAlgebra k y.obj.alg
  let π := (resolutionProj A).hom
  let U := (freeModule ((pointsModel k).obj y.obj).1 (ULift.{u} ℕ)).baseChange
    ((towerStructureMap y).app WithInitial.star).hom
  let Q := crystalResolution (weylGenerator k) y.obj a
  let g : U.toDGModule ⟶ Q.Q.toDGModule := crystalLift (weylGenerator k)
    ((towerPoints y).obj WithInitial.star) ((towerStructureMap y).app WithInitial.star)
    (generatorCycle y WithInitial.star) (generatorCycle_mem y _)
    (fun _ => d_fibreAt_weylGenerator k _ _) a
  have hs := CellExtension.Factorization.exists_proj_eq (fromGround A)
    (fun _ hm _ hc => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne hc)
  have hk : ∀ (m : ℤ) (a : (semifreeResolution A).obj.carrier),
      a ∈ (semifreeResolution A).obj.deg (m - 1) → π.toAlgHom a = 0 →
        (semifreeResolution A).obj.d a = 0 → ∃ c ∈ (semifreeResolution A).obj.deg m,
          π.toAlgHom c = 0 ∧ (semifreeResolution A).obj.d c = a := by
    intro m a ha h₀ hd
    obtain ⟨c, hc, hc₀, hdc⟩ := CellExtension.Factorization.exists_primitive (fromGround A)
      groundAlgebra_deg_eq_zero (m - 1) a ha h₀ hd
    exact ⟨c, (sub_add_cancel m 1) ▸ hc, hc₀, hdc⟩
  let f : U.toDGModule ⟶
      (fibreAt (weylGenerator k) y.obj.pt).toDGModule.restrictScalars π := g ≫ Q.map
  let h := DGModule.baseChangeLift π f
  have hgen : ∀ l : ULift.{u} ℕ, h.toLinearMap ((U.baseChange π).gen l).val =
      weylGen y.obj.alg l.down := fun l =>
    (DGModule.baseChangeLift_gen π f l).trans
      ((congrArg Q.map.toLinearMap (crystalLift_gen _ _ _ _ a l)).trans
        ((Q.map_sec _).trans (generatorCycle_star y l)))
  have hid : ∀ w : ULift.{u} ℕ →₀ y.obj.alg, h.toLinearMap w = w := fun w => by
    induction w using Finsupp.induction_linear with
    | zero => exact map_zero _
    | add x z hx hz => exact (map_add _ _ _).trans (congrArg₂ (· + ·) hx hz)
    | single l c =>
      let L : (ULift.{u} ℕ →₀ y.obj.alg) →ₗ[y.obj.alg] (ULift.{u} ℕ →₀ y.obj.alg) :=
        h.toLinearMap
      have hc : Finsupp.single l c = c • (Finsupp.single l (1 : y.obj.alg)) :=
        (Finsupp.smul_single_one _ _).symm
      have hg : L (Finsupp.single l 1) = Finsupp.single l 1 := hgen l
      exact ((congrArg L hc).trans (map_smul L c _)).trans
        ((congrArg (c • ·) hg).trans hc.symm)
  have hh : DGModule.quasiIsomorphisms A.obj h :=
    DGModule.quasiIsomorphisms_of_bijective
      ⟨fun a b e => ((hid a).symm.trans e).trans (hid b), fun b => ⟨b, hid b⟩⟩
      fun n b hb => ⟨b, hb, hid b⟩
  have hf : DGModule.quasiIsomorphisms _ f := by
    rw [← DGModule.toBaseChangeHom_baseChangeLift π f]
    exact (DGModule.quasiIsomorphisms _).comp_mem _ _
      (DGModule.isAcyclicSurjection_toBaseChangeHom_of_kernel π hs hk U).quasiIsomorphisms
      (DGModule.quasiIsomorphisms_restrictHom π hh)
  exact (DGModule.quasiIsomorphisms (semifreeResolution A).obj).of_postcomp g Q.map
    Q.quasiIsomorphisms_map hf

/-- **The generators map to the free crystal over the point and its thickenings, invertibly at
the point.** -/
theorem exists_generatorsToCrystal :
    ∃ ζ : nerve TowerIndex.{u} ⟶ sectionArrows (moduleFamilyProj k)
        (StrictModels.strictSection (towerStructureMap y) (generatorModule y))
        (towerMap y ≫ sectionsAt.value (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) (crystalSection (weylGenerator k))),
      ζ ≫ sectionArrows.proj _ _ _ = 𝟙 _ ∧
      (∀ j, sectionArrows.cylinder (objPoint j ≫ ζ) =
        snd _ _ ≫ SSet.yonedaEquiv.symm (SemifreeTuples.edge (crystalHom (weylGenerator k)
          ((towerPoints y).obj j) ((towerStructureMap y).app j) (generatorCycle y j)
          (generatorCycle_mem y j) (fun _ => d_fibreAt_weylGenerator k _ _)))) ∧
      IsInvertibleTransformation
        (sectionArrows.cylinder (objPoint (WithInitial.star : TowerIndex.{u}) ≫ ζ)) := by
  obtain ⟨η, hη, hη'⟩ := exists_crystalSection (weylGenerator k) (towerPoints y)
    (towerStructureMap y) (generatorCycle y) (generatorCycle_mem y)
    (fun _ _ => d_fibreAt_weylGenerator k _ _) fun g l => pushLin_generatorCycle y g l
  have hb : CoherentNerve.nerveToCoherent
      ((towerPoints y ⋙ crystalFunctor (weylGenerator k)) ⋙ tupleConstantForms k) =
      towerMap y ≫ sectionsAt.value (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) (crystalSection (weylGenerator k)) := by
    rw [value_crystalSection]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  have h := SemifreeTuples.cylinder_objPoint_transformationSection _ hη'
  refine hb ▸ ⟨η, hη, h, fun p => ?_⟩
  have := quasicategory_moduleFamily k
  refine (isInvertibleEdge_iff_edge _).2 ?_
  have he : SSet.yonedaEquiv (lift (SSet.const p) (𝟙 Δ[1]) ≫
      sectionArrows.cylinder (objPoint (WithInitial.star : TowerIndex.{u}) ≫ η)) =
      SemifreeTuples.edge ((crystalTransformation (weylGenerator k) (towerPoints y)
        (towerStructureMap y) (generatorCycle y) (generatorCycle_mem y)
        (fun _ _ => d_fibreAt_weylGenerator k _ _)
        fun g l => pushLin_generatorCycle y g l).app WithInitial.star) :=
    (congrArg (fun H => SSet.yonedaEquiv (lift (SSet.const p) (𝟙 Δ[1]) ≫ H)) (h _)).trans
      ((congrArg SSet.yonedaEquiv ((lift_snd_assoc _ _ _).trans (Category.id_comp _))).trans
        (Equiv.apply_symm_apply _ _))
  exact cast (congrArg (moduleFamily k).IsInvertibleEdge he.symm)
    (isInvertibleEdge_edge_crystalHom _ _ _ _ _ (quasiIsomorphisms_crystalLift_star y))

end DeRhamLine

end DerivedGeometry
