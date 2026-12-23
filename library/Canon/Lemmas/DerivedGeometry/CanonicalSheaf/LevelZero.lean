import Canon.DerivedGeometry.CanonicalSheaf
import Canon.Lemmas.DerivedGeometry.DG.LevelZeroHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges

/-!
# Level zero of the forms along a localisation

At level zero of the forms a tuple has the homology of degree zero of its algebra, and a
coCartesian edge of single modules over a flat localisation localises the homology.

## Main results

* `DerivedGeometry.levelZeroEquiv v`: the homology algebra at level zero.
* `DerivedGeometry.exists_levelZero_localisation`: the map at level zero of a localisation.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The homology of degree zero at level zero of a tuple is that of its algebra. -/
def levelZeroEquiv (v : (moduleFamily k) _⦋0⦌) :
    (algebraOf ((moduleFamilyToAlgebra k).app _ v)).1.zeroHomology ≃ₐ[k]
      (levelZeroTuple v).alg.zeroHomology :=
  AlgEquiv.ofBijective _ (zeroHomologyMap_constIncl_bijective _)

namespace SemifreePair

variable {X Y : SemifreePair k} (f : X ⟶ Y)

/-- The map of tuples of the edge of a map of pairs. -/
theorem underlying_edge_map :
    ((CoherentNerve.underlying
      (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
        (moduleTuples k).Obj from edge f)).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) :
        @Quiver.Hom (moduleTuples k).Obj _ X.tuple Y.tuple) =
      (toTuples k ⋙ tupleConstantForms k).map f :=
  CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _

/-- The value at level zero of the extension of a map of pairs on a constant. -/
theorem single_tupleExtension_zero {n : ℤ} {u : X.module.toDGModule.carrier}
    (hu : u ∈ X.module.toDGModule.deg n) (a : Fin 1) :
    ((tupleExtension (tupleHom f) (op ⦋0⦌)).maps a).single a n
        (X.module.toBaseChange ((constIncl X.alg.1).app (op ⦋0⦌)).hom u)
        (X.module.toBaseChange_mem _ hu) =
      Y.module.toBaseChange ((constIncl Y.alg.1).app (op ⦋0⦌)).hom
        (DGModuleOver.Hom.apply f u) :=
  have hfib : fibre (tupleExtension (tupleHom f) (op ⦋0⦌)).indexHom a = {a} := by
    rw [tupleExtension_indexHom]
    exact ModuleTuple.fibre_id.{u} a
  (rfl : _ = (ModuleTuple.onDegree (tupleExtension (tupleHom f) (op ⦋0⦌)) hfib n
      ⟨_, X.module.toBaseChange_mem _ hu⟩).1).trans
    (coe_onDegree_tupleExtension f (op ⦋0⦌) a hfib hu)

variable (X) in
/-- The homology of degree zero at level zero of a pair is that of its algebra. -/
def levelRingEquiv : X.alg.1.zeroHomology ≃ₐ[k] (X.tuple.level (op ⦋0⦌)).alg.zeroHomology :=
  AlgEquiv.ofBijective _ (zeroHomologyMap_constIncl_bijective X.alg.1)

/-- The identifications at level zero commute with maps of pairs. -/
theorem zeroHomologyMap_tupleExtension_levelRingEquiv (z : X.alg.1.zeroHomology) :
    CommDGAlgCat.zeroHomologyMap (tupleExtension (tupleHom f) (op ⦋0⦌)).algHom
        (levelRingEquiv X z) =
      levelRingEquiv Y (CommDGAlgCat.zeroHomologyMap (algMap f) z) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  show CommDGAlgCat.zeroHomologyMap (tupleExtension (tupleHom f) (op ⦋0⦌)).algHom
      (CommDGAlgCat.zeroHomologyMap _ (CommDGAlgCat.toZeroHomology _ z)) =
    CommDGAlgCat.zeroHomologyMap _ (CommDGAlgCat.zeroHomologyMap _
      (CommDGAlgCat.toZeroHomology _ z))
  rw [tupleExtension_algHom]
  refine congrArg (CommDGAlgCat.toZeroHomology _) (Subtype.ext ?_)
  exact congrArg (fun φ => φ.hom.toAlgHom z.1) (constIncl_formsMap (algMap f) (op ⦋0⦌))

variable [Algebra ℚ k]

/-- At level zero the extension of a coCartesian map of pairs over a flat localisation localises:
its map of algebras inverts the element and the torsion of the element is the kernel on
homology. -/
theorem exists_tupleExtension_zero_localisation (hflat : CommDGAlgCat.IsFlatMap (algMap f))
    (hco : IsCoCartesianEdge (moduleFamilyProj k) (edge f))
    (G : X.tuple.level (op ⦋0⦌) ⟶ Y.tuple.level (op ⦋0⦌))
    (hG : G = tupleExtension (tupleHom f) (op ⦋0⦌)) (a : X.alg.1.zeroHomology)
    (hloc : letI := (CommDGAlgCat.zeroHomologyMap (algMap f)).toRingHom.toAlgebra;
      IsLocalization.Away a Y.alg.1.zeroHomology)
    (r : (X.tuple.level (op ⦋0⦌)).alg.zeroHomology)
    (hr : CommDGAlgCat.zeroHomologyMap ((constIncl X.alg.1).app (op ⦋0⦌)) a = r) :
    (letI := (CommDGAlgCat.zeroHomologyMap G.algHom).toRingHom.toAlgebra;
      IsLocalization.Away r (Y.tuple.level (op ⦋0⦌)).alg.zeroHomology) ∧
    ∀ i : Fin 1, G.indexHom i = some i ∧
      ∀ n, ∃ g : ((X.tuple.level (op ⦋0⦌)).obj i).homology n
          →ₛₗ[(CommDGAlgCat.zeroHomologyMap G.algHom).toRingHom]
          ((Y.tuple.level (op ⦋0⦌)).obj i).homology n,
        (∀ x, ∃ x' : ((Y.tuple.level (op ⦋0⦌)).obj i).cycles n,
          (G.maps i).single i n x.1 x.2.1 = x'.1 ∧
            g (QuotientAddGroup.mk x) = QuotientAddGroup.mk x') ∧
        ∀ c, g c = 0 → ∃ m : ℕ, r ^ m • c = 0 := by
  subst hG hr
  let ψ := CommDGAlgCat.zeroHomologyMap (tupleExtension (tupleHom f) (op ⦋0⦌)).algHom
  let cX := levelRingEquiv X
  let cY := levelRingEquiv Y
  have hsq : ∀ z, ψ (cX z) = cY (CommDGAlgCat.zeroHomologyMap (algMap f) z) :=
    zeroHomologyMap_tupleExtension_levelRingEquiv f
  let := (CommDGAlgCat.zeroHomologyMap (algMap f)).toRingHom.toAlgebra
  have : IsLocalization.Away a Y.alg.1.zeroHomology := hloc
  refine ⟨?_, fun i => ⟨?_, fun n => ?_⟩⟩
  · let := ψ.toRingHom.toAlgebra
    refine IsLocalization.Away.mk _ ?_ (fun s => ?_) fun x y hxy => ?_
    · show IsUnit (ψ (cX a))
      rw [hsq]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Y.alg.1.zeroHomology) a).map cY
    · obtain ⟨s, rfl⟩ := cY.surjective s
      obtain ⟨m, x, hx⟩ := IsLocalization.Away.surj a s
      refine ⟨m, cX x, ?_⟩
      show cY s * ψ (cX a) ^ m = ψ (cX x)
      rw [hsq, hsq, ← map_pow, ← map_mul]
      exact congrArg cY hx
    · obtain ⟨x, rfl⟩ := cX.surjective x
      obtain ⟨y, rfl⟩ := cX.surjective y
      obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers a)
        (cY.injective ((hsq x).symm.trans (hxy.trans (hsq y))))
      refine ⟨m, ?_⟩
      show cX a ^ m * cX x = cX a ^ m * cX y
      rw [← map_pow, ← map_mul, ← map_mul]
      exact congrArg cX hm
  · rw [tupleExtension_indexHom]
    rfl
  · let g₀ := DGModule.homologyMapAlong (algMap f) (DGModuleOver.Hom.map f) n
    have hg₀ := (isCoCartesianEdge_edge_proj_iff_isSemilinearBaseChange f hflat).1 hco n
    let eX : X.module.toDGModule.homology n →ₛₗ[cX.toAlgHom.toRingHom]
        ((X.tuple.level (op ⦋0⦌)).obj i).homology n := DGModule.homologyMapAlong ((constIncl X.alg.1).app (op ⦋0⦌))
      (DGModule.toBaseChangeHom ((constIncl X.alg.1).app (op ⦋0⦌)).hom X.module) n
    let eY : Y.module.toDGModule.homology n →ₛₗ[cY.toAlgHom.toRingHom]
        ((Y.tuple.level (op ⦋0⦌)).obj i).homology n := DGModule.homologyMapAlong ((constIncl Y.alg.1).app (op ⦋0⦌))
      (DGModule.toBaseChangeHom ((constIncl Y.alg.1).app (op ⦋0⦌)).hom Y.module) n
    let E : X.module.toDGModule.homology n ≃+ ((X.tuple.level (op ⦋0⦌)).obj i).homology n :=
      AddEquiv.ofBijective eX.toAddMonoidHom
      (homologyMapAlong_toLevel_bijective X.module n)
    have hE : ∀ c, eX (E.symm c) = c := E.apply_symm_apply
    have hlin : ∀ (s : X.alg.1.zeroHomology) c, E.symm (cX s • c) = s • E.symm c := fun s c =>
      E.injective ((E.apply_symm_apply _).trans
        ((congrArg (cX s • ·) (hE c).symm).trans (eX.map_smulₛₗ s _).symm))
    let g : ((X.tuple.level (op ⦋0⦌)).obj i).homology n →ₛₗ[ψ.toRingHom]
        ((Y.tuple.level (op ⦋0⦌)).obj i).homology n :=
      { toFun := fun c => eY (g₀ (E.symm c))
        map_add' := fun c c' => ((congrArg eY ((congrArg g₀ (map_add E.symm c c')).trans
          (map_add g₀ _ _))).trans (map_add eY _ _))
        map_smul' := fun s c => by
          obtain ⟨s, rfl⟩ := cX.surjective s
          refine (congrArg eY ((congrArg g₀ (hlin s c)).trans (g₀.map_smulₛₗ s _))).trans ?_
          refine (eY.map_smulₛₗ _ _).trans ?_
          exact congrArg (· • eY (g₀ (E.symm c))) (hsq s).symm }
    refine ⟨g, fun x => ?_, fun c hc => ?_⟩
    · obtain ⟨x, hx⟩ := x
      obtain ⟨u, rfl⟩ := DGModule.toLevel_bijective_zero.2 x
      have hu := mem_cycles_toLevel_zero_iff.1 hx
      refine ⟨DGModule.cyclesMapAlong ((constIncl Y.alg.1).app (op ⦋0⦌))
        (DGModule.toBaseChangeHom ((constIncl Y.alg.1).app (op ⦋0⦌)).hom Y.module) n
        (DGModule.cyclesMapAlong (algMap f) (DGModuleOver.Hom.map f) n ⟨u, hu⟩),
        single_tupleExtension_zero f hu.1 i, ?_⟩
      exact congrArg (fun c => eY (g₀ c))
        (show E.symm _ = QuotientAddGroup.mk ⟨u, hu⟩ from E.symm_apply_eq.2 rfl)
    · obtain ⟨m, hm⟩ := hg₀.exists_pow_smul_eq_zero hloc
        ((homologyMapAlong_toLevel_bijective Y.module n).1 (hc.trans (map_zero eY).symm))
      refine ⟨m, E.symm.injective (Eq.trans ?_ (map_zero E.symm).symm)⟩
      refine (congrArg (fun t => E.symm (t • c)) (map_pow cX a m).symm).trans ((hlin _ c).trans hm)

end SemifreePair

/-- The map at level zero of the edge of a map of pairs is the extension of the map. -/
theorem levelZeroMap_edge {X Y : SemifreePair k} (f : X ⟶ Y) :
    levelZeroMap (SSet.Edge.mk' (SemifreePair.edge f)) =
      tupleExtension (SemifreePair.tupleHom f) (op ⦋0⦌) := by
  refine Eq.trans ((Category.id_comp _).trans (Category.comp_id _)) ?_
  exact congrArg (fun m : @Quiver.Hom (moduleTuples k).Obj _ X.tuple Y.tuple =>
      m.1.app (op ⦋0⦌)) (SemifreePair.underlying_edge_map f)

/-- The map at level zero of an edge that is that of a map of pairs is the extension of the
map. -/
theorem levelZeroMap_eq_tupleExtension {X Y : SemifreePair k}
    (E : SSet.Edge ((SemifreePair.toFamily k).app _ (ComposableArrows.mk₀ X))
      ((SemifreePair.toFamily k).app _ (ComposableArrows.mk₀ Y)))
    {f : X ⟶ Y} (hf : SemifreePair.edge f = E.edge) :
    levelZeroMap E = tupleExtension (SemifreePair.tupleHom f) (op ⦋0⦌) := by
  obtain ⟨e, he₁, he₂⟩ := E
  subst hf
  exact levelZeroMap_edge f

variable [Algebra ℚ k]

set_option maxHeartbeats 400000 in
/-- Along a coCartesian edge of single modules over a flat map inverting an element of `H₀`, the
map at level zero inverts the element, keeps the position, and is semilinear on homology with
kernel the torsion of the element. -/
theorem exists_levelZero_localisation {v w : (moduleFamily k) _⦋0⦌} (E : SSet.Edge v w)
    (hE : E.edge ∈ (singleModules k).obj (op ⦋1⦌))
    (hco : IsCoCartesianEdge (moduleFamilyProj k) E.edge)
    {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ : (algebraOf ((moduleFamilyToAlgebra k).app _ v)).1 ⟶ S.1)
    (hflat : CommDGAlgCat.IsFlatMap φ)
    (hφ : (moduleFamilyToAlgebra k).app _ E.edge = (algebraEdge φ).edge)
    (r : (levelZeroTuple v).alg.zeroHomology)
    (hloc : letI := (CommDGAlgCat.zeroHomologyMap φ).toRingHom.toAlgebra;
      IsLocalization.Away ((levelZeroEquiv v).symm r) S.1.zeroHomology) :
    (letI := (CommDGAlgCat.zeroHomologyMap (levelZeroMap E).algHom).toRingHom.toAlgebra;
      IsLocalization.Away r (levelZeroTuple w).alg.zeroHomology) ∧
    ∀ i, ∃ j, (levelZeroMap E).indexHom i = some j ∧
      ∀ n, ∃ g : ((levelZeroTuple v).obj i).homology n
          →ₛₗ[(CommDGAlgCat.zeroHomologyMap (levelZeroMap E).algHom).toRingHom]
          ((levelZeroTuple w).obj j).homology n,
        (∀ x, ∃ x' : ((levelZeroTuple w).obj j).cycles n,
          ((levelZeroMap E).maps j).single i n x.1 x.2.1 = x'.1 ∧
            g (QuotientAddGroup.mk x) = QuotientAddGroup.mk x') ∧
        ∀ c, g c = 0 → ∃ m : ℕ, r ^ m • c = 0 := by
  obtain ⟨e, hsrc, htgt⟩ := E
  obtain ⟨X, Y, f, hf⟩ := SemifreePair.exists_edge_eq ⟨e, hE⟩
  subst hf
  subst hsrc htgt
  have halg : (algebraEdge (SemifreePair.algMap f)).edge = (algebraEdge φ).edge :=
    (Prestack.moduleFamilyToAlgebra_edge f).symm.trans hφ
  obtain rfl : Y.alg = S :=
    congrArg (fun s : (DGAlgebra k) _⦋1⦌ => simplexAlgebra s (1 : Fin 2)) halg
  obtain rfl : SemifreePair.algMap f = φ := by
    rw [← simplexMap_algebraEdge φ, ← simplexMap_algebraEdge (SemifreePair.algMap f)]
    congr 1
  obtain ⟨key₁, key₂⟩ := SemifreePair.exists_tupleExtension_zero_localisation f hflat hco
    (levelZeroMap (SSet.Edge.mk' (SemifreePair.edge f))) (levelZeroMap_edge f)
    ((levelZeroEquiv _).symm r) hloc r ((levelZeroEquiv _).apply_symm_apply r)
  exact ⟨key₁, fun i => ⟨i, key₂ i⟩⟩

end DerivedGeometry

end
