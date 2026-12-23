import Canon.DerivedGeometry.SupportCompatibility
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoherentBaseChange
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedFlat
import Canon.Lemmas.DerivedGeometry.IndProper.ValueTransport
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveRestriction
import Canon.Lemmas.DerivedGeometry.QCohSections
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.DerivedGeometry.SingularSupport.SmoothLocality
import Canon.Lemmas.DerivedGeometry.SingularSupport.VertexInvariance
import Canon.Lemmas.DerivedGeometry.SupportConditions.QuasiSmoothPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.SmoothPointsQuasicategory

/-!
# The family of supported coherent modules

Along a smooth map of affines over a prestack the base change of a coherent module with singular
support in a conical support condition is coherent with support in it.  So the supported coherent
modules over the affines smooth over the prestack form a coCartesian fibration.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Corollary 7.2.2.

## Main results

* `InfinityCat.isCoCartesianFibration_preimage_inf_fullSubcomplex`,
  `InfinityCat.isCoCartesianEdge_homOfLE_preimage_inf`: full subfamilies over part of the base.
* `DerivedGeometry.Prestack.isCoCartesianFibration_supportedModulesProj`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace InfinityCat

variable {X B : SSet.{u}} {q : X ⟶ B}

section

variable {A : B.Subcomplex} {P : Set (X _⦋0⦌)}
  {r : ((A.preimage q ⊓ InfinityCat.fullSubcomplex X P : X.Subcomplex) : SSet.{u}) ⟶ (A : SSet.{u})}

/-- Over a simplicial subset of the base a full subfamily is a full subfamily of the part of the
family there. -/
theorem exists_iso_preimage_inf_fullSubcomplex
    (hr : r ≫ A.ι = (A.preimage q ⊓ InfinityCat.fullSubcomplex X P).ι ≫ q) :
    ∃ θ : ((A.preimage q ⊓ InfinityCat.fullSubcomplex X P : X.Subcomplex) : SSet.{u}) ≅
        (InfinityCat.fullSubcomplex (A.preimage q : SSet.{u}) {x | x.1 ∈ P} : SSet.{u}),
      θ.hom ≫ (InfinityCat.fullSubcomplex _ _).ι = Subcomplex.homOfLE inf_le_left ∧
        θ.hom ≫ (InfinityCat.fullSubcomplex _ _).ι ≫ A.fromPreimage q = r := by
  let P' : Set ((A.preimage q : SSet.{u}) _⦋0⦌) := {x | x.1 ∈ P}
  refine ⟨⟨Subcomplex.lift (Subcomplex.homOfLE inf_le_left)
    (InfinityCat.range_le_fullSubcomplex _ fun x =>
      (InfinityCat.vertex_mem_fullSubcomplex_iff (P := P) _).1 x.2.2),
    Subcomplex.lift ((InfinityCat.fullSubcomplex _ P').ι ≫ (A.preimage q).ι) (le_inf ?_
      (InfinityCat.range_le_fullSubcomplex _ fun x =>
        (InfinityCat.vertex_mem_fullSubcomplex_iff (P := P') _).1 x.2)), rfl, rfl⟩, rfl, ?_⟩
  · rintro d _ ⟨x, rfl⟩
    exact x.1.2
  · rw [← cancel_mono A.ι, hr]
    rfl

end

variable (hq : IsCoCartesianFibration q) (A : B.Subcomplex) (P : Set (X _⦋0⦌))
  (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge q e → q.app _ e ∈ A.obj (op ⦋1⦌) →
    X.δ 1 e ∈ P → X.δ 0 e ∈ P)
  {r : ((A.preimage q ⊓ InfinityCat.fullSubcomplex X P : X.Subcomplex) : SSet.{u}) ⟶ (A : SSet.{u})}

include hq hP

/-- The vertices of the part over the subset are closed under pushforward there. -/
theorem isPushforwardClosed_fromPreimage :
    IsPushforwardClosed (A.fromPreimage q) {x : (A.preimage q : SSet.{u}) _⦋0⦌ | x.1 ∈ P} :=
  fun e he hs => hP e.1 ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hq
    (LeftLocalization.isPullback_fromPreimage q A) e).2 he) e.2 hs

/-- Over a simplicial subset of the base, a full subfamily of a coCartesian fibration that is
closed under the coCartesian edges lying over the subset is a coCartesian fibration. -/
theorem isCoCartesianFibration_preimage_inf_fullSubcomplex
    (hr : r ≫ A.ι = (A.preimage q ⊓ InfinityCat.fullSubcomplex X P).ι ≫ q) :
    IsCoCartesianFibration r := by
  obtain ⟨θ, -, hθ⟩ := exists_iso_preimage_inf_fullSubcomplex hr
  exact (isCoCartesianFibration_fullSubfamily
    (hq.of_isPullback (LeftLocalization.isPullback_fromPreimage q A))
    (isPushforwardClosed_fromPreimage hq A P hP)).of_isPullback
      (IsPullback.of_horiz_isIso ⟨hθ.trans (Category.comp_id r).symm⟩)

/-- A coCartesian edge of such a full subfamily is coCartesian in the family over the subset. -/
theorem isCoCartesianEdge_homOfLE_preimage_inf [Quasicategory (A : SSet.{u})]
    (hr : r ≫ A.ι = (A.preimage q ⊓ InfinityCat.fullSubcomplex X P).ι ≫ q)
    {e : ((A.preimage q ⊓ InfinityCat.fullSubcomplex X P : X.Subcomplex) : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge r e) :
    IsCoCartesianEdge (A.fromPreimage q) ((Subcomplex.homOfLE inf_le_left).app _ e) := by
  obtain ⟨θ, hθι, hθ⟩ := exists_iso_preimage_inf_fullSubcomplex hr
  have hqA := hq.of_isPullback (LeftLocalization.isPullback_fromPreimage q A)
  have hP' := isPushforwardClosed_fromPreimage hq A P hP
  rw [← hθι]
  exact isCoCartesianEdge_of_fullSubfamily hqA hP'
    ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
      (isCoCartesianFibration_fullSubfamily hqA hP')
      (IsPullback.of_horiz_isIso ⟨hθ.trans (Category.comp_id r).symm⟩) e).2 he)

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

omit [Algebra ℚ k] in
/-- A vertex of the family over an algebra and one position is the tuple of one module. -/
theorem exists_oneTuple_of_proj_eq {z : (moduleFamily k) _⦋0⦌}
    (hz : (moduleFamilyProj k).app _ z = (algebraVertex R, NFin.pt.{u + 1} 1)) :
    ∃ M : SemifreeModule R.1.obj, z = tupleVertex (oneTuple R M) := by
  let x : (moduleCategory R) _⦋0⦌ :=
    ⟨⟨z, (vertex_mem_fibre_iff (moduleFamilyToAlgebra k) _ _).2 (congrArg Prod.fst hz)⟩,
      (vertex_mem_fibre_iff (modProj (algebraVertex R)) _ _).2 (congrArg Prod.snd hz)⟩
  obtain ⟨M, hM⟩ := exists_eq_moduleObject x
  exact ⟨M, congrArg (fun x => (moduleCategoryIncl R).app (op ⦋0⦌) x) hM⟩

/-- The target of a coCartesian edge over a map of algebras is isomorphic, as a module over the
target, to the base change of its source. -/
theorem exists_hoObj_iso_baseChange_of_isCoCartesianEdge (φ : R.1 ⟶ S.1)
    {w : (moduleFamily k) _⦋1⦌} (hw : IsCoCartesianEdge (moduleFamilyProj k) w)
    (hp : (moduleFamilyProj k).app _ w =
      ((algebraEdge φ).edge, NFin.{u + 1}.σ 0 (NFin.pt 1)))
    {M : SemifreeModule R.1.obj} (hs : (moduleFamily k).δ 1 w = tupleVertex (oneTuple R M)) :
    ∃ z : (moduleCategory S) _⦋0⦌, (moduleCategoryIncl S).app _ z = (moduleFamily k).δ 0 w ∧
      Nonempty (hoObj (moduleObject S (M.baseChange φ.hom)) ≅ hoObj z) := by
  let c := baseChangeEdge φ 1 fun _ => M
  let B := (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1})
  have hwc : (moduleFamilyProj k).app _ w = (moduleFamilyProj k).app _ c :=
    hp.trans (Prestack.moduleFamilyProj_baseChangeEdge φ M).symm
  have hsc : (moduleFamily k).δ 1 w = (moduleFamily k).δ 1 c :=
    hs.trans (Prestack.δ_one_baseChangeEdge φ M).symm
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  have : SSet.Quasicategory B := quasicategory_tensorObj _ _
  have hc := isCoCartesianEdge_baseChangeEdge_proj φ 1 fun _ => M
  obtain ⟨σ, h₂, h₁, hσ⟩ := hc.exists_two_simplex w hsc (B.σ 1 ((moduleFamilyProj k).app _ c))
    (B.δ_comp_σ_succ_apply (1 : Fin 2) _) ((B.δ_comp_σ_self_apply (1 : Fin 2) _).trans hwc.symm)
  let d := (moduleFamily k).δ 0 σ
  have hd : IsCoCartesianEdge (moduleFamilyProj k) d :=
    IsCoCartesianEdge.second_of_triangle (innerFibration_moduleFamilyProj k) σ
      (h₂.symm ▸ hc) (h₁.symm ▸ hw)
  have hdp : (moduleFamilyProj k).app _ d =
      ((DGAlgebra k).σ 0 (algebraVertex S), NFin.{u + 1}.σ 0 (NFin.pt 1)) := by
    refine (SSet.δ_naturality_apply _ 0 σ).trans ((congrArg (fun t => B.δ 0 t) hσ).trans ?_)
    refine (B.δ_comp_σ_of_le_apply (i := 0) (j := 0) (Fin.zero_le _) _).trans ?_
    refine (congrArg (fun t => B.σ 0 (B.δ 0 t))
      (Prestack.moduleFamilyProj_baseChangeEdge φ M)).trans ?_
    refine Prod.ext (congrArg ((DGAlgebra k).σ 0) ?_) (congrArg (NFin.{u + 1}.σ 0) ?_)
    · exact (algebraEdge φ).tgt_eq
    · exact NFin.{u + 1}.δ_comp_σ_self_apply (i := (0 : Fin 1)) _
  obtain ⟨x, z, hx, hz, ⟨i⟩⟩ := exists_hoObj_iso_of_isCoCartesianEdge _ d hd hdp
  have hzw : (moduleCategoryIncl S).app _ z = (moduleFamily k).δ 0 w :=
    hz.trans (((moduleFamily k).δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans
      (congrArg ((moduleFamily k).δ 0) h₁))
  have hxc : (moduleCategoryIncl S).app _ x =
      (moduleCategoryIncl S).app _ (moduleObject S (M.baseChange φ.hom)) :=
    hx.trans ((((moduleFamily k).δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide)
      σ).symm.trans (congrArg ((moduleFamily k).δ 0) h₂)).trans
        (Prestack.δ_zero_baseChangeEdge φ M))
  obtain rfl : x = moduleObject S (M.baseChange φ.hom) := Subtype.ext (Subtype.ext hxc)
  exact ⟨z, hzw, ⟨i⟩⟩

/-- So it is coherent with support in a subset exactly when the base change is. -/
theorem isCoherentWithSupport_δ_zero_iff_of_isCoCartesianEdge (φ : R.1 ⟶ S.1)
    {w : (moduleFamily k) _⦋1⦌} (hw : IsCoCartesianEdge (moduleFamilyProj k) w)
    (hp : (moduleFamilyProj k).app _ w =
      ((algebraEdge φ).edge, NFin.{u + 1}.σ 0 (NFin.pt 1)))
    {M : SemifreeModule R.1.obj} (hs : (moduleFamily k).δ 1 w = tupleVertex (oneTuple R M))
    {N : Set (PrimeSpectrum (DG.SingularityRing S.1))} :
    IsCoherentWithSupport S N ((moduleFamily k).δ 0 w) ↔
      (M.baseChange φ.hom).toDGModule.IsCoherent ∧
        DG.mapSupport (M.baseChange φ.hom) ⊆ N := by
  obtain ⟨z, hzw, ⟨i⟩⟩ := exists_hoObj_iso_baseChange_of_isCoCartesianEdge φ hw hp hs
  rw [← hzw, ← isCoherentWithSupport_moduleObject_iff]
  exact ⟨IsCoherentWithSupport.of_iso (R := S) i, IsCoherentWithSupport.of_iso (R := S) i.symm⟩

namespace Prestack

variable {Y : Prestack k} {N : SupportCondition Y}

/-- Coherence with support in a conical support condition passes along the coCartesian edges of
the modules over the affines smooth over the prestack. -/
theorem isCoherentWithSupport_module_δ_zero (hN : IsConicalSupportCondition Y N)
    (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
    (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
      (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
        Function.Bijective (DG.tangentClassMap φ))
    {e : (modulesOverPoints Y : SSet.{u + 1}) _⦋1⦌}
    (he : IsCoCartesianEdge (modulesOverPoints.proj Y) e)
    {y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge y y')
    (hf : f.edge.1 = (modulesOverPoints.proj Y).app _ e)
    (hs : IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ y)) (N y)
      ((modulesOverPoints.module Y).app _ ((modulesOverPoints Y : SSet.{u + 1}).δ 1 e))) :
    IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ y')) (N y')
      ((modulesOverPoints.module Y).app _ ((modulesOverPoints Y : SSet.{u + 1}).δ 0 e)) := by
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((f.map (smoothPoints.algebra Y)).ofEq
    (algebraVertex_algebraOf _).symm (algebraVertex_algebraOf _).symm)
  have hflat : CommDGAlgCat.IsFlatMap φ :=
    isFlatMap_of_isFlat φ (hφ.symm ▸ (isSmooth_toAnimated_of_smoothPoints f.edge).1)
  let w := (modulesOverPoints.module Y).app _ e
  have sq := isPullback_modulesOverPoints Y
  have hw : IsCoCartesianEdge (moduleFamilyProj k) w :=
    (Straightening.isCoCartesianEdge_app_iff_of_isPullback
      (isCoCartesianFibration_moduleFamilyProj k) sq e).2 he
  have hwp : (moduleFamilyProj k).app _ w =
      ((algebraEdge φ).edge, NFin.{u + 1}.σ 0 (NFin.pt 1)) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) e).trans (Prod.ext ?_ ?_)
    · exact (congrArg ((dgPoints.algebra Y).app _) hf).symm.trans hφ.symm
    · rfl
  have hsrc : (moduleFamilyProj k).app _ ((moduleFamily k).δ 1 w) =
      (algebraVertex (algebraOf ((smoothPoints.algebra Y).app _ y)), NFin.pt.{u + 1} 1) := by
    rw [SSet.δ_naturality_apply, hwp]
    exact Prod.ext (algebraEdge φ).src_eq (NFin.{u + 1}.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _)
  obtain ⟨M, hM⟩ := exists_oneTuple_of_proj_eq hsrc
  rw [SSet.δ_naturality_apply] at hs ⊢
  change IsCoherentWithSupport _ (N y) ((moduleFamily k).δ 1 w) at hs
  rw [hM] at hs
  obtain ⟨hMc, hMs⟩ := (isCoherentWithSupport_moduleObject_iff M).1 hs
  have := hnoeth y
  exact (isCoherentWithSupport_δ_zero_iff_of_isCoCartesianEdge φ hw hwp hM).2
    (isCoherent_and_mapSupport_baseChange hflat (hfin y) hMc (hrel y y' f φ hφ)
      (fun _ _ => N.mem_iff_of_liesOver f hφ) hMs)

/-- The conditions cutting out the supported modules pass along the coCartesian edges of the
modules over the points that lie over smooth maps. -/
theorem isCoherentWithSupport_δ_zero_of_mem (hN : IsConicalSupportCondition Y N)
    (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
    (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
      (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
        Function.Bijective (DG.tangentClassMap φ))
    {e : (modulesOverPoints Y : SSet.{u + 1}) _⦋1⦌}
    (he : IsCoCartesianEdge (modulesOverPoints.proj Y) e)
    (hfe : (modulesOverPoints.proj Y).app _ e ∈ (smoothPoints Y).obj (op ⦋1⦌))
    (hs : (modulesOverPoints Y : SSet.{u + 1}).δ 1 e ∈ {z | ∃ hz :
      (modulesOverPoints.proj Y).app _ z ∈ (smoothPoints Y).obj (op ⦋0⦌),
        IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ ⟨_, hz⟩)) (N ⟨_, hz⟩)
          ((modulesOverPoints.module Y).app _ z)}) :
    (modulesOverPoints Y : SSet.{u + 1}).δ 0 e ∈ {z | ∃ hz :
      (modulesOverPoints.proj Y).app _ z ∈ (smoothPoints Y).obj (op ⦋0⦌),
        IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ ⟨_, hz⟩)) (N ⟨_, hz⟩)
          ((modulesOverPoints.module Y).app _ z)} := by
  obtain ⟨hz, hs⟩ := hs
  have key : ∀ (p : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (hp : p ∈ (smoothPoints Y).obj (op ⦋0⦌))
      (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (_ : p = y.1) (m : (moduleFamily k) _⦋0⦌),
      IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ ⟨p, hp⟩)) (N ⟨p, hp⟩) m ↔
        IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ y)) (N y) m := by
    rintro _ hp y rfl m
    rfl
  let f : (smoothPoints Y : SSet.{u + 1}) _⦋1⦌ := ⟨_, hfe⟩
  have h : ∀ i, (modulesOverPoints.proj Y).app _ ((modulesOverPoints Y : SSet.{u + 1}).δ i e) =
      ((smoothPoints Y : SSet.{u + 1}).δ i f).1 := fun i => SSet.δ_naturality_apply _ i e
  have ht := (h 0).symm ▸ ((smoothPoints Y : SSet.{u + 1}).δ 0 f).2
  exact ⟨ht, (key _ ht _ (h 0) _).2 (isCoherentWithSupport_module_δ_zero hN hnoeth hfin hrel he
    (SSet.Edge.mk' f) rfl ((key _ hz _ (h 1) _).1 hs))⟩

variable (Y N)

/-- **The supported coherent modules form a coCartesian fibration** over the affines smooth over
the prestack, for a support condition compatible with smooth maps. -/
theorem isCoCartesianFibration_supportedModulesProj (hN : IsConicalSupportCondition Y N)
    (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
    (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
      (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
        Function.Bijective (DG.tangentClassMap φ)) :
    IsCoCartesianFibration (supportedModulesProj Y N) := by
  exact isCoCartesianFibration_preimage_inf_fullSubcomplex
    ((isCoCartesianFibration_moduleFamilyProj k).of_isPullback (isPullback_modulesOverPoints Y))
    (smoothPoints Y) _ (fun e he hfe hs => isCoherentWithSupport_δ_zero_of_mem hN hnoeth hfin hrel
      he hfe hs) (Subcomplex.lift_ι _ _)

variable {Y N}

/-- **Its coCartesian edges are the base changes**: over the map of algebras of a smooth map the
target of a coCartesian edge is the base change of its source. -/
theorem exists_hoObj_iso_baseChange_of_supportedModulesProj (hN : IsConicalSupportCondition Y N)
    (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
    (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
      (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
        Function.Bijective (DG.tangentClassMap φ))
    {e : (supportedModules Y N : SSet.{u + 1}) _⦋1⦌}
    (he : IsCoCartesianEdge (supportedModulesProj Y N) e) (φ : R.1 ⟶ S.1)
    (hφ : (algebraEdge φ).edge =
      (smoothPoints.algebra Y).app _ ((supportedModulesProj Y N).app _ e))
    {M : SemifreeModule R.1.obj} (hM : (modulesOverPoints.module Y).app _
      ((supportedModules Y N : SSet.{u + 1}).δ 1 e).1 =
        (moduleCategoryIncl R).app _ (moduleObject R M)) :
    ∃ z : (moduleCategory S) _⦋0⦌, (moduleCategoryIncl S).app _ z =
        (modulesOverPoints.module Y).app _ ((supportedModules Y N : SSet.{u + 1}).δ 0 e).1 ∧
      Nonempty (hoObj (moduleObject S (M.baseChange φ.hom)) ≅ hoObj z) := by
  have := quasicategory_smoothPoints Y
  have sq := isPullback_modulesOverPoints Y
  have hq := (isCoCartesianFibration_moduleFamilyProj k).of_isPullback sq
  have he' := (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq
    (LeftLocalization.isPullback_fromPreimage _ (smoothPoints Y)) _).2
      (isCoCartesianEdge_homOfLE_preimage_inf hq (smoothPoints Y) _
        (fun e he hfe hs => isCoherentWithSupport_δ_zero_of_mem hN hnoeth hfin hrel he hfe hs)
        (Subcomplex.lift_ι _ _) he)
  have hw := (Straightening.isCoCartesianEdge_app_iff_of_isPullback
    (isCoCartesianFibration_moduleFamilyProj k) sq e.1).2 he'
  have hp : (moduleFamilyProj k).app _ ((modulesOverPoints.module Y).app _ e.1) =
      ((algebraEdge φ).edge, NFin.{u + 1}.σ 0 (NFin.pt 1)) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) e.1).trans (Prod.ext ?_ ?_)
    · exact hφ.symm
    · rfl
  obtain ⟨z, hz, i⟩ := exists_hoObj_iso_baseChange_of_isCoCartesianEdge φ hw hp
    ((SSet.δ_naturality_apply (modulesOverPoints.module Y) 1 e.1).symm.trans hM)
  exact ⟨z, hz.trans (SSet.δ_naturality_apply (modulesOverPoints.module Y) 0 e.1).symm, i⟩

end Prestack

end DerivedGeometry

end
