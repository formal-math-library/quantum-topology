import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.OrthogonalModules
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SupportedHomSystem
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyDetection
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyFlatness
import Canon.Lemmas.DerivedGeometry.DGModule.ValueShift
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject

/-!
# Orthogonality along coCartesian edges

Let `q` be a fibrewise Ind-completion of the supported coherent modules over the affines smooth
over a prestack and `x ⟶ x'` a coCartesian edge over an edge `y ⟶ y'` of them.  The maps to `x'`
from the base change of a supported module are the base change of the maps to `x`, so base change
keeps orthogonality; when such edges out of `y` cover the spectrum of `H₀` of its algebra,
orthogonality and vanishing are detected on them; and `x'` vanishes with `x`.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `DerivedGeometry.Prestack.IsOrthogonalModule.baseChange`: base change keeps orthogonality.
* `DerivedGeometry.Prestack.isOrthogonalModule_of_forall_baseChange`,
  `DerivedGeometry.Prestack.isZeroVertex_of_forall_coCartesianEdge`: detection on a cover.
* `DerivedGeometry.Prestack.isZeroVertex_of_coCartesianEdge`: vanishing is carried forward.
-/

universe u

open CategoryTheory Opposite Simplicial Limits SSet InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace DerivedGeometry

/-- Shifts commute with base change. -/
theorem SemifreeModule.baseChange_shift {k : Type u} [CommRing k] {A B : DGAlgCat.{u} k}
    (φ : A ⟶ B) (M : SemifreeModule A) (n : ℤ) :
    (M.shift n).baseChange φ = (M.baseChange φ).shift n := by
  have h : ∀ i, (M.shiftDifferential n i).mapRange φ.toAlgHom (map_zero _) =
      (M.baseChange φ).shiftDifferential n i := fun i => by
    refine Finsupp.ext fun (j : M.basis) => ?_
    show φ.toAlgHom ((((n.negOnePow : ℤ)) • M.suspend n (M.differential i)) j) =
      ((n.negOnePow : ℤ) • (M.baseChange φ).suspend n ((M.baseChange φ).differential i)) j
    rw [Finsupp.smul_apply, map_zsmul]
    refine (congrArg (fun z => (n.negOnePow : ℤ) • z) ?_).trans (Finsupp.smul_apply _ _ _).symm
    refine (congrArg φ.toAlgHom (M.suspend_apply_apply n (M.differential i) j)).trans ?_
    exact (SemifreeModule.twistPow_map φ n _).trans
      ((M.baseChange φ).suspend_apply_apply n ((M.baseChange φ).differential i) j).symm
  unfold SemifreeModule.shift
  conv_lhs => unfold SemifreeModule.baseChange
  dsimp only
  congr 1
  exact funext h

namespace Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}

omit [CharZero k] in
/-- An edge of affines smooth over a prestack is a diagram on an arrow. -/
theorem exists_edgeDiagram {y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge y y') :
    ∃ (D : Type (u + 1)) (_ : Category.{u + 1} D)
      (j : nerve D ⟶ (smoothPoints Y : SSet.{u + 1})) (d d' : D) (l : d ⟶ d'),
      j.app (op ⦋0⦌) (nerveEquiv.symm d) = y ∧ j.app (op ⦋0⦌) (nerveEquiv.symm d') = y' ∧
        j.app _ (nerve.edgeMk l).edge = f.edge := by
  let e := SSet.stdSimplex.isoNerve.{u + 1} 1
  let g : (Δ[1] : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}) :=
    SSet.yonedaEquiv.symm f.edge
  refine ⟨ULift.{u + 1} (Fin 2), inferInstance, e.inv ≫ g, ⟨0⟩, ⟨1⟩,
    homOfLE (Fin.zero_le (1 : Fin 2)), ?_, ?_, ?_⟩
  · have h : e.inv.app (op ⦋0⦌) (nerveEquiv.symm ⟨0⟩) =
        (Δ[1] : SSet.{u + 1}).map (SimplexCategory.δ 1).op (SSet.yonedaEquiv (𝟙 _)) :=
      SSet.stdSimplex.ext _ _ fun a => by fin_cases a; rfl
    show g.app _ (e.inv.app _ _) = y
    rw [h, NatTrans.naturality_apply g]
    refine (congrArg _ ?_).trans f.src_eq
    exact (SSet.yonedaEquiv_comp _ _).symm.trans (by simp [g])
  · have h : e.inv.app (op ⦋0⦌) (nerveEquiv.symm ⟨1⟩) =
        (Δ[1] : SSet.{u + 1}).map (SimplexCategory.δ 0).op (SSet.yonedaEquiv (𝟙 _)) :=
      SSet.stdSimplex.ext _ _ fun a => by fin_cases a; rfl
    show g.app _ (e.inv.app _ _) = y'
    rw [h, NatTrans.naturality_apply g]
    refine (congrArg _ ?_).trans f.tgt_eq
    exact (SSet.yonedaEquiv_comp _ _).symm.trans (by simp [g])
  · have h : e.inv.app (op ⦋1⦌) (nerve.edgeMk (x := (⟨0⟩ : ULift.{u + 1} (Fin 2))) (y := ⟨1⟩)
        (homOfLE (Fin.zero_le (1 : Fin 2)))).edge = SSet.yonedaEquiv (𝟙 _) :=
      SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl
    show g.app _ (e.inv.app _ _) = f.edge
    rw [h]
    exact (SSet.yonedaEquiv_comp _ _).symm.trans (by simp [g])

variable (hN : IsConicalSupportCondition Y N)
  (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
    (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
    (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
  (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
    (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
      Function.Bijective (DG.tangentClassMap φ))
  {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
  {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
  (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
  [Quasicategory (smoothPoints Y : SSet.{u + 1})] [InnerFibration q]

section Diagram

variable {D : Type (u + 1)} [Category.{u + 1} D] {j : nerve D ⟶ (smoothPoints Y : SSet.{u + 1})}
  {d d' : D} {x : (InfinityCat.fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1}) _⦋0⦌}
  {x' : (InfinityCat.fibre q (j.app _ (nerveEquiv.symm d')) : SSet.{u + 1}) _⦋0⦌}
  (l : d ⟶ d') {φ : (levelAlgebra j d).1 ⟶ (levelAlgebra j d').1}
  (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ (j.app _ (nerve.edgeMk l).edge))

omit [Quasicategory (smoothPoints Y : SSet.{u + 1})] [InnerFibration q] [CharZero k] in
/-- Orthogonality in a diagram. -/
theorem isOrthogonalObject_iff_pairValue
    {M : SemifreeModule (levelAlgebra j d).1.obj}
    (hM : IsSupportedPair j N d ⟨levelAlgebra j d, M⟩) :
    IsOrthogonalObject hi (j.app _ (nerveEquiv.symm d)) x (moduleObject _ M) ↔
      Subsingleton (pairValue hi.2.2.2.1.choose hM ⟶ HomotopyCategory.mk x) := by
  refine ⟨fun ⟨a, ha, h⟩ => ?_, fun h => ⟨levelVertex hM, rfl, h⟩⟩
  obtain rfl : a = levelVertex hM := Subtype.ext ha
  exact h

include hN hnoeth hfin hrel in
/-- **The maps to the target of a coCartesian edge are base changed from those to its source.** -/
theorem exists_isSemilinearBaseChange_pairValue (e : SSet.Edge x.1 x'.1)
    (he : q.app _ e.edge = j.app _ (nerve.edgeMk l).edge) (hec : IsCoCartesianEdge q e.edge)
    (hflat : CommDGAlgCat.IsFlatMap φ) (hφ : (algebraEdge φ).edge =
      (smoothPoints.algebra Y).app _ (j.app _ (nerve.edgeMk l).edge))
    {M : SemifreeModule (levelAlgebra j d).1.obj}
    (hM : IsSupportedPair j N d ⟨levelAlgebra j d, M⟩) :
    letI : ∀ e : D, Preadditive ((truncation 2).obj (InfinityCat.fibre q
        (j.app _ (nerveEquiv.symm e)) : SSet.{u + 1})).HomotopyCategory :=
      fun _ => indFibrePreadditive hnoeth hi _
    letI := homModule (pairScalars hi.2.2.2.1.choose hM hi.2.2.2.1.choose_spec)
      (HomotopyCategory.mk x)
    letI := homModule (pairScalars hi.2.2.2.1.choose
        (isSupportedPair_baseChange hN hnoeth hfin hrel l hφ hflat hM) hi.2.2.2.1.choose_spec)
      (HomotopyCategory.mk x')
    ∃ g : (pairValue hi.2.2.2.1.choose hM ⟶ HomotopyCategory.mk x)
        →ₛₗ[(CommDGAlgCat.zeroHomologyMap φ).toRingHom]
      (pairValue hi.2.2.2.1.choose
        (isSupportedPair_baseChange hN hnoeth hfin hrel l hφ hflat hM) ⟶ HomotopyCategory.mk x'),
      g.IsSemilinearBaseChange := by
  let : ∀ e : D, Preadditive ((truncation 2).obj (InfinityCat.fibre q
      (j.app _ (nerveEquiv.symm e)) : SSet.{u + 1})).HomotopyCategory :=
    fun _ => indFibrePreadditive hnoeth hi _
  let hM' := isSupportedPair_baseChange hN hnoeth hfin hrel l hφ hflat hM
  let eM := pairArrow hi.2.2.2.1.choose hM hM' l (SemifreePair.toBaseChange φ M) hφ
  have := isStronglyCocartesian_pairArrow hi.2.2.2.1.choose hi.2.2.1 l φ hφ hM hM'
  have := isStronglyCocartesian_edgeArrow e he hec
  obtain ⟨T, hT, hTadd⟩ := exists_transport_additive hN hnoeth hfin hrel hi
    ((nerve.edgeMk l).map j)
  obtain ⟨τ, hτc, hτ⟩ := exists_transportArrows l hT
  have hadd := (isFibreModel_fibreTo q j d).squareMap_add (isFibreModel_fibreTo q j d') eM
    (edgeArrow e he) l τ hτ
  have := hnoeth (j.app _ (nerveEquiv.symm d))
  have h := isSemilinearBaseChange_squareHom hi.2.2.2.1.choose hi.2.2.1 hi.2.2.2.1.choose_spec l φ
    hφ hM hM' (Iso.refl _) (Iso.refl _) eM hflat (hfin _)
    (isSupportedPair_baseChange hN hnoeth hfin hrel l hφ hflat)
    ⟨T, hT, hTadd⟩ (hi.2.2.2.2 _ _ _) (edgeArrow e he) hadd
  rw [← (RingHom.ext fun r => by simp [Iso.conjScalars] :
      (Iso.refl _).conjScalars (pairScalars hi.2.2.2.1.choose hM hi.2.2.2.1.choose_spec) =
        pairScalars hi.2.2.2.1.choose hM hi.2.2.2.1.choose_spec),
    ← (RingHom.ext fun r => by simp [Iso.conjScalars] :
      (Iso.refl _).conjScalars (pairScalars hi.2.2.2.1.choose hM' hi.2.2.2.1.choose_spec) =
        pairScalars hi.2.2.2.1.choose hM' hi.2.2.2.1.choose_spec)]
  exact ⟨_, h⟩

include hN hnoeth hfin hrel hφ in
/-- Base change keeps orthogonality, in a diagram. -/
theorem isOrthogonalObject_baseChange_diagram (e : SSet.Edge x.1 x'.1)
    (he : q.app _ e.edge = j.app _ (nerve.edgeMk l).edge) (hec : IsCoCartesianEdge q e.edge)
    (hflat : CommDGAlgCat.IsFlatMap φ) {M : SemifreeModule (levelAlgebra j d).1.obj}
    (h : IsOrthogonalObject hi (j.app _ (nerveEquiv.symm d)) x (moduleObject _ M)) :
    IsOrthogonalObject hi (j.app _ (nerveEquiv.symm d')) x'
      (moduleObject _ (M.baseChange φ.hom)) := by
  have := hnoeth (j.app _ (nerveEquiv.symm d))
  have hM : IsSupportedPair j N d ⟨levelAlgebra j d, M⟩ :=
    (isSupportedPair_iff M).2 ((isCoherentWithSupport_moduleObject_iff M).1 h.mem)
  let : ∀ e : D, Preadditive ((truncation 2).obj (InfinityCat.fibre q
      (j.app _ (nerveEquiv.symm e)) : SSet.{u + 1})).HomotopyCategory :=
    fun _ => indFibrePreadditive hnoeth hi _
  let hM' := isSupportedPair_baseChange hN hnoeth hfin hrel l hφ hflat hM
  let i₁ := homModule (pairScalars hi.2.2.2.1.choose hM hi.2.2.2.1.choose_spec)
    (HomotopyCategory.mk x)
  let i₂ := homModule (pairScalars hi.2.2.2.1.choose hM' hi.2.2.2.1.choose_spec)
    (HomotopyCategory.mk x')
  obtain ⟨g, hg⟩ :=
    exists_isSemilinearBaseChange_pairValue hN hnoeth hfin hrel hi l e he hec hflat hφ hM
  have := (isOrthogonalObject_iff_pairValue hi hM).1 h
  let := (CommDGAlgCat.zeroHomologyMap φ).toRingHom.toAlgebra
  exact (isOrthogonalObject_iff_pairValue hi _).2
    ((LinearMap.isSemilinearBaseChange_iff g).1 hg).2.subsingleton

include hN hnoeth hfin hrel hφ in
/-- Zero maps to the target make the annihilators of maps to the source generate the unit
ideal. -/
theorem map_ker_eq_top_diagram (e : SSet.Edge x.1 x'.1)
    (he : q.app _ e.edge = j.app _ (nerve.edgeMk l).edge) (hec : IsCoCartesianEdge q e.edge)
    (hflat : CommDGAlgCat.IsFlatMap φ) {M : SemifreeModule (levelAlgebra j d).1.obj}
    (hM : IsSupportedPair j N d ⟨levelAlgebra j d, M⟩)
    (h : IsOrthogonalObject hi (j.app _ (nerveEquiv.symm d')) x'
      (moduleObject _ (M.baseChange φ.hom)))
    (w : pairValue hi.2.2.2.1.choose hM ⟶ HomotopyCategory.mk x) :
    letI : ∀ e : D, Preadditive ((truncation 2).obj (InfinityCat.fibre q
        (j.app _ (nerveEquiv.symm e)) : SSet.{u + 1})).HomotopyCategory :=
      fun _ => indFibrePreadditive hnoeth hi _
    letI := homModule (pairScalars hi.2.2.2.1.choose hM hi.2.2.2.1.choose_spec)
      (HomotopyCategory.mk x)
    Ideal.map (CommDGAlgCat.zeroHomologyMap φ).toRingHom (LinearMap.ker (LinearMap.toSpanSingleton
      (CommDGAlgCat.zeroHomology (levelAlgebra j d).1) _ w)) = ⊤ := by
  let : ∀ e : D, Preadditive ((truncation 2).obj (InfinityCat.fibre q
      (j.app _ (nerveEquiv.symm e)) : SSet.{u + 1})).HomotopyCategory :=
    fun _ => indFibrePreadditive hnoeth hi _
  let hM' := isSupportedPair_baseChange hN hnoeth hfin hrel l hφ hflat hM
  let i₁ := homModule (pairScalars hi.2.2.2.1.choose hM hi.2.2.2.1.choose_spec)
    (HomotopyCategory.mk x)
  let i₂ := homModule (pairScalars hi.2.2.2.1.choose hM' hi.2.2.2.1.choose_spec)
    (HomotopyCategory.mk x')
  obtain ⟨g, hg⟩ :=
    exists_isSemilinearBaseChange_pairValue hN hnoeth hfin hrel hi l e he hec hflat hφ hM
  have := (isOrthogonalObject_iff_pairValue hi hM').1 h
  exact hg.map_eq_top hflat.flat_zeroHomologyMap (Subsingleton.elim _ _)

end Diagram

variable {hi} {y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
  {x : (InfinityCat.fibre q y : SSet.{u + 1}) _⦋0⦌}
  {x' : (InfinityCat.fibre q y' : SSet.{u + 1}) _⦋0⦌}

omit [Quasicategory (smoothPoints Y : SSet.{u + 1})] in
/-- The maps of algebras of smooth edges are flat. -/
theorem isFlatMap_of_smoothEdge (f : SSet.Edge y y')
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1)
    (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge) :
    CommDGAlgCat.IsFlatMap φ :=
  isFlatMap_of_isFlat φ (hφ.symm ▸ (isSmooth_toAnimated_of_smoothPoints f.edge).1)

include hN hnoeth hfin hrel in
/-- **Base change along a coCartesian edge keeps orthogonal objects.** -/
theorem IsOrthogonalObject.baseChange (f : SSet.Edge y y')
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1)
    (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge)
    (e : SSet.Edge x.1 x'.1) (he : q.app _ e.edge = f.edge) (hec : IsCoCartesianEdge q e.edge)
    {M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}
    (h : IsOrthogonalObject hi y x (moduleObject _ M)) :
    IsOrthogonalObject hi y' x' (moduleObject _ (M.baseChange φ.hom)) := by
  have hflat := isFlatMap_of_smoothEdge f φ hφ
  obtain ⟨D, _, j, d, d', l, rfl, rfl, hl⟩ := exists_edgeDiagram f
  exact isOrthogonalObject_baseChange_diagram hN hnoeth hfin hrel hi l
    (hφ.trans (congrArg _ hl.symm)) e (he.trans hl.symm) hec hflat h

include hN hnoeth hfin hrel in
/-- **Base change along a coCartesian edge keeps orthogonality.** -/
theorem IsOrthogonalModule.baseChange (f : SSet.Edge y y')
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1)
    (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge)
    (e : SSet.Edge x.1 x'.1) (he : q.app _ e.edge = f.edge) (hec : IsCoCartesianEdge q e.edge)
    {M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}
    (h : IsOrthogonalModule hi y x M) :
    IsOrthogonalModule hi y' x' (M.baseChange φ.hom) := fun n => by
  rw [← SemifreeModule.baseChange_shift]
  exact IsOrthogonalObject.baseChange hN hnoeth hfin hrel f φ hφ e he hec (h n)

/-- A supported module over a point, as an object of the supported ones. -/
abbrev supportedPointVertex
    {M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}
    (hM : moduleObject _ M ∈ supportedModuleObjects Y N y) :
    (InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N y) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨moduleObject _ M, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hM⟩

variable (hi) in
/-- The value of a supported module over a point, in the homotopy category of the fibre. -/
abbrev supportedPointValue {M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}
    (hM : moduleObject _ M ∈ supportedModuleObjects Y N y) :
    ((truncation 2).obj (InfinityCat.fibre q y : SSet.{u + 1})).HomotopyCategory :=
  (mapHo (pointValues hi y)).obj (HomotopyCategory.mk (supportedPointVertex hM))

variable (hi) in
/-- The endomorphism of the value given by a chain endomorphism of a supported module. -/
def supportedPointEnd {M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}
    (hM : moduleObject _ M ∈ supportedModuleObjects Y N y)
    (c : DGModule.homCycles M.toDGModule M.toDGModule 0) : End (supportedPointValue hi hM) :=
  (mapHo (pointValues hi y)).map (HomotopyCategory.homMk
    (SSet.Edge.mk (x₀ := supportedPointVertex hM) (x₁ := supportedPointVertex hM)
      ⟨(chainMapEdge c).edge, edge_mem_fullSubcomplex_of_mem (chainMapEdge c) hM hM⟩
      (Subtype.ext (chainMapEdge c).src_eq) (Subtype.ext (chainMapEdge c).tgt_eq)).toTruncated)

variable {M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}

omit [Quasicategory (smoothPoints Y : SSet.{u + 1})] [InnerFibration q] in
/-- **The ring of a point acts on the value of a supported module.** -/
theorem exists_pointScalars (hM : moduleObject _ M ∈ supportedModuleObjects Y N y) :
    letI := indFibrePreadditive hnoeth hi y
    ∃ act : CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1 →+*
        End (supportedPointValue hi hM), ∀ r (c : DGModule.homCycles M.toDGModule M.toDGModule 0),
      DGModule.homClass c = r • DGModule.homId M.toDGModule → act r =
        supportedPointEnd hi hM c := by
  obtain ⟨D, _, j, d, d', -, rfl, -, -⟩ := exists_edgeDiagram (SSet.Edge.id y)
  let : ∀ e : D, Preadditive ((truncation 2).obj (InfinityCat.fibre q
      (j.app _ (nerveEquiv.symm e)) : SSet.{u + 1})).HomotopyCategory :=
    fun _ => indFibrePreadditive hnoeth hi _
  have := hnoeth (j.app _ (nerveEquiv.symm d))
  have hM' : IsSupportedPair j N d ⟨levelAlgebra j d, M⟩ :=
    (isSupportedPair_iff M).2 ((isCoherentWithSupport_moduleObject_iff M).1 hM)
  refine ⟨pairScalars hi.2.2.2.1.choose hM' hi.2.2.2.1.choose_spec, fun r c hc => ?_⟩
  exact congrArg (pairMap hi.2.2.2.1.choose hM' hM') hc.symm

include hN hfin hrel in
/-- Zero maps to the target make the annihilators of maps to the source generate the unit
ideal. -/
theorem map_ker_eq_top_supportedPointValue (f : SSet.Edge y y')
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1)
    (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge)
    (e : SSet.Edge x.1 x'.1) (he : q.app _ e.edge = f.edge) (hec : IsCoCartesianEdge q e.edge)
    (hM : moduleObject _ M ∈ supportedModuleObjects Y N y)
    (act : letI := indFibrePreadditive hnoeth hi y
      CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1 →+*
        End (supportedPointValue hi hM))
    (hact : ∀ r (c : DGModule.homCycles M.toDGModule M.toDGModule 0),
      DGModule.homClass c = r • DGModule.homId M.toDGModule → act r = supportedPointEnd hi hM c)
    (h : IsOrthogonalObject hi y' x' (moduleObject _ (M.baseChange φ.hom)))
    (w : supportedPointValue hi hM ⟶ HomotopyCategory.mk x) :
    letI := indFibrePreadditive hnoeth hi y
    letI := homModule act (HomotopyCategory.mk x)
    Ideal.map (CommDGAlgCat.zeroHomologyMap φ).toRingHom (LinearMap.ker (LinearMap.toSpanSingleton
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1) _ w)) = ⊤ := by
  have hflat := isFlatMap_of_smoothEdge f φ hφ
  obtain ⟨D, _, j, d, d', l, rfl, rfl, hl⟩ := exists_edgeDiagram f
  let : ∀ e : D, Preadditive ((truncation 2).obj (InfinityCat.fibre q
      (j.app _ (nerveEquiv.symm e)) : SSet.{u + 1})).HomotopyCategory :=
    fun _ => indFibrePreadditive hnoeth hi _
  have := hnoeth (j.app _ (nerveEquiv.symm d))
  have hM' : IsSupportedPair j N d ⟨levelAlgebra j d, M⟩ :=
    (isSupportedPair_iff M).2 ((isCoherentWithSupport_moduleObject_iff M).1 hM)
  obtain rfl : act = pairScalars hi.2.2.2.1.choose hM' hi.2.2.2.1.choose_spec :=
    RingHom.ext fun r => by
      obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (r • DGModule.homId M.toDGModule)
      exact (hact r c hc).trans (congrArg (pairMap hi.2.2.2.1.choose hM' hM') hc)
  exact map_ker_eq_top_diagram hN hnoeth hfin hrel hi l
    (hφ.trans (congrArg _ hl.symm)) e (he.trans hl.symm) hec hflat hM' h w

include hN hnoeth hfin hrel in
omit [Quasicategory (smoothPoints Y : SSet.{u + 1})] in
/-- Base change keeps supported modules. -/
theorem mem_supportedModuleObjects_baseChange (f : SSet.Edge y y')
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1)
    (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge)
    (hM : moduleObject _ M ∈ supportedModuleObjects Y N y) :
    moduleObject _ (M.baseChange φ.hom) ∈ supportedModuleObjects Y N y' := by
  have hflat := isFlatMap_of_smoothEdge f φ hφ
  obtain ⟨D, _, j, d, d', l, rfl, rfl, hl⟩ := exists_edgeDiagram f
  have := hnoeth (j.app _ (nerveEquiv.symm d))
  have := hnoeth (j.app _ (nerveEquiv.symm d'))
  have hM' : IsSupportedPair j N d ⟨levelAlgebra j d, M⟩ :=
    (isSupportedPair_iff M).2 ((isCoherentWithSupport_moduleObject_iff M).1 hM)
  exact (isCoherentWithSupport_moduleObject_iff _).2 ((isSupportedPair_iff _).1
    (isSupportedPair_baseChange hN hnoeth hfin hrel l (hφ.trans (congrArg _ hl.symm)) hflat hM'))

section Cover

variable {ι : Type*} {yc : ι → (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : ∀ c, SSet.Edge y (yc c))
  (φ : ∀ c, (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
    (algebraOf ((smoothPoints.algebra Y).app _ (yc c))).1)
  (hφ : ∀ c, (algebraEdge (φ c)).edge = (smoothPoints.algebra Y).app _ (f c).edge)
  (hcover : ∀ p, ∃ c,
    p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap (φ c)).toRingHom))
  {xc : ∀ c, (InfinityCat.fibre q (yc c) : SSet.{u + 1}) _⦋0⦌} (e : ∀ c, SSet.Edge x.1 (xc c).1)
  (he : ∀ c, q.app _ (e c).edge = (f c).edge) (hec : ∀ c, IsCoCartesianEdge q (e c).edge)

include hN hnoeth hfin hrel hφ hcover he hec in
/-- **Orthogonality of objects is detected on a cover.** -/
theorem isOrthogonalObject_of_forall_baseChange
    (hM : moduleObject _ M ∈ supportedModuleObjects Y N y)
    (h : ∀ c, IsOrthogonalObject hi (yc c) (xc c) (moduleObject _ (M.baseChange (φ c).hom))) :
    IsOrthogonalObject hi y x (moduleObject _ M) := by
  let := indFibrePreadditive hnoeth hi y
  obtain ⟨act, hact⟩ := exists_pointScalars (hi := hi) hnoeth hM
  let := homModule act (HomotopyCategory.mk x)
  suffices hW : Subsingleton (supportedPointValue hi hM ⟶ HomotopyCategory.mk x) from
    ⟨supportedPointVertex hM, rfl, hW⟩
  refine subsingleton_of_forall_eq 0 fun w => ?_
  by_contra hne
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal (LinearMap.ker (LinearMap.toSpanSingleton
    (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1) _ w))
    fun htop => hne (by
      have := (Ideal.eq_top_iff_one _).1 htop
      rwa [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at this)
  obtain ⟨c, p, hp⟩ := hcover ⟨P, hP.isPrime⟩
  have htop := map_ker_eq_top_supportedPointValue hN hnoeth hfin hrel (f c) (φ c) (hφ c) (e c)
    (he c) (hec c) hM act hact (h c) w
  exact p.isPrime.ne_top (top_le_iff.1 (htop.symm.le.trans (Ideal.map_le_iff_le_comap.2
    (hle.trans (congrArg PrimeSpectrum.asIdeal hp).ge))))

include hN hnoeth hfin hrel hφ hcover he hec in
/-- **Orthogonality is detected on a cover.** -/
theorem isOrthogonalModule_of_forall_baseChange (hMc : M.toDGModule.IsCoherent)
    (hMs : DG.mapSupport M ⊆ N y)
    (h : ∀ c, IsOrthogonalModule hi (yc c) (xc c) (M.baseChange (φ c).hom)) :
    IsOrthogonalModule hi y x M := fun n => by
  have := hnoeth y
  refine isOrthogonalObject_of_forall_baseChange hN hnoeth hfin hrel f φ hφ hcover e he hec
    ((isCoherentWithSupport_moduleObject_iff _).2
      ⟨SemifreeModule.isCoherent_shift hMc n, (DG.mapSupport_shift_subset n).trans hMs⟩)
        fun c => ?_
  rw [SemifreeModule.baseChange_shift]
  exact h c n

variable (hi) in
include hi hN hnoeth hfin hrel hφ hcover he hec in
/-- **An object that vanishes on a cover vanishes.** -/
theorem isZeroVertex_of_forall_coCartesianEdge
    (h : ∀ c, IsZeroVertex (InfinityCat.fibre q (yc c) : SSet.{u + 1}) (xc c)) :
    IsZeroVertex (InfinityCat.fibre q y : SSet.{u + 1}) x := by
  have hst := fun y => (hi.isStableCategory_isPresentable_fibre
    (fun y => have := hnoeth y; isStableCategory_supportedModulesFibre)
    (exists_small_equivalence_supportedModules Y N) y).1
  have := hnoeth y
  refine isZeroVertex_of_forall_isOrthogonalModule (hi := hi) (hst y) fun M hMc hMs => ?_
  refine isOrthogonalModule_of_forall_baseChange hN hnoeth hfin hrel f φ hφ hcover e he hec
    hMc hMs fun c n => ?_
  have := (hst (yc c)).quasicategory
  rw [← SemifreeModule.baseChange_shift]
  exact ⟨⟨_, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
    (mem_supportedModuleObjects_baseChange hN hnoeth hfin hrel (f c) (φ c) (hφ c)
      ((isCoherentWithSupport_moduleObject_iff _).2
        ⟨SemifreeModule.isCoherent_shift hMc n, (DG.mapSupport_shift_subset n).trans hMs⟩))⟩, rfl,
    ⟨fun g g' => (InfinityCat.isZero_hoObj (h c)).eq_of_tgt g g'⟩⟩

end Cover

variable (hi) in
include hi hN hnoeth hfin hrel in
/-- **Vanishing is carried forward along coCartesian edges.** -/
theorem isZeroVertex_of_coCartesianEdge (f : SSet.Edge y y') (e : SSet.Edge x.1 x'.1)
    (he : q.app _ e.edge = f.edge) (hec : IsCoCartesianEdge q e.edge)
    (hx : IsZeroVertex (InfinityCat.fibre q y : SSet.{u + 1}) x) :
    IsZeroVertex (InfinityCat.fibre q y' : SSet.{u + 1}) x' := by
  have hst := fun y => (hi.isStableCategory_isPresentable_fibre
    (fun y => have := hnoeth y; isStableCategory_supportedModulesFibre)
    (exists_small_equivalence_supportedModules Y N) y).1
  have := (hst y).quasicategory
  have := (hst y').quasicategory
  have h₀ := InfinityCat.isZero_hoObj hx
  obtain ⟨D, _, j, d, d', l, rfl, rfl, hl⟩ := exists_edgeDiagram f
  let : ∀ e : D, Preadditive ((truncation 2).obj (InfinityCat.fibre q
      (j.app _ (nerveEquiv.symm e)) : SSet.{u + 1})).HomotopyCategory :=
    fun _ => indFibrePreadditive hnoeth hi _
  obtain ⟨T, hT, hTadd⟩ := exists_transport_additive hN hnoeth hfin hrel hi
    ((nerve.edgeMk l).map j)
  obtain ⟨τ, hτc, -⟩ := exists_transportArrows l hT
  have := isStronglyCocartesian_edgeArrow e (he.trans hl.symm) hec
  obtain ⟨c, -⟩ := (isFibreModel_fibreTo q j d').exists_comparison
    (edgeArrow e (he.trans hl.symm)) l τ
  obtain ⟨z, hz⟩ := (hst _).exists_zero
  exact isZeroVertex_of_iso
    ((InfinityCat.isZero_hoObj hz).iso (((mapHo T).map_isZero h₀).of_iso c.symm)) hz

end Prestack

end DerivedGeometry

end
