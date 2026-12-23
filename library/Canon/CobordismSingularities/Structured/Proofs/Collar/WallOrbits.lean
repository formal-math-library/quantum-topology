import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassOrbits
import Canon.CobordismSingularities.Structured.Proofs.Collar.OrbitInvariance
import Canon.CobordismSingularities.Structured.Proofs.Collar.WallRotation
import Canon.CobordismSingularities.Structured.Proofs.Descent.Orbits

/-!
# Walls and classes

Pairing the configurations with empty links that have only a top stratum with simplices of `P`
gives the class configurations of the same kind, and keeping the top stratum commutes with
pairing.  As keeping fixes what has only a top stratum, the pairing of walls is a retract of the
pairing of the configurations for empty links, hence local with it; likewise for the families
without points and the configurations without top stratum.

## Main definitions

* `CobordismSingularities.Collar.wallOrbits`, `wallEmptyOrbits`: the orbits.
* `CobordismSingularities.Collar.classWallOrbitMap`, `classEmptyOrbitMap`: the maps out of them.

## Main results

* `CobordismSingularities.Collar.classOrbitMap_collapse`, `classLowerOrbitMap_collapse`: keeping
  the top stratum commutes with pairing.
* `CobordismSingularities.Collar.isLocal_classWallOrbitMap`, `isLocal_classEmptyOrbitMap`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open HigherBord CobordismLow
open CobordismLow.Opens (fieldBord value valueSub)
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

/-- A retract of a local map is local. -/
theorem isLocal_of_retract {N : ℕ} {A B A' B' : Local.Diagram N} {f : A ⟶ B} {f' : A' ⟶ B'}
    (h : RetractArrow f f') (h' : Local.IsLocal f') : Local.IsLocal f := fun C hC ↦ by
  let Z := Functor.uncurry.obj C
  refine HigherCat.IsWeakEquivalence.of_retractArrow
    { i := Arrow.homMk (coherentNat.precomp h.r.right Z) (coherentNat.precomp h.r.left Z) ?_
      r := Arrow.homMk (coherentNat.precomp h.i.right Z) (coherentNat.precomp h.i.left Z) ?_
      retract := ?_ } (h' C hC)
  · change coherentNat.precomp h.r.right Z ≫ coherentNat.precomp f' Z =
      coherentNat.precomp f Z ≫ coherentNat.precomp h.r.left Z
    rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, h.r_w]
  · change coherentNat.precomp h.i.right Z ≫ coherentNat.precomp f Z =
      coherentNat.precomp f' Z ≫ coherentNat.precomp h.i.left Z
    rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, h.i_w]
  · refine Arrow.hom_ext _ _ ?_ ?_
    · change coherentNat.precomp h.r.right Z ≫ coherentNat.precomp h.i.right Z = 𝟙 _
      rw [← coherentNat.precomp_comp]
      exact (congrArg (coherentNat.precomp · Z) h.right.retract).trans (coherentNat.precomp_id _ Z)
    · change coherentNat.precomp h.r.left Z ≫ coherentNat.precomp h.i.left Z = 𝟙 _
      rw [← coherentNat.precomp_comp]
      exact (congrArg (coherentNat.precomp · Z) h.left.retract).trans (coherentNat.precomp_id _ Z)

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
variable (X : SingularityShape n (k + 1))
  (P : Type) [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] in
/-- Walls and simplices of points pair into wall classes. -/
theorem classWallPairing_mem {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((fieldBord (configType (unlinkedShape X))).obj d).obj L) (u : (extComplex P).obj L)
    (hz : (configWallSub X).Mem z) :
    (classWallSub X P).Mem
      ((fieldPairing (classPairMap (unlinkedShape X) P) isAdmissible_classPairMap d).app L
        (z, u)) :=
  ⟨isClassConfig_pairField (isRotationStable_unlinkedShape X) (stdRestrict u) hz.1, hz.2⟩

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] in
/-- Families without points pair into such ones. -/
theorem classEmptyPairing_mem {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((fieldBord (configType (unlinkedShape X))).obj d).obj L) (u : (extComplex P).obj L)
    (hz : (configEmptySub X).Mem z) :
    (classEmptySub X P).Mem
      ((fieldPairing (classPairMap (unlinkedShape X) P) isAdmissible_classPairMap d).app L
        (z, u)) :=
  hz

/-- The orbits of walls and simplices of `P`. -/
abbrev wallOrbits : Local.Diagram n :=
  letI := wallModObj X
  haveI := wallIsModHom X
  Descent.orbits (d := n - (k + 1)) (configWallSub X).toDiagram P

/-- The orbits of families without points and simplices of `P`. -/
abbrev wallEmptyOrbits : Local.Diagram n :=
  letI := wallEmptyModObj X
  haveI := wallEmptyIsModHom X
  Descent.orbits (d := n - (k + 1)) (configEmptySub X).toDiagram P

/-- **The map out of the orbits of walls** into wall classes. -/
def classWallOrbitMap : wallOrbits X P ⟶ (classWallSub X P).toDiagram :=
  letI := wallModObj X
  haveI := wallIsModHom X
  PairOrbit.desc (subPairing (classWallPairing_mem X P))
    (subPairing_natural (classWallPairing_mem X P))
    fun _ _ _ _ _ ↦ Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦
      classMk_pointRotate _ _ _)

/-- The map out of the orbits of families without points. -/
def classEmptyOrbitMap : wallEmptyOrbits X P ⟶ (classEmptySub X P).toDiagram :=
  letI := wallEmptyModObj X
  haveI := wallEmptyIsModHom X
  PairOrbit.desc (subPairing (classEmptyPairing_mem X P))
    (subPairing_natural (classEmptyPairing_mem X P))
    fun _ _ _ _ _ ↦ Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦
      classMk_pointRotate _ _ _)

variable {X P}

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] in
/-- **Keeping the top stratum commutes with pairing.** -/
theorem keepTop_pairField (u : C(Canon.TopologicalSimplex a.len, P))
    (σ : StructuredFamily (fieldStructure (configType X)) m K a) :
    (topColouring X P).relabel (pairField (classPairMap X P) isAdmissible_classPairMap u σ)
        (Coproduct.Colouring.keepLabel (1 : Fin 2) m) (fun _ ↦ OrderHom.id) (𝟙 a) =
      pairField (classPairMap (unlinkedShape X) P) isAdmissible_classPairMap u
        ((configTopColouring X).relabel σ (Coproduct.Colouring.keepLabel (1 : Fin 2) m)
          (fun _ ↦ OrderHom.id) (𝟙 a)) :=
  Coproduct.Colouring.eq_of_mem_iff rfl (fun _ _ ↦ Iff.rfl) fun p _ _ ↦
    congrArg (fun s ↦ classMk _ (u s)) (by simp [IsOpenPullback.toBase])

/-- Keeping fixes the configurations with only a top stratum. -/
theorem configWallSub_collapse (h : configWallSub X ≤ configSub (unlinkedShape X)) :
    Local.Sub.homOfLE h ≫ configCollapse (unlinkedShape X) = 𝟙 _ :=
  NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext (((configTopColouring (unlinkedShape X)).relabel_congr σ.1 _ _ _ fun β p hp ↦ by
      rw [Coproduct.Colouring.keepLabel,
        if_pos ((colourAt_configTopColouring_iff _ _).2 (σ.2.2 _))]).trans
      ((configTopColouring (unlinkedShape X)).relabel_id σ.1)))

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] in
/-- Keeping fixes the wall classes. -/
theorem classWallSub_collapse (h : classWallSub X P ≤ classConfigSub (unlinkedShape X) P) :
    Local.Sub.homOfLE h ≫ classCollapse (unlinkedShape X) P = 𝟙 _ :=
  NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext (((topColouring (unlinkedShape X) P).relabel_congr σ.1 _ _ _ fun β p hp ↦ by
      rw [Coproduct.Colouring.keepLabel, if_pos]
      exact if_neg (not_le.2 (σ.2.2 _))).trans
      ((topColouring (unlinkedShape X) P).relabel_id σ.1)))

variable (X) in
/-- Walls are configurations for empty links. -/
theorem configWallSub_le : configWallSub X ≤ configSub (unlinkedShape X) :=
  Local.Sub.inter_le_left _ _

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] in
variable (X P) in
/-- Wall classes are class configurations for empty links. -/
theorem classWallSub_le : classWallSub X P ≤ classConfigSub (unlinkedShape X) P :=
  Local.Sub.inter_le_left _ _

variable (X) in
/-- Families without points are configurations without top stratum for empty links. -/
theorem configEmptySub_le_lowerSub : configEmptySub X ≤ lowerSub (unlinkedShape X) :=
  fun _ _ σ h ↦ ⟨(configEmptySub_le X σ h).1, fun p ↦ (h p).elim⟩

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] in
variable (X P) in
/-- Families without points are class configurations without top stratum for empty links. -/
theorem classEmptySub_le_classLowerSub : classEmptySub X P ≤ classLowerSub (unlinkedShape X) P :=
  fun _ _ σ h ↦ ⟨(classEmptySub_le X P σ h).1, fun p ↦ (h p).elim⟩

variable (X) in
/-- The inclusion of walls in configurations is equivariant. -/
theorem wallInclusionIsModHom (i : Local.Index n) :
    @IsModHom _ _ _ _ _ _ _ _ _ _ (wallModObj X i)
      (configModObj (isRotationStable_unlinkedShape X) i)
      ((Local.Sub.homOfLE (configWallSub_le X)).app i) := by
  let _ := wallModObj X i
  let _ := configModObj (isRotationStable_unlinkedShape X) i
  exact ⟨by
    ext L z
    rfl⟩

variable (X) in
/-- The inclusion of families without points in configurations without top stratum is
equivariant. -/
theorem wallEmptyLowerInclusionIsModHom (i : Local.Index n) :
    @IsModHom _ _ _ _ _ _ _ _ _ _ (wallEmptyModObj X i)
      (lowerModObj (isRotationStable_unlinkedShape X) i)
      ((Local.Sub.homOfLE (configEmptySub_le_lowerSub X)).app i) := by
  let _ := wallEmptyModObj X i
  let _ := lowerModObj (isRotationStable_unlinkedShape X) i
  exact ⟨by
    ext L z
    rfl⟩

variable (hX : IsRotationStable X)

/-- The orbits of keeping. -/
def orbitCollapse : configOrbits hX P ⟶ wallOrbits X P :=
  letI := configModObj hX
  letI := wallModObj X
  haveI := configIsModHom hX
  haveI := wallIsModHom X
  haveI := collapseIsModHom hX
  haveI : IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (𝟙 (extComplex P)) := isModHom_id
  PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (configCollapse X) (𝟙 (extComplex P))

/-- The orbits of keeping without top stratum. -/
def orbitCollapseLower : lowerOrbits hX P ⟶ wallEmptyOrbits X P :=
  letI := lowerModObj hX
  letI := wallEmptyModObj X
  haveI := lowerIsModHom hX
  haveI := wallEmptyIsModHom X
  haveI := collapseLowerIsModHom hX
  haveI : IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (𝟙 (extComplex P)) := isModHom_id
  PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (configCollapseLower X) (𝟙 (extComplex P))

/-- **The map out of the orbits commutes with keeping.** -/
theorem classOrbitMap_collapse :
    classOrbitMap hX P ≫ classCollapse X P = orbitCollapse hX ≫ classWallOrbitMap X P := by
  refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
  ext z
  induction z using Quot.ind with
  | _ z => exact Subtype.ext (keepTop_pairField (stdRestrict z.2)
      (z.1.1 : StructuredFamily (fieldStructure (configType X)) _ _ _))

/-- The map out of the orbits without top stratum commutes with keeping. -/
theorem classLowerOrbitMap_collapse :
    classLowerOrbitMap hX P ≫ classCollapseLower X P =
      orbitCollapseLower hX ≫ classEmptyOrbitMap X P := by
  refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
  ext z
  induction z using Quot.ind with
  | _ z => exact Subtype.ext (keepTop_pairField (stdRestrict z.2)
      (z.1.1 : StructuredFamily (fieldStructure (configType X)) _ _ _))

variable (X P) in
/-- The orbits of walls, in those of configurations for empty links. -/
def orbitWallIncl : wallOrbits X P ⟶ configOrbits (isRotationStable_unlinkedShape X) P :=
  letI := configModObj (isRotationStable_unlinkedShape X)
  letI := wallModObj X
  haveI := configIsModHom (isRotationStable_unlinkedShape X)
  haveI := wallIsModHom X
  haveI := wallInclusionIsModHom X
  haveI : IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (𝟙 (extComplex P)) := isModHom_id
  PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (Local.Sub.homOfLE (configWallSub_le X)) (𝟙 (extComplex P))

variable (X P) in
/-- The orbits of families without points, in those of configurations without top stratum. -/
def orbitEmptyIncl : wallEmptyOrbits X P ⟶ lowerOrbits (isRotationStable_unlinkedShape X) P :=
  letI := lowerModObj (isRotationStable_unlinkedShape X)
  letI := wallEmptyModObj X
  haveI := lowerIsModHom (isRotationStable_unlinkedShape X)
  haveI := wallEmptyIsModHom X
  haveI := wallEmptyLowerInclusionIsModHom X
  haveI : IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (𝟙 (extComplex P)) := isModHom_id
  PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (Local.Sub.homOfLE (configEmptySub_le_lowerSub X)) (𝟙 (extComplex P))

/-- **The pairing of walls is local** when that of configurations for empty links is: it is a
retract of it. -/
theorem isLocal_classWallOrbitMap
    (h : Local.IsLocal (classOrbitMap (isRotationStable_unlinkedShape X) P)) :
    Local.IsLocal (classWallOrbitMap X P) := by
  refine isLocal_of_retract
    { i := Arrow.homMk (orbitWallIncl X P) (Local.Sub.homOfLE (classWallSub_le X P)) ?_
      r := Arrow.homMk (orbitCollapse (isRotationStable_unlinkedShape X))
        (classCollapse (unlinkedShape X) P)
        (classOrbitMap_collapse (isRotationStable_unlinkedShape X)).symm
      retract := Arrow.hom_ext _ _ ?_ (classWallSub_collapse (classWallSub_le X P)) } h
  · refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
    ext z
    induction z using Quot.ind with
    | _ z => rfl
  · refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
    ext z
    induction z using Quot.ind with
    | _ z =>
      refine congrArg (fun x ↦ Quot.mk _ (x, z.2)) ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (NatTrans.congr_app (configWallSub_collapse (configWallSub_le X)) d) c) z.1 :)

/-- The pairing of families without points is local when that of configurations without top
stratum for empty links is. -/
theorem isLocal_classEmptyOrbitMap
    (h : Local.IsLocal (classLowerOrbitMap (isRotationStable_unlinkedShape X) P)) :
    Local.IsLocal (classEmptyOrbitMap X P) := by
  refine isLocal_of_retract
    { i := Arrow.homMk (orbitEmptyIncl X P)
        (Local.Sub.homOfLE (classEmptySub_le_classLowerSub X P)) ?_
      r := Arrow.homMk (orbitCollapseLower (isRotationStable_unlinkedShape X))
        (classCollapseLower (unlinkedShape X) P)
        (classLowerOrbitMap_collapse (isRotationStable_unlinkedShape X)).symm
      retract := Arrow.hom_ext _ _ ?_ ?_ } h
  · refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
    ext z
    induction z using Quot.ind with
    | _ z => rfl
  · refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
    ext z
    induction z using Quot.ind with
    | _ z =>
      refine congrArg (fun x ↦ Quot.mk _ (x, z.2)) (Subtype.ext ?_)
      exact ((configTopColouring (unlinkedShape X)).relabel_congr z.1.1 _ _ _
        fun β p hp ↦
          (z.1.2 ⟨p, StructuredFamily.family _ |>.mem_total_of_mem_part hp⟩).elim).trans
        ((configTopColouring (unlinkedShape X)).relabel_id z.1.1)
  · refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦
      ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
    exact Subtype.ext (((topColouring (unlinkedShape X) P).relabel_congr σ.1 _ _ _
      fun β p hp ↦ (σ.2 ⟨p, StructuredFamily.family _ |>.mem_total_of_mem_part hp⟩).elim).trans
      ((topColouring (unlinkedShape X) P).relabel_id σ.1))

end CobordismSingularities.Collar
