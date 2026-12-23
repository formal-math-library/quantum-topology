import Canon.CobordismProgram.Noncompact.Proofs.Oriented.ClassTheories

/-!
# Theories on orbits of minima are pairs of a regular theory and a family of caps

The orbits of the surfaces with minima only and a free space are, up to a local map, those of the
surfaces without critical points with the cell of caps attached along the orbits of that space.
So their theories are the pairs of a theory on the orbits without critical points and a family of
values of the cell over the orbit space with the same boundary: the first component of the theory
is its restriction, the second its values on the caps of the frames placed by the space.

## Main definitions

* `CobordismProgram.Oriented.capOrbits`, `capBoundaryOrbits`: the cell of caps and its boundary,
  in the orbits.
* `CobordismProgram.Oriented.regularOrbits`: the orbits without critical points among those with
  minima only.
* `CobordismProgram.Oriented.capPairsMap`: a theory as the pair of its components.

## Main results

* `CobordismProgram.Oriented.isWeakEquivalence_capPairsMap`: theories are those pairs.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Canon Canon.Bordism HigherCat
open HigherBord SSet.modelCategoryQuillen
open CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.DimensionTwo.Generation (noCriticalSub noCriticalSub_le minimumSub)
open CobordismLow.Local (Index unitIndex Sub boundary part corep IsTarget IsLocal)

noncomputable section

namespace CobordismProgram.Oriented

section Attached

variable {N : ℕ} {W B R Z Y : Local.Diagram N} {w : W ⟶ B} {i : W ⟶ R} {a : B ⟶ Z} {c : R ⟶ Z}

/-- Coherent transformations turn pushouts of sources into pullbacks. -/
theorem isPullback_precomp_of_isPushout (sq : IsPushout w i a c) (G : Local.Diagram N) :
    IsPullback (coherentNat.precomp a G) (coherentNat.precomp c G) (coherentNat.precomp w G)
      (coherentNat.precomp i G) :=
  (Canon.mapSpace.isPullback_precomp sq (Canon.InjectiveReplacement.obj G)).of_iso
    (Bridge.coherentNatIso Z G).symm (Bridge.coherentNatIso B G).symm
    (Bridge.coherentNatIso R G).symm (Bridge.coherentNatIso W G).symm
    (by rw [Bridge.precomp_eq]; simp) (by rw [Bridge.precomp_eq]; simp)
    (by rw [Bridge.precomp_eq]; simp) (by rw [Bridge.precomp_eq]; simp)

/-- **Theories on an attached diagram are pairs with one boundary.**  When `Y` is up to the local
map `e` the diagram `B` with `R` attached along the monomorphism `i`, restriction to `B` and to
`R` is a weak equivalence onto the pairs which agree on the boundary. -/
theorem isWeakEquivalence_lift_precomp_of_attached (sq : IsPushout w i a c) {e : Z ⟶ Y}
    (he : IsLocal e) {x : B ⟶ Y} {y : R ⟶ Y} (hx : a ≫ e = x) (hy : c ≫ e = y)
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} N} (hC : IsTarget C)
    (hw : coherentNat.precomp x (Functor.uncurry.obj C) ≫
        coherentNat.precomp w (Functor.uncurry.obj C) =
      coherentNat.precomp y (Functor.uncurry.obj C) ≫
        coherentNat.precomp i (Functor.uncurry.obj C)) :
    HigherCat.IsWeakEquivalence (pullback.lift _ _ hw) := by
  let q := (isPullback_precomp_of_isPushout sq (Functor.uncurry.obj C)).isoPullback
  have hq : pullback.lift _ _ hw = coherentNat.precomp e (Functor.uncurry.obj C) ≫ q.hom := by
    subst hx hy
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst,
        coherentNat.precomp_comp]
    · rw [pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd,
        coherentNat.precomp_comp]
  rw [hq]
  exact (he C hC).comp (isWeakEquivalence_of_isIso _)

end Attached

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  noCriticalModObj noCriticalIsModHom minimumModObj minimumIsModHom rotNoCriticalModObj
  rotNoCriticalIsModHom rotMinimumModObj rotMinimumIsModHom paramModObj isModHom_param_map
  isModHom_param_whiskerRight isModHom_cellMap_capCells

/-- The rotations turn the frames through their inclusion. -/
abbrev rotFrameModObj : ModObj (extComplex SO₂) (frameParams 2) :=
  extSing.compHom (Matrix.rotationGroup.inclusion 2) _

attribute [local instance] rotFrameModObj

/-- The boundary of a cap has no critical points. -/
theorem caps_boundary_mem_noCriticalSub {d : Index 2} {l : SimplexCategoryᵒᵖ}
    (z : ((part (boundary 1 unitIndex)).toDiagram ⋙ tensorRight (frameParams 2)).obj d |>.obj l) :
    noCriticalSub.Mem (((Functor.whiskerRight (part (boundary 1 unitIndex)).ι
      (tensorRight (frameParams 2)) ≫ Local.cellMap capCells).app d).app l z) :=
  exists_attached_capCells.1 z

/-- A cap has minima only. -/
theorem caps_mem_minimumSub {d : Index 2} {l : SimplexCategoryᵒᵖ}
    (z : ((corep (Index.mk 1 unitIndex) ⋙ tensorRight (frameParams 2)).obj d).obj l) :
    minimumSub.Mem (((Local.cellMap capCells).app d).app l z) :=
  exists_attached_capCells.2.1 z

/-- The boundary of the cell of caps, among the surfaces without critical points. -/
def capBoundaryCells : (part (boundary 1 unitIndex)).toDiagram ⋙ tensorRight (frameParams 2) ⟶
    noCriticalSub.toDiagram :=
  Sub.lift (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight _) ≫
    Local.cellMap capCells) _ caps_boundary_mem_noCriticalSub

/-- The cell of caps, among the surfaces with minima only. -/
def minimumCapCells : corep (Index.mk 1 unitIndex) ⋙ tensorRight (frameParams 2) ⟶
    minimumSub.toDiagram :=
  Sub.lift (Local.cellMap capCells) _ caps_mem_minimumSub

/-- The boundary of the cell commutes with rotations. -/
theorem isModHom_capBoundaryCells (d : Index 2) :
    IsModHom (extComplex SO₂) (capBoundaryCells.app d) := by
  have : IsModHom (extComplex O₂) (capBoundaryCells.app d) :=
    isModHom_lift_caps noCriticalSub (fun _ _ _ _ ↦ rfl) _ caps_boundary_mem_noCriticalSub d
  exact (isModHom_iff_smulApp (extComplex SO₂) _ _ _).2 fun c g z ↦
    (isModHom_iff_smulApp (extComplex O₂) _ _ (capBoundaryCells.app d)).1 inferInstance c _ z

/-- The cell commutes with rotations. -/
theorem isModHom_minimumCapCells (d : Index 2) :
    IsModHom (extComplex SO₂) (minimumCapCells.app d) := by
  have : IsModHom (extComplex O₂) (minimumCapCells.app d) :=
    isModHom_lift_caps minimumSub (fun _ _ _ _ ↦ rfl) (𝟙 _) (fun z ↦ caps_mem_minimumSub z) d
  exact (isModHom_iff_smulApp (extComplex SO₂) _ _ _).2 fun c g z ↦
    (isModHom_iff_smulApp (extComplex O₂) _ _ (minimumCapCells.app d)).1 inferInstance c _ z

/-- The inclusion of the surfaces without critical points commutes with rotations. -/
theorem isModHom_noCriticalToMinimum (d : Index 2) :
    IsModHom (extComplex SO₂)
      ((Sub.homOfLE noCriticalSub_le : noCriticalSub.toDiagram ⟶ minimumSub.toDiagram).app d) :=
  (isModHom_iff_smulApp (extComplex SO₂) _ _ _).2 fun _ _ _ ↦ rfl

attribute [local instance] isModHom_capBoundaryCells isModHom_minimumCapCells
  isModHom_noCriticalToMinimum

variable {P : SSet.{0}} [ModObj (extComplex SO₂) P] [IsModHom (extComplex SO₂) (𝟙 P)]
  (h : P ⟶ frameParams 2) [IsModHom (extComplex SO₂) h]

/-- The boundary of the cell of caps over the orbit space, in the orbits. -/
def capBoundaryOrbits :
    (part (boundary 1 unitIndex)).toDiagram ⋙ tensorRight (orbitSSet (extComplex SO₂) P) ⟶
      PairOrbit.diagram (extComplex SO₂) noCriticalSub.toDiagram P :=
  cellOrbits h _ ≫ PairOrbit.map (G := extComplex SO₂) capBoundaryCells (𝟙 P)

/-- The cell of caps over the orbit space, in the orbits. -/
def capOrbits : corep (Index.mk 1 unitIndex) ⋙ tensorRight (orbitSSet (extComplex SO₂) P) ⟶
    PairOrbit.diagram (extComplex SO₂) minimumSub.toDiagram P :=
  cellOrbits h _ ≫ PairOrbit.map (G := extComplex SO₂) minimumCapCells (𝟙 P)

variable (P) in
/-- The orbits without critical points among those with minima only. -/
def regularOrbits : PairOrbit.diagram (extComplex SO₂) noCriticalSub.toDiagram P ⟶
    PairOrbit.diagram (extComplex SO₂) minimumSub.toDiagram P :=
  PairOrbit.map (G := extComplex SO₂) (Sub.homOfLE noCriticalSub_le) (𝟙 P)

/-- The boundary of the cell in the orbits is that of the cell. -/
theorem capBoundaryOrbits_regularOrbits :
    capBoundaryOrbits h ≫ regularOrbits P =
      Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight _) ≫ capOrbits h := by
  ext d L ⟨x, u⟩
  induction u using Quot.ind with
  | _ p => rfl

variable (C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- **A theory on the orbits of minima as a pair**: its restriction to the orbits without critical
points and its values on the caps over the orbit space. -/
def capPairsMap :
    coherentNat (PairOrbit.diagram (extComplex SO₂) minimumSub.toDiagram P)
        (Functor.uncurry.obj C) ⟶
      pullback (coherentNat.precomp (capBoundaryOrbits h) (Functor.uncurry.obj C))
        (coherentNat.precomp (Functor.whiskerRight (part (boundary 1 unitIndex)).ι
          (tensorRight (orbitSSet (extComplex SO₂) P))) (Functor.uncurry.obj C)) :=
  pullback.lift (coherentNat.precomp (regularOrbits P) _) (coherentNat.precomp (capOrbits h) _)
    (by rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp,
      capBoundaryOrbits_regularOrbits])

variable {C}

/-- **Theories on the orbits of minima are pairs of a regular theory and a family of caps.** -/
theorem isWeakEquivalence_capPairsMap [SSet.KanComplex (orbitSSet (extComplex SO₂) P)]
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c), Function.Injective
      fun g : (extComplex SO₂).obj c ↦ smulApp (extComplex SO₂) P g p)
    (hC : IsTarget C) : HigherCat.IsWeakEquivalence (capPairsMap h C) := by
  obtain ⟨_, _, Z, a, c, e, sq, he, hae, hce⟩ := exists_attached_capCells
  obtain ⟨Z', a', c', e', sq', he', ha', hc'⟩ :=
    exists_orbits_attached (ψ := capBoundaryCells) (φ := minimumCapCells)
      (t := Sub.homOfLE noCriticalSub_le) hfree exists_frameParams_filler h
      (part (boundary 1 unitIndex)).ι sq he hae hce
  exact isWeakEquivalence_lift_precomp_of_attached sq' he' ha' hc' hC _

end CobordismProgram.Oriented
