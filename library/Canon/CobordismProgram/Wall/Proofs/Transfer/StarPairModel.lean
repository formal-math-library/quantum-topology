import Canon.CobordismGeneral.Generation.Proofs.Legs.PairModel
import Canon.CobordismProgram.Wall.Proofs.Collar.Hessian
import Canon.CobordismProgram.Wall.Proofs.Models.WallPairClasses
import Canon.CobordismProgram.Wall.Proofs.Models.WallUpperLeft
import Canon.CobordismProgram.Wall.Proofs.Transfer.StraightWall

/-!
# The long boxes as the pairs on the wall

The pairs of a step along the wall are families of pairs, and by the collar the rows at their Morse
points of the upper index lie in the hyperplane.  The starts of the moving long boxes off the
boundary are among them, with the framings whose last vector is made orthogonal as rows.  So these
starts give the pairs up to weak equivalence when reading slots and framings and putting the boxes
is homotopic to the identity.  On straight families on the wall with orthogonal last vectors this
composite is the standard cubic over the box of their sides, with their framing and colour.

## Main definitions

* `CobordismProgram.Transfer.wallPairSlotReading`: the slots and framings of the pairs.
* `CobordismProgram.Transfer.wallBendData`: the straight data of the moving boxes.

## Main results

* `CobordismProgram.Transfer.start_wallBendFamilies_mem_wallPairPart`,
  `readAt_start_wallBendFamilies`: the starts of the boxes and their rows.
* `CobordismProgram.Transfer.isWeakEquivalence_fromPreimage_wallBendStart`: the comparison.
* `CobordismProgram.Transfer.wallPairSlotReading_slotModel`: the composite on straight families.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index Sub part corep boundary vertexMap)
open CobordismLow.Local.DiagonalCylinder (start)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (pairProfile singReading HasTwoCriticalPoints)
open CobordismGeneral (labelType CriticalData IsCriticalIn)
open CobordismGeneral.Generation (StraightData IsPairFamilies IsNewPoint IsCentre cubeIndex
  slotModel slotMap_apply slotAt readAt isReadable_framingRows isCentre_of_not_isCriticalIn
  isRegular_criticalData linearIndependent_framingRows_ofJet longStraight ends_of_notMem_boundary
  longCubeGrid longCubeGrid_eq orthLast orthLast_eq_self notMem_boundary_iff)
open CobordismProgram.Collar (collarSub wallSimplices wallBendFamilies wallOrthLast)
open CobordismProgram.Relative (WallFramingSpace wallPairPart IsWallMorse)
open scoped unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

variable {j : ℕ}

section Reading

variable (p : Fin (j + 2)) (d : Index (j + 2))

/-- The pairs on the wall are families of pairs. -/
theorem isPairFamilies_wallPairPart (C : Sub (fieldBord (labelType (j + 2)))) :
    IsPairFamilies p (Relative.AxisData p) (wallPairPart p C d) where
  nonempty_chart hz :=
    ((CobordismGeneral.Generation.mem_pairPart_iff (fun _ h ↦ h.1) _).1 hz.1).1.1
  mem_middle hz :=
    ((CobordismGeneral.Generation.mem_pairPart_iff (fun _ h ↦ h.1) _).1 hz.1).2.1
  not_mem_old hz :=
    ((CobordismGeneral.Generation.mem_pairPart_iff (fun _ h ↦ h.1) _).1 hz.1).2.2

variable {p d}

/-- The rows at the new points of collared pairs lie in the hyperplane. -/
theorem isCriticalIn_isWallMorse {L : SimplexCategoryᵒᵖ}
    {z : ((fieldBord (labelType (j + 2))).obj d).obj L}
    (x : (CobordismGeneral.Generation.family z).total)
    (hz : z ∈ (wallPairPart p (collarSub (j + 1)) d).obj L)
    (hx : IsNewPoint (IsCriticalIn (CriticalData.IsInFiltration ((p : ℕ) + 1))) L z x.1) :
    IsCriticalIn (IsWallMorse ((p : ℕ) + 1))
      (z : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) x := by
  intro c hc hcrit
  have hm := (isPairFamilies_wallPairPart p d (collarSub (j + 1))).isCriticalIn_isMorse x hz hx c
    hc hcrit
  exact ⟨hm, (Collar.hasWallSplit_collarSub (j + 1) hz.2.1 x
    (hz.2.2 x (isCentre_of_not_isCriticalIn hx.2)) c hc hcrit).framingRows_last
      (isRegular_criticalData hc.contDiffAt_snd _) hm⟩

variable (p d)

/-- **The slot and the framing in the hyperplane at the new points of the pairs.** -/
abbrev wallPairSlotReading :
    (wallPairPart p (collarSub (j + 1)) d : SSet.{0}) ⟶
      Canon.discreteSSet (Sub.OffPart (part (boundary 1 (cubeIndex (j + 2)))) d) ⊗
        wallSimplices j p :=
  CobordismGeneral.Generation.slotReading
    (isPairFamilies_wallPairPart p d (collarSub (j + 1))).hasOneNewPoint
    IsPairFamilies.isPointProperty_old (Relative.isReadable_wallRows _)
    (fun z h ↦ ⟨linearIndependent_framingRows_ofJet z h.1, h.2⟩) isCriticalIn_isWallMorse

end Reading

variable {k : ℕ} (hk : k + 1 ≤ j + 1) {d : Index (j + 2)} {l : SimplexCategoryᵒᵖ}

/-- The parameters of a simplex of moving boxes on the wall. -/
abbrev wallBendParam
    (z : (((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (wallSimplices j k)) ⋙
      tensorRight (Δ[1] : SSet.{0})).obj d).obj l) :
    C(Canon.TopologicalSimplex l.unop.len, WallFramingSpace (k + 1) (j + 1) × I) :=
  ((singReading _).read z.1.2).prodMk (edgeParam z.2)

/-- The straight data of a moving long box on the wall off the boundary. -/
def wallBendData
    (z : (((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (wallSimplices j k)) ⋙
      tensorRight (Δ[1] : SSet.{0})).obj d).obj l)
    (hz : ¬ (part (boundary 1 (cubeIndex (j + 2)))).Mem z.1.1) :
    StraightData (Canon.TopologicalSimplex l.unop.len) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card (k + 1) :=
  (longStraight (Collar.wallPairFraming j k) k.succ_pos (hk.trans (Nat.le_succ _)) z.1.1
    hz).comap (wallBendParam z)

/-- Their framings lie in the hyperplane. -/
theorem isInHyperplane_wallBendData {z hz} :
    IsInHyperplane (wallBendData (d := d) (l := l) hk z hz) :=
  fun _ i ↦ Collar.wallPairFraming_last j k _ i

/-- **Off the boundary the moving long boxes are straight families on the wall.** -/
theorem wallBendFamilies_eq_wallStraightFamily
    (z : (((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (wallSimplices j k)) ⋙
      tensorRight (Δ[1] : SSet.{0})).obj d).obj l)
    (hz : ¬ (part (boundary 1 (cubeIndex (j + 2)))).Mem z.1.1) :
    (((wallBendFamilies j hk).app d).app l z :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) =
      wallStraightFamily (a := l.unop) (ContinuousMap.id _)
        (isInHyperplane_wallBendData hk (z := z) (hz := hz)) :=
  (Collar.wallBendFamilies_app j hk z).trans (Collar.IsWallModel.family_congr _ _ _ _ _ _ _ _
    (Option.some_get _).symm rfl (fun _ _ ↦ rfl) fun _ _ _ ↦ ⟨rfl, rfl⟩)

/-- **The starts of the long boxes off the boundary** are pairs on the wall. -/
theorem start_wallBendFamilies_mem_wallPairPart
    (t : Sub.OffPart (part (boundary 1 (cubeIndex (j + 2)))) d)
    (u : (wallSimplices j k).obj l) :
    ((start _ ≫ wallBendFamilies j hk).app d).app l (t.1, u) ∈
      (wallPairPart (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2))
        (collarSub (j + 1)) d).obj l := by
  refine (Relative.mem_wallPairPart_iff _ _).2
    ⟨Collar.wallBendFamilies_mem_wallStarPart hk _ t.2, ?_,
      fun h ↦ t.2 (Collar.mem_boundary_of_start_wallBendFamilies hk (t.1, u) h)⟩
  rw [Collar.start_wallBendFamilies]
  exact (((Collar.wallPairMap j hk).app d).app l
    (((CobordismGeneral.Generation.longRegion j).app d).app l t.1, u)).2

/-- The times, colour and rows of a new point of a straight family among the pairs. -/
theorem exists_straight_newPoint {P : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    {X : StraightData P (fun r ↦ (d.2.unop r).len) (Bridge.toCanonGamma.obj d.1).card (k + 1)}
    {g : C(Canon.TopologicalSimplex l.unop.len, P)} {h : IsInHyperplane X}
    {z : ((fieldBord (labelType (j + 2))).obj d).obj l}
    (he : z = wallStraightFamily (a := l.unop) g h)
    (hz : z ∈ (wallPairPart (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2))
      (collarSub (j + 1)) d).obj l)
    (y : (CobordismGeneral.Generation.family z).total)
    (hy : IsNewPoint (IsCriticalIn (CriticalData.IsInFiltration (k + 1))) l z y.1) :
    ∃ x : (X.family (a := l.unop) g).family.total, x.1.2 = y.1.2 ∧ x.1.1.2 = y.1.1.2 ∧
      IsCentre (X.family g) x.1.1 x.1.2 ∧
      IsCriticalIn (fun J ↦ J.IsMorse (k + 1)) (X.family g) x ∧
      readAt (fun J ↦ J.framingRows (k + 1))
          (z : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) y =
        (X.framing (g y.1.2)).1 ∧
      Tower.labelAt (CobordismGeneral.Generation.family z) y = X.colour := by
  subst he
  exact exists_straight_centre g h y (isCentre_of_not_isCriticalIn hy.2)
    ((isPairFamilies_wallPairPart _ d (collarSub (j + 1))).isCriticalIn_isMorse y hz hy)

/-- **The rows of the starts of the long boxes** are the orthogonal framings of the parameters. -/
theorem readAt_start_wallBendFamilies (u : (wallSimplices j k).obj l)
    (x : (CobordismGeneral.Generation.family (((start _ ≫ wallBendFamilies j hk).app _).app l
      (𝟙 (Index.mk 1 (cubeIndex (j + 2))), u))).total)
    (hx : IsNewPoint (IsCriticalIn (CriticalData.IsInFiltration (k + 1))) l
      (((start _ ≫ wallBendFamilies j hk).app _).app l
        (𝟙 (Index.mk 1 (cubeIndex (j + 2))), u)) x.1) :
    readAt (fun J ↦ J.framingRows (k + 1))
        (((start _ ≫ wallBendFamilies j hk).app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))), u) :
          StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) x =
      (wallOrthLast j k
        ((TopCat.of (WallFramingSpace (k + 1) (j + 1))).toSSetObjEquiv l u x.1.2)).1 := by
  let z := ((start (corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
    tensorRight (wallSimplices j k))).app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))), u)
  have hid : ¬(part (boundary 1 (cubeIndex (j + 2)))).Mem (l := l)
      (𝟙 (Index.mk 1 (cubeIndex (j + 2)))) :=
    (notMem_boundary_iff _).2 ⟨fun _ ↦ Fin.succ_ne_zero _, fun _ ↦ ⟨rfl, rfl⟩⟩
  obtain ⟨-, -, -, -, -, e, -⟩ := exists_straight_newPoint hk
    (wallBendFamilies_eq_wallStraightFamily hk z hid)
    (start_wallBendFamilies_mem_wallPairPart hk ⟨_, hid⟩ u) x hx
  exact e

/-- **The starts of the long boxes give the pairs on the wall** up to weak equivalence, when
putting boxes on their slots and framings is homotopic to the identity. -/
theorem isWeakEquivalence_fromPreimage_wallBendStart
    (hhom : Canon.IsHomotopic
      (wallPairSlotReading (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2)) d ≫
        slotModel (start _ ≫ wallBendFamilies j hk)
          fun t u ↦ start_wallBendFamilies_mem_wallPairPart hk t u)
      (𝟙 (wallPairPart (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2))
        (collarSub (j + 1)) d : SSet.{0}))) :
    Canon.IsWeakEquivalence (CategoryTheory.Subfunctor.fromPreimage
      (wallPairPart (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2)) (collarSub (j + 1)) d)
      ((start _ ≫ wallBendFamilies j hk).app d)) :=
  CobordismGeneral.Generation.isWeakEquivalence_fromPreimage_slotModel
    (isPairFamilies_wallPairPart _ d (collarSub (j + 1))).hasOneNewPoint
    IsPairFamilies.isPointProperty_old (Relative.isReadable_wallRows (k + 1))
    (fun z h ↦ ⟨linearIndependent_framingRows_ofJet z h.1, h.2⟩) isCriticalIn_isWallMorse
    (start _ ≫ wallBendFamilies j hk) (fun t u ↦ start_wallBendFamilies_mem_wallPairPart hk t u)
    (wallOrthLast j k) (readAt_start_wallBendFamilies hk)
    (Collar.isWeakEquivalence_readingMap_wallPairReading j k) hhom

/-- **On straight families on the wall with orthogonal last vectors** putting the box on slot and
framing gives the standard cubic over the box of the sides. -/
theorem wallPairSlotReading_slotModel {P : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    {X : StraightData P (fun r ↦ (d.2.unop r).len) (Bridge.toCanonGamma.obj d.1).card (k + 1)}
    (g : C(Canon.TopologicalSimplex l.unop.len, P)) (h : IsInHyperplane X)
    (horth : ∀ s, ∀ a : Fin k,
      (X.framing (g s)).1 a.castSucc ⬝ᵥ (X.framing (g s)).1 (Fin.last k) = 0)
    (hX : wallStraightFamily (a := l.unop) g h ∈
      (wallPairPart (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2)) (collarSub (j + 1)) d).obj l)
    {h2 : HasTwoCriticalPoints X.profile X.left X.right}
    {θ : ∀ r, Fin ((d.2.unop r).len + 1) →o Fin ((cubeIndex (j + 2) r).len + 1)}
    (hθ : X.IsSideMap h2 θ) :
    (((wallPairSlotReading (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2)) d ≫
        slotModel (start _ ≫ wallBendFamilies j hk)
          fun t u ↦ start_wallBendFamilies_mem_wallPairPart hk t u).app l ⟨_, hX⟩).1 :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ l.unop) =
      wallStraightFamily (a := l.unop) g (show IsInHyperplane (X.boxData hθ) from h) := by
  set p : Fin (j + 2) := ⟨k, hk.trans (Nat.le_succ _)⟩
  have hP := isPairFamilies_wallPairPart p d (collarSub (j + 1))
  let w : (wallPairPart p (collarSub (j + 1)) d : SSet.{0}).obj l := ⟨_, hX⟩
  set t := ((wallPairSlotReading p d).app l w).1
  set u := ((wallPairSlotReading p d).app l w).2
  let z := ((start (corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
    tensorRight (wallSimplices j k))).app d).app l (t.1, u)
  change (((wallBendFamilies j hk).app d).app l z :
    StructuredFamily (fieldStructure (labelType (j + 2))) _ _ l.unop) = _
  rw [wallBendFamilies_eq_wallStraightFamily hk z t.2]
  -- a new point
  obtain ⟨hnew, -⟩ := hP.hasOneNewPoint.newSection_spec w (stdSimplex.vertex 0)
  set y := hP.hasOneNewPoint.newSection w (stdSimplex.vertex 0)
  obtain ⟨x, hxs, hxt, hcx, hMx, -, hlab⟩ := exists_straight_newPoint hk rfl hX y hnew
  have hslot : t.1 = slotAt w.1 y :=
    slotMap_apply (hP.hasOneNewPoint.isSiteMarking IsPairFamilies.isPointProperty_old) w hnew
  have hv : ∀ r, vertexMap t.1 r = θ r := fun r ↦ by
    rw [hslot, ← X.vertexMap_slotAt g x hcx hMx hθ r]
    change Sites.slot _ (y.1.1.2 r) y.1.2 = Sites.slot _ (x.1.1.2 r) x.1.2
    rw [hxs, hxt]
    rfl
  have hcol : CobordismGeneral.Generation.colour t.1 = some X.colour := by
    rw [hslot]
    change finSuccEquiv _ (Tower.labelAt (CobordismGeneral.Generation.family w.1) y).succ = _
    exact (finSuccEquiv_succ _).trans (congrArg some hlab)
  have hread : ∀ s, ((singReading _).read u s).1 = (X.framing (g s)).1 := fun s ↦ by
    obtain ⟨hnew', hs⟩ := hP.hasOneNewPoint.newSection_spec w s
    obtain ⟨-, -, -, -, -, e, -⟩ := exists_straight_newPoint hk rfl hX _ hnew'
    rw [hs] at e
    exact e
  refine wallStraightFamily_congr (ContinuousMap.id _) g _ _ ?_ ?_ (fun x s ↦ ?_) fun s ↦ ?_
  · exact Option.some_injective _
      ((Option.some_get (ends_of_notMem_boundary t.1 t.2).1).trans hcol)
  · refine funext fun r ↦ IntervalFamily.ext (funext₂ fun c s ↦ ?_) (funext₂ fun c s ↦ ?_)
    · change (longCubeGrid _ j).lo r (vertexMap t.1 r c) _ = (longCubeGrid P j).lo r (θ r c) (g s)
      rw [hv]
      exact (longCubeGrid_eq _ _ j r _).1
    · change (longCubeGrid _ j).hi r (vertexMap t.1 r c) _ = (longCubeGrid P j).hi r (θ r c) (g s)
      rw [hv]
      exact (longCubeGrid_eq _ _ j r _).2
  · change pairProfile 0 x = pairProfile (edgeParam z.2 s : ℝ) x
    rw [show (edgeParam z.2 s : ℝ) = 0 from edgeParam_ι₀ (L := l) _ s]
  · change X.framing (g s) =
      orthLast (Models.framingOfWall (k + 1) (j + 1) ((singReading _).read u s))
    rw [show Models.framingOfWall (k + 1) (j + 1) ((singReading _).read u s) = X.framing (g s) from
      Subtype.ext (hread s), orthLast_eq_self (horth s)]

end CobordismProgram.Transfer
