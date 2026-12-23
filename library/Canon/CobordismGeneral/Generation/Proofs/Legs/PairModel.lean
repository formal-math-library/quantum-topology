import Canon.CobordismGeneral.Generation.Proofs.Legs.PairReading
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightMembership
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightPairs
import Canon.CobordismGeneral.Generation.Proofs.Pairs.PairCylinder
import Canon.CobordismGeneral.Generation.Proofs.Pairs.PairStar

/-!
# The long boxes as the new star families

The new star families of the middle of the step of index `k + 1` are families of pairs, and the
starts of the moving long boxes off the boundary are among them, with the framings whose last
vector is made orthogonal as rows.  So these starts give the new star families up to weak
equivalence when reading slots and framings and putting the boxes is homotopic to the identity.
On straight families with orthogonal last vectors this composite is the standard cubic over the
box of their sides, with their framing and colour.

## Main definitions

* `CobordismGeneral.Generation.axisPairs`: the new star families with slope on the axis.

## Main results

* `CobordismGeneral.Generation.isPairFamilies_pairPart`, `isPairFamilies_axisPairs`: the new star
  families.
* `CobordismGeneral.Generation.start_bendFamilies_mem_pairPart`, `readAt_start_bendFamilies`: the
  starts of the boxes and their rows.
* `CobordismGeneral.Generation.isWeakEquivalence_fromPreimage_bendStart`: the comparison.
* `CobordismGeneral.Generation.StraightData.pairReading_slotModel`: the composite on straight
  families.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index Sub part corep boundary vertexMap)
open CobordismLow.Local.DiagonalCylinder (start)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (pairProfile singReading HasTwoCriticalPoints)

noncomputable section

namespace CobordismGeneral.Generation

/-- The new star families are families of pairs. -/
theorem isPairFamilies_pairPart {j : ℕ} {p : Fin (j + 2)} {Q : CriticalData (j + 2) → Prop}
    (hQ : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1)) (d : Index (j + 2)) :
    IsPairFamilies p Q (pairPart p Q d) where
  nonempty_chart hz := ((mem_pairPart_iff hQ _).1 hz).1.1
  mem_middle hz := ((mem_pairPart_iff hQ _).1 hz).2.1
  not_mem_old hz := ((mem_pairPart_iff hQ _).1 hz).2.2

/-- A framing with orthogonal last vector is kept. -/
theorem orthLast_eq_self {n k : ℕ} {B : FramingSpace (k + 1) n}
    (h : ∀ a : Fin k, B.1 a.castSucc ⬝ᵥ B.1 (Fin.last k) = 0) : orthLast B = B := by
  refine Subtype.ext (funext fun a ↦ ?_)
  cases a using Fin.lastCases with
  | last => rw [orthLast_last, show initVectors B = fun a ↦ B.1 a.castSucc from rfl,
    frameProjection_eq_zero_of_rows (funext h), sub_zero]
  | cast a => exact orthLast_castSucc B a

variable {j k : ℕ} (hk : k + 1 ≤ j + 2)

/-- The new star families of the middle, with the axis slope at their births. -/
abbrev axisPairs (d : Index (j + 2)) : ((fieldBord (labelType (j + 2))).obj d).Subcomplex :=
  pairPart (⟨k, hk⟩ : Fin (j + 2))
    (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed (k + 1) ∧ J.IsAxisSlope k) d

/-- They are families of pairs. -/
theorem isPairFamilies_axisPairs (d : Index (j + 2)) :
    IsPairFamilies (⟨k, hk⟩ : Fin (j + 2))
      (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed (k + 1) ∧ J.IsAxisSlope k) (axisPairs hk d) :=
  isPairFamilies_pairPart (fun _ h ↦ h.1) d

/-- **The starts of the long boxes off the boundary** are new star families. -/
theorem start_bendFamilies_mem_pairPart {d : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (t : Sub.OffPart (part (boundary 1 (cubeIndex (j + 2)))) d)
    (u : (framingSimplices (k + 1) (j + 2)).obj l) :
    ((start _ ≫ bendFamilies j k hk).app d).app l (t.1, u) ∈
      (axisPairs hk d).obj l := by
  let z := ((start (corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
    tensorRight (framingSimplices (k + 1) (j + 2)))).app d).app l (t.1, u)
  change (((bendFamilies j k hk).app d).app l z :
    StructuredFamily (fieldStructure (labelType (j + 2))) _ _ l.unop) ∈ _
  rw [bendFamilies_eq_family hk z t.2]
  refine (StraightData.family_mem_pairPart_iff (p := (⟨k, hk⟩ : Fin (j + 2)))
    (longStraight (pairFraming j k) k.succ_pos hk z.1.1 t.2) (bendParam z)
    fun _ b ↦ pairFraming_orthogonal _ b).2 fun s ↦ ⟨0, ⟨?_, ?_⟩, ?_⟩
  · change (-3 : ℝ) ≤ 0
    norm_num
  · change (0 : ℝ) ≤ 3
    norm_num
  · change deriv (pairProfile (edgeParam z.2 s : ℝ)) 0 < 0
    rw [show (edgeParam z.2 s : ℝ) = 0 from edgeParam_ι₀ (L := l) _ s,
      (Sites.iteratedDeriv_pairProfile 0 0).1]
    norm_num

variable {hk}

/-- The framing read at a new point of a straight family among families of pairs. -/
theorem StraightData.readAt_of_isNewPoint {P : Type} [TopologicalSpace P] [T2Space P]
    {d : Index (j + 2)} {Q : CriticalData (j + 2) → Prop}
    {E : ((fieldBord (labelType (j + 2))).obj d).Subcomplex}
    (h : IsPairFamilies (⟨k, hk⟩ : Fin (j + 2)) Q E)
    (X : StraightData P (fun r ↦ (d.2.unop r).len) (Bridge.toCanonGamma.obj d.1).card (k + 1))
    {L : SimplexCategoryᵒᵖ} (g : C(Canon.TopologicalSimplex L.unop.len, P))
    {z : ((fieldBord (labelType (j + 2))).obj d).obj L} (he : z = X.family (a := L.unop) g)
    (hz : z ∈ E.obj L) (x : (Generation.family z).total)
    (hx : IsNewPoint (IsCriticalIn (CriticalData.IsInFiltration (k + 1))) L z x.1) :
    readAt (fun J ↦ J.framingRows (k + 1))
        (z : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) x =
      (X.framing (g x.1.2)).1 := by
  subst he
  exact X.readAt_framingRows g x (isCentre_of_not_isCriticalIn hx.2)
    (h.isCriticalIn_isMorse x hz hx)

variable (hk)

/-- **The rows of the starts of the long boxes** are the orthogonal framings of the parameters. -/
theorem readAt_start_bendFamilies {l : SimplexCategoryᵒᵖ}
    (u : (framingSimplices (k + 1) (j + 2)).obj l)
    (x : (family (((start _ ≫ bendFamilies j k hk).app _).app l
      (𝟙 (Index.mk 1 (cubeIndex (j + 2))), u))).total)
    (hx : IsNewPoint (IsCriticalIn (CriticalData.IsInFiltration (k + 1))) l
      (((start _ ≫ bendFamilies j k hk).app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))), u)) x.1) :
    readAt (fun J ↦ J.framingRows (k + 1))
        (((start _ ≫ bendFamilies j k hk).app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))), u) :
          StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) x =
      (orthLast ((TopCat.of (FramingSpace (k + 1) (j + 2))).toSSetObjEquiv l u x.1.2)).1 := by
  let z := ((start (corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
    tensorRight (framingSimplices (k + 1) (j + 2)))).app _).app l
      (𝟙 (Index.mk 1 (cubeIndex (j + 2))), u)
  have hid : ¬(part (boundary 1 (cubeIndex (j + 2)))).Mem (l := l)
      (𝟙 (Index.mk 1 (cubeIndex (j + 2)))) :=
    (notMem_boundary_iff _).2 ⟨fun _ ↦ Fin.succ_ne_zero _, fun _ ↦ ⟨rfl, rfl⟩⟩
  exact StraightData.readAt_of_isNewPoint (isPairFamilies_pairPart (fun _ h ↦ h.1) _)
    (longStraight (pairFraming j k) k.succ_pos hk z.1.1 hid) (bendParam z)
    (bendFamilies_eq_family hk z hid) (start_bendFamilies_mem_pairPart hk ⟨_, hid⟩ u) x hx

/-- **The starts of the long boxes give the new star families** up to weak equivalence, when
putting boxes on their slots and framings is homotopic to the identity. -/
theorem isWeakEquivalence_fromPreimage_bendStart (d : Index (j + 2))
    (hhom : Canon.IsHomotopic
      ((isPairFamilies_axisPairs hk d).pairReading ≫
        slotModel (start _ ≫ bendFamilies j k hk)
          fun t u ↦ start_bendFamilies_mem_pairPart hk t u)
      (𝟙 (axisPairs hk d : SSet.{0}))) :
    Canon.IsWeakEquivalence (CategoryTheory.Subfunctor.fromPreimage
      (axisPairs hk d)
      ((start _ ≫ bendFamilies j k hk).app d)) :=
  (isPairFamilies_axisPairs hk d).isWeakEquivalence_fromPreimage
    (start _ ≫ bendFamilies j k hk) (fun t u ↦ start_bendFamilies_mem_pairPart hk t u) orthLast
    (readAt_start_bendFamilies hk) (isWeakEquivalence_readingMap_pairReading j k) hhom

/-- **On straight families with orthogonal last vectors** putting the box on slot and framing
gives the standard cubic over the box of the sides. -/
theorem StraightData.pairReading_slotModel {P : Type} [TopologicalSpace P] [T2Space P]
    {d : Index (j + 2)}
    (X : StraightData P (fun r ↦ (d.2.unop r).len) (Bridge.toCanonGamma.obj d.1).card (k + 1))
    {L : SimplexCategoryᵒᵖ} (g : C(Canon.TopologicalSimplex L.unop.len, P))
    (horth : ∀ s, ∀ a : Fin k,
      (X.framing (g s)).1 a.castSucc ⬝ᵥ (X.framing (g s)).1 (Fin.last k) = 0)
    (hX : X.family (a := L.unop) g ∈ (axisPairs hk d).obj L)
    {h2 : HasTwoCriticalPoints X.profile X.left X.right}
    {θ : ∀ r, Fin ((d.2.unop r).len + 1) →o Fin ((cubeIndex (j + 2) r).len + 1)}
    (hθ : X.IsSideMap h2 θ) :
    ((((isPairFamilies_axisPairs hk d).pairReading ≫
        slotModel (start _ ≫ bendFamilies j k hk)
          fun t u ↦ start_bendFamilies_mem_pairPart hk t u).app L ⟨_, hX⟩).1 :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ L.unop) =
      (X.boxData hθ).family (a := L.unop) g := by
  set h := isPairFamilies_axisPairs hk d
  let w : (axisPairs hk d : SSet.{0}).obj L := ⟨_, hX⟩
  set t := (h.pairReading.app L w).1
  set u := (h.pairReading.app L w).2
  let z := ((start (corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
    tensorRight (framingSimplices (k + 1) (j + 2)))).app d).app L (t.1, u)
  change (((bendFamilies j k hk).app d).app L z :
    StructuredFamily (fieldStructure (labelType (j + 2))) _ _ L.unop) = _
  rw [bendFamilies_eq_family hk z t.2]
  -- a new point
  obtain ⟨hnew, -⟩ := h.hasOneNewPoint.newSection_spec w (stdSimplex.vertex 0)
  set y := h.hasOneNewPoint.newSection w (stdSimplex.vertex 0)
  have hy : IsCentre (X.family (a := L.unop) g) y.1.1 y.1.2 :=
    isCentre_of_not_isCriticalIn hnew.2
  have hM : IsCriticalIn (fun J ↦ J.IsMorse (k + 1)) (X.family (a := L.unop) g) y :=
    h.isCriticalIn_isMorse y hX hnew
  have hslot : t.1 = slotAt w.1 y :=
    slotMap_apply (h.hasOneNewPoint.isSiteMarking IsPairFamilies.isPointProperty_old) w hnew
  have hv : ∀ r, vertexMap t.1 r = θ r := fun r ↦ by
    rw [hslot]
    exact X.vertexMap_slotAt g y hy hM hθ r
  have hcol : Generation.colour t.1 = some X.colour := by
    rw [hslot]
    exact X.colour_slotAt g y
  have hread : ∀ s, (singReading _).read u s = X.framing (g s) := fun s ↦ by
    refine Subtype.ext ?_
    obtain ⟨hnew', hs⟩ := h.hasOneNewPoint.newSection_spec w s
    have e := StraightData.readAt_of_isNewPoint h X g (L := L) rfl hX
      (h.hasOneNewPoint.newSection w s) hnew'
    rw [hs] at e
    exact e
  refine (longStraight (pairFraming j k) k.succ_pos hk z.1.1 t.2).family_congr (bendParam z)
    (X.boxData hθ) g ?_ ?_ (fun x s ↦ ?_) fun s ↦ ?_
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
    rw [show (edgeParam z.2 s : ℝ) = 0 from edgeParam_ι₀ (L := L) _ s]
  · change X.framing (g s) = orthLast ((singReading _).read u s)
    rw [hread, orthLast_eq_self (horth s)]

end CobordismGeneral.Generation
