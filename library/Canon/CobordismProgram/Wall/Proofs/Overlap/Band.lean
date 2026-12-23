import Canon.CobordismGeneral.Values.Proofs.Overlap.Assembly
import Canon.CobordismProgram.Wall.Proofs.Halves.Cover
import Canon.CobordismProgram.Wall.Proofs.Slices.Product

/-!
# Products of sliced walls, tilted into the band

The colour of a sliced value at a place consists of its last times before the last one and the
last one scaled by the square of the first coordinate, so that on the wall only the direction
along it counts.  A sliced bordism with walls gives, by the product with the interval and the
tilt, one of the next dimension whose colour, the height dropped, is the old one.  The colours in
two open sets give excision on both sides, so theories glue over open sets of colours.

## Main definitions

* `CobordismProgram.Walls.wallColour x b`, `bandColour x b`: the colours.
* `CobordismProgram.Walls.slicesOver U`, `bandOver U`: sliced walls coloured in a set.
* `CobordismProgram.Walls.wallBand`, `wallBandPart U`: the tilted products.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_precomp_wallBandPart_ne_zero`: from open convex sets
  of colours and the empty set to all nonzero colours.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Sub Local.Sub.inter Local.Sub.union Local.Sub.homOfLE Local.Sub.lift
    Local.Sub.MapsInto Local.Sub.restrictMap
  Local.model Opens.fieldBord Opens.value)
open CobordismGeneral.Slices (slicedType forgetLast)
open CobordismGeneral.Values (readSub valueMap IsValueMap allFrames graphVector)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

variable {k : ℕ}

section Colours

/-- **The colour of last times at a place.** -/
def wallColour (x : ℝ) (b : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  Fin.snoc (fun i ↦ b i.castSucc) (x * x * b (Fin.last k))

/-- The colour of the last times without the height. -/
def bandColour (x : ℝ) (b : Fin (k + 1 + 1) → ℝ) : Fin (k + 1) → ℝ :=
  wallColour x (b ∘ (heightIndex k).succAbove)

/-- The last entry of a colour. -/
theorem wallColour_last (x : ℝ) (b : Fin (k + 1) → ℝ) :
    wallColour x b (Fin.last k) = x * x * b (Fin.last k) :=
  Fin.snoc_last (α := fun _ ↦ ℝ) _ _

/-- The earlier entries of a colour. -/
theorem wallColour_castSucc (x : ℝ) (b : Fin (k + 1) → ℝ) (i : Fin k) :
    wallColour x b i.castSucc = b i.castSucc :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ _

/-- Colours are continuous. -/
theorem continuous_wallColour :
    Continuous fun z : ℝ × (Fin (k + 1) → ℝ) ↦ wallColour z.1 z.2 :=
  Continuous.finSnoc (continuous_pi fun i ↦ (continuous_apply i.castSucc).comp continuous_snd)
    ((continuous_fst.mul continuous_fst).mul ((continuous_apply _).comp continuous_snd))

/-- Colours in an open set form an open condition. -/
theorem isOpen_wallColour_mem {U : Set (Fin (k + 1) → ℝ)} (hU : IsOpen U) :
    IsOpen (Set.ofPred fun z : ℝ × (Fin (k + 1) → ℝ) ↦ wallColour z.1 z.2 ∈ U) :=
  hU.preimage continuous_wallColour

/-- Colours without the height in an open set form an open condition. -/
theorem isOpen_bandColour_mem {U : Set (Fin (k + 1) → ℝ)} (hU : IsOpen U) :
    IsOpen (Set.ofPred fun z : ℝ × (Fin (k + 1 + 1) → ℝ) ↦ bandColour z.1 z.2 ∈ U) :=
  hU.preimage (continuous_wallColour.comp (continuous_fst.prodMk
    (continuous_pi fun _ ↦ (continuous_apply _).comp continuous_snd)))

end Colours

/-- The sliced bordisms with walls coloured in a set. -/
abbrev slicesOver (U : Set (Fin (k + 1) → ℝ)) : Local.Sub (Opens.fieldBord (slicedType k)) :=
  slicedWallSubOn fun x b ↦ wallColour x b ∈ U

/-- The sliced bordisms with walls one dimension up coloured, without the height, in a set. -/
abbrev bandOver (U : Set (Fin (k + 1) → ℝ)) : Local.Sub (Opens.fieldBord (slicedType (k + 1))) :=
  slicedWallSubOn fun x b ↦ bandColour x b ∈ U

/-- A larger set of colours allows more sliced walls. -/
theorem slicesOver_mono {U V : Set (Fin (k + 1) → ℝ)} (h : U ⊆ V) :
    slicesOver U ≤ slicesOver V :=
  fun _ _ _ hz ↦ ⟨hz.1, hz.2.1, fun q ↦ h (hz.2.2 q)⟩

/-- A larger set of colours allows more of the band. -/
theorem bandOver_mono {U V : Set (Fin (k + 1) → ℝ)} (h : U ⊆ V) : bandOver U ≤ bandOver V :=
  fun _ _ _ hz ↦ ⟨hz.1, hz.2.1, fun q ↦ h (hz.2.2 q)⟩

/-- Sliced walls coloured in an intersection are those coloured in both sets. -/
theorem slicesOver_inter (U V : Set (Fin (k + 1) → ℝ)) :
    slicesOver (U ∩ V) = Local.Sub.inter (slicesOver U) (slicesOver V) :=
  le_antisymm (fun _ _ _ hz ↦ ⟨slicesOver_mono inter_subset_left _ hz,
    slicesOver_mono inter_subset_right _ hz⟩)
    fun _ _ _ hz ↦ ⟨hz.1.1, hz.1.2.1, fun q ↦ ⟨hz.1.2.2 q, hz.2.2.2 q⟩⟩

/-- The band over an intersection is the intersection of the bands. -/
theorem bandOver_inter (U V : Set (Fin (k + 1) → ℝ)) :
    bandOver (U ∩ V) = Local.Sub.inter (bandOver U) (bandOver V) :=
  le_antisymm (fun _ _ _ hz ↦ ⟨bandOver_mono inter_subset_left _ hz,
    bandOver_mono inter_subset_right _ hz⟩)
    fun _ _ _ hz ↦ ⟨hz.1.1, hz.1.2.1, fun q ↦ ⟨hz.1.2.2 q, hz.2.2.2 q⟩⟩

/-- Sliced walls coloured in one of two sets are coloured in their union. -/
theorem slicesOver_union_le (U V : Set (Fin (k + 1) → ℝ)) :
    Local.Sub.union (slicesOver U) (slicesOver V) ≤ slicesOver (U ∪ V) :=
  fun _ _ _ hz ↦ hz.elim (slicesOver_mono subset_union_left _)
    (slicesOver_mono subset_union_right _)

/-- The bands over two sets lie over their union. -/
theorem bandOver_union_le (U V : Set (Fin (k + 1) → ℝ)) :
    Local.Sub.union (bandOver U) (bandOver V) ≤ bandOver (U ∪ V) :=
  fun _ _ _ hz ↦ hz.elim (bandOver_mono subset_union_left _) (bandOver_mono subset_union_right _)

variable (ε : ℝ) (h : ε ≠ 0)

/-- The tilt of a frame over the height, as a map of values. -/
def heightTiltValue :
    C(@Subtype (frameType (k + 1) (k + 1)).Value fun _ ↦ True, (slicedType (k + 1)).Value) :=
  (heightTilt ε h).comp ⟨Subtype.val, continuous_subtype_val⟩

/-- Tilted frames are admissible. -/
theorem isValueMap_heightTiltValue : IsValueMap (heightTiltValue (k := k) ε h) :=
  fun _ v _ hd hv ↦ CobordismGeneral.Values.isAdmissible_graphVector _ hv.1
    (CobordismGeneral.Values.span_eq_of_frame hd hv) (tiltedLastTimes ε h v.1)
    ((tiltedTimes_height ε v.1).trans_ne h)

variable (k) in
/-- **The tilted products of sliced bordisms with the interval**, the height before the last. -/
def wallBand :
    forgetLast k ⋙ Opens.fieldBord (slicedType k) ⟶ Opens.fieldBord (slicedType (k + 1)) :=
  CobordismGeneral.Slices.suspension ≫ (CobordismGeneral.Assembly.framesIso (k + 1)).hom ≫
    Local.Sub.lift (𝟙 _) (allFrames (k + 1)) (fun _ _ ↦ trivial) ≫
      valueMap (heightTiltValue ε h) (isValueMap_heightTiltValue ε h) (Q := fun _ ↦ True)
        (fun _ ↦ trivial) ≫ (CobordismLow.Opens.valueSub _ _).ι

/-- The tilted times of the frame of a product, without the height, are the old last times. -/
theorem tiltedTimes_suspFrame (x : (slicedType k).Value) :
    tiltedTimes ε (CobordismGeneral.Slices.suspFrame x) ∘ (heightIndex k).succAbove = x.2.1 :=
  funext fun i ↦ by
    simp [tiltedTimes, CobordismGeneral.Slices.suspFrame_last]

/-- **The tilted products send the walls over a set into its band.** -/
theorem mapsInto_wallBand (U : Set (Fin (k + 1) → ℝ)) :
    Local.Sub.MapsInto (wallBand k ε h) (readSub (slicesOver U)) (bandOver U) := by
  intro d L z hz
  let kd : Fin (k + 1) → ℕ := fun i ↦ (d.2.unop i).len
  let τ : StructuredFamily (fieldStructure (slicedType k)) _
    (fun j : Fin k ↦ kd j.castSucc) L.unop := z
  have hw := isWallFamily_suspFamily (k := kd) τ hz.1 hz.2.1
  refine ⟨hw.transverse, fun p hp ↦ ?_, fun p ↦ ?_⟩
  · let q : τ.family.total := CobordismGeneral.Slices.suspBase (k := kd) τ.family p
    let v : Fin (k + 1) → Ambient (k + 1) :=
      CobordismGeneral.Slices.suspFrame (Opens.value τ q)
    change 0 < wallCoord (graphVector (heightIndex k) (tiltedTimes ε v) v (Fin.last (k + 1)))
    rw [graphVector_heightIndex_last]
    exact (hw.wallRegular p hp).1
  · let q : τ.family.total := CobordismGeneral.Slices.suspBase (k := kd) τ.family p
    change wallColour (wallCoord p.1.1) (tiltedTimes ε
      (CobordismGeneral.Slices.suspFrame (Opens.value τ q)) ∘ (heightIndex k).succAbove) ∈ U
    rw [tiltedTimes_suspFrame]
    exact hz.2.2 q

/-- The tilted products over a set of colours. -/
def wallBandPart (U : Set (Fin (k + 1) → ℝ)) :
    (readSub (slicesOver U)).toDiagram ⟶ (bandOver U).toDiagram :=
  Local.Sub.restrictMap (wallBand k ε h) _ _ (mapsInto_wallBand ε h U)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 1)}

/-- The union of subdiagrams read in one direction more is their union, so read. -/
theorem union_readSub {F : CobordismLow.Local.Diagram k} (a b : Local.Sub F) :
    Local.Sub.union (readSub a) (readSub b) = readSub (Local.Sub.union a b) :=
  Local.Sub.ext fun _ ↦ Iff.rfl

/-- Complete targets see local inclusions also read in one direction more. -/
theorem isWeakEquivalence_precomp_readSub {F : CobordismLow.Local.Diagram k}
    {a w : Local.Sub F} (hle : a ≤ w)
    (hloc : CobordismLow.Local.IsLocal (Local.Sub.homOfLE hle))
    (hC : IsSymmetricMonoidalComplete C) (hle' : readSub a ≤ readSub w) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hle') (Local.model C)) := by
  have h := CobordismGeneral.Slices.isWeakEquivalence_precomp_forgetLast hloc hC
  exact h

/-- Complete targets see excision of two subdiagrams also read in one direction more. -/
theorem isWeakEquivalence_precomp_readSub_union_le {F : CobordismLow.Local.Diagram k}
    {a b w : Local.Sub F} (hle' : Local.Sub.union (readSub a) (readSub b) ≤ readSub w)
    (hle : Local.Sub.union a b ≤ w) (hC : IsSymmetricMonoidalComplete C)
    (hloc : CobordismLow.Local.IsLocal (Local.Sub.homOfLE hle)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hle') (Local.model C)) := by
  revert hle'
  rw [union_readSub]
  exact isWeakEquivalence_precomp_readSub hle hloc hC

/-- **From convex sets to all nonzero colours.** -/
theorem isWeakEquivalence_precomp_wallBandPart_ne_zero (hC : IsSymmetricMonoidalComplete C)
    (hempty : Canon.IsWeakEquivalence (mapSpace.precomp (wallBandPart ε h ∅) (Local.model C)))
    (hconvex : ∀ U, IsOpen U → Convex ℝ U → U.Nonempty →
      (∃ i, (∀ b ∈ U, 0 < b i) ∨ ∀ b ∈ U, b i < 0) →
      Canon.IsWeakEquivalence (mapSpace.precomp (wallBandPart ε h U) (Local.model C))) :
    Canon.IsWeakEquivalence
      (mapSpace.precomp (wallBandPart ε h {b | b ≠ 0}) (Local.model C)) := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  refine CobordismGeneral.Values.isWeakEquivalence_precomp_restrictMap_ne_zero
    (CobordismLow.Local.isInjectivelyFibrant_model hT) (wallBand k ε h)
    (fun U ↦ readSub (slicesOver U)) bandOver
    (fun U V hUV _ _ z hz ↦ slicesOver_mono hUV z hz) (fun U V hUV ↦ bandOver_mono hUV)
    (fun U V ↦ congrArg readSub (slicesOver_inter U V)) bandOver_inter
    (mapsInto_wallBand ε h) (fun U V hU hV ↦ ?_) (fun U V hU hV ↦ ?_) hempty hconvex
  · refine isWeakEquivalence_precomp_readSub_union_le _ (slicesOver_union_le U V) hC ?_
    exact isLocal_union_slicedWallSubOn (isOpen_wallColour_mem hU) (isOpen_wallColour_mem hV)
      (isOpen_wallColour_mem (hU.union hV)) (slicesOver_union_le U V) fun _ _ hp ↦ hp.2
  · exact (isLocal_union_slicedWallSubOn (isOpen_bandColour_mem hU) (isOpen_bandColour_mem hV)
      (isOpen_bandColour_mem (hU.union hV)) (bandOver_union_le U V)
      fun _ _ hp ↦ hp.2).isWeakEquivalence hT

end CobordismProgram.Walls
