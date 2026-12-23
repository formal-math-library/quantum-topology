import Canon.CobordismGeneral.Values.Proofs.CapBoundary.UpperEnds
import Canon.CobordismGeneral.Values.Proofs.Hemispheres.UpperTilt
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.SliceInputs
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.UpperEdge
import Canon.CobordismGeneral.Values.Proofs.Pairs.Reversed
import Canon.CobordismGeneral.Values.Proofs.Reverse.Cells

/-!
# The upper image of a path in the lower half

Reflecting the last time and flipping the values carries the bordisms over the lower half to those
over the upper half, the overlap to itself and the tilt of a cap to the upper tilt of the reflected
cap.  So a path of lower caps which ends at a tilted cap has an upper image, a path of reversed
caps, which ends at the upper tilt of the reversed cap.

## Main definitions

* `CobordismGeneral.Values.upperImage n`, `upperOverlapImage n`: the two maps.
* `CobordismGeneral.Values.upperPath`, `upperOverlapPath`: the images of paths.

## Main results

* `CobordismGeneral.Values.whiskerLeft_halfTilt_upperImage`: tilted caps go to tilted caps.
* `CobordismGeneral.Values.ι₁_upperPath`, `ι₁_upperOverlapPath`: where the images end.
* `CobordismGeneral.Values.revCell_inv_elementMap`: the image of a cell.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Index Local.Diagram Local.Sub)
open CobordismLow.Opens (fieldBord fieldBordMap value)
open CobordismLow.Slices (elementMap)
open CobordismLow.Local (corep)

noncomputable section

namespace CobordismGeneral.Values

open Slices (slicedType forgetLast)

variable {n : ℕ}

variable (n) in
/-- Reflecting the last time and flipping the values, on all sliced bordisms. -/
def upperImageMap : revIndex (Fin.last n) ⋙ fieldBord (slicedType (n + 1)) ⟶
    fieldBord (slicedType (n + 1)) :=
  (timeReversalIso (Fin.last n) (map_reflectTimes_slicedType (Fin.last n))).inv ≫
    fieldBordMap flipLast isAdmissible_flipLast

variable (n) in
/-- **The lower half carried to the upper one.** -/
def upperImage : revIndex (Fin.last n) ⋙ (halfSub n (-1)).toDiagram ⟶ (halfSub n 1).toDiagram :=
  Local.Sub.lift (Functor.whiskerLeft (revIndex (Fin.last n)) (halfSub n (-1)).ι ≫ upperImageMap n)
    (halfSub n 1) fun {_ _} z p ↦
      (flipLast_mem_halfTimes_iff _).2 (z.2 ⟨_, (mem_total_reverseFamily (Fin.last n)).1 p.2⟩)

variable (n) in
/-- **The overlap carried to itself.** -/
def upperOverlapImage : revIndex (Fin.last n) ⋙ (overlapSub n).toDiagram ⟶
    (overlapSub n).toDiagram :=
  Local.Sub.lift (Functor.whiskerLeft (revIndex (Fin.last n)) (overlapSub n).ι ≫ upperImageMap n)
    (overlapSub n) fun {_ _} z p ↦
      (flipLast_mem_offAxis_iff _).2 (z.2 ⟨_, (mem_total_reverseFamily (Fin.last n)).1 p.2⟩)

/-- The two maps agree. -/
theorem upperOverlapImage_ι :
    upperOverlapImage n ≫ Local.Sub.homOfLE (overlapSub_le (n := n) (ε := 1)) =
      Functor.whiskerLeft (revIndex (Fin.last n))
        (Local.Sub.homOfLE (overlapSub_le (n := n) (ε := -1))) ≫ upperImage n :=
  rfl

/-- **The image of a tilted cap is the upper tilt of the reflected one.** -/
theorem whiskerLeft_halfTilt_upperImage (h : (-1 : ℝ) ≠ 0) :
    Functor.whiskerLeft (revIndex (Fin.last n)) (halfTilt (n := n) h) ≫ upperImage n =
      (frameReversal (r := n + 1) (Fin.last n)).inv ≫ upperTilt n := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  refine Subtype.ext (StructuredFamily.eq_of_value_eq (k := fun i ↦ (d.2.unop i).len)
    (a := L.unop) ?_ fun p _ _ ↦ ?_)
  · refine Eq.trans (b := StructuredFamily.family (reverseStructured (Fin.last n) z)) ?_ ?_
    · rfl
    · rfl
  refine Eq.trans ?_ (descendValue_tiltValue_reflectTimes _).symm
  refine (flipLast_map _ _).trans (congrArg ((slicedType (n + 1)).map _) ?_)
  refine (flipLast_tiltValue h _).trans ?_
  simp only [neg_neg]
  rfl

/-- **The image of the tilt of a regular cap is the upper tilt of the reflected one.** -/
theorem whiskerLeft_overlapTilt_upperOverlapImage (h : (-1 : ℝ) ≠ 0) :
    Functor.whiskerLeft (revIndex (Fin.last n)) (overlapTilt (n := n) h) ≫ upperOverlapImage n =
      (regularReversal (r := n + 1) (Fin.last n)).inv ≫ upperOverlapTilt n := by
  refine (cancel_mono (Local.Sub.homOfLE (overlapSub_le (n := n) (ε := 1)))).1 ?_
  rw [Category.assoc, Category.assoc, upperOverlapImage_ι, upperOverlapTilt_ι, ← Category.assoc,
    ← Category.assoc, ← Functor.whiskerLeft_comp, overlapTilt_ι, Functor.whiskerLeft_comp,
    regularReversal_inv_ι, Category.assoc, Category.assoc, whiskerLeft_halfTilt_upperImage]

variable {O B : Local.Diagram (n + 1)}

/-- **The upper image of a path in the lower half**, read in one direction more. -/
def upperPath (H : B ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ (halfSub n (-1)).toDiagram) :
    (forgetLast (n + 1) ⋙ revIndex (Fin.last n) ⋙ B) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      halfDiagram n 1 :=
  Functor.whiskerLeft (forgetLast (n + 1))
    (Functor.whiskerLeft (revIndex (Fin.last n)) H ≫ upperImage n)

/-- **The upper image of a path in the overlap**, read in one direction more. -/
def upperOverlapPath (H : O ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ (overlapSub n).toDiagram) :
    (forgetLast (n + 1) ⋙ revIndex (Fin.last n) ⋙ O) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      overlapDiagram n :=
  Functor.whiskerLeft (forgetLast (n + 1))
    (Functor.whiskerLeft (revIndex (Fin.last n)) H ≫ upperOverlapImage n)

variable {ι : O ⟶ B} {H : B ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ (halfSub n (-1)).toDiagram}
  {Hv : O ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ (overlapSub n).toDiagram}

/-- The images of paths which agree agree. -/
theorem upperOverlapPath_ι
    (hH : Hv ≫ Local.Sub.homOfLE (overlapSub_le (n := n) (ε := -1)) =
      Functor.whiskerRight ι _ ≫ H) :
    upperOverlapPath Hv ≫ Functor.whiskerLeft (forgetLast (n + 1))
        (Local.Sub.homOfLE (overlapSub_le (n := n) (ε := 1))) =
      Functor.whiskerRight (Functor.whiskerLeft (forgetLast (n + 1))
        (Functor.whiskerLeft (revIndex (Fin.last n)) ι)) _ ≫ upperPath H := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  exact congrArg (· ≫ (upperImage n).app ((forgetLast (n + 1)).obj d)) (NatTrans.congr_app hH
    ((revIndex (Fin.last n)).obj ((forgetLast (n + 1)).obj d)))

/-- **Where the image starts.** -/
theorem ι₀_upperPath {h₀ : B ⟶ (halfSub n (-1)).toDiagram}
    (h : ∀ d, SSet.ι₀ ≫ H.app d = h₀.app d) (d : Local.Index (n + 2)) :
    SSet.ι₀ ≫ (upperPath H).app d = (Functor.whiskerLeft (forgetLast (n + 1))
      (Functor.whiskerLeft (revIndex (Fin.last n)) h₀ ≫ upperImage n)).app d :=
  congrArg (· ≫ (upperImage n).app _) (h _)

/-- **Where the image of a path to a tilted cap ends.** -/
theorem ι₁_upperPath {c : B ⟶ fieldBord (frameType (n + 1) (n + 1))} {hε : (-1 : ℝ) ≠ 0}
    (h : ∀ d, SSet.ι₁ ≫ H.app d = (c ≫ halfTilt (n := n) hε).app d) (d : Local.Index (n + 2)) :
    SSet.ι₁ ≫ (upperPath H).app d =
      (Functor.whiskerLeft (forgetLast (n + 1)) (revCap (Fin.last n) c) ≫
        Functor.whiskerLeft (forgetLast (n + 1)) (upperTilt n)).app d := by
  refine (congrArg (· ≫ (upperImage n).app _) (h _)).trans ?_
  have e : Functor.whiskerLeft (revIndex (Fin.last n)) (c ≫ halfTilt (n := n) hε) ≫ upperImage n =
      revCap (Fin.last n) c ≫ upperTilt n := by
    rw [Functor.whiskerLeft_comp, Category.assoc, whiskerLeft_halfTilt_upperImage, revCap,
      Category.assoc]
  exact NatTrans.congr_app e _

/-- **Where the image of a path to the tilt of a regular cap ends.** -/
theorem ι₁_upperOverlapPath {v : O ⟶ (regularFrames n).toDiagram} {hε : (-1 : ℝ) ≠ 0}
    (h : ∀ d, SSet.ι₁ ≫ Hv.app d = (v ≫ overlapTilt (n := n) hε).app d)
    (d : Local.Index (n + 2)) :
    SSet.ι₁ ≫ (upperOverlapPath Hv).app d =
      (Functor.whiskerLeft (forgetLast (n + 1)) (revCapBoundary (Fin.last n) v) ≫
        Functor.whiskerLeft (forgetLast (n + 1)) (upperOverlapTilt n)).app d := by
  refine (congrArg (· ≫ (upperOverlapImage n).app _) (h _)).trans ?_
  have e : Functor.whiskerLeft (revIndex (Fin.last n)) (v ≫ overlapTilt (n := n) hε) ≫
      upperOverlapImage n = revCapBoundary (Fin.last n) v ≫ upperOverlapTilt n := by
    rw [Functor.whiskerLeft_comp, Category.assoc, whiskerLeft_overlapTilt_upperOverlapImage,
      revCapBoundary, Category.assoc]
  exact NatTrans.congr_app e _

/-- **The image of a cell.**  A map out of a reversed diagram takes an element to the map of the
reflected cell given by its image. -/
theorem revCell_inv_elementMap {N : ℕ} {i : Fin N} {F G : Local.Diagram N}
    (φ : revIndex i ⋙ F ⟶ G) {d : Local.Index N} (x : (F.obj d) _⦋0⦌) :
    (revCell i d).inv ≫ Functor.whiskerLeft (revIndex i) (elementMap x) ≫ φ =
      elementMap ((φ.app d).app (op ⦋0⦌) x) := by
  rw [Iso.inv_comp_eq]
  refine NatTrans.ext (funext fun e ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  change (φ.app e).app L ((F.map z).app L
      ((F.obj d).map (SimplexCategory.const L.unop ⦋0⦌ 0).op x)) =
    (G.map ((revIndex i).map z)).app L
      ((G.obj d).map (SimplexCategory.const L.unop ⦋0⦌ 0).op ((φ.app d).app (op ⦋0⦌) x))
  refine Eq.trans ?_ (congrArg ((G.map ((revIndex i).map z)).app L)
    (NatTrans.naturality_apply (φ.app d) (SimplexCategory.const L.unop ⦋0⦌ 0).op x))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    (NatTrans.congr_app (φ.naturality ((revIndex i).map z)) L)
    ((F.obj d).map (SimplexCategory.const L.unop ⦋0⦌ 0).op x))
  refine congrArg ((φ.app e).app L) ?_
  exact congrArg (fun f : d ⟶ _ ↦ (F.map f).app L
    ((F.obj d).map (SimplexCategory.const L.unop ⦋0⦌ 0).op x))
    (revIndex_map_revIndex_map i z).symm

/-- **The image starts on the cube at the image of the lower cube.** -/
theorem ι₀_revCell_upperPath {h₀ : B ⟶ (halfSub n (-1)).toDiagram}
    (h : ∀ d, SSet.ι₀ ≫ H.app d = h₀.app d) {c : Local.Index (n + 1)} {k : corep c ⟶ B}
    {x : ((halfSub n (-1)).toDiagram.obj c) _⦋0⦌} (hk : k ≫ h₀ = elementMap x)
    (d : Local.Index (n + 2)) :
    SSet.ι₀ ≫ (Functor.whiskerRight (Functor.whiskerLeft (forgetLast (n + 1))
      ((revCell (Fin.last n) c).inv ≫ Functor.whiskerLeft (revIndex (Fin.last n)) k)) _ ≫
        upperPath H).app d = (Functor.whiskerLeft (forgetLast (n + 1))
      (elementMap (((upperImage n).app c).app (op ⦋0⦌) x))).app d := by
  rw [← revCell_inv_elementMap (upperImage n) x, ← hk]
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (upperPath H).app d) (SSet.ι₀_comp _))).trans ?_
  rw [Category.assoc, ι₀_upperPath h]
  rfl

end CobordismGeneral.Values
