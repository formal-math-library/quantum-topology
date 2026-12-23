import Canon.CobordismGeneral.Values.Proofs.CounitLink.MirroredEnd
import Canon.CobordismProgram.Host.Proofs.Forced.ShiftedForced
import Canon.CobordismProgram.Host.Proofs.CounitLink.HandlePath
import Canon.CobordismProgram.Host.Proofs.StepPath.PairEnd

/-!
# The raised handle is part of a mirrored configuration, in a host

Listing the cuts of the configuration of a pair backwards negates the time before the last. So the
end of the path of the handle is, in the last two directions, the mirrored reading of the reversed
configuration over the framing with the last vector negated, on the upper right box and the triangle
below it. This is shown here in the classes of a host, for models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat

open CobordismLow CobordismGeneral.Generation

open CobordismLow.Local (insertParam pairIndex vertexMap)

open CobordismLow.Sites (pairGrid pairProfile intervalReading)

open scoped unitInterval

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

variable {j c : ℕ} (hc : c ≤ j + 1) {B : C(I, FramingSpace (c + 2) (j + 3))}
  (hB : ∀ p i l, (B p).1 i ⬝ᵥ (B p).1 l = if i = l then 1 else 0)

variable (b : FramingSpace (c + 2) (j + 3))
  (hb : ∀ i l, b.1 i ⬝ᵥ b.1 l = if i = l then 1 else 0)
  (hbl : ∀ i, b.1 i (Fin.last (j + 2)) = 0)

/-- **In the last two directions the raised handle is part of the mirrored configuration** over
the framing with the last vector negated. -/
theorem toLastTwo_raisedHandle :
    toLastTwo (j + 1) (cubeAll handleShape (j + 1) ≫ raisedHandle hc b hb hbl) =
      Local.Sub.homOfLE (Local.part_mono handleShape_le_mirrorRegion) ≫ mirroredReading
        (shiftedReversed (Generation.flipLast (ContinuousMap.const I b)) hc
          (flipLast_orthonormal _ fun _ ↦ hb)
          (isLevelFraming_flipLast (B := ContinuousMap.const I b) fun _ ↦ hbl) intervalReading
              (pathVertex 1)) := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    Subtype.ext ?_)
  have hF := face_revIndex_map_mem _ (handleShape_le_mirrorRegion z.2)
  let y := ((cubeAll handleShape (j + 1)).app ((lastTwo (j + 1)).obj d)).app l
    (((cubeUnit (j + 1) (Local.part handleShape).toDiagram).app d).app l z)
  let y' := ((cubeAll Local.pairRegion (j + 1)).app ((lastTwo (j + 1)).obj d)).app l
    (((cubeUnit (j + 1) (Local.part Local.pairRegion).toDiagram).app d).app l
      ⟨(revIndex (0 : Fin 2)).map z.1, hF⟩)
  have e : y'.1 = (revIndex (cutDir (j + 1))).map y.1 :=
    (cubeUnit_cubeAll_val Local.pairRegion (j + 1) d l _).trans
      ((revIndex_map_prefixHom (j + 1) z.1).symm.trans (congrArg (revIndex (cutDir (j + 1))).map
        (cubeUnit_cubeAll_val handleShape (j + 1) d l z).symm))
  let g := intervalReading.read ((SSet.const
    (X := (Local.part (cubeFaces (j + 1) handleShape)).toDiagram.obj ((lastTwo (j + 1)).obj d))
    (pathVertex 1)).app l y)
  have hg : ∀ s, g s = 1 := fun s ↦ (congrArg (fun f : C(_, I) ↦ f s)
    (intervalReading.read_map (SimplexCategory.const l.unop ⦋0⦌ 0).op (pathVertex 1))).trans
      (read_pathVertex 1 _)
  change ((isSaddleModel_raise (B := ContinuousMap.const I b) hc).isProfileModel y.1 y.2).family
      (saddleLabel (ContinuousMap.const I b)
        (ContinuousMap.const I ![0, -1])).continuous.continuousOn g (a := l.unop) =
    reverseStructured (cutDir (j + 1)) ((isProfileModel_shiftedPair
      (V := Generation.flipLast (ContinuousMap.const I b)) hc y'.1 y'.2).family
      (shiftedLabel (Generation.flipLast (ContinuousMap.const I b))).continuous.continuousOn g)
  have key : ∀ w (hw : Local.face w ∈ cubeRegion (j + 1)), w = (revIndex (cutDir (j + 1))).map y.1 →
      reverseStructured (cutDir (j + 1)) ((isProfileModel_shiftedPair
        (V := Generation.flipLast (ContinuousMap.const I b)) hc w hw).family
        (shiftedLabel (Generation.flipLast (ContinuousMap.const I b))).continuous.continuousOn g) =
      ((isSaddleModel_raise (B := ContinuousMap.const I b) hc).isProfileModel y.1 y.2).family
        (saddleLabel (ContinuousMap.const I b)
          (ContinuousMap.const I ![0, -1])).continuous.continuousOn g (a := l.unop) := by
    rintro w hw rfl
    exact reverse_raisedHandle hc (fun _ ↦ hb) y.1 y.2 _ g hg
  exact (key y'.1 y'.2 e).symm

/-- **In the last two directions the handle of the exchange is joined to the mirrored
configuration** over the framing with the last vector negated. -/
theorem π₀_mk_toLastTwo_exchangeHandle :
    SSet.π₀.mk (mapSpace.ofHom
        (toLastTwo (j + 1) (cubeAll handleShape (j + 1) ≫ exchangeHandle hc b hb hbl))) =
      SSet.π₀.mk (mapSpace.ofHom
        (Local.Sub.homOfLE (Local.part_mono handleShape_le_mirrorRegion) ≫ mirroredReading
          (shiftedReversed (Generation.flipLast (ContinuousMap.const I b)) hc
            (flipLast_orthonormal _ fun _ ↦ hb)
          (isLevelFraming_flipLast (B := ContinuousMap.const I b) fun _ ↦ hbl) intervalReading
              (pathVertex 1)))) :=
  (π₀_mk_toLastTwo_congr (cubeAll handleShape (j + 1)) (π₀_mk_exchangeHandle hc b hb hbl)).trans
    (congrArg (fun t ↦ SSet.π₀.mk (mapSpace.ofHom t)) (toLastTwo_raisedHandle hc b hb hbl))

end CobordismProgram.Host
