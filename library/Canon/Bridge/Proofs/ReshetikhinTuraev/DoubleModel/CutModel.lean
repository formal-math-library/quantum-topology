/-
The model of the double read with a vertical cutting plane.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.CutTurn
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.DoubleSurgery

/-!
# The double cut by the plane `y = 0`

The gluing map onto the standard double, read in space with the cutting plane `y = 0`, takes the
upper half space off the circles onto the inside of the first copy of the handlebody and the
reflected points to the same points of the second copy.

## Main definitions

* `Canon.DoubleModel.cutAxis`: the circles of the standard double.
* `Canon.DoubleModel.cutPoint`: the gluing map.

## Main results

* `Canon.DoubleModel.exists_cutPoint_eq_upperCopy`,
  `Canon.DoubleModel.cutPoint_cutReflection`.
-/

noncomputable section

open Set Function Filter Topology Complex
open scoped Manifold ContDiff

namespace Canon.DoubleModel

open Canon.Manifold HandlebodyProfile RegularFunction

variable (g : ℕ)

theorem one_sub_sq_sphereCentre_pos (i : Fin g) : 0 < 1 - sphereCentre g i ^ 2 :=
  sub_pos.2 (sq_lt_one (tubeRadius_pos g) (abs_sphereCentre_add_tubeRadius_le i))

/-- The circles of the standard double, as circles about the first axis. -/
def cutAxis : CutAxis g where
  centre := sphereCentre g
  radius i := √(1 - sphereCentre g i ^ 2)
  strictMono := sphereCentre_strictMono g
  radius_pos i := Real.sqrt_pos.2 (one_sub_sq_sphereCentre_pos g i)

/-- The gluing map onto the double, for the plane `y = 0`. -/
def cutPoint (q : SphereThree) : (doubleGluing g).Space := doublePoint g (cutTurn q)

theorem cutTurn_toSphereThree_cutCircle (i : Fin g) (t : ℝ) :
    uCoord (cutTurn (toSphereThree (cutCircle (sphereCentre g i) √(1 - sphereCentre g i ^ 2) t))) =
      sphereCentre g i := by
  set c := sphereCentre g i
  set r := √(1 - c ^ 2)
  have hr : r ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (one_sub_sq_sphereCentre_pos g i).le
  have hS : sqLength (cutCircle c r t) = 1 := by
    simp only [sqLength, cutCircle]
    simp
    linear_combination hr + r ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [cutTurn, uCoord_fibreTurn]
  refine Complex.ext ?_ ?_ <;> simp [uCoord, toSphereThree, SphereThree.mk', hS]
  simp [cutCircle]
  ring

/-- Off the circles of the sphere there are none of the circles in space. -/
theorem notMem_image_cutCircles {v : EuclideanSpace ℝ (Fin 3)}
    (hv : cutTurn (toSphereThree v) ∈ offCircles g) : v ∉ (cutCircles (cutAxis g)).image := by
  intro h
  simp only [Link.image, mem_iUnion, mem_range] at h
  obtain ⟨i, t, rfl⟩ := h
  exact hv i (cutTurn_toSphereThree_cutCircle g i t)

variable {g}

/-- Inside the handlebody the height in the bent double is positive. -/
theorem upperPoint_snd_pos {z : (standardFilling g).carrier}
    (hz : (collarModel 2).IsInteriorPoint z) :
    0 < (upperPoint g ((handlebodyDomain g).val z)).2 := by
  rcases lt_or_ge (rounded g ((handlebodyDomain g).val z)) (StandardCollar.level g) with h | h
  · obtain ⟨⟨x, s⟩, hs⟩ := exists_spaceCollar_eq g (rounded_val_pos g z) h
    have h0 : 0 ≤ s := by
      refine ((handlebodyDomain g).mem_carrier_iff (x, s)).1 ?_
      show spaceCollar g (x, s) ∈ (handlebodyDomain g).carrier
      rw [hs]
      exact (handlebodyDomain g).val_mem z
    have hs0 : s ≠ 0 := fun e => by
      refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint z).1 hz ?_
      show z ∈ (collarModel 2).boundary (standardFilling g).carrier
      rw [(standardFilling g).boundary_eq]
      refine .inr ⟨(x, 0), rfl, (handlebodyDomain g).val_injective ?_⟩
      show spaceCollar g (x, halfLineCoord 0) = _
      rw [halfLineCoord_eq_zero.2 rfl, ← hs, e]
    rw [← hs, upperPoint_spaceCollar]
    show 0 < bendHeight g s
    rw [← bendHeight_zero g]
    exact strictMono_bendHeight g (lt_of_le_of_ne h0 hs0.symm)
  · rw [upperPoint_of_lt g ((collarLevel_mem g 2).2.trans_le h)]
    exact Real.sqrt_pos.2 (rounded_val_pos g z)

/-- The inside of the first copy comes from the upper half space. -/
theorem exists_cutPoint_eq_upperCopy {z : (standardFilling g).carrier}
    (hz : (collarModel 2).IsInteriorPoint z) :
    ∃ v, 0 < v 1 ∧ cutTurn (toSphereThree v) ∈ offCircles g ∧
      cutPoint g (toSphereThree v) = upperCopy g z := by
  set p := bendMap g (upperCopy g z)
  have him : 0 < p.2.im := by
    change 0 < (pairPoint (upperPoint g ((handlebodyDomain g).val z))).2.im
    exact upperPoint_snd_pos hz
  have hb : p ∈ offBelts g := by
    by_contra hb
    obtain ⟨i, w, hw⟩ := exists_modelTube_zero_eq (bendMap_mem g _) hb
    rw [show p = modelTube g i (w, 0) from hw.symm, modelTube_zero] at him
    simp at him
  set q := toSphere g p
  have hq : q ∈ offCircles g := toSphere_mem hb
  have hup : q ∈ upperHalf := (ofSphere_snd_im_pos_iff hq).1 (by rw [ofSphere_toSphere hb]; exact him)
  have hN : cutTurn.symm q ≠ SphereThree.northPole := fun e => by
    have e' : q = cutTurn SphereThree.northPole := by rw [← e, cutTurn.apply_symm_apply]
    have : fibreCoord q = 0 := by
      rw [e', cutTurn, fibreCoord_fibreTurn]
      simp [fibreCoord, SphereThree.northPole, SphereThree.mk', Complex.ext_iff]
    rw [mem_upperHalf, this] at hup
    simp at hup
  have hv : cutTurn (toSphereThree (ofSphereThree (cutTurn.symm q))) = q := by
    rw [toSphereThree_ofSphereThree hN, cutTurn.apply_symm_apply]
  refine ⟨ofSphereThree (cutTurn.symm q), ?_, hv.symm ▸ hq, ?_⟩
  · rw [← cutTurn_mem_upperHalf_iff, hv]
    exact hup
  · show doublePoint g (cutTurn _) = _
    rw [hv]
    show unbend g (ofSphere g q) = _
    rw [ofSphere_toSphere hb]
    exact unbend_bendMap g _

/-- The reflected point goes to the same point of the second copy. -/
theorem cutPoint_cutReflection {v : EuclideanSpace ℝ (Fin 3)}
    (hv : cutTurn (toSphereThree v) ∈ offCircles g) {z : (standardFilling g).carrier}
    (h : cutPoint g (toSphereThree v) = upperCopy g z) :
    cutTurn (toSphereThree (cutReflection v)) ∈ offCircles g ∧
      cutPoint g (toSphereThree (cutReflection v)) = lowerCopy g z := by
  set q := cutTurn (toSphereThree v)
  have hq' : cutTurn (toSphereThree (cutReflection v)) = mirror q := cutTurn_cutReflection v
  have hm : mirror q ∈ offCircles g := fun i => by rw [uCoord_mirror]; exact hv i
  refine ⟨hq'.symm ▸ hm, ?_⟩
  show doublePoint g (cutTurn _) = _
  rw [hq']
  show unbend g (ofSphere g (mirror q)) = _
  have e : ofSphere g q = bendMap g (upperCopy g z) := by
    rw [← h]
    exact (bendMap_doublePoint g hv).symm
  rw [ofSphere_mirror, e]
  exact unbend_bendMap g (lowerCopy g z)

end Canon.DoubleModel

end
