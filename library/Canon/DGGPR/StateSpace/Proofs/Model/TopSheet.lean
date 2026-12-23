/-
The flat part of the top sheet of the standard handlebody over the segment for rows of marks.
-/
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.ModelOrientation
import Canon.DGGPR.Proofs.StateSpace.Model.ComplementDomain
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar.TopFace

/-!
# The top sheet over the segment for marks

Over a rectangle about the segment for rows of marks the profile of the standard handlebody is
constant, so the top sheet of its surface is flat there: the lift of the rectangle is smooth and
positively oriented, and the collar of the handlebody over it is vertical.

## Main definitions

* `FieldTheoryResults.DGGPR.topRegion`, `FieldTheoryResults.DGGPR.topPoint`: the rectangle and its lift.
* `FieldTheoryResults.DGGPR.collarHeightAt`: the height of a depth of the collar over the rectangle.

## Main results

* `FieldTheoryResults.DGGPR.coords3_spaceCollar_topPoint`, `FieldTheoryResults.DGGPR.toSpace_outCollar_topPoint`:
  the collar over the rectangle.
* `FieldTheoryResults.DGGPR.preservesAt_topPoint`, `FieldTheoryResults.DGGPR.injective_mfderiv_topPoint`.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Filter Function
open Canon.HandlebodyProfile (edge rounded profile factor)
open Canon.StandardSurface (plane lift InRegion)
open DGGPR.StateSpace

noncomputable section

namespace FieldTheoryResults.DGGPR

variable (g : ℕ)

/-- A rectangle about the segment for marks. -/
def topRegion : Set (ℝ × ℝ) :=
  Ioo (-(5 / 4)) (5 / 4) ×ˢ Ioo 2 3

theorem isOpen_topRegion : IsOpen topRegion :=
  isOpen_Ioo.prod isOpen_Ioo

/-- All factors of the profile exceed one half over the rectangle. -/
theorem half_lt_factor {w : ℝ × ℝ} (hw : w ∈ topRegion) {q : EuclideanSpace ℝ (Fin 3)}
    (h0 : q 0 = w.1) (h1 : q 1 = w.2) (k : Option (Fin (g + 1))) :
    1 / 2 < factor (g + 1) k q := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hw
  have hg := Nat.cast_nonneg (α := ℝ) g
  cases k with
  | none =>
    simp only [factor, h0, h1, Nat.cast_add, Nat.cast_one]
    nlinarith
  | some i =>
    simp only [factor, h0, h1]
    nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]

/-- The profile is constant over the rectangle. -/
theorem profile_eq_edge_topRegion {w : ℝ × ℝ} (hw : w ∈ topRegion)
    {q : EuclideanSpace ℝ (Fin 3)} (h0 : q 0 = w.1) (h1 : q 1 = w.2) :
    profile (g + 1) q = edge :=
  Canon.HandlebodyProfile.profile_eq_edge fun k => (half_lt_factor g hw h0 h1 k).le

/-- The point of the top sheet over a point of the plane: the upper lift, given only by the
property of being it, so that definitional checks compare points by their arguments alone. -/
def topPoint (g : ℕ) (w : ℝ × ℝ) : (Handlebody.surface g).carrier :=
  (exists_eq (a' := fun (g : ℕ) (w : ℝ × ℝ) => lift (g + 1) true w)).choose g w

/-- The point of the top sheet is the upper lift. -/
theorem topPoint_def (w : ℝ × ℝ) : topPoint g w = lift (g + 1) true w :=
  congrFun (congrFun (exists_eq (a' := fun (g : ℕ) (w : ℝ × ℝ) =>
    lift (g + 1) true w)).choose_spec g) w

theorem incl_topPoint {w : ℝ × ℝ} (hw : w ∈ topRegion) :
    Canon.RegularFunction.incl (topPoint g w) = !₂[w.1, w.2, √edge] := by
  rw [topPoint_def, Canon.StandardSurface.incl_lift true fun k =>
    (half_lt_factor g hw (q := !₂[w.1, w.2, 0]) (by simp) (by simp) k).le.trans' (by norm_num),
    profile_eq_edge_topRegion g hw (by simp) (by simp)]
  simp [Canon.StandardSurface.sign]

theorem plane_topPoint {w : ℝ × ℝ} (hw : w ∈ topRegion) :
    plane (g := g + 1) (topPoint g w) = w := by
  simp [plane, incl_topPoint g hw]

theorem injOn_topPoint : InjOn (topPoint g) topRegion := fun v hv w hw h => by
  rw [← plane_topPoint g hv, ← plane_topPoint g hw, h]

theorem contMDiffAt_topPoint {w : ℝ × ℝ} (hw : w ∈ topRegion) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (topPoint g) w := by
  let flat : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun v => !₂[v.1, v.2, √edge]
  have hflat : ContDiff ℝ ∞ flat := by
    show ContDiff ℝ ∞ fun v : ℝ × ℝ => !₂[v.1, v.2, √edge]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
      (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop)
  have hev : Canon.RegularFunction.incl ∘ topPoint g =ᶠ[𝓝 w] flat := by
    filter_upwards [isOpen_topRegion.mem_nhds hw] with v hv using incl_topPoint g hv
  rw [contMDiffAt_iff_target]
  refine ⟨Canon.RegularFunction.isEmbedding_incl.isInducing.continuousAt_iff.2
    (hflat.continuous.continuousAt.congr hev.symm), ?_⟩
  refine (((Canon.RegularFunction.proj (topPoint g w)).contDiff.comp
    hflat).contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hev] with v hv
  exact congrArg (Canon.RegularFunction.proj (topPoint g w)) hv

theorem profile_eventuallyEq_topPoint {w : ℝ × ℝ} (hw : w ∈ topRegion) :
    profile (g + 1) =ᶠ[𝓝 (Canon.RegularFunction.incl (topPoint g w))] fun _ => edge := by
  have hc : Continuous fun q : EuclideanSpace ℝ (Fin 3) => (q 0, q 1) := by fun_prop
  filter_upwards [(isOpen_topRegion.preimage hc).mem_nhds
    (show (_, _) ∈ topRegion by simpa [incl_topPoint g hw] using hw)] with q hq
  exact profile_eq_edge_topRegion g hq rfl rfl

/-- The differential of the lift is a right inverse of that of the projection. -/
theorem mfderiv_plane_topPoint {w : ℝ × ℝ} (hw : w ∈ topRegion) (v : ℝ × ℝ) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (plane (g := g + 1)) (topPoint g w)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topPoint g) w v) = v := by
  have h := mfderiv_comp w
    (Canon.StandardSurface.contMDiff_plane.mdifferentiableAt (by simp))
    ((contMDiffAt_topPoint g hw).mdifferentiableAt (by simp))
  have he : plane (g := g + 1) ∘ topPoint g =ᶠ[𝓝 w] id := by
    filter_upwards [isOpen_topRegion.mem_nhds hw] with u hu using plane_topPoint g hu
  rw [he.mfderiv_eq, mfderiv_id] at h
  exact (congrArg (fun L => L v) h).symm

theorem injective_mfderiv_topPoint {w : ℝ × ℝ} (hw : w ∈ topRegion) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topPoint g) w) := fun v v' h => by
  rw [← mfderiv_plane_topPoint g hw v, h, mfderiv_plane_topPoint g hw v']

/-- **The lift is positive**: the plane oriented by its two coordinates. -/
theorem preservesAt_topPoint {w : ℝ × ℝ} (hw : w ∈ topRegion) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) Canon.Skein.Torus.planeOrientation).PreservesAt
      (Handlebody.surface g).orientation (topPoint g) w := by
  have hπ : (Handlebody.surface g).orientation.PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) Canon.Skein.Torus.planeOrientation)
      (plane (g := g + 1)) (topPoint g w) := by
    rw [DefectTQFT.AGS.handlebodySurface_orientation, Canon.StandardSurface.leftOrientation,
      Manifold.Orientation.preservesAt_iff_other]
    exact Canon.StandardSurface.preservesOrientationAt_plane
      (by simp [incl_topPoint g hw, Canon.HandlebodyProfile.edge_pos])
      (profile_eventuallyEq_topPoint g hw)
  refine Manifold.Orientation.PreservesAt.of_comp_left hπ ?_
    (Canon.StandardSurface.contMDiff_plane.mdifferentiableAt (by simp))
    ((contMDiffAt_topPoint g hw).mdifferentiableAt (by simp))
  refine (Manifold.Orientation.preservesAt_id _ w).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_topRegion.mem_nhds hw] with u hu
  exact (plane_topPoint g hu).symm

/-- The height over the rectangle of the points of the collar at depth `u`. -/
def collarHeightAt (u : ℝ) : ℝ :=
  √(edge - Canon.DoubleModel.collarLevel (g + 1) u)

theorem collarLevel_lt_edge (u : ℝ) : Canon.DoubleModel.collarLevel (g + 1) u < edge :=
  (Canon.DoubleModel.collarLevel_mem (g + 1) u).2.trans_le (Complement.level_le_edge g)

theorem collarHeightAt_pos (u : ℝ) : 0 < collarHeightAt g u :=
  Real.sqrt_pos.2 (sub_pos.2 (collarLevel_lt_edge g u))

theorem continuous_collarHeightAt : Continuous (collarHeightAt g) :=
  (continuous_const.sub (Canon.DoubleModel.contDiff_collarLevel (g + 1)).continuous).sqrt

theorem strictAnti_collarHeightAt : StrictAnti (collarHeightAt g) := fun _ v h =>
  Real.sqrt_lt_sqrt (sub_pos.2 (collarLevel_lt_edge g v)).le
    (sub_lt_sub_left (Canon.DoubleModel.strictMono_collarLevel (g + 1) h) _)

/-- **Over the rectangle the collar is vertical**, at all depths. -/
theorem coords3_spaceCollar_topPoint {w : ℝ × ℝ} (hw : w ∈ topRegion) (t : ℝ) :
    Knot.coords3 (Canon.DoubleModel.spaceCollar (g + 1) (topPoint g w, t)) =
      (w.1, w.2, collarHeightAt g t) := by
  rw [topPoint_def]
  set y : Canon.HandlebodyProfile.Surface (g + 1) := lift (g + 1) true w
  have hy : Canon.RegularFunction.incl y = !₂[w.1, w.2, √edge] :=
    (congrArg Canon.RegularFunction.incl (topPoint_def g w).symm).trans (incl_topPoint g hw)
  have hflat : ∀ k, 1 / 2 < factor (g + 1) k (Canon.RegularFunction.incl y) :=
    half_lt_factor g hw (by simp [hy]) (by simp [hy])
  have hs := Canon.StandardCollar.sink_spec (g + 1)
    (p := Canon.DoubleModel.levelMap (g + 1) (y, t))
    (Canon.DoubleModel.collarLevel_mem (g + 1) t)
  have hr := Canon.DoubleModel.rounded_spaceCollar (g + 1) (y, t)
  change Knot.coords3 (Canon.StandardCollar.normalMap (g + 1) (Canon.StandardCollar.sink (g + 1)
    (Canon.DoubleModel.levelMap (g + 1) (y, t)))) = _
  change rounded (g + 1) (Canon.StandardCollar.normalMap (g + 1) (Canon.StandardCollar.sink (g + 1)
    (Canon.DoubleModel.levelMap (g + 1) (y, t)))) = _ at hr
  obtain ⟨hb, hc⟩ := hs
  obtain ⟨⟨b, s⟩, hbs⟩ : ∃ z, z = Canon.StandardCollar.sink (g + 1)
    (Canon.DoubleModel.levelMap (g + 1) (y, t)) := ⟨_, rfl⟩
  rw [← hbs] at hb hc hr ⊢
  obtain rfl : y = b := (congrArg Prod.fst hc :).symm
  have h2 : Canon.RegularFunction.incl y 2 = √edge := by simp [hy]
  have hlt := Canon.StandardCollar.lt_half_of_mem_band hflat h2 hb
  rw [Canon.StandardCollar.normalMap_of_flat hflat] at hr ⊢
  have hsq : (√edge * (1 - 2 * s)) ^ 2 = edge - Canon.DoubleModel.collarLevel (g + 1) t := by
    rw [← hr, rounded, profile_eq_edge_topRegion g hw (by simp [hy]) (by simp [hy]), h2]
    simp
  have hz : √edge * (1 - 2 * s) = collarHeightAt g t := by
    rw [collarHeightAt, ← hsq, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (by linarith))]
  simp [hy, hz, Knot.coords3_apply]

/-- **Over the rectangle the collar of the handlebody is vertical.** -/
theorem toSpace_outCollar_topPoint {w : ℝ × ℝ} (hw : w ∈ topRegion)
    (u : EuclideanHalfSpace 1) :
    Handlebody.toSpace g ((Handlebody.bordism g).outCollar (u, topPoint g w)) =
      (w.1, w.2, collarHeightAt g (u.1 0)) := by
  rw [Handlebody.toSpace_outCollar]
  exact coords3_spaceCollar_topPoint g hw _

end FieldTheoryResults.DGGPR

end
