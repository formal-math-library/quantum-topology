/-
Linearising embeddings of plain and marked cubes without moving points onto or off the axis.
-/
import Canon.ChainFactorization.MarkedCubes
import Canon.Lemmas.FactorizationHomology.CubeDeformation.Hom

/-!
# Deforming embeddings of plain and marked cubes

An embedding of unions of cubes is deformed to a rectilinear one by shrinking the cubes about
their centres and then linearising there.  When the radii are also small against the distance
from the axis of the centres that lie off it, every stage respects the subspace: the centres of
marked cubes lie in the axis and the matrices along it preserve it.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.small`: the small radii of a marked embedding.
* `FieldTheoryResults.DefectTriple.shrunkMarked`, `linearisedMarked`: the two deformations.
* `FieldTheoryResults.DefectTriple.exists_homotopy_linearised`: the homotopy from the identity to the
  linearisation at the centres.
-/

open CategoryTheory Topology Set Metric FactorizationHomology ChainFactorization
open ChainFactorization.SliceExtension FactorizationHomology.CubeDeformation
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

/-- A point lies in the axis exactly when its last coordinates vanish. -/
theorem mem_axis_iff (x : Fin n → ℝ) : x ∈ axis d n ↔ rest d n x = 0 := by
  refine ⟨fun h => funext fun i => ?_, fun h i hi => ?_⟩
  · rw [rest_apply]
    split_ifs with hi
    · rfl
    · exact h i (not_lt.1 hi)
  · have := congrFun h i
    rwa [rest_apply, if_neg (not_lt.2 hi)] at this

/-- The axis is closed under linear combinations of two points. -/
theorem add_smul_mem_axis {x y : Fin n → ℝ} (hx : x ∈ axis d n) (hy : y ∈ axis d n) (r : ℝ) :
    x + r • y ∈ axis d n := fun i hi => by simp [hx i hi, hy i hi]

/-- Scaling by a nonzero number keeps a point in or off the axis. -/
theorem smul_mem_axis_iff {r : ℝ} (hr : r ≠ 0) (y : Fin n → ℝ) :
    r • y ∈ axis d n ↔ y ∈ axis d n :=
  forall₂_congr fun i _ => by simp [hr]

/-- The centre lies in the axis. -/
theorem origin_mem_axis : (origin : Cube n).1 ∈ axis d n := fun _ _ => rfl

/-- The retraction onto the half cube keeps the axis. -/
theorem half_mem_axis {x : Fin n → ℝ} (hx : x ∈ axis d n) : (half x).1 ∈ axis d n := fun i hi => by
  show max (-(1 / 2)) (min (x i) (1 / 2)) = 0
  rw [hx i hi]
  norm_num

/-- The matrices of the path of a rectilinear map keep the axis. -/
theorem twist_mapsTo_axis (ρ : RectMap n) (t : ℝ) :
    MapsTo ((ρ.twist t : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (axis d n) (axis d n) :=
  fun v hv i hi => by
    change RectMap.diagCLM _ v i = 0
    rw [RectMap.diagCLM_apply, hv i hi, mul_zero]

variable {a b : MarkedCubes d n}

/-- A cube of a marked embedding has its centre on the submanifold exactly when it is marked. -/
theorem centre_mem_submanifold_iff (e : a ⟶ b) (c : Fin a.card) :
    (b.marked (target e.1 c) = true ∧ centre e.1 c ∈ axis d n) ↔ a.marked c = true :=
  (e.2.1 (c, origin)).trans (and_iff_left origin_mem_axis)

/-- The matrices of a marked embedding over the axis of a marked cube keep the axis. -/
theorem matrixAt_mapsTo (e : a ⟶ b) {c : Fin a.card} (hc : a.marked c = true) {x : Fin n → ℝ}
    (hx : x ∈ axis d n) (t : I) : MapsTo (matrixAt e.1 c x t) (axis d n) (axis d n) :=
  e.2.2 (c, half x) ⟨hc, half_mem_axis hx⟩ t

/-- The averaged matrices of a marked embedding send the axis of a marked cube to the axis. -/
theorem slope_mem_axis (e : a ⟶ b) {c : Fin a.card} (hc : a.marked c = true) (p : Stage)
    {x : Fin n → ℝ} (hx : x ∈ axis d n) : CubeDeformation.slope e.1 c p x x ∈ axis d n := by
  intro i hi
  have hm : Continuous fun u : ℝ => matrixAt e.1 c (u • (p.1.1 : ℝ) • x) p.1.2 :=
    (continuous_matrixAt c).comp (continuous_const.prodMk
      ((continuous_id.smul continuous_const).prodMk continuous_const))
  rw [CubeDeformation.slope, ContinuousLinearMap.intervalIntegral_apply (hm.intervalIntegrable _ _)]
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).intervalIntegral_comp_comm
    (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
    (f := fun u : ℝ => matrixAt e.1 c (u • (p.1.1 : ℝ) • x) p.1.2 x)
    ((hm.clm_apply continuous_const).intervalIntegrable _ _)
  rw [ContinuousLinearMap.proj_apply] at h
  rw [← h]
  refine Eq.trans (intervalIntegral.integral_congr fun u _ => ?_) intervalIntegral.integral_zero
  exact matrixAt_mapsTo e hc (by
    rw [← zero_add (u • (p.1.1 : ℝ) • x)]
    exact add_smul_mem_axis (fun _ _ => rfl) (by
      simpa using add_smul_mem_axis (x := 0) (fun _ _ => rfl) hx (p.1.1 : ℝ)) u) _ hx i hi

/-- The bound on the radius of a cube: the distance from the axis of the centre of a plain cube
in a marked one, and one for the other cubes. -/
def axisBound (e : a ⟶ b) (c : Fin a.card) : Ioi (0 : ℝ) :=
  if h : a.marked c = false ∧ b.marked (target e.1 c) = true then
    ⟨‖rest d n (centre e.1 c)‖, norm_pos_iff.2 fun h0 => by
      have := (centre_mem_submanifold_iff e c).1 ⟨h.2, (mem_axis_iff _).2 h0⟩
      rw [h.1] at this
      exact Bool.false_ne_true this⟩
  else ⟨1, zero_lt_one' ℝ⟩

/-- The bounds on the radii are continuous in the marked embedding. -/
theorem continuous_axisBound (c : Fin a.card) :
    Continuous fun e : a ⟶ b => axisBound e c := by
  have ht : IsLocallyConstant fun e : a ⟶ b => target e.1 c :=
    (IsLocallyConstant.iff_continuous _).2 ((continuous_target c).comp continuous_subtype_val)
  refine continuous_induced_rng.2 ?_
  refine continuous_iff_continuousAt.2 fun e₀ => ?_
  have h : Continuous fun e : a ⟶ b =>
      if a.marked c = false ∧ b.marked (target e₀.1 c) = true then
        ‖rest d n (centre e.1 c)‖ else 1 := by
    split_ifs
    · exact ((rest d n).continuous.comp
        ((continuous_centre c).comp continuous_subtype_val)).norm
    · exact continuous_const
  refine h.continuousAt.congr ?_
  filter_upwards [ht.eventually_eq e₀] with e he
  simp only [Function.comp_apply, axisBound, he]
  split_ifs <;> rfl

/-- The small radii of a marked embedding. -/
def small (e : a ⟶ b) : Small n a.card b.card := toSmall (fun c => axisBound e c, e.1)

/-- The small radii are continuous in the marked embedding. -/
theorem continuous_small : Continuous fun e : a ⟶ b => small e :=
  continuous_toSmall.comp ((continuous_pi continuous_axisBound).prodMk continuous_subtype_val)

/-- Shrinking cubes about their centres respects the subspace. -/
theorem isMarkedEmbedding_shrink (e : a ⟶ b) (τ : I) :
    MarkedCubes.IsMarkedEmbedding (d := d) a a (shrink (small e) τ) := by
  refine ⟨fun p => ?_, fun p _ t => ?_⟩
  · change (a.marked _ = true ∧ ((scaling (small e) τ p.1).apply p.2).1 ∈ axis d n) ↔ _
    rw [scaling_apply, smul_mem_axis_iff (factor_mem ((small e).2 p.1).1.1
      ((small e).2 p.1).1.2 τ).1.ne']
    rfl
  · exact twist_mapsTo_axis _ _

/-- A marked embedding shrunk at the time `τ`. -/
def shrunkMarked (e : a ⟶ b) (τ : I) : a ⟶ b :=
  ⟨shrunk (small e) τ, (isMarkedEmbedding_shrink e τ).comp e.2⟩

/-- The linearised point of a cube stays within the distance to the axis of a plain cube's
centre in a marked cube. -/
theorem linPoint_not_mem_axis (e : a ⟶ b) {c : Fin a.card} (hc : a.marked c = false)
    (hb : b.marked (target e.1 c) = true) (p : Stage) (y : Cube n) :
    linPoint (small e) p c y.1 ∉ axis d n := by
  intro h
  have h1 := norm_linPoint_sub_lt (small e) p c y
  have h2 : reach (small e).1.1 (small e).1.2 c ≤ (axisBound e c : ℝ) / 2 :=
    reach_toSmall_le (fun c => axisBound e c, e.1) c
  rw [axisBound, dif_pos ⟨hc, hb⟩] at h2
  have h3 : ‖rest d n (centre e.1 c)‖ ≤ ‖linPoint (small e) p c y.1 - centre e.1 c‖ := by
    have : rest d n (linPoint (small e) p c y.1 - centre e.1 c) = -rest d n (centre e.1 c) := by
      rw [map_sub, (mem_axis_iff _).1 h, zero_sub]
    rw [← norm_neg, ← this]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [rest_apply]
    split_ifs
    · simp
    · exact norm_le_pi_norm _ i
  have h4 : 0 ≤ ‖rest d n (centre e.1 c)‖ := norm_nonneg _
  change ‖linPoint (small e) p c y.1 - centre e.1 c‖ < _ at h1
  linarith

/-- The linearised embeddings respect the subspace. -/
theorem isMarkedEmbedding_linearised (e : a ⟶ b) (p : Stage) :
    MarkedCubes.IsMarkedEmbedding (d := d) a b (linearised (small e) p) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, y⟩
    change (b.marked (target e.1 c) = true ∧ linPoint (small e) p c y.1 ∈ axis d n) ↔
      (a.marked c = true ∧ y.1 ∈ axis d n)
    rcases hc : a.marked c with _ | _
    · exact iff_of_false (fun h => linPoint_not_mem_axis e hc h.1 p y h.2) (by simp)
    obtain ⟨hb, hcen⟩ := (centre_mem_submanifold_iff e c).2 hc
    rw [and_iff_right hb, and_iff_right rfl]
    have hr : (small e).1.2 c ≠ 0 := ((small e).2 c).1.1.ne'
    refine ⟨fun h => ?_, fun hy => ?_⟩
    · set x := radial (small e).1.2 c y.1 with hx
      have hs : CubeDeformation.slope e.1 c p x x ∈ axis d n := fun i hi => by
        have hi' : centre e.1 c i + CubeDeformation.slope e.1 c p x x i = 0 := h i hi
        simpa [hcen i hi] using hi'
      suffices x ∈ axis d n from (smul_mem_axis_iff hr _).1 this
      by_cases ha : p.1.1 = 0
      · rw [slope_of_eq_zero e.1 c ha] at hs
        let M : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ := (matrixAt e.1 c 0 p.1.2).toLinearMap
        let W : Submodule ℝ (Fin n → ℝ) :=
          { carrier := axis d n
            add_mem' := fun {u v} hu hv i hi => by simp [hu i hi, hv i hi]
            zero_mem' := fun _ _ => rfl
            smul_mem' := fun r u hu i hi => by simp [hu i hi] }
        have hM : Function.Injective M := (ContinuousLinearEquiv.unitsEquiv ℝ _
          (e.1.path ((c, half (0 : Fin n → ℝ)), p.1.2))).injective
        have hW : W.map M = W := Submodule.eq_of_le_of_finrank_eq
          (Submodule.map_le_iff_le_comap.2 fun v hv =>
            matrixAt_mapsTo e hc (fun _ _ => rfl) p.1.2 hv)
          (W.equivMapOfInjective M hM).finrank_eq.symm
        obtain ⟨v, hv, hvx⟩ := Submodule.mem_map.1 (hW.symm ▸ (hs : M x ∈ W) : M x ∈ W.map M)
        exact hM hvx ▸ hv
      · have hb1 : p.1.2 = 1 := p.2.resolve_right ha
        have ha' : (p.1.1 : ℝ) ≠ 0 := fun h => ha (Subtype.ext h)
        obtain ⟨g, -, hg⟩ := exists_coord e.1 c
        have hxn : ‖x‖ ≤ 1 / 2 := norm_radial_le (small e) c y
        have h5 := smul_slope_apply e.1 c hb1 hg hxn
        have hxm : (p.1.1 : ℝ) • x ∈ Cube n := mem_cube_of_norm_lt <| by
          rw [norm_smul, Real.norm_of_nonneg p.1.1.2.1]
          have := mul_le_of_le_one_left (norm_nonneg x) p.1.1.2.2
          linarith
        have h6 : (e.1.map (c, ⟨_, hxm⟩)).2.1 ∈ axis d n := by
          rw [(hg ⟨_, hxm⟩).1, show g ((p.1.1 : ℝ) • x) =
            centre e.1 c + (p.1.1 : ℝ) • CubeDeformation.slope e.1 c p x x by rw [h5, add_sub_cancel]]
          exact add_smul_mem_axis hcen hs _
        have h7 := ((e.2.1 (c, ⟨_, hxm⟩)).1
          ⟨(congrArg b.marked (fst_map_eq_target e.1 c _)).trans hb, h6⟩).2
        exact (smul_mem_axis_iff ha' _).1 h7
    · have hx : radial (small e).1.2 c y.1 ∈ axis d n := (smul_mem_axis_iff hr _).2 hy
      have := add_smul_mem_axis hcen (slope_mem_axis e hc p hx) 1
      rwa [one_smul] at this
  · rintro ⟨c, y⟩ ⟨hc, hy⟩ t
    change MapsTo ((linPath (small e) p ((c, y), t) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
      _ _
    rw [linPath, Units.val_mul]
    intro v hv
    refine e.2.2 (c, half _) ⟨hc, half_mem_axis (by
      simpa [radial] using add_smul_mem_axis (x := 0) (fun _ _ => rfl)
        ((smul_mem_axis_iff ((small e).2 c).1.1.ne' y.1).2 hy) (p.1.1 : ℝ))⟩ _
      (twist_mapsTo_axis (scaling (small e) 1 c) (t : ℝ) hv)

/-- A marked embedding linearised at the stage `p`. -/
def linearisedMarked (e : a ⟶ b) (p : Stage) : a ⟶ b :=
  ⟨linearised (small e) p, isMarkedEmbedding_linearised e p⟩

/-- The last stage: linearised at the centres, with the paths run back to their start. -/
def lastStage : Stage := ⟨(0, 0), Or.inr rfl⟩

variable (a b)

/-- The linearisation at the centres, as a continuous map. -/
def linearisedLast : C(a ⟶ b, a ⟶ b) where
  toFun e := linearisedMarked e lastStage
  continuous_toFun := (continuous_linearised.comp
    (continuous_small.prodMk continuous_const)).subtype_mk _

/-- Marked embeddings deform to their linearisations at the centres. -/
theorem exists_homotopy_linearised :
    Nonempty (ContinuousMap.Homotopy (ContinuousMap.id (a ⟶ b)) (linearisedLast a b)) := by
  let h : C(a ⟶ b, a ⟶ b) :=
    ⟨fun e => shrunkMarked e 1, (continuous_shrunk.comp
      (continuous_small.prodMk continuous_const)).subtype_mk _⟩
  let A : ContinuousMap.Homotopy (ContinuousMap.id (a ⟶ b)) h :=
    { toFun := fun q => shrunkMarked q.2 q.1
      continuous_toFun := (continuous_shrunk.comp
        ((continuous_small.comp continuous_snd).prodMk continuous_fst)).subtype_mk _
      map_zero_left := fun e => Subtype.ext (shrunk_zero (small e))
      map_one_left := fun _ => rfl }
  have hs0 : stageAt 0 = ⟨(1, 1), Or.inl rfl⟩ := stageAt_zero
  have hs1 : stageAt 1 = lastStage := by
    refine Subtype.ext (Prod.ext ?_ ?_) <;>
      exact projIcc_of_le_left zero_le_one (by simp)
  let B : ContinuousMap.Homotopy h (linearisedLast a b) :=
    { toFun := fun q => linearisedMarked q.2 (stageAt q.1)
      continuous_toFun := (continuous_linearised.comp ((continuous_small.comp
        continuous_snd).prodMk (continuous_stageAt.comp continuous_fst))).subtype_mk _
      map_zero_left := fun e => Subtype.ext (by
        change linearised (small e) (stageAt 0) = shrunk (small e) 1
        rw [hs0, shrunk_one])
      map_one_left := fun e => Subtype.ext (by
        change linearised (small e) (stageAt 1) = _
        rw [hs1]
        rfl) }
  exact ⟨A.trans B⟩

end FieldTheoryResults.DefectTriple

end
