import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Labelled
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapCollar
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.Collar
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The family of framed discs

A disc is given by a linear position of the plane in four coordinates, the first time as a linear
form on the plane and an orthonormal frame of the plane.  The position and the first time are read
at the radially shrunk point and the last time is the squared distance from the origin minus two, so
over the upper interval of the last time the disc is the product of a circle with the interval.
These data form a space over which the discs are a placed family of patches, so maps of simplices
into the space give simplices of framed bordisms, naturally.

Turning the frame of a disc gives the same bordism as turning its position and first time.  The
turned positions are deformed to the standard one through embeddings, so the loop of discs with
turned frames is null in the space of all discs.  The boundary circle does not see the frame, so
during this deformation it moves along a sphere of circles.

## Main definitions

* `FusionFieldTheory.RotationSphere.Discs`: the data of a disc.
* `FusionFieldTheory.RotationSphere.discMap`: discs as simplices of framed bordisms.
* `FusionFieldTheory.RotationSphere.spin`: the deformation of the turned disc to the standard one.

## Main results

* `FusionFieldTheory.RotationSphere.isPlaced_discPatches`.
* `FusionFieldTheory.RotationSphere.discFamily_turn`: turning the frame and turning the disc agree.
* `FusionFieldTheory.RotationSphere.discFamily_spin_zero`, `spin_one`: the two ends.
-/

open CategoryTheory Simplicial Opposite Set Function Canon.Bordism CobordismLow Matrix
open CobordismLow.DimensionTwo.Framed (labelType forgetLabels)
open CobordismLow.Opens (fieldBord value)
open scoped ContDiff

noncomputable section

namespace FusionFieldTheory.RotationSphere

/-- A position of the plane, a first time and a frame of the plane. -/
abbrev DiscData : Type :=
  ((Fin 2 → Fin 4 → ℝ) × (Fin 2 → ℝ)) × (Fin 2 → Fin 2 → ℝ)

/-- The data of a disc: a bounded embedding of the plane, a first time of slope at most one and an
orthonormal frame. -/
def IsDisc (x : DiscData) : Prop :=
  (LinearIndependent ℝ x.1.1 ∧ (∀ j r, |x.1.1 j r| ≤ 2) ∧ x.1.2 0 ^ 2 + x.1.2 1 ^ 2 ≤ 1) ∧
    ∀ i j, x.2 i ⬝ᵥ x.2 j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j

/-- The space of discs. -/
abbrev Discs : Type := {x : DiscData // IsDisc x}

/-- The intervals of the disc: the first time of the disc is inside the gap, so is the last time of
its centre, and the upper interval of the last time is the unit interval. -/
def discGrid : MovingGrid Discs (fun i ↦ (CobordismLow.Local.unitIndex i).len) where
  lo r j := .const _ (-4 + ![6, 4] r * (j : ℕ))
  hi r j := .const _ (![-2, -3] r + ![6, 4] r * (j : ℕ))
  lo_lt_hi r j _ := by fin_cases r <;> simp <;> linarith
  monotone_lo r _ _ _ h := add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h)
    (by fin_cases r <;> norm_num)) _
  monotone_hi r _ _ _ h := add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h)
    (by fin_cases r <;> norm_num)) _

/-- The linear position of a point of the plane in a disc. -/
def discPosition (z : (Fin 2 → ℝ) × DiscData) : Fin 4 → ℝ :=
  z.1 0 • z.2.1.1 0 + z.1 1 • z.2.1.1 1

/-- The times of a point of a disc. -/
def discTimes (z : (Fin 2 → ℝ) × DiscData) : Fin 2 → ℝ :=
  ![shrink z.1 ⬝ᵥ z.2.1.2, z.1 ⬝ᵥ z.1 - 2]

/-- The discs as one patch. -/
abbrev discPatches : Patches Discs 2 1 where
  num := 1
  coords := 4
  label _ := 0
  dom _ := {q | q.1 ⬝ᵥ q.1 < 3}
  param _ q := (discPosition (shrink q.1, q.2.1), discTimes (q.1, q.2.1))
  frame _ q j := collarFrame q.1 (q.2.1.2 j)

/-- The position and the times depend smoothly on the point and the data. -/
theorem contDiff_discParam : ContDiff ℝ ∞ fun z : (Fin 2 → ℝ) × DiscData ↦
    (discPosition (shrink z.1, z.2), discTimes z) := by
  have hs : ∀ i, ContDiff ℝ ∞ fun z : (Fin 2 → ℝ) × DiscData ↦ shrink z.1 i := fun i ↦
    (contDiff_apply ℝ ℝ i).comp (contDiff_shrink.comp contDiff_fst)
  refine ((((hs 0).smul (by fun_prop)).add ((hs 1).smul (by fun_prop))) :
    ContDiff ℝ ∞ fun z : (Fin 2 → ℝ) × DiscData ↦ discPosition (shrink z.1, z.2)).prodMk
    (contDiff_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · simp only [discTimes, Matrix.cons_val_zero, dot_two]
    exact ((hs 0).mul (by fun_prop)).add ((hs 1).mul (by fun_prop))
  · simp only [discTimes, Matrix.cons_val_one, Matrix.cons_val_fin_one, dot_two]
    fun_prop

/-- The first time of a point of a disc is at most one in absolute value. -/
theorem abs_discTimes_zero_le (u : Fin 2 → ℝ) (x : Discs) : |discTimes (u, x.1) 0| ≤ 1 := by
  have h := dot_shrink_le_one u
  rw [dot_two] at h
  refine abs_le_one_iff_mul_self_le_one.2 ?_
  simp only [discTimes, Matrix.cons_val_zero, dot_two]
  nlinarith [x.2.1.2.2, sq_nonneg (shrink u 0 * x.1.1.2 1 - shrink u 1 * x.1.1.2 0),
    sq_nonneg (shrink u 0), sq_nonneg (shrink u 1)]

/-- The times of a disc are over the intervals exactly inside the disc. -/
theorem discTimes_mem_span_iff {q : (Fin 2 → ℝ) × Discs} :
    discTimes (q.1, q.2.1) ∈ discGrid.span q.2 ↔ q.1 ⬝ᵥ q.1 < 3 := by
  simp only [MovingGrid.span, mem_ofPred_eq, Fin.forall_fin_two, discGrid]
  rw [dot_two]
  constructor
  · rintro ⟨-, -, h⟩
    simp [discTimes] at h
    linarith
  · intro h
    obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_discTimes_zero_le q.1 q.2)
    have h₀ := add_nonneg (mul_self_nonneg (q.1 0)) (mul_self_nonneg (q.1 1))
    simp [discTimes] at h₁ h₂ ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The derivative of a disc. -/
theorem deriv_disc (q : (Fin 2 → ℝ) × Discs) (v : Fin 2 → ℝ) :
    discPatches.deriv (0 : Fin 1) q v = (discPosition (fderiv ℝ shrink q.1 v, q.2.1),
      ![fderiv ℝ shrink q.1 v ⬝ᵥ q.2.1.1.2, 2 * (q.1 ⬝ᵥ v)]) := by
  let A : ∀ i : Fin 2, (Fin 2 → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj i
  have hA : ∀ i, HasFDerivAt (fun w : Fin 2 → ℝ ↦ w i) (A i) q.1 := fun i ↦ hasFDerivAt_apply i q.1
  have hS := (contDiff_shrink.differentiable (by simp) q.1).hasFDerivAt
  have hs : ∀ i, HasFDerivAt (fun w ↦ shrink w i) ((A i).comp (fderiv ℝ shrink q.1)) q.1 :=
    hasFDerivAt_pi'.1 hS
  have hp : HasFDerivAt (fun w : Fin 2 → ℝ ↦ discPosition (shrink w, q.2.1))
      (((A 0).comp (fderiv ℝ shrink q.1)).smulRight (q.2.1.1.1 0) +
        ((A 1).comp (fderiv ℝ shrink q.1)).smulRight (q.2.1.1.1 1)) q.1 := by
    simpa [discPosition, Pi.add_def] using
      ((hs 0).smul_const (q.2.1.1.1 0)).add ((hs 1).smul_const (q.2.1.1.1 1))
  have h₀ := ((hs 0).mul_const (q.2.1.1.2 0)).add ((hs 1).mul_const (q.2.1.1.2 1))
  have h₁ := (((hA 0).mul (hA 0)).add ((hA 1).mul (hA 1))).sub_const 2
  have ht : HasFDerivAt (fun w : Fin 2 → ℝ ↦ discTimes (w, q.2.1))
      (ContinuousLinearMap.pi ![q.2.1.1.2 0 • (A 0).comp (fderiv ℝ shrink q.1) +
          q.2.1.1.2 1 • (A 1).comp (fderiv ℝ shrink q.1),
        ((q.1 0 • A 0 + q.1 0 • A 0) + (q.1 1 • A 1 + q.1 1 • A 1))]) q.1 :=
    hasFDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨by simpa [discTimes, dot_two, Pi.add_def] using h₀,
      by simpa [discTimes, dot_two, Pi.add_def] using h₁⟩)
  show fibreDeriv (discPatches.param 0) q v = _
  rw [show fibreDeriv (discPatches.param 0) q = _ from (hp.prodMk ht).fderiv]
  refine Prod.ext (by simp [discPosition, A]) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  all_goals simp [A]
  all_goals ring

/-- A disc is embedded by its position. -/
theorem eq_of_discPosition_eq (x : Discs) {v v' : Fin 2 → ℝ}
    (h : discPosition (v, x.1) = discPosition (v', x.1)) : v = v' := by
  have hli := Fintype.linearIndependent_iff.1 x.2.1.1 (v - v') (by
    simp only [Fin.sum_univ_two, Pi.sub_apply, sub_smul]
    simp only [discPosition] at h
    linear_combination (norm := module) h)
  exact sub_eq_zero.1 (funext hli)

/-- Inside a disc the coordinates are less than two in absolute value. -/
theorem abs_lt_two_of_mem {u : Fin 2 → ℝ} (hu : u ⬝ᵥ u < 3) (i : Fin 2) :
    |u i| < 2 := by
  rw [dot_two] at hu
  refine abs_lt_of_sq_lt_sq ?_ zero_le_two
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

/-- Shrunk coordinates are at most one in absolute value. -/
theorem abs_shrink_le_one (u : Fin 2 → ℝ) (i : Fin 2) : |shrink u i| ≤ 1 := by
  have h := dot_shrink_le_one u
  rw [dot_two] at h
  refine abs_le_one_iff_mul_self_le_one.2 ?_
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (shrink u 0), sq_nonneg (shrink u 1)]

/-- An orthonormal frame is a basis. -/
theorem IsDisc.linearIndependent_frame {x : DiscData} (h : IsDisc x) :
    LinearIndependent ℝ x.2 := by
  refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
  have := congrArg (· ⬝ᵥ x.2 i) hc
  fin_cases i <;>
    simpa [Fin.sum_univ_two, smul_dotProduct, h.2 _ _, Matrix.one_apply] using this

/-- The frames of discs vary continuously. -/
theorem continuous_discFrame : Continuous fun q : (Fin 2 → ℝ) × Discs ↦
    fun j ↦ collarFrame q.1 (q.2.1.2 j) :=
  continuous_pi fun j ↦ continuous_collarFrame.comp (continuous_fst.prodMk
    ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd).snd))

/-- **The discs are placed.** -/
theorem isPlaced_discPatches : discPatches.IsPlaced discGrid where
  isOpen _ := isOpen_lt (by simp only [dot_two]; fun_prop) continuous_const
  smooth _ := IsSmoothAlongFibres.of_contDiff_param contDiff_discParam continuous_subtype_val _
  continuousOn_frame _ := continuous_discFrame.continuousOn
  inj {s i i' v v'} _ _ e := by
    refine ⟨Subsingleton.elim (α := Fin 1) _ _, eq_of_shrink_eq ?_
      (eq_of_discPosition_eq s (congrArg Prod.fst e :))⟩
    simpa [discTimes] using congrFun (congrArg Prod.snd e :) 1
  injective_deriv {i q} _ := (injective_iff_map_eq_zero _).2 fun v e ↦ by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [deriv_disc] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have ht : q.1 ⬝ᵥ v = 0 := by simpa using congrFun e₂ 1
    have h0 : fderiv ℝ shrink q.1 v = 0 :=
      eq_of_discPosition_eq q.2 (e₁.trans (by simp [discPosition]))
    rw [fderiv_shrink_apply, ht, mul_zero, mul_zero, zero_smul, add_zero] at h0
    exact (smul_eq_zero.1 h0).resolve_left (radialScale_pos _).ne'
  frame_indep {i q} _ := linearIndependent_collarFrame q.1 q.2.2.linearIndependent_frame
  mem_span {i q} hq := discTimes_mem_span_iff.2 hq
  proper i K hK hKD := by
    have hc : Continuous fun q : (Fin 2 → ℝ) × Discs ↦ (discTimes (q.1, q.2.1), q.2) := by
      refine Continuous.prodMk ?_ continuous_snd
      exact (contDiff_discParam.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).snd
    refine ((isCompact_closedBall (0 : Fin 2 → ℝ) 2).prod
      (hK.image continuous_snd)).of_isClosed_subset ?_ fun q hq ↦ ⟨?_, _, hq.2, rfl⟩
    · convert hK.isClosed.preimage hc using 1
      ext q
      exact ⟨fun hq ↦ hq.2, fun hq ↦ ⟨discTimes_mem_span_iff.1 (hKD _ hq), hq⟩⟩
    · exact mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_two).2
        fun j ↦ (abs_lt_two_of_mem hq.1 j).le)
  bounded i := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 4 → ℝ)) (r := 4)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun r ↦ ?_)
    have h := fun j ↦ mul_le_mul (abs_shrink_le_one q.1 j) (q.2.2.1.2.1 j r) (abs_nonneg _)
      zero_le_one
    simp only [← abs_mul] at h
    simp only [discPosition, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    linarith [abs_add_le (shrink q.1 0 * q.2.1.1.1 0 r) (shrink q.1 1 * q.2.1.1.1 1 r), h 0, h 1]
  regular {i q} hq r j hj w := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨hlo, hhi⟩ := hj
    rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_discTimes_zero_le q.1 q.2)
      simp [discGrid, Patches.time] at hlo hhi
      fin_cases j <;> simp at hlo hhi <;> linarith
    · simp [discGrid, Patches.time, discTimes] at hlo hhi
      have hne : q.1 ⬝ᵥ q.1 ≠ 0 := fun h ↦ by
        rw [dot_two] at h
        fin_cases j <;> simp at hlo hhi <;> linarith
      refine ⟨(w 1 / (2 * (q.1 ⬝ᵥ q.1))) • q.1, fun r' hr' ↦ ?_⟩
      obtain rfl : r' = 1 := le_antisymm (Fin.le_last r') hr'
      rw [deriv_disc]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, dotProduct_smul, smul_eq_mul]
      field_simp

/-- The discs carry no labels. -/
theorem continuousOn_discTag (i : Fin 1) :
    ContinuousOn (fun _ : (Fin 2 → ℝ) × Discs ↦ ((0, 0) : ℝ × ℝ)) (discPatches.dom i) :=
  continuousOn_const

variable {a b : SimplexCategory}

/-- The discs over a simplex, with labels zero. -/
def discFamily (g : C(Canon.TopologicalSimplex a.len, Discs)) :
    StructuredFamily (fieldStructure labelType) 1
      (fun i ↦ (CobordismLow.Local.unitIndex i).len) a :=
  isPlaced_discPatches.labelled (tag := fun _ _ ↦ (0, 0)) continuousOn_discTag g

/-- The discs are natural in the simplex. -/
theorem discFamily_comp_map (g : C(Canon.TopologicalSimplex a.len, Discs)) (f : b ⟶ a) :
    discFamily (g.comp (Canon.TopologicalSimplex.map f)) =
      (discFamily g).reindex some (fun _ ↦ OrderHom.id) f :=
  isPlaced_discPatches.labelled_comp_map continuousOn_discTag g f

/-- The coordinates of a turned vector of the plane. -/
theorem mulVec_two (R : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ) (i : Fin 2) :
    (R *ᵥ u) i = R i 0 * u 0 + R i 1 * u 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- An orthogonal matrix keeps lengths. -/
theorem sq_mulVec_eq (R : orthogonalGroup (Fin 2) ℝ) (u : Fin 2 → ℝ) :
    (R.1 *ᵥ u) 0 ^ 2 + (R.1 *ᵥ u) 1 ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have h := dot_mulVec_mulVec R u u
  simp only [dot_two, ← sq] at h
  exact h

/-- The derivative of shrinking commutes with orthogonal maps. -/
theorem fderiv_shrink_mulVec (R : orthogonalGroup (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    fderiv ℝ shrink (R.1 *ᵥ u) (R.1 *ᵥ v) = R.1 *ᵥ fderiv ℝ shrink u v := by
  simp only [fderiv_shrink_apply, dot_mulVec_mulVec, mulVec_add, mulVec_smul]

/-- The first disc is the second one turned by `R`: positions and first times are composed with
`R` and frames are moved back by it. -/
structure IsTurn (R : orthogonalGroup (Fin 2) ℝ) (x y : Discs) : Prop where
  position : ∀ u, discPosition (u, x.1) = discPosition (R.1 *ᵥ u, y.1)
  time : ∀ u : Fin 2 → ℝ, u ⬝ᵥ x.1.1.2 = (R.1 *ᵥ u) ⬝ᵥ y.1.1.2
  frame : ∀ j, R.1 *ᵥ x.1.2 j = y.1.2 j

/-- Turned discs have the same points. -/
theorem IsTurn.param_eq {R : orthogonalGroup (Fin 2) ℝ} {x y : Discs} (h : IsTurn R x y)
    (u : Fin 2 → ℝ) :
    discPatches.param (0 : Fin 1) (u, x) = discPatches.param (0 : Fin 1) (R.1 *ᵥ u, y) :=
  Prod.ext (by simp only [shrink_mulVec]; exact h.position _) (funext (Fin.forall_fin_two.2
    ⟨by simpa [discTimes, shrink_mulVec] using h.time _,
      by simp only [discTimes, dot_mulVec_mulVec]; rfl⟩))

/-- **Turning the frame of a disc is turning the disc**: families of discs related by turns give
the same family of bordisms. -/
theorem discFamily_turn {g g' : C(Canon.TopologicalSimplex a.len, Discs)}
    (R : Canon.TopologicalSimplex a.len → orthogonalGroup (Fin 2) ℝ)
    (h : ∀ s, IsTurn (R s) (g s) (g' s)) : discFamily g = discFamily g' := by
  refine isPlaced_discPatches.eq_labelled _ g' rfl (fun β ↦ Set.ext fun p ↦ ?_)
    fun i u p hu he ↦ ?_
  · show (p ∈ discPatches.piece g fun i ↦ discPatches.label i = β) ↔ _
    refine (discPatches.mem_piece_iff g _ p).trans (Iff.trans ?_
      (discPatches.mem_piece_iff g' _ p).symm)
    constructor
    · rintro ⟨i, u, hi, hu, he⟩
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      refine ⟨(0 : Fin 1), (R p.2).1 *ᵥ u, hi, ?_, ?_⟩
      · show ((R p.2).1 *ᵥ u) ⬝ᵥ ((R p.2).1 *ᵥ u) < (3 : ℝ)
        rw [dot_mulVec_mulVec]
        exact hu
      · rw [← he, Patches.point, Patches.point, (h p.2).param_eq]
    · rintro ⟨i, u, hi, hu, he⟩
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      have hR : (R p.2).1 *ᵥ ((R p.2).1ᵀ *ᵥ u) = u := by
        rw [mulVec_mulVec, (mem_orthogonalGroup_iff (Fin 2) ℝ).1 (R p.2).2, one_mulVec]
      refine ⟨(0 : Fin 1), (R p.2).1ᵀ *ᵥ u, hi, ?_, ?_⟩
      · show ((R p.2).1ᵀ *ᵥ u) ⬝ᵥ ((R p.2).1ᵀ *ᵥ u) < (3 : ℝ)
        rw [← dot_mulVec_mulVec (R p.2), hR]
        exact hu
      · rw [← he, Patches.point, Patches.point, (h p.2).param_eq, hR]
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hR : (R p.1.2).1 *ᵥ ((R p.1.2).1ᵀ *ᵥ u) = u := by
      rw [mulVec_mulVec, (mem_orthogonalGroup_iff (Fin 2) ℝ).1 (R p.1.2).2, one_mulVec]
    set u₀ := (R p.1.2).1ᵀ *ᵥ u
    have hu₀ : (u₀, g p.1.2) ∈ discPatches.dom (0 : Fin 1) := by
      show u₀ ⬝ᵥ u₀ < (3 : ℝ)
      rw [← dot_mulVec_mulVec (R p.1.2), hR]
      exact hu
    have he₀ : discPatches.point (0 : Fin 1) (u₀, g p.1.2) = p.1.1 := by
      rw [Patches.point, (h p.1.2).param_eq, hR]
      exact he
    refine (isPlaced_discPatches.value_labelled continuousOn_discTag g p hu₀ he₀).trans ?_
    refine Prod.ext (funext fun j ↦ congrArg (inclLinear 2 4) ?_) rfl
    show discPatches.deriv (0 : Fin 1) (u₀, g p.1.2) (collarFrame u₀ ((g p.1.2).1.2 j)) =
      discPatches.deriv (0 : Fin 1) (u, g' p.1.2) (collarFrame u ((g' p.1.2).1.2 j))
    rw [deriv_disc, deriv_disc, ← hR, ← (h p.1.2).frame, collarFrame_mulVec, fderiv_shrink_mulVec,
      dot_mulVec_mulVec]
    exact Prod.ext ((h p.1.2).position _) (by simp [(h p.1.2).time])

/-- The family of bordisms under discs does not see their frames: in particular the circles on
the boundary are those of the positions and first times. -/
theorem family_discFamily_congr {g g' : C(Canon.TopologicalSimplex a.len, Discs)}
    (h : ∀ s, (g s).1.1 = (g' s).1.1) : (discFamily g).family = (discFamily g').family := by
  refine BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
  show (p ∈ discPatches.piece g fun i ↦ discPatches.label i = β) ↔
    p ∈ discPatches.piece g' fun i ↦ discPatches.label i = β
  rw [discPatches.mem_piece_iff, discPatches.mem_piece_iff]
  simp [Patches.point, discPosition, discTimes, h p.2]

/-- The discs as simplices of framed bordisms over a square. -/
def discMap : TopCat.toSSet.obj (TopCat.of Discs) ⟶
    (fieldBord (frameType 2 2)).obj
      (CobordismLow.Local.Index.mk 1 CobordismLow.Local.unitIndex) where
  app L := ↾fun σ ↦ (forgetLabels.app (CobordismLow.Local.Index.mk 1
      CobordismLow.Local.unitIndex)).app L
    (discFamily (a := L.unop) ((TopCat.toSSetObjEquiv (TopCat.of Discs) L) σ))
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun σ ↦ by
    let g := (TopCat.toSSetObjEquiv (TopCat.of Discs) L) σ
    refine (congrArg ((forgetLabels.app (CobordismLow.Local.Index.mk 1
        CobordismLow.Local.unitIndex)).app L')
      (discFamily_comp_map (a := L.unop) (b := L'.unop) g f.unop)).trans ?_
    exact NatTrans.naturality_apply (forgetLabels.app (CobordismLow.Local.Index.mk 1
        CobordismLow.Local.unitIndex)) f
      (show ((fieldBord labelType).obj (CobordismLow.Local.Index.mk 1
          CobordismLow.Local.unitIndex)).obj L from
        discFamily (a := L.unop) g)

section Spin

/-- The weight of the turned position during the deformation. -/
def turnedWeight (t : unitInterval) : ℝ := max (1 - 2 * (t : ℝ)) 0

/-- The weight of the standard position during the deformation. -/
def standardWeight (t : unitInterval) : ℝ := max (2 * (t : ℝ) - 1) 0

/-- The weight of the two spare coordinates during the deformation. -/
def spareWeight (t : unitInterval) : ℝ := 1 - abs (2 * (t : ℝ) - 1)

/-- The positions on the way from the turned to the standard one. -/
def spinPosition (R : orthogonalGroup (Fin 2) ℝ) (t : unitInterval) (j : Fin 2) : Fin 4 → ℝ :=
  ![turnedWeight t * R.1 0 j + standardWeight t * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 j,
    turnedWeight t * R.1 1 j + standardWeight t * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 j,
    spareWeight t * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 j,
    spareWeight t * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 j]

/-- The first times on the way from the turned to the standard one. -/
def spinTime (R : orthogonalGroup (Fin 2) ℝ) (t : unitInterval) (j : Fin 2) : ℝ :=
  (1 - (t : ℝ)) * R.1 0 j + (t : ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 j

/-- The entries of an orthogonal matrix of the plane: each row is a unit vector. -/
theorem sq_row_eq_one (R : orthogonalGroup (Fin 2) ℝ) (i : Fin 2) :
    R.1 i 0 ^ 2 + R.1 i 1 ^ 2 = 1 := by
  have h := congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 2) ℝ).1 R.2) i) i
  simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h

/-- The weights of the deformation lie between zero and one, and one of the outer ones is one
when the spare one is zero. -/
theorem weights (t : unitInterval) : turnedWeight t ∈ Icc (0 : ℝ) 1 ∧
    standardWeight t ∈ Icc (0 : ℝ) 1 ∧ spareWeight t ∈ Icc (0 : ℝ) 1 ∧
    (spareWeight t = 0 → (turnedWeight t = 1 ∧ standardWeight t = 0) ∨
      (turnedWeight t = 0 ∧ standardWeight t = 1)) := by
  obtain ⟨h₀, h₁⟩ := t.2
  refine ⟨⟨le_max_right _ _, max_le (by linarith) zero_le_one⟩,
    ⟨le_max_right _ _, max_le (by linarith) zero_le_one⟩,
    ⟨?_, ?_⟩, fun h ↦ ?_⟩
  · have : abs (2 * (t : ℝ) - 1) ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    simp only [spareWeight]; linarith
  · simp only [spareWeight]; linarith [abs_nonneg (2 * (t : ℝ) - 1)]
  · simp only [spareWeight, sub_eq_zero] at h
    rcases (abs_eq zero_le_one).1 h.symm with h' | h'
    · right; norm_num [turnedWeight, standardWeight, show (t : ℝ) = 1 by linarith]
    · left; simp [turnedWeight, standardWeight, show (t : ℝ) = 0 by linarith]

/-- **The deformation is through discs.** -/
theorem isDisc_spin (R : orthogonalGroup (Fin 2) ℝ) (t : unitInterval) :
    IsDisc ((spinPosition R t, spinTime R t), fun j ↦ Pi.single j 1) := by
  obtain ⟨hα, hγ, hβ, h0⟩ := weights t
  refine ⟨⟨Fintype.linearIndependent_iff.2 fun c hc ↦ ?_, fun j r ↦ ?_, ?_⟩, ?_⟩
  · have h := fun r ↦ congrFun hc r
    simp [Fin.sum_univ_two, spinPosition] at h
    have hA := h 0
    have hB := h 1
    have hC := h 2
    have hD := h 3
    simp at hA hB hC hD
    by_cases hβ0 : spareWeight t = 0
    · rcases h0 hβ0 with ⟨ha, hg⟩ | ⟨ha, hg⟩
      · simp [ha, hg] at hA hB
        have h00 := sq_row_eq_one R 0
        have hzero : R.1 *ᵥ c = 0 := funext (Fin.forall_fin_two.2
          ⟨by simp [mulVec_two]; linarith, by simp [mulVec_two]; linarith⟩)
        have := sq_mulVec_eq R c
        simp [hzero] at this
        exact Fin.forall_fin_two.2 ⟨by nlinarith, by nlinarith⟩
      · simp [ha, hg] at hA hB
        exact Fin.forall_fin_two.2 ⟨hA, hB⟩
    · exact Fin.forall_fin_two.2 ⟨by simpa [hβ0] using hC, by simpa [hβ0] using hD⟩
  · have hR : ∀ i, |R.1 i j| ≤ 1 := fun i ↦ abs_le_one_iff_mul_self_le_one.2 (by
      have := sq_row_eq_one R i
      fin_cases j <;> simp <;> nlinarith [sq_nonneg (R.1 i 0), sq_nonneg (R.1 i 1)])
    have hid : ∀ i, |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := fun i ↦ by
      fin_cases i <;> fin_cases j <;> simp
    have hb : ∀ c x : ℝ, c ∈ Icc (0 : ℝ) 1 → |x| ≤ 1 → |c * x| ≤ 1 := fun c x hc hx ↦ by
      rw [abs_mul, abs_of_nonneg hc.1]; exact mul_le_one₀ hc.2 (abs_nonneg _) hx
    fin_cases r <;> simp only [spinPosition] <;> simp
    · linarith [abs_add_le (turnedWeight t * R.1 0 j) (standardWeight t *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 j), hb _ _ hα (hR 0), hb _ _ hγ (hid 0)]
    · linarith [abs_add_le (turnedWeight t * R.1 1 j) (standardWeight t *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 j), hb _ _ hα (hR 1), hb _ _ hγ (hid 1)]
    · rw [← abs_mul]; linarith [hb _ _ hβ (hid 0)]
    · rw [← abs_mul]; linarith [hb _ _ hβ (hid 1)]
  · have h := sq_row_eq_one R 0
    simp [spinTime]
    nlinarith [t.2.1, t.2.2, sq_nonneg (R.1 0 1), sq_nonneg (R.1 0 0 - 1),
      mul_nonneg t.2.1 (sub_nonneg.2 t.2.2)]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp

/-- The positions of the deformation vary continuously. -/
theorem continuous_spinPosition :
    Continuous fun x : orthogonalGroup (Fin 2) ℝ × unitInterval ↦ spinPosition x.1 x.2 := by
  have ht : Continuous fun x : orthogonalGroup (Fin 2) ℝ × unitInterval ↦ (x.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hR : ∀ i j, Continuous fun x : orthogonalGroup (Fin 2) ℝ × unitInterval ↦ x.1.1 i j :=
    fun i j ↦ (continuous_subtype_val.comp continuous_fst).matrix_elem i j
  refine continuous_pi fun j ↦ continuous_pi (Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2
    ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩)
  all_goals simp only [spinPosition, turnedWeight, standardWeight, spareWeight]
  · exact ((((continuous_const.sub (continuous_const.mul ht)).max continuous_const).mul
      (hR 0 j)).add (((continuous_const.mul ht).sub continuous_const).max continuous_const |>.mul
        continuous_const))
  · exact ((((continuous_const.sub (continuous_const.mul ht)).max continuous_const).mul
      (hR 1 j)).add (((continuous_const.mul ht).sub continuous_const).max continuous_const |>.mul
        continuous_const))
  · exact (continuous_const.sub ((continuous_const.mul ht).sub continuous_const).abs).mul
      continuous_const
  · exact (continuous_const.sub ((continuous_const.mul ht).sub continuous_const).abs).mul
      continuous_const

/-- The first times of the deformation vary continuously. -/
theorem continuous_spinTime :
    Continuous fun x : orthogonalGroup (Fin 2) ℝ × unitInterval ↦ spinTime x.1 x.2 :=
  continuous_pi fun j ↦
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      ((continuous_subtype_val.comp continuous_fst).matrix_elem 0 j)).add
        ((continuous_subtype_val.comp continuous_snd).mul continuous_const)

/-- **The deformation of the turned discs to the standard disc**, through discs with the standard
frame. -/
def spin : C(orthogonalGroup (Fin 2) ℝ × unitInterval, Discs) where
  toFun x := ⟨((spinPosition x.1 x.2, spinTime x.1 x.2), fun j ↦ Pi.single j 1),
    isDisc_spin x.1 x.2⟩
  continuous_toFun :=
    ((continuous_spinPosition.prodMk continuous_spinTime).prodMk continuous_const).subtype_mk _

/-- The standard disc. -/
def standardDisc : Discs := spin (1, 1)

/-- The deformation ends at the standard disc. -/
theorem spin_one (R : orthogonalGroup (Fin 2) ℝ) : spin (R, 1) = standardDisc := by
  refine Subtype.ext (Prod.ext (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)) rfl)
  · show spinPosition R 1 j = spinPosition 1 1 j
    norm_num [spinPosition, turnedWeight, standardWeight, spareWeight]
  · show spinTime R 1 j = spinTime 1 1 j
    simp [spinTime]

/-- The standard disc with turned frame: the columns of `R`. -/
def turnedFrameDisc : C(orthogonalGroup (Fin 2) ℝ, Discs) where
  toFun R := ⟨(standardDisc.1.1, R.1ᵀ), standardDisc.2.1,
    fun i j ↦ congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin 2) ℝ).1 R.2) i) j⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_const.prodMk continuous_subtype_val.matrix_transpose) _

/-- The deformation starts at the standard disc turned by `R`, whose turn is the standard disc with
frame `R`. -/
theorem isTurn_spin_zero (R : orthogonalGroup (Fin 2) ℝ) :
    IsTurn R (spin (R, 0)) (turnedFrameDisc R) where
  position u := funext fun r ↦ by
    fin_cases r <;>
      norm_num [discPosition, spin, standardDisc, turnedFrameDisc, spinPosition, turnedWeight,
        standardWeight, spareWeight, mulVec_two] <;> ring
  time u := by
    norm_num [spin, standardDisc, turnedFrameDisc, spinTime, mulVec_two, dot_two]
    ring
  frame j := funext fun i ↦ by
    fin_cases j <;> simp [spin, turnedFrameDisc, mulVec, dotProduct] <;> rfl

/-- **The start of the deformation is the standard disc with turned frames**, as framed
bordisms, over every simplex of rotations. -/
theorem discFamily_spin_zero (R : C(Canon.TopologicalSimplex a.len, orthogonalGroup (Fin 2) ℝ)) :
    discFamily (spin.comp (R.prodMk (.const _ 0))) = discFamily (turnedFrameDisc.comp R) :=
  discFamily_turn (fun s ↦ R s) fun s ↦ isTurn_spin_zero (R s)

end Spin

end FusionFieldTheory.RotationSphere
