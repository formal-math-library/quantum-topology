import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairBoxes
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Model
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.ExchangeEdge
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.ExchangeSides
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.LabelledPatch
import Canon.Lemmas.CobordismLow.Sites.BirthPath

/-!
# From a box of a pair to the box of the saddle passing a cusp

The box around one critical point of the model of a cancelling pair, with constant frame and label,
is joined to the saddle side of the saddle passing a cusp by three edges of labelled bordisms: the
profile and the box move to the parabola and its box, the points and the label move to those of
the quadratic member, and the cubic term grows.  Along them the only critical point keeps the data
asked.

## Main definitions

* `CobordismLow.Sites.BirthPath.exchangeFrame`: the frame in the coordinates of the saddle.
* `CobordismLow.Sites.BirthPath.sideMember`: the saddle side over the point.

## Main results

* `CobordismLow.Sites.BirthPath.mk_eq_mk_sideMember`: the box is in the component of the side.
-/

open CategoryTheory Simplicial Opposite Set Filter Topology Function Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (fieldBord value)
open scoped ContDiff unitInterval

noncomputable section

namespace CobordismLow.Sites.BirthPath

/-- The share of the edge done at a point of the one-simplex. -/
def share : C(Canon.TopologicalSimplex 1, I) :=
  ⟨fun x ↦ ⟨x.1 1, x.2.1 1,
    x.2.2 ▸ Finset.single_le_sum (fun i _ ↦ x.2.1 i) (Finset.mem_univ (1 : Fin 2))⟩,
    Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _⟩

/-- The share at the faces of the one-simplex. -/
theorem share_map_δ (i : Fin 2) (x : Canon.TopologicalSimplex 0) :
    share (Canon.TopologicalSimplex.map (SimplexCategory.δ i) x) = if i = 0 then 1 else 0 := by
  have hx : x = stdSimplex.vertex (S := ℝ) (0 : Fin 1) := Subtype.ext (funext fun j ↦ by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    simpa using x.2.2)
  have h : Canon.TopologicalSimplex.map (SimplexCategory.δ i) x =
      stdSimplex.vertex (S := ℝ) (i.succAbove 0) := by
    rw [hx]
    exact stdSimplex.map_vertex _ _
  rw [h]
  fin_cases i <;> exact Subtype.ext (by norm_num [share])

variable {η : ℝ} (hη : η = 1 ∨ η = -1)

/-- The moving box, over a space with a share. -/
def grid (η : ℝ) : MovingGrid I fun _ : Fin 2 ↦ 1 where
  lo r j := ⟨fun a ↦ lo η a r j, (continuous_lo η r j).comp continuous_subtype_val⟩
  hi r j := ⟨fun a ↦ hi η a r j, (continuous_hi η r j).comp continuous_subtype_val⟩
  lo_lt_hi r j a := lo_lt_hi η a.2 r j
  monotone_lo r a := Fin.monotone_iff_le_succ.2 fun i ↦ by
    fin_cases i; exact (lo_le_lo η a.2 r).1
  monotone_hi r a := Fin.monotone_iff_le_succ.2 fun i ↦ by
    fin_cases i; exact (lo_le_lo η a.2 r).2

/-- The moving profile. -/
def movingProfile (η : ℝ) (z : ℝ × I) : ℝ := profile η (moving z.2) z.1

/-- The moving profile is smooth along fibres. -/
theorem smooth_movingProfile (η : ℝ) : IsSmoothAlongFibres (movingProfile η) univ :=
  IsSmoothAlongFibres.of_contDiff_param (g := fun q : ℝ × ℝ ↦ profile η q.2 q.1)
    (contDiff_profile η) (φ := fun a : I ↦ moving a)
    (by unfold moving; fun_prop) univ

/-- The times over the moving box. -/
theorem mem_span_grid {a : I} {t : Fin 2 → ℝ} :
    t ∈ (grid η).span a ↔
      t 0 ∈ Ioo (lo η a 0 0) (hi η a 0 1) ∧ t 1 ∈ Ioo (lo η a 1 0) (hi η a 1 1) :=
  Fin.forall_fin_two

include hη in
/-- The moving box with constant frames is a fold model. -/
theorem isFoldModel_grid {M : Fin 2 → Fin 2 → ℝ} (hM : LinearIndependent ℝ M) :
    IsFoldModel (grid η) (movingProfile η) η (fun _ ↦ M) (some (0 : Fin 1)) where
  ne_zero := by rcases hη with rfl | rfl <;> norm_num
  smooth := smooth_movingProfile η
  continuousOn_frame := continuousOn_const
  frame_indep _ _ := hM
  first _ a X j h hX := notMem_values hη a.2 j hX (mem_span_grid.1 h).2
  last _ a X j h hd := by
    rw [show movingProfile η (X, a) = value η (moving a) from ?_]
    · exact value_notMem η a.2 j
    · have : X = centre η (moving a) := eq_centre_of_deriv_eq_zero hη (shares_mem a.2).2
        (dist_centre_of_mem hη a.2 (mem_span_grid.1 h).1).2 hd
      simp [movingProfile, profile, this]

/-- The frame of the fold in the coordinates of the saddle passing a cusp, the fold coordinate
turned by a sign. -/
def exchangeFrame (η e : ℝ) (M : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun j ↦ ![M j 0, e * M j 1 - η * M j 0 / 2]

/-- The frame is independent. -/
theorem linearIndependent_exchangeFrame {e : ℝ} (he : e ≠ 0) {M : Fin 2 → Fin 2 → ℝ}
    (hM : LinearIndependent ℝ M) : LinearIndependent ℝ (exchangeFrame η e M) := by
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro c hc
  have h₀ : c 0 * M 0 0 + c 1 * M 1 0 = 0 := by
    simpa [exchangeFrame, Fin.sum_univ_two] using congrFun hc 0
  have h₁ : c 0 * (e * M 0 1 - η * M 0 0 / 2) + c 1 * (e * M 1 1 - η * M 1 0 / 2) = 0 := by
    simpa [exchangeFrame, Fin.sum_univ_two] using congrFun hc 1
  refine hM c (funext (Fin.forall_fin_two.2 ⟨by simpa [Fin.sum_univ_two] using h₀, ?_⟩))
  have h₂ : e * (c 0 * M 0 1 + c 1 * M 1 1) = 0 := by linear_combination h₁ + η / 2 * h₀
  simpa [Fin.sum_univ_two, he] using h₂

/-- The label of the saddle passing a cusp in that frame. -/
def exchangeLabel (η e : ℝ) (M : Fin 2 → Fin 2 → ℝ) : ℝ × ℝ :=
  (M 0 0 - 3 * (e * M 0 1 - η * M 0 0 / 2), M 1 0 - 3 * (e * M 1 1 - η * M 1 0 / 2))

/-- Two vertices of a class joined by an edge in it are in one component. -/
theorem mk_eq_mk_of_edge {Q : CriticalData → Prop} {d : Local.Index 2}
    {z : ((fieldBord labelType).obj d) _⦋1⦌} {x y : ((fieldBord labelType).obj d) _⦋0⦌}
    (hz : (criticalSub Q).Mem z)
    (h₁ : ((fieldBord labelType).obj d).map (SimplexCategory.δ (1 : Fin 2)).op z = x)
    (h₀ : ((fieldBord labelType).obj d).map (SimplexCategory.δ (0 : Fin 2)).op z = y) :
    ∃ (hx : (criticalSub Q).Mem x) (hy : (criticalSub Q).Mem y),
      SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj d) ⟨x, hx⟩ =
        SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj d) ⟨y, hy⟩ :=
  ⟨h₁ ▸ (criticalSub Q).mem_map _ hz, h₀ ▸ (criticalSub Q).mem_map _ hz,
    SSet.π₀.sound ⟨⟨z, hz⟩, Subtype.ext h₁, Subtype.ext h₀⟩⟩

/-- The shares of the ends of the edge. -/
theorem share_comp_map_zero :
    (share.comp (Canon.TopologicalSimplex.map (SimplexCategory.δ (1 : Fin 2)))) =
      ContinuousMap.const _ 0 :=
  ContinuousMap.ext fun x ↦ by simpa using share_map_δ 1 x

/-- The share at the last end. -/
theorem share_comp_map_one :
    (share.comp (Canon.TopologicalSimplex.map (SimplexCategory.δ (0 : Fin 2)))) =
      ContinuousMap.const _ 1 :=
  ContinuousMap.ext fun x ↦ by simpa using share_map_δ 0 x

/-- The member of the moving box at a share. -/
def boxMember {M : Fin 2 → Fin 2 → ℝ} (hM : LinearIndependent ℝ M) (lab : ℝ × ℝ) (a : I) :
    ((fieldBord labelType).obj (Local.Index.mk 1 Local.unitIndex)) _⦋0⦌ :=
  (isFoldModel_grid hη hM).labelled (continuousOn_const (c := lab))
    (ContinuousMap.const (Canon.TopologicalSimplex 0) a)

variable {Q : CriticalData → Prop} {M : Fin 2 → Fin 2 → ℝ}

include hη in
/-- **Moving the profile.** The members of the moving box at its two ends are in one component of
a class which has the data of the fold all along. -/
theorem mk_boxMember (hQ : IsKernelDetermined Q) (hM : LinearIndependent ℝ M) (lab : ℝ × ℝ)
    (hdata : ∀ c ∈ Icc (0 : ℝ) 1, ∀ κ J,
      IsFoldData η (-η * (3 * (1 - c) + c / 2)) κ M lab J → Q J) :
    ∃ hx hy, SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 Local.unitIndex))
        ⟨boxMember hη hM lab 0, hx⟩ =
      SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 Local.unitIndex))
        ⟨boxMember hη hM lab 1, hy⟩ := by
  have h := isFoldModel_grid hη hM
  refine mk_eq_mk_of_edge (d := Local.Index.mk 1 Local.unitIndex)
    (z := (h.labelled (continuousOn_const (c := lab)) share :
      ((fieldBord labelType).obj (Local.Index.mk 1 Local.unitIndex)) _⦋1⦌))
    (h.hasCriticalPointsIn _ share hQ (fun _ _ ↦ frameDet_ne_zero hM)
      fun _ t X hX hd J hJ ↦ ?_) ?_ ?_
  · have e : X = centre η (moving (share t)) := eq_centre_of_deriv_eq_zero hη
      (shares_mem (share t).2).2 (dist_centre_of_mem hη (share t).2 (mem_span_grid.1 hX).1).2 hd
    refine hdata _ (shares_mem (share t).2).2
      (iteratedDeriv 3 (fun x ↦ movingProfile η (x, share t)) X) J ?_
    rw [← iteratedDeriv_two_centre η (moving (share t)), ← e]
    exact hJ
  · exact (h.isPlaced.labelled_comp_map _ share _).symm.trans 
      (congrArg (fun g ↦ h.labelled (continuousOn_const (c := lab)) g) share_comp_map_zero)
  · exact (h.isPlaced.labelled_comp_map _ share _).symm.trans 
      (congrArg (fun g ↦ h.labelled (continuousOn_const (c := lab)) g) share_comp_map_one)

/-- The height of a point of the fold at the end, in the coordinates of the saddle. -/
def sidePosition (η e : ℝ) (q : (Fin 2 → ℝ) × I) : Fin 1 → ℝ :=
  fun _ ↦ e * q.1 1 - η * q.1 0 / 2

/-- The derivative of that height. -/
theorem hasFDerivAt_sidePosition (η e : ℝ) (u : Fin 2 → ℝ) (a : I) :
    HasFDerivAt (fun v ↦ sidePosition η e (v, a)) (ContinuousLinearMap.pi fun _ : Fin 1 ↦
      e • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 -
        (η / 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) u := by
  refine hasFDerivAt_pi.2 fun _ ↦ ?_
  refine (((hasFDerivAt_apply (1 : Fin 2) u).const_mul e).sub
    ((hasFDerivAt_apply (0 : Fin 2) u).const_mul (η / 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ ?_)
  simp [sidePosition]
  ring

include hη in
/-- The moving box is bounded. -/
theorem norm_le_of_mem_span {q : (Fin 2 → ℝ) × I}
    (hq : foldTimes η (movingProfile η) q ∈ (grid η).span q.2) : ‖q.1‖ ≤ 6 := by
  obtain ⟨h₀, h₁⟩ := mem_span_grid.1 hq
  have hd := (dist_centre_of_mem hη q.2.2 h₀).1
  have hY := sq_le_of_mem hη q.2.2 h₀ h₁ (Y := q.1 1) rfl
  obtain ⟨hc₀, hc₁⟩ := (shares_mem q.2.2).2
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · have h : |centre η (moving q.2)| ≤ 1 := by
      rw [abs_le]
      rcases hη with rfl | rfl <;> simp only [centre] <;> constructor <;> linarith
    have e : foldTimes η (movingProfile η) q 0 = q.1 0 := rfl
    rw [e] at hd
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (q.1 0) (centre η (moving q.2))]
  · exact (Real.norm_eq_abs _).trans_le (abs_le_of_sq_le_sq (by linarith) (by norm_num))

/-- The saddle side over the point, with cubic term `r`. -/
def sideMember {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v) (r : I) :
    ((fieldBord labelType).obj (Local.Index.mk 1 Local.unitIndex)) _⦋0⦌ :=
  (Exchange.isAdmissible_saddleSide (r := ContinuousMap.const (Canon.TopologicalSimplex 0) (r : ℝ))
    (s := ContinuousMap.const _ η) (M := ContinuousMap.const _ v) (fun _ ↦ hv) (fun _ ↦ r.2.1)
    (fun _ ↦ r.2.2) fun _ ↦ hη).labelled (fun _ ↦ (0 : Fin 1)) (ContinuousMap.id _)

include hη in
/-- For the quadratic saddle all points over the box are on the side of the saddle. -/
theorem mem_saddleSide_of_zero {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex 0}
    (hq : Exchange.times (ContinuousMap.const _ (0 : ℝ)) (ContinuousMap.const _ η) q ∈
      (Exchange.leftGrid (Canon.TopologicalSimplex 0)).span q.2) :
    q ∈ Exchange.saddleSide (ContinuousMap.const _ η) := by
  obtain ⟨⟨-, hx⟩, ht⟩ := Exchange.mem_span_leftGrid.1 hq
  have hx' : q.1 0 < 1 / 6 := hx
  have ht' : |Exchange.time 0 η (q.1 0) (q.1 1)| < 1 / 400 := ht
  show -1 / 2 < η * q.1 1
  by_contra hc
  rw [Exchange.abs_time_eq hη, abs_lt, Exchange.time] at ht'
  nlinarith [ht'.2]

variable {e : ℝ} (he : e = 1 ∨ e = -1)

/-- The box at the end of the moving profile, its points moving to the coordinates of the
saddle. -/
abbrev turnedPatches (η e : ℝ) (M : Fin 2 → Fin 2 → ℝ) :=
  (foldPatches (grid η) (movingProfile η) η (fun _ ↦ M) (some (0 : Fin 1))).blend
    (fun _ ↦ sidePosition η e) (ContinuousMap.const I 1) fun _ _ ↦ M

/-- The label moving to that of the saddle. -/
abbrev turnedTag (η e : ℝ) (M : Fin 2 → Fin 2 → ℝ) (lab : ℝ × ℝ) (q : (Fin 2 → ℝ) × I × I) :
    ℝ × ℝ :=
  (1 - (q.2.2 : ℝ)) • lab + (q.2.2 : ℝ) • exchangeLabel η e M

/-- The times of the edge which turns the points and the label. -/
abbrev turningTimes : C(Canon.TopologicalSimplex 1, I × I) :=
  (ContinuousMap.const _ 1).prodMk share

include hη he in
/-- The moving points are placed. -/
theorem isPlaced_turnedPatches (hM : LinearIndependent ℝ M) :
    (turnedPatches η e M).IsPlaced ((grid η).comap ⟨Prod.fst, continuous_fst⟩) := by
  have h := isFoldModel_grid hη hM
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  let A := foldPatches (grid η) (movingProfile η) η (fun _ ↦ M) (some (0 : Fin 1))
  let y : Fin A.num → (Fin 2 → ℝ) × I → Fin 1 → ℝ := fun _ ↦ sidePosition η e
  let χ : C(I, I) := ContinuousMap.const I 1
  have hy : ∀ i, IsSmoothAlongFibres (y i) (A.dom i) := fun _ ↦
    (IsSmoothAlongFibres.of_contDiffOn_fst (g := fun u : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦
      e * u 1 - η * u 0 / 2) isOpen_univ (contDiff_pi.2 fun _ ↦
        ((contDiff_const.mul (contDiff_apply ℝ ℝ (1 : Fin 2))).sub
          ((contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Fin 2))).div_const 2))).contDiffOn
      fun _ _ ↦ trivial : _)
  refine h.isPlaced.blend (χ := χ) hy (fun {s i i' u u'} _ _ e₁ e₂ ↦ ?_) (fun {i q} hq ↦ ?_)
    (fun i ↦ ?_) (fun _ ↦ continuousOn_const) (fun _ ↦ hM)
    (fun p hp ↦ absurd (congrArg Subtype.val hp) (by simp [χ]))
  · have h₀ : u 0 = u' 0 := congrFun e₂ (0 : Fin 2)
    have h₁ : e * u 1 - η * u 0 / 2 = e * u' 1 - η * u' 0 / 2 :=
      congrFun e₁ (0 : Fin 1)
    rw [h₀] at h₁
    exact ⟨Subsingleton.elim (α := Fin 1) _ _, funext (Fin.forall_fin_two.2
      ⟨h₀, mul_left_cancel₀ he0 (by linarith)⟩)⟩
  · intro v w hvw
    have h₁ := congrFun (congrArg Prod.fst hvw) (0 : Fin 1)
    have h₂ : (A.deriv i q v).2 0 = (A.deriv i q w).2 0 :=
      congrFun (congrArg Prod.snd hvw) (0 : Fin 2)
    have hd : HasFDerivAt (fun u ↦ A.param i (u, q.2))
        ((fderiv ℝ (Patches.markPoint 0) q.1).prod _) q.1 :=
      (((Patches.contDiff_markPoint 0).differentiable (by simp)) q.1).hasFDerivAt.prodMk
        (hasFDerivAt_foldTimes h.smooth q.1 q.2)
    rw [show A.deriv i q = _ from hd.fderiv] at h₂
    have h₀ : v 0 = w 0 := by simpa using h₂
    rw [show fibreDeriv (y i) q = _ from (hasFDerivAt_sidePosition η e q.1 q.2).fderiv] at h₁
    exact funext (Fin.forall_fin_two.2 ⟨h₀, by simpa [h₀, he0] using h₁⟩)
  · refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := 9)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    have hn := norm_le_of_mem_span hη hq
    have hX := abs_le.1 ((norm_le_pi_norm q.1 0).trans hn)
    have hY := abs_le.1 ((norm_le_pi_norm q.1 1).trans hn)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro _
    show abs (e * q.1 1 - η * q.1 0 / 2) ≤ 9
    rw [abs_le]
    rcases hη with rfl | rfl <;> rcases he with rfl | rfl <;> constructor <;> linarith

/-- The moving label is continuous. -/
theorem continuousOn_turnedTag (η e : ℝ) (M : Fin 2 → Fin 2 → ℝ) (lab : ℝ × ℝ)
    (U : Set ((Fin 2 → ℝ) × I × I)) : ContinuousOn (turnedTag η e M lab) U :=
  (show Continuous (turnedTag η e M lab) by fun_prop).continuousOn

include hη he in
/-- Along the edge which turns the points and the label the critical data are those of the
fold. -/
theorem hasCriticalPointsIn_turningEdge (hQ : IsKernelDetermined Q) (hM : LinearIndependent ℝ M)
    (lab : ℝ × ℝ)
    (hdata : ∀ w ∈ Icc (0 : ℝ) 1, ∀ κ J, IsFoldData η (-η / 2) κ M
      ((1 - w) • lab + w • exchangeLabel η e M) J → Q J) :
    (criticalSub Q).Mem (d := Local.Index.mk 1 Local.unitIndex)
      ((isPlaced_turnedPatches hη he hM).labelled (tag := fun _ ↦ turnedTag η e M lab)
        (fun _ ↦ continuousOn_turnedTag η e M lab _) turningTimes :
          ((fieldBord labelType).obj (Local.Index.mk 1 Local.unitIndex)) _⦋1⦌) := by
  have h := isFoldModel_grid hη hM
  have hη0 : η ≠ 0 := h.ne_zero
  let tag := turnedTag η e M lab
  let g := turningTimes
  have hB := isPlaced_turnedPatches hη he hM
  have ha : ∀ i, ContinuousOn tag ((turnedPatches η e M).dom i) :=
    fun _ ↦ continuousOn_turnedTag η e M lab _
  intro p C hC hcrit
  have hP := hB.isPatchOf_labelled (tag := fun _ ↦ tag) ha g (0 : Fin 1)
    fun j ↦ Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨q, hq, hqp⟩ := hP.image_eq.ge ⟨trivial, p.2⟩
  obtain ⟨u, x⟩ := q
  dsimp only at hqp
  have hp₂ : p.1.2 = x := by rw [← hqp, inclPoint_eq]
  have hv₀ := hB.value_labelled (tag := fun _ ↦ tag) ha g p (i := (0 : Fin 1)) (u := u)
    (hp₂ ▸ hq) (by rw [hp₂, ← hqp, inclPoint_eq]; rfl)
  obtain ⟨⟨hY, hμ⟩, hdata'⟩ := hP.fold_criticalData
    (μ := fun z ↦ movingProfile η (z.1, (g z.2).1)) hη0
    ((h.smooth.pullback (show Continuous fun x ↦ (g x).1 by fun_prop)).mono fun _ _ ↦ trivial)
    (fun _ _ ↦ ⟨rfl, rfl⟩) hq hqp.symm (M := M)
    (fun j ↦ by
      refine (congrFun (congrArg Prod.fst hv₀) j).trans ?_
      rw [hp₂]
      rfl)
    (frameDet_ne_zero hM) hC hcrit
  refine hdata' hQ fun J hJ ↦ hdata _ (share x).2
    (iteratedDeriv 3 (fun X ↦ movingProfile η (X, 1)) (u 0)) J ?_
  have hl : (Opens.value (hB.labelled (tag := fun _ ↦ tag) ha g) p).2 =
      (1 - (share x : ℝ)) • lab + (share x : ℝ) • exchangeLabel η e M := by
    rw [congrArg Prod.snd hv₀, hp₂]
    rfl
  rw [← hl]
  have hc : iteratedDeriv 2 (fun X ↦ movingProfile η (X, 1)) (u 0) = -η / 2 := by
    have h1 : moving ((1 : I) : ℝ) = 1 := by norm_num [moving]
    have e₁ : (fun X ↦ movingProfile η (X, 1)) = profile η 1 := funext fun X ↦ by
      show profile η (moving ((1 : I) : ℝ)) X = _
      rw [h1]
    have hc₀ : u 0 = centre η 1 := by
      have hX : deriv (profile η 1) (u 0) = 0 := e₁ ▸ hμ
      rw [(hasDerivAt_profile η 1 (u 0)).deriv] at hX
      simpa [centre, shape, hη0] using hX
    rw [e₁, hc₀, iteratedDeriv_two_centre]
    ring
  rw [← hc]
  exact hJ

include hη he in
/-- The edge starts at the member at the end of the moving box. -/
theorem turningEdge_map_one (hM : LinearIndependent ℝ M) (lab : ℝ × ℝ) :
    ((fieldBord labelType).obj (Local.Index.mk 1 Local.unitIndex)).map
        (SimplexCategory.δ (1 : Fin 2)).op
        ((isPlaced_turnedPatches hη he hM).labelled (tag := fun _ ↦ turnedTag η e M lab)
          (fun _ ↦ continuousOn_turnedTag η e M lab _) turningTimes) =
      boxMember hη hM lab 1 := by
  have h := isFoldModel_grid hη hM
  let A := foldPatches (grid η) (movingProfile η) η (fun _ ↦ M) (some (0 : Fin 1))
  let y : Fin A.num → (Fin 2 → ℝ) × I → Fin 1 → ℝ := fun _ ↦ sidePosition η e
  let χ : C(I, I) := ContinuousMap.const I 1
  let F : Fin A.num → (Fin 2 → ℝ) × I × I → Fin 2 → Fin 2 → ℝ := fun _ _ ↦ M
  let tag := turnedTag η e M lab
  let g := turningTimes
  have hB : (A.blend y χ F).IsPlaced _ := isPlaced_turnedPatches hη he hM
  have ha : ∀ i, ContinuousOn tag ((A.blend y χ F).dom i) :=
    fun _ ↦ continuousOn_turnedTag η e M lab _
  refine (hB.labelled_comp_map (tag := fun _ ↦ tag) ha g _).symm.trans ?_
  have hs : ∀ x, share (Canon.TopologicalSimplex.map
      (SimplexCategory.δ (1 : Fin 2)).op.unop x) = 0 := share_map_δ 1
  refine hB.labelled_congr_point _ _ h.isPlaced (fun _ ↦ continuousOn_const (c := lab))
    (ContinuousMap.const (Canon.TopologicalSimplex 0) (1 : I)) (Equiv.refl _) (fun _ ↦ rfl)
    (fun i u x ↦ Iff.rfl) rfl (fun i u x _ ↦ ?_) (fun _ _ _ _ ↦ rfl) fun i u x _ ↦ ?_
  · show A.point i (u, 1) = (A.blend y χ F).point i (u, 1, share _)
    rw [hs x,
      Patches.point_blend_zero]
  · show lab = tag (u, 1, share _)
    rw [hs x]
    simp [tag, turnedTag]

/-- The moving box at its end is the left box of the exchange. -/
theorem gridEnds_one (η : ℝ) (r j : Fin 2) (x : Canon.TopologicalSimplex 0) :
    lo η ((1 : I) : ℝ) r j = (Exchange.leftGrid (Canon.TopologicalSimplex 0)).lo r j x ∧
      hi η ((1 : I) : ℝ) r j = (Exchange.leftGrid (Canon.TopologicalSimplex 0)).hi r j x := by
  fin_cases r <;> fin_cases j <;>
    norm_num [lo, hi, centre, value, moving, shrinking, Exchange.leftGrid, Exchange.boxGrid]

include hη he in
/-- The times at the end of the moving box are those of the quadratic saddle. -/
theorem foldTimes_movingProfile_one (u : Fin 2 → ℝ) (x : Canon.TopologicalSimplex 0) :
    foldTimes η (movingProfile η) (u, (1 : I)) =
      Exchange.times (ContinuousMap.const _ ((0 : I) : ℝ)) (ContinuousMap.const _ η)
        (![u 0, e * u 1 - η * u 0 / 2], x) := by
  have hη2 : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have h1 : moving ((1 : I) : ℝ) = 1 := by norm_num [moving]
  refine funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)
  show movingProfile η (u 0, 1) + η * u 1 ^ 2 = _
  simp only [movingProfile, h1, profile_one, Exchange.times, Exchange.time, Set.Icc.coe_zero,
    ContinuousMap.const_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val_fin_one]
  linear_combination (e * u 0 * u 1 - η * u 0 ^ 2 / 4) * hη2 - η * u 1 ^ 2 * he2

/-- The slope of the profile at the end of the moving box. -/
theorem deriv_movingProfile_one (η X : ℝ) :
    deriv (fun Y ↦ movingProfile η (Y, (1 : I))) X = -η * X / 2 := by
  have h1 : moving ((1 : I) : ℝ) = 1 := by norm_num [moving]
  have e₁ : (fun Y ↦ movingProfile η (Y, (1 : I))) = profile η 1 := funext fun Y ↦ by
    show profile η (moving ((1 : I) : ℝ)) Y = _
    rw [h1]
  rw [e₁, (hasDerivAt_profile η 1 _).deriv]
  simp [centre, shape]
  ring

include hη in
/-- At the end of the edge the frame is carried to the frame of the saddle. -/
theorem inclLinear_deriv_turnedPatches (hM : LinearIndependent ℝ M) (j : Fin 2) (i : Fin 1)
    (u : Fin 2 → ℝ) (x : Canon.TopologicalSimplex 0) :
    inclLinear 2 _ ((turnedPatches η e M).deriv (0 : Fin 1)
        (![u 0, e * (u 1 + η * u 0 / 2)], (1 : I), (1 : I)) (M j)) =
      inclLinear 2 1 ((Exchange.patches (ContinuousMap.const _ ((0 : I) : ℝ))
        (ContinuousMap.const _ η) (ContinuousMap.const _ (exchangeFrame η e M))
        (Exchange.leftGrid (Canon.TopologicalSimplex 0))
        (fun _ : Fin 1 ↦ Exchange.saddleSide (ContinuousMap.const _ η))
        (fun _ ↦ (0 : Fin 1))).deriv i (u, x) (exchangeFrame η e M j)) := by
  have h := isFoldModel_grid hη hM
  have hη2 : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
  let A := foldPatches (grid η) (movingProfile η) η (fun _ ↦ M) (some (0 : Fin 1))
  let y : Fin A.num → (Fin 2 → ℝ) × I → Fin 1 → ℝ := fun _ ↦ sidePosition η e
  let χ : C(I, I) := ContinuousMap.const I 1
  let F : Fin A.num → (Fin 2 → ℝ) × I × I → Fin 2 → Fin 2 → ℝ := fun _ _ ↦ M
  let u₁ : Fin 2 → ℝ := ![u 0, e * (u 1 + η * u 0 / 2)]
  show inclLinear 2 _ ((A.blend y χ F).deriv (0 : Fin 1) (u₁, (1 : I), (1 : I)) (M j)) = _
  let K := A.blendBase 1 + (2 + 1)
  have hd : HasFDerivAt
      (fun z ↦ (A.blend y χ F).param (0 : Fin 1) (z, (1 : I), (1 : I)))
      (((Patches.padCoords 1 K).comp
        (fderiv ℝ (fun z ↦ sidePosition η e (z, (1 : I))) u₁)).prod
        (fderiv ℝ (fun z ↦ foldTimes η (movingProfile η) (z, (1 : I))) u₁)) u₁ := by
    refine (((Patches.padCoords 1 K).hasFDerivAt.comp u₁
      (hasFDerivAt_sidePosition η e u₁ 1).differentiableAt.hasFDerivAt).prodMk
        (hasFDerivAt_foldTimes h.smooth u₁ 1).differentiableAt.hasFDerivAt
      ).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    refine Prod.ext ?_ rfl
    simp [Patches.blendPosition, K, y]
  rw [show (A.blend y χ F).deriv (0 : Fin 1) (u₁, (1 : I), (1 : I)) = _ from hd.fderiv,
    Exchange.deriv_patches, (hasFDerivAt_sidePosition η e u₁ 1).fderiv,
    (hasFDerivAt_foldTimes h.smooth u₁ 1).fderiv]
  refine (Patches.inclLinear_padCoords ((le_max_right _ _).trans (Nat.le_add_right _ _))
    _ _).trans
    (congrArg (inclLinear 2 1) (Prod.ext (funext fun _ ↦ ?_)
      (funext (Fin.forall_fin_two.2 ⟨by simp [exchangeFrame], ?_⟩))))
  · simp [exchangeFrame]
    ring
  · have hμ := deriv_movingProfile_one η (u 0)
    simp [hμ, exchangeFrame, Exchange.slope, Exchange.slopeY, u₁]
    linear_combination (M j 0 * u 1 + e * u 0 * M j 1) * hη2

/-- The box at the end of the moving is the one left of the cut. -/
theorem mem_span_grid_one (η : ℝ) (x : Canon.TopologicalSimplex 0) (t : Fin 2 → ℝ) :
    t ∈ (grid η).span (1 : I) ↔
      t ∈ (Exchange.leftGrid (Canon.TopologicalSimplex 0)).span x :=
  forall_congr' fun r ↦ Iff.of_eq (congrArg₂ (fun a b ↦ t r ∈ Ioo a b) (gridEnds_one η r 0 x).1
    (gridEnds_one η r 1 x).2)

include hη he in
/-- A point of the quadratic saddle side is one of the turned patches at the end. -/
theorem mem_dom_turnedPatches {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex 0}
    (hq : Exchange.times (ContinuousMap.const _ ((0 : I) : ℝ)) (ContinuousMap.const _ η) q ∈
      (Exchange.leftGrid (Canon.TopologicalSimplex 0)).span q.2) :
    ((![q.1 0, e * (q.1 1 + η * q.1 0 / 2)] : Fin 2 → ℝ), (1 : I), (1 : I)) ∈
        (turnedPatches η e M).dom (0 : Fin 1) ∧
      (turnedPatches η e M).point (0 : Fin 1)
          ((![q.1 0, e * (q.1 1 + η * q.1 0 / 2)] : Fin 2 → ℝ), (1 : I), (1 : I)) =
        inclLinear 2 1 ((fun _ ↦ q.1 1),
          Exchange.times (ContinuousMap.const _ ((0 : I) : ℝ)) (ContinuousMap.const _ η) q) := by
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  let u₁ : Fin 2 → ℝ := ![q.1 0, e * (q.1 1 + η * q.1 0 / 2)]
  have hu₁ : ![u₁ 0, e * u₁ 1 - η * u₁ 0 / 2] = q.1 := by
    refine funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)
    simp [u₁]
    linear_combination (q.1 1 + η * q.1 0 / 2) * he2
  constructor
  · show foldTimes η (movingProfile η) (u₁, (1 : I)) ∈ (grid η).span 1
    rw [foldTimes_movingProfile_one hη he u₁ q.2, mem_span_grid_one η q.2, hu₁]
    exact hq
  · refine (Patches.point_blend_one (foldPatches (grid η) (movingProfile η) η (fun _ ↦ M)
      (some (0 : Fin 1))) (fun _ ↦ sidePosition η e) (ContinuousMap.const I 1) (fun _ _ ↦ M)
      (0 : Fin 1) u₁ 1).trans ?_
    show inclLinear 2 1 (fun _ : Fin 1 ↦ e * u₁ 1 - η * u₁ 0 / 2,
      foldTimes η (movingProfile η) (u₁, (1 : I))) = _
    rw [foldTimes_movingProfile_one hη he u₁ q.2]
    exact congrArg (fun z : Fin 2 → ℝ ↦ inclLinear 2 1
      ((fun _ ↦ z 1), Exchange.times (ContinuousMap.const _ ((0 : I) : ℝ))
        (ContinuousMap.const _ η) (z, q.2))) hu₁

include hη he in
/-- The edge ends at the quadratic saddle side. -/
theorem turningEdge_map_zero (hM : LinearIndependent ℝ M) (lab : ℝ × ℝ)
    (hv : LinearIndependent ℝ (exchangeFrame η e M)) :
    ((fieldBord labelType).obj (Local.Index.mk 1 Local.unitIndex)).map
        (SimplexCategory.δ (0 : Fin 2)).op
        ((isPlaced_turnedPatches hη he hM).labelled (tag := fun _ ↦ turnedTag η e M lab)
          (fun _ ↦ continuousOn_turnedTag η e M lab _) turningTimes) =
      sideMember hη hv 0 := by
  let A := foldPatches (grid η) (movingProfile η) η (fun _ ↦ M) (some (0 : Fin 1))
  let y : Fin A.num → (Fin 2 → ℝ) × I → Fin 1 → ℝ := fun _ ↦ sidePosition η e
  let χ : C(I, I) := ContinuousMap.const I 1
  let F : Fin A.num → (Fin 2 → ℝ) × I × I → Fin 2 → Fin 2 → ℝ := fun _ _ ↦ M
  let tag := turnedTag η e M lab
  let g := turningTimes
  have hB : (A.blend y χ F).IsPlaced _ := isPlaced_turnedPatches hη he hM
  have ha : ∀ i, ContinuousOn tag ((A.blend y χ F).dom i) :=
    fun _ ↦ continuousOn_turnedTag η e M lab _
  refine (hB.labelled_comp_map (tag := fun _ ↦ tag) ha g _).symm.trans ?_
  have hE := (Exchange.isAdmissible_saddleSide
    (r := ContinuousMap.const (Canon.TopologicalSimplex 0) ((0 : I) : ℝ))
    (s := ContinuousMap.const _ η) (M := ContinuousMap.const _ (exchangeFrame η e M))
    (fun _ ↦ hv) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one) fun _ ↦ hη).isPlaced
      (label := fun _ : Fin 1 ↦ (0 : Fin 1))
  let g₁ := g.comp (Canon.TopologicalSimplex.map (SimplexCategory.δ (0 : Fin 2)))
  have hg₁ : ∀ x, g₁ x = ((1 : I), (1 : I)) := fun x ↦ Prod.ext rfl (share_map_δ 0 x)
  refine hE.eq_labelled (fun _ ↦ (Exchange.continuous_tag _).continuousOn) _
    (funext fun r ↦ IntervalFamily.ext (funext fun j ↦ funext fun x ↦ ?_)
      (funext fun j ↦ funext fun x ↦ ?_)) (fun β ↦ Set.ext fun p ↦ ?_) fun i u p hu hp ↦ ?_
  · exact (gridEnds_one η r j x).1
  · exact (gridEnds_one η r j x).2
  · refine Iff.trans ((A.blend y χ F).mem_piece_iff g₁ (fun i ↦ A.label i = β) p) (Iff.trans ?_
      (Patches.mem_piece_iff _ _ _ p).symm)
    have hpt : ∀ i u, (A.blend y χ F).point i (u, (1 : I), (1 : I)) =
        inclLinear 2 1 (fun _ ↦ e * u 1 - η * u 0 / 2,
          foldTimes η (movingProfile η) (u, (1 : I))) := fun i u ↦
      Patches.point_blend_one A y χ F i u 1
    constructor
    · rintro ⟨i, u, hi, hu, hp⟩
      rw [hg₁] at hu hp
      have hu' : Exchange.times (ContinuousMap.const _ ((0 : I) : ℝ)) (ContinuousMap.const _ η)
          (![u 0, e * u 1 - η * u 0 / 2], p.2) ∈
            (Exchange.leftGrid (Canon.TopologicalSimplex 0)).span p.2 := by
        rw [← foldTimes_movingProfile_one hη he u p.2, ← mem_span_grid_one η]
        exact hu
      refine ⟨(0 : Fin 1), ![u 0, e * u 1 - η * u 0 / 2],
        (Subsingleton.elim (α := Fin 1) _ _), ⟨hu', mem_saddleSide_of_zero hη hu'⟩, ?_⟩
      refine Eq.trans ?_ hp
      rw [hpt, foldTimes_movingProfile_one hη he u p.2]
      rfl
    · rintro ⟨i, u, hi, ⟨hu, -⟩, hp⟩
      refine ⟨(0 : Fin 1), ![u 0, e * (u 1 + η * u 0 / 2)],
        (Subsingleton.elim (α := Fin 1) _ _), ?_, ?_⟩ <;> rw [hg₁]
      exacts [(mem_dom_turnedPatches hη he (M := M) (q := (u, p.2)) hu).1,
        (mem_dom_turnedPatches hη he (M := M) (q := (u, p.2)) hu).2.trans hp]
  · obtain ⟨hdom, hpoint⟩ := mem_dom_turnedPatches hη he (M := M) (q := (u, p.1.2)) hu.1
    let u₁ : Fin 2 → ℝ := ![u 0, e * (u 1 + η * u 0 / 2)]
    have hmem : (u₁, g₁ p.1.2) ∈ (A.blend y χ F).dom (0 : Fin 1) := by
      rw [hg₁]
      exact hdom
    refine (hB.value_labelled (tag := fun _ ↦ tag) ha g₁ p (i := (0 : Fin 1)) hmem
      ((congrArg (fun z ↦ (A.blend y χ F).point (0 : Fin 1) (u₁, z)) (hg₁ p.1.2)).trans
        (hpoint.trans hp))).trans
      (Prod.ext (funext fun j ↦ ?_) ?_)
    · show inclLinear 2 _ ((A.blend y χ F).deriv (0 : Fin 1) (u₁, g₁ p.1.2) (M j)) =
        inclLinear 2 1 ((Exchange.patches (ContinuousMap.const _ ((0 : I) : ℝ))
          (ContinuousMap.const _ η) (ContinuousMap.const _ (exchangeFrame η e M))
          (Exchange.leftGrid (Canon.TopologicalSimplex 0))
          (fun _ : Fin 1 ↦ Exchange.saddleSide (ContinuousMap.const _ η))
          (fun _ ↦ (0 : Fin 1))).deriv i (u, p.1.2) (exchangeFrame η e M j))
      rw [hg₁]
      exact inclLinear_deriv_turnedPatches hη hM j i u p.1.2
    · show tag (u₁, g₁ p.1.2) = Exchange.tag _ (u, p.1.2)
      rw [hg₁]
      simp [tag, turnedTag, exchangeLabel, Exchange.tag, exchangeFrame]

include hη he in
/-- **Moving points and label.** The member at the end of the moving box is in the component of
the quadratic saddle side. -/
theorem mk_boxMember_one (hQ : IsKernelDetermined Q) (hM : LinearIndependent ℝ M) (lab : ℝ × ℝ)
    (hv : LinearIndependent ℝ (exchangeFrame η e M))
    (hdata : ∀ w ∈ Icc (0 : ℝ) 1, ∀ κ J, IsFoldData η (-η / 2) κ M
      ((1 - w) • lab + w • exchangeLabel η e M) J → Q J) :
    ∃ hx hy, SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 Local.unitIndex))
        ⟨boxMember hη hM lab 1, hx⟩ =
      SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 Local.unitIndex))
        ⟨sideMember hη hv 0, hy⟩ :=
  mk_eq_mk_of_edge (d := Local.Index.mk 1 Local.unitIndex)
    (hasCriticalPointsIn_turningEdge hη he hQ hM lab hdata) (turningEdge_map_one hη he hM lab)
    (turningEdge_map_zero hη he hM lab hv)

include hη in
/-- **Growing the cubic term.** The saddle sides at the two ends are in one component of a class
which has all saddles. -/
theorem mk_sideMember (hQ : ∀ J, CriticalData.IsSaddle J → Q J) {v : Fin 2 → Fin 2 → ℝ}
    (hv : LinearIndependent ℝ v) :
    ∃ hx hy, SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 Local.unitIndex))
        ⟨sideMember hη hv 0, hx⟩ =
      SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 Local.unitIndex))
        ⟨sideMember hη hv 1, hy⟩ := by
  have h := Exchange.isAdmissible_saddleSide
    (r := ⟨fun x ↦ (share x : ℝ), continuous_subtype_val.comp share.continuous⟩)
    (s := ContinuousMap.const (Canon.TopologicalSimplex 1) η) (M := ContinuousMap.const _ v)
    (fun _ ↦ hv) (fun x ↦ (share x).2.1) (fun x ↦ (share x).2.2) fun _ ↦ hη
  refine mk_eq_mk_of_edge (d := Local.Index.mk 1 Local.unitIndex)
    (z := (h.labelled (fun _ ↦ (0 : Fin 1)) (ContinuousMap.id _) :
      ((fieldBord labelType).obj (Local.Index.mk 1 Local.unitIndex)) _⦋1⦌)) ?_ ?_ ?_
  · exact h.hasCriticalPointsIn _ fun x _ _ _ ↦
      ⟨by show abs η ≤ 1; rcases hη with rfl | rfl <;> norm_num, hQ⟩
  all_goals
    refine (h.isPlaced.labelled_comp_map (fun _ ↦ (Exchange.continuous_tag _).continuousOn)
      (ContinuousMap.id _) _).symm.trans ?_
  · exact h.labelled_congr _ _ _ _
      (fun x ↦ congrArg Subtype.val (share_map_δ 1 x)) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
      (fun _ ↦ rfl) fun _ _ _ ↦ Iff.rfl
  · exact h.labelled_congr _ _ _ _
      (fun x ↦ congrArg Subtype.val (share_map_δ 0 x)) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
      (fun _ ↦ rfl) fun _ _ _ ↦ Iff.rfl

include hη he in
/-- **The joint.** The box of a pair with constant frame and label is in the component of the side
of the saddle passing a cusp, in a class which has all saddles and the data of the fold along the
two first stretches. -/
theorem mk_eq_mk_sideMember (hQ : IsKernelDetermined Q)
    (hsaddle : ∀ J, CriticalData.IsSaddle J → Q J)
    (hM : LinearIndependent ℝ M) (lab : ℝ × ℝ) (hv : LinearIndependent ℝ (exchangeFrame η e M))
    (hdata₀ : ∀ c ∈ Icc (0 : ℝ) 1, ∀ κ J,
      IsFoldData η (-η * (3 * (1 - c) + c / 2)) κ M lab J → Q J)
    (hdata₁ : ∀ w ∈ Icc (0 : ℝ) 1, ∀ κ J, IsFoldData η (-η / 2) κ M
      ((1 - w) • lab + w • exchangeLabel η e M) J → Q J) :
    ∃ hx hy, SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 Local.unitIndex))
        ⟨boxMember hη hM lab 0, hx⟩ =
      SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 Local.unitIndex))
        ⟨sideMember hη hv 1, hy⟩ :=
  let ⟨hx, _, h₀⟩ := mk_boxMember hη hQ hM lab hdata₀
  let ⟨_, _, h₁⟩ := mk_boxMember_one hη he hQ hM lab hv hdata₁
  let ⟨_, hy, h₂⟩ := mk_sideMember hη hsaddle hv
  ⟨hx, hy, (h₀.trans h₁).trans h₂⟩

/-- For the sign minus one the data of the fold at a saddle stay those of saddles while the
second vector is negative and the label on it keeps its sign. -/
theorem isSaddle_of_isFoldData_neg {c κ : ℝ} {a : ℝ × ℝ} {J : CriticalData} (hc : 0 < c)
    (hd : Sites.frameDet M ≠ 0) (hneg : c * M 1 0 ^ 2 ≤ 2 * M 1 1 ^ 2) (hg : a.2 ≠ 0)
    (hJ : IsFoldData (-1) c κ M a J) : J.IsSaddle := by
  refine ⟨?_, Or.inl ⟨?_, hJ.label ▸ hg⟩⟩
  · rw [hJ.hessian.det_eq]
    nlinarith [mul_pos hc (pow_two_pos_of_ne_zero hd)]
  · rw [hJ.hessian.hessVV]
    linarith

/-- **The lower right box of the second pair.** With a frame whose second vector is negative at
the largest curvature, and the turning sign opposite to that of the label on it times its fold
coordinate, it is in the component of the side for sign minus one, in every class with all
saddles. -/
theorem mk_eq_mk_sideMember_neg (hQ : IsKernelDetermined Q)
    (hsaddle : ∀ J, CriticalData.IsSaddle J → Q J) (he : e = 1 ∨ e = -1)
    {hM : LinearIndependent ℝ M} {lab : ℝ × ℝ}
    {hv : LinearIndependent ℝ (exchangeFrame (-1) e M)}
    (hneg : 3 * M 1 0 ^ 2 < 2 * M 1 1 ^ 2) (hsign : e * (lab.2 * M 1 1) < 0) :
    ∃ hx hy, SSet.π₀.mk
        (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 Local.unitIndex))
        ⟨boxMember (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) hM lab 0, hx⟩ =
      SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 Local.unitIndex))
        ⟨sideMember (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) hv 1, hy⟩ := by
  have hd := frameDet_ne_zero hM
  have hg : lab.2 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hs : 0 < lab.2 * (exchangeLabel (-1) e M).2 := by
    have e₁ : (exchangeLabel (-1) e M).2 = -(M 1 0 / 2) - 3 * (e * M 1 1) := by
      simp [exchangeLabel]; ring
    rw [e₁]
    have h₂ : |M 1 0| < |e * M 1 1| := by
      rw [← sq_lt_sq]
      rcases he with rfl | rfl <;> nlinarith [sq_nonneg (M 1 0)]
    rcases lt_or_gt_of_ne hg with hl | hl
    · have h₃ : 0 < e * M 1 1 := by nlinarith
      rw [abs_of_pos h₃, abs_lt] at h₂
      nlinarith
    · have h₃ : e * M 1 1 < 0 := by nlinarith
      rw [abs_of_neg h₃, abs_lt] at h₂
      nlinarith
  refine mk_eq_mk_sideMember _ he hQ hsaddle hM lab hv (fun c hc κ J hJ ↦ hsaddle J
    (isSaddle_of_isFoldData_neg (by linarith [hc.1, hc.2]) hd ?_ hg hJ))
    fun w hw κ J hJ ↦ hsaddle J (isSaddle_of_isFoldData_neg (by norm_num) hd ?_ ?_ hJ)
  · nlinarith [mul_nonneg hc.1 (sq_nonneg (M 1 0))]
  · nlinarith [sq_nonneg (M 1 0)]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    intro h0
    have : (1 - w) * lab.2 ^ 2 + w * (lab.2 * (exchangeLabel (-1) e M).2) = 0 := by
      linear_combination lab.2 * h0
    rcases hw.2.eq_or_lt with rfl | hw1
    · linarith
    · nlinarith [mul_pos (sub_pos.2 hw1) (pow_two_pos_of_ne_zero hg), mul_nonneg hw.1 hs.le]

end CobordismLow.Sites.BirthPath
