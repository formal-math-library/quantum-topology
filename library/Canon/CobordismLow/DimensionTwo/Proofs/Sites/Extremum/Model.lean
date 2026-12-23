import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalOpen
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Part
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.LabelledPatch

/-!
# Quadratic models of an extremum

Over a compact space of parameters a quadratic model is one patch with straight positions: the
point `w` of the plane has times `(c₀ + a w₀, c₁ + H (w, w))`, the standard frame and a constant
label.  When `ε H` is positive, the times of the origin have given slots and the first time stays
off the intervals, it is a family with an extremum form whose centre is the origin.

## Main definitions

* `CobordismLow.Sites.QuadraticData`: a moving grid with centre, form, tilt and label.
* `CobordismLow.Sites.QuadraticData.patches`: the patch.
* `CobordismLow.Sites.QuadraticData.IsAdmissible`, `IsAdmissible.labelled`: the family.
* `CobordismLow.Sites.QuadraticData.SameAt`: equal data at two parameters.

## Main results

* `CobordismLow.Sites.QuadraticData.IsAdmissible.isExtremumAt`: the class of the family.
* `CobordismLow.Sites.QuadraticData.IsAdmissible.labelled_congr`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.Sites

/-- A moving grid with the data of a quadratic extremum: the times of the centre, a bilinear form,
the tilt of the first time and the values of the label. -/
structure QuadraticData (P : Type) [TopologicalSpace P] (k : Fin 2 → ℕ) where
  /-- The intervals. -/
  grid : MovingGrid P k
  /-- The times of the centre. -/
  centre : C(P, Fin 2 → ℝ)
  /-- The form of the last time. -/
  form : C(P, (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ)
  /-- The slope of the first time. -/
  tilt : C(P, ℝ)
  /-- The values of the label on the standard frame. -/
  label : C(P, ℝ × ℝ)

/-- The normal value and the second value of a label at a quadratic extremum. -/
def normalValues (H : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ) (l : ℝ × ℝ) : ℝ × ℝ :=
  (2 * H (Pi.single 1 1) (Pi.single 1 1) * l.1 -
    (H (Pi.single 0 1) (Pi.single 1 1) + H (Pi.single 1 1) (Pi.single 0 1)) * l.2, l.2)

namespace QuadraticData

variable {P : Type} [TopologicalSpace P] {k : Fin 2 → ℕ} {m : ℕ} (X : QuadraticData P k)

/-- The times of a point of the model. -/
def times (q : (Fin 2 → ℝ) × P) : Fin 2 → ℝ :=
  ![X.centre q.2 0 + X.tilt q.2 * q.1 0, X.centre q.2 1 + X.form q.2 q.1 q.1]

/-- The model as a patch: straight positions and the standard frame. -/
abbrev patches (β : Fin m) : Patches P 2 m where
  num := 1
  coords := 2
  label _ := β
  dom _ := {q | X.times q ∈ X.grid.span q.2}
  param _ q := (q.1, X.times q)
  frame _ _ j := Pi.single j 1

/-- The times are continuous. -/
theorem continuous_times : Continuous X.times := by
  refine continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · exact (((continuous_apply 0).comp X.centre.continuous).comp continuous_snd).add
      ((X.tilt.continuous.comp continuous_snd).mul ((continuous_apply 0).comp continuous_fst))
  · exact (((continuous_apply 1).comp X.centre.continuous).comp continuous_snd).add
      (((X.form.continuous.comp continuous_snd).clm_apply continuous_fst).clm_apply continuous_fst)

/-- The patch is smooth along fibres. -/
theorem isSmoothAlongFibres_param (β : Fin m) (i : Fin 1) :
    IsSmoothAlongFibres ((X.patches β).param i) univ := by
  let g : (Fin 2 → ℝ) × ((Fin 2 → ℝ) × ℝ × ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ)) →
      (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
    fun z ↦ (z.1, ![z.2.1 0 + z.2.2.1 * z.1 0, z.2.1 1 + z.2.2.2 z.1 z.1])
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk (contDiff_pi.2 (Fin.forall_fin_two.2
    ⟨((contDiff_apply ℝ ℝ (0 : Fin 2)).comp (contDiff_fst.comp contDiff_snd)).add
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).mul
        ((contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_fst)),
    ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp (contDiff_fst.comp contDiff_snd)).add
      (((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).clm_apply contDiff_fst).clm_apply
        contDiff_fst)⟩))
  exact IsSmoothAlongFibres.of_contDiff_param hg
    (X.centre.continuous.prodMk (X.tilt.continuous.prodMk X.form.continuous)) univ

/-- The derivative of the last time. -/
theorem hasFDerivAt_form (H : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ) (w : Fin 2 → ℝ) (b : ℝ) :
    HasFDerivAt (fun w ↦ b + H w w) (H w + H.flip w) w :=
  ((H.hasFDerivAt.clm_apply (hasFDerivAt_id w)).const_add b).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp)

/-- The second derivative of the last time. -/
theorem fderiv_fderiv_form (H : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ) (w : Fin 2 → ℝ) (b : ℝ) :
    fderiv ℝ (fderiv ℝ fun w ↦ b + H w w) w = H + H.flip := by
  rw [show fderiv ℝ (fun w ↦ b + H w w) = fun w ↦ H w + H.flip w from
    funext fun w ↦ (hasFDerivAt_form H w b).fderiv]
  exact (H + H.flip).hasFDerivAt.fderiv

/-- The derivative of the patch. -/
theorem deriv_patches (β : Fin m) (i : Fin 1) (q : (Fin 2 → ℝ) × P) (v : Fin 2 → ℝ) :
    (X.patches β).deriv i q v =
      (v, ![X.tilt q.2 * v 0, X.form q.2 q.1 v + X.form q.2 v q.1]) := by
  have h₀ : HasFDerivAt (fun w : Fin 2 → ℝ ↦ X.centre q.2 0 + X.tilt q.2 * w 0)
      (X.tilt q.2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) q.1 :=
    ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) q.1).const_mul (X.tilt q.2)).const_add _
  have h : HasFDerivAt (fun w : Fin 2 → ℝ ↦ (X.patches β).param i (w, q.2))
      ((ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).prod (ContinuousLinearMap.pi
        ![X.tilt q.2 • ContinuousLinearMap.proj 0, X.form q.2 q.1 + (X.form q.2).flip q.1]))
      q.1 := by
    refine (hasFDerivAt_id q.1).prodMk (hasFDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · simpa [times] using h₀
    · simpa [times] using hasFDerivAt_form (X.form q.2) q.1 (X.centre q.2 1)
  show fibreDeriv ((X.patches β).param i) q v = _
  rw [show fibreDeriv ((X.patches β).param i) q = _ from h.fderiv]
  refine Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;> simp

/-- The conditions of an extremum of sign `ε` with given slots and class of labels. -/
structure IsAdmissible (ε : ℝ) (C : Set (ℝ × ℝ)) (θ : ∀ r, Fin (k r + 1) →o Fin 2) : Prop where
  /-- The form has the sign. -/
  definite : ∀ p w, w ≠ 0 → 0 < ε * X.form p w w
  /-- Both spans contain the slots zero and one. -/
  slot_ends : ∀ r, θ r 0 = 0 ∧ θ r (Fin.last _) = 1
  /-- The intervals of slot zero are before the centre. -/
  hi_lt : ∀ p r j, θ r j = 0 → X.grid.hi r j p < X.centre p r
  /-- The intervals of slot one are after the centre. -/
  lt_lo : ∀ p r j, θ r j = 1 → X.centre p r < X.grid.lo r j p
  /-- Over the span the first time stays in the gap. -/
  gap : ∀ q : (Fin 2 → ℝ) × P,
    X.times q 1 ∈ Ioo (X.grid.lo 1 0 q.2) (X.grid.hi 1 (Fin.last _) q.2) → ∀ j,
      (θ 0 j = 0 → X.grid.hi 0 j q.2 < X.times q 0) ∧
        (θ 0 j = 1 → X.times q 0 < X.grid.lo 0 j q.2)
  /-- The label is in the class. -/
  label_mem : ∀ p, normalValues (X.form p) (X.label p) ∈ C

variable {X} {ε : ℝ} {C : Set (ℝ × ℝ)} {θ : ∀ r, Fin (k r + 1) →o Fin 2} (h : X.IsAdmissible ε C θ)
include h

/-- The centre is in no interval. -/
theorem IsAdmissible.centre_notMem (p : P) (r : Fin 2) (j : Fin (k r + 1)) :
    X.centre p r ∉ Icc (X.grid.lo r j p) (X.grid.hi r j p) := fun hc ↦
  (Fin.exists_fin_two.1 ⟨θ r j, rfl⟩).elim (fun e ↦ (h.hi_lt p r j e).not_ge hc.2)
    fun e ↦ (h.lt_lo p r j e).not_ge hc.1

/-- The origin lies over the span. -/
theorem IsAdmissible.zero_mem (p : P) :
    ((0 : Fin 2 → ℝ), p) ∈ {q | X.times q ∈ X.grid.span q.2} := by
  have ht : ∀ r, X.times (0, p) r = X.centre p r :=
    Fin.forall_fin_two.2 ⟨by simp [times], by simp [times]⟩
  intro r
  rw [ht]
  exact ⟨(X.grid.lo_lt_hi r 0 p).trans (h.hi_lt p r 0 (h.slot_ends r).1),
    (h.lt_lo p r _ (h.slot_ends r).2).trans (X.grid.lo_lt_hi r _ p)⟩

/-- The points over the span are bounded. -/
theorem IsAdmissible.exists_norm_le [CompactSpace P] :
    ∃ R, ∀ q : (Fin 2 → ℝ) × P, X.times q ∈ X.grid.span q.2 → ‖q.1‖ ≤ R := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact ⟨0, fun q ↦ isEmptyElim q.2⟩
  have hc : Continuous fun z : (Fin 2 → ℝ) × P ↦ ε * X.form z.2 z.1 z.1 :=
    continuous_const.mul
      (((X.form.continuous.comp continuous_snd).clm_apply continuous_fst).clm_apply continuous_fst)
  obtain ⟨z, hz, hmin⟩ := ((isCompact_sphere (0 : Fin 2 → ℝ) 1).prod isCompact_univ).exists_isMinOn
    ((NormedSpace.sphere_nonempty.2 zero_le_one).prod univ_nonempty) hc.continuousOn
  have hm : 0 < ε * X.form z.2 z.1 z.1 :=
    h.definite _ _ fun e ↦ by simpa [e] using mem_sphere_zero_iff_norm.1 hz.1
  set b : P → ℝ := fun p ↦ |ε| * (|X.centre p 1| + |X.grid.lo 1 0 p| +
    |X.grid.hi 1 (Fin.last _) p|)
  obtain ⟨B, hB⟩ := (isCompact_range (f := b) (by fun_prop)).bddAbove
  refine ⟨max 1 (B / (ε * X.form z.2 z.1 z.1)), fun q hq ↦ ?_⟩
  rcases le_or_gt ‖q.1‖ 1 with h₁ | h₁
  · exact le_max_of_le_left h₁
  refine le_max_of_le_right ?_
  rw [le_div_iff₀ hm]
  have hn : (0 : ℝ) < ‖q.1‖ := one_pos.trans h₁
  have hsc : ‖q.1‖ ^ 2 * (ε * X.form z.2 z.1 z.1) ≤ ε * X.form q.2 q.1 q.1 := by
    have := hmin (show (‖q.1‖⁻¹ • q.1, q.2) ∈ _ from
      ⟨by simp [norm_smul, hn.ne'], mem_univ _⟩)
    simp only [mem_ofPred_eq, map_smul, smul_apply, smul_eq_mul] at this
    refine (mul_le_mul_of_nonneg_left this (sq_nonneg ‖q.1‖)).trans_eq ?_
    field_simp
  have hval : ε * X.form q.2 q.1 q.1 ≤ b q.2 := by
    have hI := hq 1
    simp only [times, Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_Ioo] at hI
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε)
    rw [abs_le]
    constructor <;>
      linarith [abs_nonneg (X.centre q.2 1), le_abs_self (X.centre q.2 1),
        neg_abs_le (X.centre q.2 1), abs_nonneg (X.grid.lo 1 0 q.2),
        neg_abs_le (X.grid.lo 1 0 q.2), abs_nonneg (X.grid.hi 1 (Fin.last _) q.2),
        le_abs_self (X.grid.hi 1 (Fin.last _) q.2)]
  calc ‖q.1‖ * (ε * X.form z.2 z.1 z.1)
      ≤ ‖q.1‖ ^ 2 * (ε * X.form z.2 z.1 z.1) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hm.le
    _ ≤ B := hsc.trans (hval.trans (hB ⟨q.2, rfl⟩))

/-- Admissible data place the patch. -/
theorem IsAdmissible.isPlaced [CompactSpace P] [T2Space P] (β : Fin m) :
    (X.patches β).IsPlaced X.grid where
  isOpen _ := by
    show IsOpen {q : (Fin 2 → ℝ) × P | X.times q ∈ X.grid.span q.2}
    rw [show {q : (Fin 2 → ℝ) × P | X.times q ∈ X.grid.span q.2} = ⋂ r : Fin 2,
      {q | X.grid.lo r 0 q.2 < X.times q r} ∩ {q | X.times q r < X.grid.hi r (Fin.last _) q.2} by
        ext q; simp [MovingGrid.span]]
    refine isOpen_iInter_of_finite fun r ↦ ?_
    exact (isOpen_lt ((X.grid.lo r 0).continuous.comp continuous_snd)
      ((continuous_apply r).comp X.continuous_times)).inter
      (isOpen_lt ((continuous_apply r).comp X.continuous_times)
        ((X.grid.hi r (Fin.last _)).continuous.comp continuous_snd))
  smooth i := (X.isSmoothAlongFibres_param β i).mono (subset_univ _)
  continuousOn_frame _ := continuousOn_const
  inj _ _ e := ⟨Subsingleton.elim (α := Fin 1) _ _, (congrArg Prod.fst e :)⟩
  injective_deriv {i q} _ v w e := by
    rw [deriv_patches, deriv_patches] at e
    exact congrArg Prod.fst e
  frame_indep _ := by
    convert (Pi.basisFun ℝ (Fin 2)).linearIndependent using 1
    ext j
    simp
  mem_span hq := hq
  proper i K hK hKD := by
    obtain ⟨R, hR⟩ := h.exists_norm_le
    have hc : Continuous fun q : (Fin 2 → ℝ) × P ↦ (X.times q, q.2) :=
      X.continuous_times.prodMk continuous_snd
    refine ((isCompact_closedBall (0 : Fin 2 → ℝ) R).prod isCompact_univ).of_isClosed_subset ?_
      fun q hq ↦ ⟨mem_closedBall_zero_iff.2 (hR q hq.1), mem_univ _⟩
    convert hK.isClosed.preimage hc using 1
    ext q
    exact ⟨fun hq ↦ hq.2, fun hq ↦ ⟨hKD _ hq, hq⟩⟩
  bounded i := by
    obtain ⟨R, hR⟩ := h.exists_norm_le
    refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := R)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact mem_closedBall_zero_iff.2 (hR q hq)
  regular {i q} hq := by
    intro r j hj w
    rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · obtain ⟨h₀, h₁⟩ := h.gap q (hq 1) j
      exact ((Fin.exists_fin_two.1 ⟨θ 0 j, rfl⟩).elim (fun e ↦ (h₀ e).not_ge hj.2)
        fun e ↦ (h₁ e).not_ge hj.1).elim
    · have hw : q.1 ≠ 0 := fun e ↦ h.centre_notMem q.2 1 j (by
        simpa [Patches.time, times, e] using hj)
      have h2 : X.form q.2 q.1 q.1 + X.form q.2 q.1 q.1 ≠ 0 := fun e ↦ by
        have := h.definite q.2 q.1 hw
        rw [add_self_eq_zero.1 e, mul_zero] at this
        exact this.false
      refine ⟨(w 1 / (X.form q.2 q.1 q.1 + X.form q.2 q.1 q.1)) • q.1, fun r' hr' ↦ ?_⟩
      obtain rfl : r' = 1 := le_antisymm (Fin.le_last r') hr'
      rw [map_smul, deriv_patches]
      simp [h2]

omit h in
/-- The label of the model is continuous on the patch. -/
theorem continuousOn_tag (β : Fin m) (i : Fin 1) :
    ContinuousOn (fun q : (Fin 2 → ℝ) × P ↦ X.label q.2) ((X.patches β).dom i) :=
  (X.label.continuous.comp continuous_snd).continuousOn

variable [CompactSpace P] [T2Space P] {a b : SimplexCategory}

/-- The labelled family of admissible data over a simplex of parameters. -/
def IsAdmissible.labelled (β : Fin m) (g : C(Canon.TopologicalSimplex a.len, P)) :
    StructuredFamily (fieldStructure labelType) m k a :=
  (h.isPlaced β).labelled (tag := fun _ q ↦ X.label q.2) (X.continuousOn_tag β) g

/-- The families are natural in the simplex of parameters. -/
theorem IsAdmissible.labelled_comp_map (β : Fin m) (g : C(Canon.TopologicalSimplex a.len, P))
    (f : b ⟶ a) : h.labelled β (g.comp (Canon.TopologicalSimplex.map f)) =
      (h.labelled β g).reindex some (fun _ ↦ OrderHom.id) f :=
  (h.isPlaced β).labelled_comp_map (X.continuousOn_tag β) g f

/-- The points of the family. -/
theorem IsAdmissible.mem_total_iff (β : Fin m) (g : C(Canon.TopologicalSimplex a.len, P))
    (p : Point 2 a.len) : p ∈ (h.labelled β g).family.total ↔
      ∃ w : Fin 2 → ℝ, X.times (w, g p.2) ∈ X.grid.span (g p.2) ∧
        inclLinear 2 2 (w, X.times (w, g p.2)) = p.1 :=
  ((h.isPlaced β).mem_total_family_iff g p).trans
    ⟨fun ⟨_, w, hw, he⟩ ↦ ⟨w, hw, he⟩, fun ⟨w, hw, he⟩ ↦ ⟨(0 : Fin 1), w, hw, he⟩⟩

/-- The point of the centre is in the part of the model. -/
theorem IsAdmissible.centre_mem_part (β : Fin m) (g : C(Canon.TopologicalSimplex a.len, P))
    (s : Canon.TopologicalSimplex a.len) :
    (inclLinear 2 2 (0, X.times (0, g s)), s) ∈ (h.labelled β g).family.part β :=
  ((X.patches β).mem_piece_iff g (fun i ↦ (X.patches β).label i = β) _).2
    ⟨(0 : Fin 1), 0, rfl, h.zero_mem (g s), rfl⟩

/-- The model has the extremum form. -/
theorem IsAdmissible.exists_form (β : Fin m) (g : C(Canon.TopologicalSimplex a.len, P)) :
    ∃ (dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len))
      (φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin 2 → ℝ) × (Fin 2 → ℝ))
      (F : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → ℝ),
      IsPatchOf (h.labelled β g).family.total univ dom φ ∧ IsSmoothAlongFibres F univ ∧
        (∀ q v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv F) q v v) ∧
        (∀ q ∈ dom, (φ q).2 1 = F q) ∧ (∀ s, ((0 : Fin 2 → ℝ), s) ∈ dom) ∧
        (∀ s, φ (0, s) = (0, X.times (0, g s))) ∧ ∀ s, fibreDeriv F (0, s) = 0 := by
  have hp := h.isPlaced β
  have hφ := ((X.isSmoothAlongFibres_param β 0).pullback g.continuous)
  refine ⟨{q | (q.1, g q.2) ∈ (X.patches β).dom 0}, fun q ↦ (X.patches β).param 0 (q.1, g q.2),
    fun q ↦ X.times (q.1, g q.2) 1,
    hp.isPatchOf_labelled (tag := fun _ q ↦ X.label q.2) (X.continuousOn_tag β) g (0 : Fin 1)
      fun j ↦ Subsingleton.elim (α := Fin 1) _ _,
    ?_, fun q v hv ↦ ?_, fun q _ ↦ rfl, fun s ↦ h.zero_mem (g s), fun s ↦ rfl, fun s ↦ ?_⟩
  · exact ((hφ.mono fun _ _ ↦ trivial).comp_left
      ((ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _)))
  · show 0 < ε * fderiv ℝ (fderiv ℝ fun w ↦ X.centre (g q.2) 1 + X.form (g q.2) w w) q.1 v v
    rw [fderiv_fderiv_form, add_apply, add_apply, ContinuousLinearMap.flip_apply, mul_add]
    exact add_pos (h.definite _ _ hv) (h.definite _ _ hv)
  · show fderiv ℝ (fun w ↦ X.centre (g s) 1 + X.form (g s) w w) 0 = 0
    rw [(hasFDerivAt_form _ _ _).fderiv]
    simp

/-- The critical data of the model: the normal value and second value of its label. -/
theorem IsAdmissible.hasCriticalPointsIn (β : Fin m) (g : C(Canon.TopologicalSimplex a.len, P)) :
    HasCriticalPointsIn (fun J ↦ (J.normalLabel, J.label.2) ∈ C) (h.labelled β g) := by
  intro p c hc hcrit
  obtain ⟨i, u, hu, he⟩ := ((h.isPlaced β).mem_total_family_iff g p.1).1 p.2
  rw [show value (h.labelled β g) p = _ from
    (h.isPlaced β).value_labelled (tag := fun _ q ↦ X.label q.2) (X.continuousOn_tag β) g p hu he]
    at hc ⊢
  set t₀ := g p.1.2
  set ψ : ℝ × ℝ → Fin 2 → ℝ := fun ξ ↦ (projLinear 2 2 (c ξ)).1
  let L : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.fst ℝ _ _
  have hψ₀ : ψ 0 = u := by
    show (projLinear 2 2 (c 0)).1 = u
    rw [hc.apply_zero, ← he, Patches.point, projLinear_inclLinear]
  have hd := L.hasFDerivAt.comp (0 : ℝ × ℝ) (hc.hasFDerivAt_projLinear 2)
  have hψd : ∀ w : ℝ × ℝ, fderiv ℝ ψ 0 w =
      w.1 • (Pi.single 0 1 : Fin 2 → ℝ) + w.2 • Pi.single 1 1 := fun w ↦ by
    rw [show fderiv ℝ ψ 0 = _ from hd.fderiv]
    have h1 : ∀ v, ((X.patches β).deriv i (u, t₀) v).1 = v := fun v ↦
      congrArg Prod.fst (X.deriv_patches β i (u, t₀) v)
    simp [L, projLinear_inclLinear, h1]
  let T : (Fin 2 → ℝ) → ℝ := fun w ↦ X.centre t₀ 1 + X.form t₀ w w
  have hev : (fun ξ ↦ (c ξ).2 1) =ᶠ[𝓝 0] T ∘ ψ := by
    filter_upwards [hc.eventually_mem] with ξ hξ
    obtain ⟨w, -, hw⟩ := (h.mem_total_iff β g (c ξ, p.1.2)).1 hξ
    have hψ' : ψ ξ = w := by
      show (projLinear 2 2 (c ξ)).1 = w
      rw [← show inclLinear 2 2 (w, X.times (w, t₀)) = c ξ from hw, projLinear_inclLinear]
    show (c ξ).2 1 = T (ψ ξ)
    rw [hψ', ← show inclLinear 2 2 (w, X.times (w, t₀)) = c ξ from hw]
    rfl
  have hψ : ContDiffAt ℝ 3 ψ 0 :=
    (L.contDiff.contDiffAt.comp (0 : ℝ × ℝ) (hc.contDiffAt_projLinear 2)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hTc : ContDiff ℝ 3 T :=
    contDiff_const.add (((X.form t₀).contDiff).clm_apply contDiff_id)
  have hT₀ : fderiv ℝ T (ψ 0) = 0 := by
    rw [hev.fderiv_eq, fderiv_comp 0 (hTc.differentiable (by simp) _)
      (hψ.differentiableAt (by simp))] at hcrit
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have := DFunLike.congr_fun hcrit (v 0, v 1)
    simp only [ContinuousLinearMap.comp_apply, hψd] at this
    rwa [show (v 0) • (Pi.single 0 1 : Fin 2 → ℝ) + v 1 • Pi.single 1 1 = v from
      funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)] at this
  have hH : ∀ v w : ℝ × ℝ, (criticalData c (X.label t₀)).hessian v w =
      (X.form t₀ + (X.form t₀).flip) (fderiv ℝ ψ 0 v) (fderiv ℝ ψ 0 w) := fun v w ↦ by
    rw [criticalData_eq_ofJet hc.contDiffAt_snd]
    show fderiv ℝ (fderiv ℝ fun ξ ↦ (c ξ).2 1) 0 v w = _
    rw [hev.fderiv.fderiv_eq, fderiv_fderiv_comp_of_fderiv_eq_zero hTc.contDiffAt hψ hT₀,
      fderiv_fderiv_form]
  show ((criticalData c (X.label t₀)).normalLabel, (X.label t₀).2) ∈ C
  convert h.label_mem t₀ using 1
  refine Prod.ext ?_ rfl
  simp only [CriticalData.normalLabel, CriticalData.hessVV, CriticalData.hessXV]
  rw [hH, hH]
  simp [hψd, normalValues, criticalData, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  ring

/-- **The class of the model.** -/
theorem IsAdmissible.isExtremumAt (β : Fin m) (g : C(Canon.TopologicalSimplex a.len, P)) :
    IsExtremumAt ε C β θ (h.labelled β g) ∧
      ∀ s, Sites.centre (h.labelled β g) s = inclLinear 2 2 (0, X.times (0, g s)) := by
  obtain ⟨dom, φ, F, hφ, hF, hsign, ht, h0, hφ0, hF0⟩ := h.exists_form β g
  have hform : IsExtremumForm ε (h.labelled β g).family.total univ :=
    ⟨2, dom, φ, F, hφ, hF, hsign, ht⟩
  have hcentre : ∀ s, IsCentre (h.labelled β g) (inclLinear 2 2 (0, X.times (0, g s))) s :=
    fun s ↦ by
      have := (isCentre_iff hφ hF ht (h0 s)).2 (hF0 s)
      rwa [hφ0] at this
  have hσ : IsExtremum (h.labelled β g) ε := ⟨hform, fun s ↦ ⟨_, hcentre s⟩⟩
  have he : ∀ s, Sites.centre (h.labelled β g) s = inclLinear 2 2 (0, X.times (0, g s)) :=
    fun s ↦ (hσ.eq_centre (hcentre s)).symm
  refine ⟨⟨hσ, h.hasCriticalPointsIn β g, fun s ↦ ?_, fun s r ↦ ?_⟩, he⟩
  · rw [he]
    exact h.centre_mem_part β g s
  · have hr : ∀ r, X.times (0, g s) r = X.centre (g s) r :=
      Fin.forall_fin_two.2 ⟨by simp [times], by simp [times]⟩
    rw [he]
    show slot (X.grid.grid g r) (X.times (0, g s) r) s = θ r
    rw [hr]
    refine OrderHom.ext _ _ (funext fun j ↦ ?_)
    rcases Fin.exists_fin_two.1 ⟨θ r j, rfl⟩ with e | e <;> rw [e]
    · rw [slot_eq_zero_iff]
      exact ((X.grid.lo_lt_hi r j _).trans (h.hi_lt _ r j e)).le
    · rw [slot_eq_one_iff]
      exact h.lt_lo _ r j e

omit h [CompactSpace P] [T2Space P]

/-- The same data at two parameters. -/
structure SameAt {Q : Type} [TopologicalSpace Q] (X : QuadraticData P k) (p : P)
    (Y : QuadraticData Q k) (q : Q) : Prop where
  /-- The left ends agree. -/
  lo_eq : ∀ r j, X.grid.lo r j p = Y.grid.lo r j q
  /-- The right ends agree. -/
  hi_eq : ∀ r j, X.grid.hi r j p = Y.grid.hi r j q
  /-- The centres agree. -/
  centre_eq : X.centre p = Y.centre q
  /-- The forms agree. -/
  form_eq : X.form p = Y.form q
  /-- The tilts agree. -/
  tilt_eq : X.tilt p = Y.tilt q
  /-- The labels agree. -/
  label_eq : X.label p = Y.label q

/-- Data agreeing along two simplices of parameters give the same family. -/
theorem IsAdmissible.labelled_congr {Q : Type} [TopologicalSpace Q] [CompactSpace Q] [T2Space Q]
    [CompactSpace P] [T2Space P] (h : X.IsAdmissible ε C θ) {Y : QuadraticData Q k}
    (h' : Y.IsAdmissible ε C θ) (β : Fin m) (g : C(Canon.TopologicalSimplex a.len, P))
    (g' : C(Canon.TopologicalSimplex a.len, Q)) (e : ∀ s, X.SameAt (g s) Y (g' s)) :
    h.labelled β g = h'.labelled β g' := by
  have hI : X.grid.grid g = Y.grid.grid g' := funext fun r ↦ IntervalFamily.ext
    (funext fun j ↦ funext fun s ↦ (e s).lo_eq r j) (funext fun j ↦ funext fun s ↦ (e s).hi_eq r j)
  have ht : ∀ w s, Y.times (w, g' s) = X.times (w, g s) := fun w s ↦ by
    simp only [times, (e s).centre_eq, (e s).tilt_eq, (e s).form_eq]
  refine (h.isPlaced β).labelled_congr (X.continuousOn_tag β) g (h'.isPlaced β)
    (Y.continuousOn_tag β) g' (Equiv.refl _) (fun _ ↦ rfl) (fun i u s ↦ ?_) hI
    (fun i u s _ ↦ ?_) (fun i u s j _ ↦ ?_) fun i u s _ ↦ (e s).label_eq.symm
  · show Y.times (u, g' s) ∈ Y.grid.span (g' s) ↔ X.times (u, g s) ∈ X.grid.span (g s)
    simp only [MovingGrid.span, mem_ofPred_eq, ht, ← (e s).lo_eq, ← (e s).hi_eq]
  · show inclLinear 2 2 (u, Y.times (u, g' s)) = inclLinear 2 2 (u, X.times (u, g s))
    rw [ht]
  · rw [deriv_patches, deriv_patches, (e s).tilt_eq, (e s).form_eq]

end QuadraticData

end CobordismLow.Sites
