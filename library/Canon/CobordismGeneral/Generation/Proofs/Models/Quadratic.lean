import Canon.CobordismGeneral.Generation.Proofs.Models.Profile
import Canon.CobordismGeneral.Sites.Proofs.Patches.Labelled

/-!
# Quadratic models of a nondegenerate critical point

Intervals, the times of a centre, linear rows for the lower times, a bilinear form for the last
time and labels, all moving with a parameter, give one patch with the standard frame: the point
`u` has the times of the centre plus `(L u, H (u, u))`.  When the centre has given slots, the form
and the rows see every direction and the lower cuts are regular, these are families of labelled
bordisms with the origin as their only critical point.

## Main definitions

* `CobordismGeneral.Generation.QuadraticData`, `QuadraticData.times`, `QuadraticData.patches`.
* `CobordismGeneral.Generation.QuadraticData.IsAdmissible`, `IsAdmissible.family`.
* `CobordismGeneral.Generation.QuadraticData.SameAt`: equal data at two parameters.

## Main results

* `IsAdmissible.centre_mem_part`, `IsAdmissible.family_comp_map`,
  `IsAdmissible.family_congr`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {n m : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]

/-- A moving grid with the data of a quadratic critical point: the times of the centre, the rows of
the lower times, the form of the last time and the labels. -/
structure QuadraticData (n : ℕ) (P : Type) [TopologicalSpace P] (k : Fin (n + 1) → ℕ) where
  /-- The intervals. -/
  grid : MovingGrid P k
  /-- The times of the centre. -/
  centre : C(P, Coord (n + 1))
  /-- The rows of the lower times. -/
  rows : Rows P n
  /-- The form of the last time. -/
  form : Forms P n
  /-- The labels on the standard frame. -/
  label : C(P, Fin (n + 1) → Coord (n + 1))

namespace QuadraticData

variable {k : Fin (n + 1) → ℕ} (X : QuadraticData n P k)

/-- The times of a point of the model. -/
def times (q : Coord (n + 1) × P) : Coord (n + 1) :=
  X.centre q.2 + profileTimes X.rows 0 X.form q

/-- The model as a patch: bounded positions and the standard frame. -/
abbrev patches (β : Fin m) : Patches P (n + 1) m where
  num := 1
  coords := n + 1 + 1
  label _ := β
  dom _ := {q | X.times q ∈ X.grid.span q.2}
  param _ q := (Patches.markPoint 0 q.1, X.times q)
  frame _ _ j := Pi.single j 1

/-- A lower time of a point of the model. -/
theorem times_castSucc (q : Coord (n + 1) × P) (i : Fin n) :
    X.times q i.castSucc = X.centre q.2 i.castSucc + X.rows q.2 q.1 i := by
  simp [times]

/-- The last time of a point of the model. -/
theorem times_last (q : Coord (n + 1) × P) :
    X.times q (Fin.last n) = X.centre q.2 (Fin.last n) + X.form q.2 q.1 q.1 := by
  simp [times]

/-- The origin has the times of the centre. -/
theorem times_zero (p : P) : X.times (0, p) = X.centre p :=
  funext fun r ↦ Fin.lastCases (by simp [times_last]) (fun i ↦ by simp [times_castSucc]) r

/-- The profile zero is smooth along fibres. -/
theorem isSmoothAlongFibres_zero :
    IsSmoothAlongFibres (0 : (Fin n → ℝ) × P → ℝ) univ :=
  IsSmoothAlongFibres.of_contDiff (g := fun _ ↦ (0 : ℝ)) contDiff_const

/-- The derivative of the points of a model. -/
theorem hasFDerivAt_param (β : Fin m) (i : Fin 1) (q : Coord (n + 1) × P) :
    HasFDerivAt (fun v ↦ (X.patches β).param i (v, q.2))
      ((fderiv ℝ (Patches.markPoint 0) q.1).prod (profileDeriv X.rows 0 X.form q)) q.1 := by
  have h := (hasFDerivAt_profileParam (L := X.rows) (B := X.form)
    (isSmoothAlongFibres_zero (n := n) (P := P)) q).add_const
      ((0 : Fin (n + 1 + 1) → ℝ), X.centre q.2)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ Prod.ext ?_ ?_)
  · simp
  · simp [times, add_comm]

/-- The differential of a point of a model. -/
theorem deriv_patches (β : Fin m) (i : Fin 1) (q : Coord (n + 1) × P) :
    (X.patches β).deriv i q =
      (fderiv ℝ (Patches.markPoint 0) q.1).prod (profileDeriv X.rows 0 X.form q) :=
  (X.hasFDerivAt_param β i q).fderiv

/-- The differential of the last time. -/
theorem profileDeriv_zero_last (q : Coord (n + 1) × P) (v : Coord (n + 1)) :
    profileDeriv X.rows 0 X.form q v (Fin.last n) = X.form q.2 q.1 v + X.form q.2 v q.1 := by
  have h0 : fibreDeriv (0 : (Fin n → ℝ) × P → ℝ) (X.rows q.2 q.1, q.2) = 0 :=
    fderiv_const_apply 0
  simp [h0]

/-- The patch is smooth along fibres. -/
theorem isSmoothAlongFibres_param (β : Fin m) (i : Fin 1) :
    IsSmoothAlongFibres ((X.patches β).param i) univ := by
  have hc : IsSmoothAlongFibres (fun q : Coord (n + 1) × P ↦
      ((0 : Fin (n + 1 + 1) → ℝ), X.centre q.2)) univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : Coord (n + 1) × Coord (n + 1) ↦ ((0 : Fin (n + 1 + 1) → ℝ), z.2))
      (contDiff_const.prodMk contDiff_snd) X.centre.continuous univ
  refine (hc.add (isSmoothAlongFibres_profileTimes (L := X.rows) (B := X.form)
    (isSmoothAlongFibres_zero (n := n) (P := P)))).congr isOpen_univ fun q _ ↦ Prod.ext ?_ ?_
  · simp
  · simp [times]

/-- The times are continuous. -/
theorem continuous_times : Continuous X.times :=
  continuous_snd.comp
    (continuousOn_univ.1 (X.isSmoothAlongFibres_param (0 : Fin 1) 0).continuousOn)

/-- The centre has given slots: the intervals of slot zero come before it and those of slot one
after it, and both ends are of these slots. -/
structure HasSlots (θ : ∀ r, Fin (k r + 1) →o Fin 2) : Prop where
  /-- Both ends are slots zero and one. -/
  slot_ends : ∀ r, θ r 0 = 0 ∧ θ r (Fin.last _) = 1
  /-- The intervals of slot zero are before the centre. -/
  hi_lt : ∀ p r j, θ r j = 0 → X.grid.hi r j p < X.centre p r
  /-- The intervals of slot one are after the centre. -/
  lt_lo : ∀ p r j, θ r j = 1 → X.centre p r < X.grid.lo r j p

/-- The conditions on the data of a model: the slots of the centre, the form and rows see each
direction, the form is nondegenerate, and over the intervals of a lower direction the times from it
on are submersive. -/
structure IsAdmissible (θ : ∀ r, Fin (k r + 1) →o Fin 2) : Prop extends X.HasSlots θ where
  /-- Rows and form vanish together only at zero. -/
  nondeg : ∀ p u, X.rows p u = 0 → X.form p u u = 0 → u = 0
  /-- The form is nondegenerate. -/
  nondegenerate : ∀ p u, (∀ v, X.form p u v + X.form p v u = 0) → u = 0
  /-- The lower cuts are regular. -/
  regular : ∀ q, X.times q ∈ X.grid.span q.2 → ∀ (i : Fin n) j,
    X.times q i.castSucc ∈ Icc (X.grid.lo i.castSucc j q.2) (X.grid.hi i.castSucc j q.2) →
      ∀ w : Coord (n + 1), ∃ v, ∀ r, i.castSucc ≤ r → profileDeriv X.rows 0 X.form q v r = w r

namespace HasSlots

variable {X} {θ : ∀ r, Fin (k r + 1) →o Fin 2} (h : X.HasSlots θ)
include h

/-- The centre is in no interval. -/
theorem centre_notMem (p : P) (r : Fin (n + 1)) (j : Fin (k r + 1)) :
    X.centre p r ∉ Icc (X.grid.lo r j p) (X.grid.hi r j p) := fun hc ↦
  (Fin.exists_fin_two.1 ⟨θ r j, rfl⟩).elim (fun e ↦ (h.hi_lt p r j e).not_ge hc.2)
    fun e ↦ (h.lt_lo p r j e).not_ge hc.1

/-- The origin lies over the span. -/
theorem zero_mem (p : P) : X.times (0, p) ∈ X.grid.span p := fun r ↦ by
  rw [times_zero]
  exact ⟨(X.grid.lo_lt_hi r 0 p).trans (h.hi_lt p r 0 (h.slot_ends r).1),
    (h.lt_lo p r _ (h.slot_ends r).2).trans (X.grid.lo_lt_hi r _ p)⟩

end HasSlots

namespace IsAdmissible

variable {X} {θ : ∀ r, Fin (k r + 1) →o Fin 2} (h : X.IsAdmissible θ)
include h

/-- Points over a compact set of times and parameters are bounded. -/
theorem exists_norm_le {K : Set (Coord (n + 1) × P)} (hK : IsCompact K) :
    ∃ R, ∀ q, (X.times q, q.2) ∈ K → ‖q.1‖ ≤ R := by
  let B : MovingGrid P fun _ : Fin (n + 1) ↦ 0 :=
    { lo := fun _ _ ↦ ContinuousMap.const P 0
      hi := fun _ _ ↦ ContinuousMap.const P 1
      lo_lt_hi := fun _ _ _ ↦ zero_lt_one
      monotone_lo := fun _ _ _ _ _ ↦ le_rfl
      monotone_hi := fun _ _ _ _ _ ↦ le_rfl }
  have hmodel :
      IsProfileModel B X.rows 0 X.form (fun _ j ↦ Pi.single j 1) (none : Option (Fin 0)) :=
    { smooth := isSmoothAlongFibres_zero
      nondeg := h.nondeg
      continuousOn_frame := continuousOn_const
      frame_indep := fun _ _ ↦ Pi.linearIndependent_single_one (Fin (n + 1)) ℝ
      regular := fun e ↦ by simp at e }
  obtain ⟨R, hR⟩ := hmodel.exists_norm_le (hK.image
    (f := fun z : Coord (n + 1) × P ↦ (z.1 - X.centre z.2, z.2)) (by fun_prop))
  exact ⟨R, fun q hq ↦ hR q ⟨_, hq, by simp [times]⟩⟩

/-- Admissible data place the patch. -/
theorem isPlaced [T2Space P] (β : Fin m) : (X.patches β).IsPlaced X.grid where
  isOpen _ := by
    change IsOpen {q : Coord (n + 1) × P | X.times q ∈ X.grid.span q.2}
    rw [show {q : Coord (n + 1) × P | X.times q ∈ X.grid.span q.2} = ⋂ r : Fin (n + 1),
      {q | X.grid.lo r 0 q.2 < X.times q r} ∩ {q | X.times q r < X.grid.hi r (Fin.last _) q.2} by
        ext q; simp [MovingGrid.span]]
    refine isOpen_iInter_of_finite fun r ↦ ?_
    exact (isOpen_lt ((X.grid.lo r 0).continuous.comp continuous_snd)
      ((continuous_apply r).comp X.continuous_times)).inter
      (isOpen_lt ((continuous_apply r).comp X.continuous_times)
        ((X.grid.hi r (Fin.last _)).continuous.comp continuous_snd))
  smooth i := (X.isSmoothAlongFibres_param β i).mono (subset_univ _)
  continuousOn_frame _ := continuousOn_const
  inj _ _ e :=
    ⟨Subsingleton.elim (α := Fin 1) _ _, (Patches.markPoint_eq_iff.1 (congrArg Prod.fst e)).2⟩
  injective_deriv {i q} _ v w e := by
    rw [deriv_patches] at e
    exact Patches.injective_fderiv_markPoint 0 q.1 (congrArg Prod.fst e :)
  frame_indep _ := Pi.linearIndependent_single_one (Fin (n + 1)) ℝ
  mem_span hq := hq
  proper i K hK hKD := by
    obtain ⟨R, hR⟩ := h.exists_norm_le hK
    refine ((isCompact_closedBall (0 : Coord (n + 1)) R).prod
      (hK.image continuous_snd)).of_isClosed_subset ?_
      fun q hq ↦ ⟨mem_closedBall_zero_iff.2 (hR q hq.2), ⟨_, hq.2, rfl⟩⟩
    rw [show {q | q ∈ (X.patches β).dom i ∧ ((X.patches β).time i q, q.2) ∈ K} =
        (fun q ↦ (X.times q, q.2)) ⁻¹' K from
      Set.ext fun q ↦ ⟨fun hq ↦ hq.2, fun hq ↦ ⟨hKD _ hq, hq⟩⟩]
    exact hK.isClosed.preimage (X.continuous_times.prodMk continuous_snd)
  bounded i := (Metric.isBounded_closedBall (x := (0 : Fin (n + 1 + 1) → ℝ))
      (r := 0 + Real.pi)).subset <| by
    rintro _ ⟨q, -, rfl⟩
    rw [mem_closedBall_zero_iff]
    simpa using Patches.norm_markPoint_le 0 q.1
  regular {i q} hq r j hj w := by
    rw [deriv_patches]
    induction r using Fin.lastCases with
    | cast r => exact h.regular q hq r j hj w
    | last =>
      obtain ⟨u, hu⟩ : ∃ u, X.form q.2 q.1 u + X.form q.2 u q.1 ≠ 0 := by
        by_contra! hall
        exact h.toHasSlots.centre_notMem q.2 (Fin.last n) j (by
          simpa [Patches.time, times_last, h.nondegenerate q.2 q.1 hall] using hj)
      exact exists_profileDeriv_eq_last (by rwa [profileDeriv_zero_last]) w

omit h in
/-- The label of the model is continuous on the patch. -/
theorem continuousOn_tag (β : Fin m) (i : Fin 1) :
    ContinuousOn (fun q : Coord (n + 1) × P ↦ X.label q.2) ((X.patches β).dom i) :=
  (X.label.continuous.comp continuous_snd).continuousOn

variable [T2Space P] {a b : SimplexCategory}

/-- The labelled family of admissible data over a simplex of parameters. -/
def family (β : Fin m) (g : C(Canon.TopologicalSimplex a.len, P)) :
    StructuredFamily (fieldStructure (labelType (n + 1))) m k a :=
  Sites.labelled (h.isPlaced β) (tag := fun _ q ↦ X.label q.2) (continuousOn_tag β) g

/-- The families are natural in the simplex of parameters. -/
theorem family_comp_map (β : Fin m) (g : C(Canon.TopologicalSimplex a.len, P)) (f : b ⟶ a) :
    h.family β (g.comp (Canon.TopologicalSimplex.map f)) =
      (h.family β g).reindex some (fun _ ↦ OrderHom.id) f :=
  Sites.labelled_comp_map (h.isPlaced β) (continuousOn_tag β) g f

/-- The points of the family. -/
theorem mem_total_iff (β : Fin m) (g : C(Canon.TopologicalSimplex a.len, P))
    (p : Point (n + 1) a.len) : p ∈ (h.family β g).family.total ↔
      ∃ u, X.times (u, g p.2) ∈ X.grid.span (g p.2) ∧
        inclLinear (n + 1) (n + 1 + 1) (Patches.markPoint 0 u, X.times (u, g p.2)) = p.1 :=
  ((h.isPlaced β).mem_total_family_iff g p).trans
    ⟨fun ⟨_, u, hu, he⟩ ↦ ⟨u, hu, he⟩, fun ⟨u, hu, he⟩ ↦ ⟨(0 : Fin 1), u, hu, he⟩⟩

/-- The point of the centre is in the part of the model. -/
theorem centre_mem_part (β : Fin m) (g : C(Canon.TopologicalSimplex a.len, P))
    (s : Canon.TopologicalSimplex a.len) :
    (inclLinear (n + 1) (n + 1 + 1) (Patches.markPoint 0 0, X.centre (g s)), s) ∈
      (h.family β g).family.part β :=
  ((X.patches β).mem_piece_iff g (fun i ↦ (X.patches β).label i = β) _).2
    ⟨(0 : Fin 1), 0, rfl, h.toHasSlots.zero_mem (g s),
      congrArg (fun t ↦ inclLinear _ _ (_, t)) (X.times_zero (g s))⟩

end IsAdmissible

/-- The same data at two parameters. -/
structure SameAt (p : P) (Y : QuadraticData n Q k) (q : Q) : Prop where
  /-- The left ends agree. -/
  lo_eq : ∀ r j, X.grid.lo r j p = Y.grid.lo r j q
  /-- The right ends agree. -/
  hi_eq : ∀ r j, X.grid.hi r j p = Y.grid.hi r j q
  /-- The centres agree. -/
  centre_eq : X.centre p = Y.centre q
  /-- The rows agree. -/
  rows_eq : X.rows p = Y.rows q
  /-- The forms agree. -/
  form_eq : X.form p = Y.form q
  /-- The labels agree. -/
  label_eq : X.label p = Y.label q

variable {X} {θ : ∀ r, Fin (k r + 1) →o Fin 2}

/-- Data agreeing along two simplices of parameters give the same family. -/
theorem IsAdmissible.family_congr [T2Space P] [T2Space Q] {a : SimplexCategory}
    (h : X.IsAdmissible θ) {Y : QuadraticData n Q k} (h' : Y.IsAdmissible θ) (β : Fin m)
    (g : C(Canon.TopologicalSimplex a.len, P)) (g' : C(Canon.TopologicalSimplex a.len, Q))
    (e : ∀ s, X.SameAt (g s) Y (g' s)) : h.family β g = h'.family β g' := by
  have hI : X.grid.grid g = Y.grid.grid g' := funext fun r ↦ IntervalFamily.ext
    (funext fun j ↦ funext fun s ↦ (e s).lo_eq r j) (funext fun j ↦ funext fun s ↦ (e s).hi_eq r j)
  have ht : ∀ u s, Y.times (u, g' s) = X.times (u, g s) := fun u s ↦ funext fun r ↦ by
    cases r using Fin.lastCases with
    | last => simp [times_last, (e s).centre_eq, (e s).form_eq]
    | cast i => simp [times_castSucc, (e s).centre_eq, (e s).rows_eq]
  refine Sites.labelled_congr_point (h.isPlaced β) (IsAdmissible.continuousOn_tag β) g
    (h'.isPlaced β) (IsAdmissible.continuousOn_tag β) g' (Equiv.refl _) (fun _ ↦ rfl)
    (fun i u s ↦ ?_) hI (fun i u s _ ↦ ?_) (fun i u s _ ↦ rfl)
    fun i u s _ ↦ (e s).label_eq.symm
  · change Y.times (u, g' s) ∈ Y.grid.span (g' s) ↔ X.times (u, g s) ∈ X.grid.span (g s)
    simp only [MovingGrid.span, mem_ofPred_eq, ht, ← (e s).lo_eq, ← (e s).hi_eq]
  · change inclLinear (n + 1) (n + 1 + 1) (Patches.markPoint 0 u, Y.times (u, g' s)) =
      inclLinear (n + 1) (n + 1 + 1) (Patches.markPoint 0 u, X.times (u, g s))
    rw [ht]

end QuadraticData

end CobordismGeneral.Generation
