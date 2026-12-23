import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Data
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Blend
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Labelled

/-!
# Families given by a moving fold

Intervals, critical values along a fold, frames and labels moving with a parameter give families
of labelled bordisms: the points over the intervals of the model with times `(X, μ X + ε Y ^ 2)`,
in standard positions.  Nothing is asked when no colour is given, and then the family is empty.
These families have the form of a birth when frames and labels are aligned with the fold, their
critical data are those of the fold, and reindexing one of them gives one of them.

## Main definitions

* `CobordismLow.MovingGrid.reindex`: a grid read along maps of vertices.
* `CobordismLow.Sites.foldPatches`, `IsFoldModel`: the patch and the conditions on the intervals.
* `CobordismLow.Sites.IsFoldModel.labelled`: the labelled families.

## Main results

* `CobordismLow.Sites.IsFoldModel.isBirthForm`, `hasCriticalPointsIn`.
* `CobordismLow.Sites.IsFoldModel.reindex_labelled`, `labelled_congr`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow

namespace MovingGrid

variable {P : Type*} [TopologicalSpace P] {n : ℕ} {k k' : Fin n → ℕ} (D : MovingGrid P k)
  (θ : ∀ r, Fin (k' r + 1) →o Fin (k r + 1))

/-- A grid read along monotone maps of vertices. -/
def reindex : MovingGrid P k' where
  lo r j := D.lo r (θ r j)
  hi r j := D.hi r (θ r j)
  lo_lt_hi r j := D.lo_lt_hi r (θ r j)
  monotone_lo r s := (D.monotone_lo r s).comp (θ r).monotone
  monotone_hi r s := (D.monotone_hi r s).comp (θ r).monotone

/-- The times inside the outer ends of a reindexed grid are inside those of the grid. -/
theorem span_reindex_subset (s : P) : (D.reindex θ).span s ⊆ D.span s := fun _ ht r ↦
  ⟨(D.monotone_lo r s (Fin.zero_le _)).trans_lt (ht r).1,
    (ht r).2.trans_le (D.monotone_hi r s (Fin.le_last _))⟩

end MovingGrid

namespace Sites

variable {P : Type} [TopologicalSpace P] {k : Fin 2 → ℕ} {m : ℕ} {ε : ℝ}

/-- The times of the model of a fold. -/
def foldTimes (ε : ℝ) (μ : ℝ × P → ℝ) (q : (Fin 2 → ℝ) × P) : Fin 2 → ℝ :=
  ![q.1 0, μ (q.1 0, q.2) + ε * q.1 1 ^ 2]

/-- The points of the model of a fold over the intervals: one patch of the given colour, or none
without one. -/
abbrev foldPatches (D : MovingGrid P k) (μ : ℝ × P → ℝ) (ε : ℝ)
    (F : (Fin 2 → ℝ) × P → Fin 2 → Fin 2 → ℝ) (o : Option (Fin m)) : Patches P 2 m where
  num := o.toList.length
  coords := 3
  label := o.toList.get
  dom _ := {q | foldTimes ε μ q ∈ D.span q.2}
  param _ q := (Patches.markPoint 0 q.1, foldTimes ε μ q)
  frame _ := F

/-- There is at most one patch. -/
theorem subsingleton_toList (o : Option (Fin m)) : Subsingleton (Fin o.toList.length) := by
  cases o <;> simp <;> infer_instance

/-- A colour is that of a patch exactly when it is the given one. -/
theorem exists_get_toList_iff (o : Option (Fin m)) (β : Fin m) :
    (∃ i, o.toList.get i = β) ↔ o = some β := by
  rw [← List.mem_iff_get]
  exact Option.mem_toList

/-- The conditions on intervals, critical values and frames: when a colour is given the fold misses
the intervals of the first time over the box and has no critical value in those of the last
time. -/
structure IsFoldModel (D : MovingGrid P k) (μ : ℝ × P → ℝ) (ε : ℝ)
    (F : (Fin 2 → ℝ) × P → Fin 2 → Fin 2 → ℝ) (o : Option (Fin m)) : Prop where
  /-- The sign does not vanish. -/
  ne_zero : ε ≠ 0
  /-- The critical values are smooth along fibres. -/
  smooth : IsSmoothAlongFibres μ univ
  /-- The frames are continuous on the region. -/
  continuousOn_frame : ContinuousOn F {q | foldTimes ε μ q ∈ D.span q.2}
  /-- The frames are independent. -/
  frame_indep : ∀ q, foldTimes ε μ q ∈ D.span q.2 → LinearIndependent ℝ (F q)
  /-- The fold over the box misses the intervals of the first time. -/
  first : o.isSome → ∀ s X j, ![X, μ (X, s)] ∈ D.span s → X ∉ Icc (D.lo 0 j s) (D.hi 0 j s)
  /-- The critical values over the box miss the intervals of the last time. -/
  last : o.isSome → ∀ s X j, ![X, μ (X, s)] ∈ D.span s → deriv (fun x ↦ μ (x, s)) X = 0 →
    μ (X, s) ∉ Icc (D.lo 1 j s) (D.hi 1 j s)

variable {D : MovingGrid P k} {μ : ℝ × P → ℝ} {F : (Fin 2 → ℝ) × P → Fin 2 → Fin 2 → ℝ}
  {o : Option (Fin m)}

/-- The points of the model are smooth along fibres. -/
theorem isSmoothAlongFibres_foldParam (hμ : IsSmoothAlongFibres μ univ) :
    IsSmoothAlongFibres (fun q : (Fin 2 → ℝ) × P ↦
      (Patches.markPoint 0 q.1, foldTimes ε μ q)) univ := by
  let g : (Fin 2 → ℝ) × ℝ → (Fin (2 + 1) → ℝ) × (Fin 2 → ℝ) :=
    fun z ↦ (Patches.markPoint 0 z.1, ![z.1 0, z.2 + ε * z.1 1 ^ 2])
  have hg : ContDiff ℝ ∞ g := by
    have hx : ∀ i : Fin 2, ContDiff ℝ ∞ fun z : (Fin 2 → ℝ) × ℝ ↦ z.1 i := fun i ↦
      (contDiff_apply ℝ ℝ i).comp contDiff_fst
    exact ((Patches.contDiff_markPoint 0).comp contDiff_fst).prodMk
      (contDiff_pi.2 (Fin.forall_fin_two.2
        ⟨hx 0, contDiff_snd.add (contDiff_const.mul ((hx 1).pow 2))⟩))
  exact ((IsSmoothAlongFibres.of_contDiff (P := P) (U := univ) contDiff_id).prodMk
    ((hμ.comp_right isOpen_univ
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)).mono
        fun _ _ ↦ trivial)).comp_contDiff hg isOpen_univ

/-- The times of the model are continuous. -/
theorem continuous_foldTimes (hμ : IsSmoothAlongFibres μ univ) : Continuous (foldTimes ε μ) :=
  continuous_snd.comp (continuousOn_univ.1 (isSmoothAlongFibres_foldParam (ε := ε) hμ).continuousOn)

/-- The derivative of the times of the model. -/
theorem hasFDerivAt_foldTimes (hμ : IsSmoothAlongFibres μ univ) (u : Fin 2 → ℝ) (s : P) :
    HasFDerivAt (fun v ↦ foldTimes ε μ (v, s))
      (ContinuousLinearMap.pi ![ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0,
        deriv (fun x ↦ μ (x, s)) (u 0) • ContinuousLinearMap.proj (R := ℝ) 0 +
          (2 * ε * u 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1]) u := by
  refine hasFDerivAt_pi.2 fun i ↦ ?_
  fin_cases i
  · exact hasFDerivAt_apply 0 u
  · have h₀ : HasFDerivAt (fun x : Fin 2 → ℝ ↦ μ (x 0, s))
        (deriv (fun x ↦ μ (x, s)) (u 0) • ContinuousLinearMap.proj (R := ℝ) 0) u :=
      ((hμ.1 (u 0, s) trivial).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt
        (f := fun x : Fin 2 → ℝ ↦ x 0) u (hasFDerivAt_apply 0 u)
    have h₁ : HasFDerivAt (fun f : Fin 2 → ℝ ↦ f 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) u := hasFDerivAt_apply 1 u
    refine (h₀.add ((h₁.pow 2).const_mul ε)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
    ring

/-- The derivative of the points of the model along the fibre. -/
theorem hasFDerivAt_foldParam (hμ : IsSmoothAlongFibres μ univ) (q : (Fin 2 → ℝ) × P) :
    HasFDerivAt (fun v ↦ (Patches.markPoint 0 v, foldTimes ε μ (v, q.2)))
      ((fderiv ℝ (Patches.markPoint 0) q.1).prod
        (ContinuousLinearMap.pi ![ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0,
          deriv (fun x ↦ μ (x, q.2)) (q.1 0) • ContinuousLinearMap.proj (R := ℝ) 0 +
            (2 * ε * q.1 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1]))
      q.1 :=
  (((Patches.contDiff_markPoint 0).differentiable (by simp)) q.1).hasFDerivAt.prodMk
    (hasFDerivAt_foldTimes hμ q.1 q.2)

namespace IsFoldModel

variable (h : IsFoldModel D μ ε F o)
include h

/-- The region of the model is open. -/
theorem isOpen_dom : IsOpen {q : (Fin 2 → ℝ) × P | foldTimes ε μ q ∈ D.span q.2} := by
  have e : {q : (Fin 2 → ℝ) × P | foldTimes ε μ q ∈ D.span q.2} =
      ⋂ r, {q | foldTimes ε μ q r ∈ Ioo (D.lo r 0 q.2) (D.hi r (Fin.last (k r)) q.2)} :=
    Set.ext fun q ↦ Iff.symm (mem_iInter (s := fun r : Fin 2 ↦ {q : (Fin 2 → ℝ) × P |
      foldTimes ε μ q r ∈ Ioo (D.lo r 0 q.2) (D.hi r (Fin.last (k r)) q.2)}))
  rw [e]
  refine isOpen_iInter_of_finite fun r ↦ ?_
  have hc : Continuous fun q ↦ foldTimes ε μ q r :=
    (continuous_apply r).comp (continuous_foldTimes h.smooth)
  exact (isOpen_lt (((D.lo r 0).continuous).comp continuous_snd) hc).inter
    (isOpen_lt hc (((D.hi r _).continuous).comp continuous_snd))

/-- The patch of a fold model is placed. -/
theorem isPlaced [T2Space P] : (foldPatches D μ ε F o).IsPlaced D where
  isOpen _ := h.isOpen_dom
  smooth _ := (isSmoothAlongFibres_foldParam h.smooth).mono (subset_univ _)
  continuousOn_frame _ := h.continuousOn_frame
  inj {_ i i' _ _} _ _ e :=
    ⟨(subsingleton_toList o).elim i i', (Patches.markPoint_eq_iff.1 (congrArg Prod.fst e)).2⟩
  injective_deriv {i q} _ := by
    intro v w e
    rw [show (foldPatches D μ ε F o).deriv i q = _ from
      (hasFDerivAt_foldParam h.smooth q).fderiv] at e
    exact Patches.injective_fderiv_markPoint 0 q.1 (congrArg Prod.fst e :)
  frame_indep {_ q} hq := h.frame_indep q hq
  mem_span hq := hq
  proper i K hK hKbox := by
    have hc : Continuous fun q : (Fin 2 → ℝ) × P ↦ (foldTimes ε μ q, q.2) :=
      (continuous_foldTimes h.smooth).prodMk continuous_snd
    have hval : Continuous fun y : (Fin 2 → ℝ) × P ↦ |(y.1 1 - μ (y.1 0, y.2)) / ε| := by
      have := continuousOn_univ.1 h.smooth.continuousOn
      fun_prop
    obtain ⟨R, hR⟩ := (hK.image hval).bddAbove
    have he : Continuous fun z : ((Fin 2 → ℝ) × P) × ℝ ↦ (![z.1.1 0, z.2], z.1.2) := by
      have h₀ : Continuous fun z : ((Fin 2 → ℝ) × P) × ℝ ↦ z.1.1 0 :=
        (continuous_apply (0 : Fin 2)).comp (continuous_fst.comp continuous_fst)
      refine (continuous_pi fun j ↦ ?_).prodMk (continuous_snd.comp continuous_fst)
      fin_cases j
      · exact h₀
      · exact (continuous_snd : Continuous fun z : ((Fin 2 → ℝ) × P) × ℝ ↦ z.2)
    refine ((hK.prod (isCompact_Icc (a := -Real.sqrt R) (b := Real.sqrt R))).image he)
      |>.of_isClosed_subset ?_ fun q hq ↦ ⟨((foldTimes ε μ q, q.2), q.1 1), ⟨hq.2, ?_⟩, ?_⟩
    · have e : {q | q ∈ (foldPatches D μ ε F o).dom i ∧
          ((foldPatches D μ ε F o).time i q, q.2) ∈ K} =
            (fun q ↦ (foldTimes ε μ q, q.2)) ⁻¹' K :=
        Set.ext fun q ↦ ⟨fun hq ↦ hq.2, fun hq ↦ ⟨hKbox _ hq, hq⟩⟩
      rw [e]
      exact hK.isClosed.preimage hc
    · have hy : q.1 1 ^ 2 ≤ R := by
        have e : (foldTimes ε μ q 1 - μ (q.1 0, q.2)) / ε = q.1 1 ^ 2 := by
          simp [foldTimes, h.ne_zero]
        have hle := hR ⟨(foldTimes ε μ q, q.2), hq.2, rfl⟩
        change |(foldTimes ε μ q 1 - μ (q.1 0, q.2)) / ε| ≤ R at hle
        rw [e] at hle
        exact (le_abs_self _).trans hle
      exact abs_le.1 (Real.abs_le_sqrt hy)
    · exact Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) rfl
  bounded i := (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 0 + Real.pi)).subset <| by
    rintro _ ⟨q, -, rfl⟩
    rw [mem_closedBall_zero_iff]
    simpa using Patches.norm_markPoint_le 0 q.1
  regular {i q} hq r j hrj w := by
    have hsome : o.isSome := by
      cases o
      · exact i.elim0
      · rfl
    have hder : ∀ v : Fin 2 → ℝ, ((foldPatches D μ ε F o).deriv i q v).2 =
        ![v 0, deriv (fun x ↦ μ (x, q.2)) (q.1 0) * v 0 + 2 * ε * q.1 1 * v 1] := fun v ↦ by
      rw [show (foldPatches D μ ε F o).deriv i q = _ from
        (hasFDerivAt_foldParam h.smooth q).fderiv]
      exact funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
    rcases ne_or_eq (q.1 1) 0 with hY | hY
    · refine ⟨![w 0, (w 1 - deriv (fun x ↦ μ (x, q.2)) (q.1 0) * w 0) / (2 * ε * q.1 1)],
        fun r' _ ↦ ?_⟩
      rw [hder]
      fin_cases r'
      · simp
      · simp [mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero two_ne_zero h.ne_zero) hY)]
    · have ht : ![q.1 0, μ (q.1 0, q.2)] ∈ D.span q.2 := by
        have e : foldTimes ε μ q = ![q.1 0, μ (q.1 0, q.2)] := by simp [foldTimes, hY]
        exact e ▸ hq
      fin_cases r
      · exact absurd hrj (by simpa [Patches.time, foldTimes] using h.first hsome q.2 _ j ht)
      · have hne : deriv (fun x ↦ μ (x, q.2)) (q.1 0) ≠ 0 := fun h₀ ↦
          h.last hsome q.2 _ j ht h₀ (by simpa [Patches.time, foldTimes, hY] using hrj)
        refine ⟨![w 1 / deriv (fun x ↦ μ (x, q.2)) (q.1 0), 0], fun r' hr' ↦ ?_⟩
        obtain rfl : r' = 1 := le_antisymm (Fin.le_last r') hr'
        rw [hder]
        simp [mul_div_cancel₀ _ hne]

variable [T2Space P] {tag : (Fin 2 → ℝ) × P → ℝ × ℝ}
  (ha : ContinuousOn tag {q | foldTimes ε μ q ∈ D.span q.2}) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

/-- The labelled family of a fold model over a simplex of parameters. -/
def labelled : StructuredFamily (fieldStructure labelType) m k a :=
  h.isPlaced.labelled (tag := fun _ ↦ tag) (fun _ ↦ ha) g

/-- The patch parametrises the family. -/
theorem isPatchOf : IsPatchOf (h.labelled ha g).family.total univ
    {q | o.isSome ∧ foldTimes ε μ (q.1, g q.2) ∈ D.span (g q.2)}
    (fun q ↦ (Patches.markPoint 0 q.1, foldTimes ε μ (q.1, g q.2))) := by
  refine ⟨?_, ?_, fun q₁ hq₁ q₂ hq₂ he ↦ ?_, fun q hq ↦ ?_, ?_⟩
  · exact isOpen_const.inter (h.isOpen_dom.preimage
      (continuous_fst.prodMk (g.continuous.comp continuous_snd)))
  · exact ((isSmoothAlongFibres_foldParam h.smooth).pullback g.continuous).mono
      fun _ _ ↦ trivial
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 he
    exact Prod.ext (Patches.markPoint_eq_iff.1 (congrArg Prod.fst h₁)).2 h₂
  · obtain ⟨i, -⟩ : ∃ i, o.toList.get i = o.get hq.1 :=
      (exists_get_toList_iff o _).2 (Option.some_get hq.1).symm
    exact h.isPlaced.injective_deriv (i := i) (q := (q.1, g q.2)) hq.2
  · ext p
    refine Iff.trans ?_ (and_iff_right (mem_univ p)).symm
    refine Iff.trans ?_ (h.isPlaced.mem_total_family_iff g p).symm
    constructor
    · rintro ⟨⟨u, s⟩, hq, rfl⟩
      obtain ⟨i, -⟩ : ∃ i, o.toList.get i = o.get hq.1 :=
        (exists_get_toList_iff o _).2 (Option.some_get hq.1).symm
      simp only [inclPoint_eq]
      exact ⟨i, u, hq.2, rfl⟩
    · rintro ⟨i, u, hu, he⟩
      refine ⟨(u, p.2), ⟨?_, hu⟩, ?_⟩
      · cases o
        · exact i.elim0
        · rfl
      · simp only [inclPoint_eq]
        exact Prod.ext he rfl

/-- The value of the family at a point of the patch. -/
theorem value_eq {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hs : o.isSome)
    (hq : foldTimes ε μ (q.1, g q.2) ∈ D.span (g q.2))
    (hp : inclPoint 3 ((Patches.markPoint 0 q.1, foldTimes ε μ (q.1, g q.2)), q.2) ∈
      (h.labelled ha g).family.total) :
    value (h.labelled ha g) ⟨_, hp⟩ =
      ((fun j ↦ inclLinear 2 3 (fibreDeriv (fun q ↦ (Patches.markPoint 0 q.1,
          foldTimes ε μ (q.1, g q.2))) q (F (q.1, g q.2) j))), tag (q.1, g q.2)) := by
  obtain ⟨i, -⟩ : ∃ i, o.toList.get i = o.get hs :=
    (exists_get_toList_iff o _).2 (Option.some_get hs).symm
  have e₂ : ∀ z : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) × Canon.TopologicalSimplex a.len,
      (inclPoint 3 z).2 = z.2 := fun z ↦ by rw [inclPoint_eq]
  refine (h.isPlaced.value_labelled (tag := fun _ ↦ tag) (fun _ ↦ ha) g ⟨_, hp⟩
    (i := i) (u := q.1) ?_ ?_).trans ?_
  · show foldTimes ε μ (q.1, g (inclPoint 3 _).2) ∈ D.span (g (inclPoint 3 _).2)
    rw [e₂]
    exact hq
  · show _ = (inclPoint 3 _).1
    rw [e₂, inclPoint_eq]
    rfl
  · rw [e₂]
    rfl

/-- **A fold model with aligned frames and labels has the form of a birth.** -/
theorem isBirthForm (hμ : ∀ s, HasPositiveThird fun x ↦ μ (x, s))
    (hal : ∀ q, foldTimes ε μ q ∈ D.span q.2 →
      IsAligned ε (iteratedDeriv 2 (fun x ↦ μ (x, q.2)) (q.1 0)) (F q) (tag q)) :
    IsBirthForm ε (h.labelled ha g) univ :=
  ⟨3, _, _, fun q : ℝ × Canon.TopologicalSimplex a.len ↦ μ (q.1, g q.2), h.isPatchOf ha g,
    (h.smooth.pullback g.continuous).mono fun _ _ ↦ trivial, fun s ↦ hμ (g s),
    fun _ _ ↦ ⟨rfl, rfl⟩, fun q hq hp ↦
      let hv := h.value_eq ha g hq.1 hq.2 hp
      ⟨F (q.1, g q.2), fun j ↦ congrFun (congrArg Prod.fst hv) j,
        (congrArg Prod.snd hv).symm ▸ hal (q.1, g q.2) hq.2⟩⟩

/-- **The critical data of a fold model are those of its fold over the box.** -/
theorem hasCriticalPointsIn {Q : CriticalData → Prop} (hQ : IsKernelDetermined Q)
    (hdet : ∀ q, foldTimes ε μ q ∈ D.span q.2 → Sites.frameDet (F q) ≠ 0)
    (hJ : o.isSome → ∀ t X, ![X, μ (X, g t)] ∈ D.span (g t) →
      deriv (fun x ↦ μ (x, g t)) X = 0 → ∀ J, IsFoldData ε (iteratedDeriv 2 (fun x ↦ μ (x, g t)) X)
        (iteratedDeriv 3 (fun x ↦ μ (x, g t)) X) (F (![X, 0], g t)) (tag (![X, 0], g t)) J → Q J) :
    HasCriticalPointsIn Q (h.labelled ha g) := by
  intro p C hC hcrit
  have hP := h.isPatchOf ha g
  obtain ⟨q, hq, hqp⟩ : p.1 ∈ (fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len ↦
      inclPoint 3 ((Patches.markPoint 0 q.1,
      foldTimes ε μ (q.1, g q.2)), q.2)) '' {q | o.isSome ∧
        foldTimes ε μ (q.1, g q.2) ∈ D.span (g q.2)} := by
    rw [hP.image_eq]
    exact ⟨mem_univ _, p.2⟩
  have hv : value (h.labelled ha g) p = _ :=
    (congrArg (value (h.labelled ha g)) (Subtype.ext hqp.symm)).trans
      (h.value_eq ha g hq.1 hq.2 (hP.mem_inter hq).2)
  obtain ⟨hz, hdata⟩ := hP.fold_criticalData h.ne_zero
    ((h.smooth.pullback g.continuous).mono fun _ _ ↦ trivial)
    (fun _ _ ↦ ⟨by simp [foldTimes], by simp [foldTimes]⟩) hq hqp.symm
    (fun j ↦ by rw [hv]) (hdet (q.1, g q.2) hq.2) hC hcrit
  have e : q.1 = ![q.1 0, 0] := funext (Fin.forall_fin_two.2 ⟨rfl, hz.1⟩)
  refine hdata hQ fun J hJ' ↦ hJ hq.1 q.2 (q.1 0) ?_ hz.2 J ?_
  · have ht : foldTimes ε μ (q.1, g q.2) = ![q.1 0, μ (q.1 0, g q.2)] := by simp [foldTimes, hz.1]
    exact ht ▸ hq.2
  · rw [hv] at hJ'
    rw [← e]
    exact hJ'

/-- A fold model reindexed in colours and vertices is one. -/
theorem reindex_labelled {k' : Fin 2 → ℕ} {m' : ℕ} (φ : Fin m → Option (Fin m'))
    (θ : ∀ r, Fin (k' r + 1) →o Fin (k r + 1))
    (h' : IsFoldModel (D.reindex θ) μ ε F (o.bind φ)) :
    (h.labelled ha g).reindex φ θ (𝟙 a) =
      h'.labelled (ha.mono fun q hq ↦ D.span_reindex_subset θ q.2 hq) g := by
  have hid : ∀ p : Point 2 a.len, (p.1, Canon.TopologicalSimplex.map (𝟙 a) p.2) = p := fun p ↦
    Prod.ext rfl (by simp [Canon.TopologicalSimplex.map_id])
  have hI : (D.reindex θ).grid g = (D.grid g).reindex θ (𝟙 a) := funext fun r ↦ by
    refine IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_)
    all_goals simp [IntervalGrid.reindex, IntervalFamily.reindex, MovingGrid.reindex,
      Canon.TopologicalSimplex.map_id]
  refine h'.isPlaced.eq_labelled (tag := fun _ ↦ tag) _ g hI.symm
    (fun β ↦ Set.ext fun p ↦ ?_) fun i u p hu he ↦ ?_
  · refine Iff.trans ?_ ((foldPatches (D.reindex θ) μ ε F (o.bind φ)).mem_piece_iff g _ p).symm
    show (timeParam p ∈ ((D.grid g).reindex θ (𝟙 a)).box ∧ ∃ β', φ β' = some β ∧
      (p.1, Canon.TopologicalSimplex.map (𝟙 a) p.2) ∈
        (foldPatches D μ ε F o).piece g fun i ↦ o.toList.get i = β') ↔ _
    rw [← hI, hid]
    constructor
    · rintro ⟨hbox, β', hβ, hp⟩
      obtain ⟨i, u, hi, hu, he⟩ := ((foldPatches D μ ε F o).mem_piece_iff g _ p).1 hp
      have hsome : o.bind φ = some β := by
        rw [(exists_get_toList_iff o β').1 ⟨i, hi⟩]
        exact hβ
      obtain ⟨i', hi'⟩ := (exists_get_toList_iff _ β).2 hsome
      refine ⟨i', u, hi', ?_, he⟩
      have := ((D.reindex θ).mem_box_grid g).1 hbox
      rw [timeParam, ← he] at this
      exact this
    · rintro ⟨i', u, hi', hu, he⟩
      obtain ⟨β', hβ', hβ⟩ :=
        Option.bind_eq_some_iff.1 ((exists_get_toList_iff _ β).1 ⟨i', hi'⟩)
      obtain ⟨i, hi⟩ := (exists_get_toList_iff o β').2 hβ'
      refine ⟨((D.reindex θ).mem_box_grid g).2 ?_, β', hβ,
        ((foldPatches D μ ε F o).mem_piece_iff g _ p).2
          ⟨i, u, hi, D.span_reindex_subset θ _ hu, he⟩⟩
      rw [timeParam, ← he]
      exact hu
  · obtain ⟨i₀, u₀, hu₀, he₀⟩ := (h.isPlaced.mem_total_family_iff g
      (Opens.basePoint (h.labelled ha g) φ θ (𝟙 a) p).1).1
      (Opens.basePoint (h.labelled ha g) φ θ (𝟙 a) p).2
    refine (h.isPlaced.value_labelled (tag := fun _ ↦ tag) (fun _ ↦ ha) g
      (Opens.basePoint (h.labelled ha g) φ θ (𝟙 a) p) hu₀ he₀).trans ?_
    have hb : (Opens.basePoint (h.labelled ha g) φ θ (𝟙 a) p).1 = p.1 := hid p.1
    rw [hb] at hu₀ he₀ ⊢
    obtain rfl : u₀ = u := by
      have e : Patches.markPoint 0 u₀ = Patches.markPoint 0 u :=
        congrArg Prod.fst (LeftInverse.injective projLinear_inclLinear
          (he₀.trans he.symm) : (foldPatches D μ ε F o).param i₀ (u₀, g p.1.2) =
            (foldPatches (D.reindex θ) μ ε F (o.bind φ)).param i (u, g p.1.2))
      exact (Patches.markPoint_eq_iff.1 e).2
    rfl

/-- Fold models which agree along two simplices of parameters, the critical values over the
first times of the box only, give the same family. -/
theorem labelled_congr_on {P' : Type} [TopologicalSpace P'] [T2Space P'] {D' : MovingGrid P' k}
    {μ' : ℝ × P' → ℝ} {F' : (Fin 2 → ℝ) × P' → Fin 2 → Fin 2 → ℝ} {o' : Option (Fin m)}
    (h' : IsFoldModel D' μ' ε F' o') {tag' : (Fin 2 → ℝ) × P' → ℝ × ℝ}
    (ha' : ContinuousOn tag' {q | foldTimes ε μ' q ∈ D'.span q.2})
    (g' : C(Canon.TopologicalSimplex a.len, P')) (ho : o = o') (hI : D.grid g = D'.grid g')
    (hμ : ∀ s, ∀ x ∈ Ioo (D.lo 0 0 (g s)) (D.hi 0 (Fin.last _) (g s)),
      μ' (x, g' s) = μ (x, g s))
    (hF : ∀ u s, foldTimes ε μ (u, g s) ∈ D.span (g s) →
      F' (u, g' s) = F (u, g s) ∧ tag' (u, g' s) = tag (u, g s)) :
    h.labelled ha g = h'.labelled ha' g' := by
  subst ho
  have ht : ∀ u s, u 0 ∈ Ioo (D.lo 0 0 (g s)) (D.hi 0 (Fin.last _) (g s)) →
      foldTimes ε μ' (u, g' s) = foldTimes ε μ (u, g s) := fun u s hu ↦ by
    simp [foldTimes, hμ s (u 0) hu]
  have hspan : ∀ s, D'.span (g' s) = D.span (g s) := fun s ↦ Set.ext fun t ↦ by
    rw [← D'.mem_box_grid (q := (t, s)) g', ← D.mem_box_grid (q := (t, s)) g, hI]
  have h₀ : ∀ u s, foldTimes ε μ (u, g s) ∈ D.span (g s) →
      u 0 ∈ Ioo (D.lo 0 0 (g s)) (D.hi 0 (Fin.last _) (g s)) := fun u s hu ↦ by
    simpa [foldTimes] using hu 0
  refine h.isPlaced.labelled_congr_point (fun _ ↦ ha) g h'.isPlaced (fun _ ↦ ha') g'
    (Equiv.refl _) (fun _ ↦ rfl) (fun _ u s ↦ ?_) hI (fun i u s hu ↦ ?_)
    (fun _ u s hu ↦ (hF u s hu).1) fun _ u s hu ↦ (hF u s hu).2
  · show foldTimes ε μ' (u, g' s) ∈ D'.span (g' s) ↔ foldTimes ε μ (u, g s) ∈ D.span (g s)
    rw [hspan]
    constructor <;> intro hu
    · rwa [← ht u s (by simpa [foldTimes] using hu 0)]
    · rwa [ht u s (h₀ u s hu)]
  · show inclLinear 2 3 (_, foldTimes ε μ' (u, g' s)) = inclLinear 2 3 (_, foldTimes ε μ (u, g s))
    rw [ht u s (h₀ u s hu)]

/-- Fold models which agree along two simplices of parameters give the same family. -/
theorem labelled_congr {P' : Type} [TopologicalSpace P'] [T2Space P'] {D' : MovingGrid P' k}
    {μ' : ℝ × P' → ℝ} {F' : (Fin 2 → ℝ) × P' → Fin 2 → Fin 2 → ℝ} {o' : Option (Fin m)}
    (h' : IsFoldModel D' μ' ε F' o') {tag' : (Fin 2 → ℝ) × P' → ℝ × ℝ}
    (ha' : ContinuousOn tag' {q | foldTimes ε μ' q ∈ D'.span q.2})
    (g' : C(Canon.TopologicalSimplex a.len, P')) (ho : o = o') (hI : D.grid g = D'.grid g')
    (hμ : ∀ x s, μ' (x, g' s) = μ (x, g s))
    (hF : ∀ u s, foldTimes ε μ (u, g s) ∈ D.span (g s) →
      F' (u, g' s) = F (u, g s) ∧ tag' (u, g' s) = tag (u, g s)) :
    h.labelled ha g = h'.labelled ha' g' :=
  h.labelled_congr_on ha g h' ha' g' ho hI (fun s x _ ↦ hμ x s) hF

end IsFoldModel

end Sites

end CobordismLow
