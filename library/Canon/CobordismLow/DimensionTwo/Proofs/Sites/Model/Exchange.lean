import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalOpen
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Aligned
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Labelled
import Canon.Lemmas.CobordismLow.Sites.ExchangeTime

/-!
# The saddle passing a cusp

The member with coordinates `(x, y)` and times `(x, x y + r y ^ 3 + s y ^ 2)` has one critical
point of the last time, a saddle, at the origin.  With the covector `x - 3 y` as label it is a
framed saddle for `s` between `-1` and `1` and every frame.

## Main definitions

* `CobordismLow.Sites.Exchange.patches`: the patches of regions of the member over a grid.
* `CobordismLow.Sites.Exchange.boxGrid`: the grids.

## Main results

* `CobordismLow.Sites.Exchange.IsAdmissible.isPlaced`: the patches are placed.
* `CobordismLow.Sites.Exchange.IsAdmissible.hasCriticalPointsIn`: the saddles are framed.
* `CobordismLow.Sites.Exchange.IsAdmissible.reindex_labelled`: faces and relabellings.
-/

open CategoryTheory Simplicial Set Filter Topology Function Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.DimensionTwo.Framed
open scoped ContDiff

noncomputable section

namespace CobordismLow.Sites.Exchange

variable {P : Type} [TopologicalSpace P] (r s : C(P, ℝ)) (M : C(P, Fin 2 → Fin 2 → ℝ))

/-- The times of a point of the member. -/
def times (q : (Fin 2 → ℝ) × P) : Fin 2 → ℝ :=
  ![q.1 0, time (r q.2) (s q.2) (q.1 0) (q.1 1)]

/-- The points of regions of the member over the span of a grid, with constant frames of the
domain. -/
abbrev patches {k : Fin 2 → ℕ} (D : MovingGrid P k) {num m : ℕ}
    (R : Fin num → Set ((Fin 2 → ℝ) × P)) (label : Fin num → Fin m) : Patches P 2 m where
  num := num
  coords := 1
  label := label
  dom i := {q | times r s q ∈ D.span q.2} ∩ R i
  param _ q := (fun _ ↦ q.1 1, times r s q)
  frame _ q := M q.2

/-- The label: the values of the covector `x - 3 y` on the frame. -/
def tag (q : (Fin 2 → ℝ) × P) : ℝ × ℝ :=
  (M q.2 0 0 - 3 * M q.2 0 1, M q.2 1 0 - 3 * M q.2 1 1)

/-- The label is continuous. -/
theorem continuous_tag : Continuous (tag M) := by
  have h : ∀ i j, Continuous fun q : (Fin 2 → ℝ) × P ↦ M q.2 i j := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp (M.continuous.comp continuous_snd))
  exact ((h 0 0).sub (continuous_const.mul (h 0 1))).prodMk
    ((h 1 0).sub (continuous_const.mul (h 1 1)))

/-- The derivative of the last time. -/
def slope (a b : ℝ) (u : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (u 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
    slopeY a b (u 0) (u 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1

/-- The last time has that derivative. -/
theorem hasFDerivAt_time (a b : ℝ) (u : Fin 2 → ℝ) :
    HasFDerivAt (fun v : Fin 2 → ℝ ↦ time a b (v 0) (v 1)) (slope a b u) u := by
  have h₀ : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) u := hasFDerivAt_apply 0 u
  have h₁ : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) u := hasFDerivAt_apply 1 u
  refine (((h₀.mul h₁).add ((h₁.pow 3).const_mul a)).add
    ((h₁.pow 2).const_mul b)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [slope, slopeY]
  ring

/-- The second derivative of the last time at the origin. -/
theorem fderiv_fderiv_time (a b : ℝ) (v w : Fin 2 → ℝ) :
    fderiv ℝ (fderiv ℝ fun u : Fin 2 → ℝ ↦ time a b (u 0) (u 1)) 0 v w =
      v 1 * w 0 + (v 0 + 2 * b * v 1) * w 1 := by
  have he : (fderiv ℝ fun u : Fin 2 → ℝ ↦ time a b (u 0) (u 1)) = slope a b :=
    funext fun u ↦ (hasFDerivAt_time a b u).fderiv
  let p : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have h₀ : HasFDerivAt (fun u : Fin 2 → ℝ ↦ u 0) (p 0) 0 := hasFDerivAt_apply 0 _
  have h₁ : HasFDerivAt (fun u : Fin 2 → ℝ ↦ u 1) (p 1) 0 := hasFDerivAt_apply 1 _
  have h₂ : HasFDerivAt (fun u : Fin 2 → ℝ ↦ slopeY a b (u 0) (u 1))
      (p 0 + (2 * b) • p 1) 0 := by
    refine ((h₀.add ((h₁.pow 2).const_mul (3 * a))).add
      (h₁.const_mul (2 * b))).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    simp
  have h : HasFDerivAt (slope a b)
      ((p 1).smulRight (p 0) + (p 0 + (2 * b) • p 1).smulRight (p 1)) 0 :=
    (h₁.smul_const (p 0)).add (h₂.smul_const (p 1))
  rw [he, h.fderiv]
  simp [p]

/-- The times are continuous. -/
theorem continuous_times : Continuous (times r s) := by
  refine continuous_pi fun i ↦ ?_
  have hx : Continuous fun q : (Fin 2 → ℝ) × P ↦ q.1 0 := (continuous_apply 0).comp continuous_fst
  have hy : Continuous fun q : (Fin 2 → ℝ) × P ↦ q.1 1 := (continuous_apply 1).comp continuous_fst
  fin_cases i
  · exact hx
  · exact ((hx.mul hy).add ((r.continuous.comp continuous_snd).mul (hy.pow 3))).add
      ((s.continuous.comp continuous_snd).mul (hy.pow 2))

variable {k : Fin 2 → ℕ} {D : MovingGrid P k} {num m : ℕ} {R : Fin num → Set ((Fin 2 → ℝ) × P)}
  {label : Fin num → Fin m}

/-- The patches are smooth along fibres. -/
theorem isSmoothAlongFibres_param (i : Fin num) :
    IsSmoothAlongFibres ((patches r s M D R label).param i) univ := by
  let g : (Fin 2 → ℝ) × (ℝ × ℝ) → (Fin 1 → ℝ) × (Fin 2 → ℝ) := fun z ↦
    (fun _ ↦ z.1 1, ![z.1 0, time z.2.1 z.2.2 (z.1 0) (z.1 1)])
  have hg : ContDiff ℝ ∞ g := by
    refine (contDiff_pi.2 fun _ ↦ (contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_fst).prodMk
      (contDiff_pi.2 fun i ↦ ?_)
    have hx : ContDiff ℝ ∞ fun z : (Fin 2 → ℝ) × (ℝ × ℝ) ↦ z.1 0 :=
      (contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_fst
    have hy : ContDiff ℝ ∞ fun z : (Fin 2 → ℝ) × (ℝ × ℝ) ↦ z.1 1 :=
      (contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_fst
    fin_cases i
    · exact hx
    · exact ((hx.mul hy).add ((contDiff_fst.comp contDiff_snd).mul (hy.pow 3))).add
        ((contDiff_snd.comp contDiff_snd).mul (hy.pow 2))
  exact IsSmoothAlongFibres.of_contDiff_param hg (r.continuous.prodMk s.continuous) univ

/-- The derivative of a patch. -/
theorem deriv_patches (i : Fin num) (q : (Fin 2 → ℝ) × P) (v : Fin 2 → ℝ) :
    (patches r s M D R label).deriv i q v =
      (fun _ ↦ v 1, ![v 0, slope (r q.2) (s q.2) q.1 v]) := by
  let p : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have h : HasFDerivAt (fun u : Fin 2 → ℝ ↦ (patches r s M D R label).param i (u, q.2))
      ((ContinuousLinearMap.pi fun _ : Fin 1 ↦ p 1).prod
        (ContinuousLinearMap.pi ![p 0, slope (r q.2) (s q.2) q.1])) q.1 := by
    refine (hasFDerivAt_pi.2 fun _ ↦ hasFDerivAt_apply (1 : Fin 2) q.1).prodMk
      (hasFDerivAt_pi.2 fun j ↦ ?_)
    fin_cases j
    · exact hasFDerivAt_apply (0 : Fin 2) q.1
    · exact hasFDerivAt_time (r q.2) (s q.2) q.1
  show fibreDeriv ((patches r s M D R label).param i) q v = _
  rw [show fibreDeriv ((patches r s M D R label).param i) q = _ from h.fderiv]
  exact Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- Regions of the member which lie in a grid as a family of saddles: open, disjoint, of bounded
height and closed over the span, without fold points over the intervals of direction zero, and
with these intervals and, where the saddle is in a region, those of direction one away from the
saddle. -/
structure IsAdmissible (D : MovingGrid P k) (R : Fin num → Set ((Fin 2 → ℝ) × P)) : Prop where
  /-- The frames are independent. -/
  frame_indep : ∀ p, LinearIndependent ℝ (M p)
  /-- The regions are open. -/
  isOpen : ∀ i, IsOpen (R i)
  /-- The regions are disjoint. -/
  eq_of_mem : ∀ {q i i'}, q ∈ R i → q ∈ R i' → i = i'
  /-- The regions are closed over the span. -/
  mem_of_closure : ∀ {q i}, q ∈ closure (R i) → times r s q ∈ D.span q.2 → q ∈ R i
  /-- The height is bounded. -/
  abs_le : ∀ {q i}, q ∈ R i → times r s q ∈ D.span q.2 → |q.1 1| ≤ 3
  /-- No fold point lies over an interval of direction zero. -/
  slopeY_ne_zero : ∀ {q i}, q ∈ R i → times r s q ∈ D.span q.2 →
    ∀ j, q.1 0 ∈ Icc (D.lo 0 j q.2) (D.hi 0 j q.2) →
      slopeY (r q.2) (s q.2) (q.1 0) (q.1 1) ≠ 0
  /-- Where the saddle is in a region, its level lies over no interval of direction one. -/
  zero_notMem : ∀ p i, times r s (0, p) ∈ D.span p → ((0 : Fin 2 → ℝ), p) ∈ R i →
    ∀ j, (0 : ℝ) ∉ Icc (D.lo 1 j p) (D.hi 1 j p)

variable {r s M}

/-- A point where the last time is critical is the origin. -/
theorem eq_zero_of_slope_eq_zero {a b : ℝ} {u : Fin 2 → ℝ} (h : slope a b u = 0) : u = 0 := by
  have h₁ : u 1 = 0 := by simpa [slope] using DFunLike.congr_fun h (Pi.single 0 1)
  have h₂ : slopeY a b (u 0) 0 = 0 := by
    simpa [slope, h₁] using DFunLike.congr_fun h (Pi.single 1 1)
  exact funext (Fin.forall_fin_two.2 ⟨eq_zero_of_slopeY_eq_zero h₂, h₁⟩)

/-- Admissible regions give placed patches. -/
theorem IsAdmissible.isPlaced [T2Space P] (h : IsAdmissible r s M D R) :
    (patches r s M D R label).IsPlaced D where
  isOpen i := by
    refine IsOpen.inter ?_ (h.isOpen i)
    rw [show {q | times r s q ∈ D.span q.2} = ⋂ j : Fin 2,
      {q | D.lo j 0 q.2 < times r s q j} ∩ {q | times r s q j < D.hi j (Fin.last _) q.2} by
        ext q; simp [MovingGrid.span]]
    refine isOpen_iInter_of_finite fun j ↦ ?_
    exact (isOpen_lt ((D.lo j 0).continuous.comp continuous_snd)
      ((continuous_apply j).comp (continuous_times r s))).inter
      (isOpen_lt ((continuous_apply j).comp (continuous_times r s))
        ((D.hi j (Fin.last _)).continuous.comp continuous_snd))
  smooth i := (isSmoothAlongFibres_param r s M i).mono (subset_univ _)
  continuousOn_frame _ := (M.continuous.comp continuous_snd).continuousOn
  inj {p i i' u u'} hu hu' e := by
    have hy : u 1 = u' 1 := congrFun (congrArg Prod.fst e) (0 : Fin 1)
    have hx : u 0 = u' 0 := congrFun (congrArg Prod.snd e) (0 : Fin 2)
    obtain rfl : u = u' := funext (Fin.forall_fin_two.2 ⟨hx, hy⟩)
    exact ⟨h.eq_of_mem hu.2 hu'.2, rfl⟩
  injective_deriv {i q} _ v w e := by
    rw [deriv_patches, deriv_patches, Prod.mk.injEq] at e
    exact funext (Fin.forall_fin_two.2
      ⟨congrFun e.2 (0 : Fin 2), congrFun e.1 (0 : Fin 1)⟩)
  frame_indep _ := h.frame_indep _
  mem_span hq := hq.1
  proper i K hK hKD := by
    let g : ((Fin 2 → ℝ) × P) × ℝ → (Fin 2 → ℝ) × P := fun z ↦ (![z.1.1 0, z.2], z.1.2)
    have hg : Continuous g := by fun_prop
    have hC : IsCompact (g '' K ×ˢ Icc (-3 : ℝ) 3) := (hK.prod isCompact_Icc).image hg
    have hτ : Continuous fun q : (Fin 2 → ℝ) × P ↦ (times r s q, q.2) :=
      (continuous_times r s).prodMk continuous_snd
    have he : {q | q ∈ (patches r s M D R label).dom i ∧
        ((patches r s M D R label).time i q, q.2) ∈ K} =
        (g '' K ×ˢ Icc (-3 : ℝ) 3) ∩
          ((fun q ↦ (times r s q, q.2)) ⁻¹' K ∩ closure (R i)) := by
      ext q
      refine ⟨fun ⟨⟨hq, hqR⟩, hqK⟩ ↦ ⟨⟨((times r s q, q.2), q.1 1),
        ⟨hqK, _root_.abs_le.1 (h.abs_le hqR hq)⟩, ?_⟩, hqK, subset_closure hqR⟩,
        fun ⟨_, hqK, hqR⟩ ↦ ⟨⟨hKD _ hqK, h.mem_of_closure hqR (hKD _ hqK)⟩, hqK⟩⟩
      exact Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) rfl
    rw [he]
    exact hC.inter_right ((hK.isClosed.preimage hτ).inter isClosed_closure)
  bounded i := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := 3)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    exact fun _ ↦ h.abs_le hq.2 hq.1
  regular {i q} hq := by
    intro d j hd w
    rcases Fin.eq_zero_or_eq_succ d with rfl | ⟨d, rfl⟩
    · refine ⟨![w 0, (w 1 - q.1 1 * w 0) / slopeY (r q.2) (s q.2) (q.1 0) (q.1 1)],
        fun d' _ ↦ ?_⟩
      rw [deriv_patches]
      fin_cases d'
      · simp
      · simp [slope, mul_div_cancel₀ _ (h.slopeY_ne_zero hq.2 hq.1 j hd)]
    · obtain rfl : d = 0 := Subsingleton.elim _ _
      obtain ⟨v, hv⟩ : ∃ v, slope (r q.2) (s q.2) q.1 v ≠ 0 := by
        by_contra! hc
        have h0 := eq_zero_of_slope_eq_zero (ContinuousLinearMap.ext hc)
        have hq₀ : q = (0, q.2) := Prod.ext h0 rfl
        refine h.zero_notMem q.2 i (hq₀ ▸ hq.1) (hq₀ ▸ hq.2) j ?_
        have ht : times r s q (Fin.succ 0) = 0 := by simp [times, time, h0]
        exact ht ▸ hd
      refine ⟨(w 1 / slope (r q.2) (s q.2) q.1 v) • v, fun d' hd' ↦ ?_⟩
      obtain rfl : d' = 1 := le_antisymm (Fin.le_last d') hd'
      rw [map_smul, deriv_patches]
      simp [hv]

variable {a : SimplexCategory}

/-- The covector of the label vanishes on no vector of the closed negative cone of a saddle. -/
theorem label_ne_zero {b : ℝ} (hb : |b| ≤ 1) {w : Fin 2 → ℝ} (hw : w ≠ 0)
    (hneg : 2 * w 0 * w 1 + 2 * b * w 1 ^ 2 ≤ 0) : w 0 - 3 * w 1 ≠ 0 := fun hc ↦ by
  have h₀ : w 0 = 3 * w 1 := by linarith
  have h₁ : w 1 ^ 2 ≤ 0 := by
    rw [h₀] at hneg
    nlinarith [(abs_le.1 hb).1, sq_nonneg (w 1)]
  have h₂ : w 1 = 0 := eq_zero_of_pow_eq_zero (le_antisymm h₁ (sq_nonneg _))
  exact hw (funext (Fin.forall_fin_two.2 ⟨by simp [h₀, h₂], h₂⟩))

/-- Data with the Hessian of the member at the origin and the label in an independent frame are
those of a saddle. -/
theorem isSaddle {b : ℝ} (hb : |b| ≤ 1) {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v)
    {J : CriticalData}
    (hH : ∀ i j, J.hessian (if i = (0 : Fin 2) then (1, 0) else (0, 1))
      (if j = (0 : Fin 2) then (1, 0) else (0, 1)) =
        v i 1 * v j 0 + (v i 0 + 2 * b * v i 1) * v j 1)
    (hl : J.label = (v 0 0 - 3 * v 0 1, v 1 0 - 3 * v 1 1)) : J.IsSaddle := by
  have hd := frameDet_ne_zero hv
  have hxx : J.hessXX = v 0 1 * v 0 0 + (v 0 0 + 2 * b * v 0 1) * v 0 1 := by
    simpa [CriticalData.hessXX] using hH 0 0
  have hxv : J.hessXV = v 0 1 * v 1 0 + (v 0 0 + 2 * b * v 0 1) * v 1 1 := by
    simpa [CriticalData.hessXV] using hH 0 1
  have hvv : J.hessVV = v 1 1 * v 1 0 + (v 1 0 + 2 * b * v 1 1) * v 1 1 := by
    simpa [CriticalData.hessVV] using hH 1 1
  have hdet : J.det = -(v 0 0 * v 1 1 - v 0 1 * v 1 0) ^ 2 := by
    rw [CriticalData.det, hxx, hxv, hvv]
    ring
  refine ⟨by rw [hdet]; exact neg_neg_of_pos (lt_of_le_of_ne (sq_nonneg _)
    (Ne.symm (pow_ne_zero 2 hd))), ?_⟩
  rcases le_or_gt J.hessVV 0 with hv₁ | hv₁
  · refine Or.inl ⟨hv₁, ?_⟩
    rw [hl]
    exact label_ne_zero hb (hv.ne_zero 1) (by rw [hvv] at hv₁; linarith)
  · refine Or.inr ⟨hv₁, ?_⟩
    set u : Fin 2 → ℝ := J.hessVV • v 0 + (-J.hessXV) • v 1
    have hu : u ≠ 0 := fun hc ↦ by
      have := Fintype.linearIndependent_iff.1 hv ![J.hessVV, -J.hessXV]
        ((Fin.sum_univ_two _).trans hc) 0
      simp at this
      linarith
    have hneg : 2 * u 0 * u 1 + 2 * b * u 1 ^ 2 = J.hessVV * J.det := by
      rw [CriticalData.det, hxx, hxv, hvv]
      simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvv, hxv]
      ring
    have hlabel : J.normalLabel = u 0 - 3 * u 1 := by
      rw [CriticalData.normalLabel, hl]
      simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hlabel]
    exact label_ne_zero hb hu
      (hneg ▸ mul_nonpos_of_nonneg_of_nonpos hv₁.le
        (by rw [hdet]; exact neg_nonpos.2 (sq_nonneg _)))

/-- The labelled family of admissible regions. -/
def IsAdmissible.labelled [T2Space P] (h : IsAdmissible r s M D R) (label : Fin num → Fin m)
    (g : C(Canon.TopologicalSimplex a.len, P)) :
    StructuredFamily (fieldStructure labelType) m k a :=
  (h.isPlaced (label := label)).labelled (tag := fun _ ↦ tag M)
    (fun _ ↦ (continuous_tag M).continuousOn) g

/-- **The critical points of admissible regions have any data which framed saddles have wherever
the origin is in a region over the box, so none when it is in none.** -/
theorem IsAdmissible.hasCriticalPointsIn [T2Space P] (h : IsAdmissible r s M D R)
    (g : C(Canon.TopologicalSimplex a.len, P)) {Q : CriticalData → Prop}
    (hQ : ∀ p i, times r s (0, p) ∈ D.span p → ((0 : Fin 2 → ℝ), p) ∈ R i →
      |s p| ≤ 1 ∧ ∀ J, CriticalData.IsSaddle J → Q J) :
    HasCriticalPointsIn Q (h.labelled label g) := by
  intro p c hc hcrit
  obtain ⟨i, u, hu, he⟩ := ((h.isPlaced (label := label)).mem_total_family_iff g p.1).1 p.2
  rw [show value (h.labelled label g) p = _ from
    (h.isPlaced (label := label)).value_labelled (tag := fun _ ↦ tag M)
      (fun _ ↦ (continuous_tag M).continuousOn) g p hu he] at hc ⊢
  set A := patches r s M D R label
  set t₀ := g p.1.2
  let L : (Fin 1 → ℝ) × (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
    ContinuousLinearMap.pi ![
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 2 → ℝ)),
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 2 → ℝ))]
  let ψ : ℝ × ℝ → Fin 2 → ℝ := fun ξ ↦ L (projLinear 2 1 (c ξ))
  have hL : ∀ v : Fin 2 → ℝ, L ((fun _ ↦ v 1), ![v 0, 0]) = v := fun v ↦
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have hψ₀ : ψ 0 = u := by
    show L (projLinear 2 1 (c 0)) = u
    rw [hc.apply_zero, ← he, Patches.point, projLinear_inclLinear]
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have hd := L.hasFDerivAt.comp (0 : ℝ × ℝ) (hc.hasFDerivAt_projLinear 1)
  have hψd : ∀ w : ℝ × ℝ, fderiv ℝ ψ 0 w = w.1 • M t₀ 0 + w.2 • M t₀ 1 := fun w ↦ by
    rw [show fderiv ℝ ψ 0 = _ from hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', map_add,
      ContinuousLinearMap.coe_snd', map_smul, projLinear_inclLinear]
    congr 1 <;> congr 1 <;> rw [deriv_patches] <;>
      exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  let T : (Fin 2 → ℝ) → ℝ := fun v ↦ time (r t₀) (s t₀) (v 0) (v 1)
  have hev : (fun ξ ↦ (c ξ).2 1) =ᶠ[𝓝 0] T ∘ ψ := by
    filter_upwards [hc.eventually_mem] with ξ hξ
    obtain ⟨i', u', -, he'⟩ :=
      ((h.isPlaced (label := label)).mem_total_family_iff g (c ξ, p.1.2)).1 hξ
    have hψ' : ψ ξ = u' := by
      show L (projLinear 2 1 (c ξ)) = u'
      rw [← show A.point i' (u', t₀) = c ξ from he', Patches.point, projLinear_inclLinear]
      exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    show (c ξ).2 1 = T (ψ ξ)
    rw [hψ', ← show A.point i' (u', t₀) = c ξ from he']
    rfl
  have hψ : ContDiffAt ℝ 3 ψ 0 :=
    (L.contDiff.contDiffAt.comp (0 : ℝ × ℝ) (hc.contDiffAt_projLinear 1)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hT : ∀ v, HasFDerivAt T (slope (r t₀) (s t₀) v) v := hasFDerivAt_time _ _
  have hu0 : u = 0 := by
    refine eq_zero_of_slope_eq_zero (a := r t₀) (b := s t₀) (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [hev.fderiv_eq, fderiv_comp 0 (hT _).differentiableAt (hψ.differentiableAt (by simp)),
      (hT _).fderiv, hψ₀] at hcrit
    obtain ⟨w, rfl⟩ : ∃ w : ℝ × ℝ, fderiv ℝ ψ 0 w = v := by
      have hs' : v ∈ Submodule.span ℝ (range (M t₀)) := by
        rw [(h.frame_indep t₀).span_eq_top_of_card_eq_finrank' (by simp)]
        trivial
      obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hs'
      exact ⟨(w 0, w 1), by rw [hψd, ← hw, Fin.sum_univ_two]⟩
    exact DFunLike.congr_fun hcrit w
  have hTc : ContDiff ℝ 3 T :=
    (((contDiff_apply ℝ ℝ (0 : Fin 2)).mul (contDiff_apply ℝ ℝ (1 : Fin 2))).add
      (contDiff_const.mul ((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 3))).add
        (contDiff_const.mul ((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2))
  obtain ⟨hs, hQJ⟩ := hQ t₀ _ (hu0 ▸ hu.1) (hu0 ▸ hu.2)
  refine hQJ _ (isSaddle hs (h.frame_indep t₀) (fun i j ↦ ?_) rfl)
  rw [criticalData_eq_ofJet hc.contDiffAt_snd]
  show fderiv ℝ (fderiv ℝ fun ξ ↦ (c ξ).2 1) 0 _ _ = _
  rw [hev.fderiv.fderiv_eq, fderiv_fderiv_comp_of_fderiv_eq_zero hTc.contDiffAt hψ
    (by rw [hψ₀, hu0, (hT 0).fderiv]; ext v; simp [slope, slopeY]), hψ₀, hu0,
    fderiv_fderiv_time, hψd, hψd]
  fin_cases i <;> fin_cases j <;> simp

/-- Reindexing labels and intervals of admissible regions gives those of a coarser grid when the
points of the regions over it correspond. -/
theorem IsAdmissible.reindex_labelled [T2Space P] (h : IsAdmissible r s M D R) {k' : Fin 2 → ℕ}
    {D' : MovingGrid P k'} {num' m' : ℕ} {R' : Fin num' → Set ((Fin 2 → ℝ) × P)}
    (h' : IsAdmissible r s M D' R') (label' : Fin num' → Fin m')
    (φ : Fin m → Option (Fin m')) (σ : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (g : C(Canon.TopologicalSimplex a.len, P)) (hI : D'.grid g = (D.grid g).reindex σ (𝟙 a))
    (hspan : ∀ p, D'.span p ⊆ D.span p)
    (hR : ∀ q, times r s q ∈ D'.span q.2 → ∀ β, (∃ i, φ (label i) = some β ∧ q ∈ R i) ↔
      ∃ i', label' i' = β ∧ q ∈ R' i') :
    (h.labelled label g).reindex φ σ (𝟙 a) = h'.labelled label' g := by
  have hA := h.isPlaced (label := label)
  have hid : ∀ p : Point 2 a.len, (p.1, Canon.TopologicalSimplex.map (𝟙 a) p.2) = p := fun p ↦
    Prod.ext rfl (by simp [Canon.TopologicalSimplex.map_id])
  refine (h'.isPlaced (label := label')).eq_labelled (fun _ ↦ (continuous_tag M).continuousOn) g
    hI.symm (fun β ↦ Set.ext fun p ↦ ?_) fun i u p hu he ↦ ?_
  · refine Iff.trans ?_ ((patches r s M D' R' label').mem_piece_iff g _ p).symm
    show (timeParam p ∈ ((D.grid g).reindex σ (𝟙 a)).box ∧ ∃ β', φ β' = some β ∧
      (p.1, Canon.TopologicalSimplex.map (𝟙 a) p.2) ∈
        (patches r s M D R label).piece g fun i ↦ label i = β') ↔ _
    rw [← hI, hid]
    constructor
    · rintro ⟨hbox, β', hβ, hp⟩
      obtain ⟨i, u, hi, hu, he⟩ := ((patches r s M D R label).mem_piece_iff g _ p).1 hp
      have ht : times r s (u, g p.2) ∈ D'.span (g p.2) := by
        have := (D'.mem_box_grid g).1 hbox
        rw [timeParam, ← he] at this
        exact this
      obtain ⟨i', hi', hu'⟩ := (hR (u, g p.2) ht β).1 ⟨i, hi ▸ hβ, hu.2⟩
      exact ⟨i', u, hi', ⟨ht, hu'⟩, he⟩
    · rintro ⟨i', u, hi', hu', he⟩
      obtain ⟨i, hi, hu⟩ := (hR (u, g p.2) hu'.1 β).2 ⟨i', hi', hu'.2⟩
      refine ⟨(D'.mem_box_grid g).2 ?_, label i, hi,
        ((patches r s M D R label).mem_piece_iff g _ p).2 ⟨i, u, rfl, ⟨hspan _ hu'.1, hu⟩, he⟩⟩
      rw [timeParam, ← he]
      exact hu'.1
  · obtain ⟨i₀, u₀, hu₀, he₀⟩ := (hA.mem_total_family_iff g
      (Opens.basePoint (h.labelled label g) φ σ (𝟙 a) p).1).1
      (Opens.basePoint (h.labelled label g) φ σ (𝟙 a) p).2
    refine (hA.value_labelled (fun _ ↦ (continuous_tag M).continuousOn) g
      (Opens.basePoint (h.labelled label g) φ σ (𝟙 a) p) hu₀ he₀).trans ?_
    have hb : (Opens.basePoint (h.labelled label g) φ σ (𝟙 a) p).1 = p.1 := hid p.1
    rw [hb] at hu₀ he₀ ⊢
    have hy : u₀ 1 = u 1 := by
      have := congrFun (congrArg Prod.fst (he₀.trans he.symm)) 0
      simpa [Patches.point, inclLinear] using this
    have hx : u₀ 0 = u 0 := congrFun (congrArg Prod.snd (he₀.trans he.symm)) (0 : Fin 2)
    obtain rfl : u₀ = u := funext (Fin.forall_fin_two.2 ⟨hx, hy⟩)
    refine Prod.ext (funext fun j ↦ ?_) rfl
    show inclLinear 2 1 ((patches r s M D R label).deriv i₀ _ (M _ j)) =
      inclLinear 2 1 ((patches r s M D' R' label').deriv i _ (M _ j))
    rw [deriv_patches, deriv_patches]

section Grids

/-- A grid with constant intervals `[lo d j, hi d j]`. -/
def boxGrid (P : Type) [TopologicalSpace P] {k : Fin 2 → ℕ} (lo hi : ∀ d, Fin (k d + 1) → ℝ)
    (hlt : ∀ d j, lo d j < hi d j) (hlo : ∀ d, Monotone (lo d)) (hhi : ∀ d, Monotone (hi d)) :
    MovingGrid P k where
  lo d j := ContinuousMap.const P (lo d j)
  hi d j := ContinuousMap.const P (hi d j)
  lo_lt_hi d j _ := hlt d j
  monotone_lo d _ := hlo d
  monotone_hi d _ := hhi d

/-- A pair with its first value at most the second is monotone. -/
theorem monotone_pair {u v : ℝ} (h : u ≤ v) : Monotone ![u, v] :=
  monotone_vecCons.2 ⟨h, monotone_vecEmpty⟩

/-- A triple in increasing order is monotone. -/
theorem monotone_triple {u v w : ℝ} (h : u ≤ v) (h' : v ≤ w) : Monotone ![u, v, w] :=
  monotone_vecCons.2 ⟨h, monotone_pair h'⟩

variable (P)

/-- The left box of the cut. -/
def leftGrid : MovingGrid P fun _ : Fin 2 ↦ 1 :=
  boxGrid P ![![-2, 1 / 8], ![-1 / 400, 1 / 800]] ![![-1, 1 / 6], ![-1 / 800, 1 / 400]]
    (fun d j ↦ by fin_cases d <;> fin_cases j <;> norm_num)
    (Fin.forall_fin_two.2 ⟨monotone_pair (by norm_num), monotone_pair (by norm_num)⟩)
    (Fin.forall_fin_two.2 ⟨monotone_pair (by norm_num), monotone_pair (by norm_num)⟩)

variable {P} {p : P} {t : Fin 2 → ℝ}

/-- The times in the span of the left box. -/
theorem mem_span_leftGrid :
    t ∈ (leftGrid P).span p ↔ t 0 ∈ Ioo (-2 : ℝ) (1 / 6) ∧ |t 1| < 1 / 400 := by
  rw [abs_lt, ← neg_div]
  exact Fin.forall_fin_two

/-- The level zero lies over none of the intervals of the last time. -/
theorem zero_notMem_last :
    ∀ j : Fin 2, (0 : ℝ) ∉ Icc ((![-1 / 400, 1 / 800] : Fin 2 → ℝ) j)
      ((![-1 / 800, 1 / 400] : Fin 2 → ℝ) j) :=
  Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩

end Grids

end CobordismLow.Sites.Exchange
