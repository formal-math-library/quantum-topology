import Canon.CobordismGeneral.Generation.Proofs.Analysis.AxisZoom
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightBirth

/-!
# Scaling the times of a star family across its axis

In coordinates in which the time before the last is the coordinate of the axis, the rows are
coordinates moved along the axis and the last time has a fold along it, the part across the axis
is scaled by `r` and the last time, less its values on the axis, is divided by `r ^ 2` and
multiplied by a factor `c`.  The new times make sense down to `r = 0`, where they are linear rows
and a quadratic form over the times of the axis.  Over squeezed intervals they stay regular when
`r = 1`, or when `c` is so large that over the intervals of a row the points failing to be regular
fall below the window.

## Main definitions

* `CobordismGeneral.Generation.IsAxisPatch`: times in such coordinates.
* `CobordismGeneral.Generation.rowPart`, `scaledTimes`, `scaledDom`: the scaled times.
* `CobordismGeneral.Generation.IsFreeCritical`: critical in the directions without a time.
* `CobordismGeneral.Generation.IsAxisSqueeze`, `IsScaleFactor`: squeezed intervals, large factors.

## Main results

* `CobordismGeneral.Generation.IsAxisPatch.isSmoothAlongFibres_scaledTimes`.
* `CobordismGeneral.Generation.IsAxisPatch.surjects_scaledTimes`: they are regular.
-/

open Set Filter Function Canon.Bordism CobordismLow CobordismLow.Sites
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {j : ℕ}

/-- The coordinate of each row, in the direction of the row: that of index `r + p - j` in a
direction `r < j` with `j ≤ r + p`, zero in the others. -/
def rowPart (p : Fin (j + 2)) : Coord (j + 2) →L[ℝ] Coord (j + 2) :=
  ContinuousLinearMap.pi fun r ↦
    if h : (r : ℕ) < j ∧ j ≤ (r : ℕ) + p then
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ)
        ⟨r + p - j, by have := p.isLt; omega⟩
    else 0

/-- A row is a coordinate before the axis. -/
theorem rowPart_apply (p : Fin (j + 2)) {r : Fin (j + 2)} (hr : (r : ℕ) < j)
    (hr' : j ≤ (r : ℕ) + p) (u : Coord (j + 2)) :
    rowPart p u r = u ⟨r + p - j, by have := p.isLt; omega⟩ := by
  simp [rowPart, hr, hr']

/-- The directions without a row. -/
theorem rowPart_of_not (p : Fin (j + 2)) {r : Fin (j + 2)}
    (hr : ¬((r : ℕ) < j ∧ j ≤ (r : ℕ) + p)) (u : Coord (j + 2)) : rowPart p u r = 0 := by
  simp [rowPart, hr]

/-- The rows see only the coordinates before the axis. -/
theorem rowPart_congr (p : Fin (j + 2)) {u v : Coord (j + 2)} (h : ∀ i, i < p → u i = v i) :
    rowPart p u = rowPart p v := by
  ext r
  by_cases hr : (r : ℕ) < j ∧ j ≤ (r : ℕ) + p
  · rw [rowPart_apply p hr.1 hr.2, rowPart_apply p hr.1 hr.2]
    refine h _ (Fin.lt_def.2 ?_)
    change (r : ℕ) + p - j < p
    omega
  · rw [rowPart_of_not p hr, rowPart_of_not p hr]

/-- Scaling across the axis scales the rows. -/
theorem rowPart_axisScale (p : Fin (j + 2)) (c : ℝ) (u : Coord (j + 2)) :
    rowPart p (axisScale p c u) = c • rowPart p u := by
  rw [← map_smul]
  exact rowPart_congr p fun i hi ↦ by simp [axisScale_apply_apply, hi.ne]

variable {P : Type} [TopologicalSpace P] {k : Fin (j + 2) → ℕ}

/-- Times in coordinates about an axis: the time before the last is the coordinate of the axis,
the last is a function with a fold along it, and the rows are their coordinates moved by their
values on the axis. -/
structure IsAxisPatch (p : Fin (j + 2)) (B : MovingGrid P k) (dom : Set (Coord (j + 2) × P))
    (T : Coord (j + 2) × P → Coord (j + 2)) (F : Coord (j + 2) × P → ℝ) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen dom
  /-- The times are smooth along fibres. -/
  smooth : IsSmoothAlongFibres T dom
  /-- The function is smooth along fibres. -/
  smooth_func : IsSmoothAlongFibres F univ
  /-- It has a fold along the axis. -/
  isAxisFunction : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p
  /-- The time before the last is the coordinate of the axis. -/
  pen : ∀ q ∈ dom, T q (Fin.last j).castSucc = q.1 p
  /-- The last time is the function. -/
  last : ∀ q ∈ dom, T q (Fin.last (j + 1)) = F q
  /-- The rows are coordinates moved along the axis. -/
  row : ∀ q ∈ dom, (Pi.single p (q.1 p), q.2) ∈ dom → ∀ r : Fin (j + 2),
    (r : ℕ) < j → j ≤ (r : ℕ) + p → T q r = rowPart p q.1 r + T (Pi.single p (q.1 p), q.2) r
  /-- The times lie in the box. -/
  mem_span : ∀ q ∈ dom, T q ∈ B.span q.2
  /-- The times are proper over it. -/
  proper : ∀ K : Set (Coord (j + 2) × P), IsCompact K → (∀ q ∈ K, q.1 ∈ B.span q.2) →
    IsCompact {q | q ∈ dom ∧ (T q, q.2) ∈ K}
  /-- They are regular over the intervals. -/
  regular : ∀ q ∈ dom, ∀ r i, T q r ∈ Icc (B.lo r i q.2) (B.hi r i q.2) →
    ∀ w : Coord (j + 2), ∃ v, ∀ r', r ≤ r' → fibreDeriv T q v r' = w r'

/-- The times scaled across the axis by `r`, with the factor `c`, at `(u, s, r, c)`. -/
def scaledTimes (p : Fin (j + 2)) (T : Coord (j + 2) × P → Coord (j + 2))
    (F : Coord (j + 2) × P → ℝ) (q : Coord (j + 2) × P × ℝ × ℝ) : Coord (j + 2) := fun r ↦
  if r = Fin.last (j + 1) then
    F (Pi.single p (q.1 p), q.2.1) + q.2.2.2 * axisZoom p F (q.1, q.2.1, q.2.2.1)
  else
    T (axisScale p q.2.2.1 q.1, q.2.1) r + (1 - q.2.2.1) * rowPart p q.1 r

/-- Where the scaled times are defined: over the axis and over the scaled point. -/
def scaledDom (p : Fin (j + 2)) (dom : Set (Coord (j + 2) × P)) :
    Set (Coord (j + 2) × P × ℝ × ℝ) :=
  {q | (Pi.single p (q.1 p), q.2.1) ∈ dom ∧ (axisScale p q.2.2.1 q.1, q.2.1) ∈ dom}

/-- Intervals squeezed onto the fold: the lower ones are those given, the others are inside, the
axis over the span before the last lies in the domain, the fold over the window avoids the
intervals there and is not critical over those of the last time. -/
structure IsAxisSqueeze (p : Fin (j + 2)) (B D : MovingGrid P k)
    (dom : Set (Coord (j + 2) × P)) (F : Coord (j + 2) × P → ℝ) : Prop where
  /-- The lower intervals are those given. -/
  lower : ∀ r : Fin (j + 2), (r : ℕ) < j → ∀ i s, D.lo r i s = B.lo r i s ∧ D.hi r i s = B.hi r i s
  /-- The spans lie in the given ones. -/
  span_subset : ∀ r s, B.lo r 0 s ≤ D.lo r 0 s ∧ D.hi r (Fin.last _) s ≤ B.hi r (Fin.last _) s
  /-- The axis over the span lies in the domain. -/
  axis_mem : ∀ s, ∀ X ∈ Icc (D.lo (Fin.last j).castSucc 0 s)
    (D.hi (Fin.last j).castSucc (Fin.last _) s), (Pi.single p X, s) ∈ dom
  /-- The fold in the window avoids the intervals of the time before the last. -/
  first : ∀ s, ∀ X ∈ Ioo (D.lo (Fin.last j).castSucc 0 s)
    (D.hi (Fin.last j).castSucc (Fin.last _) s), F (Pi.single p X, s) ∈
      Ioo (D.lo (Fin.last (j + 1)) 0 s) (D.hi (Fin.last (j + 1)) (Fin.last _) s) →
    ∀ i, X ∉ Icc (D.lo (Fin.last j).castSucc i s) (D.hi (Fin.last j).castSucc i s)
  /-- The fold is not critical over the intervals of the last time. -/
  rise : ∀ s, ∀ X ∈ Ioo (D.lo (Fin.last j).castSucc 0 s)
    (D.hi (Fin.last j).castSucc (Fin.last _) s), ∀ i, F (Pi.single p X, s) ∈
      Icc (D.lo (Fin.last (j + 1)) i s) (D.hi (Fin.last (j + 1)) i s) →
    deriv (fun x ↦ F (Pi.single p x, s)) X ≠ 0

/-- A point is free critical at a scale when there the part across the axis has no derivative
along the directions without a time: those across the axis which no row sees. -/
def IsFreeCritical (p : Fin (j + 2)) (F : Coord (j + 2) × P → ℝ) (u : Coord (j + 2)) (s : P)
    (l : ℝ) : Prop :=
  ∀ v : Coord (j + 2), v p = 0 → rowPart p v = 0 → fibreDeriv (axisZoom p F) (u, s, l) v = 0

/-- A large factor at a parameter: positive, and at the free critical points over the intervals of
a row the scaled values lie below the window. -/
def IsScaleFactor (p : Fin (j + 2)) (D : MovingGrid P k)
    (T : Coord (j + 2) × P → Coord (j + 2)) (F : Coord (j + 2) × P → ℝ) (c : ℝ) (s : P) : Prop :=
  0 < c ∧ ∀ (u : Coord (j + 2)) (l : ℝ), l ∈ Icc (0 : ℝ) 1 → IsFreeCritical p F u s l →
    u p ∈ Icc (D.lo (Fin.last j).castSucc 0 s) (D.hi (Fin.last j).castSucc (Fin.last _) s) →
    ∀ r : Fin (j + 2), (r : ℕ) < j → j ≤ (r : ℕ) + p → ∀ i,
      rowPart p u r + T (Pi.single p (u p), s) r ∈ Icc (D.lo r i s) (D.hi r i s) →
      F (Pi.single p (u p), s) + c * axisZoom p F (u, s, l) < D.lo (Fin.last (j + 1)) 0 s

namespace IsAxisPatch

variable {p : Fin (j + 2)} {B D : MovingGrid P k} {dom : Set (Coord (j + 2) × P)}
  {T : Coord (j + 2) × P → Coord (j + 2)} {F : Coord (j + 2) × P → ℝ}
  {q : Coord (j + 2) × P × ℝ × ℝ}

omit [TopologicalSpace P] in
/-- A scaled time other than the last. -/
theorem scaledTimes_of_ne {r : Fin (j + 2)} (hr : r ≠ Fin.last (j + 1)) :
    scaledTimes p T F q r =
      T (axisScale p q.2.2.1 q.1, q.2.1) r + (1 - q.2.2.1) * rowPart p q.1 r :=
  if_neg hr

omit [TopologicalSpace P] in
/-- The scaled last time. -/
theorem scaledTimes_last : scaledTimes p T F q (Fin.last (j + 1)) =
    F (Pi.single p (q.1 p), q.2.1) + q.2.2.2 * axisZoom p F (q.1, q.2.1, q.2.2.1) :=
  if_pos rfl

variable (h : IsAxisPatch p B dom T F)
include h

/-- The scaled times keep the time before the last. -/
theorem scaledTimes_pen (hq : q ∈ scaledDom p dom) :
    scaledTimes p T F q (Fin.last j).castSucc = q.1 p := by
  rw [scaledTimes_of_ne (Fin.castSucc_lt_last _).ne, h.pen _ hq.2,
    rowPart_of_not p (by simp)]
  simp

/-- A scaled row is its coordinate moved by the value on the axis. -/
theorem scaledTimes_row (hq : q ∈ scaledDom p dom) {r : Fin (j + 2)} (hr : (r : ℕ) < j)
    (hr' : j ≤ (r : ℕ) + p) :
    scaledTimes p T F q r = rowPart p q.1 r + T (Pi.single p (q.1 p), q.2.1) r := by
  have hne : r ≠ Fin.last (j + 1) := fun e ↦ by simp [e] at hr
  rw [scaledTimes_of_ne hne, h.row _ hq.2 (by simpa using hq.1) r hr hr']
  simp only [rowPart_axisScale, axisScale_self, Pi.smul_apply, smul_eq_mul]
  ring

/-- At scale one and factor one the times are the given ones. -/
theorem scaledTimes_one {u : Coord (j + 2)} {s : P} (hu : (u, s) ∈ dom) :
    scaledTimes p T F (u, s, 1, 1) = T (u, s) := by
  ext r
  rcases eq_or_ne r (Fin.last (j + 1)) with rfl | hr
  · rw [scaledTimes_last, axisZoom_one p h.smooth_func h.isAxisFunction, h.last _ hu]
    ring
  · rw [scaledTimes_of_ne hr]
    simp

/-- Where the scaled times are defined is open. -/
theorem isOpen_scaledDom : IsOpen (scaledDom p dom) :=
  (h.isOpen.preimage (((continuous_single p).comp ((continuous_apply p).comp continuous_fst)).prodMk
    (continuous_fst.comp continuous_snd))).inter (h.isOpen.preimage (by
      refine Continuous.prodMk ?_ (continuous_fst.comp continuous_snd)
      change Continuous fun q : Coord (j + 2) × P × ℝ × ℝ ↦
        axisPart p q.1 + q.2.2.1 • axisCross p q.1
      fun_prop))

/-- **The scaled times are smooth along fibres.** -/
theorem isSmoothAlongFibres_scaledTimes :
    IsSmoothAlongFibres (scaledTimes p T F) (scaledDom p dom) := by
  have hO := h.isOpen_scaledDom
  have hS : IsSmoothAlongFibres
      (fun q : Coord (j + 2) × P × ℝ × ℝ ↦ axisScale p q.2.2.1 q.1) (scaledDom p dom) :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : Coord (j + 2) × ℝ ↦ axisPart p z.1 + z.2 • axisCross p z.1)
      (((axisPart p).contDiff.comp contDiff_fst).add
        (contDiff_snd.smul ((axisCross p).contDiff.comp contDiff_fst)))
      (by fun_prop : Continuous fun w : P × ℝ × ℝ ↦ w.2.1) _
  have hT : IsSmoothAlongFibres
      (fun q : Coord (j + 2) × P × ℝ × ℝ ↦ T (axisScale p q.2.2.1 q.1, q.2.1))
      (scaledDom p dom) :=
    (h.smooth.pullback (continuous_fst : Continuous fun w : P × ℝ × ℝ ↦ w.1)).comp hS hO
      (h.isOpen.preimage (by fun_prop)) fun q hq ↦ hq.2
  have hg : IsSmoothAlongFibres
      (fun q : Coord (j + 2) × P × ℝ × ℝ ↦ F (Pi.single p (q.1 p), q.2.1)) (scaledDom p dom) :=
    ((h.smooth_func.pullback (continuous_fst : Continuous fun w : P × ℝ × ℝ ↦ w.1)).mono
      fun _ _ ↦ trivial).comp (IsSmoothAlongFibres.of_contDiff
        (g := fun u : Coord (j + 2) ↦ (Pi.single p (u p) : Coord (j + 2)))
        ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (j + 2) ↦ ℝ) ∞ p).comp
          (contDiff_apply ℝ ℝ p))) hO isOpen_univ (mapsTo_univ _ _)
  have hZ : IsSmoothAlongFibres
      (fun q : Coord (j + 2) × P × ℝ × ℝ ↦ axisZoom p F (q.1, q.2.1, q.2.2.1))
      (scaledDom p dom) :=
    ((isSmoothAlongFibres_axisZoom p h.smooth_func).pullback
      (by fun_prop : Continuous fun w : P × ℝ × ℝ ↦ (w.1, w.2.1))).mono fun _ _ ↦ trivial
  let G : (ℝ × ℝ) × (ℝ × ℝ) × Coord (j + 2) × Coord (j + 2) → Coord (j + 2) := fun z r ↦
    if r = Fin.last (j + 1) then z.1.1 + z.2.1.1 * z.1.2
    else z.2.2.1 r + (1 - z.2.1.2) * z.2.2.2 r
  have hG : ContDiff ℝ ∞ G := contDiff_pi.2 fun r ↦ by
    by_cases hr : r = Fin.last (j + 1)
    · simp only [G, hr, if_true]
      fun_prop
    · simp only [G, hr, if_false]
      fun_prop
  exact IsSmoothAlongFibres.comp_contDiff (g := G) hG ((hg.prodMk hZ).prodMk
    ((IsSmoothAlongFibres.of_contDiff_param (g := fun z : Coord (j + 2) × ℝ × ℝ ↦ z.2)
      contDiff_snd (by fun_prop : Continuous fun w : P × ℝ × ℝ ↦ (w.2.2, w.2.1)) _).prodMk
      (hT.prodMk (IsSmoothAlongFibres.of_contDiff (rowPart p).contDiff)))) hO

section Derivative

variable {u v : Coord (j + 2)} {s : P}

/-- The derivative of the time before the last. -/
theorem fibreDeriv_pen (hu : (u, s) ∈ dom) :
    fibreDeriv T (u, s) v (Fin.last j).castSucc = v p := by
  have hd := hasFDerivAt_pi'.1 (h.smooth.hasFDerivAt hu) (Fin.last j).castSucc
  have he := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ) p).hasFDerivAt
    (x := u) |>.congr_of_eventuallyEq (f₁ := fun x ↦ T (x, s) (Fin.last j).castSucc)
      (eventually_of_mem ((h.isOpen.preimage (Continuous.prodMk_left s)).mem_nhds hu)
        fun x hx ↦ h.pen (x, s) hx)
  exact DFunLike.congr_fun (hd.unique he) v

/-- The derivative of the last time. -/
theorem fibreDeriv_last (hu : (u, s) ∈ dom) :
    fibreDeriv T (u, s) v (Fin.last (j + 1)) = fibreDeriv F (u, s) v := by
  have hd := hasFDerivAt_pi'.1 (h.smooth.hasFDerivAt hu) (Fin.last (j + 1))
  have he := (h.smooth_func.hasFDerivAt (q := (u, s)) (mem_univ _)).congr_of_eventuallyEq
    (f₁ := fun x ↦ T (x, s) (Fin.last (j + 1)))
      (eventually_of_mem ((h.isOpen.preimage (Continuous.prodMk_left s)).mem_nhds hu)
        fun x hx ↦ h.last (x, s) hx)
  exact DFunLike.congr_fun (hd.unique he) v

/-- The derivative of a row. -/
theorem fibreDeriv_row (hu : (u, s) ∈ dom) (ha : (Pi.single p (u p), s) ∈ dom) {r : Fin (j + 2)}
    (hr : (r : ℕ) < j) (hr' : j ≤ (r : ℕ) + p) :
    fibreDeriv T (u, s) v r =
      rowPart p v r + fibreDeriv T (Pi.single p (u p), s) (Pi.single p (v p)) r := by
  have hd := hasFDerivAt_pi'.1 (h.smooth.hasFDerivAt hu) r
  have h₁ : HasFDerivAt (fun x : Coord (j + 2) ↦ T (axisPart p x, s) r)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ) r).comp
        (fibreDeriv T (axisPart p u, s))).comp (axisPart p)) u :=
    HasFDerivAt.comp (g := fun x ↦ T (x, s) r) u
      (hasFDerivAt_pi'.1 (h.smooth.hasFDerivAt (q := (axisPart p u, s))
        (by rw [axisPart_apply]; exact ha)) r) (axisPart p).hasFDerivAt
  have h₂ : HasFDerivAt (fun x : Coord (j + 2) ↦ rowPart p x r)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ) r).comp (rowPart p)) u :=
    ((ContinuousLinearMap.proj r).comp (rowPart p)).hasFDerivAt
  have hnear : ∀ᶠ x in 𝓝 u, (x, s) ∈ dom ∧ (Pi.single p (x p), s) ∈ dom :=
    Filter.Eventually.and ((h.isOpen.preimage (Continuous.prodMk_left s)).mem_nhds hu)
      ((h.isOpen.preimage (((continuous_single p).comp (continuous_apply p)).prodMk
        continuous_const)).mem_nhds ha)
  have he := (h₂.add h₁).congr_of_eventuallyEq (f₁ := fun x ↦ T (x, s) r)
    (hnear.mono fun x hx ↦ by
      change T (x, s) r = rowPart p x r + T (axisPart p x, s) r
      rw [axisPart_apply]
      exact h.row (x, s) hx.1 hx.2 r hr hr')
  refine (DFunLike.congr_fun (hd.unique he) v).trans ?_
  simp [axisPart_apply]

/-- On the axis no direction before the last is regular. -/
theorem notMem_Icc_axis {X : ℝ} (hX : (Pi.single p X, s) ∈ dom) {r : Fin (j + 2)}
    (hr : r ≤ (Fin.last j).castSucc) (i : Fin (k r + 1)) :
    T (Pi.single p X, s) r ∉ Icc (B.lo r i s) (B.hi r i s) := fun hi ↦ by
  obtain ⟨v, hv⟩ := h.regular _ hX r i hi (Pi.single (Fin.last (j + 1)) 1)
  have e₀ := hv _ hr
  have e₁ := hv _ (Fin.le_last r)
  rw [h.fibreDeriv_pen hX, Pi.single_eq_of_ne (Fin.castSucc_lt_last _).ne] at e₀
  rw [h.fibreDeriv_last hX, Pi.single_eq_same] at e₁
  have := (h.isAxisFunction s).axis X v e₀
  exact zero_ne_one (this.symm.trans e₁)

end Derivative

section Scaled

variable {u v : Coord (j + 2)} {s : P} {l c : ℝ} (hq : (u, s, l, c) ∈ scaledDom p dom)
include hq

/-- The derivative of a scaled time other than the last. -/
theorem fibreDeriv_scaledTimes_of_ne {r : Fin (j + 2)} (hr : r ≠ Fin.last (j + 1)) :
    fibreDeriv (scaledTimes p T F) (u, s, l, c) v r =
      fibreDeriv T (axisScale p l u, s) (axisScale p l v) r + (1 - l) * rowPart p v r := by
  have hd := hasFDerivAt_pi'.1 (h.isSmoothAlongFibres_scaledTimes.hasFDerivAt hq) r
  have h₁ : HasFDerivAt (fun x : Coord (j + 2) ↦ T (axisScale p l x, s) r)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ) r).comp
        (fibreDeriv T (axisScale p l u, s))).comp (axisScale p l)) u :=
    HasFDerivAt.comp (g := fun x ↦ T (x, s) r) u
      (hasFDerivAt_pi'.1 (h.smooth.hasFDerivAt (q := (axisScale p l u, s)) hq.2) r)
      (axisScale p l).hasFDerivAt
  have h₂ : HasFDerivAt (fun x : Coord (j + 2) ↦ (1 - l) * rowPart p x r)
      ((1 - l) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ) r).comp
        (rowPart p)) u :=
    (((ContinuousLinearMap.proj r).comp (rowPart p)).hasFDerivAt).const_mul (1 - l)
  have he := (h₁.add h₂).congr_of_eventuallyEq (f₁ := fun x ↦ scaledTimes p T F (x, s, l, c) r)
    (.of_forall fun x ↦ scaledTimes_of_ne hr)
  refine (DFunLike.congr_fun (hd.unique he) v).trans ?_
  simp

/-- The derivative of the scaled time before the last. -/
theorem fibreDeriv_scaledTimes_pen :
    fibreDeriv (scaledTimes p T F) (u, s, l, c) v (Fin.last j).castSucc = v p := by
  rw [h.fibreDeriv_scaledTimes_of_ne hq (Fin.castSucc_lt_last _).ne, h.fibreDeriv_pen hq.2,
    rowPart_of_not p (by simp), axisScale_self, mul_zero, add_zero]

/-- The derivative of a scaled row. -/
theorem fibreDeriv_scaledTimes_row {r : Fin (j + 2)} (hr : (r : ℕ) < j) (hr' : j ≤ (r : ℕ) + p) :
    fibreDeriv (scaledTimes p T F) (u, s, l, c) v r =
      rowPart p v r + fibreDeriv T (Pi.single p (u p), s) (Pi.single p (v p)) r := by
  have hne : r ≠ Fin.last (j + 1) := fun e ↦ by simp [e] at hr
  rw [h.fibreDeriv_scaledTimes_of_ne hq hne,
    h.fibreDeriv_row hq.2 (by rw [axisScale_self]; exact hq.1) hr hr', rowPart_axisScale,
    axisScale_self, axisScale_self, Pi.smul_apply, smul_eq_mul]
  ring

/-- The derivative of the scaled last time. -/
theorem fibreDeriv_scaledTimes_last :
    fibreDeriv (scaledTimes p T F) (u, s, l, c) v (Fin.last (j + 1)) =
      fibreDeriv F (Pi.single p (u p), s) (Pi.single p (v p)) +
        c * fibreDeriv (axisZoom p F) (u, s, l) v := by
  have hd := hasFDerivAt_pi'.1 (h.isSmoothAlongFibres_scaledTimes.hasFDerivAt hq)
    (Fin.last (j + 1))
  have h₁ : HasFDerivAt (fun x : Coord (j + 2) ↦ F (axisPart p x, s))
      ((fibreDeriv F (axisPart p u, s)).comp (axisPart p)) u :=
    HasFDerivAt.comp (g := fun e ↦ F (e, s)) u
      (h.smooth_func.hasFDerivAt (q := (axisPart p u, s)) (mem_univ _)) (axisPart p).hasFDerivAt
  have h₂ := ((isSmoothAlongFibres_axisZoom p h.smooth_func).hasFDerivAt (q := (u, s, l))
    (mem_univ _)).const_mul c
  have he := (h₁.add h₂).congr_of_eventuallyEq
    (f₁ := fun x ↦ scaledTimes p T F (x, s, l, c) (Fin.last (j + 1))) (.of_forall fun x ↦ by
      change _ = F (axisPart p x, s) + c * axisZoom p F (x, s, l)
      rw [axisPart_apply]
      exact scaledTimes_last)
  refine (DFunLike.congr_fun (hd.unique he) v).trans ?_
  simp [axisPart_apply]

/-- Away from scale zero a lower direction which is regular at the scaled point is regular. -/
theorem surjects_scaledTimes_of_old (hl : l ≠ 0) (hc : c ≠ 0) {r : Fin (j + 2)}
    (hr : (r : ℕ) < j)
    (hold : ∀ w : Coord (j + 2), ∃ v, ∀ r', r ≤ r' →
      fibreDeriv T (axisScale p l u, s) v r' = w r')
    (w : Coord (j + 2)) :
    ∃ v, ∀ r', r ≤ r' → fibreDeriv (scaledTimes p T F) (u, s, l, c) v r' = w r' := by
  set X := w (Fin.last j).castSucc
  set A := fun r' ↦ fibreDeriv T (Pi.single p (u p), s) (Pi.single p X) r'
  set g' := fibreDeriv F (Pi.single p (u p), s) (Pi.single p X)
  obtain ⟨v, hv⟩ := hold fun r' ↦
    if r' = Fin.last (j + 1) then g' + l ^ 2 / c * (w r' - g')
    else if (r' : ℕ) < j ∧ j ≤ (r' : ℕ) + p then l * w r' + (1 - l) * A r' else w r'
  have hvp : v p = X := by
    have e := hv (Fin.last j).castSucc (Fin.le_def.2 (by simp; omega))
    rw [h.fibreDeriv_pen hq.2, if_neg (Fin.castSucc_lt_last _).ne, if_neg (by simp)] at e
    exact e
  have hSv : axisScale p l (axisScale p l⁻¹ v) = v := by
    rw [axisScale_axisScale, mul_inv_cancel₀ hl, axisScale_one]
  refine ⟨axisScale p l⁻¹ v, fun r' hr' ↦ ?_⟩
  have e := hv r' hr'
  rcases eq_or_ne r' (Fin.last (j + 1)) with rfl | hne
  · rw [if_pos rfl, h.fibreDeriv_last hq.2] at e
    rw [h.fibreDeriv_scaledTimes_last hq,
      fibreDeriv_axisZoom_of_ne p h.smooth_func h.isAxisFunction u s hl, hSv, axisScale_self, hvp,
      e]
    simp only [g']
    field_simp
    ring
  · rw [if_neg hne] at e
    by_cases hrow : (r' : ℕ) < j ∧ j ≤ (r' : ℕ) + p
    · rw [if_pos hrow, h.fibreDeriv_row hq.2 (by rw [axisScale_self]; exact hq.1) hrow.1 hrow.2,
        axisScale_self, hvp] at e
      rw [h.fibreDeriv_scaledTimes_row hq hrow.1 hrow.2, rowPart_axisScale, axisScale_self, hvp,
        Pi.smul_apply, smul_eq_mul]
      simp only [A] at e ⊢
      field_simp
      linarith
    · rw [if_neg hrow] at e
      rw [h.fibreDeriv_scaledTimes_of_ne hq hne, rowPart_of_not p hrow, hSv, e, mul_zero,
        add_zero]

/-- The scaled times reach every row and time before the last from a direction on which they are
not critical. -/
theorem surjects_scaledTimes_of_ne_zero (hc : c ≠ 0) {r : Fin (j + 2)}
    (hr : j ≤ (r : ℕ) + p) {v₀ : Coord (j + 2)} (hp : v₀ p = 0)
    (hrows : ∀ r' : Fin (j + 2), r ≤ r' → rowPart p v₀ r' = 0)
    (hd : fibreDeriv (axisZoom p F) (u, s, l) v₀ ≠ 0) (w : Coord (j + 2)) :
    ∃ v, ∀ r', r ≤ r' → fibreDeriv (scaledTimes p T F) (u, s, l, c) v r' = w r' := by
  set X := w (Fin.last j).castSucc
  set A := fun r' ↦ fibreDeriv T (Pi.single p (u p), s) (Pi.single p X) r'
  set v₁ : Coord (j + 2) := fun i ↦
    if i = p then X else if hi : i < p ∧ (p : ℕ) ≤ (i : ℕ) + j then
      w ⟨i + j - p, by omega⟩ - A ⟨i + j - p, by omega⟩ else 0
  set b := fibreDeriv (scaledTimes p T F) (u, s, l, c) v₁ (Fin.last (j + 1))
  set t := (w (Fin.last (j + 1)) - b) / (c * fibreDeriv (axisZoom p F) (u, s, l) v₀)
  have hv₁ : v₁ p = X := if_pos rfl
  refine ⟨v₁ + t • v₀, fun r' hr' ↦ ?_⟩
  rcases lt_trichotomy (r' : ℕ) j with hlt | heq | hgt
  · have hrow : j ≤ (r' : ℕ) + p := hr.trans (Nat.add_le_add_right (Fin.le_def.1 hr') _)
    rw [h.fibreDeriv_scaledTimes_row hq hlt hrow, map_add, map_smul, Pi.add_apply, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, hrows r' hr', hp, hv₁, rowPart_apply p hlt hrow]
    have hi : (⟨(r' : ℕ) + p - j, by omega⟩ : Fin (j + 2)) ≠ p := fun e ↦ by
      have := congrArg Fin.val e
      simp only at this
      omega
    simp only [v₁, add_zero, smul_eq_mul, mul_zero]
    rw [if_neg hi, dif_pos ⟨Fin.lt_def.2 (show (r' : ℕ) + p - j < p by omega),
      show (p : ℕ) ≤ r' + p - j + j by omega⟩]
    have e : ((⟨(r' : ℕ) + p - j + j - p, by omega⟩ : Fin (j + 2))) = r' :=
      Fin.ext (show (r' : ℕ) + p - j + j - p = r' by omega)
    rw [e]
    simp [A]
  · obtain rfl : r' = (Fin.last j).castSucc := Fin.ext (by simpa using heq)
    rw [h.fibreDeriv_scaledTimes_pen hq, Pi.add_apply, Pi.smul_apply, hp, hv₁]
    simp [X]
  · obtain rfl : r' = Fin.last (j + 1) := Fin.ext (by simp; omega)
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, h.fibreDeriv_scaledTimes_last hq (v := v₀),
      hp, Pi.single_zero, map_zero, zero_add, smul_eq_mul]
    have : c * fibreDeriv (axisZoom p F) (u, s, l) v₀ ≠ 0 := mul_ne_zero hc hd
    simp only [t]
    rw [div_mul_cancel₀ _ this]
    simp [b]

variable (hD : IsAxisSqueeze p B D dom F) (hc : 1 ≤ c) (hl : l ∈ Icc (0 : ℝ) 1)
  (hfac : l = 1 ∨ IsScaleFactor p D T F c s)
include hD hc hl hfac

/-- **The scaled times are regular** over squeezed intervals, at scale one or for a large
factor. -/
theorem surjects_scaledTimes (hspan : scaledTimes p T F (u, s, l, c) ∈ D.span s) (r : Fin (j + 2))
    (i : Fin (k r + 1))
    (hi : scaledTimes p T F (u, s, l, c) r ∈ Icc (D.lo r i s) (D.hi r i s)) (w : Coord (j + 2)) :
    ∃ v, ∀ r', r ≤ r' → fibreDeriv (scaledTimes p T F) (u, s, l, c) v r' = w r' := by
  have hc₀ : c ≠ 0 := by linarith
  have hX : u p ∈ Ioo (D.lo (Fin.last j).castSucc 0 s)
      (D.hi (Fin.last j).castSucc (Fin.last _) s) := by
    have := hspan (Fin.last j).castSucc
    rwa [h.scaledTimes_pen hq] at this
  have hwin := hspan (Fin.last (j + 1))
  rw [scaledTimes_last] at hwin
  simp only at hwin
  rcases lt_trichotomy (r : ℕ) j with hlt | heq | hgt
  · have hne : r ≠ Fin.last (j + 1) := fun e ↦ by simp [e] at hlt
    have hle : r ≤ (Fin.last j).castSucc := Fin.le_def.2 (by simp; omega)
    obtain ⟨hlo, hhi⟩ := hD.lower r hlt i s
    have old : scaledTimes p T F (u, s, l, c) r = T (axisScale p l u, s) r → l ≠ 0 →
        ∃ v, ∀ r', r ≤ r' → fibreDeriv (scaledTimes p T F) (u, s, l, c) v r' = w r' := fun e hl₀ ↦
      h.surjects_scaledTimes_of_old hq hl₀ hc₀ hlt
        (fun w' ↦ h.regular _ hq.2 r i (by rw [← e, ← hlo, ← hhi]; exact hi) w') w
    by_cases hrow : j ≤ (r : ℕ) + p
    · rcases hfac with rfl | hfac
      · exact old (by rw [scaledTimes_of_ne hne]; simp) one_ne_zero
      by_cases hex : ∃ v₀ : Coord (j + 2), v₀ p = 0 ∧
          (∀ r' : Fin (j + 2), r ≤ r' → rowPart p v₀ r' = 0) ∧
          fibreDeriv (axisZoom p F) (u, s, l) v₀ ≠ 0
      · obtain ⟨v₀, hp, hrows, hd⟩ := hex
        exact h.surjects_scaledTimes_of_ne_zero hq hc₀ hrow hp hrows hd w
      · simp only [not_exists, not_and, not_not] at hex
        rw [h.scaledTimes_row hq hlt hrow] at hi
        exact absurd hwin.1 (hfac.2 u l hl (fun v hv hv' ↦ hex v hv fun r' _ ↦ by rw [hv']; rfl)
          (Ioo_subset_Icc_self hX) r hlt hrow i hi).not_gt
    · have e : scaledTimes p T F (u, s, l, c) r = T (axisScale p l u, s) r := by
        rw [scaledTimes_of_ne hne, rowPart_of_not p fun hr ↦ hrow hr.2]
        simp
      rcases eq_or_ne l 0 with rfl | hl₀
      · refine absurd ?_ (h.notMem_Icc_axis hq.1 hle i)
        rw [e, axisScale_zero, hlo, hhi] at hi
        exact hi
      · exact old e hl₀
  · obtain rfl : r = (Fin.last j).castSucc := Fin.ext (by simpa using heq)
    by_cases hex : ∃ v₀ : Coord (j + 2), v₀ p = 0 ∧ fibreDeriv (axisZoom p F) (u, s, l) v₀ ≠ 0
    · obtain ⟨v₀, hp, hd⟩ := hex
      refine h.surjects_scaledTimes_of_ne_zero hq hc₀ (by simp) hp (fun r' hr' ↦ ?_) hd w
      refine rowPart_of_not p ?_ v₀
      have := Fin.le_def.1 hr'
      simp at this
      omega
    · simp only [not_exists, not_and, not_not] at hex
      have hu := eq_single_of_axisZoom_critical p h.smooth_func h.isAxisFunction hex
      have hz : axisZoom p F (u, s, l) = 0 := by
        rw [hu]; exact axisZoom_single p h.smooth_func _ _ _
      rw [hz, mul_zero, add_zero] at hwin
      rw [h.scaledTimes_pen hq] at hi
      exact absurd hi (hD.first s _ hX hwin i)
  · obtain rfl : r = Fin.last (j + 1) := Fin.ext (by simp; omega)
    by_cases hex : ∃ v₀, fibreDeriv (scaledTimes p T F) (u, s, l, c) v₀ (Fin.last (j + 1)) ≠ 0
    · obtain ⟨v₀, hd⟩ := hex
      refine ⟨(w (Fin.last (j + 1)) /
        fibreDeriv (scaledTimes p T F) (u, s, l, c) v₀ (Fin.last (j + 1))) • v₀, fun r' hr' ↦ ?_⟩
      obtain rfl : r' = Fin.last (j + 1) := le_antisymm (Fin.le_last _) hr'
      rw [map_smul, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hd]
    · simp only [not_exists, not_not] at hex
      have hu : u = Pi.single p (u p) := eq_single_of_axisZoom_critical p h.smooth_func
        h.isAxisFunction fun v hv ↦ by
          have e := hex v
          rw [h.fibreDeriv_scaledTimes_last hq, hv, Pi.single_zero, map_zero, zero_add] at e
          exact (mul_eq_zero.1 e).resolve_left hc₀
      have e := hex (Pi.single p 1)
      rw [h.fibreDeriv_scaledTimes_last hq, Pi.single_eq_same, hu,
        fibreDeriv_axisZoom_single p h.smooth_func h.isAxisFunction, Pi.single_eq_same] at e
      rw [scaledTimes_last, hu] at hi
      simp only [Pi.single_eq_same, axisZoom_single p h.smooth_func, mul_zero, add_zero] at hi
      refine absurd ?_ (hD.rise s _ hX i hi)
      refine Eq.trans ?_ (by simpa using e :
        fibreDeriv F (Pi.single p (u p), s) (Pi.single p 1) = 0)
      exact deriv_axisRestriction (f := fun x ↦ F (x, s))
        (fun x ↦ (h.smooth_func.hasFDerivAt (q := (x, s)) (mem_univ _)).differentiableAt) (u p)

end Scaled

end IsAxisPatch

end CobordismGeneral.Generation
