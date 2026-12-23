import Canon.CobordismSingularities.Structured.Proofs.Collar.DoubleChart
import Canon.CobordismSingularities.Structured.Proofs.Collar.GraphPullback
import Canon.CobordismSingularities.Structured.Proofs.Collar.Offsets
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedEmbedding
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothAlongFst
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimesAsCoordinates

/-!
# Offsets on all parameters from an embedding in a chart

An embedding of the doubles of the links over a chart of the doubles next to the wall, whose
images vary smoothly along the coordinates and times, and lifts of the vectors of the chart to
these images give, read at the chart of a point with the radial coordinate collapsed, offsets on
all parameters.  The collapse makes them constant along the rays near the wall.

## Main definitions

* `CobordismSingularities.Collar.chartOffsets`, `chartLifts`: the offsets and their lifts.

## Main results

* `CobordismSingularities.Collar.IsDoubleChart.isOffsetData_chartOffsets`
-/

open Set Filter Function Module Canon.Bordism
open CobordismSingularities.StrataSmoothing (StrataCoords embImage overSnd IsSmoothAlongFst)
open CobordismSingularities.Structured.Excision (ConfigShape)
open HigherBord (extendZero)
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

/-! ### Tools -/

/-- An open set is a fibrewise submanifold of full dimension. -/
theorem isFibrewiseSubmanifold_of_isOpen {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace P] {D : Set (E × P)} (hD : IsOpen D) :
    IsFibrewiseSubmanifold (finrank ℝ E) D := fun _ hp ↦
  ⟨OpenPartialHomeomorph.ofSet D hD, ⊤, hp, finrank_top ℝ E, fun _ _ ↦ rfl,
    IsSmoothAlongFibres.of_contDiff contDiff_id, IsSmoothAlongFibres.of_contDiff contDiff_id,
    fun _ hq ↦ iff_of_true hq trivial⟩

/-- The coordinates of a parameter are continuous. -/
theorem continuous_simplexCoords {l : ℕ} : Continuous (simplexCoords (l := l)) :=
  continuous_pi fun i ↦ (continuous_apply i.succ).comp continuous_subtype_val

variable {n k m M N r : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}

/-- The offsets of an embedding over a chart, read at the collapsed chart of a point. -/
def chartOffsets (hN : 0 < N) (c : (Fin n → ℝ) × (Fin a.len → ℝ) → ℝ)
    (ι : Fin (k + 1) →
      (Fin M → ℝ) × (((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ)) → (Fin r → ℝ))
    (j : Fin (k + 1)) (x : Point n a.len) (e : Fin M → ℝ) : Fin r → ℝ :=
  ι j (e, collapseChart hN c (pointChart N x))

/-- The lifts over a chart after the derivative of the collapse along coordinates and times. -/
def chartLifts (hN : 0 < N) (c : (Fin n → ℝ) × (Fin a.len → ℝ) → ℝ)
    (Λ : Fin (k + 1) → (Fin r → ℝ) × (((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ)) →
      (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ))
    (j : Fin (k + 1)) (y : Point n a.len × (Fin r → ℝ)) :
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ) :=
  (Λ j (y.2, collapseChart hN c (pointChart N y.1))).comp
    (fibreDeriv (fun q ↦ (collapseChart hN c q).1) (pointChart N y.1))

variable {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {c : (Fin n → ℝ) × (Fin a.len → ℝ) → ℝ}

/-! ### The collapse along coordinates and times -/

namespace IsWallWidth

variable (hN : 0 < N) (hc : IsWallWidth σ c)
include hc

/-- The collapsed chart of a point is continuous over the intervals. -/
theorem continuousOn_collapseChart_pointChart :
    ContinuousOn (fun x : Point n a.len ↦ collapseChart hN c (pointChart N x))
      {x | timeParam x ∈ σ.family.intervals.box} :=
  (hc.contDiffOn_collapseChart hN).continuousOn.comp
    (((projLinear n N).continuous.comp continuous_fst).prodMk
      (continuous_simplexCoords.comp continuous_snd)).continuousOn fun _ hx ↦ mem_chartBox hx

/-- The collapse is smooth along coordinates and times. -/
theorem isSmoothAlongFibres_collapseChart :
    IsSmoothAlongFibres (fun q ↦ (collapseChart hN c q).1)
      {q : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) | (q.1.2, q.2) ∈ chartBox σ} := by
  have hU : IsOpen
      {q : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) | (q.1.2, q.2) ∈ chartBox σ} :=
    isOpen_chartBox.preimage (by fun_prop)
  exact IsSmoothAlongFibres.of_contDiffOn_prod hU
    (contDiff_fst.comp_contDiffOn (hc.contDiffOn_collapseChart hN))

/-- Within half of the width the collapse is the projection that kills the radial coordinate. -/
theorem fibreDeriv_collapseChart {q : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ)}
    (hq : (q.1.2, q.2) ∈ chartBox σ) (hr : |q.1.1 ⟨0, hN⟩| < c (q.1.2, q.2) / 2)
    (v : (Fin N → ℝ) × (Fin n → ℝ)) :
    fibreDeriv (fun q ↦ (collapseChart hN c q).1) q v = (update v.1 ⟨0, hN⟩ 0, v.2) := by
  classical
  let P : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
    ((ContinuousLinearMap.id ℝ (Fin N → ℝ)) -
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) ⟨0, hN⟩).smulRight
        (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ) : Fin N → ℝ)).prodMap
      (ContinuousLinearMap.id ℝ (Fin n → ℝ))
  have hP : ∀ w, P w = (update w.1 ⟨0, hN⟩ 0, w.2) := fun w ↦ by
    refine Prod.ext (funext fun p ↦ ?_) rfl
    rcases eq_or_ne p ⟨0, hN⟩ with rfl | hp <;> simp [P, *]
  have hev : (fun e ↦ (collapseChart hN c (e, q.2)).1) =ᶠ[𝓝 q.1] P := by
    have hb : ∀ᶠ e in 𝓝 q.1, (e.2, q.2) ∈ chartBox σ :=
      (isOpen_chartBox.preimage (continuous_snd.prodMk continuous_const)).mem_nhds hq
    have hcc : ContinuousAt (fun e : (Fin N → ℝ) × (Fin n → ℝ) ↦
        |e.1 ⟨0, hN⟩| - c (e.2, q.2) / 2) q.1 := by
      refine (Continuous.continuousAt (by fun_prop)).sub (ContinuousAt.div_const ?_ 2)
      exact ContinuousAt.comp (g := c) (f := fun e : (Fin N → ℝ) × (Fin n → ℝ) ↦ (e.2, q.2))
        (hc.smooth.continuousOn.continuousAt (isOpen_chartBox.mem_nhds hq))
        (Continuous.continuousAt (by fun_prop))
    filter_upwards [hb, hcc.eventually (gt_mem_nhds (sub_neg.2 hr))] with e he he'
    rw [hP]
    show (update e.1 ⟨0, hN⟩ (collapseRadial (c (e.2, q.2)) (e.1 ⟨0, hN⟩)), e.2) = _
    rw [collapseRadial_eq_zero (hc.pos _ he) (sub_neg.1 he').le]
  rw [← hP]
  exact DFunLike.congr_fun
    ((P.hasFDerivAt.congr_of_eventuallyEq hev).fderiv :
      fibreDeriv (fun q ↦ (collapseChart hN c q).1) q = P) v

/-- Folding a point folds the derivative of the collapse. -/
theorem fibreDeriv_collapseChart_foldOne {x : Point n a.len}
    (hx : timeParam x ∈ σ.family.intervals.box) (v : (Fin N → ℝ) × (Fin n → ℝ)) :
    fibreDeriv (fun q ↦ (collapseChart hN c q).1) (pointChart N x) v =
      fibreDeriv (fun q ↦ (collapseChart hN c q).1) (pointChart N (foldOne x))
        (fun q ↦ if (q : ℕ) = 0 ∧ x.1.1 0 < 0 then -v.1 q else v.1 q, v.2) := by
  classical
  set f₀ : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) → (Fin N → ℝ) × (Fin n → ℝ) :=
    fun q ↦ (collapseChart hN c q).1 with hf₀
  have hf := hc.isSmoothAlongFibres_collapseChart hN
  by_cases h0 : x.1.1 0 < 0
  · let F : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
      (ContinuousLinearMap.pi fun q : Fin N ↦ if (q : ℕ) = 0 then
        -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) q
        else ContinuousLinearMap.proj q).prodMap (ContinuousLinearMap.id ℝ (Fin n → ℝ))
    have hF : ∀ w : (Fin N → ℝ) × (Fin n → ℝ),
        F w = (fun q : Fin N ↦ if (q : ℕ) = 0 then -w.1 q else w.1 q, w.2) := fun w ↦ by
      refine Prod.ext (funext fun q ↦ ?_) rfl
      by_cases hq : (q : ℕ) = 0 <;> simp [F, hq]
    have hFx : F (pointChart N x).1 = (pointChart N (foldOne x)).1 := by
      rw [hF]
      refine Prod.ext (funext fun q ↦ ?_) rfl
      show (if (q : ℕ) = 0 then -x.1.1 q else x.1.1 q) = if (q : ℕ) < 1 then |x.1.1 q| else _
      by_cases hq : (q : ℕ) = 0 <;> simp [hq, abs_of_neg h0]
    have heven : (fun e ↦ f₀ (e, (pointChart N x).2)) =
        (fun e ↦ f₀ (e, (pointChart N x).2)) ∘ F := funext fun e ↦ by
      refine Prod.ext (funext fun q ↦ ?_) (by simp [hf₀, collapseChart, hF])
      by_cases hq : q = ⟨0, hN⟩
      · subst hq
        simp [hf₀, collapseChart, hF, collapseRadial_neg]
      · have hq' : ¬(q : ℕ) = 0 := fun h ↦ hq (Fin.ext h)
        simp [hf₀, collapseChart, hF, hq, hq']
    have hd : HasFDerivAt (fun e ↦ f₀ (e, (pointChart N x).2))
        (fibreDeriv f₀ (pointChart N (foldOne x))) (F (pointChart N x).1) := by
      rw [hFx]
      exact hf.hasFDerivAt (q := pointChart N (foldOne x)) (mem_chartBox hx)
    have h1 := (hd.comp (pointChart N x).1 F.hasFDerivAt).fderiv
    rw [← heven] at h1
    show fderiv ℝ (fun e ↦ f₀ (e, (pointChart N x).2)) (pointChart N x).1 v = _
    rw [h1, ContinuousLinearMap.comp_apply, hF]
    simp [h0]
  · simp [show foldOne x = x by
      rw [← setRadial_abs, abs_of_nonneg (not_lt.1 h0)]
      simp [setRadial], h0]

end IsWallWidth

/-! ### Offsets from an embedding -/

variable {D : Set (((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ))}
  {π : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) → (Fin N → ℝ) × (Fin n → ℝ)}
  {u : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) → FrameClass X}

namespace IsDoubleChart

variable (hch : IsDoubleChart σ D π u) (hk : k < n) (hσ : IsClassConfig σ)
  (hc : IsWallWidth σ c) {x : Point n a.len} (hx : x ∈ doubleOn σ univ)
include hch hk hσ hc hx

/-- The collapsed chart of a point of the doubles is the chart of a point of the doubles. -/
theorem collapseChart_mem : collapseChart hch.pos c (pointChart N x) ∈ D ∧
    chartPoint (collapseChart hch.pos c (pointChart N x)) ∈ doubleOn σ univ := by
  obtain ⟨-, β, hβ⟩ := hx
  have hbox := (hσ.isBordismFamilyOfDim_doubleOn hk.le).mem_box x ⟨trivial, β, hβ⟩
  have hmem : collapsePoint c x ∈ doubleOn σ univ :=
    ⟨trivial, β, (hc.collapsePoint_mem hk.le hσ hbox β).2 hβ⟩
  rw [← pointChart_collapsePoint hch.pos]
  exact ⟨hch.mem _ hmem, (chartPoint_pointChart (hch.base _ hmem)).symm ▸ hmem⟩

/-- The links over a point are those over its collapsed chart. -/
theorem mem_pointLink_iff_mem_linkFamily {j : Fin (k + 1)} {e : Fin M → ℝ} :
    e ∈ pointLink σ j M x ↔
      (e, collapseChart hch.pos c (pointChart N x)) ∈ linkFamily X u D M j := by
  have hD := (hch.collapseChart_mem hk hσ hc hx).1
  show (∃ b ∈ pointClasses σ x, _) ↔ _ ∧ _
  simp [hch.pointClasses_eq hx, hch.apply_collapseChart hk hσ hch.pos hc hx, hD]

/-- The images over a point are those over its collapsed chart. -/
theorem mem_offsetImages_chartOffsets {j : Fin (k + 1)} {b : Fin r → ℝ}
    {ι : Fin (k + 1) →
      (Fin M → ℝ) × (((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ)) → (Fin r → ℝ)} :
    (x, b) ∈ offsetImages σ univ (chartOffsets hch.pos c ι) j ↔
      (b, collapseChart hch.pos c (pointChart N x)) ∈ embImage ι (linkFamily X u D M) j := by
  constructor
  · rintro ⟨-, e, he, h⟩
    exact ⟨_, (hch.mem_pointLink_iff_mem_linkFamily hk hσ hc hx).1 he, Prod.ext h.symm rfl⟩
  · rintro ⟨⟨e, s⟩, he, h⟩
    obtain ⟨h₁, rfl⟩ := Prod.mk.inj h
    exact ⟨hx, e, (hch.mem_pointLink_iff_mem_linkFamily hk hσ hc hx).2 he, h₁.symm⟩

end IsDoubleChart

variable {hM : k ≤ M} {hr : k ≤ r}
  {ι : Fin (k + 1) →
    (Fin M → ℝ) × (((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ)) → (Fin r → ℝ)}
  {Λ : Fin (k + 1) → (Fin r → ℝ) × (((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ)) →
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)}
  {ε w w' : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) → ℝ}

/-- The images over the points form families of manifolds, to which the lifts take the tangent
vectors. -/
theorem IsDoubleChart.isFamilyOver_chartOffsets (hk : k < n) (hσ : IsClassConfig σ)
    (hch : IsDoubleChart σ D π u) (hc : IsWallWidth σ c)
    (hS : (linkStrataCoords hM).IsBanded (fun j ↦ k - (j : ℕ)) (linkFamily X u D M) D ε)
    (hι : (linkStrataCoords hM).IsBandedEmbedding (linkStrataCoords hr)
      (linkFamily X u D M) D w ι)
    (hsm : ∀ j : Fin (k + 1),
      IsSmoothAlongFst (k - (j : ℕ)) (embImage ι (linkFamily X u D M) j))
    (hbdd : ∀ j, Bornology.IsBounded (Prod.fst '' (embImage ι (linkFamily X u D M) j ∩
      {q | chartPoint q.2 ∈ doubleOn σ univ})))
    (htan : ∀ j, ∀ q ∈ embImage ι (linkFamily X u D M) j, ∀ v,
      (Λ j q v, v) ∈ StrataCoords.tangent (overSnd (embImage ι (linkFamily X u D M) j))
        ((q.1, q.2.1), q.2.2))
    (j : Fin (k + 1)) :
    IsFamilyOver (n - k) (k - (j : ℕ)) (doubleOn σ univ)
        (offsetImages σ univ (chartOffsets hch.pos c ι) j) ∧
      ∀ y ∈ offsetImages σ univ (chartOffsets hch.pos c ι) j,
        ∀ v ∈ verticalTangent (doubleOn σ univ) y.1,
          (v, chartLifts hch.pos c Λ j y (projLinear n N v)) ∈
            overTangent (offsetImages σ univ (chartOffsets hch.pos c ι) j) y := by
  classical
  set S := linkFamily X u D M
  set φ : Point n a.len → ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) :=
    fun x ↦ collapseChart hch.pos c (pointChart N x) with hφ
  set f₀ : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) → (Fin N → ℝ) × (Fin n → ℝ) :=
    fun q ↦ (collapseChart hch.pos c q).1 with hf₀
  have hfam := hσ.isBordismFamilyOfDim_doubleOn (σ := σ) hk.le
  have hf := hc.isSmoothAlongFibres_collapseChart hch.pos
  have hbox : ∀ x ∈ doubleOn σ univ, timeParam x ∈ σ.family.intervals.box := hfam.mem_box
  have hsx := continuous_simplexCoords (l := a.len)
  have hWo : IsOpen {x : Point n a.len | timeParam x ∈ σ.family.intervals.box} :=
    σ.family.intervals.isOpen_box.preimage continuous_timeParam
  have hφc := hc.continuousOn_collapseChart_pointChart hch.pos
  have hφD : MapsTo φ (doubleOn σ univ) D := fun x hx ↦ (hch.collapseChart_mem hk hσ hc hx).1
  have himg : ∀ {j : Fin (k + 1)} {y : Point n a.len × (Fin r → ℝ)}, y.1 ∈ doubleOn σ univ →
      (y ∈ offsetImages σ univ (chartOffsets hch.pos c ι) j ↔ (y.2, φ y.1) ∈ embImage ι S j) :=
    fun {j y} hy ↦ hch.mem_offsetImages_chartOffsets (j := j) (x := y.1) (b := y.2) hk hσ hc hy
  -- the chart for the families
  obtain ⟨N₀, hN₀⟩ := hfam.exists_chart_le
  obtain ⟨hzero, hsub⟩ := hN₀ (max N N₀) (le_max_right _ _)
  set N' := max N N₀
  let p : (Fin N' → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
    (projLinear n N).comp (inclLinear n N')
  have hp : ∀ q, pointChart N (inclPoint (l := a.len) N' q) = (p q.1, simplexCoords q.2) :=
    fun q ↦ by rw [inclPoint_eq]; rfl
  let U : Set (((Fin N' → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex a.len) :=
    {q | ((p q.1).2, simplexCoords q.2) ∈ chartBox σ}
  have hU : IsOpen U := isOpen_chartBox.preimage (by fun_prop)
  let f : ((Fin N' → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex a.len →
      (Fin N → ℝ) × (Fin n → ℝ) := fun q ↦ f₀ (p q.1, simplexCoords q.2)
  have hfs : IsSmoothAlongFibres f U := by
    have hU₀ : IsOpen {q : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) |
        (q.1.2, q.2) ∈ chartBox σ} := isOpen_chartBox.preimage (by fun_prop)
    show IsSmoothAlongFibres (fun q : ((Fin N' → ℝ) × (Fin n → ℝ)) ×
      Canon.TopologicalSimplex a.len ↦ (collapseChart hch.pos c (p q.1, simplexCoords q.2)).1) U
    have h₁ := IsSmoothAlongFibres.comp_right (E' := (Fin N' → ℝ) × (Fin n → ℝ)) hU₀ hf p
    have h₂ := h₁.pullback (P' := Canon.TopologicalSimplex a.len) hsx
    exact h₂
  have hM'U : inclPoint N' ⁻¹' doubleOn σ univ ⊆ U := fun q hq ↦ by
    have h := mem_chartBox (hbox _ hq)
    have e := hp q
    simp only [pointChart, Prod.mk.injEq] at e
    show ((p q.1).2, simplexCoords q.2) ∈ chartBox σ
    rwa [← e.1, ← e.2]
  have hfφ : ∀ q, φ (inclPoint N' q) = (f q, simplexCoords q.2) := fun q ↦ by
    simp only [hφ, hp]
    rfl
  have hfM : ∀ q ∈ inclPoint N' ⁻¹' doubleOn σ univ, (f q, simplexCoords q.2) ∈ D :=
    fun q hq ↦ hfφ q ▸ hφD hq
  set R := offsetImages σ univ (chartOffsets hch.pos c ι) j
  let sw := ContinuousLinearEquiv.prodComm ℝ ((Fin N → ℝ) × (Fin n → ℝ)) (Fin r → ℝ)
  let K' : Set ((((Fin N → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ)) × (Fin a.len → ℝ)) :=
    Prod.map sw id ⁻¹' overSnd (embImage ι S j)
  have hK : IsFibrewiseSubmanifold (finrank ℝ ((Fin N → ℝ) × (Fin n → ℝ)) + (k - (j : ℕ))) K' :=
    by rw [add_comm]; exact (hsm j).submanifold.preimage_continuousLinearEquiv sw
  have hsubK : ∀ q ∈ K', (q.1.1, q.2) ∈ D := fun q hq ↦ by
    obtain ⟨z, hz, he⟩ := hq
    have h : z.2 = (q.1.1, q.2) := congrArg Prod.snd he
    exact h ▸ hS.dom j z hz
  have htanK : ∀ q ∈ K', ∀ v,
      (v, Λ j (q.1.2, (q.1.1, q.2)) v) ∈ fibreSpan K' q := fun q hq v ↦ by
    have h := htan j (q.1.2, (q.1.1, q.2)) hq v
    refine (Submodule.span_le (p := (fibreSpan K' q).comap
      (ContinuousLinearEquiv.prodComm ℝ (Fin r → ℝ)
        ((Fin N → ℝ) × (Fin n → ℝ))).toContinuousLinearMap.toLinearMap)).2
      (fun z hz ↦ Submodule.subset_span ?_) h
    exact mapsTo_tangentConeAt (S := {e | (e, q.2) ∈ overSnd (embImage ι S j)})
      (T := {x | (x, q.2) ∈ K'}) (ContinuousLinearEquiv.prodComm ℝ (Fin r → ℝ)
        ((Fin N → ℝ) × (Fin n → ℝ))).toContinuousLinearMap (fun y hy ↦ hy) _ hz
  have hR : totalChart N' R = {q | (q.1.1, q.2) ∈ inclPoint N' ⁻¹' doubleOn σ univ ∧
      ((f (q.1.1, q.2), q.1.2), simplexCoords q.2) ∈ K'} := by
    ext q
    constructor
    · intro hq
      refine ⟨hq.1, ?_⟩
      have h := (himg (j := j) (y := (inclPoint N' (q.1.1, q.2), q.1.2)) hq.1).1 hq
      rwa [hfφ] at h
    · rintro ⟨hq₁, hq₂⟩
      show (inclPoint N' (q.1.1, q.2), q.1.2) ∈ R
      rw [himg (j := j) (y := (inclPoint N' (q.1.1, q.2), q.1.2)) hq₁, hfφ]
      exact hq₂
  obtain ⟨hfamR, hliftR⟩ := isFibrewiseSubmanifold_pullbackOver
    (isFibrewiseSubmanifold_of_isOpen hch.isOpen) hK hsubK
    (fun q hq v _ ↦ ⟨_, htanK q hq v, rfl⟩) hsub hsx hU hfs hM'U hfM
  rw [← hR] at hfamR hliftR
  have hRz : ∀ x ∈ R, ∀ i, N' ≤ i → x.1.1.1 i = 0 := fun x hx ↦ hzero _ hx.1
  have hboth : ∀ y ∈ R, ∀ v ∈ verticalTangent (doubleOn σ univ) y.1,
      (v, chartLifts hch.pos c Λ j y (projLinear n N v)) ∈ overTangent R y := by
    rintro ⟨x, b⟩ hy v hv
    obtain ⟨⟨q, s⟩, rfl⟩ := exists_inclPoint (hzero _ hy.1)
    rw [verticalTangent_inclPoint hzero] at hv
    obtain ⟨v, hv, rfl⟩ := hv
    have hmem : ((q, b), s) ∈ totalChart N' R := hy
    have hK' : ((f (q, s), b), simplexCoords s) ∈ K' := (hR ▸ hmem).2
    have hd₀ : HasFDerivAt (fun e ↦ f₀ (e, simplexCoords s))
        (fibreDeriv f₀ (p q, simplexCoords s)) (p q) :=
      hf.hasFDerivAt (q := (p q, simplexCoords s)) (hM'U (a := (q, s)) hy.1)
    have hd : fibreDeriv f (q, s) = (fibreDeriv f₀ (p q, simplexCoords s)).comp p :=
      (hd₀.comp q p.hasFDerivAt).fderiv
    have h := (hliftR _ hmem).2 v hv _ (htanK _ hK' (fibreDeriv f (q, s) v))
    refine overTangent_inclPair hRz (q, b) s ▸ ⟨_, h, Prod.ext rfl ?_⟩
    show Λ j (b, (f (q, s), simplexCoords s)) (fibreDeriv f (q, s) v) =
      Λ j (b, φ (inclPoint N' (q, s)))
        (fibreDeriv f₀ (pointChart N (inclPoint N' (q, s))) (p v))
    rw [hfφ, hp, hd]
    rfl
  refine ⟨⟨fun x hx ↦ hx.1, ⟨N', hzero, hfamR⟩,
    fun y hy v hv ↦ ⟨_, hboth y hy v hv, rfl⟩, fun x hx hxM ↦ ?_, ?_⟩, hboth⟩
  · obtain ⟨K₀, hK₀, hK₀D, hK₀c⟩ := local_compact_nhds (hch.isOpen.mem_nhds (hφD hxM))
    have hC : IsCompact (embImage ι S j ∩ Prod.snd ⁻¹' K₀) := by
      have : embImage ι S j ∩ Prod.snd ⁻¹' K₀ =
          (fun q ↦ (ι j q, q.2)) '' (S j ∩ Prod.snd ⁻¹' K₀) := by
        ext z
        constructor
        · rintro ⟨⟨q, hq, rfl⟩, hz⟩
          exact ⟨q, ⟨hq, hz⟩, rfl⟩
        · rintro ⟨q, ⟨hq, hqK⟩, rfl⟩
          exact ⟨⟨q, hq, rfl⟩, hqK⟩
      rw [this]
      exact (hS.compact j K₀ hK₀D hK₀c).image_of_continuousOn
        (((hι.smooth j).continuousOn.mono fun q hq ↦ hK₀D hq.2).prodMk continuousOn_snd)
    have hev : ∀ᶠ z in 𝓝 x, timeParam z.1 ∈ σ.family.intervals.box ∧ φ z.1 ∈ K₀ := by
      have hW := hWo.mem_nhds (hbox _ hxM)
      exact ((continuous_fst.continuousAt.eventually hW).and
        (((hφc.continuousAt hW).comp' continuous_fst.continuousAt).eventually hK₀))
    refine (himg (j := j) (y := x) hxM).2 (hC.isClosed.mem_of_frequently_of_tendsto
      (f := fun z : Point n a.len × (Fin r → ℝ) ↦ (z.2, φ z.1)) (b := 𝓝 x) ?_ ?_).1
    · exact ((mem_closure_iff_frequently.1 hx).and_eventually hev).mono
        fun z hz ↦ ⟨(himg (j := j) (y := z) hz.1.1).1 hz.1, hz.2.2⟩
    · exact continuous_snd.continuousAt.prodMk ((hφc.continuousAt
        (hWo.mem_nhds (hbox _ hxM))).comp' continuous_fst.continuousAt)
  · refine (hbdd j).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, ⟨(himg (j := j) (y := y) hy.1).1 hy, (hch.collapseChart_mem hk hσ hc hy.1).2⟩, rfl⟩

/-- **Offsets on all parameters.** An embedding of the doubles of the links over a double chart,
with bounded images smooth along coordinates and times over the doubles, and lifts to them give
offsets on all parameters. -/
theorem IsDoubleChart.isOffsetData_chartOffsets (hk : k < n) (hσ : IsClassConfig σ)
    (hch : IsDoubleChart σ D π u) (hc : IsWallWidth σ c)
    (hlinks : ∀ q ∈ D, ∀ j, ∀ e ∈ linkDoubleSet X j (u q), ∀ p, M ≤ p → e p = 0)
    (hS : (linkStrataCoords hM).IsBanded (fun j ↦ k - (j : ℕ)) (linkFamily X u D M) D ε)
    (hι : (linkStrataCoords hM).IsBandedEmbedding (linkStrataCoords hr)
      (linkFamily X u D M) D w ι)
    (hsm : ∀ j : Fin (k + 1),
      IsSmoothAlongFst (k - (j : ℕ)) (embImage ι (linkFamily X u D M) j))
    (hbdd : ∀ j, Bornology.IsBounded (Prod.fst '' (embImage ι (linkFamily X u D M) j ∩
      {q | chartPoint q.2 ∈ doubleOn σ univ})))
    (hw' : ContinuousOn w' D) (hw'0 : ∀ q ∈ D, 0 < w' q)
    (hcont : ∀ j, ContinuousOn (Λ j) (embImage ι (linkFamily X u D M) j))
    (htan : ∀ j, ∀ q ∈ embImage ι (linkFamily X u D M) j, ∀ v,
      (Λ j q v, v) ∈ StrataCoords.tangent (overSnd (embImage ι (linkFamily X u D M) j))
        ((q.1, q.2.1), q.2.2))
    (hsupp : ∀ j, ∀ q ∈ embImage ι (linkFamily X u D M) j, ∀ v,
      (linkStrataCoords hr).proj j (Λ j q v) = Λ j q v)
    (hflip : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc →
      ∀ q ∈ embImage ι (linkFamily X u D M) j, ∀ v,
        Λ j ((linkStrataCoords hr).flip i q.1, q.2) v = (linkStrataCoords hr).flip i (Λ j q v))
    (hband : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc →
      ∀ q ∈ embImage ι (linkFamily X u D M) j, |(linkStrataCoords hr).radial i q.1| < w' q.2 →
        (∀ t : ℝ, |t| < w' q.2 → Λ j ((linkStrataCoords hr).slide i t q.1, q.2) = Λ j q) ∧
        ∀ v, (linkStrataCoords hr).radial i (Λ j q v) = 0 ∧
          (linkStrataCoords hr).proj i.succ (Λ j q v) =
            Λ i.succ ((linkStrataCoords hr).proj i.succ q.1, q.2) v) :
    IsOffsetData σ univ (chartOffsets hch.pos c ι) (chartLifts hch.pos c Λ) hM hr := by
  classical
  set S := linkFamily X u D M
  set φ : Point n a.len → ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) :=
    fun x ↦ collapseChart hch.pos c (pointChart N x) with hφ
  set f₀ : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) → (Fin N → ℝ) × (Fin n → ℝ) :=
    fun q ↦ (collapseChart hch.pos c q).1 with hf₀
  have hfam := hσ.isBordismFamilyOfDim_doubleOn (σ := σ) hk.le
  have hf := hc.isSmoothAlongFibres_collapseChart hch.pos
  have hbox : ∀ x ∈ doubleOn σ univ, timeParam x ∈ σ.family.intervals.box := hfam.mem_box
  have hsx := continuous_simplexCoords (l := a.len)
  have hpc : Continuous (pointChart (a := a) (n := n) N) :=
    ((projLinear n N).continuous.comp continuous_fst).prodMk (hsx.comp continuous_snd)
  have hφc := hc.continuousOn_collapseChart_pointChart hch.pos
  have hφc' : ContinuousOn φ (doubleOn σ univ) := hφc.mono hbox
  have hφD : MapsTo φ (doubleOn σ univ) D := fun x hx ↦ (hch.collapseChart_mem hk hσ hc hx).1
  have hlink : ∀ {j : Fin (k + 1)} {x : Point n a.len} {e : Fin M → ℝ}, x ∈ doubleOn σ univ →
      (e ∈ pointLink σ j M x ↔ (e, φ x) ∈ S j) := fun hx ↦
    hch.mem_pointLink_iff_mem_linkFamily hk hσ hc hx
  have himg : ∀ {j : Fin (k + 1)} {y : Point n a.len × (Fin r → ℝ)}, y.1 ∈ doubleOn σ univ →
      (y ∈ offsetImages σ univ (chartOffsets hch.pos c ι) j ↔ (y.2, φ y.1) ∈ embImage ι S j) :=
    fun {j y} hy ↦ hch.mem_offsetImages_chartOffsets (j := j) (x := y.1) (b := y.2) hk hσ hc hy
  -- folding
  have hfold : ∀ x : Point n a.len, φ (foldOne x) = φ x := fun x ↦ by
    simp only [hφ, ← pointChart_collapsePoint hch.pos, collapsePoint_foldOne]
  have key := fun j ↦ hch.isFamilyOver_chartOffsets hk hσ hc hS hι hsm hbdd htan j
  -- the width
  let η : Point n a.len → ℝ := fun x ↦ min (ε (φ x)) (min (w (φ x)) (w' (φ x)))
  refine
    { links := fun x hx b hb j e he ↦ ?_
      base := hch.base
      smooth := fun j ↦ ⟨fun x hx ↦ ?_, fun i ↦ ?_⟩
      injOn := fun j x hx e he e' he' h ↦ hι.injOn j (φ x) (hφD hx) ((hlink hx).1 he)
        ((hlink hx).1 he') h
      immersive := fun j x hx e he v hv h ↦ ?_
      fold := fun j x _ e _ ↦ congrArg (fun q ↦ ι j (e, q)) (hfold x).symm
      lift_fold := fun j y hy v ↦ ?_
      support := fun j x hx e he ↦
        ⟨hι.support j _ ((hlink hx).1 he), fun v ↦ hsupp j _ ⟨_, (hlink hx).1 he, rfl⟩ _⟩
      flip := fun i j hij x hx e he ↦
        ⟨hι.flip i j hij _ ((hlink hx).1 he),
          fun v ↦ hflip i j hij _ ⟨_, (hlink hx).1 he, rfl⟩ _⟩
      sign := fun i j hij x hx e he ↦ hι.sign i j hij _ ((hlink hx).1 he)
      bands := ⟨η, ?_, fun x hx ↦ ?_, fun i j hij x hx e he ↦ ?_⟩
      family := fun j ↦ (key j).1.isFamilyOverOn _
      lift := fun j ↦ (key j).2
      continuous_lift := fun j ↦ ?_
      ray := fun q₀ hq₀ _ ↦ ?_ }
  · rw [hch.pointClasses_eq hx, mem_singleton_iff] at hb
    exact hlinks _ (hch.mem x hx) j e (hb ▸ he)
  · exact contDiff_iff_contDiffAt.2 fun e ↦ (hι.smooth j).1 (e, φ x) (hφD hx)
  · exact ((hι.smooth j).2 i).comp
      (continuousOn_snd.prodMk (hφc'.comp continuousOn_fst fun q hq ↦ hq.1))
      fun q hq ↦ hφD hq.1
  · exact hι.immersive j _ ((hlink hx).1 he)
      (show v ∈ StrataCoords.tangent (S j) (e, φ x) by
        have : {e' : Fin M → ℝ | (e', φ x) ∈ S j} = pointLink σ j M x :=
          Set.ext fun e' ↦ (hlink hx).symm
        simpa [StrataCoords.tangent, this] using hv)
      (zero_mem _) (h.trans (map_zero _).symm)
  · show Λ j (y.2, φ y.1) (fibreDeriv f₀ (pointChart N y.1) v) =
      Λ j (y.2, φ (foldOne y.1)) (fibreDeriv f₀ (pointChart N (foldOne y.1)) _)
    rw [hfold, hc.fibreDeriv_collapseChart_foldOne hch.pos (hbox _ hy.1)]
  · exact ((hS.continuous_width.comp hφc' hφD).inf
      ((hι.continuous_width.comp hφc' hφD).inf (hw'.comp hφc' hφD)))
  · exact lt_min (hS.width_pos _ (hφD hx))
      (lt_min (hι.width_pos _ (hφD hx)) (hw'0 _ (hφD hx)))
  · have hq := (hlink hx).1 he
    have hle : η x ≤ ε (φ x) ∧ η x ≤ w (φ x) ∧ η x ≤ w' (φ x) :=
      ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    have hrad : |(linkStrataCoords hM).radial i e| < w (φ x) →
        (linkStrataCoords hr).radial i (ι j (e, φ x)) = (linkStrataCoords hM).radial i e :=
      fun h ↦ by
        have h' := congrArg ((linkStrataCoords hr).radial i) (hι.slide i j hij _ hq h _ h)
        rwa [StrataCoords.radial_slide, if_pos rfl,
          show (linkStrataCoords hM).slide i ((linkStrataCoords hM).radial i e) e = e by
            simp [StrataCoords.slide]] at h'
    refine ⟨fun hge ↦ ?_, fun hlt ↦ ?_⟩
    · rcases lt_or_ge |(linkStrataCoords hM).radial i e| (w (φ x)) with h | h
      · exact hge.trans_eq (congrArg abs (hrad h)).symm
      · exact hle.2.1.trans (hι.outside i j hij _ hq h)
    · have h₁ := hlt.trans_le hle.1
      have h₂ := hlt.trans_le hle.2.1
      obtain ⟨hΛs, hΛv⟩ := hband i j hij (ι j (e, φ x), φ x) ⟨_, hq, rfl⟩
        (by rw [hrad h₂]; exact hlt.trans_le hle.2.2)
      refine ⟨(hlink hx).2 (hS.proj_mem i j hij _ hq h₁), hι.proj i j hij _ hq h₂,
        fun t ht ↦ ⟨(hlink hx).2 (hS.slide_mem i j hij _ hq h₁ t (ht.trans_le hle.1)),
          hι.slide i j hij _ hq h₂ t (ht.trans_le hle.2.1), ?_⟩, fun v ↦ ?_⟩
      · exact congrArg (fun T : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ) ↦
          T.comp (fibreDeriv f₀ (pointChart N x))) (hΛs t (ht.trans_le hle.2.2))
      · exact hΛv _
  · show ContinuousOn (fun y : Point n a.len × (Fin r → ℝ) ↦
      (Λ j (y.2, φ y.1)).comp (fibreDeriv f₀ (pointChart N y.1))) _
    refine ContinuousOn.clm_comp ?_ ?_
    · refine (hcont j).comp (f := fun y : Point n a.len × (Fin r → ℝ) ↦ (y.2, φ y.1)) ?_
        fun y hy ↦ (himg (j := j) (y := y) hy.1).1 hy
      exact continuousOn_snd.prodMk (hφc'.comp continuousOn_fst fun y hy ↦ hy.1)
    · exact ((hf.fibreDeriv (isOpen_chartBox.preimage (by fun_prop))).continuousOn.comp
        (hpc.comp continuous_fst).continuousOn fun y hy ↦ mem_chartBox (hbox _ hy.1))
  · have hc₀ := hc.pos _ (mem_chartBox (x := ((0, q₀.1), q₀.2)) hq₀)
    refine ⟨σ.family.intervals.box ∩
      (fun q ↦ c (q.1, simplexCoords q.2)) ⁻¹' Ioi (c (q₀.1, simplexCoords q₀.2) / 2),
      ?_, ⟨hq₀, half_lt_self hc₀⟩, c (q₀.1, simplexCoords q₀.2) / 4, by linarith,
      ?_⟩
    · exact (hc.smooth.continuousOn.comp
        (continuous_fst.prodMk (hsx.comp continuous_snd)).continuousOn
        fun q hq ↦ mem_chartBox (x := ((0, q.1), q.2)) hq).isOpen_inter_preimage
          σ.family.intervals.isOpen_box isOpen_Ioi
    intro x hx hxO hx0 x₀ j e _
    obtain ⟨hxb, hxc⟩ := hxO
    have hxc' : c (q₀.1, simplexCoords q₀.2) / 2 < c (x.1.2, simplexCoords x.2) := hxc
    have hx0' : |x.1.1 0| < c (x.1.2, simplexCoords x.2) / 2 := by linarith
    have hz : φ x = φ x₀ := by
      refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
      show update (pointChart N x).1.1 ⟨0, hch.pos⟩
          (collapseRadial (c (x.1.2, simplexCoords x.2)) (x.1.1 0)) q =
        update (pointChart N x₀).1.1 ⟨0, hch.pos⟩
          (collapseRadial (c (x.1.2, simplexCoords x.2)) (update x.1.1 0 (0 : ℝ) 0)) q
      rw [collapseRadial_eq_zero (hc.pos _ (mem_chartBox hxb)) hx0'.le, update_self,
        collapseRadial_eq_zero (hc.pos _ (mem_chartBox hxb)) (by simp; linarith)]
      by_cases hq : q = ⟨0, hch.pos⟩
      · simp [hq]
      · have hq' : (q : ℕ) ≠ 0 := fun h ↦ hq (Fin.ext h)
        simp [pointChart, projLinear, hq, x₀, hq']
    have hd : ∀ v, fibreDeriv f₀ (pointChart N x) v = (update v.1 ⟨0, hch.pos⟩ 0, v.2) :=
      hc.fibreDeriv_collapseChart hch.pos (mem_chartBox hxb) hx0'
    have hd₀ : ∀ v, fibreDeriv f₀ (pointChart N x₀) v = (update v.1 ⟨0, hch.pos⟩ 0, v.2) :=
      hc.fibreDeriv_collapseChart hch.pos (mem_chartBox (x := x₀) hxb)
        (by
          show |update x.1.1 0 (0 : ℝ) 0| < c (x.1.2, simplexCoords x.2) / 2
          simp
          linarith [hc.pos _ (mem_chartBox hxb)])
    refine ⟨congrArg (fun q ↦ ι j (e, q)) hz, ?_, fun v hv₂ hv₁ ↦ ?_⟩
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      show Λ j (_, φ x) (fibreDeriv f₀ _ v) = Λ j (_, φ x₀) (fibreDeriv f₀ _ v)
      rw [hz, hd, hd₀]
    · show Λ j _ (fibreDeriv f₀ _ v) = 0
      rw [hd, show (update v.1 ⟨0, hch.pos⟩ (0 : ℝ), v.2) = 0 from
        Prod.ext (funext fun q ↦ by
          rcases eq_or_ne q ⟨0, hch.pos⟩ with rfl | hq
          · simp
          · simpa [hq] using hv₁ q fun h ↦ hq (Fin.ext h)) hv₂, map_zero]

end CobordismSingularities.Collar
