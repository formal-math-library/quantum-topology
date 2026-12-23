import Canon.CobordismGeneral.Generation.Proofs.Forms.Morse
import Canon.CobordismGeneral.Generation.Proofs.Forms.PatchCharts
import Canon.CobordismGeneral.Generation.Proofs.Steps.Reading
import Canon.CobordismGeneral.Sites.Proofs.Patches.Labelled

/-!
# Patches with new positions

Patches keep their domains, times and frames when their positions are replaced.  Their labelled
families then have at corresponding points the same critical charts up to positions, so the same
centres, the same data at them and the same readings.  When the new positions are a function of
the old points, every chart of the old family, with the new positions, is one of the new family,
so the forms of the old family are forms of the new one.

## Main definitions

* `CobordismProgram.Collar.reposition A c pos`: the patches with new positions.

## Main results

* `CobordismProgram.Collar.isPlaced_reposition`: they are placed.
* `CobordismProgram.Collar.isCriticalIn_reposition_iff`, `isCentre_reposition_iff`,
  `readAt_reposition`: the data at corresponding points.
* `CobordismProgram.Collar.isPatchOf_reposition`, `isMorseForm_reposition`: charts and forms.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismGeneral (labelType CriticalData IsCriticalIn IsKernelDetermined criticalData
  planeChart IsFrameChart)
open CobordismGeneral.Sites (labelled value_labelled IsPatchOf isPatchOf_labelled)
open CobordismGeneral.Generation (Coord IsReadable readAt readAt_eq criticalData_congr
  isCentre_iff_exists_frameChart IsMorseForm morseForms rowDir)
open CobordismLow (Opens.value)
open scoped Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Collar

variable {n m : ℕ} {P : Type*} [TopologicalSpace P]

/-- Patches with new positions. -/
abbrev reposition (A : Patches P n m) (c : ℕ)
    (pos : Fin A.num → Coord n × P → Fin c → ℝ) : Patches P n m where
  num := A.num
  coords := c
  label := A.label
  dom := A.dom
  param i q := (pos i q, A.time i q)
  frame := A.frame

variable {A : Patches P n m} {c : ℕ} {pos : Fin A.num → Coord n × P → Fin c → ℝ}

/-- The derivative is that of the positions and that of the times. -/
theorem deriv_reposition {i : Fin A.num} {q : Coord n × P} (hpos : IsSmoothAlongFibres (pos i)
    (A.dom i)) (hsmooth : IsSmoothAlongFibres (A.param i) (A.dom i)) (hq : q ∈ A.dom i) :
    (reposition A c pos).deriv i q =
      (fibreDeriv (pos i) q).prod ((ContinuousLinearMap.snd ℝ _ _).comp (A.deriv i q)) := by
  exact ((hpos.hasFDerivAt hq).prodMk (hsmooth.hasFDerivAt hq).snd).fderiv

variable {k : Fin n → ℕ} {D : MovingGrid P k} (hA : A.IsPlaced D)
  (hpos : ∀ i, IsSmoothAlongFibres (pos i) (A.dom i))

include hA hpos in
/-- **Patches with new positions are placed** when the positions are bounded and with the times
determine the coordinates and are immersive. -/
theorem isPlaced_reposition
    (hinj : ∀ {s : P} {i i' : Fin A.num} {u u' : Coord n}, (u, s) ∈ A.dom i → (u', s) ∈ A.dom i' →
      pos i (u, s) = pos i' (u', s) → A.time i (u, s) = A.time i' (u', s) → i = i' ∧ u = u')
    (himm : ∀ i, ∀ q ∈ A.dom i, ∀ v, fibreDeriv (pos i) q v = 0 → (A.deriv i q v).2 = 0 → v = 0)
    (hbdd : ∀ i, Bornology.IsBounded (pos i '' A.dom i)) :
    (reposition A c pos).IsPlaced D where
  isOpen := hA.isOpen
  smooth i := (hpos i).prodMk ((hA.smooth i).comp_left (ContinuousLinearMap.snd ℝ _ _))
  continuousOn_frame := hA.continuousOn_frame
  inj hu hu' e := hinj hu hu' (Prod.ext_iff.1 e).1 (Prod.ext_iff.1 e).2
  injective_deriv {i q} hq := by
    rw [deriv_reposition (A := A) (hpos i) (hA.smooth i) hq]
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    exact himm i q hq v (Prod.ext_iff.1 hv).1 (Prod.ext_iff.1 hv).2
  frame_indep := hA.frame_indep
  mem_span := hA.mem_span
  proper := hA.proper
  bounded := hbdd
  regular {i q} hq r j hr w := by
    obtain ⟨v, hv⟩ := hA.regular hq r j hr w
    refine ⟨v, fun r' hr' ↦ ?_⟩
    rw [deriv_reposition (A := A) (hpos i) (hA.smooth i) hq]
    exact hv r' hr'

section Charts

variable {n : ℕ}

/-- Two frame charts at a point are critical together. -/
theorem critical_congr {S : Set (Bordism.Ambient (n + 1))} {x : Bordism.Ambient (n + 1)}
    {v : Fin (n + 1) → Bordism.Ambient (n + 1)} {c c' : Coord (n + 1) → Bordism.Ambient (n + 1)}
    (hc : IsFrameChart S x v c) (hc' : IsFrameChart S x v c')
    (h : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) :
    fderiv ℝ (fun ξ ↦ (c' ξ).2 (Fin.last n)) 0 = 0 :=
  (CobordismGeneral.fderiv_time_eq_zero_iff hc' _).2
    ((CobordismGeneral.fderiv_time_eq_zero_iff hc _).1 h)

/-- A condition reading the cubic term only on the kernel is decided by any frame chart. -/
theorem isCriticalIn_iff_frameChart {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a} {p : σ.family.total}
    {Q : CriticalData (n + 1) → Prop} (hQ : IsKernelDetermined Q)
    {c : Coord (n + 1) → Bordism.Ambient (n + 1)}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (Opens.value σ p).1 c) :
    IsCriticalIn Q σ p ↔ (fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 →
      Q (criticalData c (Opens.value σ p).2)) :=
  ⟨fun h ↦ h c hc, fun h _ hc' hcrit ↦
    (criticalData_congr hQ p hc' hc hcrit (critical_congr hc' hc hcrit)).2
      (h (critical_congr hc' hc hcrit))⟩

/-- The data of a chart depend on its times only. -/
theorem criticalData_congr_snd {c c' : Coord (n + 1) → Bordism.Ambient (n + 1)}
    {a a' : Fin (n + 1) → Coord (n + 1)} (h : (fun ξ ↦ (c ξ).2) = fun ξ ↦ (c' ξ).2) (ha : a = a') :
    criticalData c a = criticalData c' a' := by
  have hv : ∀ ξ, (c ξ).2 = (c' ξ).2 := congrFun h
  simp only [criticalData, hv, ha]

end Charts

section Data

variable {n : ℕ} {A : Patches P (n + 1) m} {c : ℕ}
  {pos : Fin A.num → Coord (n + 1) × P → Fin c → ℝ}
  {k : Fin (n + 1) → ℕ} {D : MovingGrid P k} [T2Space P] (hA : A.IsPlaced D)
  (hB : (reposition A c pos).IsPlaced D)
  {tag : Fin A.num → Coord (n + 1) × P → Fin (n + 1) → Coord (n + 1)}
  (ha : ∀ i, ContinuousOn (tag i) (A.dom i)) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P)) {i : Fin A.num} (hone : ∀ j, j = i)
  {x : (labelled hA ha g).family.total} {y : (labelled hB ha g).family.total} {u : Coord (n + 1)}
  (hu : (u, g x.1.2) ∈ A.dom i) (hx : A.point i (u, g x.1.2) = x.1.1)
  (hy : (reposition A c pos).point i (u, g x.1.2) = y.1.1) (hs : y.1.2 = x.1.2)

include hone hu hx hy hs in
/-- At corresponding points there are frame charts with one last time. -/
theorem exists_frameCharts_reposition :
    ∃ c₁ c₂, IsFrameChart (fibre (labelled hA ha g).family.total x.1.2) x.1.1
        (Opens.value (labelled hA ha g) x).1 c₁ ∧
      IsFrameChart (fibre (labelled hB ha g).family.total y.1.2) y.1.1
        (Opens.value (labelled hB ha g) y).1 c₂ ∧
      (Opens.value (labelled hB ha g) y).2 = (Opens.value (labelled hA ha g) x).2 ∧
      (fun ξ ↦ (c₂ ξ).2) = fun ξ ↦ (c₁ ξ).2 := by
  obtain ⟨⟨e, s⟩, hxm⟩ := x
  obtain ⟨⟨e', s'⟩, hym⟩ := y
  obtain rfl : s' = s := hs
  have hvA := value_labelled hA ha g ⟨(e, s'), hxm⟩ hu hx
  have hvB := value_labelled hB ha g ⟨(e', s'), hym⟩ hu hy
  have hcA := (isPatchOf_labelled hA ha g i hone).isFrameChart_planeChart (q := (u, s')) hu
    (x := ⟨(e, s'), hxm⟩) (by rw [inclPoint_eq]; exact Prod.ext hx rfl)
    (M := A.frame i (u, g s')) fun j ↦ by rw [hvA]; rfl
  have hcB := (isPatchOf_labelled hB ha g i hone).isFrameChart_planeChart (q := (u, s')) hu
    (x := ⟨(e', s'), hym⟩) (by rw [inclPoint_eq]; exact Prod.ext hy rfl)
    (M := A.frame i (u, g s')) fun j ↦ by rw [hvB]; rfl
  refine ⟨_, _, hcA.1, hcB.1, ?_, rfl⟩
  rw [hvA, hvB]

include hone hu hx hy hs in
/-- **Corresponding points satisfy the same conditions on critical data.** -/
theorem isCriticalIn_reposition_iff {Q : CriticalData (n + 1) → Prop}
    (hQ : IsKernelDetermined Q) :
    IsCriticalIn Q (labelled hB ha g) y ↔ IsCriticalIn Q (labelled hA ha g) x := by
  obtain ⟨c₁, c₂, h₁, h₂, hlab, ht⟩ := exists_frameCharts_reposition hA hB ha g hone hu hx hy hs
  have hlast : (fun ξ ↦ (c₂ ξ).2 (Fin.last n)) = fun ξ ↦ (c₁ ξ).2 (Fin.last n) :=
    funext fun ξ ↦ congrFun (congrFun ht ξ) _
  have hdata : criticalData c₂ (Opens.value (labelled hB ha g) y).2 =
      criticalData c₁ (Opens.value (labelled hA ha g) x).2 :=
    criticalData_congr_snd ht hlab
  rw [isCriticalIn_iff_frameChart hQ h₁, isCriticalIn_iff_frameChart hQ h₂, hlast, hdata]

include hone hu hx hy hs in
/-- Corresponding points are centres together. -/
theorem isCentre_reposition_iff :
    CobordismGeneral.Generation.IsCentre (labelled hB ha g) y.1.1 y.1.2 ↔
      CobordismGeneral.Generation.IsCentre (labelled hA ha g) x.1.1 x.1.2 := by
  obtain ⟨c₁, c₂, h₁, h₂, -, ht⟩ := exists_frameCharts_reposition hA hB ha g hone hu hx hy hs
  have hlast : (fun ξ ↦ (c₂ ξ).2 (Fin.last n)) = fun ξ ↦ (c₁ ξ).2 (Fin.last n) :=
    funext fun ξ ↦ congrFun (congrFun ht ξ) _
  rw [isCentre_iff_exists_frameChart, isCentre_iff_exists_frameChart]
  refine ⟨fun ⟨c, hc, hcrit⟩ ↦ ⟨c₁, h₁, ?_⟩, fun ⟨c, hc, hcrit⟩ ↦ ⟨c₂, h₂, ?_⟩⟩
  · rw [← hlast]
    exact critical_congr hc h₂ hcrit
  · rw [hlast]
    exact critical_congr hc h₁ hcrit

include hone hu hx hy hs in
/-- Readings agree at corresponding centres. -/
theorem readAt_reposition {Y : Type} [TopologicalSpace Y] {R : CriticalData (n + 1) → Prop}
    {f : CriticalData (n + 1) → Y} (hf : IsReadable R f)
    (hcentre : CobordismGeneral.Generation.IsCentre (labelled hA ha g) x.1.1 x.1.2) :
    readAt f (labelled hB ha g) y = readAt f (labelled hA ha g) x := by
  obtain ⟨c₁, c₂, h₁, h₂, hlab, ht⟩ := exists_frameCharts_reposition hA hB ha g hone hu hx hy hs
  obtain ⟨c, hc, hcrit⟩ := (isCentre_iff_exists_frameChart _ x).1 hcentre
  have h₁c := critical_congr hc h₁ hcrit
  have h₂c : fderiv ℝ (fun ξ ↦ (c₂ ξ).2 (Fin.last n)) 0 = 0 := by
    rw [funext fun ξ ↦ congrFun (congrFun ht ξ) (Fin.last n)]
    exact h₁c
  rw [readAt_eq hf h₂ h₂c, readAt_eq hf h₁ h₁c, criticalData_congr_snd ht hlab]

include hone in
/-- **Charts with new positions.** When the new positions are a function of the old points, a
chart of the whole old family with the new positions is one of the new family. -/
theorem isPatchOf_reposition
    {G : ((Fin A.coords → ℝ) × Coord (n + 1)) × P → Fin c → ℝ}
    {O : Set (((Fin A.coords → ℝ) × Coord (n + 1)) × P)} (hO : IsOpen O)
    (hG : IsSmoothAlongFibres G O)
    (hpoint : ∀ q ∈ A.dom i, (A.param i q, q.2) ∈ O ∧ pos i q = G (A.param i q, q.2))
    {N : ℕ} {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len)}
    {φ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1)}
    (hφ : IsPatchOf (labelled hA ha g).family.total univ dom φ) :
    IsPatchOf (labelled hB ha g).family.total univ dom fun q ↦
      (G (projLinear (n + 1) A.coords (inclLinear (n + 1) N (φ q)), g q.2), (φ q).2) := by
  let L : (Fin N → ℝ) × Coord (n + 1) →L[ℝ] (Fin A.coords → ℝ) × Coord (n + 1) :=
    (projLinear (n + 1) A.coords).comp (inclLinear (n + 1) N)
  -- a point of the chart and the patch under it
  have hlift : ∀ q ∈ dom, ∃ u, (u, g q.2) ∈ A.dom i ∧ L (φ q) = A.param i (u, g q.2) ∧
      inclLinear (n + 1) N (φ q) = A.point i (u, g q.2) := fun q hq ↦ by
    obtain ⟨-, hmem⟩ := hφ.mem_inter hq
    rw [inclPoint_eq] at hmem
    obtain ⟨j, u, hu, he⟩ := (hA.mem_total_family_iff g _).1 hmem
    obtain rfl := hone j
    simp only at he
    refine ⟨u, hu, ?_, he.symm⟩
    show projLinear (n + 1) A.coords (inclLinear (n + 1) N (φ q)) = _
    rw [← he]
    exact projLinear_inclLinear _
  have hO' : IsOpen ((fun z : ((Fin A.coords → ℝ) × Coord (n + 1)) ×
      Canon.TopologicalSimplex a.len ↦ (z.1, g z.2)) ⁻¹' O) := hO.preimage (by fun_prop)
  have hmaps : ∀ q ∈ dom, (L (φ q), g q.2) ∈ O := fun q hq ↦ by
    obtain ⟨u, hu, hL, -⟩ := hlift q hq
    rw [hL]
    exact (hpoint _ hu).1
  have hGφ : IsSmoothAlongFibres (fun q ↦ G (L (φ q), g q.2)) dom :=
    (hG.pullback g.continuous).comp (f := fun q ↦ L (φ q)) (hφ.smooth.comp_left L) hφ.isOpen hO'
      hmaps
  -- the new point is the point of the new patch under the same coordinates
  have hnew : ∀ q ∈ dom, ∃ u, (u, g q.2) ∈ A.dom i ∧
      inclLinear (n + 1) N (φ q) = A.point i (u, g q.2) ∧
        (G (L (φ q), g q.2), (φ q).2) = (reposition A c pos).param i (u, g q.2) := fun q hq ↦ by
    obtain ⟨u, hu, hL, he⟩ := hlift q hq
    refine ⟨u, hu, he, Prod.ext (x := (G (L (φ q), g q.2), (φ q).2)) ?_ ?_⟩
    · show G (L (φ q), g q.2) = pos i (u, g q.2)
      rw [(hpoint _ hu).2, hL]
    · exact (congrArg Prod.snd he :)
  refine
    { isOpen := hφ.isOpen
      smooth := hGφ.prodMk (hφ.smooth.comp_left (ContinuousLinearMap.snd ℝ _ _))
      injOn := fun q hq q' hq' e ↦ ?_
      injective_fibreDeriv := fun q hq ↦ ?_
      image_eq := ?_ }
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨u, hu, hv, hp⟩ := hnew q hq
    obtain ⟨u', hu', hv', hp'⟩ := hnew q' hq'
    obtain ⟨x, t⟩ := q
    obtain ⟨x', t'⟩ := q'
    obtain rfl : t = t' := e₂
    obtain ⟨-, rfl⟩ := hB.inj hu hu' ((hp.symm.trans e₁).trans hp')
    exact hφ.injOn hq hq' (Prod.ext
      (LeftInverse.injective projLinear_inclLinear (hv.trans hv'.symm)) rfl)
  · refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    obtain ⟨u, hu, hL, he⟩ := hlift q hq
    -- the chart moves along the tangent space of the patch
    have htan : inclLinear (n + 1) N (fibreDeriv φ q v) ∈ verticalTangent
        (labelled hA ha g).family.total (inclPoint N (φ q, q.2)) := by
      rw [hφ.verticalTangent_eq hq]
      exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ v)
    have hq' : inclPoint N (φ q, q.2) =
        inclPoint A.coords ((A.param i (u, g q.2)), q.2) := by
      rw [inclPoint_eq, inclPoint_eq]
      exact Prod.ext he rfl
    rw [hq', (isPatchOf_labelled hA ha g i hone).verticalTangent_eq
      (q := (u, q.2)) hu] at htan
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := htan
    have hLw : L (fibreDeriv φ q v) = A.deriv i (u, g q.2) w := by
      show projLinear (n + 1) A.coords (inclLinear (n + 1) N (fibreDeriv φ q v)) = _
      rw [← hw]
      exact projLinear_inclLinear _
    have hsnd : (fibreDeriv φ q v).2 = (A.deriv i (u, g q.2) w).2 :=
      (congrArg Prod.snd hw).symm
    -- the derivatives of the positions agree on it
    have hpath : HasFDerivAt (fun x ↦ G (x, g q.2)) (fibreDeriv G (L (φ q), g q.2)) (L (φ q)) :=
      hG.hasFDerivAt (q := (L (φ q), g q.2)) (hmaps q hq)
    have hnewd : HasFDerivAt (fun x ↦ (G (L (φ (x, q.2)), g q.2), (φ (x, q.2)).2))
        (((fibreDeriv G (L (φ q), g q.2)).comp (L.comp (fibreDeriv φ q))).prod
          ((ContinuousLinearMap.snd ℝ _ _).comp (fibreDeriv φ q))) q.1 :=
      (HasFDerivAt.comp q.1 (g := fun x ↦ G (x, g q.2)) hpath
        (L.hasFDerivAt.comp q.1 (hφ.smooth.hasFDerivAt hq))).prodMk
          (hφ.smooth.hasFDerivAt hq).snd
    have hB' : HasFDerivAt (fun x ↦ (reposition A c pos).param i (x, g q.2))
        (((fibreDeriv G (L (φ q), g q.2)).comp (A.deriv i (u, g q.2))).prod
          ((ContinuousLinearMap.snd ℝ _ _).comp (A.deriv i (u, g q.2)))) u := by
      have hparam := (hA.smooth i).hasFDerivAt (q := (u, g q.2)) hu
      rw [hL] at hpath ⊢
      refine ((HasFDerivAt.comp u (g := fun x ↦ G (x, g q.2)) hpath hparam).prodMk
        hparam.snd).congr_of_eventuallyEq ?_
      filter_upwards [(Continuous.prodMk_left (g q.2)).continuousAt.preimage_mem_nhds
        ((hA.isOpen i).mem_nhds hu)] with x hx using Prod.ext (hpoint _ hx).2 rfl
    have hv' : (fibreDeriv G (L (φ q), g q.2) (L (fibreDeriv φ q v)), (fibreDeriv φ q v).2) =
        (0 : (Fin c → ℝ) × Coord (n + 1)) := by
      refine Eq.trans ?_ hv
      exact (DFunLike.congr_fun hnewd.fderiv v).symm
    have hw0 : w = 0 := by
      refine hB.injective_deriv (i := i) (q := (u, g q.2)) hu ?_
      rw [map_zero]
      refine (DFunLike.congr_fun hB'.fderiv w).trans ?_
      refine Eq.trans ?_ hv'
      rw [hLw, hsnd]
      rfl
    apply hφ.injective_fibreDeriv q hq
    rw [map_zero]
    refine LeftInverse.injective projLinear_inclLinear ?_
    rw [map_zero, ← hw, hw0, map_zero, map_zero]
  · rw [univ_inter]
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨u, hu, -, hp⟩ := hnew q hq
      refine (hB.mem_total_family_iff g _).2 ⟨i, u, ?_, ?_⟩ <;> simp only [inclPoint_eq]
      · exact hu
      · exact congrArg (inclLinear (n + 1) c) hp.symm
    · intro hp
      obtain ⟨j, u, hu, he⟩ := (hB.mem_total_family_iff g p).1 hp
      obtain rfl := hone j
      have hmem : ((A.point j (u, g p.2), p.2) : Point (n + 1) a.len) ∈
          (hA.family g).total := (hA.mem_total_family_iff g _).2 ⟨j, u, hu, rfl⟩
      obtain ⟨⟨x', s'⟩, hq, hqp⟩ : ((A.point j (u, g p.2), p.2) : Point (n + 1) a.len) ∈
          (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
        rw [hφ.image_eq]
        exact ⟨trivial, hmem⟩
      simp only [inclPoint_eq, Prod.mk.injEq] at hqp
      obtain ⟨hv, rfl⟩ := hqp
      refine ⟨(x', p.2), hq, ?_⟩
      obtain ⟨u', hu', hv', hp'⟩ := hnew _ hq
      obtain ⟨-, rfl⟩ := hA.inj hu' hu
        (LeftInverse.injective projLinear_inclLinear (hv'.symm.trans hv))
      simp only [inclPoint_eq]
      exact Prod.ext ((congrArg (inclLinear (n + 1) c) hp').trans he) rfl

include hone in
/-- **Morse forms with new positions.** -/
theorem isMorseForm_reposition
    {G : ((Fin A.coords → ℝ) × Coord (n + 1)) × P → Fin c → ℝ}
    {O : Set (((Fin A.coords → ℝ) × Coord (n + 1)) × P)} (hO : IsOpen O)
    (hG : IsSmoothAlongFibres G O)
    (hpoint : ∀ q ∈ A.dom i, (A.param i q, q.2) ∈ O ∧ pos i q = G (A.param i q, q.2)) {j : ℕ}
    (h : IsMorseForm j (labelled hA ha g).family.total univ) :
    IsMorseForm j (labelled hB ha g).family.total univ := by
  obtain ⟨N, dom, φ, F, hφ, hF, hB', ht⟩ := h
  exact ⟨c, dom, _, F, isPatchOf_reposition hA hB ha g hone hO hG hpoint hφ, hF, hB',
    fun q hq ↦ ht q hq⟩

end Data

end CobordismProgram.Collar
