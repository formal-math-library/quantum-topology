import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Contraction

/-!
# The data at the centre of an extremum in its coordinates

In the coordinates about a centre the frame there is the standard one and the Hessian of the last
time is the second derivative of the coordinate function of that time.  So the values of the label
in a class of extrema are those of the quadratic model with half that second derivative.

## Main definitions

* `CobordismLow.Sites.centreForm`: half the second derivative at the centre.

## Main results

* `CobordismLow.Sites.IsPatchOf.normalValues_criticalData`.
* `CobordismLow.Sites.IsExtremum.frame_zero`, `coordinateValue_zero`: the data at the centre.
* `CobordismLow.Sites.IsExtremumAt.normalValues_mem`: the values at the centre are in the class.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.Sites

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k a}

/-- At a critical point of a patch whose coordinate vectors give the frame, the normal value and
the second value of the label are those of half the second derivative of the last time. -/
theorem IsPatchOf.normalValues_criticalData {N : ℕ} {W : Set (Point 2 a.len)}
    {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
    {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
    (hφ : IsPatchOf σ.family.total W dom φ)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom)
    {G : (Fin 2 → ℝ) → ℝ} (hG : (fun x ↦ (φ (x, q.2)).2 1) =ᶠ[𝓝 q.1] G)
    (hG₃ : ContDiffAt ℝ 3 G q.1) (hG₀ : fderiv ℝ G q.1 = 0) {p : σ.family.total}
    (hp : inclPoint N (φ q, q.2) = p.1)
    (hframe : ∀ j, inclLinear 2 N (fibreDeriv φ q (Pi.single j 1)) = (value σ p).1 j)
    {c : ℝ × ℝ → Ambient 2}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0) :
    ((criticalData c (value σ p).2).normalLabel, (criticalData c (value σ p).2).label.2) =
      normalValues ((2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ G) q.1) (value σ p).2 := by
  obtain rfl : ⟨_, (hφ.mem_inter hq).2⟩ = p := Subtype.ext hp
  set p : σ.family.total := ⟨_, (hφ.mem_inter hq).2⟩
  set M : Fin 2 → Fin 2 → ℝ := fun j ↦ Pi.single j 1
  set c₀ := planeChart φ q M
  have hc₀ : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c₀ := by
    rw [show p.1.1 = inclLinear 2 N (φ q) by simp [p, inclPoint_eq],
      show p.1.2 = q.2 by simp [p, inclPoint_eq]]
    refine isFrameChart_planeChart hφ.smooth hφ.isOpen hq (fun e he ↦ ?_) hframe
    have := (hφ.mem_inter he).2
    rwa [inclPoint_eq] at this
  set H := fderiv ℝ (fderiv ℝ G) q.1
  have hQ : IsKernelDetermined fun J : CriticalData ↦
      (J.normalLabel, J.label.2) = normalValues ((2⁻¹ : ℝ) • H) (value σ p).2 :=
    fun z z' _ h₁ h₂ _ h ↦ by
      simpa [ofJet, CriticalData.normalLabel, CriticalData.hessVV, CriticalData.hessXV, h₁, h₂]
        using h
  refine (criticalData_congr hQ p hc hc₀ hcrit).2 ?_
  set A : ℝ × ℝ → Fin 2 → ℝ := fun ξ ↦ q.1 + frameMap M ξ
  have hA₀ : A 0 = q.1 := by simp [A]
  have hev : (fun ξ ↦ (c₀ ξ).2 1) =ᶠ[𝓝 0] G ∘ A := by
    have hA : Tendsto A (𝓝 0) (𝓝 q.1) :=
      hA₀ ▸ (by fun_prop : Continuous A).tendsto 0
    filter_upwards [hA.eventually hG] with ξ hξ
    exact hξ
  have hH : ∀ v w : ℝ × ℝ, fderiv ℝ (fderiv ℝ fun ξ ↦ (c₀ ξ).2 1) 0 v w =
      H (frameMap M v) (frameMap M w) := fun v w ↦ by
    rw [hev.fderiv.fderiv_eq, fderiv_fderiv_comp_of_fderiv_eq_zero (ψ := A) (z := 0)
      (by rw [hA₀]; exact hG₃) (contDiff_const.add (frameMap M).contDiff).contDiffAt
      (by rw [hA₀]; exact hG₀),
      show fderiv ℝ A 0 = frameMap M from
        ((frameMap M).hasFDerivAt.const_add q.1).fderiv, hA₀]
  have hsym : H (Pi.single 1 1) (Pi.single 0 1) = H (Pi.single 0 1) (Pi.single 1 1) :=
    (hG₃.of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp) _ _
  rw [criticalData_eq_ofJet hc₀.contDiffAt_snd]
  simp only [ofJet, chartJet, CriticalData.normalLabel, CriticalData.hessVV,
    CriticalData.hessXV, normalValues, hH]
  simp [M, frameMap_apply, hsym]
  left
  ring

variable (σ) in
/-- Half the second derivative of the last time at the centre, in its coordinates. -/
def centreForm (s : Canon.TopologicalSimplex a.len) :
    (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • fibreDeriv (fibreDeriv (timeAt σ)) (0, s)

variable {ε : ℝ} {ρ : C(Canon.TopologicalSimplex a.len, ℝ)} (hσ : IsExtremum σ ε)
  (hε : ε = 1 ∨ ε = -1) (hρ : ∀ s, AllowsMargin σ ε s (ρ s))
include hσ hε hρ

omit hε hρ in
/-- The point over the origin in the coordinates is the centre. -/
theorem IsExtremum.inclLinear_coordParam_zero (s : Canon.TopologicalSimplex a.len) :
    inclLinear 2 (coordBound σ) (coordParam σ (0, s)) = centre σ s := by
  show inclLinear 2 _ (projLinear 2 _ (coordPoint σ (0, s))) = _
  rw [hσ.coordPoint_zero]
  exact inclLinear_projLinear_coordBound (hσ.isCentre_centre s).1

/-- The value read at the origin is the value at the centre. -/
theorem IsExtremum.coordinateValue_zero (s : Canon.TopologicalSimplex a.len) :
    coordinateValue σ (coordParam σ) (0, s) = centreValue σ s := by
  rw [(hσ.isPatchOf_discRegion hρ hε).coordinateValue_eq (hσ.zero_mem_discDomain hρ hε s),
    centreValue_eq σ (hσ.isCentre_centre s).1]
  refine congrArg (value σ) (Subtype.ext ?_)
  show inclPoint (coordBound σ) (coordParam σ (0, s), s) = (centre σ s, s)
  rw [inclPoint_eq, hσ.inclLinear_coordParam_zero]

/-- The frame read at the origin is the standard one, and is the frame at the centre. -/
theorem IsExtremum.frame_zero (s : Canon.TopologicalSimplex a.len) (j : Fin 2) :
    inclLinear 2 (coordBound σ) (fibreDeriv (coordParam σ) (0, s) (Pi.single j 1)) =
        (centreValue σ s).1 j ∧
      coordinateFrame σ (coordParam σ) (0, s) j = Pi.single j 1 := by
  have hW := hσ.isPatchOf_discRegion hρ hε
  have h0 := hσ.zero_mem_discDomain hρ hε s
  have hd : HasFDerivAt (fun y ↦ coordParam σ (y, s)) (fibreDeriv (coordParam σ) (0, s)) 0 :=
    hW.smooth.hasFDerivAt (q := ((0 : Fin 2 → ℝ), s)) h0
  have hid : (centreCoords σ s).comp (fibreDeriv (coordParam σ) (0, s)) =
      ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
    have h₁ := (centreCoords σ s).hasFDerivAt.comp (0 : Fin 2 → ℝ)
      (hd.sub_const (projLinear 2 (coordBound σ) (centre σ s)))
    refine h₁.unique ((hasFDerivAt_id _).congr_of_eventuallyEq ?_)
    filter_upwards [((hσ.isOpen_discDomain hρ ρ.continuous).preimage
      (Continuous.prodMk_left s)).mem_nhds h0] with z hz
    exact (hσ.coordPoint_spec (hσ.discDomain_spec hρ ρ.continuous hz).2.1).2.1
  have key : inclLinear 2 (coordBound σ) (fibreDeriv (coordParam σ) (0, s) (Pi.single j 1)) =
      (centreValue σ s).1 j := by
    have hmem : inclLinear 2 (coordBound σ) (fibreDeriv (coordParam σ) (0, s) (Pi.single j 1)) ∈
        Submodule.span ℝ (range (centreValue σ s).1) := by
      rw [(hσ.centreValue_fst s).2]
      have e : inclPoint (coordBound σ) (coordParam σ (0, s), s) = (centre σ s, s) := by
        rw [inclPoint_eq, hσ.inclLinear_coordParam_zero]
      rw [← e, hW.verticalTangent_eq h0]
      exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
    have hcc := planeCoords_combination (hσ.centreValue_fst s).1 c
    have e := DFunLike.congr_fun hid (Pi.single j 1)
    have hp : fibreDeriv (coordParam σ) (0, s) (Pi.single j 1) =
        ∑ i, c i • projLinear 2 (coordBound σ) ((centreValue σ s).1 i) := by
      rw [← projLinear_inclLinear (fibreDeriv (coordParam σ) (0, s) (Pi.single j 1)), ← hc]
      simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hp] at e
    rw [show centreCoords σ s _ = c from hcc] at e
    rw [← hc, e]
    simp [Pi.single_apply, Finset.sum_ite_eq']
  refine ⟨key, ?_⟩
  show invFun (fibreDeriv (coordParam σ) (0, s))
    (projLinear 2 _ ((coordinateValue σ (coordParam σ) (0, s)).1 j)) = _
  rw [hσ.coordinateValue_zero hε hρ, ← key, projLinear_inclLinear]
  exact leftInverse_invFun (hW.injective_fibreDeriv _ h0) _

omit hσ in
/-- **The values at the centre of a member are in its class.** -/
theorem IsExtremumAt.normalValues_mem {C : Set (ℝ × ℝ)} {β : Fin m}
    {θ : ∀ i, Fin (k i + 1) →o Fin 2} (h : IsExtremumAt ε C β θ σ)
    (s : Canon.TopologicalSimplex a.len) :
    normalValues (centreForm σ s) (centreValue σ s).2 ∈ C := by
  have hσ := h.isExtremum
  have hW := hσ.isPatchOf_discRegion hρ hε
  have h0 := hσ.zero_mem_discDomain hρ hε s
  have hmem := (hσ.isCentre_centre s).1
  obtain ⟨c, hc, hcrit⟩ : ∃ c, IsFrameChart (fibre σ.family.total s) (centre σ s)
      (value σ ⟨(centre σ s, s), hmem⟩).1 c ∧ fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 := by
    by_contra hno
    push Not at hno
    exact (hσ.isCentre_centre s).2
      ((Slices.forall_frameChart_iff_surjects σ ⟨(centre σ s, s), hmem⟩).1 hno)
  have hf := hσ.isCriticalFamily_timeAt
  have hG : (fun x ↦ (coordParam σ (x, s)).2 1) =ᶠ[𝓝 0]
      fun x ↦ (centre σ s).2 1 + timeAt σ (x, s) := by
    filter_upwards with x
    simp [timeAt, coordParam, projLinear]
  have hval := hW.normalValues_criticalData (q := ((0 : Fin 2 → ℝ), s)) h0 hG
    (contDiffAt_const.add ((hf.smooth.1 ((0 : Fin 2 → ℝ), s) (hf.zero_mem s)).of_le
      (WithTop.coe_le_coe.2 le_top)))
    (by rw [fderiv_const_add]; exact hf.critical s) (p := ⟨(centre σ s, s), hmem⟩)
    (by rw [inclPoint_eq, hσ.inclLinear_coordParam_zero])
    (fun j ↦ ((hσ.frame_zero hε hρ s j).1).trans
      (congrArg (fun v : (Fin 2 → Ambient 2) × (ℝ × ℝ) ↦ v.1 j) (centreValue_eq σ hmem))) hc hcrit
  rw [show fderiv ℝ (fderiv ℝ fun x ↦ (centre σ s).2 1 + timeAt σ (x, s)) 0 =
    fibreDeriv (fibreDeriv (timeAt σ)) (0, s) from by
      rw [show (fderiv ℝ fun x ↦ (centre σ s).2 1 + timeAt σ (x, s)) =
        fderiv ℝ fun x ↦ timeAt σ (x, s) from funext fun x ↦ fderiv_const_add _]
      rfl] at hval
  rw [centreValue_eq σ hmem, centreForm, ← hval]
  exact h.label_mem ⟨(centre σ s, s), hmem⟩ c hc hcrit

end CobordismLow.Sites
