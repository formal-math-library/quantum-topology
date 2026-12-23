import Canon.CobordismSingularities.Proofs.Excision.AffineSlice
import Canon.CobordismSingularities.Proofs.Excision.Config
import Canon.Other.Proofs.HigherCategory.Bordism.PBordOfDim
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Level
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The doubles in a configuration

A configuration holds the double of its stratum of codimension `j` times a `j`-sphere in spare
coordinates.  The points over one point of the sphere give the double back: a family of manifolds
of dimension `n - j` cut by the same intervals, symmetric in the radial coordinates, with the
values of the configuration, whose frames span the tangent spaces in the orthant.

## Main definitions

* `CobordismSingularities.Excision.doublePart σ β j`: the double of the stratum `j` of a part.
* `CobordismSingularities.Excision.doubleValue σ j p`: the value at a point of a double.

## Main results

* `CobordismSingularities.Excision.IsConfigPart.isBordismFamilyOfDim_doublePart`: doubles are
  families of bordisms of dimension `n - j`.
* `CobordismSingularities.Excision.HasStrata.place_dropPoint`: the configuration is the product
  of its doubles with the spheres.
* `CobordismSingularities.Excision.IsConfigPart.span_frame`: the frames span the tangent spaces.
-/

open CategoryTheory Set Filter Module Canon.Bordism
open CobordismLow.Opens (fieldBord value)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k l : ℕ} {X : SingularityShape n k}

/-- Coordinates of a double placed over the standard point of the `j`-sphere. -/
def placeCoord (n j : ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun q ↦ if q < n + 2 then (if q = 0 then (j : ℝ) else if q = 1 then 1 else 0)
    else x (q - (n + 2))

/-- A point of a double placed over the standard point of the `j`-sphere. -/
def placePoint (j : ℕ) (p : Point n l) : Point n l :=
  ((placeCoord n j p.1.1, p.1.2), p.2)

/-- A point of a configuration read in the coordinates of the double. -/
def dropPoint (p : Point n l) : Point n l :=
  ((coordPart n p.1.1, p.1.2), p.2)

/-- Placed coordinates read back in the double are the given ones. -/
theorem coordPart_placeCoord (j : ℕ) (x : ℕ → ℝ) : coordPart n (placeCoord n j x) = x := by
  funext p
  simp [coordPart, placeCoord]

/-- Placed coordinates have the standard point of the `j`-sphere as stand-in. -/
theorem isStandIn_placeCoord {j : ℕ} (hj : j ≤ n) (x : ℕ → ℝ) :
    IsStandIn n j (placeCoord n j x) where
  tag := by simp [placeCoord]
  sphere := by
    rw [Finset.sum_range_succ']
    have h : ∀ q ∈ Finset.range j, placeCoord n j x (q + 1 + 1) ^ 2 = 0 := fun q hq ↦ by
      have := Finset.mem_range.1 hq
      simp [placeCoord, show q + 1 + 1 < n + 2 by omega]
    rw [Finset.sum_eq_zero h]
    simp [placeCoord]
  rest q hq hq' := by simp [placeCoord, hq', show q ≠ 0 by omega, show q ≠ 1 by omega]

/-- Placing a point is continuous. -/
theorem continuous_placePoint (j : ℕ) : Continuous (placePoint (n := n) (l := l) j) := by
  refine ((continuous_pi fun q ↦ ?_).prodMk (by fun_prop)).prodMk continuous_snd
  by_cases h : q < n + 2
  · simp only [placeCoord, if_pos h]; fun_prop
  · simp only [placeCoord, if_neg h]; fun_prop

/-- Reading a point in the double is continuous. -/
theorem continuous_dropPoint : Continuous (dropPoint (n := n) (l := l)) :=
  ((continuous_pi fun p ↦ (continuous_apply (n + 2 + p)).comp
    (continuous_fst.comp continuous_fst)).prodMk (by fun_prop)).prodMk continuous_snd

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a} {β : Fin m} {j : ℕ}

variable (σ β) in
/-- The double of the stratum of codimension `j` of a part: its points over the standard point of
the sphere. -/
def doublePart (j : ℕ) : Set (Point n a.len) :=
  placePoint j ⁻¹' σ.family.part β

/-- The value of a configuration at a point of a double. -/
def doubleValue (σ : StructuredFamily (fieldStructure (configType X)) m K a) (j : ℕ)
    (p : {p : Point n a.len // placePoint j p ∈ σ.family.total}) : ConfigValue X :=
  value σ ⟨_, p.2⟩

/-- The values vary continuously on the doubles. -/
theorem continuous_doubleValue :
    Continuous (doubleValue (X := X) σ j) :=
  (σ.str : TangentField (configType X) σ.family.total).continuous_value.comp
    (((continuous_placePoint j).comp continuous_subtype_val).subtype_mk fun p ↦ p.2)

section Strata

variable (h : HasStrata σ β)

include h

/-- The points over the standard point of the `j`-sphere are of codimension `j`. -/
theorem HasStrata.codim_place {p : Point n a.len} (hp : p ∈ doublePart σ β j) :
    codim (doubleValue σ j ⟨p, σ.family.mem_total_of_mem_part hp⟩) = j := by
  have ht := (h.standIn ⟨_, σ.family.mem_total_of_mem_part hp⟩ hp).tag
  exact (Nat.cast_injective (R := ℝ) (ht.symm.trans (by simp [placePoint, placeCoord])))

/-- The double uses only the coordinates of its stratum. -/
theorem HasStrata.doublePart_support {p : Point n a.len} (hp : p ∈ doublePart σ β j) {q : ℕ}
    (hq : q ∉ stratumCoords k j) : p.1.1 q = 0 := by
  have hs := h.support ⟨_, σ.family.mem_total_of_mem_part hp⟩ hp q
  rw [show codim (value σ ⟨_, σ.family.mem_total_of_mem_part hp⟩) = j from h.codim_place hp] at hs
  simpa [placePoint, coordPart_placeCoord] using hs hq

/-- A point of codimension `j` of the part lies over a point of the double, with the same
value. -/
theorem HasStrata.place_dropPoint (hj : j ≤ n) {p : Point n a.len} (hp : p ∈ σ.family.part β)
    (hc : codim (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩) = j) :
    ∃ hd : dropPoint p ∈ doublePart σ β j,
      doubleValue σ j ⟨_, σ.family.mem_total_of_mem_part hd⟩ =
        value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ := by
  obtain ⟨h', hv⟩ := h.invariant ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp
    (placeCoord n j (coordPart n p.1.1)) (hc.symm ▸ isStandIn_placeCoord hj _)
    (by simp [foldedCoord, coordPart_placeCoord])
  exact ⟨h', hv⟩

/-- Conversely a point of the double gives all the points over the sphere. -/
theorem HasStrata.mem_part_of_standIn {p : Point n a.len} (hp : p ∈ doublePart σ β j)
    {y : ℕ → ℝ} (hy : IsStandIn n j y) (hcoord : coordPart n y = p.1.1) :
    ∃ hq : ((y, p.1.2), p.2) ∈ σ.family.part β,
      value σ ⟨_, σ.family.mem_total_of_mem_part hq⟩ =
        doubleValue σ j ⟨p, σ.family.mem_total_of_mem_part hp⟩ :=
  h.invariant ⟨_, σ.family.mem_total_of_mem_part hp⟩ hp y
    (((h.codim_place hp)).symm ▸ hy)
    (by simp [foldedCoord, placePoint, hcoord, coordPart_placeCoord])

/-- The double is symmetric in the radial coordinates of larger codimensions, and mirror points
carry the same value. -/
theorem HasStrata.doublePart_reflect (hj : j ≤ n) {p : Point n a.len}
    (hp : p ∈ doublePart σ β j) {q : ℕ} (hq : q < k - j) :
    ∃ hd : ((Function.update p.1.1 q (-(p.1.1 q)), p.1.2), p.2) ∈ doublePart σ β j,
      doubleValue σ j ⟨_, σ.family.mem_total_of_mem_part hd⟩ =
        doubleValue σ j ⟨p, σ.family.mem_total_of_mem_part hp⟩ := by
  have hc := h.codim_place hp
  refine h.invariant ⟨_, σ.family.mem_total_of_mem_part hp⟩ hp
    (placeCoord n j (Function.update p.1.1 q (-(p.1.1 q))))
    (hc.symm ▸ isStandIn_placeCoord hj _) ?_
  funext r
  change fold (k - codim (doubleValue σ j ⟨p, σ.family.mem_total_of_mem_part hp⟩))
      (coordPart n (placeCoord n j _)) r =
    fold (k - codim (doubleValue σ j ⟨p, σ.family.mem_total_of_mem_part hp⟩))
      (coordPart n (placeCoord n j _)) r
  simp only [coordPart_placeCoord, fold, hc]
  rcases eq_or_ne r q with rfl | hr
  · simp [hq]
  · simp [Function.update_of_ne hr]

omit h in
/-- A set starts with stand-ins and is invariant under the motions of those of codimension `j`. -/
structure IsTurnable (S₀ : Set (Point n l)) (j : ℕ) : Prop where
  /-- Every point starts with a stand-in. -/
  standIn : ∀ p ∈ S₀, ∃ i, IsStandIn n i p.1.1
  /-- The points over the standard point give those over the sphere. -/
  turn : ∀ p, placePoint j p ∈ S₀ → ∀ y, IsStandIn n j y → coordPart n y = p.1.1 →
    ((y, p.1.2), p.2) ∈ S₀

/-- Parts with strata are turnable. -/
theorem HasStrata.isTurnable (j : ℕ) : IsTurnable (σ.family.part β) j where
  standIn p hp := ⟨_, h.standIn ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp⟩
  turn _ hp _ hy hc := (h.mem_part_of_standIn hp hy hc).1

section Chart

omit h

variable (n) (j) (M : ℕ)

/-- The linear part of placing `ℝ^M` over the standard point of the sphere. -/
def chartIncl : (Fin M → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e ↦ (fun q ↦ if hq : n + 2 ≤ (q : ℕ) then e.1 ⟨q - (n + 2), by omega⟩ else 0,
        e.2)
      map_add' := fun e e' ↦ Prod.ext (funext fun q ↦ by simp; split <;> simp) rfl
      map_smul' := fun b e ↦ Prod.ext (funext fun q ↦ by simp) rfl }

/-- The coordinates of the double in a chart. -/
def chartDrop : (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin M → ℝ) × (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e ↦ (fun i ↦ e.1 (Fin.natAdd (n + 2) i), e.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The standard point of the sphere with its tag, in a chart. -/
def chartBase : (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ) :=
  (fun q ↦ if (q : ℕ) = 0 then (j : ℝ) else if (q : ℕ) = 1 then 1 else 0, 0)

/-- The coordinates of the sphere other than the first. -/
def chartSphere (hj : j ≤ n) :
    (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin j → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e i ↦ e.1 ⟨i + 2, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

variable {n} {j} {M}

/-- Reading the double undoes placing in a chart. -/
theorem chartDrop_chartIncl (e : (Fin M → ℝ) × (Fin n → ℝ)) :
    chartDrop n M (chartIncl n M e) = e := by
  simp [chartDrop, chartIncl]

/-- The standard point has no sphere coordinates other than the first. -/
theorem chartSphere_chartBase (hj : j ≤ n) :
    chartSphere n j M hj (chartBase n j M) = 0 := by
  funext i
  simp [chartSphere, chartBase]

/-- Placed vectors have no sphere coordinates. -/
theorem chartSphere_chartIncl (hj : j ≤ n) (e : (Fin M → ℝ) × (Fin n → ℝ)) :
    chartSphere n j M hj (chartIncl n M e) = 0 := by
  funext i
  simp [chartSphere, chartIncl, show ¬ n + 2 ≤ (i : ℕ) + 2 by omega]

/-- Placing in charts is placing. -/
theorem inclPoint_chartBase_add (q : ((Fin M → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex l) :
    inclPoint (n + 2 + M) (chartBase n j M + chartIncl n M q.1, q.2) =
      placePoint j (inclPoint M q) := by
  refine Prod.ext (Prod.ext (funext fun r ↦ ?_) ?_) rfl
  · by_cases hr : r < n + 2 + M
    · by_cases hr' : r < n + 2
      · simp [inclPoint, placePoint, placeCoord, chartBase, chartIncl, hr, hr',
          show ¬ n + 2 ≤ r by omega]
      · simp [inclPoint, placePoint, placeCoord, chartBase, chartIncl, hr, hr',
          show n + 2 ≤ r by omega, show r - (n + 2) < M by omega, show r ≠ 0 by omega,
          show r ≠ 1 by omega]
    · simp [inclPoint, placePoint, placeCoord, hr, show ¬ r < n + 2 by omega,
        show ¬ r - (n + 2) < M by omega]
  · simp [inclPoint, placePoint, chartBase, chartIncl]

end Chart

omit h in
/-- Where a point has a fixed height in the sphere coordinates other than the first, turning the
sphere gives the tangent vectors of these coordinates. -/
theorem IsTurnable.chartSphere_surjective {S₀ : Set (Point n a.len)} (h : IsTurnable S₀ j)
    (hj : j ≤ n) {M : ℕ}
    {e : (Fin M → ℝ) × (Fin n → ℝ)} {s : Canon.TopologicalSimplex a.len}
    (he : inclPoint M (e, s) ∈ placePoint j ⁻¹' S₀) (w : Fin j → ℝ) :
    ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ
        {x | (x, s) ∈ inclPoint (n + 2 + M) ⁻¹' S₀}
        (chartBase n j M + chartIncl n M e)),
      chartSphere n j M hj v = w ∧ v.2 = 0 := by
  set S := {x | (x, s) ∈ inclPoint (n + 2 + M) ⁻¹' S₀}
  set p₀ := chartBase n j M + chartIncl n M e
  let δ : Fin (n + 2 + M) → (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ) := fun q ↦ (Pi.single q 1, 0)
  let ix : Fin j → Fin (n + 2 + M) := fun i ↦ ⟨i + 2, by omega⟩
  have hturn : ∀ i, δ (ix i) ∈ tangentConeAt ℝ S p₀ := fun i ↦ by
    let one : Fin (n + 2 + M) := ⟨1, by omega⟩
    let γ : ℝ → (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ) := fun θ ↦
      p₀ + (Real.cos θ - 1) • δ one + Real.sin θ • δ (ix i)
    have hγ : HasDerivAt γ (δ (ix i)) 0 := by
      have h₁ := (((Real.hasDerivAt_cos 0).sub_const 1).smul_const (δ one)).const_add p₀
      simpa using h₁.fun_add ((Real.hasDerivAt_sin 0).smul_const (δ (ix i)))
    have hmem : ∀ θ, γ θ ∈ S := fun θ ↦ by
      let x := (inclPoint M (e, s)).1.1
      let y : ℕ → ℝ := Function.update (Function.update (placeCoord n j x) 1 (Real.cos θ))
        ((i : ℕ) + 2) (Real.sin θ)
      have hy : IsStandIn n j y := by
        refine ⟨?_, ?_, fun q hq hq' ↦ ?_⟩
        · simp [y, placeCoord]
        · rw [Finset.sum_range_succ', Finset.sum_eq_single (i : ℕ)
            (fun q hq hqi ↦ by
              have := Finset.mem_range.1 hq
              simp [y, placeCoord, Function.update_of_ne (show q + 1 + 1 ≠ (i : ℕ) + 2 by omega),
                show q + 1 + 1 < n + 2 by omega])
            (fun hi ↦ absurd (Finset.mem_range.2 i.2) hi)]
          simp [y]
        · simp [y, placeCoord, hq', show q ≠ 0 by omega, show q ≠ 1 by omega,
            Function.update_of_ne (show q ≠ (i : ℕ) + 2 by omega)]
      have hc : coordPart n y = x := by
        funext q
        simp [y, coordPart, placeCoord,
          Function.update_of_ne (show n + 2 + q ≠ (i : ℕ) + 2 by omega),
          Function.update_of_ne (show n + 2 + q ≠ 1 by omega)]
      have hq := h.turn _ he _ hy hc
      show inclPoint (n + 2 + M) (γ θ, s) ∈ S₀
      convert hq using 1
      refine Prod.ext (Prod.ext (funext fun r ↦ ?_) ?_) rfl
      · by_cases hr : r < n + 2 + M
        · have key : ∀ (q : Fin (n + 2 + M)), (γ θ).1 q = (if (q : ℕ) = 1 then Real.cos θ else
              if (q : ℕ) = (i : ℕ) + 2 then Real.sin θ else p₀.1 q) := fun q ↦ by
            simp only [γ, δ, ix, one, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
              Pi.single_apply, smul_eq_mul, Fin.ext_iff]
            split_ifs with h1 h2 h3 <;> try omega
            · have hq0 : (q : ℕ) ≠ 0 := by omega
              have hqn : ¬ n + 2 ≤ (q : ℕ) := by omega
              simp only [p₀, chartBase, chartIncl, Prod.fst_add, Pi.add_apply,
                LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
                if_neg hq0, if_pos h1, dif_neg hqn]
              ring
            · have hq0 : (q : ℕ) ≠ 0 := by omega
              have hqn : ¬ n + 2 ≤ (q : ℕ) := by omega
              simp only [p₀, chartBase, chartIncl, Prod.fst_add, Pi.add_apply,
                LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
                if_neg hq0, if_neg h1, dif_neg hqn]
              ring
            · simp
          have hb := congrArg (fun p : Point n a.len ↦ p.1.1 r)
            (inclPoint_chartBase_add (j := j) (n := n) (e, s))
          simp only [inclPoint, dif_pos hr] at hb ⊢
          rw [key]
          rcases eq_or_ne r 1 with rfl | h1
          · simp [y]
          rcases eq_or_ne r ((i : ℕ) + 2) with rfl | h2
          · simp [y]
          simp only [if_neg h1, if_neg h2, y, Function.update_of_ne h1, Function.update_of_ne h2]
          exact hb
        · simp [inclPoint, hr, y, x, placeCoord, show ¬ r < n + 2 by omega,
            show ¬ r - (n + 2) < M by omega, Function.update_of_ne (show r ≠ 1 by omega),
            Function.update_of_ne (show r ≠ (i : ℕ) + 2 by omega)]
      · simp [inclPoint, γ, δ, p₀, chartBase, chartIncl]
    have hcone := hγ.hasFDerivAt.hasFDerivWithinAt (s := univ) |>.mapsTo_tangent_cone
      (show (1 : ℝ) ∈ tangentConeAt ℝ univ (0 : ℝ) by simp)
    rw [show γ 0 = p₀ by simp [γ]] at hcone
    exact tangentConeAt_mono (s := γ '' univ) (by rintro _ ⟨θ, -, rfl⟩; exact hmem θ)
      (by simpa using hcone)
  refine ⟨∑ i, w i • δ (ix i),
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (hturn i)), ?_,
    by simp [δ, Prod.snd_sum]⟩
  funext i
  simp [chartSphere, δ, ix, Pi.single_apply, Finset.sum_apply, Fin.val_inj]

end Strata

variable (n) in
/-- A vector of the double as a vector of the configurations, as a linear map. -/
def liftLinear : Ambient n →ₗ[ℝ] Ambient n where
  toFun := liftVector
  map_add' e e' := Prod.ext (funext fun q ↦ by simp [liftVector]; split <;> simp) rfl
  map_smul' b e := Prod.ext (funext fun q ↦ by simp [liftVector]) rfl

/-- Near the standard point the points of a turnable set without sphere coordinates other than
the first lie over it. -/
theorem IsTurnable.chartBase_add_chartIncl {S₀ : Set (Point n a.len)} (h : IsTurnable S₀ j)
    (hj : j ≤ n) {M : ℕ} {y : (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)}
    {s : Canon.TopologicalSimplex a.len} (hyS : inclPoint (n + 2 + M) (y, s) ∈ S₀)
    (h0 : |y.1 ⟨0, by omega⟩ - j| < 1 / 2) (h1 : 0 < y.1 ⟨1, by omega⟩)
    (hτ : chartSphere n j M hj y = 0) :
    chartBase n j M + chartIncl n M (chartDrop n M (y - chartBase n j M)) = y := by
  set p : Point n a.len := inclPoint (n + 2 + M) (y, s)
  obtain ⟨i, hs⟩ := h.standIn p hyS
  have hp : ∀ r, (hr : r < n + 2 + M) → p.1.1 r = y.1 ⟨r, hr⟩ := fun r hr ↦ dif_pos hr
  have hc : i = j := by
    have ht := hs.tag
    rw [hp 0 (by omega)] at ht
    rw [ht, abs_lt] at h0
    have h₁ : (i : ℝ) < j + 1 := by
      linarith
    have h₂ : (j : ℝ) < (i : ℝ) + 1 := by
      linarith
    norm_cast at h₁ h₂
    omega
  rw [hc] at hs
  have hz : ∀ (q : ℕ) (hq : q < j), y.1 ⟨q + 2, by omega⟩ = 0 := fun q hq ↦
    congrFun hτ ⟨q, hq⟩
  have hone : y.1 ⟨1, by omega⟩ = 1 := by
    have hsum := hs.sphere
    have hsq : ∀ q ∈ Finset.range j, p.1.1 (q + 1 + 1) ^ 2 = 0 := fun q hq ↦ by
      have hq' := Finset.mem_range.1 hq
      rw [hp (q + 1 + 1) (by omega), hz q hq']
      simp
    rw [Finset.sum_range_succ', Finset.sum_eq_zero hsq, zero_add, zero_add, hp 1 (by omega)]
      at hsum
    exact (sq_eq_sq₀ h1.le zero_le_one).1 (by rw [hsum, one_pow])
  refine Prod.ext (funext fun r ↦ ?_) ?_
  · by_cases hr : n + 2 ≤ (r : ℕ)
    · have hr0 : (r : ℕ) ≠ 0 := by omega
      have hr1 : (r : ℕ) ≠ 1 := by omega
      simp only [chartBase, chartIncl, chartDrop, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply,
        dif_pos hr, if_neg hr0, if_neg hr1]
      simp [-Fin.val_eq_zero_iff, show n + 2 + ((r : ℕ) - (n + 2)) = r by omega, hr0, hr1]
    · simp only [chartBase, chartIncl, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Prod.fst_add, Pi.add_apply, dif_neg hr, add_zero]
      split_ifs with hi0 hi1
      · rw [show r = (⟨0, by omega⟩ : Fin (n + 2 + M)) from Fin.ext hi0, ← hp 0 (by omega),
          hs.tag]
      · rw [show r = (⟨1, by omega⟩ : Fin (n + 2 + M)) from Fin.ext hi1, hone]
      · by_cases hij : (r : ℕ) ≤ j + 1
        · rw [show r = (⟨(r : ℕ) - 2 + 2, by omega⟩ : Fin (n + 2 + M)) from
            Fin.ext (by simp; omega), hz ((r : ℕ) - 2) (by omega)]
        · have := hs.rest r (by omega) (by omega)
          rw [hp r r.2] at this
          exact this.symm
  · simp [chartBase, chartIncl, chartDrop]

/-- In a chart the double is a fibrewise submanifold of dimension `n - j`, tangent to the vectors
tangent to the configuration, whose tangent vectors without sphere coordinates come from it. -/
theorem IsTurnable.exists_chart_double {S₀ : Set (Point n a.len)} (h : IsTurnable S₀ j)
    {I : IntervalGrid K a.len} (hS₀ : IsBordismFamily I S₀) (hj : j ≤ n) :
    ∃ M : ℕ, (∀ p ∈ placePoint j ⁻¹' S₀, ∀ q, M ≤ q → p.1.1 q = 0) ∧
      IsFibrewiseSubmanifold (n - j) (inclPoint M ⁻¹' placePoint j ⁻¹' S₀) ∧
      (∀ p ∈ placePoint j ⁻¹' S₀, verticalTangent (placePoint j ⁻¹' S₀) p =
        (verticalTangent (S₀) (placePoint j p)).comap (liftLinear n)) ∧
      ∀ p ∈ placePoint j ⁻¹' S₀, ∀ v ∈ verticalTangent (S₀) (placePoint j p),
        ∃ e ∈ verticalTangent (placePoint j ⁻¹' S₀) p, e.2 = v.2 := by
  obtain ⟨M, hN⟩ := hS₀.exists_chart_le
  obtain ⟨hN, hfam⟩ := hN (n + 2 + M) (by omega)
  have hN' : ∀ p ∈ placePoint j ⁻¹' S₀, ∀ q, M ≤ q → p.1.1 q = 0 := fun p hp q hq ↦ by
    simpa [placePoint, placeCoord] using hN _ hp (n + 2 + q) (by omega)
  set S := inclPoint (n + 2 + M) ⁻¹' S₀
  have hmem : ∀ e s, (chartBase n j M + chartIncl n M e, s) ∈ S ↔
      inclPoint M (e, s) ∈ placePoint j ⁻¹' S₀ := fun e s ↦ by
    show inclPoint (n + 2 + M) (chartBase n j M + chartIncl n M e, s) ∈ S₀ ↔ _
    rw [inclPoint_chartBase_add (e, s)]
    rfl
  let U : Set (((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex a.len) :=
    {q | |q.1.1 ⟨0, by omega⟩ - j| < 1 / 2 ∧ 0 < q.1.1 ⟨1, by omega⟩}
  have hU : IsOpen U := by
    refine IsOpen.inter (s := {q : ((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) ×
      Canon.TopologicalSimplex a.len | |q.1.1 ⟨0, by omega⟩ - (j : ℝ)| < 1 / 2})
      (t := {q | 0 < q.1.1 ⟨1, by omega⟩}) ?_ ?_
    · exact isOpen_lt (by fun_prop) continuous_const
    · exact isOpen_lt continuous_const (by fun_prop)
  have hUS : ∀ q ∈ S, q ∈ U → chartSphere n j M hj q.1 = 0 →
      chartBase n j M + chartIncl n M (chartDrop n M (q.1 - chartBase n j M)) = q.1 :=
    fun _ hq hqU hτ ↦ h.chartBase_add_chartIncl hj hq hqU.1 hqU.2 hτ
  have hUmem : ∀ e s, (chartBase n j M + chartIncl n M e, s) ∈ S →
      (chartBase n j M + chartIncl n M e, s) ∈ U := by
    intro e s _
    show _ ∧ _
    constructor
    · simp [chartBase, chartIncl]
    · simp [chartBase, chartIncl]
  have hT : ∀ e s, (chartBase n j M + chartIncl n M e, s) ∈ S → ∀ w, ∃ v ∈ Submodule.span ℝ
      (tangentConeAt ℝ {x | (x, s) ∈ S} (chartBase n j M + chartIncl n M e)),
        chartSphere n j M hj v = w := by
    intro e s hes w
    obtain ⟨v, hv, hvw, -⟩ := h.chartSphere_surjective hj ((hmem e s).1 hes) w
    exact ⟨v, hv, hvw⟩
  obtain ⟨hsub, htan⟩ := isFibrewiseSubmanifold_affineSlice (d' := n - j) hfam (chartBase n j M)
    (chartIncl n M) (chartDrop n M) chartDrop_chartIncl (chartSphere n j M hj)
    (chartSphere_chartBase hj) (chartSphere_chartIncl hj) hU hUS hUmem hT (by simp; omega)
  have hset : {q : ((Fin M → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex a.len |
      (chartBase n j M + chartIncl n M q.1, q.2) ∈ S} = inclPoint M ⁻¹' placePoint j ⁻¹' S₀ :=
    Set.ext fun q ↦ hmem q.1 q.2
  have hlift : ∀ e, liftLinear n (inclLinear n M e) =
      inclLinear n (n + 2 + M) (chartIncl n M e) := fun e ↦ by
    refine Prod.ext (funext fun r ↦ ?_) ?_
    · by_cases hr : r < n + 2 + M
      · by_cases hr' : r < n + 2
        · simp [liftLinear, liftVector, inclLinear, hr, hr', chartIncl,
            show ¬ n + 2 ≤ r by omega]
        · simp [liftLinear, liftVector, inclLinear, hr, hr', chartIncl,
            show r - (n + 2) < M by omega, show n + 2 ≤ r by omega]
      · simp [liftLinear, liftVector, inclLinear, hr, show ¬ r < n + 2 by omega,
          show ¬ r - (n + 2) < M by omega]
    · simp [liftLinear, liftVector, inclLinear, chartIncl]
  have hvert : ∀ q, (inclPoint M q) ∈ placePoint j ⁻¹' S₀ →
      verticalTangent (placePoint j ⁻¹' S₀) (inclPoint M q) =
        ((Submodule.span ℝ (tangentConeAt ℝ {x | (x, q.2) ∈ S}
          (chartBase n j M + chartIncl n M q.1))).comap (chartIncl n M).toLinearMap).map
          (inclLinear n M).toLinearMap ∧
      verticalTangent (S₀) (placePoint j (inclPoint M q)) =
        (Submodule.span ℝ (tangentConeAt ℝ {x | (x, q.2) ∈ S}
          (chartBase n j M + chartIncl n M q.1))).map
          (inclLinear n (n + 2 + M)).toLinearMap := fun q hq ↦ by
    refine ⟨?_, ?_⟩
    · rw [verticalTangent_inclPoint hN', ← (htan q.1 q.2 ((hmem q.1 q.2).2 hq)).1]
      congr 3
      exact Set.ext fun x ↦ (hmem x q.2).symm
    · rw [← inclPoint_chartBase_add q, verticalTangent_inclPoint hN]
  refine ⟨M, hN', hset ▸ hsub, fun p hp ↦ ?_, fun p hp v hv ↦ ?_⟩
  · obtain ⟨q, rfl⟩ := exists_inclPoint (hN' p hp)
    obtain ⟨h₁, h₂⟩ := hvert q hp
    rw [h₁, h₂]
    refine Submodule.ext fun e ↦ ⟨?_, fun he ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨chartIncl n M x, hx, (hlift x).symm⟩
    · obtain ⟨v, hv, hve⟩ := he
      have hfst : ∀ r : ℕ, (inclLinear n (n + 2 + M) v).1 r = (liftVector e).1 r :=
        fun r ↦ congrFun (congrArg Prod.fst hve) r
      have hτ : chartSphere n j M hj v = 0 := funext fun i ↦ by
        have h' := hfst ((i : ℕ) + 2)
        simpa [liftVector, inclLinear, chartSphere, show (i : ℕ) + 2 < n + 2 + M by omega,
          show (i : ℕ) + 2 < n + 2 by omega] using h'
      have hv' := (htan q.1 q.2 ((hmem q.1 q.2).2 hp)).2 v hv hτ
      refine ⟨chartDrop n M v, show chartIncl n M (chartDrop n M v) ∈ _ from hv'.symm ▸ hv, ?_⟩
      have he' : liftLinear n (inclLinear n M (chartDrop n M v)) = liftLinear n e := by
        rw [hlift, hv']
        exact hve
      refine Prod.ext (funext fun r ↦ ?_) (congrArg (fun z : Ambient n ↦ z.2) he' :)
      simpa [liftLinear, liftVector] using congrArg (fun z : Ambient n ↦ z.1 (n + 2 + r)) he'
  · obtain ⟨q, rfl⟩ := exists_inclPoint (hN' p hp)
    obtain ⟨h₁, h₂⟩ := hvert q hp
    rw [h₂] at hv
    obtain ⟨v₀, hv₀, rfl⟩ := hv
    obtain ⟨u, hu, huw, hu2⟩ := h.chartSphere_surjective hj (e := q.1) (s := q.2) hp
      (chartSphere n j M hj v₀)
    -- without the turning, which has no times, the vector comes from the double
    have hv' := (htan q.1 q.2 ((hmem q.1 q.2).2 hp)).2 (v₀ - u) (sub_mem hv₀ hu)
      (by rw [map_sub, huw, sub_self])
    refine ⟨inclLinear n M (chartDrop n M (v₀ - u)), ?_, by simp [inclLinear, chartDrop, hu2]⟩
    rw [h₁]
    refine Submodule.mem_map_of_mem ?_
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, hv']
    exact sub_mem hv₀ hu

/-- **Doubles are bordisms.** The points of a turnable family over the standard point are a family
of bordisms of dimension `n - j` cut by the same intervals. -/
theorem IsTurnable.isBordismFamilyOfDim {S₀ : Set (Point n a.len)} (h : IsTurnable S₀ j)
    {I : IntervalGrid K a.len} (hS₀ : IsBordismFamily I S₀) (hj : j ≤ n) :
    IsBordismFamilyOfDim (n - j) I (placePoint j ⁻¹' S₀) := by
  obtain ⟨M, hM, hfam, -, htime⟩ := h.exists_chart_double hS₀ hj
  have hclosed : ∀ p ∈ closure (placePoint j ⁻¹' S₀), timeParam p ∈ I.box →
      p ∈ placePoint j ⁻¹' S₀ := fun p hp hb ↦
    hS₀.isClosed _
      (map_mem_closure (continuous_placePoint j) hp fun _ hq ↦ hq) hb
  have hbdd : Bornology.IsBounded ((fun p : Point n a.len ↦ p.1.1) '' placePoint j ⁻¹' S₀) := by
    refine (Bornology.forall_isBounded_image_eval_iff).1 fun r ↦ ?_
    refine ((Bornology.forall_isBounded_image_eval_iff).2
      hS₀.bounded (n + 2 + r)).subset ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, hp, rfl⟩, congrFun (coordPart_placeCoord (n := n) j p.1.1) r⟩
  refine IsBordismFamilyOfDim.intro
    (fun p hp ↦ hS₀.mem_box (placePoint j p) hp)
    ⟨M, hM, hfam⟩ hclosed (fun K hK hKb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hK hKb)
    hbdd fun p hp i j' hij w ↦ ?_
  obtain ⟨v, hv, hvw⟩ := hS₀.submersive _ hp i j' hij w
  obtain ⟨e, he, hev⟩ := htime p hp v hv
  exact ⟨e, he, fun i' hi' ↦ hev ▸ hvw i' hi'⟩

/-- The tangent spaces of the points over the standard point consist of the vectors tangent to
the set; they have dimension `n - j`. -/
theorem IsTurnable.verticalTangent_eq {S₀ : Set (Point n a.len)} (h : IsTurnable S₀ j)
    {I : IntervalGrid K a.len} (hS₀ : IsBordismFamily I S₀) (hj : j ≤ n) {p : Point n a.len}
    (hp : p ∈ placePoint j ⁻¹' S₀) :
    verticalTangent (placePoint j ⁻¹' S₀) p =
        (verticalTangent S₀ (placePoint j p)).comap (liftLinear n) ∧
      finrank ℝ (verticalTangent (placePoint j ⁻¹' S₀) p) = n - j ∧
      FiniteDimensional ℝ (verticalTangent (placePoint j ⁻¹' S₀) p) := by
  obtain ⟨M, hM, hfam, htan, -⟩ := h.exists_chart_double hS₀ hj
  refine ⟨htan p hp, ?_⟩
  obtain ⟨q, rfl⟩ := exists_inclPoint (hM p hp)
  rw [verticalTangent_inclPoint hM, ← hfam.finrank_span_tangentConeAt (p := q) hp]
  exact ⟨(Submodule.equivMapOfInjective _
    (Function.LeftInverse.injective projLinear_inclLinear) _).finrank_eq.symm, inferInstance⟩

/-- Independent vectors which lift to tangent vectors form a basis of the tangent space over the
standard point when there are `n - j` of them. -/
theorem IsTurnable.span_eq {S₀ : Set (Point n a.len)} (h : IsTurnable S₀ j)
    {I : IntervalGrid K a.len} (hS₀ : IsBordismFamily I S₀) (hj : j ≤ n) {p : Point n a.len}
    (hp : p ∈ placePoint j ⁻¹' S₀) {v : Fin (n - j) → Ambient n} (hli : LinearIndependent ℝ v)
    (hv : ∀ d, liftVector (v d) ∈ verticalTangent S₀ (placePoint j p)) :
    Submodule.span ℝ (range v) = verticalTangent (placePoint j ⁻¹' S₀) p := by
  obtain ⟨htan, hfr, hfin⟩ := h.verticalTangent_eq hS₀ hj hp
  refine Submodule.eq_of_le_of_finrank_le (htan ▸ Submodule.span_le.2 (range_subset_iff.2 hv)) ?_
  rw [hfr, finrank_span_eq_card hli, Fintype.card_fin]

variable (h : IsConfigPart σ β)

include h

/-- The doubles of configurations are families of bordisms of dimension `n - j`. -/
theorem IsConfigPart.isBordismFamilyOfDim_doublePart (hj : j ≤ n) :
    IsBordismFamilyOfDim (n - j) σ.family.intervals (doublePart σ β j) :=
  (h.toHasStrata.isTurnable j).isBordismFamilyOfDim (σ.family.isBordismFamily β) hj

/-- The tangent spaces of a double consist of the vectors tangent to the configuration. -/
theorem IsConfigPart.verticalTangent_doublePart (hj : j ≤ n) {p : Point n a.len}
    (hp : p ∈ doublePart σ β j) :
    verticalTangent (doublePart σ β j) p =
      (verticalTangent σ.family.total (placePoint j p)).comap (liftLinear n) := by
  rw [← σ.family.verticalTangent_part (show placePoint j p ∈ σ.family.part β from hp)]
  exact ((h.toHasStrata.isTurnable j).verticalTangent_eq (σ.family.isBordismFamily β) hj hp).1

/-- **Frames of doubles.** At a point in the orthant the first `n - j` vectors of the value form a
basis of the tangent space of the double. -/
theorem IsConfigPart.span_frame (hj : j ≤ n) {p : Point n a.len} (hp : p ∈ doublePart σ β j)
    (hpos : ∀ q < k - j, 0 ≤ p.1.1 q) :
    let v := fun d : Fin (n - j) ↦ (doubleValue σ j
      ⟨p, σ.family.mem_total_of_mem_part hp⟩).2 (d.castLE (Nat.sub_le n j))
    LinearIndependent ℝ v ∧ Submodule.span ℝ (range v) = verticalTangent (doublePart σ β j) p := by
  intro v
  have hc := h.codim_place hp
  obtain ⟨hli, hd⟩ := h.frame ⟨_, σ.family.mem_total_of_mem_part hp⟩ hp (by
    show ∀ q < k - codim (doubleValue σ j ⟨p, σ.family.mem_total_of_mem_part hp⟩),
      0 ≤ coordPart n (placeCoord n j p.1.1) q
    rw [hc, coordPart_placeCoord]
    exact hpos)
  have hli' : LinearIndependent ℝ v :=
    hli.comp (Fin.cast (by rw [show codim (value σ ⟨_, σ.family.mem_total_of_mem_part hp⟩) = j
      from hc])) (Fin.cast_injective _)
  refine ⟨hli', (h.toHasStrata.isTurnable j).span_eq (σ.family.isBordismFamily β) hj hp hli'
    fun d ↦ ?_⟩
  rw [σ.family.verticalTangent_part (show placePoint j p ∈ σ.family.part β from hp)]
  exact (hd _).1

end CobordismSingularities.Excision
