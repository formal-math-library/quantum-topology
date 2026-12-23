import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.SmoothingMember
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedPoints

/-!
# The points of members over their doubles

A point of a member of a family of configurations with a stand-in of codimension `j` is the point
of the double `j` with its coordinates put over this stand-in: changing the stand-in and the
signs of the radial coordinates stays in the part.  So the tangent vectors at such a point give
tangent vectors of the double, and the vectors at a folded point are tangent to the double.

## Main results

* `IsConfigFamily.mem_part_of_fold`, `IsConfigFamily.mem_doubleSet_of_mem_union`
* `IsConfigFamily.mem_tangent_doubleSet`, `IsConfigFamily.exists_tangent_vec`
-/

open Set Filter Canon Canon.Bordism HigherBord CobordismLow
open CobordismSingularities.Excision (coordPart liftVector IsStandIn placeCoord chartBase chartIncl
  chartDrop coordPart_placeCoord isStandIn_placeCoord mem_stratumCoords_iff_inLevel)
open CobordismSingularities.StrataSmoothing (StrataCoords)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m l M : ℕ}

/-- The coordinates in the double of a point over the stand-in of another. -/
theorem coordPart_overStandIn (e : Ambient n) (x : (Fin M → ℝ) × (Fin n → ℝ)) :
    coordPart n (overStandIn e x).1 = extendZero M x.1 :=
  funext fun p ↦ by simp [coordPart, overStandIn]

/-- A point put over its coordinates. -/
theorem overStandIn_doubleCoords {e : Ambient n} (h : ∀ p, n + 2 + M ≤ p → e.1 p = 0) :
    overStandIn e (doubleCoords M e) = e := by
  refine Prod.ext (funext fun p ↦ ?_) rfl
  simp only [overStandIn, doubleCoords, extendZero]
  split_ifs with h₁ h₂
  · rfl
  · rw [Nat.add_sub_cancel' (not_lt.1 h₁)]
  · exact (h p (by omega)).symm

/-- The stand-in is kept. -/
theorem isStandIn_overStandIn {e : Ambient n} {j : ℕ} (hj : j ≤ n) (h : IsStandIn n j e.1)
    (x : (Fin M → ℝ) × (Fin n → ℝ)) : IsStandIn n j (overStandIn e x).1 where
  tag := by simpa [overStandIn] using h.tag
  sphere := by
    refine (Finset.sum_congr rfl fun q hq ↦ ?_).trans h.sphere
    rw [Finset.mem_range] at hq
    simp [overStandIn, show q + 1 < n + 2 by omega]
  rest q hq hq' := by simpa [overStandIn, hq'] using h.rest q hq hq'

/-- The coordinates of the double of a point with zero tail. -/
theorem extendZero_doubleCoords {e : Ambient n} (h : ∀ p, n + 2 + M ≤ p → e.1 p = 0) :
    extendZero M (doubleCoords M e).1 = coordPart n e.1 := by
  rw [← coordPart_overStandIn e, overStandIn_doubleCoords h]

/-- The chart point of a double is the placed point. -/
theorem inclLinear_chartBase_add {j : ℕ} (z : (Fin M → ℝ) × (Fin n → ℝ)) :
    inclLinear n (n + 2 + M) (chartBase n j M + chartIncl n M z) =
      (placeCoord n j (extendZero M z.1), z.2) := by
  refine Prod.ext (funext fun r ↦ ?_) (by simp [inclLinear, chartBase, chartIncl])
  by_cases hr : r < n + 2 + M
  · by_cases hr' : r < n + 2
    · simp [inclLinear, placeCoord, chartBase, chartIncl, hr, hr', show ¬ n + 2 ≤ r by omega]
    · simp [inclLinear, placeCoord, chartBase, chartIncl, hr, hr', extendZero,
        show n + 2 ≤ r by omega, show r - (n + 2) < M by omega, show r ≠ 0 by omega,
        show r ≠ 1 by omega]
  · simp [inclLinear, placeCoord, hr, extendZero, show ¬ r < n + 2 by omega,
      show ¬ r - (n + 2) < M by omega]

variable {X : ConfigShape n k} {K : Fin n → ℕ} {v : ExtSimplex l → ConfigMember X m K}
  {G : ParamFamily n n m K (ExtSimplex l)} {s : ExtSimplex l} {j : ℕ} {β : Fin m}

/-- A double at a parameter is the set of placed points in the member. -/
theorem mem_doubleSet_chart_iff {x : (Fin M → ℝ) × (Fin n → ℝ)} :
    (x, ExtSimplex.chart l s) ∈ doubleSet v j ↔
      (placeCoord n j (extendZero M x.1), x.2) ∈ (v s).base.union := by
  show _ ∈ (v _).base.union ↔ _
  rw [Homeomorph.symm_apply_apply, inclLinear_chartBase_add]

namespace IsConfigFamily

variable (hv : IsConfigFamily v)
include hv

/-- At a point with a stand-in the value has its codimension. -/
theorem exists_value_of_standIn {e : Ambient n} (he : e ∈ (v s).base.part β)
    (hst : IsStandIn n j e.1) : ∃ u, (v s).value e = some u ∧ codim u = j := by
  obtain ⟨w, -, hw⟩ := hv.fieldFamily.exists_value
  refine ⟨_, (hw ⟨(e, s), mem_iUnion.2 ⟨β, he⟩⟩).1, Nat.cast_injective (R := ℝ) ?_⟩
  exact ((hv.member s).standIn β e he _ (hw ⟨(e, s), mem_iUnion.2 ⟨β, he⟩⟩).1).tag.symm.trans
    hst.tag

/-- Points with stand-ins of one codimension over the same folded coordinates and time are in the
same part with the same value. -/
theorem mem_part_of_fold {e e' : Ambient n} (he : e ∈ (v s).base.part β)
    (hst : IsStandIn n j e.1) (hst' : IsStandIn n j e'.1) (ht : e'.2 = e.2)
    (hfold : CobordismSingularities.Excision.fold (k - j) (coordPart n e'.1) =
      CobordismSingularities.Excision.fold (k - j) (coordPart n e.1)) :
    e' ∈ (v s).base.part β ∧ (v s).value e' = (v s).value e := by
  obtain ⟨u, hu, rfl⟩ := hv.exists_value_of_standIn he hst
  obtain ⟨h, h'⟩ := (hv.member s).invariant β e he u hu e'.1 hst' hfold
  rw [← ht] at h h'
  exact ⟨h, h'.trans hu.symm⟩

/-- A point of the member gives a point of the double. -/
theorem mem_doubleSet_of_mem_union (hkn : k ≤ n) (hj : j ≤ k) {e : Ambient n}
    (he : e ∈ (v s).base.union) (hst : IsStandIn n j e.1)
    (h0 : ∀ p, n + 2 + M ≤ p → e.1 p = 0) :
    (doubleCoords M e, ExtSimplex.chart l s) ∈ doubleSet v j := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 he
  refine mem_doubleSet_chart_iff.2 (mem_iUnion.2 ⟨β, (hv.mem_part_of_fold (e' :=
    (placeCoord n j (extendZero M (doubleCoords M e).1), e.2)) hβ hst
      (isStandIn_placeCoord (hj.trans hkn) _) rfl ?_).1⟩)
  rw [coordPart_placeCoord, extendZero_doubleCoords h0]

/-- The coordinates of a folded point are in the double of its codimension. -/
theorem projLinear_mem_doubleSet (hkn : k ≤ n) (hG : G.member = fun s ↦ (v s).base)
    (hN : ∀ β, IsParamFamilyIn n (n + 2 + M) G.grid (G.part β))
    {z : Ambient n × ConfigValue X} (hz : z ∈ memberStrata (v s) β) :
    inclLinear n M (projLinear n M z.1) = z.1 ∧
      (placeCoord n (codim z.2) (extendZero M (projLinear n M z.1).1), z.1.2) ∈
        (v s).base.part β ∧
      (projLinear n M z.1, ExtSimplex.chart l s) ∈ doubleSet v (codim z.2) := by
  obtain ⟨hp, -⟩ := hv.placeCoord_mem hkn hz
  have h0 : ∀ p, M ≤ p → z.1.1 p = 0 := fun p hp' ↦ by
    have h := (hN β).eq_zero ((placeCoord n (codim z.2) z.1.1, z.1.2), s) (by
      rw [← show (G.member s).part = (v s).base.part from
        congrArg (fun μ : FamilyMember n m K ↦ μ.part) (congrFun hG s)] at hp
      exact hp) (n + 2 + p) (by omega)
    simpa [placeCoord, show ¬ n + 2 + p < n + 2 by omega] using h
  have hx : extendZero M (projLinear n M z.1).1 = z.1.1 := funext fun p ↦ by
    by_cases hp' : p < M
    · simp [extendZero, projLinear, hp']
    · simp [extendZero, hp', h0 p (not_lt.1 hp')]
  refine ⟨?_, by rwa [hx], mem_doubleSet_chart_iff.2 (mem_iUnion.2 ⟨β, by rwa [hx]⟩)⟩
  rw [inclLinear_eq, hx]
  rfl

/-- A tangent vector of the member at a point with a stand-in gives one of the double. -/
theorem mem_tangent_doubleSet (hkn : k ≤ n) (hG : G.member = fun s ↦ (v s).base)
    (hN : ∀ β, IsParamFamilyIn n (n + 2 + M) G.grid (G.part β)) (hj : j ≤ k) {e : Ambient n}
    (hst : IsStandIn n j e.1) {u : Ambient n}
    (hu : u ∈ Submodule.span ℝ (tangentConeAt ℝ (v s).base.union e)) :
    doubleCoords M u ∈ StrataCoords.tangent (doubleSet (M := M) v j)
      (doubleCoords M e, ExtSimplex.chart l s) := by
  let L : Ambient n →L[ℝ] (Fin M → ℝ) × (Fin n → ℝ) :=
    (chartDrop n M).comp (projLinear n (n + 2 + M))
  have hL : ∀ e, L e = doubleCoords M e := fun e ↦ rfl
  set O : Set (Ambient n) := {e' | |e'.1 0 - j| < 1}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  have heO : e ∈ O := by simp [O, hst.tag]
  have hmaps : MapsTo L ((v s).base.union ∩ O)
      {x | (x, ExtSimplex.chart l s) ∈ doubleSet v j} := by
    rintro e' ⟨he', hne⟩
    obtain ⟨β', hβ'⟩ := mem_iUnion.1 he'
    obtain ⟨w, -, hw⟩ := hv.fieldFamily.exists_value
    have hval := (hw ⟨(e', s), he'⟩).1
    have hst' := (hv.member s).standIn β' e' hβ' _ hval
    have hcj : codim (w ⟨(e', s), he'⟩) = j := by
      change |e'.1 0 - j| < 1 at hne
      rw [hst'.tag, abs_lt] at hne
      have h₁ : j < codim (w ⟨(e', s), he'⟩) + 1 := by
        exact_mod_cast (show (j : ℝ) < codim (w ⟨(e', s), he'⟩) + 1 by linarith)
      have h₂ : codim (w ⟨(e', s), he'⟩) < j + 1 := by
        exact_mod_cast (show (codim (w ⟨(e', s), he'⟩) : ℝ) < j + 1 by linarith)
      omega
    rw [hcj] at hst'
    rw [mem_ofPred_eq, hL]
    refine hv.mem_doubleSet_of_mem_union hkn hj he' hst' fun p hp ↦ ?_
    rw [← show (G.member s).part = (v s).base.part from
      congrArg (fun μ : FamilyMember n m K ↦ μ.part) (congrFun hG s)] at hβ'
    exact (hN β').eq_zero (e', s) hβ' p hp
  rw [← hL u, ← hL e]
  rw [← tangentConeAt_inter_nhds (hO.mem_nhds heO)] at hu
  exact (Submodule.span_le (p := (Submodule.span ℝ (tangentConeAt ℝ
      {x | (x, ExtSimplex.chart l s) ∈ doubleSet v j} (L e))).comap L.toLinearMap)).2
    (fun w hw ↦ Submodule.subset_span (mapsTo_tangentConeAt L hmaps e hw)) hu

/-- **Vectors at folded points.** The vectors of a representative at a folded point are the
inclusions of tangent vectors of the double. -/
theorem exists_tangent_vec (hkn : k ≤ n) (hG : G.member = fun s ↦ (v s).base)
    (hN : ∀ β, IsParamFamilyIn n (n + 2 + M) G.grid (G.part β)) {i : Fin (k + 1)}
    {x : Ambient n} {r : StratumRep X i} (hz : (x, mkValue i r) ∈ memberStrata (v s) β)
    (d : Fin n) :
    inclLinear n M (projLinear n M (r.vec d)) = r.vec d ∧
      projLinear n M (r.vec d) ∈ StrataCoords.tangent (doubleSet (M := M) v (i : ℕ))
        (projLinear n M x, ExtSimplex.chart l s) := by
  obtain ⟨hp, hu⟩ := hv.placeCoord_mem hkn hz
  have htan := ((hv.frame_memberStrata hkn hz).2.1 d).1
  have hproj : doubleCoords M ((placeCoord n i x.1, x.2) : Ambient n) = projLinear n M x := by
    refine Prod.ext (funext fun p ↦ ?_) rfl
    simp [doubleCoords, projLinear, placeCoord]
  have hdrop : doubleCoords M (liftVector (r.vec d)) = projLinear n M (r.vec d) := by
    refine Prod.ext (funext fun p ↦ ?_) rfl
    simp [doubleCoords, projLinear, liftVector]
  refine ⟨?_, hdrop ▸ hproj ▸ hv.mem_tangent_doubleSet hkn hG hN (Fin.is_le i)
    (isStandIn_placeCoord ((Fin.is_le i).trans hkn) _) htan⟩
  have h0 : ∀ q, n + 2 + M ≤ q → (liftVector (r.vec d)).1 q = 0 := fun q hq ↦ by
    have hβ : (((placeCoord n i x.1, x.2) : Ambient n), s) ∈ G.part β := by
      rw [← show (G.member s).part = (v s).base.part from
        congrArg (fun μ : FamilyMember n m K ↦ μ.part) (congrFun hG s)] at hp
      exact hp
    obtain ⟨w, hw⟩ : ∃ w, inclLinear n (n + 2 + M) w = liftVector (r.vec d) := by
      rw [← congrFun hG s, ← G.paramTangent_total_eq_span (_, s)] at htan
      obtain ⟨y, hy⟩ := exists_paramIncl ((hN β).eq_zero _ hβ)
      have h := paramTangent_paramIncl (N := n + 2 + M) (M := G.total) (fun p hp ↦ by
        obtain ⟨γ, hγ⟩ := mem_iUnion.1 hp
        exact (hN γ).eq_zero p hγ) y
      rw [hy] at h
      rw [h] at htan
      obtain ⟨w, -, hw⟩ := htan
      exact ⟨w, hw⟩
    rw [← hw]
    simp [inclLinear, show ¬ q < n + 2 + M by omega]
  rw [inclLinear_eq]
  refine Prod.ext (funext fun p ↦ ?_) rfl
  by_cases hp' : p < M
  · simp [extendZero, projLinear, hp']
  · have := h0 (n + 2 + p) (by omega)
    simp only [liftVector, show ¬ n + 2 + p < n + 2 by omega, if_false,
      Nat.add_sub_cancel_left] at this
    simp [extendZero, hp', this]

end IsConfigFamily

end CobordismSingularities.Structured.Excision
