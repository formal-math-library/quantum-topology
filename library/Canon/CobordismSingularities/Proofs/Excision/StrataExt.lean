import Canon.CobordismSingularities.Proofs.Excision.Frames
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentFields

/-!
# Configurations with the same strata

Configurations over the same intervals with the same strata are equal.  A point of the strata
lies in the orthant of a double, so it and the vectors of its frame use only the coordinates of
its stratum.

## Main results

* `CobordismSingularities.Excision.IsConfig.eq_of_strata_eq`: the strata determine a
  configuration.
* `CobordismSingularities.Excision.IsConfigPart.strata_support`: strata and their frames use only
  the coordinates of the stratum, and there are only as many vectors as its dimension.
-/

open Set Canon.Bordism
open CobordismLow.Opens (value)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k l : ℕ} {X : SingularityShape n k} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ τ : StructuredFamily (fieldStructure (configType X)) m K a} {β : Fin m}

/-- The strata determine a configuration over given intervals. -/
theorem IsConfig.eq_of_strata_eq (hσ : IsConfig σ) (hτ : IsConfig τ)
    (hI : σ.family.intervals = τ.family.intervals) (h : ∀ β, strata σ β = strata τ β) : σ = τ := by
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext hI (funext fun β ↦ (hσ β).part_eq_of_strata_eq (hτ β) (h β)))
    fun p hp hp' ↦ ?_
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  have hβ' : p ∈ τ.family.part β := (hσ β).part_eq_of_strata_eq (hτ β) (h β) ▸ hβ
  exact ((hσ β).value_eq_of_strata_eq (hτ β) (h β) hβ hβ').symm

/-- A vertical vector has no component in a coordinate that vanishes on the family. -/
theorem verticalTangent_apply_eq_zero {M : Set (Point n l)} {q : ℕ}
    (hM : ∀ x ∈ M, x.1.1 q = 0) {p : Point n l} (hp : p ∈ M) {e : Ambient n}
    (he : e ∈ verticalTangent M p) : e.1 q = 0 := by
  let L : Ambient n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) q).comp
      (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ))
  suffices h : verticalTangent M p ≤ LinearMap.ker L.toLinearMap from h he
  refine Submodule.span_le.2 fun v hv ↦ ?_
  have hmaps : MapsTo L (fibre M p.2) {0} := fun x hx ↦ hM (x, p.2) hx
  have hv' := mapsTo_tangentConeAt L hmaps p.1 hv
  rw [show L p.1 = 0 from hM p hp] at hv'
  exact tangentConeAt_subset_zero
    (fun h ↦ (accPt_iff_nhds.1 h univ Filter.univ_mem).elim fun y hy ↦ hy.2 hy.1.2) hv'

/-- A point of the strata and the vectors of its frame use only the coordinates of its
stratum, and the vectors beyond its dimension vanish. -/
theorem IsConfigPart.strata_support (h : IsConfigPart σ β)
    {z : Point n a.len × ConfigValue X} (hj : codim z.2 ≤ n) (hz : z ∈ strata σ β) :
    (∀ q ∉ stratumCoords k (codim z.2), z.1.1.1 q = 0) ∧
      ∀ d : Fin n, (∀ q ∉ stratumCoords k (codim z.2), (z.2.2 d).1 q = 0) ∧
        (n - codim z.2 ≤ d → z.2.2 d = 0) := by
  obtain ⟨⟨⟨x, t⟩, s⟩, v⟩ := z
  have hfold : fold (k - codim v) x = x := by
    obtain ⟨p, hp, e⟩ := hz
    obtain rfl : v = _ := congrArg Prod.snd e
    obtain rfl : x = _ := congrArg (fun w ↦ w.1.1.1) e
    funext q
    simp only [foldedCoord, fold]
    split_ifs <;> simp
  obtain ⟨hp, hv⟩ := h.exists_mem_of_strata (y := placeCoord n (codim v) x)
    (isStandIn_placeCoord hj _) (by rw [foldedCoord, coordPart_placeCoord, hfold]; exact hz)
  have hp' : (((x, t), s) : Point n a.len) ∈ doublePart σ β (codim v) := hp
  refine ⟨fun q hq ↦ h.doublePart_support hp' hq, fun d ↦ ?_⟩
  have hpos : ∀ r < k - codim v, 0 ≤ x r := fun r hr ↦ by
    rw [← hfold]
    simp [fold, hr]
  have hd' := ((h.frame ⟨_, σ.family.mem_total_of_mem_part hp⟩ hp (by
    rw [hv]
    show ∀ r < k - codim v, 0 ≤ coordPart n (placeCoord n (codim v) x) r
    rw [coordPart_placeCoord]
    exact hpos)).2 d).2
  rw [hv] at hd'
  refine ⟨fun q hq ↦ ?_, hd'⟩
  rcases lt_or_ge (d : ℕ) (n - codim v) with hd | hd
  · have hmem : frameMap (codim v)
        (doubleValue σ (codim v) ⟨_, σ.family.mem_total_of_mem_part hp'⟩)
          (EuclideanSpace.single ⟨d, hd⟩ (1 : ℝ)) ∈
        verticalTangent (doublePart σ β (codim v)) ((x, t), s) :=
      (h.range_frameMap hj hp' hpos).2 ▸ ⟨_, rfl⟩
    have hv' : doubleValue σ (codim v) ⟨((x, t), s), σ.family.mem_total_of_mem_part hp'⟩ = v := hv
    rw [frameMap_single, hv'] at hmem
    exact verticalTangent_apply_eq_zero (fun _ hy ↦ h.doublePart_support hy hq) hp' hmem
  · rw [hd' hd]
    rfl

end CobordismSingularities.Excision
