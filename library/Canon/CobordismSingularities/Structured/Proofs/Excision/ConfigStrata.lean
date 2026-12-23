import Canon.CobordismSingularities.Proofs.Excision.ConfigStrata
import Canon.CobordismSingularities.Proofs.Generic.ImmersedSlices
import Canon.CobordismSingularities.Structured.Proofs.Excision.CollarSegment
import Canon.CobordismSingularities.Structured.Proofs.Excision.Slices

/-!
# The doubled strata of a member of a structured configuration

The positions of the strata see of a value only its codimension, so they are those of a
configuration of framed strata with one label in each codimension and no links, and what is proved
of such positions holds of them.  The values fix the tangent vectors: in the orthant those of a
stratum are the combinations of the vectors of a representative.

## Main definitions

* `CobordismSingularities.Structured.Excision.tagValues σ`: the family with the codimensions only.
* `CobordismSingularities.Structured.Excision.HasExactCollar σ s W c`: collars of one width.

## Main results

* `CobordismSingularities.Structured.Excision.IsConfig.hasStrata_tagValues`.
* `CobordismSingularities.Structured.Excision.IsConfig.map_tangentSpan_eq`: the tangent vectors
  are spanned by the vectors of a representative.
* `CobordismSingularities.Structured.Excision.IsConfig.exists_uniform_collar`.
-/

open Set Filter Module Canon Canon.Bordism
open HigherBord (extendZero)
open CobordismLow.Opens (fieldBord value mapValue)
open CobordismSingularities.Excision (coordPart fold placePoint placeCoord chartBase chartIncl
  chartDrop IsStandIn inclPoint_chartBase_add coordPart_placeCoord coordPart_inclPoint configStratum
  HasStrata)
open CobordismSingularities.Generic (InLevel signFlip IsRadialSigns levelProj tangentSpan)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow CobordismLow.Generic

variable {n k M : ℕ} {X : ConfigShape n k}

variable (n k) in
/-- The shape with one label in each codimension and no links. -/
def tagShape : SingularityShape n k :=
  ⟨fun _ ↦ PUnit, fun _ _ _ ↦ ∅⟩

/-- A value with only its codimension kept. -/
def tagValue (v : ConfigValue X) : CobordismSingularities.Excision.ConfigValue (tagShape n k) :=
  (WithTopology.toTopology ⊥ ⟨v.1, PUnit.unit⟩, 0)

/-- Keeping only the codimension is continuous. -/
theorem continuous_tagValue : Continuous (tagValue : ConfigValue X → _) :=
  continuous_sigma fun j ↦ (continuous_const : Continuous fun _ : StratumValue X j ↦
    ((WithTopology.toTopology ⊥ ⟨j, PUnit.unit⟩, 0) :
      CobordismSingularities.Excision.ConfigValue (tagShape n k)))

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- The family with the codimensions of the values only, as one of framed strata. -/
def tagValues (σ : StructuredFamily (fieldStructure (configType X)) m K a) :
    StructuredFamily (fieldStructure (CobordismSingularities.Excision.configType (tagShape n k)))
      m K a :=
  mapValue ⟨tagValue, continuous_tagValue⟩ σ fun _ ↦ trivial

variable {σ : StructuredFamily (fieldStructure (configType X)) m K a} {β : Fin m}
  {s : Canon.TopologicalSimplex a.len} {W : Set (Fin n → ℝ)}

/-- **Positions.** The strata of a structured configuration are those of the family of their
codimensions. -/
theorem IsConfig.hasStrata_tagValues (hσ : IsConfig σ) (β : Fin m) :
    HasStrata (tagValues σ) β where
  standIn p hp := (hσ β).standIn p hp
  invariant p hp y hy hf :=
    let ⟨h, hv⟩ := (hσ β).invariant p hp y hy hf
    ⟨h, congrArg tagValue hv⟩
  support p hp := (hσ β).support p hp

variable (s) in
/-- The point of a member at the coordinates of a stratum. -/
abbrev stratumPoint (j : ℕ) (z : (Fin M → ℝ) × (Fin n → ℝ)) : Point n a.len :=
  inclPoint (n + 2 + M) (chartBase n j M + chartIncl n M z, s)

variable {j : ℕ} {z : (Fin M → ℝ) × (Fin n → ℝ)}

/-- The coordinates of the double of the point. -/
theorem coordPart_stratumPoint (j : ℕ) :
    coordPart n (stratumPoint s j z).1.1 = extendZero M z.1 := by
  simp [stratumPoint, coordPart_inclPoint, map_add,
    CobordismSingularities.Excision.chartDrop_chartIncl]

/-- Its times are those of the coordinates. -/
theorem stratumPoint_time (j : ℕ) : (stratumPoint s j z).1.2 = z.2 := by
  simp [stratumPoint, inclPoint]

/-- The value at a point of a stratum has its codimension. -/
theorem IsConfig.codim_stratumPoint (hσ : IsConfig σ) {h : stratumPoint s j z ∈ σ.family.total} :
    codim (value σ ⟨_, h⟩) = j := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 h
  exact CobordismSingularities.Excision.codim_eq_of_mem (hσ.hasStrata_tagValues β) hβ

/-- Negated radials stay in the stratum, in the same part with the same value. -/
theorem IsConfig.exists_stratumPoint_signFlip (hσ : IsConfig σ) (hkn : k ≤ n) {sg : Fin M → ℝ}
    (hsg : IsRadialSigns k sg) (hz : stratumPoint s j z ∈ σ.family.part β) :
    ∃ h : stratumPoint s j (signFlip n sg z) ∈ σ.family.part β,
      value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ =
        value σ ⟨_, σ.family.mem_total_of_mem_part hz⟩ := by
  have hj := hσ.codim_stratumPoint (h := σ.family.mem_total_of_mem_part hz)
  have hst : IsStandIn n j (stratumPoint s j (signFlip n sg z)).1.1 :=
    CobordismSingularities.Excision.isStandIn_chartBase
      ((hj.symm.trans_le (Nat.lt_succ_iff.1
        (value σ ⟨_, σ.family.mem_total_of_mem_part hz⟩).1.2)).trans hkn) _
  obtain ⟨h, hv⟩ := (hσ β).invariant ⟨_, σ.family.mem_total_of_mem_part hz⟩ hz
    (stratumPoint s j (signFlip n sg z)).1.1 (by rw [hj]; exact hst) (by
      simp only [foldedCoord, hj, coordPart_stratumPoint]
      exact CobordismSingularities.Excision.fold_signFlip hsg fun p hp ↦
        CobordismSingularities.Excision.support_configStratum (σ := tagValues σ) (W := univ)
          hσ.hasStrata_tagValues ⟨trivial, σ.family.mem_total_of_mem_part hz⟩ hp)
  have he : (((stratumPoint s j (signFlip n sg z)).1.1, (stratumPoint s j z).1.2),
      (stratumPoint s j z).2) = stratumPoint s j (signFlip n sg z) :=
    Prod.ext (Prod.ext rfl (by simp [stratumPoint_time])) rfl
  exact ⟨he ▸ h, (congrArg (value σ) (Subtype.ext he.symm)).trans hv⟩

/-- The folded point of a point of a stratum in the orthant is a point of the strata. -/
theorem mem_strata_of_nonneg (hz : stratumPoint s j z ∈ σ.family.part β)
    (hpos : ∀ p : Fin M, (p : ℕ) < k → 0 ≤ z.1 p) :
    (((extendZero M z.1, z.2), s), value σ ⟨_, σ.family.mem_total_of_mem_part hz⟩) ∈
      strata σ β := by
  refine ⟨_, hz, Prod.ext (Prod.ext (Prod.ext ?_ (stratumPoint_time (s := s) j).symm) rfl) rfl⟩
  show extendZero M z.1 = foldedCoord _ _
  simp only [foldedCoord, coordPart_stratumPoint]
  funext q
  unfold fold
  split
  · next hq =>
    refine (abs_of_nonneg ?_).symm
    unfold extendZero
    split
    · exact hpos _ (show q < k by omega)
    · exact le_rfl
  · rfl

/-- A point of the strata is the folded point of a point of a stratum. -/
theorem IsConfig.exists_of_mem_strata (hσ : IsConfig σ) (hkn : k ≤ n) {val : ConfigValue X}
    (hz : (((extendZero M z.1, z.2), s), val) ∈ strata σ β) :
    ∃ h : stratumPoint s (codim val) z ∈ σ.family.part β,
      value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ = val := by
  obtain ⟨p, hp, he⟩ := hz
  obtain rfl := congrArg Prod.snd he
  have hst : IsStandIn n (codim (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩))
      (stratumPoint s (codim (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)) z).1.1 :=
    CobordismSingularities.Excision.isStandIn_chartBase
      ((Nat.lt_succ_iff.1 (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩).1.2).trans hkn) _
  have hx : extendZero M z.1 =
      fold (k - codim (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)) (coordPart n p.1.1) :=
    congrArg (fun w ↦ w.1.1.1) he
  obtain ⟨h, hv⟩ := (hσ β).invariant ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp
    (stratumPoint s (codim (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)) z).1.1 hst (by
      simp only [foldedCoord, coordPart_stratumPoint, hx]
      funext q
      unfold fold
      split <;> simp)
  have hp' : ((((stratumPoint s (codim (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)) z).1.1,
      p.1.2), p.2) : Point n a.len) =
      stratumPoint s (codim (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)) z :=
    Prod.ext (Prod.ext rfl ((congrArg (fun w ↦ w.1.1.2) he).symm.trans
      (stratumPoint_time _).symm)) (congrArg (fun w ↦ w.1.2) he).symm
  exact ⟨hp' ▸ h, (congrArg (value σ) (Subtype.ext hp'.symm)).trans hv⟩

/-- Vectors that vanish from the index `n - c` on are spanned by those before it. -/
theorem span_range_vec {c : ℕ} {v : Fin n → Ambient n}
    (h : ∀ d : Fin n, n - c ≤ d → v d = 0) :
    Submodule.span ℝ (range fun d : Fin (n - c) ↦ v (d.castLE (Nat.sub_le n c))) =
      Submodule.span ℝ (range v) := by
  refine (Submodule.span_mono (range_subset_iff.2 fun d ↦ mem_range_self _)).antisymm
    (Submodule.span_le.2 (range_subset_iff.2 fun d ↦ ?_))
  by_cases hd : (d : ℕ) < n - c
  · exact Submodule.subset_span ⟨⟨d, hd⟩, rfl⟩
  · rw [h d (not_lt.1 hd)]
    exact Submodule.zero_mem _

/-- **The tangent vectors of a stratum.** At a point in the orthant they are the combinations of
the vectors of a representative, which are independent. -/
theorem IsConfig.map_tangentSpan_eq (hσ : IsConfig σ) (hkn : k ≤ n)
    (hN : IsChartBound σ.family (n + 2 + M)) (hW : IsOpen W) {j : Fin (k + 1)}
    (hz : z ∈ configStratum (tagValues σ) W s j) (hpos : ∀ p : Fin M, (p : ℕ) < k → 0 ≤ z.1 p)
    {r : StratumRep X j} (hr : value σ ⟨stratumPoint s j z, hz.2⟩ = mkValue j r) :
    LinearIndependent ℝ (fun d : Fin (n - j) ↦ r.vec (d.castLE (Nat.sub_le n j))) ∧
      (tangentSpan (configStratum (tagValues σ) W s j) z).map (inclLinear n M).toLinearMap =
        Submodule.span ℝ (range r.vec) := by
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hz.2
  have hp : inclPoint M (z, s) ∈ doublePart σ β j := by
    show placePoint _ (inclPoint M (z, s)) ∈ σ.family.part β
    rw [← inclPoint_chartBase_add (q := (z, s))]
    exact hβ
  obtain ⟨hli, hspan⟩ := (hσ β).span_vec (hjk.trans hkn) hp (fun q hq ↦ by
      show 0 ≤ (inclPoint M (z, s)).1.1 q
      simp only [inclPoint]
      split
      · exact hpos _ (show q < k by omega)
      · exact le_rfl) (r := r)
    ((congrArg (value σ) (Subtype.ext (inclPoint_chartBase_add (q := (z, s))).symm)).trans hr)
  obtain ⟨-, hd, -⟩ := (hσ β).frame ⟨_, hz.2⟩ hβ (by
      show ∀ q < k - codim (value σ ⟨stratumPoint s j z, hz.2⟩),
        0 ≤ coordPart n (stratumPoint s j z).1.1 q
      intro q hq
      replace hq : q < k - (j : ℕ) := lt_of_lt_of_eq hq
        (congrArg (k - ·) (hσ.codim_stratumPoint (h := hz.2)))
      rw [coordPart_stratumPoint]
      unfold extendZero
      split
      · exact hpos _ (show q < k by omega)
      · exact le_rfl) j r hr
  refine ⟨hli, ?_⟩
  rw [← span_range_vec fun d ↦ (hd d).2]
  have hN' : ∀ p' ∈ doublePart σ β j, ∀ q, M ≤ q → p'.1.1 q = 0 := fun p' hp' q hq ↦ by
    simpa [placePoint, placeCoord] using
      hN.zero _ (σ.family.mem_total_of_mem_part (β := β) hp') (n + 2 + q) (by omega)
  rw [verticalTangent_inclPoint hN' (z, s)] at hspan
  refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
  · rw [hspan]
    refine Submodule.map_mono (Submodule.span_mono ?_)
    rw [← tangentConeAt_inter_nhds (t := Prod.snd ⁻¹' W)
      ((hW.preimage continuous_snd).mem_nhds hz.1)]
    refine tangentConeAt_mono fun v hv ↦ ⟨hv.2, ?_⟩
    rw [inclPoint_chartBase_add (q := (v, s))]
    exact σ.family.mem_total_of_mem_part (β := β) hv.1
  · rw [finrank_span_eq_card hli, Fintype.card_fin]
    refine (Submodule.finrank_map_le _ _).trans_eq
      (CobordismSingularities.Generic.finrank_tangentSpan
        (CobordismSingularities.Excision.isSubmanifold_configStratum hσ.hasStrata_tagValues hkn hN
          hW hjk) hz)

variable (σ) in
/-- The strata are the cones on the deeper ones below the width over the times. -/
def HasExactCollar (s : Canon.TopologicalSimplex a.len) (W : Set (Fin n → ℝ)) (c : ℝ) : Prop :=
  ∀ (i : Fin k) (β : Fin m) (z : Point n a.len × ConfigValue X),
    z.1.1.2 ∈ W → z.1.2 = s → codim z.2 ≤ i → z.1.1.1 (radialCoord k i) < c →
      (z ∈ strata σ β ↔ z ∈ coneSet i (strata σ β))

/-- **Uniform collars.** Over a compact set of times and parameters in the box the collars of all
parts have one width over every window. -/
theorem IsConfig.exists_uniform_collar (hσ : IsConfig σ)
    {Kt : Set ((Fin n → ℝ) × Canon.TopologicalSimplex a.len)} (hK : IsCompact Kt)
    (hKbox : Kt ⊆ σ.family.intervals.box) :
    ∃ c : ℝ, 0 < c ∧
      ∀ s (W : Set (Fin n → ℝ)), (∀ t ∈ W, (t, s) ∈ Kt) → HasExactCollar σ s W c := by
  choose c hc h using fun β : Fin m ↦ (hσ β).exists_collarWidth hK hKbox
  refine ⟨Finset.univ.inf' Finset.univ_nonempty fun o : Option (Fin m) ↦ o.elim 1 c, ?_,
    fun s W hWK i β z hzW hzs hi hr ↦ h β i z
      (show (z.1.1.2, z.1.2) ∈ Kt by rw [hzs]; exact hWK _ hzW) hi (hr.trans_le (Finset.inf'_le
        (fun o : Option (Fin m) ↦ o.elim 1 c) (Finset.mem_univ (some β))))⟩
  refine (Finset.lt_inf'_iff _).2 fun o _ ↦ ?_
  cases o with
  | none => exact one_pos
  | some β => exact hc β

end CobordismSingularities.Structured.Excision
