import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily
import Canon.CobordismSingularities.Proofs.Excision.Slices
import Canon.CobordismSingularities.Proofs.Generic.StrataPieces
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibreSubmanifold

/-!
# The doubled strata of a member of a configuration

At one parameter the coordinates of the points of the stratum `j` at one point of the sphere form
a submanifold of dimension `n - j`, invariant under negating radials.  Over an open window of times
where the collars have a uniform width they form a stratified set, with bands inside this width.

## Main definitions

* `CobordismSingularities.Excision.configStratum σ W s j`: the coordinates over a window.
* `CobordismSingularities.Excision.configFeature k d e n M`: the adapted coordinates of the
  coordinates of the double.

## Main results

* `CobordismSingularities.Excision.isSubmanifold_configStratum`.
* `CobordismSingularities.Excision.exists_uniform_collar`.
-/

open Set Filter Canon Canon.Bordism
open HigherBord (extendZero)
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Generic (InLevel signFlip IsRadialSigns levelProj tangentSpan)
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow CobordismLow.Generic

attribute [local simp] chartDrop_chartIncl

variable {n k M : ℕ}

/-- The coordinates of configurations with the coordinates of the double after the first
`n + 2`. -/
abbrev ConfigCoords (n M : ℕ) : Type := (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)

/-- Placing in a chart keeps the times. -/
@[simp]
theorem chartIncl_snd (z : (Fin M → ℝ) × (Fin n → ℝ)) : (chartIncl n M z).2 = z.2 := rfl

/-- Reading the double in a chart keeps the times. -/
@[simp]
theorem chartDrop_snd (v : ConfigCoords n M) : (chartDrop n M v).2 = v.2 := rfl

/-- The coordinates of the standard point: the tag, then `1`, then zeros. -/
theorem chartBase_fst (j : ℕ) (q : Fin (n + 2 + M)) :
    (chartBase n j M).1 q = if (q : ℕ) = 0 then (j : ℝ) else if (q : ℕ) = 1 then 1 else 0 :=
  rfl

/-- The standard point has no times. -/
@[simp]
theorem chartBase_snd (j : ℕ) : (chartBase n j M).2 = 0 := rfl

/-- The standard point is zero in the coordinates of the double. -/
@[simp]
theorem chartDrop_chartBase (j : ℕ) : chartDrop n M (chartBase n j M) = 0 := by
  refine Prod.ext (funext fun p ↦ ?_) rfl
  show (chartBase n j M).1 (Fin.natAdd (n + 2) p) = 0
  rw [chartBase_fst, Fin.val_natAdd, if_neg (by omega), if_neg (by omega)]

/-- The first coordinates of included coordinates of the double vanish. -/
theorem chartIncl_fst_of_lt (z : (Fin M → ℝ) × (Fin n → ℝ)) {q : Fin (n + 2 + M)}
    (hq : (q : ℕ) < n + 2) : (chartIncl n M z).1 q = 0 := by
  simp [chartIncl, not_le.2 hq]

/-- Configuration coordinates are their first part plus those of the double. -/
theorem eq_of_chartDrop_eq {v v' : ConfigCoords n M}
    (h : ∀ q : Fin (n + 2 + M), (q : ℕ) < n + 2 → v.1 q = v'.1 q)
    (hdrop : chartDrop n M v = chartDrop n M v') : v = v' := by
  refine Prod.ext (funext fun q ↦ ?_) (congrArg Prod.snd hdrop :)
  refine Fin.addCases (fun q ↦ h _ q.isLt) (fun q ↦ ?_) q
  exact congrFun (congrArg Prod.fst hdrop :) q

/-- The feature of configurations: the adapted coordinates, with squared radials, of the
coordinates of the double. -/
def configFeature (k : ℕ) (d e : ℕ → ℝ) (n M : ℕ) (y : Fin (n + 2 + M) → ℝ) : Fin M → ℝ :=
  Generic.evenCoords k d e M fun p ↦ y (Fin.natAdd (n + 2) p)

/-- The feature of configurations is smooth. -/
theorem contDiff_configFeature {d e : ℕ → ℝ} (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i)
    (he : ∀ i ∈ Finset.Icc 1 k, 0 < e i) : ContDiff ℝ ∞ (configFeature k d e n M) :=
  (Generic.contDiff_evenCoords hd he).comp (contDiff_pi.2 fun _ ↦ contDiff_apply ℝ ℝ _)

variable {l : ℕ} {s : Canon.TopologicalSimplex l}

/-- The coordinates of the double of a point, padded with zeros. -/
theorem coordPart_inclPoint (v : ConfigCoords n M) :
    coordPart n (inclPoint (n + 2 + M) (v, s)).1.1 = extendZero M (chartDrop n M v).1 := by
  funext p
  show (if h : n + 2 + p < n + 2 + M then v.1 ⟨n + 2 + p, h⟩ else 0) =
    if h : p < M then v.1 (Fin.natAdd (n + 2) ⟨p, h⟩) else 0
  by_cases hp : p < M
  · rw [dif_pos hp, dif_pos (by omega)]
    rfl
  · rw [dif_neg hp, dif_neg (by omega)]

/-- An early coordinate of a point. -/
theorem inclPoint_apply_of_lt (v : ConfigCoords n M) {q : ℕ} (hq : q < n + 2 + M) :
    (inclPoint (l := l) (n + 2 + M) (v, s)).1.1 q = v.1 ⟨q, hq⟩ :=
  dif_pos hq

/-- The chosen point of the sphere is a stand-in. -/
theorem isStandIn_chartBase {j : ℕ} (hj : j ≤ n) (z : (Fin M → ℝ) × (Fin n → ℝ)) :
    IsStandIn n j (inclPoint (l := l) (n + 2 + M)
      (chartBase n j M + chartIncl n M z, s)).1.1 := by
  rw [inclPoint_chartBase_add (q := (z, s))]
  exact isStandIn_placeCoord hj _

variable {X : SingularityShape n k} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- The codimension is at most the length. -/
theorem codim_le (v : ConfigValue X) : codim v ≤ k := Nat.lt_succ_iff.1 v.1.ofTopology.1.2

variable {σ : StructuredFamily (fieldStructure (configType X)) m K a} {β : Fin m}
  {s : Canon.TopologicalSimplex a.len}

/-- Points with a stand-in and the same folded coordinates are in the part, with the same
value. -/
theorem HasStrata.exists_of_fold (hσ : HasStrata σ β) {v v' : ConfigCoords n M}
    (hv : inclPoint (n + 2 + M) (v, s) ∈ σ.family.part β) (ht : v'.2 = v.2)
    (hs : IsStandIn n (codim (value σ ⟨_, σ.family.mem_total_of_mem_part hv⟩))
      (inclPoint (n + 2 + M) (v', s)).1.1)
    (hf : fold (k - codim (value σ ⟨_, σ.family.mem_total_of_mem_part hv⟩))
        (extendZero M (chartDrop n M v').1) =
      fold (k - codim (value σ ⟨_, σ.family.mem_total_of_mem_part hv⟩))
        (extendZero M (chartDrop n M v).1)) :
    ∃ h : inclPoint (n + 2 + M) (v', s) ∈ σ.family.part β,
      value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ =
        value σ ⟨_, σ.family.mem_total_of_mem_part hv⟩ := by
  obtain ⟨v'₁, v'₂⟩ := v'
  obtain rfl : v'₂ = v.2 := ht
  exact hσ.invariant ⟨_, σ.family.mem_total_of_mem_part hv⟩ hv _ hs
    (by
      show fold _ (coordPart n (inclPoint (l := a.len) (n + 2 + M) ((v'₁, v.2), s)).1.1) =
        fold _ (coordPart n (inclPoint (l := a.len) (n + 2 + M) (v, s)).1.1)
      rw [coordPart_inclPoint, coordPart_inclPoint]
      exact hf)

variable (σ) in
/-- The coordinates of the double of the points of the stratum `j` at the chosen point of the
sphere, over a window of times. -/
def configStratum (W : Set (Fin n → ℝ)) (s : Canon.TopologicalSimplex a.len) (j : ℕ) :
    Set ((Fin M → ℝ) × (Fin n → ℝ)) :=
  {z | z.2 ∈ W ∧
    inclPoint (n + 2 + M) (chartBase n j M + chartIncl n M z, s) ∈ σ.family.total}

variable {W : Set (Fin n → ℝ)}

/-- The value at a point of a stratum has its codimension. -/
theorem codim_eq_of_mem (hσ : HasStrata σ β) {j : ℕ} {z : (Fin M → ℝ) × (Fin n → ℝ)}
    (h : inclPoint (n + 2 + M) (chartBase n j M + chartIncl n M z, s) ∈ σ.family.part β) :
    codim (value σ ⟨_, σ.family.mem_total_of_mem_part h⟩) = j := by
  have h₁ := (hσ.standIn ⟨_, σ.family.mem_total_of_mem_part h⟩ h).tag
  rw [inclPoint_apply_of_lt _ (by omega : 0 < n + 2 + M), Prod.fst_add, Pi.add_apply,
    chartIncl_fst_of_lt z (show ((⟨0, _⟩ : Fin (n + 2 + M)) : ℕ) < n + 2 from Nat.succ_pos _),
    add_zero] at h₁
  rw [chartBase_fst, if_pos rfl] at h₁
  exact_mod_cast h₁.symm

/-- A stratum is supported in its coordinates. -/
theorem support_configStratum (hσ : ∀ β, HasStrata σ β) {j : ℕ} {z : (Fin M → ℝ) × (Fin n → ℝ)}
    (hz : z ∈ configStratum σ W s j) {p : Fin M} (hp : ¬ InLevel k j p) : z.1 p = 0 := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hz.2
  have h := (hσ β).support ⟨_, hz.2⟩ hβ p
  rw [codim_eq_of_mem (hσ β) hβ] at h
  have h' := h fun hmem ↦ hp (hmem.imp (fun hlt ↦ ⟨by omega, by omega⟩) id)
  rw [coordPart_inclPoint, map_add, chartDrop_chartBase, zero_add, chartDrop_chartIncl,
    Generic.extendZero_val] at h'
  exact h'

/-- Radial signs change only the signs of the folded radials. -/
theorem fold_signFlip {j : ℕ} {sg : Fin M → ℝ} (hsg : IsRadialSigns k sg)
    {z : (Fin M → ℝ) × (Fin n → ℝ)} (hz : ∀ p : Fin M, ¬ InLevel k j p → z.1 p = 0) :
    fold (k - j) (extendZero M (signFlip n sg z).1) = fold (k - j) (extendZero M z.1) := by
  funext q
  unfold fold
  by_cases hq : q < M
  · simp only [extendZero, dif_pos hq, Generic.signFlip_fst]
    split
    · rcases (hsg ⟨q, hq⟩).1 with h | h <;> simp [h, abs_neg]
    · next hqj =>
      by_cases hqk : q < k
      · simp [hz ⟨q, hq⟩ (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> simp only at * <;> omega)]
      · simp [(hsg ⟨q, hq⟩).2 (not_lt.1 hqk)]
  · simp [extendZero, hq]

/-- Negated radials stay in the stratum, in the same part with the same value. -/
theorem exists_signFlip (hσ : ∀ β, HasStrata σ β) (hkn : k ≤ n) {j : ℕ} {sg : Fin M → ℝ}
    (hsg : IsRadialSigns k sg) {z : (Fin M → ℝ) × (Fin n → ℝ)}
    (hz : inclPoint (n + 2 + M) (chartBase n j M + chartIncl n M z, s) ∈ σ.family.part β) :
    ∃ h : inclPoint (n + 2 + M) (chartBase n j M + chartIncl n M (signFlip n sg z), s) ∈
        σ.family.part β,
      value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ =
        value σ ⟨_, σ.family.mem_total_of_mem_part hz⟩ := by
  have hj := codim_eq_of_mem (hσ β) hz
  refine (hσ β).exists_of_fold hz (by simp) ?_ ?_
  · rw [hj]
    exact isStandIn_chartBase ((hj ▸ codim_le _).trans hkn) _
  · rw [hj]
    simp only [map_add, chartDrop_chartBase, zero_add, chartDrop_chartIncl]
    exact fold_signFlip hsg fun p hp ↦
      support_configStratum (W := univ) hσ ⟨trivial, σ.family.mem_total_of_mem_part hz⟩ hp

/-- A point of a part gives a point of a stratum with the same coordinates and value. -/
theorem exists_mem_configStratum (hσ : ∀ β, HasStrata σ β) (hkn : k ≤ n) {v : ConfigCoords n M}
    (hv : inclPoint (n + 2 + M) (v, s) ∈ σ.family.part β) :
    ∃ h : inclPoint (n + 2 + M) (chartBase n
          (codim (value σ ⟨_, σ.family.mem_total_of_mem_part hv⟩)) M +
        chartIncl n M (chartDrop n M v), s) ∈ σ.family.part β,
      value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ =
        value σ ⟨_, σ.family.mem_total_of_mem_part hv⟩ :=
  (hσ β).exists_of_fold hv (by simp)
    (isStandIn_chartBase ((codim_le _).trans hkn) _) (by simp [map_add])

/-- The folded point of a point of the stratum in the orthant is a point of the strata. -/
theorem mem_strata_of_nonneg {j : ℕ} {z : (Fin M → ℝ) × (Fin n → ℝ)}
    (hz : inclPoint (n + 2 + M) (chartBase n j M + chartIncl n M z, s) ∈ σ.family.part β)
    (hpos : ∀ p : Fin M, (p : ℕ) < k → 0 ≤ z.1 p) :
    (((extendZero M z.1, z.2), s), value σ ⟨_, σ.family.mem_total_of_mem_part hz⟩) ∈
      strata σ β := by
  refine ⟨_, hz, ?_⟩
  have hfold : fold (k - codim (value σ ⟨_, σ.family.mem_total_of_mem_part hz⟩))
      (extendZero M z.1) = extendZero M z.1 := by
    funext q
    unfold fold
    split
    · next hq =>
      refine abs_of_nonneg ?_
      unfold extendZero
      split
      · exact hpos _ (show q < k by omega)
      · exact le_rfl
    · rfl
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) rfl) rfl
  · show extendZero M z.1 = foldedCoord _ _
    simp only [foldedCoord, coordPart_inclPoint, map_add, chartDrop_chartBase, zero_add,
      chartDrop_chartIncl]
    exact hfold.symm
  · show z.2 = (chartBase n j M + chartIncl n M z).2
    simp

/-- A point of the strata is the folded point of a point of a stratum. -/
theorem exists_of_mem_strata (hσ : ∀ β, HasStrata σ β) (hkn : k ≤ n)
    (hN : IsChartBound σ.family (n + 2 + M)) {z : (Fin M → ℝ) × (Fin n → ℝ)}
    {val : ConfigValue X} (hz : (((extendZero M z.1, z.2), s), val) ∈ strata σ β) :
    ∃ h : inclPoint (n + 2 + M) (chartBase n (codim val) M + chartIncl n M z, s) ∈
        σ.family.part β,
      value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ = val := by
  obtain ⟨p, hp, he⟩ := hz
  have hpv := inclPoint_projLinear (N := n + 2 + M)
    (hN.zero p (σ.family.mem_total_of_mem_part hp))
  obtain ⟨v, t, rfl⟩ : ∃ v t, inclPoint (n + 2 + M) (v, t) = p := ⟨_, _, hpv⟩
  obtain rfl : t = s := congrArg (fun w ↦ w.1.2) he.symm
  obtain rfl := congrArg Prod.snd he
  have hx := congrArg (fun w ↦ w.1.1.1) he
  simp only [foldedCoord, coordPart_inclPoint] at hx
  refine (hσ β).exists_of_fold hp ?_ ?_ ?_
  · have ht : z.2 = v.2 := congrArg (fun w ↦ w.1.1.2) he
    simp [ht]
  · exact isStandIn_chartBase ((codim_le _).trans hkn) _
  · simp only [map_add, chartDrop_chartBase, zero_add, chartDrop_chartIncl]
    rw [hx]
    funext q
    unfold fold
    split <;> simp

/-- The value of a point of a stratum has the label of the values at nearby points, and these are
in the same part. -/
theorem eventually_same_label (σ : StructuredFamily (fieldStructure (configType X)) m K a)
    {p : Point n a.len} (hp : p ∈ σ.family.part β) :
    ∀ᶠ q in 𝓝 p, ∀ hq : q ∈ σ.family.total, q ∈ σ.family.part β ∧
      (value σ ⟨q, hq⟩).1 = (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩).1 := by
  have hc : Continuous fun q : σ.family.total ↦ (value σ q).1 :=
    continuous_fst.comp (σ.str : TangentField (configType X) σ.family.total).continuous_value
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1
    ((isOpen_discrete {(value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩).1}).preimage hc)
  have hpU : p ∈ U := by
    have : (⟨p, σ.family.mem_total_of_mem_part hp⟩ : σ.family.total) ∈
        Subtype.val ⁻¹' U := by rw [hUe]; rfl
    exact this
  filter_upwards [hU.mem_nhds hpU, ((σ.family.isOpenPullback_part β) p hp).2] with q hqU hq hqt
  refine ⟨hq.2 (by simpa using hqt), ?_⟩
  have : (⟨q, hqt⟩ : σ.family.total) ∈ Subtype.val ⁻¹' U := hqU
  rw [hUe] at this
  exact this

/-- Cutting a submanifold by an open set. -/
theorem isSubmanifold_inter_isOpen {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    {S U : Set V} (hS : IsSubmanifold d S) (hU : IsOpen U) : IsSubmanifold d (U ∩ S) := by
  intro p hp
  obtain ⟨c, hc⟩ := hS p hp.2
  refine ⟨
    { domain := c.domain ∩ c.param ⁻¹' U
      source := (U ∩ c.source) ∩ c.coord ⁻¹' (c.domain ∩ c.param ⁻¹' U)
      param := c.param
      coord := c.coord
      isOpen_domain := c.contDiffOn_param.continuousOn.isOpen_inter_preimage c.isOpen_domain hU
      isOpen_source := (c.contDiffOn_coord.continuousOn.mono
        inter_subset_right).isOpen_inter_preimage
        (hU.inter c.isOpen_source)
        (c.contDiffOn_param.continuousOn.isOpen_inter_preimage c.isOpen_domain hU)
      contDiffOn_param := c.contDiffOn_param.mono inter_subset_left
      contDiffOn_coord := c.contDiffOn_coord.mono fun _ hy ↦ hy.1.2
      param_mem := fun x hx ↦ ⟨⟨hx.2, (c.param_mem x hx.1).1⟩, ⟨hx.2, (c.param_mem x hx.1).2⟩,
        by rw [mem_preimage, c.coord_param x hx.1]; exact hx⟩
      coord_mem := fun _ hy ↦ hy.2
      coord_param := fun x hx ↦ c.coord_param x hx.1
      param_coord := fun y hy ↦ c.param_coord y ⟨hy.1.2, hy.2.1.2⟩ }, ⟨hp.1, hc⟩,
    c.coord_mem p hc, ?_⟩
  rw [mem_preimage, c.param_coord p ⟨hp.2, hc⟩]
  exact hp.1

/-- **The strata are submanifolds.** At one parameter the stratum `j` is the slice of the member
through one point of the sphere, so it is a submanifold of dimension `n - j`. -/
theorem isSubmanifold_configStratum (hσ : ∀ β, HasStrata σ β) (hkn : k ≤ n)
    (hN : IsChartBound σ.family (n + 2 + M)) (hW : IsOpen W) {j : ℕ} (hj : j ≤ k) :
    IsSubmanifold (n - j) (configStratum (M := M) σ W s j) := by
  have hjn : j ≤ n := hj.trans hkn
  let S : Set (ConfigCoords n M × Canon.TopologicalSimplex a.len) :=
    inclPoint (n + 2 + M) ⁻¹' σ.family.total
  let τ := chartSphere n j M hjn
  let e₀ : Fin (n + 2 + M) := ⟨0, by omega⟩
  let e₁ : Fin (n + 2 + M) := ⟨1, by omega⟩
  let U : Set (ConfigCoords n M × Canon.TopologicalSimplex a.len) :=
    {q | |q.1.1 e₀ - j| < 1 / 2 ∧ 0 < q.1.1 e₁}
  have hU : IsOpen U := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_lt (((continuous_apply e₀).comp (continuous_fst.comp continuous_fst)).sub
        continuous_const).abs continuous_const
    · exact isOpen_lt continuous_const
        ((continuous_apply e₁).comp (continuous_fst.comp continuous_fst))
  have hmemU : ∀ (z : (Fin M → ℝ) × (Fin n → ℝ)) (t : Canon.TopologicalSimplex a.len),
      (chartBase n j M + chartIncl n M z, t) ∈ U := fun z t ↦ by
    refine ⟨?_, ?_⟩ <;>
    · rw [Prod.fst_add, Pi.add_apply, chartIncl_fst_of_lt z (by simp [e₀, e₁])]
      simp [chartBase_fst, e₀, e₁]
  have hUS : ∀ q ∈ S, q ∈ U → τ q.1 = 0 →
      chartBase n j M + chartIncl n M (chartDrop n M (q.1 - chartBase n j M)) = q.1 := by
    intro q hq hqU hτ
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (hq : inclPoint (n + 2 + M) q ∈ σ.family.total)
    have hst := (hσ β).standIn ⟨_, σ.family.mem_total_of_mem_part hβ⟩ hβ
    set c := codim (value σ ⟨_, σ.family.mem_total_of_mem_part hβ⟩)
    have hval : ∀ {i : ℕ} (hi : i < n + 2 + M),
        (inclPoint (n + 2 + M) q).1.1 i = q.1.1 ⟨i, hi⟩ := fun hi ↦ dif_pos hi
    have h0 : q.1.1 e₀ = c := (hval e₀.2).symm.trans hst.tag
    have hcj : c = j := by
      have h := hqU.1
      rw [h0] at h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h' : (c : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h
        linarith
      · have h' : (j : ℝ) + 1 ≤ c := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)] at h
        linarith
    have hz : ∀ i, i < j → (inclPoint (n + 2 + M) q).1.1 (i + 2) = 0 := fun i hi ↦
      (hval (show i + 2 < n + 2 + M by omega)).trans (congrFun hτ ⟨i, hi⟩)
    have h1 : q.1.1 e₁ = 1 := by
      have h := hst.sphere
      rw [hcj, Finset.sum_range_succ', Finset.sum_eq_zero (fun i hi ↦ by
        rw [show i + 1 + 1 = i + 2 from rfl, hz i (Finset.mem_range.1 hi), zero_pow two_ne_zero]),
        zero_add, hval e₁.2] at h
      exact (pow_eq_one_iff_of_nonneg hqU.2.le two_ne_zero).1 h
    refine eq_of_chartDrop_eq (fun i hi ↦ ?_) ?_
    · rw [Prod.fst_add, Pi.add_apply, chartIncl_fst_of_lt _ hi, add_zero]
      show (if (i : ℕ) = 0 then (j : ℝ) else if (i : ℕ) = 1 then 1 else 0) = _
      split
      · next h => rw [show i = e₀ from Fin.ext h, h0, hcj]
      split
      · next h => rw [show i = e₁ from Fin.ext h, h1]
      · next h₀ h₁ =>
        rw [← hval i.2]
        by_cases hij : (i : ℕ) ≤ j + 1
        · have := hz ((i : ℕ) - 2) (by omega)
          rwa [show (i : ℕ) - 2 + 2 = i from by omega, eq_comm] at this
        · exact (hst.rest i (by omega) hi).symm
    · simp [map_sub]
  have hτT : ∀ z t, (chartBase n j M + chartIncl n M z, t) ∈ S → ∀ w, ∃ v ∈ Submodule.span ℝ
      (tangentConeAt ℝ {x | (x, t) ∈ S} (chartBase n j M + chartIncl n M z)), τ v = w := by
    intro z t hzt w
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (hzt : inclPoint (n + 2 + M) _ ∈ σ.family.total)
    rw [inclPoint_chartBase_add (q := (z, t))] at hβ
    obtain ⟨v, hv, hvw, -⟩ := ((hσ β).isTurnable j).chartSphere_surjective hjn hβ w
    exact ⟨v, Submodule.span_mono (tangentConeAt_mono
      (show {x | (x, t) ∈ inclPoint (n + 2 + M) ⁻¹' σ.family.part β} ⊆ {x | (x, t) ∈ S} from
        fun x hx ↦ σ.family.mem_total_of_mem_part hx)) hv, hvw⟩
  have hslice := (isFibrewiseSubmanifold_affineSlice (d' := n - j) hN.total (chartBase n j M)
    (chartIncl n M) (chartDrop n M) chartDrop_chartIncl τ (chartSphere_chartBase hjn)
    (chartSphere_chartIncl hjn)
    hU hUS (fun z t _ ↦ hmemU z t) hτT
    (by rw [Module.finrank_fin_fun]; omega)).1.isSubmanifold_fibre s
  exact isSubmanifold_inter_isOpen hslice (hW.preimage continuous_snd)

/-- **Uniform collars.** Over a compact set of times and parameters inside the box all parts have
collars of one width. -/
theorem exists_uniform_collar (hσ : IsConfig σ)
    {Kt : Set ((Fin n → ℝ) × Canon.TopologicalSimplex a.len)} (hK : IsCompact Kt)
    (hKbox : Kt ⊆ σ.family.intervals.box) :
    ∃ c : ℝ, 0 < c ∧ ∀ (i : Fin k) (β : Fin m) (z : Point n a.len × ConfigValue X),
      timeParam z.1 ∈ Kt → codim z.2 ≤ i → z.1.1.1 (radialCoord k i) < c →
        (z ∈ strata σ β ↔ z ∈ coneSet i (strata σ β)) := by
  have h : ∀ q : Kt, ∃ O, IsOpen O ∧ q.1 ∈ O ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (i : Fin k) (β : Fin m) (z : Point n a.len × ConfigValue X),
        timeParam z.1 ∈ O → codim z.2 ≤ i → z.1.1.1 (radialCoord k i) < c →
          (z ∈ strata σ β ↔ z ∈ coneSet i (strata σ β)) := by
    rintro ⟨q, hq⟩
    choose O hO hqO c hc hiff using fun ib : Fin k × Fin m ↦ (hσ ib.2).collar ib.1 q (hKbox hq)
    refine ⟨⋂ ib, O ib, isOpen_iInter_of_finite hO, mem_iInter.2 hqO,
      Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin k × Fin m) ↦ o.elim 1 c), ?_,
      fun i β z hzO hzi hzc ↦ hiff (i, β) z (mem_iInter.1 hzO _) hzi (hzc.trans_le
        (Finset.inf'_le (fun o : Option (Fin k × Fin m) ↦ o.elim 1 c)
          (Finset.mem_univ (some (i, β)))))⟩
    refine (Finset.lt_inf'_iff _).2 fun o _ ↦ ?_
    cases o with
    | none => exact one_pos
    | some ib => exact hc ib
  choose O hO hqO c hc hiff using h
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover O hO fun q hq ↦ mem_iUnion.2 ⟨⟨q, hq⟩, hqO _⟩
  classical
  refine ⟨(insert 1 (T.image c)).min' (Finset.insert_nonempty _ _),
    (Finset.lt_min'_iff _ _).2 fun x hx ↦ ?_, fun i β z hz hzi hzc ↦ ?_⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact one_pos
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
      exact hc q
  · obtain ⟨q, hqT, hzq⟩ := mem_iUnion₂.1 (hT hz)
    exact hiff q i β z hzq hzi (hzc.trans_le (Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c hqT))))

end CobordismSingularities.Excision
