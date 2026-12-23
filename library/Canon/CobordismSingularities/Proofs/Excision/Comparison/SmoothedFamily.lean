import Canon.CobordismSingularities.Proofs.Excision.Comparison.Model
import Canon.CobordismSingularities.Proofs.Excision.Comparison.SmoothedConfig

/-!
# The deformation from a smoothing of configurations

A smoothing of the members of a roomy family of configurations which keeps their conditions gives,
with the carried values, a deformation of the family in configurations to one whose members come
from a tuple of disjoint bordisms; it is fixed over the faces and adds no label.

At a point in the orthant the carried frame is tangent: near the standard point with the same
folded coordinates the zero set is mapped into itself by replacing the stand-in, an affine map
whose linear part forgets the coordinates of the stand-in.

## Main results

* `CobordismSingularities.Excision.SmoothedConfig.exists_family`
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Excision

variable {n k m l : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ}

/-- Folding twice is folding once. -/
theorem fold_fold_self (c : ℕ) (x : ℕ → ℝ) : fold c (fold c x) = fold c x :=
  funext fun q ↦ by
    unfold fold
    split <;> simp [abs_abs]

/-- A point of coordinates `x` and time `t` over the stand-in of `e`. -/
def overHead (e : Ambient n) (x : Ambient n) : Ambient n :=
  (fun q ↦ if q < n + 2 then e.1 q else x.1 q, x.2)

/-- A point of `ℝ^N` from its coordinates. -/
theorem inclLinear_projLinear {N : ℕ} {e : Ambient n} (h : ∀ q, N ≤ q → e.1 q = 0) :
    inclLinear n N (projLinear n N e) = e :=
  congrArg Prod.fst ((paramIncl_eq (d := n) (N := N) (projLinear n N e, PUnit.unit)).symm.trans
    (paramIncl_projLinear (p := (e, PUnit.unit)) h))

/-- The coordinates from `N` on vanish in `ℝ^N`. -/
theorem inclLinear_eq_zero {N : ℕ} (w : Coords n N) (q : ℕ) (hq : N ≤ q) :
    (inclLinear n N w).1 q = 0 := by
  rw [inclLinear_eq]
  exact dif_neg (not_lt.2 hq)

/-- The vanishing of coordinates is inherited by the vectors lifted from the double. -/
theorem liftVector_eq_zero {N : ℕ} {e : Ambient n} (h : ∀ q, N ≤ q → e.1 q = 0) (q : ℕ)
    (hq : N ≤ q) : (liftVector (⟨coordPart n e.1, e.2⟩ : Ambient n)).1 q = 0 := by
  simp only [liftVector, coordPart]
  split
  · rfl
  · rw [Nat.add_sub_cancel' (le_of_not_gt ‹_›)]
    exact h q hq

/-- The linear map that forgets the coordinates of the stand-in. -/
def forgetHead (n N : ℕ) : Coords n N →L[ℝ] Coords n N :=
  LinearMap.toContinuousLinearMap ((projLinear n N).toLinearMap ∘ₗ liftLinear n ∘ₗ
    { toFun := fun u ↦ dropCoords N u
      map_add' := fun u u' ↦ by simp [dropCoords, Prod.ext_iff, funext_iff, coordPart]
      map_smul' := fun r u ↦ by simp [dropCoords, Prod.ext_iff, funext_iff, coordPart] })

/-- Forgetting the stand-in keeps exactly the part in the double. -/
theorem inclLinear_forgetHead {N : ℕ} (u : Coords n N) :
    inclLinear n N (forgetHead n N u) = liftVector (dropCoords N u) := by
  show inclLinear n N (projLinear n N (liftVector (dropCoords N u))) = _
  exact inclLinear_projLinear (liftVector_eq_zero fun q hq ↦ inclLinear_eq_zero u q hq)

namespace SmoothedConfig

variable {v : ExtSimplex l → ConfigMember X m K} {F : Finset (Fin (l + 1))}
  (C : SmoothedConfig v F) (hv : IsConfigFamily v)

/-- The value at a point of the deformed family. -/
def carriedValue (p : Ambient n × (ExtSimplex l × I)) : ConfigValue X :=
  smoothedValue C.N C.P C.lab (chartCoord C.N p)

omit hv in
/-- The folded point over the standard stand-in is in the zero set, with the same label. -/
theorem standardPoint_mem (hk : k ≤ n) {β : Fin m} {z : Coords n C.N × ((Fin l → ℝ) × I)}
    (hz : z ∈ C.Z) (hU : (z.1, z.2.1) ∈ C.U β) :
    inclLinear n C.N (standardPoint C.N (C.lab (z.1, z.2.1)) z.1) =
        (placeCoord n (codim (C.lab (z.1, z.2.1)))
          (foldedCoord (inclLinear n C.N z.1).1 (C.lab (z.1, z.2.1))), z.1.2) ∧
      (standardPoint C.N (C.lab (z.1, z.2.1)) z.1, z.2) ∈ C.Z ∧
      (standardPoint C.N (C.lab (z.1, z.2.1)) z.1, z.2.1) ∈ C.U β ∧
      C.lab (standardPoint C.N (C.lab (z.1, z.2.1)) z.1, z.2.1) = C.lab (z.1, z.2.1) ∧
      IsStandard C.N (C.lab (z.1, z.2.1)) (standardPoint C.N (C.lab (z.1, z.2.1)) z.1) := by
  set u := C.lab (z.1, z.2.1)
  have hc : codim u ≤ n := (Nat.lt_succ_iff.1 u.1.ofTopology.1.isLt).trans hk
  obtain ⟨w, hw, hwZ, hwU, hlab⟩ := C.invariant β z hz hU
    (placeCoord n (codim u) (foldedCoord (inclLinear n C.N z.1).1 u)) (isStandIn_placeCoord hc _)
    (show fold _ (coordPart n (placeCoord n (codim u) _)) = _ by
      rw [coordPart_placeCoord]
      exact fold_fold_self _ _)
  have hw' : w = standardPoint C.N u z.1 := by
    rw [← projLinear_inclLinear w, hw]
    rfl
  subst hw'
  refine ⟨hw, hwZ, hwU, hlab, ?_, fun q hq ↦ ?_⟩
  · rw [hw, coordPart_placeCoord]
  · rw [hw, coordPart_placeCoord]
    show 0 ≤ fold (k - codim u) _ q
    rw [fold, if_pos hq]
    exact abs_nonneg _

omit hv in
/-- The standard point of a standard point is the point. -/
theorem standardPoint_eq_self {N : ℕ} {u : ConfigValue X} {w : Coords n N}
    (h : IsStandard N u w) : standardPoint N u w = w := by
  rw [standardPoint, show foldedCoord (inclLinear n N w).1 u = coordPart n (inclLinear n N w).1 from
    funext fun q ↦ by
      unfold foldedCoord fold
      split
      · exact abs_of_nonneg (h.2 q ‹_›)
      · rfl, ← h.1]
  exact projLinear_inclLinear w

/-- The deformed tuple. -/
theorem isParamFamilyIn_part (β : Fin m) :
    IsParamFamilyIn n C.N (C.G.grid.pull ⟨Prod.fst, continuous_fst⟩ :
      ParamGrid K (ExtSimplex l × I)) (smoothedPart C.N C.Z (C.U β)) :=
  isParamFamilyIn_smoothedPart C.smoothing rfl C.isOpen_U C.disjoint_U C.exists_U C.norm_le
    (fun z hz i j hb ↦ C.surjective_cut z hz i j
      ⟨(sub_le_self _ (C.δ_pos z.2.1).le).trans hb.1,
        hb.2.trans (le_add_of_nonneg_right (C.δ_pos z.2.1).le)⟩) β

/-- The deformed tuple as a tuple of families. -/
def smoothedTuple : ParamFamily n n m K (ExtSimplex l × I) :=
  ⟨C.G.grid.pull ⟨Prod.fst, continuous_fst⟩, fun β ↦ smoothedPart C.N C.Z (C.U β),
    fun β ↦ ⟨C.N, C.isParamFamilyIn_part β⟩, fun _ _ hne ↦
      disjoint_left.2 fun _ hp hp' ↦ disjoint_left.1 (C.disjoint_U hne) hp.2.2 hp'.2.2⟩

open Classical in
/-- The deformed members with the carried values. -/
def deformed (q : ExtSimplex l × I) : ConfigMember X m K :=
  ⟨C.smoothedTuple.member q,
    fun e ↦ if e ∈ (C.smoothedTuple.member q).union then some (C.carriedValue (e, q)) else none⟩

omit hv in
/-- The points of a deformed part. -/
theorem mem_part_iff {q : ExtSimplex l × I} {β : Fin m} {e : Ambient n} :
    e ∈ (C.deformed q).base.part β ↔ (e, q) ∈ smoothedPart C.N C.Z (C.U β) :=
  Iff.rfl

omit hv in
/-- The point given by coordinates in the zero set is in its part. -/
theorem inclLinear_mem_part {q : ExtSimplex l × I} {β : Fin m} {w : Coords n C.N}
    (hw : (w, (ExtSimplex.chart l q.1, q.2)) ∈ C.Z) (hU : (w, ExtSimplex.chart l q.1) ∈ C.U β) :
    inclLinear n C.N w ∈ (C.deformed q).base.part β := by
  refine C.mem_part_iff.2 ?_
  have h := (paramIncl_mem_smoothedPart_iff (Z := C.Z) (U := C.U β) (w, q)).2 ⟨hw, hU⟩
  rwa [paramIncl_eq] at h

omit hv in
/-- The values at the points of the deformed members. -/
theorem eq_carriedValue {q : ExtSimplex l × I} {e : Ambient n} {u : ConfigValue X}
    (hu : (C.deformed q).value e = some u) : u = C.carriedValue (e, q) := by
  by_cases he : e ∈ (C.smoothedTuple.member q).union
  · exact (Option.some_injective _ ((if_pos he).symm.trans hu)).symm
  · exact absurd (hu.symm.trans (if_neg he)) (Option.some_ne_none u)

omit hv in
/-- At a point of the orthant the carried frame is tangent to the deformed member. -/
theorem liftVector_mem_span (hk : k ≤ n) {q : ExtSimplex l × I} {β : Fin m} {e : Ambient n}
    (he : e ∈ (C.deformed q).base.part β)
    (hpos : ∀ r < k - codim (C.carriedValue (e, q)), 0 ≤ coordPart n e.1 r) (d : Fin n) :
    liftVector ((C.carriedValue (e, q)).2 d) ∈
      Submodule.span ℝ (tangentConeAt ℝ (C.deformed q).base.union e) := by
  obtain ⟨h0, hz, hU⟩ := C.mem_part_iff.1 he
  set z := chartCoord C.N (e, q) with hzdef
  set u := C.lab (z.1, z.2.1) with hu
  obtain ⟨hstd, hstdZ, hstdU, hlab, -⟩ := C.standardPoint_mem hk hz hU
  set w₀ := standardPoint C.N u z.1 with hw₀
  have he' : inclLinear n C.N z.1 = e := inclLinear_projLinear h0
  -- the affine map which puts the stand-in of `e`
  let head : Coords n C.N := projLinear n C.N
    ((fun r ↦ if r < n + 2 then e.1 r else 0, 0) : Ambient n)
  let φ : Coords n C.N → Coords n C.N := fun w ↦ head + forgetHead n C.N w
  have hφ : ∀ w : Coords n C.N,
      inclLinear n C.N (φ w) = overHead e (inclLinear n C.N w) := fun w ↦ by
    rw [map_add, inclLinear_forgetHead, inclLinear_projLinear fun r hr ↦ by
      simp [show ¬ r < n + 2 from fun h ↦ by have := C.le; omega]]
    refine Prod.ext (funext fun r ↦ ?_) (by simp [overHead, liftVector, dropCoords]; rfl)
    show (if r < n + 2 then e.1 r else 0) + _ = _
    simp only [overHead, liftVector, dropCoords, coordPart]
    split
    · simp
    · rw [Nat.add_sub_cancel' (le_of_not_gt ‹_›), zero_add]
  have hφ₀ : φ w₀ = z.1 := by
    rw [← projLinear_inclLinear (φ w₀), hφ, ← projLinear_inclLinear z.1, he', hstd]
    refine congrArg (projLinear n C.N) (Prod.ext (funext fun r ↦ ?_) rfl)
    simp only [overHead, placeCoord]
    split
    · rfl
    · rw [he', show foldedCoord e.1 u (r - (n + 2)) = coordPart n e.1 (r - (n + 2)) by
        unfold foldedCoord fold
        split
        · exact abs_of_nonneg (hpos _ ‹_›)
        · rfl]
      show e.1 (n + 2 + (r - (n + 2))) = _
      rw [Nat.add_sub_cancel' (le_of_not_gt ‹_›)]
  -- near the standard point it maps the slice into itself
  let S : Set (Coords n C.N) := {w | (w, z.2) ∈ C.Z}
  have hnhds : ∀ᶠ w in 𝓝[S] w₀, φ w ∈ S := by
    have hcont : ContinuousWithinAt (fun w ↦ (C.lab (w, z.2.1)).1) S w₀ := by
      have := (C.continuousOn_lab.fst).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun w (hw : w ∈ S) ↦ hw)
      exact this w₀ hstdZ
    filter_upwards [hcont.eventually ((isOpen_discrete {u.1}).mem_nhds (by
      show (C.lab (w₀, z.2.1)).1 ∈ ({u.1} : Set _)
      rw [hlab]; exact rfl)), self_mem_nhdsWithin] with w hw hwS
    obtain ⟨β', hβ'⟩ := C.exists_U _ hwS
    have hcd : codim (C.lab (w, z.2.1)) = codim u :=
      congrArg (fun L : WithDiscreteTopology (Σ j, X.Label j) ↦ (L.ofTopology.1 : ℕ)) hw
    have hs : IsStandIn n (codim (C.lab (w, z.2.1))) (overHead e (inclLinear n C.N w)).1 := by
      have hse : IsStandIn n (codim u) e.1 := he' ▸ C.standIn z hz
      rw [hcd]
      refine ⟨?_, ?_, fun r hr hr' ↦ ?_⟩
      · simpa [overHead] using hse.tag
      · refine Eq.trans (Finset.sum_congr rfl fun r hr ↦ ?_) hse.sphere
        have := Finset.mem_range.1 hr
        have hc : codim u ≤ n := (Nat.lt_succ_iff.1 u.1.ofTopology.1.isLt).trans hk
        simp [overHead, show r + 1 < n + 2 by omega]
      · simpa [overHead, hr'] using hse.rest r hr hr'
    obtain ⟨w', hw', hw'Z, -, -⟩ := C.invariant β' (w, z.2) hwS hβ' _ hs
      (congrArg (fold _) (funext fun r ↦ by simp [overHead, coordPart]))
    have : w' = φ w := by
      rw [← projLinear_inclLinear w', ← projLinear_inclLinear (φ w), hw', hφ]
      rfl
    exact this ▸ hw'Z
  -- so its linear part maps the tangent vectors there to those at the point
  have hrange := C.smoothing.range_eq _ hstdZ
  have hmem : C.P (w₀, z.2) (liftCoords C.N (u.2 d)) ∈
      Submodule.span ℝ (tangentConeAt ℝ S w₀) :=
    hrange ▸ LinearMap.mem_range_self _ _
  have hmap : forgetHead n C.N (C.P (w₀, z.2) (liftCoords C.N (u.2 d))) ∈
      Submodule.span ℝ (tangentConeAt ℝ S z.1) := by
    have hle : Submodule.span ℝ (tangentConeAt ℝ S w₀) ≤
        (Submodule.span ℝ (tangentConeAt ℝ S z.1)).comap (forgetHead n C.N).toLinearMap := by
      refine Submodule.span_le.2 fun x hx ↦ Submodule.subset_span ?_
      rw [← hφ₀]
      obtain ⟨T, hT, hTS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnhds
      have hcone : x ∈ tangentConeAt ℝ (T ∩ S) w₀ := by
        rwa [inter_comm, tangentConeAt_congr (t := S) (nhdsWithin_inter_of_mem'
          (mem_nhdsWithin_of_mem_nhds hT))]
      exact tangentConeAt_mono (image_subset_iff.2 fun w hw ↦ hTS hw)
        (((forgetHead n C.N).hasFDerivAt.const_add head).hasFDerivWithinAt.mapsTo_tangent_cone
          hcone)
    exact hle hmem
  show _ ∈ Submodule.span ℝ
    (tangentConeAt ℝ (C.smoothedTuple.member (e, q).2).union (e, q).1)
  rw [← C.smoothedTuple.paramTangent_total_eq_span (e, q), C.smoothedTuple.paramTangent_total
    (β := β) (C.mem_part_iff.1 he)]
  show _ ∈ paramTangent (smoothedPart C.N C.Z (C.U β)) (e, q)
  rw [paramTangent_smoothedPart C.smoothing (C.isOpen_U β) (C.mem_part_iff.1 he),
    C.smoothing.range_eq _ hz]
  exact ⟨_, hmap, inclLinear_forgetHead _⟩

omit hv in
/-- The deformed members form a family of members with values. -/
theorem isFieldMemberFamily (hk : k ≤ n) : IsFieldMemberFamily C.deformed := by
  have hmem : ∀ p : totalSet (fun q ↦ C.smoothedTuple.member q), ∃ β,
      p.1 ∈ smoothedPart C.N C.Z (C.U β) := fun p ↦
    mem_iUnion.1 (ParamFamily.mem_union_member.1 p.2)
  have hZ : ∀ p : totalSet (fun q ↦ C.smoothedTuple.member q), chartCoord C.N p.1 ∈ C.Z := fun p ↦
    let ⟨_, h⟩ := hmem p
    h.2.1
  have hco : Continuous fun p : totalSet (fun q ↦ C.smoothedTuple.member q) ↦
      chartCoord C.N p.1 := continuous_chartCoord.comp continuous_subtype_val
  have hlab : Continuous fun p : totalSet (fun q ↦ C.smoothedTuple.member q) ↦
      C.lab ((chartCoord C.N p.1).1, (chartCoord C.N p.1).2.1) :=
    C.continuousOn_lab.comp_continuous hco hZ
  have hplace : ∀ j c : ℕ, Continuous fun w : Coords n C.N ↦
      projLinear n C.N (placeCoord n j (fold c (coordPart n (inclLinear n C.N w).1)), w.2) := by
    intro j c
    refine (projLinear n C.N).continuous.comp ((continuous_pi fun r ↦ ?_).prodMk continuous_snd)
    have hcoord : ∀ p, Continuous fun w : Coords n C.N ↦ (inclLinear n C.N w).1 p := fun p ↦
      (continuous_apply p).comp (inclLinear n C.N).continuous.fst
    by_cases hr : r < n + 2
    · simp only [placeCoord, if_pos hr]; exact continuous_const
    · simp only [placeCoord, if_neg hr, fold, coordPart]
      by_cases hc : r - (n + 2) < c
      · simp only [if_pos hc]; exact (hcoord _).abs
      · simp only [if_neg hc]; exact hcoord _
  have hstd : Continuous fun z : WithDiscreteTopology (Σ j, X.Label j) × Coords n C.N ↦
      projLinear n C.N (placeCoord n (z.1.ofTopology.1 : ℕ)
        (fold (k - (z.1.ofTopology.1 : ℕ)) (coordPart n (inclLinear n C.N z.2).1)), z.2.2) :=
    continuous_prod_of_discrete_left.2 fun L ↦
      hplace (L.ofTopology.1 : ℕ) (k - (L.ofTopology.1 : ℕ))
  have hPv : Continuous fun p : totalSet (fun q ↦ C.smoothedTuple.member q) ↦
      C.P (standardPoint C.N (C.lab ((chartCoord C.N p.1).1, (chartCoord C.N p.1).2.1))
        (chartCoord C.N p.1).1, (chartCoord C.N p.1).2) :=
    C.smoothing.continuousOn_proj.comp_continuous
      ((hstd.comp (hlab.fst.prodMk hco.fst)).prodMk hco.snd) fun p ↦
        let ⟨_, hβ⟩ := hmem p
        (C.standardPoint_mem hk hβ.2.1 hβ.2.2).2.1
  have hlift : Continuous fun e : Ambient n ↦ liftCoords C.N e :=
    (projLinear n C.N).continuous.comp ((continuous_pi fun r ↦ by
      by_cases hr : r < n + 2
      · simp only [if_pos hr]; exact continuous_const
      · simp only [if_neg hr]; fun_prop).prodMk continuous_snd)
  have hdrop : Continuous fun u : Coords n C.N ↦ dropCoords C.N u :=
    (continuous_pi fun r ↦ (continuous_apply (n + 2 + r)).comp
      (inclLinear n C.N).continuous.fst).prodMk continuous_snd
  refine ⟨⟨C.smoothedTuple, rfl⟩, fun q e he ↦ if_neg he, fun p ↦ C.carriedValue p.1, ?_,
    fun p ↦ ⟨if_pos p.2, trivial⟩⟩
  exact hlab.fst.prodMk (continuous_pi fun d ↦
    hdrop.comp (hPv.clm_apply (hlift.comp ((continuous_apply d).comp hlab.snd))))

omit hv in
/-- The points in the orthant over the standard stand-in give the strata. -/
theorem mem_memberStrata_iff (hk : k ≤ n) {q : ExtSimplex l × I} {β : Fin m}
    {z : Ambient n × ConfigValue X} :
    z ∈ memberStrata (C.deformed q) β ↔
      ∃ w : Coords n C.N, (w, (ExtSimplex.chart l q.1, q.2)) ∈ C.Z ∧
      (w, ExtSimplex.chart l q.1) ∈ C.U β ∧ IsStandard C.N (C.lab (w, ExtSimplex.chart l q.1)) w ∧
      z = ((coordPart n (inclLinear n C.N w).1, w.2),
        smoothedValue C.N C.P C.lab (w, (ExtSimplex.chart l q.1, q.2))) := by
  constructor
  · rintro ⟨e, he, u, hu, rfl⟩
    obtain rfl := C.eq_carriedValue hu
    obtain ⟨h0, hz, hU⟩ := C.mem_part_iff.1 he
    obtain ⟨hstd, hstdZ, hstdU, hlab, hisstd⟩ := C.standardPoint_mem hk hz hU
    refine ⟨_, hstdZ, hstdU, hlab.symm ▸ hisstd, Prod.ext ?_ ?_⟩
    · refine Prod.ext ?_ rfl
      rw [hstd, coordPart_placeCoord, show inclLinear n C.N (chartCoord C.N (e, q)).1 = e from
        inclLinear_projLinear h0]
      rfl
    · show smoothedValue C.N C.P C.lab (chartCoord C.N (e, q)) = _
      simp only [smoothedValue]
      erw [hlab, standardPoint_eq_self hisstd]
      rfl
  · rintro ⟨w, hw, hU, hstd, rfl⟩
    have hval : C.carriedValue (inclLinear n C.N w, q) =
        smoothedValue C.N C.P C.lab (w, (ExtSimplex.chart l q.1, q.2)) := by
      rw [carriedValue, chartCoord]
      simp only [projLinear_inclLinear]
    refine ⟨_, C.inclLinear_mem_part hw hU, C.carriedValue (inclLinear n C.N w, q),
      if_pos (mem_iUnion.2 ⟨β, C.inclLinear_mem_part hw hU⟩), ?_⟩
    rw [hval]
    refine Prod.ext (Prod.ext (funext fun r ↦ ?_) rfl) rfl
    show _ = fold (k - codim (C.lab (w, ExtSimplex.chart l q.1))) _ r
    unfold fold
    split
    · exact (abs_of_nonneg (hstd.2 r ‹_›)).symm
    · rfl

include hv in
/-- The deformed members are members of configurations. -/
theorem isConfigMember (hk : k ≤ n) (q : ExtSimplex l × I) : IsConfigMember (C.deformed q) := by
  refine ⟨fun β e he u hu ↦ ?_, fun β e he u hu y hy hfold ↦ ?_, fun β e he u hu ↦ ?_,
    fun β e he u hu hpos ↦ ?_⟩
  all_goals
    obtain rfl := C.eq_carriedValue hu
    obtain ⟨h0, hz, hU⟩ := C.mem_part_iff.1 he
    have he' : inclLinear n C.N (chartCoord C.N (e, q)).1 = e := inclLinear_projLinear h0
  · have h := C.standIn _ hz
    rw [he'] at h
    exact h
  · obtain ⟨w, hw, hwZ, hwU, hlab⟩ := C.invariant β _ hz hU y hy
      (by rw [he']; exact hfold)
    have hy' : (y, e.2) = inclLinear n C.N w := hw.symm
    have hmem : (y, e.2) ∈ (C.deformed q).base.part β := hy' ▸ C.inclLinear_mem_part hwZ hwU
    refine ⟨hmem, (if_pos (mem_iUnion.2 ⟨β, hmem⟩)).trans (congrArg some ?_)⟩
    show smoothedValue C.N C.P C.lab (projLinear n C.N (y, e.2), (ExtSimplex.chart l q.1, q.2)) = _
    rw [hy', projLinear_inclLinear]
    have hstd : standardPoint C.N (C.lab ((chartCoord C.N (e, q)).1, ExtSimplex.chart l q.1)) w =
        standardPoint C.N (C.lab ((chartCoord C.N (e, q)).1, ExtSimplex.chart l q.1))
          (chartCoord C.N (e, q)).1 := by
      have ht : w.2 = (chartCoord C.N (e, q)).1.2 :=
        show (inclLinear n C.N w).2 = _ by rw [hw]
      simp only [standardPoint, hw, he', ht]
      rw [show foldedCoord y (C.lab ((chartCoord C.N (e, q)).1, ExtSimplex.chart l q.1)) =
        foldedCoord e.1 (C.lab ((chartCoord C.N (e, q)).1, ExtSimplex.chart l q.1)) from hfold]
    have hlab' : C.lab (w, ExtSimplex.chart l q.1) = C.lab ((chartCoord C.N (e, q)).1,
        ExtSimplex.chart l q.1) := hlab
    simp only [carriedValue, smoothedValue, hlab', hstd]
    rfl
  · exact fun r hr ↦ he' ▸ C.support _ hz r hr
  · obtain ⟨hstd, hstdZ, hstdU, hlab, hisstd⟩ := C.standardPoint_mem hk hz hU
    refine ⟨?_, fun d ↦ ⟨C.liftVector_mem_span hk he hpos d, fun hd ↦ ?_⟩⟩
    · have hli := C.linearIndependent _ hstdZ (hlab.symm ▸ hisstd)
      simp only [smoothedValue] at hli
      erw [hlab, standardPoint_eq_self hisstd] at hli
      exact hli
    · obtain ⟨e₀, hv₀⟩ := C.exists_value _ hz
      set u := C.lab ((chartCoord C.N (e, q)).1, (chartCoord C.N (e, q)).2.1)
      have hzero : u.2 d = 0 := by
        obtain ⟨β₀, hβ₀⟩ : ∃ β₀,
            e₀ ∈ (v ((ExtSimplex.chart l).symm (ExtSimplex.chart l q.1))).base.part β₀ := by
          by_contra hne
          exact Option.some_ne_none u (hv₀.symm.trans
            (hv.fieldFamily.value_eq_none _ _ fun h ↦ hne (mem_iUnion.1 h)))
        have hc : codim u ≤ n := (Nat.lt_succ_iff.1 u.1.ofTopology.1.isLt).trans hk
        obtain ⟨h₁, h₂⟩ := (hv.member _).invariant β₀ e₀ hβ₀ u hv₀
          (placeCoord n (codim u) (foldedCoord e₀.1 u)) (isStandIn_placeCoord hc _)
          (show fold _ (coordPart n (placeCoord n (codim u) _)) = _ by
            rw [coordPart_placeCoord]; exact fold_fold_self _ _)
        exact (((hv.member _).frame β₀ _ h₁ u h₂ fun r hr ↦ by
          rw [coordPart_placeCoord]
          show 0 ≤ fold _ _ r
          rw [fold, if_pos hr]
          exact abs_nonneg _).2 d).2 hd
      show dropCoords C.N (C.P _ (liftCoords C.N (u.2 d))) = 0
      rw [hzero, show liftCoords C.N (0 : Ambient n) = 0 from
        (congrArg (projLinear n C.N) (map_zero (liftLinear n))).trans (map_zero _), map_zero]
      simp [dropCoords, coordPart, funext_iff]

omit hv in
/-- The deformed members have exact collars. -/
theorem hasCollars (hk : k ≤ n) : HasCollars C.deformed := by
  intro β i q hq
  obtain ⟨c, hc, hev⟩ := C.band β i (q.1, ExtSimplex.chart l q.2.1) fun d ↦ by
    rw [Homeomorph.symm_apply_apply]
    exact hq d
  refine ⟨c, hc, ?_⟩
  have hmap : Continuous fun q' : (Fin n → ℝ) × (ExtSimplex l × I) ↦
      (q'.1, ExtSimplex.chart l q'.2.1) := by
    fun_prop
  filter_upwards [(hmap.tendsto q).eventually hev] with q' hq' z ht hzi hzc
  obtain ⟨hsplit, hglue⟩ := hq' q'.2.2
  rw [C.mem_memberStrata_iff hk]
  constructor
  · rintro ⟨w, hw, hU, hstd, rfl⟩
    obtain ⟨w', hw', hU', ht', hstd', x, hx, j, zE, hzE, a, ha, hcoord, hlabel, hvec⟩ :=
      hsplit w hw hU ht hzi hstd hzc
    exact ⟨_, (C.mem_memberStrata_iff hk).2 ⟨w', hw', hU', hstd', rfl⟩, x, hx, j, zE, hzE, a,
      ha, Prod.ext hcoord (ht.trans ht'.symm), hlabel, hvec⟩
  · rintro ⟨zS, hS, x, hx, j, zE, hzE, a, ha, hcoord, hlabel, hvec⟩
    obtain ⟨w', hw', hU', hstd', rfl⟩ := (C.mem_memberStrata_iff hk).1 hS
    have ht' : w'.2 = q'.1 := (congrArg Prod.snd hcoord).symm.trans ht
    obtain ⟨w, hw, hU, hwt, hstd, hco, hlab', huniq⟩ := hglue w' hw' hU' ht' hstd' x hx j zE hzE a
      ha ((congrFun (congrArg Prod.fst hcoord) _).symm.trans_lt hzc)
    refine ⟨w, hw, hU, hstd, Prod.ext (Prod.ext ((congrArg Prod.fst hcoord).trans hco.symm)
      (ht.trans hwt.symm)) (Prod.ext ?_ (huniq z.2.2 hvec).symm)⟩
    exact WithTopology.ofTopology_injective _ (hlabel.trans hlab'.symm)

include hv in
/-- Where nothing moves the deformed member is the member. -/
theorem deformed_eq (hk : k ≤ n) {s : ExtSimplex l} {t : I} (hst : t = 0 ∨ ∃ j ∈ F, s.1 j = 0) :
    C.deformed (s, t) = v s := by
  have hkey : ∀ w : Coords n C.N,
      ((w, (ExtSimplex.chart l s, t)) ∈ C.Z ↔
        paramIncl C.N (w, (ExtSimplex.chart l).symm (ExtSimplex.chart l s)) ∈ C.G.total) ∧
        (paramIncl C.N (w, (ExtSimplex.chart l).symm (ExtSimplex.chart l s)) ∈ C.G.total →
          C.P (w, (ExtSimplex.chart l s, t)) = C.P (w, (ExtSimplex.chart l s, (0 : I)))) :=
    fun w ↦ by
    rcases hst with rfl | ⟨j, hj, hjs⟩
    · exact ⟨C.smoothing.mem_zero_iff _ _, fun _ ↦ rfl⟩
    · have hH : ExtSimplex.chart l s ∈ faceUnion F :=
        ⟨j, hj, by rw [Homeomorph.symm_apply_apply]; exact hjs⟩
      exact ⟨C.smoothing.mem_iff_of_mem _ hH _ _, C.smoothing.proj_eq_of_mem _ hH _ _⟩
  have hbase : C.smoothedTuple.member (s, t) = C.G.member s :=
    FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun e ↦ mem_smoothedPart_iff_of_fixed
      C.isParamFamilyIn C.disjoint_U C.part_subset (fun e' ↦ (hkey e').1) β e)
  have hb : C.smoothedTuple.member (s, t) = (v s).base := hbase.trans (congrFun C.member_eq s)
  refine FieldMember.ext hb (funext fun e ↦ ?_)
  by_cases he : e ∈ (C.smoothedTuple.member (s, t)).union
  · refine (if_pos he).trans ?_
    obtain ⟨β, hβ⟩ := mem_iUnion.1 he
    have hβ' : (e, (s, t)) ∈ smoothedPart C.N C.Z (C.U β) := hβ
    obtain ⟨h0, hz, hU⟩ := hβ'
    have he' : inclLinear n C.N (chartCoord C.N (e, (s, t))).1 = e := inclLinear_projLinear h0
    obtain ⟨hstd, hstdZ, hstdU, hlab, hisstd⟩ := C.standardPoint_mem hk hz hU
    set u := C.lab ((chartCoord C.N (e, (s, t))).1, (chartCoord C.N (e, (s, t))).2.1) with hu
    set w₀ := standardPoint C.N u (chartCoord C.N (e, (s, t))).1
    have hval : ∀ w : Coords n C.N, (w, (ExtSimplex.chart l s, t)) ∈ C.Z →
        (v s).value (inclLinear n C.N w) = some (C.lab (w, ExtSimplex.chart l s)) := fun w hw ↦ by
      have h := C.lab_eq (w, ExtSimplex.chart l s) ((hkey w).1.1 hw)
      rwa [Homeomorph.symm_apply_apply] at h
    have hve : (v s).value e = some u := by
      rw [← he']
      exact hval _ hz
    rw [hve]
    refine congrArg some (Prod.ext rfl (funext fun d ↦ ?_))
    show dropCoords C.N (C.P (w₀, (ExtSimplex.chart l s, t)) (liftCoords C.N (u.2 d))) = u.2 d
    have hS₀ : paramIncl C.N (w₀, (ExtSimplex.chart l).symm (ExtSimplex.chart l s)) ∈ C.G.total :=
      (hkey w₀).1.1 hstdZ
    have hz₀ : (w₀, (ExtSimplex.chart l s, (0 : I))) ∈ C.Z := (C.smoothing.mem_zero_iff _ _).2 hS₀
    have hw₀ : inclLinear n C.N w₀ ∈ (v s).base.part β := by
      have := C.inclLinear_mem_part (q := (s, t)) hstdZ hstdU
      rwa [show (C.deformed (s, t)).base = (v s).base from hb] at this
    have hu₀ : (v s).value (inclLinear n C.N w₀) = some u :=
      (hval w₀ hstdZ).trans (congrArg some hlab)
    have htan := (((hv.member s).frame β _ hw₀ u hu₀ hisstd.2).2 d).1
    rw [← congrFun C.member_eq s, ← C.G.paramTangent_total_eq_span (inclLinear n C.N w₀, s)] at htan
    have hsym : (ExtSimplex.chart l).symm (ExtSimplex.chart l s) = s :=
      Homeomorph.symm_apply_apply _ s
    obtain ⟨hS, -, -, hfacts⟩ := chartTotal_facts (G := C.G) C.isParamFamilyIn
    have htan' := hfacts (w₀, ExtSimplex.chart l s) hS₀
    rw [paramIncl_eq] at htan'
    simp only [hsym] at htan'
    rw [htan'] at htan
    obtain ⟨x, hx, hxu⟩ := htan
    have hxu' : inclLinear n C.N x = liftVector (u.2 d) := hxu
    rw [show C.P (w₀, (ExtSimplex.chart l s, t)) = _ from (hkey w₀).2 hS₀,
      show liftCoords C.N (u.2 d) = x by rw [liftCoords, ← hxu', projLinear_inclLinear]]
    have hxP : C.P (w₀, (ExtSimplex.chart l s, (0 : I))) x = x := by
      have hr := C.smoothing.range_eq _ hz₀
      simp only [C.smoothing.mem_zero_iff] at hr
      obtain ⟨y, rfl⟩ : x ∈
          LinearMap.range (C.P (w₀, (ExtSimplex.chart l s, (0 : I)))).toLinearMap := hr ▸ hx
      exact DFunLike.congr_fun (C.smoothing.isIdempotentElem _ hz₀).eq y
    rw [hxP, dropCoords, hxu']
    refine Prod.ext (funext fun r ↦ by simp [coordPart, liftVector]) ?_
    have h2 := congrArg Prod.snd hxu'
    exact h2
  · exact (if_neg he).trans (hv.fieldFamily.value_eq_none s e (hb ▸ he)).symm

include C hv in
/-- **A smoothing which keeps the conditions of configurations gives the deformation.** -/
theorem exists_family (hk : k ≤ n) (hr : IsRoomyFamily fun s ↦ (v s).base)
    (hI : ∀ i j, ExtSimplex.IsSmooth (fun s ↦ (v s).base.lo i j) ∧
      ExtSimplex.IsSmooth fun s ↦ (v s).base.hi i j) :
    ∃ W : ExtSimplex l × I → ConfigMember X m K, IsConfigFamily W ∧ (∀ s, W (s, 0) = v s) ∧
      (∃ p : StablePBordTuple n n m K l, p.toFamily.member = fun s ↦ (W (s, 1)).base) ∧
      IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧
      (∀ S : Set (Σ j, X.Label j), ∀ s t, (∀ s', HasLabelsIn S (v s')) →
        HasLabelsIn S (W (s, t))) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  have hI' : ∀ i j, ExtSimplex.IsSmooth (C.G.grid.lo i j) ∧
      ExtSimplex.IsSmooth (C.G.grid.hi i j) := fun i j ↦ by
    have h : ∀ s, (C.G.member s).lo i j = (v s).base.lo i j ∧
        (C.G.member s).hi i j = (v s).base.hi i j := fun s ↦ by
      rw [congrFun C.member_eq s]; exact ⟨rfl, rfl⟩
    rw [show (C.G.grid.lo i j : ExtSimplex l → ℝ) = fun s ↦ (v s).base.lo i j from
        funext fun s ↦ (h s).1,
      show (C.G.grid.hi i j : ExtSimplex l → ℝ) = fun s ↦ (v s).base.hi i j from
        funext fun s ↦ (h s).2]
    exact hI i j
  refine ⟨C.deformed, ⟨C.isFieldMemberFamily hk, C.isConfigMember hv hk, C.hasCollars hk⟩,
    fun s ↦ C.deformed_eq hv hk (Or.inl rfl), ?_, ⟨fun s i ↦ ?_, fun s₀ ↦
      ⟨C.δ (ExtSimplex.chart l s₀) / 2,
      half_pos (C.δ_pos _), ?_⟩⟩, fun S s t hS e u hu ↦ ?_,
    fun j hj s t hs ↦ C.deformed_eq hv hk (Or.inr ⟨j, hj, hs⟩)⟩
  · obtain ⟨p, hp⟩ : (C.smoothedTuple.pull (⟨fun s ↦ (s, 1), by fun_prop⟩ :
        C(ExtSimplex l, ExtSimplex l × I))).IsSmooth := by
      refine ParamFamily.isSmooth_of_isSmoothFamilyOn (N := C.N) _ (fun i j ↦ (hI' i j).1)
        (fun i j ↦ (hI' i j).2) (fun β p hp ↦ hp.1) ?_
      convert C.smoothing.isSmoothFamilyOn_one using 1
      ext x
      simp only [mem_ofPred_eq, ParamFamily.total, mem_iUnion]
      show (∃ β, paramIncl C.N (x.1, ((ExtSimplex.chart l).symm x.2, (1 : I))) ∈
        smoothedPart C.N C.Z (C.U β)) ↔ _
      simp only [paramIncl_mem_smoothedPart_iff, Homeomorph.apply_symm_apply]
      refine ⟨fun ⟨β, h⟩ ↦ h.1, fun h ↦ ?_⟩
      obtain ⟨β, hβ⟩ := C.exists_U _ h
      exact ⟨β, h, hβ⟩
    exact ⟨p, funext fun s ↦ congrArg (fun G' ↦ ParamFamily.member G' s) hp⟩
  · have h := hr.1 s i
    simp only [← congrFun C.member_eq s] at h
    exact h
  · have hev : ∀ᶠ s in 𝓝 s₀, C.δ (ExtSimplex.chart l s₀) / 2 < C.δ (ExtSimplex.chart l s) :=
      (C.δ.continuous.comp (ExtSimplex.chart l).continuous).continuousAt.eventually_const_lt
        (half_lt_self (C.δ_pos _))
    filter_upwards [hev] with s hs
    have hcuts : (C.smoothedTuple.member (s, 1)).Cuts (C.δ (ExtSimplex.chart l s)) := by
      intro β e he i j hj
      show SurjectsOntoTimesFrom (paramTangent (smoothedPart C.N C.Z (C.U β)) (e, (s, 1))) i
      rw [paramTangent_smoothedPart C.smoothing (C.isOpen_U β) he]
      refine surjectsOntoTimesFrom_map_range_iff.2 (C.surjective_cut _ he.2.1 i j ?_)
      show e.2 i ∈ Icc (C.G.grid.lo i j ((ExtSimplex.chart l).symm (ExtSimplex.chart l s)) -
          C.δ (ExtSimplex.chart l s))
        (C.G.grid.hi i j ((ExtSimplex.chart l).symm (ExtSimplex.chart l s)) +
          C.δ (ExtSimplex.chart l s))
      rw [Homeomorph.symm_apply_apply]
      exact hj
    exact hcuts.mono hs.le
  · obtain rfl := C.eq_carriedValue hu
    by_cases he : e ∈ (C.smoothedTuple.member (s, t)).union
    · obtain ⟨β, hβ⟩ := mem_iUnion.1 he
      have hβ' : (e, (s, t)) ∈ smoothedPart C.N C.Z (C.U β) := hβ
      obtain ⟨e', he'⟩ := C.exists_value _ hβ'.2.1
      exact (hS _ e' _ he' :)
    · exact absurd (hu.symm.trans (if_neg he)) (Option.some_ne_none _)

end SmoothedConfig

end CobordismSingularities.Excision
