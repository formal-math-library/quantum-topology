import Canon.CobordismSingularities.Proofs.Excision.Comparison.MemberInputs
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.Configurations
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigModels

/-!
# The doubled strata of a family of structured configurations in coordinates

The members of a family of structured configurations over the extended simplex, in `ℝ^(n+2+M)`
and the chart, have doubled strata in `ℝ^M`: fibrewise submanifolds of dimension `n - j`, compact
over the compact subsets of the box, in the coordinates of their codimension and symmetric in the
radial coordinates.  Where a radial coordinate is less than the width of an exact collar, the
point projects to the deeper stratum, submersively, and moving this coordinate below the width
stays in the stratum.

## Main definitions

* `CobordismSingularities.Structured.Excision.doubleSet v j`: the doubles of the members.

## Main results

* `IsConfigFamily.isFibrewiseSubmanifold_doubleSet`, `isCompact_doubleSet`,
  `IsConfigFamily.isSmoothFamilyOn_doubleSet`.
* `IsConfigFamily.exists_member_config`: one member is a configuration over the point.
* `IsConfig.update_mem_configStratum`: moving a radial coordinate in a collar.
-/

open CategoryTheory Simplicial Set Filter Canon Canon.Bordism HigherBord
open CobordismLow
open CobordismLow.Generic (IsChartBound)
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (chartBase chartIncl chartDrop chartSphere configStratum
  chartBox foldSigns isRadialSigns_foldSigns foldSigns_mul_nonneg signFlip_signFlip
  timeBox IsTurnable)
open CobordismSingularities.Generic (InLevel signFlip IsRadialSigns levelProj tangentSpan)
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

/-- The point of the simplex of dimension zero. -/
private abbrev simplexPoint : Canon.TopologicalSimplex (SimplexCategory.len ⦋0⦌) :=
  stdSimplex.vertex 0

variable {n k m l M : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ}

/-- The doubles of the strata of codimension `j` of the members, in coordinates. -/
def doubleSet (v : ExtSimplex l → ConfigMember X m K) (j : ℕ) :
    Set (((Fin M → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ)) :=
  {q | inclLinear n (n + 2 + M) (chartBase n j M + chartIncl n M q.1) ∈
    (v ((ExtSimplex.chart l).symm q.2)).base.union}

variable {v : ExtSimplex l → ConfigMember X m K} {G : ParamFamily n n m K (ExtSimplex l)}

/-- **One member.** The member at a parameter is a configuration over the point. -/
theorem IsConfigFamily.exists_member_config (hv : IsConfigFamily v) (s : ExtSimplex l) :
    ∃ σ : StructuredFamily (fieldStructure (configType X)) m K ⦋0⦌,
      IsConfig σ ∧ ∀ t, fieldMembers σ t = v s :=
  let ⟨σ, hσ, h⟩ := exists_config_fieldMembers_eq
    (hv.comp (ContinuousMap.const (Canon.TopologicalSimplex ⦋0⦌.len) s))
  ⟨σ, hσ, fun t ↦ congrFun h t⟩

variable {σ : StructuredFamily (fieldStructure (configType X)) m K ⦋0⦌}
  {t₀ : Canon.TopologicalSimplex ⦋0⦌.len} {s : Fin l → ℝ}

/-- The strata of the configuration of a member are the doubles over the times. -/
theorem mem_configStratum_iff_doubleSet
    (hσ : fieldMembers σ t₀ = v ((ExtSimplex.chart l).symm s)) {W : Set (Fin n → ℝ)} {j : ℕ}
    {z : (Fin M → ℝ) × (Fin n → ℝ)} :
    z ∈ configStratum (tagValues σ) W t₀ j ↔ z.2 ∈ W ∧ (z, s) ∈ doubleSet v j := by
  refine and_congr Iff.rfl ?_
  show _ ↔ _ ∈ (v ((ExtSimplex.chart l).symm s)).base.union
  rw [← hσ, union_fieldMembers, inclPoint_eq]
  rfl

variable (hG : G.member = fun s ↦ (v s).base)
  (hN : ∀ β, IsParamFamilyIn n (n + 2 + M) G.grid (G.part β))

include hG in
/-- A point of a double is one of the tuple. -/
theorem mem_doubleSet_iff {j : ℕ} {q : ((Fin M → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ)} :
    q ∈ doubleSet v j ↔ paramIncl (n + 2 + M)
      (chartBase n j M + chartIncl n M q.1, (ExtSimplex.chart l).symm q.2) ∈ G.total := by
  show _ ∈ (v _).base.union ↔ _
  rw [← show G.member ((ExtSimplex.chart l).symm q.2) = _ from congrFun hG _, paramIncl_eq]
  exact ParamFamily.mem_union_member

include hG hN in
/-- The doubles lie over the box. -/
theorem coordBase_mem_chartBox {j : ℕ} {q : ((Fin M → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ)}
    (hq : q ∈ doubleSet v j) : (q.1.2, q.2) ∈ chartBox G.grid := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 ((mem_doubleSet_iff hG).1 hq)
  simpa [paramTime, paramIncl, chartBox, chartBase, chartIncl] using (hN β).mem_box _ hβ

include hG hN in
/-- The coordinates suffice for the configuration of a member. -/
theorem isChartBound_member (hσ : fieldMembers σ t₀ = v ((ExtSimplex.chart l).symm s))
    (hσ' : ∀ t, fieldMembers σ t = fieldMembers σ t₀) :
    IsChartBound σ.family (n + 2 + M) := by
  let g : C(Canon.TopologicalSimplex ⦋0⦌.len, ExtSimplex l) :=
    ContinuousMap.const _ ((ExtSimplex.chart l).symm s)
  have hpart : ∀ β (p : Point n ⦋0⦌.len), p ∈ σ.family.part β ↔ (p.1, g p.2) ∈ G.part β := by
    intro β p
    show p.1 ∈ (fieldMembers σ p.2).base.part β ↔ p.1 ∈ (G.member (g p.2)).part β
    rw [hσ' p.2, hσ, show G.member (g p.2) = _ from congrFun hG _]
    rfl
  refine ⟨fun p hp r hr ↦ ?_, fun β ↦ ?_, ?_⟩
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact (hN β).eq_zero _ ((hpart β p).1 hβ) r hr
  · convert (hN β).isFibrewiseSubmanifold.preimage g.continuous using 1
    ext q
    exact (hpart β _).trans Iff.rfl
  · convert (G.isFibrewiseSubmanifold_total hN).preimage g.continuous using 1
    ext q
    simp only [BordismFamily.total, ParamFamily.total, mem_preimage, mem_iUnion]
    exact exists_congr fun β ↦ (hpart β _).trans Iff.rfl

variable (hv : IsConfigFamily v)

include hv hG in
/-- In coordinates the member at a parameter is turnable. -/
theorem IsConfigFamily.exists_isTurnable_member (r : Fin l → ℝ) (j : ℕ) :
    ∃ (S₀ : Set (Point n ⦋0⦌.len)) (t : _), IsTurnable S₀ j ∧
      ∀ y : (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ),
        paramIncl (n + 2 + M) (y, (ExtSimplex.chart l).symm r) ∈ G.total ↔
          inclPoint (n + 2 + M) (y, t) ∈ S₀ := by
  obtain ⟨σ, hσ, hσv⟩ := hv.exists_member_config ((ExtSimplex.chart l).symm r)
  refine ⟨σ.family.total, simplexPoint, ⟨fun p hp ↦ ?_, fun p hp y hy hc ↦ ?_⟩, fun y ↦ ?_⟩
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact ((hσ β).isTurnable j).standIn p hβ
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact σ.family.mem_total_of_mem_part (((hσ β).isTurnable j).turn p hβ y hy hc)
  · rw [paramIncl_eq, ← ParamFamily.mem_union_member,
      show G.member _ = _ from congrFun hG _, ← hσv simplexPoint, union_fieldMembers, inclPoint_eq]
    rfl

include hv hG hN in
/-- **Doubles are fibrewise submanifolds** of dimension `n - j`. -/
theorem IsConfigFamily.isFibrewiseSubmanifold_doubleSet {j : ℕ} (hj : j ≤ n) :
    IsFibrewiseSubmanifold (n - j) (doubleSet (M := M) v j) := by
  set S : Set (((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ)) :=
    (fun x ↦ paramIncl (n + 2 + M) (x.1, (ExtSimplex.chart l).symm x.2)) ⁻¹' G.total
  have hS : IsFibrewiseSubmanifold n S :=
    (G.isFibrewiseSubmanifold_total hN).preimage (ExtSimplex.chart l).symm.continuous
  let U : Set (((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ)) :=
    {q | |q.1.1 ⟨0, by omega⟩ - (j : ℝ)| < 1 / 2} ∩ {q | 0 < q.1.1 ⟨1, by omega⟩}
  have hU : IsOpen U :=
    (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))
  have hset : doubleSet (M := M) v j = {q | (chartBase n j M + chartIncl n M q.1, q.2) ∈ S} :=
    Set.ext fun _ ↦ mem_doubleSet_iff hG
  rw [hset]
  refine (CobordismSingularities.Excision.isFibrewiseSubmanifold_affineSlice hS (chartBase n j M)
    (chartIncl n M) (chartDrop n M) CobordismSingularities.Excision.chartDrop_chartIncl
    (chartSphere n j M hj) (CobordismSingularities.Excision.chartSphere_chartBase hj)
    (CobordismSingularities.Excision.chartSphere_chartIncl hj) hU (fun q hq hqU hτ ↦ ?_)
    (fun e r _ ↦ ⟨by simp [chartBase, chartIncl], by simp [chartBase, chartIncl]⟩)
    (fun e r her w ↦ ?_) (by simp; omega)).1
  · obtain ⟨S₀, t, hturn, hiff⟩ := hv.exists_isTurnable_member (M := M) hG q.2 j
    exact hturn.chartBase_add_chartIncl hj ((hiff q.1).1 hq) hqU.1 hqU.2 hτ
  · obtain ⟨S₀, t, hturn, hiff⟩ := hv.exists_isTurnable_member (M := M) hG r j
    have he : inclPoint M (e, t) ∈ CobordismSingularities.Excision.placePoint j ⁻¹' S₀ := by
      rw [mem_preimage, ← CobordismSingularities.Excision.inclPoint_chartBase_add (q := (e, t))]
      exact (hiff _).1 her
    obtain ⟨u, hu, huw, -⟩ := hturn.chartSphere_surjective hj he w
    refine ⟨u, ?_, huw⟩
    rwa [show {x | (x, r) ∈ S} = {x | (x, t) ∈ inclPoint (n + 2 + M) ⁻¹' S₀} from
      Set.ext hiff]

include hv hG hN in
/-- Doubles are smooth families along the maps of parameters along which the tuple is one. -/
theorem IsConfigFamily.isSmoothFamilyOn_doubleSet {j : ℕ} (hj : j ≤ n) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ψ : V → Fin l → ℝ} (hψ : Continuous ψ)
    (hS : IsSmoothFamilyOn n ((fun x : ((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) × V ↦
      paramIncl (n + 2 + M) (x.1, (ExtSimplex.chart l).symm (ψ x.2))) ⁻¹' G.total) univ) :
    IsSmoothFamilyOn (n - j)
      ((fun x : ((Fin M → ℝ) × (Fin n → ℝ)) × V ↦ (x.1, ψ x.2)) ⁻¹' doubleSet v j) univ := by
  refine isSmoothFamilyOn_of_equations
    ((hv.isFibrewiseSubmanifold_doubleSet hG hN hj).preimage hψ) fun p hp ↦ ?_
  have hp' := (mem_doubleSet_iff hG).1 hp
  obtain ⟨c, f, W, hW, hpW, hc, hf, hsurj, hfW⟩ :=
    hS (chartBase n j M + chartIncl n M p.1, p.2) hp' trivial
  set y := chartBase n j M + chartIncl n M p.1
  set A := fibreDeriv f (y, p.2)
  have hfs := isSmoothAlongFibres_of_contDiffOn hW hf
  let ι' : ((Fin M → ℝ) × (Fin n → ℝ)) × V → ((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) × V :=
    fun x ↦ (chartBase n j M + chartIncl n M x.1, x.2)
  have hι : ContDiff ℝ ∞ ι' :=
    (contDiff_const.add ((chartIncl n M).contDiff.comp contDiff_fst)).prodMk contDiff_snd
  have hd : fibreDeriv (f ∘ ι') p = A.comp (chartIncl n M) :=
    (HasFDerivAt.comp (g := fun e ↦ f (e, p.2)) p.1 (hfs.hasFDerivAt hpW)
      ((chartIncl n M).hasFDerivAt.const_add (chartBase n j M))).fderiv
  refine ⟨_, inferInstance, inferInstance, inferInstance, f ∘ ι', ι' ⁻¹' W,
    hW.preimage hι.continuous, hpW, hf.comp hι.contDiffOn fun _ hx ↦ hx,
    fun q hq hqS ↦ (hfW _ hq).1 ((mem_doubleSet_iff hG).1 hqS), ?_⟩
  rw [hd]
  -- the kernel of the equation is the tangent space, which the sphere coordinates map onto
  have hkerA : Module.finrank ℝ (LinearMap.ker A.toLinearMap) = n := by
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (hsurj _ hpW), finrank_top, Module.finrank_fin_fun] at h
    omega
  have hfib : IsFibrewiseSubmanifold n ((fun x : ((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) × V ↦
      paramIncl (n + 2 + M) (x.1, (ExtSimplex.chart l).symm (ψ x.2))) ⁻¹' G.total) :=
    (G.isFibrewiseSubmanifold_total hN).preimage
      ((ExtSimplex.chart l).symm.continuous.comp hψ)
  have hT := span_tangentConeAt_eq_ker hfib (q := (y, p.2)) hp' (hfs.hasFDerivAt hpW)
    (eventually_of_mem (hW.mem_nhds hpW) fun q hq ↦ (hfW q hq).1) hkerA.le
  let τ := ((chartSphere n j M hj).toLinearMap).comp (LinearMap.ker A.toLinearMap).subtype
  have hτ : Function.Surjective τ := fun w ↦ by
    obtain ⟨S₀, t, hturn, hiff⟩ := hv.exists_isTurnable_member (M := M) hG (ψ p.2) j
    have he : inclPoint M (p.1, t) ∈ CobordismSingularities.Excision.placePoint j ⁻¹' S₀ := by
      rw [mem_preimage, ← CobordismSingularities.Excision.inclPoint_chartBase_add (q := (p.1, t))]
      exact (hiff _).1 hp'
    obtain ⟨u, hu, huw, -⟩ := hturn.chartSphere_surjective hj he w
    refine ⟨⟨u, hT ▸ ?_⟩, huw⟩
    rwa [show {x | (x, p.2) ∈ (fun x : ((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) × V ↦
        paramIncl (n + 2 + M) (x.1, (ExtSimplex.chart l).symm (ψ x.2))) ⁻¹' G.total} =
      {x | (x, t) ∈ inclPoint (n + 2 + M) ⁻¹' S₀} from Set.ext hiff]
  let e : LinearMap.ker (A.comp (chartIncl n M)).toLinearMap →ₗ[ℝ] LinearMap.ker τ :=
    LinearMap.codRestrict _
      (LinearMap.codRestrict _ ((chartIncl n M).toLinearMap.comp (Submodule.subtype _))
        fun x ↦ x.2)
      fun _ ↦ CobordismSingularities.Excision.chartSphere_chartIncl hj _
  have he : Function.Injective e := fun x x' h ↦ by
    have h' : chartDrop n M (chartIncl n M x.1) = chartDrop n M (chartIncl n M x'.1) :=
      congrArg (fun z : LinearMap.ker τ ↦ chartDrop n M z.1.1) h
    rw [CobordismSingularities.Excision.chartDrop_chartIncl,
      CobordismSingularities.Excision.chartDrop_chartIncl] at h'
    exact Subtype.ext h'
  refine (LinearMap.finrank_le_finrank_of_injective he).trans ?_
  have h := τ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hτ, finrank_top, hkerA, Module.finrank_fin_fun] at h
  omega

include hG hN in
/-- Doubles are compact over the compact subsets of the box. -/
theorem isCompact_doubleSet {j : ℕ} {C : Set ((Fin n → ℝ) × (Fin l → ℝ))}
    (hC : C ⊆ chartBox G.grid) (hCc : IsCompact C) :
    IsCompact (doubleSet (M := M) v j ∩ (fun q ↦ (q.1.2, q.2)) ⁻¹' C) := by
  let f : ((Fin M → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ) →
      ((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ) :=
    fun q ↦ (chartBase n j M + chartIncl n M q.1, q.2)
  have hf : Topology.IsClosedEmbedding f := by
    have h₁ : Function.LeftInverse (fun p ↦ (chartDrop n M (p.1 - chartBase n j M), p.2)) f :=
      fun q ↦ by simp [f, CobordismSingularities.Excision.chartDrop_chartIncl]
    exact h₁.isClosedEmbedding (by fun_prop) (by fun_prop)
  have hset : doubleSet (M := M) v j ∩ (fun q ↦ (q.1.2, q.2)) ⁻¹' C =
      f ⁻¹' (((fun x ↦ paramIncl (n + 2 + M) (x.1, (ExtSimplex.chart l).symm x.2)) ⁻¹' G.total) ∩
        (fun x ↦ (x.1.2, x.2)) ⁻¹' C) := by
    ext q
    refine and_congr (mem_doubleSet_iff hG) ?_
    simp [f, chartBase, chartIncl]
  rw [hset]
  exact hf.isCompact_preimage
    (CobordismSingularities.Excision.isCompact_chartTotal_inter hN hC hCc)

variable {j : ℕ} {z : (Fin M → ℝ) × (Fin n → ℝ)}

include hv in
/-- A double uses only the coordinates of its stratum. -/
theorem IsConfigFamily.support_doubleSet (hz : (z, s) ∈ doubleSet v j) {p : Fin M}
    (hp : ¬ InLevel k j p) : z.1 p = 0 := by
  obtain ⟨σ, hσ, hσv⟩ := hv.exists_member_config ((ExtSimplex.chart l).symm s)
  exact CobordismSingularities.Excision.support_configStratum hσ.hasStrata_tagValues
    (W := univ) (s := simplexPoint) ((mem_configStratum_iff_doubleSet (hσv _)).2 ⟨trivial, hz⟩) hp

include hv in
/-- The doubles are symmetric in the radial coordinates. -/
theorem IsConfigFamily.signFlip_mem_doubleSet (hk : k ≤ n) (hz : (z, s) ∈ doubleSet v j)
    {sg : Fin M → ℝ} (hsg : IsRadialSigns k sg) : (signFlip n sg z, s) ∈ doubleSet v j := by
  obtain ⟨σ, hσ, hσv⟩ := hv.exists_member_config ((ExtSimplex.chart l).symm s)
  have h := (mem_configStratum_iff_doubleSet (W := univ) (hσv simplexPoint)).2 ⟨trivial, hz⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 h.2
  exact ((mem_configStratum_iff_doubleSet (W := univ) (hσv simplexPoint)).1
    ⟨trivial, σ.family.mem_total_of_mem_part (hσ.exists_stratumPoint_signFlip hk hsg hβ).choose⟩).2

/-- **Moving along a collar.** Below the width of an exact collar over the times a stratum in the
orthant is kept by moving the radial coordinate. -/
theorem IsConfig.update_mem_configStratum {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (configType X)) m K a} (hσ : IsConfig σ) (hk : k ≤ n)
    {t : Canon.TopologicalSimplex a.len} {W : Set (Fin n → ℝ)} {w : ℝ}
    (hcol : HasExactCollar σ t W w) {i : Fin k} (hji : j ≤ i)
    (hz : z ∈ configStratum (tagValues σ) W t j) (hpos : ∀ p : Fin M, (p : ℕ) < k → 0 ≤ z.1 p)
    {ρ : Fin M} (hρ : (ρ : ℕ) = radialCoord k i) (hzw : z.1 ρ < w) {b : ℝ} (hb : 0 ≤ b)
    (hbw : b < w) :
    (Function.update z.1 ρ b, z.2) ∈ configStratum (tagValues σ) W t j := by
  refine ⟨hz.1, ?_⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hz.2
  have hcj := hσ.codim_stratumPoint (h := hz.2)
  obtain ⟨_, ⟨zS, hS, β₀, hβ₀, r₀, -, rfl⟩, j', e, r, hE, pt, r', hover, hz₁, hz₂⟩ :=
    (hcol i β _ hz.1 rfl (hcj.le.trans hji)
      (by
        show extendZero M z.1 (radialCoord k i) < w
        rw [← hρ, Generic.extendZero_val]
        exact hzw)).1
      (mem_strata_of_nonneg hβ hpos)
  obtain rfl : (j' : ℕ) = j := (congrArg codim hz₂).symm.trans hcj
  obtain ⟨p₀, hp₀, he₀⟩ := id hS
  have hv₀ : value σ ⟨p₀, σ.family.mem_total_of_mem_part hp₀⟩ = mkValue i.succ β₀ :=
    (congrArg Prod.snd he₀).symm.trans hβ₀
  -- neither the offset nor the deeper point has this radial coordinate
  have hpt : pt (radialCoord k i) = 0 :=
    ((hσ β).walls ⟨p₀, σ.family.mem_total_of_mem_part hp₀⟩ hp₀ i β₀ hv₀).1.offset_eq_zero
      (b' := β₀.addRadial k) rfl hover fun ⟨p, hp⟩ ↦ linkCoord_ne_radialCoord i.isLt p hp
  have hS0 : zS.1.1.1 (radialCoord k i) = 0 := by
    have h := (hσ β).support ⟨p₀, σ.family.mem_total_of_mem_part hp₀⟩ hp₀ (radialCoord k i)
      (by rw [hv₀]; exact CobordismSingularities.Excision.radialCoord_notMem i)
    rw [congrArg (fun x ↦ x.1.1.1) he₀]
    simp [foldedCoord, CobordismSingularities.Excision.fold, h]
  simp only [Prod.ext_iff] at hz₁
  have hpoint : extendZero M (Function.update z.1 ρ b) =
      pt + (Pi.single (radialCoord k i) b + zS.1.1.1) := by
    funext q
    have hq := congrFun hz₁.1.1 q
    rcases eq_or_ne q (radialCoord k i) with rfl | hne
    · rw [← hρ, Generic.extendZero_val] at hq ⊢
      rw [Pi.add_apply, Pi.add_apply, Pi.single_apply, if_pos rfl, hρ, hpt, hS0]
      simp
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hne, zero_add] at hq ⊢
      rw [← hq]
      unfold extendZero
      split
      · next hqM =>
        rw [Function.update_of_ne fun h ↦ hne ((congrArg Fin.val h).trans hρ)]
      · rfl
  have hmem : (((extendZero M (Function.update z.1 ρ b), z.2), t),
      mkValue (j'.castLE (Nat.succ_le_succ i.isLt.le)) r') ∈ strata σ β := by
    refine (hcol i β (((extendZero M (Function.update z.1 ρ b), z.2), t),
      mkValue (j'.castLE (Nat.succ_le_succ i.isLt.le)) r') hz.1 rfl hji ?_).2
      ⟨_, ⟨zS, hS, β₀, hβ₀, b, hb, rfl⟩, j', e, r, hE, pt, r', hover, ?_, rfl⟩
    · show extendZero M (Function.update z.1 ρ b) (radialCoord k i) < w
      rw [← hρ, Generic.extendZero_val, Function.update_self]
      exact hbw
    · exact Prod.ext (Prod.ext hpoint hz₁.1.2) hz₁.2
  exact σ.family.mem_total_of_mem_part
    (hσ.exists_of_mem_strata hk (z := (Function.update z.1 ρ b, z.2)) hmem).choose

end CobordismSingularities.Structured.Excision
