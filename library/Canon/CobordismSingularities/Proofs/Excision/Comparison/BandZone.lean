import Canon.CobordismSingularities.Proofs.Excision.Comparison.BandExchange
import Canon.CobordismSingularities.Proofs.Excision.Comparison.MemberInputs
import Canon.CobordismSingularities.Proofs.Excision.Comparison.SmoothedPoints
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# The zone of a band of configurations

The members of a family of configurations, in coordinates over the extended simplex, have
collars of one continuous width over the box of times and parameters.  Where the radial coordinate
of codimension `i + 1` is below this width and the tag is at most `i + 1` the points lie over their
slices in the stratum of this codimension, and the points with one part and label of the slice
exchange the coordinates of this stratum and the times: the band is a product zone.

## Main definitions

* `CobordismSingularities.Excision.bandFun`: less than one in the band.
* `CobordismSingularities.Excision.bandLabel`: the part and label of the slice.

## Main results

* `CobordismSingularities.Excision.exists_bandWidth`.
* `CobordismSingularities.Excision.isProductZone_band`.
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

open Product (exchange colourIncl colourProj dotForm IsProductZone isSplitting_colour
  dotForm_eq_sum)

variable {n k m l N : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ}

/-- The function of the band of codimension `i + 1` with width `c`: it is less than one where the
radial coordinate is below the width and the tag below `i + 1 + 1/2`. -/
def bandFun (k : ℕ) (i : ℕ) (c : (Fin n → ℝ) × (Fin l → ℝ) → ℝ)
    (q : Coords n N × (Fin l → ℝ)) : ℝ :=
  max (|coordPart n (inclLinear n N q.1).1 (radialCoord k i)| / c (q.1.2, q.2))
    (2 * (coordTag q - ((i : ℝ) + 1)))

variable (v : ExtSimplex l → ConfigMember X m K)

/-- The parts and labels of the slice of a point in the stratum of codimension `i + 1`. -/
def bandLabel (i : ℕ) (q : Coords n N × (Fin l → ℝ)) :
    Set (Fin m × WithDiscreteTopology (Σ j, X.Label j)) :=
  {L | ∃ vS : ConfigValue X,
    (bandSlice n k (i + 1) (inclLinear n N q.1).1, q.1.2) ∈
        (v ((ExtSimplex.chart l).symm q.2)).base.part L.1 ∧
      (v ((ExtSimplex.chart l).symm q.2)).value
          (bandSlice n k (i + 1) (inclLinear n N q.1).1, q.1.2) = some vS ∧ vS.1 = L.2}

variable {v} {G : ParamFamily n n m K (ExtSimplex l)}

/-- **One width.** Over the box the collars of all parts have one width, continuous in the time
and parameter. -/
theorem exists_bandWidth (hv : IsConfigFamily v) (hG : G.member = fun s ↦ (v s).base) (i : Fin k) :
    ∃ c : (Fin n → ℝ) × (Fin l → ℝ) → ℝ, ContinuousOn c (chartBox G.grid) ∧
      ∀ q ∈ chartBox G.grid, 0 < c q ∧
        ∀ β, IsCollarAt (v ((ExtSimplex.chart l).symm q.2)) β i q.1 (c q) := by
  classical
  obtain ⟨c, hc⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun q : chartBox G.grid ↦ {c : ℝ | 0 < c ∧
      ∀ β, IsCollarAt (v ((ExtSimplex.chart l).symm q.1.2)) β i q.1.1 c})
    (fun q ↦ OrdConnected.convex
      ⟨fun a ha b hb c hc ↦ ⟨ha.1.trans_le hc.1, fun β ↦ (hb.2 β).mono hc.2⟩⟩)
    fun q ↦ by
      have hbox : q.1.1 ∈ timeBox (v ((ExtSimplex.chart l).symm q.1.2)).base := by
        rw [← show G.member ((ExtSimplex.chart l).symm q.1.2) = _ from congrFun hG _]
        exact q.2
      choose c hc hev using fun β ↦ hv.collar β i (q.1.1, _) hbox
      have hcont : Continuous fun q' : chartBox G.grid ↦
          ((q'.1.1, (ExtSimplex.chart l).symm q'.1.2) : (Fin n → ℝ) × ExtSimplex l) :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((ExtSimplex.chart l).symm.continuous.comp (continuous_snd.comp continuous_subtype_val))
      refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin m) ↦ o.elim 1 c), ?_⟩
      filter_upwards [eventually_all.2 fun β ↦ (hcont.tendsto q).eventually (hev β)] with q' hq'
      refine ⟨(Finset.lt_inf'_iff _).2 fun o _ ↦ ?_, fun β ↦ (hq' β).mono
        (Finset.inf'_le (fun o : Option (Fin m) ↦ o.elim 1 c) (Finset.mem_univ (some β)))⟩
      cases o with
      | none => exact one_pos
      | some β => exact hc β
  refine ⟨fun q ↦ if h : q ∈ chartBox G.grid then c ⟨q, h⟩ else 0, ?_, fun q hq ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine c.continuous.congr fun q ↦ ?_
    simp [Set.domRestrict, q.2]
  · simp only [dif_pos hq]
    exact hc ⟨q, hq⟩

/-- The radial coordinate is not one of the stratum, so an exchange keeps it. -/
theorem coordPart_exchange_radial (i : Fin k) (y y' : ℕ → ℝ) :
    coordPart n (exchangeCoord n (stratumCoords k ((i : ℕ) + 1)) y y') (radialCoord k i) =
      coordPart n y (radialCoord k i) :=
  coordPart_exchange_of_notMem _ _ (radialCoord_notMem i)

/-- The slice of an exchanged point is that of the second point. -/
theorem bandSlice_exchange (j : ℕ) (y y' : ℕ → ℝ) :
    bandSlice n k j (exchangeCoord n (stratumCoords k j) y y') = bandSlice n k j y' := by
  refine congrArg (placeCoord n j) (funext fun p ↦ ?_)
  by_cases hp : p ∈ stratumCoords k j
  · simp [hp, coordPart_exchange_of_mem _ _ hp]
  · simp [hp]

variable {i : Fin k} {c : (Fin n → ℝ) × (Fin l → ℝ) → ℝ}

/-- The band contains the stratum of codimension `i + 1`, deep inside. -/
theorem bandFun_lt_of_codim {μ : ConfigMember X m K} (hμ : IsConfigMember μ) {β : Fin m}
    {q : Coords n N × (Fin l → ℝ)} (hq : inclLinear n N q.1 ∈ μ.base.part β) {u : ConfigValue X}
    (hu : μ.value (inclLinear n N q.1) = some u) (hcod : codim u = (i : ℕ) + 1) :
    bandFun k i c q < 1 / 4 := by
  have h₁ : coordTag q = (i : ℝ) + 1 := by
    rw [coordTag, (hμ.standIn β _ hq u hu).tag, hcod]
    push_cast
    ring
  have h₂ : coordPart n (inclLinear n N q.1).1 (radialCoord k i) = 0 :=
    hμ.support β _ hq u hu _ (by rw [hcod]; exact radialCoord_notMem i)
  simp [bandFun, h₁, h₂]

/-- The band contains the points of lower codimension with small radial coordinate. -/
theorem bandFun_lt_of_radial {μ : ConfigMember X m K} (hμ : IsConfigMember μ) {β : Fin m}
    {q : Coords n N × (Fin l → ℝ)} (hq : inclLinear n N q.1 ∈ μ.base.part β) {u : ConfigValue X}
    (hu : μ.value (inclLinear n N q.1) = some u) (hcod : codim u ≤ i)
    (hc : 0 < c (q.1.2, q.2))
    (hlt : |coordPart n (inclLinear n N q.1).1 (radialCoord k i)| < c (q.1.2, q.2) / 4) :
    bandFun k i c q < 1 / 4 := by
  have h : (codim u : ℝ) ≤ i := by exact_mod_cast hcod
  refine max_lt ?_ ?_
  · rw [div_lt_iff₀ hc]
    linarith
  · rw [coordTag, (hμ.standIn β _ hq u hu).tag]
    linarith

section Zone

variable (hk : k ≤ n) (hv : IsConfigFamily v)
  (hG : G.member = fun s ↦ (v s).base) (hGN : ∀ β, IsParamFamilyIn n N G.grid (G.part β))
  (hcont : ContinuousOn c (chartBox G.grid))
  (hc : ∀ q ∈ chartBox G.grid, 0 < c q ∧
    ∀ β, IsCollarAt (v ((ExtSimplex.chart l).symm q.2)) β i q.1 (c q))

include hk hv hc in
/-- **Slices.** A point of a part in the band has its slice in the part, with a label of
codimension `i + 1`, and this is its part and label of the band. -/
theorem exists_slice {q : Coords n N × (Fin l → ℝ)} (hqb : (q.1.2, q.2) ∈ chartBox G.grid)
    (hφ : bandFun k i c q < 1) {β : Fin m}
    (hq : inclLinear n N q.1 ∈ (v ((ExtSimplex.chart l).symm q.2)).base.part β) :
    ∃ vS : ConfigValue X, ∃ x : X.Label i.succ, vS.1.ofTopology = ⟨i.succ, x⟩ ∧
      (bandSlice n k ((i : ℕ) + 1) (inclLinear n N q.1).1, q.1.2) ∈
        (v ((ExtSimplex.chart l).symm q.2)).base.part β ∧
      (v ((ExtSimplex.chart l).symm q.2)).value
        (bandSlice n k ((i : ℕ) + 1) (inclLinear n N q.1).1, q.1.2) = some vS := by
  set μ := v ((ExtSimplex.chart l).symm q.2)
  have hi : (i : ℕ) < n := i.isLt.trans_le hk
  obtain ⟨w, -, hw⟩ := hv.fieldFamily.exists_value
  have hu : μ.value (inclLinear n N q.1) = some _ :=
    (hw ⟨(inclLinear n N q.1, (ExtSimplex.chart l).symm q.2), mem_iUnion.2 ⟨β, hq⟩⟩).1
  set u := w ⟨(inclLinear n N q.1, (ExtSimplex.chart l).symm q.2), mem_iUnion.2 ⟨β, hq⟩⟩
  have htag := ((hv.member _).standIn β _ hq u hu).tag
  obtain ⟨hr, ht⟩ := max_lt_iff.1 hφ
  rw [coordTag, htag] at ht
  have hle : codim u ≤ (i : ℕ) + 1 := by
    by_contra h
    have : (i : ℝ) + 2 ≤ codim u := by exact_mod_cast (show (i : ℕ) + 2 ≤ codim u by omega)
    linarith
  rcases hle.lt_or_eq with hlt | heq
  · rw [div_lt_one (hc _ hqb).1] at hr
    obtain ⟨vS, x, hx, hm, hvS, -⟩ := (hv.member _).exists_cone_of_band hi
      (show IsCollarAt μ β i (inclLinear n N q.1).2 _ from (hc _ hqb).2 β) hq hu
      (Nat.lt_succ_iff.1 hlt) hr
    exact ⟨vS, x, hx, hm, hvS⟩
  · obtain ⟨x, hx⟩ : ∃ x : X.Label i.succ, u.1.ofTopology = ⟨i.succ, x⟩ := by
      have hfst : u.1.ofTopology.1 = i.succ := Fin.ext (heq.trans (Fin.val_succ i).symm)
      exact ⟨hfst ▸ u.1.ofTopology.2, Sigma.ext hfst (eqRec_heq hfst _).symm⟩
    have hsupp := (hv.member _).support β _ hq u hu
    rw [heq] at hsupp
    obtain ⟨hm, hvm⟩ := (hv.member _).invariant β _ hq u hu
      (bandSlice n k ((i : ℕ) + 1) (inclLinear n N q.1).1)
      (by rw [heq]; exact isStandIn_placeCoord (by omega) _) (by
        refine congrArg (fold _) ?_
        rw [bandSlice, coordPart_placeCoord]
        funext p
        by_cases hp : p ∈ stratumCoords k ((i : ℕ) + 1)
        · simp [hp]
        · simp [hp, hsupp p hp])
    exact ⟨u, x, hx, hm, hvm⟩

include hG in
/-- Parts of members are disjoint. -/
theorem eq_of_mem_part {e : Ambient n} {s : ExtSimplex l} {β β' : Fin m}
    (h : e ∈ (v s).base.part β) (h' : e ∈ (v s).base.part β') : β = β' := by
  rw [← show G.member s = (v s).base from congrFun hG s] at h h'
  by_contra hne
  exact disjoint_left.1 (G.disjoint hne) (show (e, s) ∈ G.part β from h)
    (show (e, s) ∈ G.part β' from h')

include hG in
/-- The part and label of a slice determine the label of the band. -/
theorem bandLabel_eq {q : Coords n N × (Fin l → ℝ)} {β : Fin m} {vS : ConfigValue X}
    (hm : (bandSlice n k ((i : ℕ) + 1) (inclLinear n N q.1).1, q.1.2) ∈
      (v ((ExtSimplex.chart l).symm q.2)).base.part β)
    (hvS : (v ((ExtSimplex.chart l).symm q.2)).value
      (bandSlice n k ((i : ℕ) + 1) (inclLinear n N q.1).1, q.1.2) = some vS) :
    bandLabel v i q = {(β, vS.1)} := by
  refine Set.ext fun L ↦ ⟨fun ⟨u, hu, huv, hL⟩ ↦ ?_, ?_⟩
  · obtain rfl : vS = u := Option.some_injective _ (hvS.symm.trans huv)
    exact Prod.ext (eq_of_mem_part hG hu hm) hL.symm
  · rintro rfl
    exact ⟨vS, hm, hvS, rfl⟩

include hG in
/-- Points with slices in one part with one label have one label of the band. -/
theorem bandLabel_eq_bandLabel {q q' : Coords n N × (Fin l → ℝ)} {β : Fin m}
    {vS vS' : ConfigValue X}
    (hm : (bandSlice n k ((i : ℕ) + 1) (inclLinear n N q.1).1, q.1.2) ∈
      (v ((ExtSimplex.chart l).symm q.2)).base.part β)
    (hvS : (v ((ExtSimplex.chart l).symm q.2)).value
      (bandSlice n k ((i : ℕ) + 1) (inclLinear n N q.1).1, q.1.2) = some vS)
    (hm' : (bandSlice n k ((i : ℕ) + 1) (inclLinear n N q'.1).1, q'.1.2) ∈
      (v ((ExtSimplex.chart l).symm q'.2)).base.part β)
    (hvS' : (v ((ExtSimplex.chart l).symm q'.2)).value
      (bandSlice n k ((i : ℕ) + 1) (inclLinear n N q'.1).1, q'.1.2) = some vS')
    (h : vS.1 = vS'.1) : bandLabel v i q = bandLabel v i q' := by
  rw [bandLabel_eq hG hm hvS, bandLabel_eq hG hm' hvS', h]

include hk hv hG hGN hcont hc in
/-- **The band is a product zone.** For a width of the collars the points of the members exchange
the coordinates of the stratum of codimension `i + 1` and the times within its band, between
points with slices in one part with one label. -/
theorem isProductZone_band :
    IsProductZone (dotForm (Fin N) (Fin n))
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ))
      ((fun x : Coords n N × (Fin l → ℝ) ↦
        paramIncl N (x.1, (ExtSimplex.chart l).symm x.2)) ⁻¹' G.total)
      {q | (q.1.2, q.2) ∈ chartBox G.grid}
      (colourIncl (coordColour n N (stratumCoords k ((i : ℕ) + 1))) fun _ ↦ true)
      (colourProj (coordColour n N (stratumCoords k ((i : ℕ) + 1))) fun _ ↦ true)
      (bandFun k i c) (bandLabel v i) := by
  set S := (fun x : Coords n N × (Fin l → ℝ) ↦
    paramIncl N (x.1, (ExtSimplex.chart l).symm x.2)) ⁻¹' G.total
  set B : Set (Coords n N × (Fin l → ℝ)) := {q | (q.1.2, q.2) ∈ chartBox G.grid}
  have hBc : Continuous fun q : Coords n N × (Fin l → ℝ) ↦ (q.1.2, q.2) :=
    continuous_fst.snd.prodMk continuous_snd
  have hB : IsOpen B := (isOpen_chartBox G.grid).preimage hBc
  have hφ : ContinuousOn (bandFun k i c) B := by
    have hr : Continuous fun q : Coords n N × (Fin l → ℝ) ↦
        |coordPart n (inclLinear n N q.1).1 (radialCoord k i)| :=
      ((continuous_apply _).comp
        (continuous_fst.comp ((inclLinear n N).continuous.comp continuous_fst))).abs
    have htag : Continuous fun q : Coords n N × (Fin l → ℝ) ↦
        2 * (coordTag q - ((i : ℝ) + 1)) :=
      ((((continuous_apply _).comp
        (continuous_fst.comp ((inclLinear n N).continuous.comp continuous_fst))).sub
          continuous_const).const_mul 2)
    exact continuous_max.comp_continuousOn ((hr.continuousOn.div
      (hcont.comp hBc.continuousOn fun _ h ↦ h) fun q hq ↦
        (hc _ hq).1.ne').prodMk htag.continuousOn)
  have hmem : ∀ {q}, q ∈ S → ∃ β,
      inclLinear n N q.1 ∈ (v ((ExtSimplex.chart l).symm q.2)).base.part β := fun {q} hq ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
    exact ⟨β, (mem_part_coords_iff hG).1 hβ⟩
  refine ⟨isSplitting_colour, ⟨_, dotForm_eq_sum⟩, fun y ↦ ?_, hφ,
    ⟨hφ.isOpen_inter_preimage hB isOpen_Iio, ?_, ?_⟩⟩
  · refine funext fun d ↦ ?_
    simp [Product.colourIncl_apply]
  · rintro p ⟨hp, hpB, hpφ⟩
    obtain ⟨β, hβ⟩ := hmem hp
    obtain ⟨vS, x, -, hm, hvS⟩ := exists_slice hk hv hc hpB hpφ hβ
    obtain ⟨w, hw, hwv⟩ := hv.fieldFamily.exists_value
    -- near the slice the part and the label are constant
    have hGcont : Continuous fun q : Coords n N × (Fin l → ℝ) ↦
        (((bandSlice n k ((i : ℕ) + 1) (inclLinear n N q.1).1, q.1.2),
          (ExtSimplex.chart l).symm q.2) : Ambient n × ExtSimplex l) := by
      refine (Continuous.prodMk ?_ continuous_fst.snd).prodMk
        ((ExtSimplex.chart l).symm.continuous.comp continuous_snd)
      refine continuous_pi fun r ↦ ?_
      have hy : Continuous fun q : Coords n N × (Fin l → ℝ) ↦ (inclLinear n N q.1).1 :=
        continuous_fst.comp ((inclLinear n N).continuous.comp continuous_fst)
      show Continuous fun q : Coords n N × (Fin l → ℝ) ↦ placeCoord n ((i : ℕ) + 1)
        ((stratumCoords k ((i : ℕ) + 1)).indicator (coordPart n (inclLinear n N q.1).1)) r
      unfold placeCoord
      split_ifs
      all_goals first
        | exact continuous_const
        | (by_cases hr : r - (n + 2) ∈ stratumCoords k ((i : ℕ) + 1)
           · simp only [indicator_of_mem hr, coordPart]
             exact (continuous_apply _).comp hy
           · simp only [indicator_of_notMem hr]
             exact continuous_const)
    let F : Coords n N × (Fin l → ℝ) → Ambient n × ExtSimplex l := fun q ↦
      ((bandSlice n k ((i : ℕ) + 1) (inclLinear n N q.1).1, q.1.2),
        (ExtSimplex.chart l).symm q.2)
    let T : totalSet fun s ↦ (v s).base := ⟨F p, mem_iUnion.2 ⟨β, hm⟩⟩
    have hlab : ∀ᶠ z in 𝓝 T, (w z).1 = (w T).1 :=
      (continuous_fst.comp hw).continuousAt.eventually_mem
        ((isOpen_discrete ({(w T).1} : Set (WithDiscreteTopology (Σ j, X.Label j)))).mem_nhds rfl)
    obtain ⟨U, hU, hUsub⟩ := mem_nhds_subtype _ T _ |>.1 hlab
    obtain ⟨O, hO, hFO, hOdisj⟩ : ∃ O : Set (Ambient n × ExtSimplex l), IsOpen O ∧ F p ∈ O ∧
        ∀ z ∈ O, paramTime z ∈ G.grid.box → ∀ β', z ∈ G.part β' → β' = β := by
      refine ⟨⋂ β', (if β' = β then univ else (closure (G.part β'))ᶜ), isOpen_iInter_of_finite
        fun β' ↦ ?_, mem_iInter.2 fun β' ↦ ?_, fun z hz _ β' hβ' ↦ ?_⟩
      · split
        exacts [isOpen_univ, isClosed_closure.isOpen_compl]
      · split
        · trivial
        · next hne =>
          intro hcl
          have hpart : F p ∈ G.part β := by
            show (bandSlice n k ((i : ℕ) + 1) (inclLinear n N p.1).1, p.1.2) ∈
              (G.member ((ExtSimplex.chart l).symm p.2)).part β
            rw [show G.member _ = _ from congrFun hG _]
            exact hm
          exact disjoint_left.1 (G.disjoint hne)
            ((hGN β').isClosed _ hcl ((hGN β).mem_box _ hpart)) hpart
      · by_contra hne
        have := mem_iInter.1 hz β'
        rw [if_neg hne] at this
        exact this (subset_closure hβ')
    filter_upwards [(hGcont.tendsto p).eventually hU,
      (hGcont.tendsto p).eventually (hO.mem_nhds hFO),
      (hφ.isOpen_inter_preimage hB isOpen_Iio).mem_nhds ⟨hpB, hpφ⟩] with q hqU hqO hqR hqS
    obtain ⟨β', hβ'⟩ := hmem hqS
    obtain ⟨vS', x', -, hm', hvS'⟩ := exists_slice hk hv hc hqR.1 hqR.2 hβ'
    rw [bandLabel_eq hG hm' hvS', bandLabel_eq hG hm hvS]
    have hpart : F q ∈ G.part β' := by
      show (bandSlice n k ((i : ℕ) + 1) (inclLinear n N q.1).1, q.1.2) ∈
        (G.member ((ExtSimplex.chart l).symm q.2)).part β'
      rw [show G.member _ = _ from congrFun hG _]
      exact hm'
    obtain rfl : β' = β := hOdisj _ hqO ((hGN β').mem_box _ hpart) β' hpart
    have hT : F q ∈ totalSet fun s ↦ (v s).base := mem_iUnion.2 ⟨β', hm'⟩
    have hl : (w ⟨F q, hT⟩).1 = (w T).1 :=
      hUsub (show ((⟨F q, hT⟩ : totalSet _) : _ × _) ∈ U from hqU)
    rw [show vS' = w ⟨F q, hT⟩ from Option.some_injective _ (hvS'.symm.trans (hwv ⟨F q, hT⟩).1),
      show vS = w T from Option.some_injective _ (hvS.symm.trans (hwv T).1), hl]
  · rintro p ⟨hp, hpB, hpφ⟩ p' ⟨hp', hpB', hpφ'⟩ hlam ⟨hyB, hyφ⟩
    obtain ⟨β, hβ⟩ := hmem hp
    obtain ⟨β', hβ'⟩ := hmem hp'
    obtain ⟨vS, x, hx, hm, hvS⟩ := exists_slice hk hv hc hpB hpφ hβ
    obtain ⟨vS', x', hx', hm', hvS'⟩ := exists_slice hk hv hc hpB' hpφ' hβ'
    rw [bandLabel_eq hG hm hvS, bandLabel_eq hG hm' hvS', singleton_eq_singleton_iff] at hlam
    obtain ⟨hβeq, hlab⟩ := Prod.ext_iff.1 hlam
    change β = β' at hβeq
    change vS.1 = vS'.1 at hlab
    subst hβeq
    set y := exchange (colourIncl (coordColour n N (stratumCoords k ((i : ℕ) + 1))) fun _ ↦ true)
      (colourProj (coordColour n N (stratumCoords k ((i : ℕ) + 1))) fun _ ↦ true) true p.1 p'.1
    have hy : inclLinear n N y = (exchangeCoord n (stratumCoords k ((i : ℕ) + 1))
        (inclLinear n N p.1).1 (inclLinear n N p'.1).1, p'.1.2) :=
      inclLinear_exchange_true _ _ _
    have hy₂ : y.2 = p'.1.2 := by simpa [inclLinear] using congrArg Prod.snd hy
    set μ := v ((ExtSimplex.chart l).symm p.2)
    set μ' := v ((ExtSimplex.chart l).symm p'.2)
    obtain ⟨w, -, hw⟩ := hv.fieldFamily.exists_value
    have hu : μ.value (inclLinear n N p.1) = some _ :=
      (hw ⟨(inclLinear n N p.1, (ExtSimplex.chart l).symm p.2), mem_iUnion.2 ⟨_, hβ⟩⟩).1
    set u := w ⟨(inclLinear n N p.1, (ExtSimplex.chart l).symm p.2), mem_iUnion.2 ⟨_, hβ⟩⟩
    have hi : (i : ℕ) < n := i.isLt.trans_le hk
    have hyr := (max_lt_iff.1 hyφ).1
    rw [div_lt_one (hc _ hyB).1] at hyr
    simp only [hy, hy₂, coordPart_exchange_radial] at hyr
    have hyβ : inclLinear n N y ∈ μ'.base.part β := by
      rw [hy, ← exchangeCoord_bandSlice]
      have htag := ((hv.member _).standIn β _ hβ u hu).tag
      obtain ⟨hr, ht⟩ := max_lt_iff.1 hpφ
      rw [coordTag, htag] at ht
      have hle : codim u ≤ (i : ℕ) + 1 := by
        by_contra h
        have : (i : ℝ) + 2 ≤ codim u := by exact_mod_cast (show (i : ℕ) + 2 ≤ codim u by omega)
        linarith
      rcases hle.lt_or_eq with hlt | heq
      · rw [div_lt_one (hc _ hpB).1] at hr
        obtain ⟨w₀, x₀, hx₀, hm₀, hw₀, j, zE, hE, a, ha, hl₀, hcone, hfold⟩ :=
          (hv.member _).exists_cone_of_band hi
            (show IsCollarAt μ β i (inclLinear n N p.1).2 _ from (hc _ hpB).2 β) hβ hu
            (Nat.lt_succ_iff.1 hlt) hr
        obtain rfl : vS = w₀ := Option.some_injective _ (hvS.symm.trans hw₀)
        obtain ⟨⟨u', hu'⟩, hex⟩ := (hv.member _).exists_exchange_cone (hv.member _) hi hβ hu hm₀
          hw₀ hx₀ hE ha hl₀ hcone hfold hm' hvS' (by rw [← hlab]; exact hx₀)
          (show IsCollarAt μ' β i p'.1.2 _ from (hc (p'.1.2, p'.2) hpB').2 β) hyr
        exact (hex u' hu').2.1
      · have hvS0 : codim vS' = (i : ℕ) + 1 := by rw [codim, hx']; simp
        refine ((hv.member _).exchange_tag hm' hvS' (by omega)
          (y := (inclLinear n N p.1).1)
          (by rw [hvS0, ← heq]; exact (hv.member _).standIn β _ hβ u hu)
          (fun q hq ↦ (hv.member _).support β _ hβ u hu q (by rwa [heq]))
          (by rw [hvS0])).1
    refine ⟨mem_iUnion.2 ⟨β, (mem_part_coords_iff hG).2 hyβ⟩, ?_⟩
    rw [bandLabel_eq hG hm hvS]
    rw [← exchangeCoord_bandSlice] at hy
    refine (bandLabel_eq hG (vS := vS') ?_ ?_).trans (by rw [hlab])
    all_goals
      simp only [hy, hy₂, exchangeCoord_bandSlice, bandSlice_exchange]
      assumption

end Zone

end CobordismSingularities.Excision
