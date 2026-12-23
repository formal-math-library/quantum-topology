import Canon.CobordismSingularities.Proofs.Excision.Comparison.MemberInputs
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.DoublePoints
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.StandInCoords

/-!
# The members along a smoothing of doubles form a tuple

The points with stand-ins over doubles of every codimension which are families in a box, closed
there, bounded and cut over the intervals, form one family.  So the members along a smoothing of
the doubles of a family of configurations are those of a tuple of families; at time `1` this is a
tuple of disjoint bordisms, with roomy members if the given ones were roomy.

## Main definitions

* `CobordismSingularities.Structured.Excision.standInPart`: stand-ins over doubles.
* `IsDoubleSmoothing.smoothingTuple`: the tuple along a smoothing.

## Main results

* `IsDoubleSmoothing.isMemberFamily_smoothingMember`
* `IsDoubleSmoothing.exists_stablePBordTuple`, `IsDoubleSmoothing.isRoomyFamily_one`
* `IsDoubleSmoothing.smoothingMember_eq`: where the doubles are kept, the members are.
-/

open Set Filter Canon Canon.Bordism HigherBord CobordismLow
open CobordismSingularities.Excision (IsStandIn chartIncl chartDrop chartBase chartBox
  isOpen_chartBox coordPart coordPart_placeCoord isStandIn_placeCoord placeCoord)
open CobordismSingularities.Generic (tangentSpan)
open CobordismSingularities.StrataSmoothing (StrataCoords foot)
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m l M : ℕ} {K : Fin n → ℕ}

/-! ### Stand-ins over doubles -/

/-- The points with stand-ins over the doubles. -/
def standInUnion {P : Type*} (Z : Fin (k + 1) → Set (((Fin M → ℝ) × (Fin n → ℝ)) × P)) :
    Set (((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) × P) :=
  ⋃ j : Fin (k + 1), standInCoords n M j (Z j)

/-- The points of the space over doubles with stand-ins. -/
def standInPart (Z : Fin (k + 1) → Set (((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I))) :
    Set (Ambient n × (ExtSimplex l × I)) :=
  {p | (∀ q, n + 2 + M ≤ q → p.1.1 q = 0) ∧ chartCoord (n + 2 + M) p ∈ standInUnion Z}

/-- Near a stand-in of codimension `j` the points over all doubles are those over that one. -/
theorem eventually_standInUnion_iff {P : Type*} [TopologicalSpace P]
    {A : Fin (k + 1) → Set (((Fin M → ℝ) × (Fin n → ℝ)) × P)} {j : Fin (k + 1)}
    {q : ((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) × P} (hq : q ∈ standInCoords n M j (A j)) :
    ∀ᶠ x in 𝓝 q, x ∈ standInUnion A ↔ x ∈ standInCoords n M j (A j) := by
  have hc : Continuous fun x : ((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) × P ↦
      extendZero (n + 2 + M) x.1.1 0 :=
    ((continuous_apply (⟨0, by omega⟩ : Fin (n + 2 + M))).comp continuous_fst.fst).congr
      fun x ↦ (Generic.extendZero_val x.1.1 ⟨0, by omega⟩).symm
  filter_upwards [((hc.sub continuous_const).abs.tendsto q).eventually_lt_const
    (show |extendZero (n + 2 + M) q.1.1 0 - (j : ℕ)| < 1 by rw [hq.1.tag]; simp)] with x hx
  refine ⟨fun h ↦ ?_, fun h ↦ mem_iUnion.2 ⟨j, h⟩⟩
  obtain ⟨j', hj'⟩ := mem_iUnion.1 h
  have hjj : j = j' := by
    rw [Pi.sub_apply, hj'.1.tag, abs_lt] at hx
    have h₁ : ((j : ℕ) : ℝ) < ((j' : ℕ) : ℝ) + 1 := by linarith
    have h₂ : ((j' : ℕ) : ℝ) < ((j : ℕ) : ℝ) + 1 := by linarith
    norm_cast at h₁ h₂
    exact Fin.ext (by omega)
  exact hjj ▸ hj'

/-- The stand-ins form a closed set. -/
theorem isClosed_setOf_isStandIn (j : ℕ) : IsClosed
    {e : (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ) | IsStandIn n j (extendZero (n + 2 + M) e.1)} := by
  have hc : ∀ q, Continuous fun e : (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ) ↦
      extendZero (n + 2 + M) e.1 q := fun q ↦ by
    unfold extendZero
    split <;> fun_prop
  rw [show {e : (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ) | IsStandIn n j (extendZero (n + 2 + M) e.1)} =
    ({e | extendZero (n + 2 + M) e.1 0 = j} ∩
      {e | ∑ q ∈ Finset.range (j + 1), extendZero (n + 2 + M) e.1 (q + 1) ^ 2 = 1}) ∩
      ⋂ (q) (_ : j + 1 < q) (_ : q < n + 2), {e | extendZero (n + 2 + M) e.1 q = 0} from
    Set.ext fun e ↦ ⟨fun h ↦ ⟨⟨h.tag, h.sphere⟩, by simpa using h.rest⟩,
      fun h ↦ ⟨h.1.1, h.1.2, by simpa using h.2⟩⟩]
  exact ((isClosed_eq (hc 0) continuous_const).inter (isClosed_eq
    (continuous_finsetSum _ fun q _ ↦ (hc (q + 1)).pow 2) continuous_const)).inter
      (isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_eq (hc q) continuous_const)

variable {Z : Fin (k + 1) → Set (((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I))}

/-- A point given by coordinates. -/
theorem paramIncl_mem_standInPart_iff
    (x : ((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) × (ExtSimplex l × I)) :
    paramIncl (n + 2 + M) x ∈ standInPart Z ↔
      (x.1, (ExtSimplex.chart l x.2.1, x.2.2)) ∈ standInUnion Z := by
  show _ ∧ chartCoord _ _ ∈ _ ↔ _
  rw [chartCoord_paramIncl]
  exact and_iff_right fun q hq ↦ dif_neg (not_lt.2 hq)

/-- The points over doubles in the terms of stand-ins and coordinates of the double. -/
theorem mem_standInPart_iff {p : Ambient n × (ExtSimplex l × I)} :
    p ∈ standInPart Z ↔ (∀ q, n + 2 + M ≤ q → p.1.1 q = 0) ∧ ∃ j : Fin (k + 1),
      IsStandIn n j p.1.1 ∧
        (doubleCoords M p.1, (ExtSimplex.chart l p.2.1, p.2.2)) ∈ Z j := by
  refine and_congr_right fun h0 ↦ ?_
  have hext : extendZero (n + 2 + M) (chartCoord (n + 2 + M) p).1.1 = p.1.1 := by
    funext q
    by_cases hq : q < n + 2 + M
    · simp [extendZero, hq, chartCoord, projLinear]
    · simp [extendZero, hq, h0 q (not_lt.1 hq)]
  simp only [standInUnion, standInCoords, mem_iUnion, mem_ofPred_eq, hext]
  rfl

/-- Stand-ins over families form a family of dimension `n`. -/
theorem isFibrewiseSubmanifold_standInUnion {P : Type*} [TopologicalSpace P] (hk : k ≤ n)
    {A : Fin (k + 1) → Set (((Fin M → ℝ) × (Fin n → ℝ)) × P)}
    (hA : ∀ j : Fin (k + 1), IsFibrewiseSubmanifold (n - (j : ℕ)) (A j)) :
    IsFibrewiseSubmanifold n (standInUnion A) := by
  refine .of_local fun q hq ↦ ?_
  obtain ⟨j, hj⟩ := mem_iUnion.1 hq
  obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1 (eventually_standInUnion_iff hj)
  exact ⟨_, O, isFibrewiseSubmanifold_standInCoords (by omega) (hA j), hj, hOo, hqO, hO⟩

/-- Stand-ins over smooth families form a smooth family. -/
theorem isSmoothFamilyOn_standInUnion {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hk : k ≤ n) {A : Fin (k + 1) → Set (((Fin M → ℝ) × (Fin n → ℝ)) × V)}
    (hA : ∀ j : Fin (k + 1), IsFibrewiseSubmanifold (n - (j : ℕ)) (A j))
    (hAs : ∀ j : Fin (k + 1), IsSmoothFamilyOn (n - (j : ℕ)) (A j) univ) :
    IsSmoothFamilyOn n (standInUnion A) univ := by
  intro q hq _
  obtain ⟨j, hj⟩ := mem_iUnion.1 hq
  obtain ⟨c, f, W, hW, hqW, hc, hf, hsurj, hfW⟩ :=
    isSmoothFamilyOn_standInCoords (by omega) (hA j) (hAs j) q hj trivial
  obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1 (eventually_standInUnion_iff hj)
  exact ⟨c, f, W ∩ O, hW.inter hOo, ⟨hqW, hqO⟩, hc, hf.mono inter_subset_left,
    fun x hx ↦ hsurj x hx.1, fun x hx ↦ (hO x hx.2).trans (hfW x hx.1)⟩

/-- **Tangent vectors of a double are tangent to the stand-ins over it.** -/
theorem inclLinear_chartIncl_mem_paramTangent {p : Ambient n × (ExtSimplex l × I)} (hk : k ≤ n)
    (hp : p ∈ standInPart Z) {j : Fin (k + 1)} (hj : IsStandIn n j p.1.1)
    {u : (Fin M → ℝ) × (Fin n → ℝ)}
    (hu : u ∈ StrataCoords.tangent (Z j)
      (doubleCoords M p.1, (ExtSimplex.chart l p.2.1, p.2.2))) :
    inclLinear n (n + 2 + M) (chartIncl n M u) ∈ paramTangent (standInPart Z) p := by
  obtain ⟨x, rfl⟩ := exists_paramIncl hp.1
  have hext : (paramIncl (n + 2 + M) x).1.1 = extendZero (n + 2 + M) x.1.1 := rfl
  have hdrop : doubleCoords M (paramIncl (n + 2 + M) x).1 = chartDrop n M x.1 := by
    refine Prod.ext (funext fun i ↦ ?_) rfl
    show (if h : n + 2 + (i : ℕ) < n + 2 + M then x.1.1 ⟨_, h⟩ else 0) = _
    rw [dif_pos (by omega)]
    rfl
  rw [hext] at hj
  rw [hdrop] at hu
  have hx : (x.1, (ExtSimplex.chart l x.2.1, x.2.2)) ∈ standInCoords n M j (Z j) := by
    obtain ⟨j', hj'⟩ := mem_iUnion.1 ((paramIncl_mem_standInPart_iff x).1 hp)
    have hjj : j' = j := Fin.ext (Nat.cast_injective (hj'.1.tag.symm.trans hj.tag))
    exact hjj ▸ hj'
  rw [paramTangent_paramIncl (N := n + 2 + M) (fun y hy ↦ hy.1) x]
  refine Submodule.mem_map_of_mem ?_
  have hev : ∀ᶠ e in 𝓝 x.1, paramIncl (n + 2 + M) (e, x.2) ∈ standInPart Z ↔
      (e, (ExtSimplex.chart l x.2.1, x.2.2)) ∈ standInCoords n M j (Z j) := by
    filter_upwards [((Continuous.prodMk_left ((ExtSimplex.chart l x.2.1, x.2.2) :
      (Fin l → ℝ) × I)).tendsto x.1).eventually (eventually_standInUnion_iff hx)] with e he
    exact (paramIncl_mem_standInPart_iff (e, x.2)).trans he
  have heq := tangentConeAt_congr (𝕜 := ℝ)
    (nhdsWithin_eq_iff_eventuallyEq.2 (Filter.eventuallyEq_set.2 hev))
  exact (congrArg (Submodule.span ℝ) heq).symm ▸
    chartIncl_mem_tangentSpan (show (j : ℕ) ≤ n by omega) hx hu

/-- Where the doubles surject onto the later times, so do the stand-ins over them. -/
theorem surjectsOntoTimesFrom_standInPart (hk : k ≤ n) {p : Ambient n × (ExtSimplex l × I)}
    (hp : p ∈ standInPart Z) {i : Fin n}
    (h : ∀ j, (doubleCoords M p.1, (ExtSimplex.chart l p.2.1, p.2.2)) ∈ Z j → ∀ w,
      ∃ u ∈ StrataCoords.tangent (Z j)
        (doubleCoords M p.1, (ExtSimplex.chart l p.2.1, p.2.2)),
          CobordismLow.lastTimes M i u = w) :
    SurjectsOntoTimesFrom (paramTangent (standInPart Z) p) i := fun w ↦ by
  obtain ⟨-, j, hj, hz⟩ := mem_standInPart_iff.1 hp
  obtain ⟨u, hu, huw⟩ := h j hz fun d ↦ w d.1
  refine ⟨_, inclLinear_chartIncl_mem_paramTangent hk hp hj hu, fun d hd ↦ ?_⟩
  rw [inclLinear_eq]
  simpa [chartIncl, CobordismLow.lastTimes] using congrFun huw ⟨d, hd⟩

/-- **Stand-ins over doubles form a family**, if these are families in the box, closed there,
bounded and cut over the intervals. -/
theorem isParamFamilyIn_standInPart (hk : k ≤ n) {I₀ : ParamGrid K (ExtSimplex l)}
    (hsub : ∀ j : Fin (k + 1), IsFibrewiseSubmanifold (n - (j : ℕ)) (Z j))
    (hbox : ∀ j, ∀ z ∈ Z j, (z.1.2, z.2.1) ∈ chartBox I₀)
    (hcl : ∀ j, ∀ z ∈ closure (Z j), (z.1.2, z.2.1) ∈ chartBox I₀ → z ∈ Z j)
    {C : ℝ} (hbd : ∀ j, ∀ z ∈ Z j, ‖z.1.1‖ ≤ C)
    (hcut : ∀ j, ∀ z ∈ Z j, ∀ i b, z.1.2 i ∈
      Icc (I₀.lo i b ((ExtSimplex.chart l).symm z.2.1))
        (I₀.hi i b ((ExtSimplex.chart l).symm z.2.1)) →
      ∀ w, ∃ u ∈ StrataCoords.tangent (Z j) z, CobordismLow.lastTimes M i u = w) :
    IsParamFamilyIn n (n + 2 + M)
      (I₀.pull ⟨Prod.fst, continuous_fst⟩ : ParamGrid K (ExtSimplex l × I)) (standInPart Z) where
  mem_box p hp := by
    obtain ⟨-, j, -, hz⟩ := mem_standInPart_iff.1 hp
    have := hbox j _ hz
    simp only [chartBox, mem_ofPred_eq, Homeomorph.symm_apply_apply] at this
    exact this
  eq_zero p hp := hp.1
  isFibrewiseSubmanifold := by
    convert (isFibrewiseSubmanifold_standInUnion hk hsub).preimage
      (((ExtSimplex.chart l).continuous.comp continuous_fst).prodMk continuous_snd) using 1
    ext x
    exact paramIncl_mem_standInPart_iff x
  isClosed p hp hpB := by
    refine ⟨fun q hq ↦ closure_minimal (fun y hy ↦ hy.1 q hq) (isClosed_eq
      ((continuous_apply q).comp (continuous_fst.comp continuous_fst)) continuous_const) hp, ?_⟩
    have hcl' := map_mem_closure continuous_chartCoord hp (t := standInUnion Z) fun _ hy ↦ hy.2
    rw [standInUnion, closure_iUnion_of_finite] at hcl'
    obtain ⟨j, hj⟩ := mem_iUnion.1 hcl'
    have hst := map_mem_closure continuous_fst hj
      (t := {e : (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ) |
        IsStandIn n j (extendZero (n + 2 + M) e.1)}) fun y hy ↦ hy.1
    rw [(isClosed_setOf_isStandIn _).closure_eq] at hst
    have hd : Continuous fun y : ((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I) ↦
        (chartDrop n M y.1, y.2) :=
      ((chartDrop n M).continuous.comp continuous_fst).prodMk continuous_snd
    have hz := map_mem_closure hd hj (t := Z j) fun y hy ↦ hy.2
    refine mem_iUnion.2 ⟨j, hst, hcl j _ hz ?_⟩
    show (p.1.2, (ExtSimplex.chart l).symm (ExtSimplex.chart l p.2.1)) ∈ I₀.box
    rw [Homeomorph.symm_apply_apply]
    exact hpB
  bounded := by
    refine Bornology.forall_isBounded_image_eval_iff.1 fun q ↦ ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max C 0 + k + 1)).subset ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    obtain ⟨h0, j, hst, hz⟩ := mem_standInPart_iff.1 hp
    have hpos : 0 ≤ max C 0 := le_max_right _ _
    have hjk : ((j : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    show |p.1.1 q| ≤ _
    by_cases hq : q < n + 2
    · rcases q with _ | q
      · rw [hst.tag, abs_of_nonneg (Nat.cast_nonneg _)]
        linarith
      · by_cases hqj : q < (j : ℕ) + 1
        · have hle : p.1.1 (q + 1) ^ 2 ≤ 1 := hst.sphere ▸
            Finset.single_le_sum (f := fun q ↦ p.1.1 (q + 1) ^ 2) (fun _ _ ↦ sq_nonneg _)
              (Finset.mem_range.2 hqj)
          linarith [(sq_le_one_iff_abs_le_one _).1 hle]
        · rw [hst.rest _ (by omega) hq, abs_zero]
          linarith
    · by_cases hqM : q < n + 2 + M
      · have := (norm_le_pi_norm (doubleCoords M p.1).1 ⟨q - (n + 2), by omega⟩).trans (hbd j _ hz)
        rw [Real.norm_eq_abs] at this
        simp only [doubleCoords, Nat.add_sub_cancel' (not_lt.1 hq)] at this
        linarith [le_max_left C 0]
      · rw [h0 q (not_lt.1 hqM), abs_zero]
        linarith
  submersive p hp i b hb := surjectsOntoTimesFrom_standInPart hk hp fun j hz ↦
    hcut j _ hz i b (by rwa [Homeomorph.symm_apply_apply])

/-! ### The members along a smoothing -/

variable {X : ConfigShape n k} {v : ExtSimplex l → ConfigMember X m K}
  {G : ParamFamily n n m K (ExtSimplex l)} {H : Set (Fin l → ℝ)} {δ : C((Fin l → ℝ), ℝ)}
  {ω : (Fin n → ℝ) × (Fin l → ℝ) → ℝ} {Γ : Set ((Fin l → ℝ) → Fin l → ℝ)}
  {g : Fin (k + 1) → ((Fin M → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ) → (Fin M → ℝ) × (Fin n → ℝ)}
  {W : Fin (k + 1) → Set (((Fin M → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ))}

variable (g) in
/-- The point of the tuple placed over the foot of a point of a smoothed double. -/
def placedFoot (j : Fin (k + 1)) (z : ((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I)) :
    Ambient n × ExtSimplex l :=
  paramIncl (n + 2 + M) (chartBase n j M + chartIncl n M (foot (g j) z),
    (ExtSimplex.chart l).symm z.2.1)

variable (G g Z) in
/-- The points of the smoothed doubles with feet in a part. -/
def partDoubles (β : Fin m) (j : Fin (k + 1)) :
    Set (((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I)) :=
  {z | z ∈ Z j ∧ placedFoot g j z ∈ G.part β}

namespace IsDoubleSmoothing

variable {hk : k ≤ M} (h : IsDoubleSmoothing hk v G H δ ω Γ g W Z)
  (hG : G.member = fun s ↦ (v s).base)
include h

/-- The placed foot varies continuously. -/
theorem continuousOn_placedFoot (j : Fin (k + 1)) :
    ContinuousOn (placedFoot g j) (Z j) := by
  refine (continuous_paramIncl _).comp_continuousOn ((continuousOn_const.add
    ((chartIncl n M).continuous.comp_continuousOn (continuous_fst.continuousOn.sub ?_))).prodMk
      ((ExtSimplex.chart l).symm.continuous.comp continuous_snd.fst).continuousOn)
  exact (h.feet j).smooth.continuousOn.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
    fun z hz ↦ (h.feet j).mem z hz

include hG in
/-- The placed feet are in the tuple. -/
theorem placedFoot_mem_total {j : Fin (k + 1)}
    {z : ((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I)} (hz : z ∈ Z j) :
    placedFoot g j z ∈ G.total :=
  (mem_doubleSet_iff hG).1 ((h.feet j).foot_mem _ ((h.feet j).mem z hz))

include hG in
/-- Near a point with foot in a part all points have feet in it. -/
theorem eventually_mem_partDoubles {β : Fin m} {j : Fin (k + 1)}
    {z : ((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I)} (hz : z ∈ partDoubles Z G g β j) :
    ∀ᶠ w in 𝓝 z, w ∈ Z j → w ∈ partDoubles Z G g β j := by
  have := eventually_nhdsWithin_iff.1
    ((h.continuousOn_placedFoot j z hz.1).eventually (G.eventually_mem_total_iff hz.2))
  filter_upwards [this] with w hw hwZ
  exact ⟨hwZ, (hw hwZ).1 (h.placedFoot_mem_total hG hwZ)⟩

include hG in
/-- The points with feet in a part form a family. -/
theorem isFibrewiseSubmanifold_partDoubles (β : Fin m) (j : Fin (k + 1)) :
    IsFibrewiseSubmanifold (n - (j : ℕ)) (partDoubles Z G g β j) := by
  refine .of_local fun z hz ↦ ?_
  obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1 (h.eventually_mem_partDoubles hG hz)
  exact ⟨Z j, O, h.zeros.submanifold j, hz.1, hOo, hzO, fun w hw ↦ ⟨fun h' ↦ h'.1, hO w hw⟩⟩

include hG in
/-- Their tangent spaces are those of the smoothed double. -/
theorem tangent_partDoubles {β : Fin m} {j : Fin (k + 1)}
    {z : ((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I)} (hz : z ∈ partDoubles Z G g β j) :
    StrataCoords.tangent (partDoubles Z G g β j) z = StrataCoords.tangent (Z j) z := by
  refine congrArg (Submodule.span ℝ) (tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2
    (Filter.eventuallyEq_set.2 ?_)))
  filter_upwards [((Continuous.prodMk_left z.2).tendsto z.1).eventually
    (h.eventually_mem_partDoubles hG hz)] with e he
  exact ⟨fun h' ↦ h'.1, he⟩

omit hG in
/-- The smoothed doubles are closed over the box. -/
theorem mem_of_mem_closure {j : Fin (k + 1)}
    {z : ((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I)} (hz : z ∈ closure (Z j))
    (hb : (z.1.2, z.2.1) ∈ chartBox G.grid) : z ∈ Z j := by
  let π : ((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I) → (Fin n → ℝ) × ((Fin l → ℝ) × I) :=
    fun z ↦ (z.1.2, z.2)
  have hπ : Continuous π := continuous_fst.snd.prodMk continuous_snd
  obtain ⟨C, hC, hzC, hCB⟩ := exists_compact_subset (x := π z) ((isOpen_chartBox G.grid).preimage
    (show Continuous fun x : (Fin n → ℝ) × ((Fin l → ℝ) × I) ↦ (x.1, x.2.1) by fun_prop)) hb
  have hmem : z ∈ closure (Z j ∩ π ⁻¹' C) := closure_mono
    (inter_subset_inter_right _ (preimage_mono interior_subset))
    ((isOpen_interior.preimage hπ).closure_inter ⟨hz, hzC⟩)
  rw [(h.compact j C hCB hC).isClosed.closure_eq] at hmem
  exact hmem.1

include hG in
/-- The points with feet in a part are closed over the box. -/
theorem mem_partDoubles_of_mem_closure {β : Fin m} {j : Fin (k + 1)}
    {z : ((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I)}
    (hz : z ∈ closure (partDoubles Z G g β j)) (hb : (z.1.2, z.2.1) ∈ chartBox G.grid) :
    z ∈ partDoubles Z G g β j := by
  have hzZ := h.mem_of_mem_closure (closure_mono (fun w hw ↦ hw.1) hz) hb
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 (h.placedFoot_mem_total hG hzZ)
  obtain ⟨w, hw, hwβ⟩ := mem_closure_iff_nhds.1 hz _
    (h.eventually_mem_partDoubles hG (β := γ) ⟨hzZ, hγ⟩)
  rcases eq_or_ne γ β with rfl | hne
  · exact ⟨hzZ, hγ⟩
  · exact absurd hwβ.2 (disjoint_left.1 (G.disjoint hne) (hw hwβ.1).2)

include hG in
/-- The smoothed doubles have bounded heights. -/
theorem exists_norm_le (hN : ∀ β, IsParamFamilyIn n (n + 2 + M) G.grid (G.part β)) :
    ∃ C, ∀ (j : Fin (k + 1)), ∀ z ∈ Z j, ‖z.1.1‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_forall_height_le G hN
  refine ⟨max C 0 + 1, fun j z hz ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p ↦ ?_⟩
  have hf : ‖(foot (g j) z).1 p‖ ≤ max C 0 := by
    refine le_trans ?_ (le_max_left C 0)
    refine le_trans ?_ (hC (chartBase n j M + chartIncl n M (foot (g j) z),
      (ExtSimplex.chart l).symm z.2.1) (h.placedFoot_mem_total hG hz))
    refine le_of_eq_of_le ?_ (norm_le_pi_norm _ (Fin.natAdd (n + 2) p))
    show _ = ‖(if n + 2 + (p : ℕ) = 0 then ((j : ℕ) : ℝ) else
        if n + 2 + (p : ℕ) = 1 then 1 else 0) +
      if _hq : n + 2 ≤ n + 2 + (p : ℕ) then (foot (g j) z).1 ⟨n + 2 + p - (n + 2), by omega⟩
      else 0‖
    rw [if_neg (by omega), if_neg (by omega), dif_pos (by omega), zero_add]
    simp
  have hd : ‖z.1.1 p - (foot (g j) z).1 p‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist _ _ p).trans ((le_max_left _ _).trans
      ((h.dist_lt j z hz).le.trans (min_le_left _ _)))
  linarith [norm_le_norm_add_norm_sub' (z.1.1 p) ((foot (g j) z).1 p)]

variable (hkn : k ≤ n) (hN : ∀ β, IsParamFamilyIn n (n + 2 + M) G.grid (G.part β))

include hG in
/-- At a point over the enlarged intervals the points with stand-ins surject onto the later
times. -/
theorem surjectsOntoTimesFrom_part (hkn : k ≤ n) {β : Fin m}
    {p : Ambient n × (ExtSimplex l × I)} (hp : p ∈ standInPart (partDoubles Z G g β)) {i : Fin n}
    {b : Fin (K i + 1)}
    (hb : p.1.2 i ∈ Icc (G.grid.lo i b p.2.1 - δ (ExtSimplex.chart l p.2.1))
      (G.grid.hi i b p.2.1 + δ (ExtSimplex.chart l p.2.1))) :
    SurjectsOntoTimesFrom (paramTangent (standInPart (partDoubles Z G g β)) p) i :=
  surjectsOntoTimesFrom_standInPart hkn hp fun j hz w ↦ by
    rw [h.tangent_partDoubles hG hz]
    exact h.cuts j _ hz.1 i b (by rwa [Homeomorph.symm_apply_apply]) w

include hG hkn hN in
/-- The points with stand-ins over the doubles with feet in a part form a family. -/
theorem isParamFamilyIn_part (β : Fin m) :
    IsParamFamilyIn n (n + 2 + M)
      (G.grid.pull ⟨Prod.fst, continuous_fst⟩ : ParamGrid K (ExtSimplex l × I))
      (standInPart (partDoubles Z G g β)) := by
  obtain ⟨C, hC⟩ := h.exists_norm_le hG hN
  refine isParamFamilyIn_standInPart hkn (h.isFibrewiseSubmanifold_partDoubles hG β)
    (fun j z hz ↦ h.zeros.dom j z hz.1)
    (fun j z hz hb ↦ h.mem_partDoubles_of_mem_closure hG hz hb) (fun j z hz ↦ hC j z hz.1)
    fun j z hz i b hb w ↦ ?_
  rw [h.tangent_partDoubles hG hz]
  have hpos := (h.margin_pos z.2.1).le
  exact h.cuts j z hz.1 i b
    ⟨(sub_le_self _ hpos).trans hb.1, hb.2.trans (le_add_of_nonneg_right hpos)⟩ w

/-- **The tuple along a smoothing.** -/
def smoothingTuple : ParamFamily n n m K (ExtSimplex l × I) :=
  ⟨G.grid.pull ⟨Prod.fst, continuous_fst⟩, fun β ↦ standInPart (partDoubles Z G g β),
    fun β ↦ ⟨_, h.isParamFamilyIn_part hG hkn hN β⟩, fun β γ hne ↦
      disjoint_left.2 fun p hp hp' ↦ by
        obtain ⟨-, j, hj, hz⟩ := mem_standInPart_iff.1 hp
        obtain ⟨-, j', hj', hz'⟩ := mem_standInPart_iff.1 hp'
        obtain rfl : j = j' := Fin.ext (Nat.cast_injective (hj.tag.symm.trans hj'.tag))
        exact disjoint_left.1 (G.disjoint hne) hz.2 hz'.2⟩

/-- **Its members are those along the smoothing.** -/
theorem member_smoothingTuple (hv : IsConfigFamily v) :
    (h.smoothingTuple hG hkn hN).member = smoothingMember g v Z := by
  funext q
  have hpart : ∀ β, (G.member q.1).part β = (v q.1).base.part β := fun β ↦
    congrArg (fun μ : FamilyMember n m K ↦ μ.part β) (congrFun hG q.1)
  refine FamilyMember.ext (congrArg (fun μ : FamilyMember n m K ↦ μ.lo) (congrFun hG q.1) :)
    (congrArg (fun μ : FamilyMember n m K ↦ μ.hi) (congrFun hG q.1) :)
    (funext fun β ↦ Set.ext fun e ↦ ?_)
  have key : ∀ j : Fin (k + 1), IsStandIn n j e.1 →
      ∀ z : (Fin M → ℝ) × (Fin n → ℝ),
        (placedFoot g j (z, (ExtSimplex.chart l q.1, q.2)) ∈ G.part β ↔
          overStandIn e (foot (g j) (z, (ExtSimplex.chart l q.1, q.2))) ∈
            (v q.1).base.part β) := by
    intro j hj z
    set x := foot (g j) (z, (ExtSimplex.chart l q.1, q.2))
    show paramIncl (n + 2 + M) (_, _) ∈ G.part β ↔ _
    rw [paramIncl_eq, inclLinear_chartBase_add, Homeomorph.symm_apply_apply]
    show (placeCoord n j (extendZero M x.1), x.2) ∈ (G.member q.1).part β ↔ _
    rw [hpart]
    have hj' : IsStandIn n (j : ℕ) (placeCoord n j (extendZero M x.1)) :=
      isStandIn_placeCoord (show (j : ℕ) ≤ n by omega) _
    have hst := isStandIn_overStandIn (show (j : ℕ) ≤ n by omega) hj x
    exact ⟨fun hp ↦ (hv.mem_part_of_fold (e' := overStandIn e x) hp hj' hst rfl
        (by rw [coordPart_placeCoord, coordPart_overStandIn])).1,
      fun hp ↦ (hv.mem_part_of_fold (e' := (placeCoord n j (extendZero M x.1), x.2)) hp hst hj'
        rfl (by rw [coordPart_placeCoord, coordPart_overStandIn])).1⟩
  show (e, q) ∈ standInPart (partDoubles Z G g β) ↔ _
  rw [mem_standInPart_iff]
  constructor
  · rintro ⟨h0, j, hj, hz⟩
    exact (mem_smoothingMember_iff g v Z hj h0).2
      ⟨hz.1, smoothingFoot_of_standIn g hj q ▸ (key j hj _).1 hz.2⟩
  · intro he
    obtain ⟨h0, ⟨j, hj, hz⟩, hf⟩ := id he
    exact ⟨h0, j, hj, hz, (key j hj _).2 (smoothingFoot_of_standIn g hj q ▸ hf)⟩

include hG hkn hN in
/-- **The members along a smoothing form a family.** -/
theorem isMemberFamily_smoothingMember (hv : IsConfigFamily v) :
    IsMemberFamily n (smoothingMember g v Z) :=
  ⟨h.smoothingTuple hG hkn hN, h.member_smoothingTuple hG hkn hN hv⟩

include hG hkn hN in
/-- **At time `1` they come from a tuple of disjoint bordisms**, if the end points are smooth. -/
theorem exists_stablePBordTuple (hv : IsConfigFamily v)
    (hI : ∀ i b, ExtSimplex.IsSmooth (fun s ↦ (v s).base.lo i b) ∧
      ExtSimplex.IsSmooth fun s ↦ (v s).base.hi i b) :
    ∃ p : StablePBordTuple n n m K l,
      p.toFamily.member = fun s ↦ smoothingMember g v Z (s, 1) := by
  have hlo : ∀ i b, (G.grid.lo i b : ExtSimplex l → ℝ) = fun s ↦ (v s).base.lo i b := fun i b ↦
    funext fun s ↦ congrArg (fun μ : FamilyMember n m K ↦ μ.lo i b) (congrFun hG s)
  have hhi : ∀ i b, (G.grid.hi i b : ExtSimplex l → ℝ) = fun s ↦ (v s).base.hi i b := fun i b ↦
    funext fun s ↦ congrArg (fun μ : FamilyMember n m K ↦ μ.hi i b) (congrFun hG s)
  obtain ⟨p, hp⟩ : ((h.smoothingTuple hG hkn hN).pull (⟨fun s ↦ (s, 1), by fun_prop⟩ :
      C(ExtSimplex l, ExtSimplex l × I))).IsSmooth := by
    refine ParamFamily.isSmooth_of_isSmoothFamilyOn (N := n + 2 + M) _
      (fun i b ↦ (congrArg ExtSimplex.IsSmooth (hlo i b)).mpr (hI i b).1)
      (fun i b ↦ (congrArg ExtSimplex.IsSmooth (hhi i b)).mpr (hI i b).2)
      (fun β p hp ↦ hp.1) ?_
    convert isSmoothFamilyOn_standInUnion hkn
      (fun j ↦ (h.zeros.submanifold j).preimage
        (f := fun s : Fin l → ℝ ↦ (s, (1 : I))) (continuous_id.prodMk continuous_const))
      h.smooth_one using 1
    ext x
    simp only [mem_ofPred_eq, ParamFamily.total, mem_iUnion]
    show (∃ β, paramIncl (n + 2 + M) (x.1, ((ExtSimplex.chart l).symm x.2, (1 : I))) ∈
      standInPart (partDoubles Z G g β)) ↔ _
    simp only [paramIncl_mem_standInPart_iff, Homeomorph.apply_symm_apply]
    constructor
    · rintro ⟨β, hx⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨j, hj.1, hj.2.1⟩
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      obtain ⟨β, hβ⟩ := mem_iUnion.1 (h.placedFoot_mem_total hG hj.2)
      exact ⟨β, mem_iUnion.2 ⟨j, hj.1, hj.2, hβ⟩⟩
  refine ⟨p, funext fun s ↦ ?_⟩
  rw [← h.member_smoothingTuple hG hkn hN hv]
  exact congrArg (fun G' ↦ ParamFamily.member G' s) hp

include hG hkn hN in
/-- **At time `1` the members are roomy**, if the given ones are. -/
theorem isRoomyFamily_one (hv : IsConfigFamily v) (hr : IsRoomyFamily fun s ↦ (v s).base) :
    IsRoomyFamily fun s ↦ smoothingMember g v Z (s, 1) := by
  refine ⟨fun s i ↦ hr.1 s i, fun s₀ ↦
    ⟨δ (ExtSimplex.chart l s₀) / 2, half_pos (h.margin_pos _), ?_⟩⟩
  filter_upwards [(δ.continuous.comp
    (ExtSimplex.chart l).continuous).continuousAt.eventually_const_lt
      (half_lt_self (h.margin_pos _))] with s hs
  rw [← h.member_smoothingTuple hG hkn hN hv]
  refine FamilyMember.Cuts.mono (fun β e he i b hb ↦ ?_)
    (show _ ≤ δ (ExtSimplex.chart l s) from hs.le)
  exact h.surjectsOntoTimesFrom_part hG hkn (p := (e, (s, 1))) he hb

include hG hkn hN in
/-- **Where the doubles are kept the members are.** -/
theorem smoothingMember_eq (hv : IsConfigFamily v) {s : ExtSimplex l} {t : I}
    (hfix : ∀ (j : Fin (k + 1)) z, (z, (ExtSimplex.chart l s, t)) ∈ Z j ↔
      (z, ExtSimplex.chart l s) ∈ doubleSet v (j : ℕ)) :
    smoothingMember g v Z (s, t) = (v s).base := by
  refine FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun e ↦ ?_)
  have hfoot : ∀ j : Fin (k + 1), (∀ q, n + 2 + M ≤ q → e.1 q = 0) → IsStandIn n j e.1 →
      (doubleCoords M e, ExtSimplex.chart l s) ∈ doubleSet v (j : ℕ) →
      smoothingFoot g e (s, t) = e := by
    intro j h0 hj hz
    rw [smoothingFoot_of_standIn g hj, foot, (h.feet j).eq_zero _ hz, sub_zero,
      overStandIn_doubleCoords h0]
  constructor
  · rintro ⟨h0, ⟨j, hj, hz⟩, hf⟩
    rwa [hfoot j h0 hj ((hfix j _).1 hz)] at hf
  · intro he
    have h0 : ∀ q, n + 2 + M ≤ q → e.1 q = 0 := (hN β).eq_zero (e, s) (by
      rw [← show (G.member s).part = (v s).base.part from
        congrArg (fun μ : FamilyMember n m K ↦ μ.part) (congrFun hG s)] at he
      exact he)
    obtain ⟨w, -, hw⟩ := hv.fieldFamily.exists_value
    obtain ⟨u, hu⟩ : ∃ u, (v s).value e = some u :=
      ⟨_, (hw ⟨(e, s), mem_iUnion.2 ⟨β, he⟩⟩).1⟩
    have hj : IsStandIn n u.1 e.1 := (hv.member s).standIn β e he u hu
    have hz := hv.mem_doubleSet_of_mem_union hkn (Nat.lt_succ_iff.1 u.1.isLt) (M := M)
      (mem_iUnion.2 ⟨β, he⟩) hj h0
    exact (mem_smoothingMember_iff g v Z hj h0).2
      ⟨(hfix u.1 _).2 hz, by rwa [hfoot u.1 h0 hj hz]⟩

end IsDoubleSmoothing

end CobordismSingularities.Structured.Excision
