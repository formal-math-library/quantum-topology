import Canon.Bridge.Proofs.HigherBord.Families.FramedSmooth
import Canon.CobordismSingularities.Proofs.Excision.Comparison.Members
import Canon.CobordismSingularities.Proofs.Excision.ConfigStrata
import Canon.CobordismSingularities.Proofs.Excision.DecodeDouble
import Canon.CobordismSingularities.Proofs.Excision.Frames
import Canon.CobordismSingularities.Proofs.Excision.StratumFrames
import Canon.Lemmas.Bordism.Higher.FramedFamily

/-!
# The graphs of the strata of a smooth family of configurations

The points of the strata of a family of configurations, each with the combinations of the vectors
of its value, form graphs.  If the manifolds of the family are those of a smooth tuple, the
doubles of each codimension are smooth families, and the graphs are their framed orthants.

## Main definitions

* `CobordismSingularities.Excision.familyGraph v j β`: the graph of a stratum of a part.

## Main results

* `CobordismSingularities.Excision.IsConfigMember.mem_memberStrata_iff`: the strata of a member.
* `CobordismSingularities.Excision.isStratum_familyGraph`: the graphs form strata.
* `CobordismSingularities.Excision.familyGraph_support`: they use the coordinates of the strata.
-/

open Bundle Set HigherBord
open Canon.Bordism (inclLinear projLinear projLinear_inclLinear)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

variable {n k l m : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k}

/-- A member has a value at each point of a part. -/
theorem exists_value_of_mem {P : Type} [TopologicalSpace P] {D : Canon.Bordism.FieldType n}
    {v : P → CobordismLow.FieldMember D m K} (hv : CobordismLow.IsFieldMemberFamily v) {s : P}
    {β : Fin m} {e : Canon.Bordism.Ambient n}
    (he : e ∈ (v s).base.part β) : ∃ w, (v s).value e = some w := by
  obtain ⟨w, -, hw⟩ := hv.exists_value
  exact ⟨w ⟨(e, s), mem_iUnion.2 ⟨β, he⟩⟩, (hw ⟨(e, s), mem_iUnion.2 ⟨β, he⟩⟩).1⟩

/-- **The strata of a member**: the points of the orthant of a double over the standard point of
the sphere, with their values. -/
theorem IsConfigMember.mem_memberStrata_iff (hk : k ≤ n) {μ : ConfigMember X m K}
    (h : IsConfigMember μ) {β : Fin m} {y : ℕ → ℝ} {t : Fin n → ℝ} {w : ConfigValue X} :
    ((y, t), w) ∈ memberStrata μ β ↔ (∀ q < k - codim w, 0 ≤ y q) ∧
      (placeCoord n (codim w) y, t) ∈ μ.base.part β ∧
      μ.value (placeCoord n (codim w) y, t) = some w := by
  constructor
  · rintro ⟨e, he, v, hv, heq⟩
    obtain rfl : w = v := congrArg Prod.snd heq
    obtain rfl : y = foldedCoord e.1 w :=
      congrArg (fun z : Canon.Bordism.Ambient n × ConfigValue X ↦ z.1.1) heq
    obtain rfl : t = e.2 :=
      congrArg (fun z : Canon.Bordism.Ambient n × ConfigValue X ↦ z.1.2) heq
    have hpos : ∀ q < k - codim w, 0 ≤ foldedCoord e.1 w q := fun q hq ↦ by
      simp [foldedCoord, fold, hq]
    refine ⟨hpos, h.invariant β e he w hv _
      (isStandIn_placeCoord ((codim_le w).trans hk) _) ?_⟩
    show fold (k - codim w) (coordPart n (placeCoord n (codim w) (foldedCoord e.1 w))) = _
    rw [coordPart_placeCoord]
    funext q
    simp only [foldedCoord, fold]
    split_ifs <;> simp
  · rintro ⟨hpos, he, hw⟩
    refine ⟨_, he, w, hw, Prod.ext (Prod.ext ?_ rfl) rfl⟩
    show y = fold (k - codim w) (coordPart n (placeCoord n (codim w) y))
    rw [coordPart_placeCoord]
    funext q
    simp only [fold]
    split_ifs with hq
    exacts [(abs_of_nonneg (hpos q hq)).symm, rfl]

/-- The graph of the stratum of codimension `j` of a part: over a point of the strata with value
`w`, the combinations of the vectors of `w`, with the label of `w`. -/
def familyGraph (v : ExtSimplex l → ConfigMember X m K) (j : Fin (k + 1)) (β : Fin m) :
    Set (X.Graph j l) :=
  {z | ∃ w : ConfigValue X, ((z.1.1.1, z.1.1.2.1), w) ∈ memberStrata (v z.1.1.2.2) β ∧
    w.1.ofTopology = ⟨j, z.2.proj.ofTopology⟩ ∧ z.1.2 = frameMap j w z.2.snd}

variable {b : ExtSimplex l → FamilyMember n m K}
  {v : ExtSimplex l → ConfigMember X m K} {q : StablePBordTuple n n m K l}

/-- The parts of a family with the manifolds of a tuple. -/
theorem mem_part_of_tuple_iff (hq : q.toFamily.member = b) {β : Fin m}
    {e : Canon.Bordism.Ambient n} {s : ExtSimplex l} :
    e ∈ (b s).part β ↔ (e.1, e.2, s) ∈ q.1.2 β := by
  rw [← congrFun hq s]
  rfl

/-- The points of the parts lie over the boxes of the tuple. -/
theorem mem_boxFamily_of_mem_part (hq : q.toFamily.member = b) {β : Fin m}
    {e : Canon.Bordism.Ambient n} {s : ExtSimplex l} (he : e ∈ (b s).part β) :
    (e.2, s) ∈ boxFamily q.1.1 := by
  obtain ⟨r, h⟩ := q.2.1
  obtain ⟨σ, hI, hM⟩ := h β
  have he' := (mem_part_of_tuple_iff hq).1 he
  rw [← hM] at he'
  obtain ⟨y, hy, hye⟩ := he'
  have h2 : y.2 = (e.2, s) := congrArg Prod.snd hye
  rw [← hI, ← h2]
  exact σ.subset_box y hy

/-- **The doubles in a smooth family of turnable manifolds**: if the points of the parts of a
smooth tuple are stand-ins, and those of codimension `j` may be turned over the sphere, the doubles
of codimension `j` are smooth families; a vector is vertical for one when its lift is tangent to
the member. -/
theorem exists_doubles_of_turn (hq : q.toFamily.member = b) {j : ℕ} (hj : j ≤ n)
    (htag : ∀ β s, ∀ e ∈ (b s).part β, ∃ i, IsStandIn n i e.1)
    (hturn : ∀ β s, ∀ e ∈ (b s).part β, IsStandIn n j e.1 → ∀ z, IsStandIn n j z →
      coordPart n z = coordPart n e.1 → (z, e.2) ∈ (b s).part β) :
    ∃ (R : ℕ) (τ : Fin m → PBordSimplex R (n - j) n K l), ∀ β, (τ β).I = q.1.1 ∧
      Total.toInf '' (τ β).M = {y | (placeCoord n j y.1, y.2.1) ∈ (b y.2.2).part β} ∧
      ∀ x ∈ (τ β).M, ∀ e : Canon.Bordism.Ambient n,
        (∃ u ∈ verticalSpace (τ β).M x, (extendZero R u.1, u.2) = e) ↔
          liftVector e ∈ Submodule.span ℝ (tangentConeAt ℝ (b x.2.2).union
            (placeCoord n j x.toInf.1, x.2.1)) := by
  obtain ⟨r, h⟩ := q.2.1
  choose σ hσI hσM using h
  have hdisj : Pairwise (Function.onFun Disjoint fun β ↦ (σ β).M) := fun β γ hne ↦
    Disjoint.of_image (f := Total.toInf) (by rw [hσM, hσM]; exact q.2.2 hne)
  obtain ⟨U, -, hUM⟩ := PBordSimplex.exists_iUnion q.1.1 σ hσI hdisj
  have hpart : ∀ β y, y ∈ Total.toInf '' (σ β).M ↔ (y.1, y.2.1) ∈ (b y.2.2).part β :=
    fun β y ↦ by rw [hσM, mem_part_of_tuple_iff hq]
  choose N τ hτI hτM hτV using fun β ↦ exists_pBordSimplex_double (σ β) hj
    (fun y hy ↦ htag β _ _ ((hpart β y).1 hy))
    fun y hy hyj z hz hzc ↦ (hpart β (z, y.2)).2 (hturn β _ _ ((hpart β y).1 hy) hyj z hz hzc)
  choose τ' hI' hM' hV' using fun β ↦
    Reduction.exists_pBordSimplex_pad (τ β) (Finset.le_sup (f := N) (Finset.mem_univ β))
  refine ⟨Finset.univ.sup N, τ', fun β ↦ ⟨(hI' β).trans ((hτI β).trans (hσI β)), ?_, ?_⟩⟩
  · have hpad : ∀ x : Total (N β) n l, Total.toInf ((Reduction.pad (N β) (Finset.univ.sup N) x.1,
        x.2) : Total (Finset.univ.sup N) n l) = x.toInf := fun x ↦
      Prod.ext (Reduction.extendZero_pad (Finset.le_sup (f := N) (Finset.mem_univ β)) x.1) rfl
    rw [hM' β, image_image, image_congr fun x _ ↦ hpad x, hτM β]
    exact Set.ext fun y ↦ hpart β (placeCoord n j y.1, y.2)
  · intro x hx e
    have hle := Finset.le_sup (f := N) (Finset.mem_univ β)
    obtain ⟨x₀, hx₀, rfl⟩ := (hM' β) ▸ hx
    have hinf : Total.toInf ((Reduction.pad (N β) (Finset.univ.sup N) x₀.1, x₀.2) :
        Total (Finset.univ.sup N) n l) = x₀.toInf :=
      Prod.ext (Reduction.extendZero_pad hle x₀.1) rfl
    rw [hinf]
    have hplace : (placeCoord n j x₀.toInf.1, x₀.toInf.2) ∈ Total.toInf '' (σ β).M :=
      (hτM β).subset ⟨x₀, hx₀, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hplace
    have hspan : Submodule.span ℝ (tangentConeAt ℝ (b x₀.2.2).union
        (placeCoord n j x₀.toInf.1, x₀.2.1)) =
          (verticalSpace (σ β).M y).map (inclLinear n r).toLinearMap := by
      have hU : y ∈ U.M := hUM ▸ mem_iUnion.2 ⟨β, hy⟩
      have h := paramTangent_paramIncl (N := r)
        (fun _ h _ hi ↦ eq_zero_of_mem_paramBundle (M := U.M) h hi) ((y.1, y.2.1), y.2.2)
      rw [paramIncl_preimage_paramBundle,
        span_tangentConeAt_eq_verticalSpace hU (U.submersion y hU), hUM,
        PBordSimplex.verticalSpace_iUnion q.1.1 σ hσI hdisj β y hy, ← hUM] at h
      refine Eq.trans ?_ h
      have h2 : y.2 = x₀.2 := congrArg Prod.snd hyx
      have hp : paramIncl r ((y.1, y.2.1), y.2.2) =
          ((placeCoord n j x₀.toInf.1, x₀.2.1), x₀.2.2) :=
        Prod.ext (Prod.ext (congrArg Prod.fst hyx :) (congrArg Prod.fst h2 :))
          (congrArg Prod.snd h2 :)
      rw [hp, paramTangent]
      congr 2
      ext e'
      show e' ∈ ⋃ γ, (b x₀.2.2).part γ ↔ (e'.1, e'.2, x₀.2.2) ∈ Total.toInf '' U.M
      rw [hUM, image_iUnion, mem_iUnion, mem_iUnion]
      exact exists_congr fun γ ↦ (hpart γ (e'.1, e'.2, x₀.2.2)).symm
    rw [hspan]
    have key := hτV β x₀ hx₀ y hy hyx e
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨u₀, hu₀, rfl⟩ := (Set.ext_iff.1 (hV' β x₀ hx₀) u).1 hu
      obtain ⟨w, hw, hwe⟩ := key.1 ⟨u₀, hu₀,
        Prod.ext (Reduction.extendZero_pad hle u₀.1).symm rfl⟩
      exact ⟨w, hw, (inclLinear_eq w).trans hwe⟩
    · rintro ⟨w, hw, hwe⟩
      obtain ⟨u₀, hu₀, rfl⟩ := key.2 ⟨w, hw, (inclLinear_eq w).symm.trans hwe⟩
      exact ⟨_, (Set.ext_iff.1 (hV' β x₀ hx₀) _).2 ⟨u₀, hu₀, rfl⟩,
        Prod.ext (Reduction.extendZero_pad hle u₀.1) rfl⟩

/-- **The doubles in a smooth family of configurations** are smooth families; a vector is
vertical for one when its lift is tangent to the member. -/
theorem exists_doubles (hk : k ≤ n) (hv : IsConfigFamily v)
    (hq : q.toFamily.member = fun s ↦ (v s).base) (j : Fin (k + 1)) :
    ∃ (R : ℕ) (τ : Fin m → PBordSimplex R (n - j) n K l), ∀ β, (τ β).I = q.1.1 ∧
      Total.toInf '' (τ β).M = {y | (placeCoord n j y.1, y.2.1) ∈ (v y.2.2).base.part β} ∧
      ∀ x ∈ (τ β).M, ∀ e : Canon.Bordism.Ambient n,
        (∃ u ∈ verticalSpace (τ β).M x, (extendZero R u.1, u.2) = e) ↔
          liftVector e ∈ Submodule.span ℝ (tangentConeAt ℝ (v x.2.2).base.union
            (placeCoord n j x.toInf.1, x.2.1)) := by
  refine exists_doubles_of_turn hq (show (j : ℕ) ≤ n by omega) (fun β s e he ↦
    let ⟨w, hw⟩ := exists_value_of_mem hv.fieldFamily he
    ⟨_, (hv.member s).standIn β _ he w hw⟩) fun β s e he hej z hz hzc ↦ ?_
  obtain ⟨w, hw⟩ := exists_value_of_mem hv.fieldFamily he
  have hc : (j : ℕ) = codim w :=
    Nat.cast_injective (R := ℝ) (hej.tag.symm.trans ((hv.member s).standIn β _ he w hw).tag)
  exact ((hv.member s).invariant β _ he w hw z (hc ▸ hz) (by simp only [foldedCoord, hzc])).1

/-- Placing is continuous on a space of positions. -/
theorem continuous_placeCoord_toInf {R j : ℕ} :
    Continuous fun x : Total R n l ↦
      (((placeCoord n j x.toInf.1, x.2.1), x.2.2) : Canon.Bordism.Ambient n × ExtSimplex l) := by
  refine ((continuous_pi fun p ↦ ?_).prodMk (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd)
  by_cases hp : p < n + 2
  · simp only [placeCoord, if_pos hp]
    exact continuous_const
  · simp only [placeCoord, if_neg hp, Total.toInf, extendZero]
    split_ifs with hpR
    exacts [(continuous_apply _).comp continuous_fst, continuous_const]

/-- **The graph of a stratum is the framed orthant of its double.** -/
theorem isFramedGraph_familyGraph (hk : k ≤ n) (hv : IsConfigFamily v) (j : Fin (k + 1))
    (β : Fin m) {R : ℕ} (τ : PBordSimplex R (n - j) n K l)
    (hM : Total.toInf '' τ.M = {y | (placeCoord n j y.1, y.2.1) ∈ (v y.2.2).base.part β})
    (hV : ∀ x ∈ τ.M, ∀ e : Canon.Bordism.Ambient n,
      (∃ u ∈ verticalSpace τ.M x, (extendZero R u.1, u.2) = e) ↔
        liftVector e ∈ Submodule.span ℝ (tangentConeAt ℝ (v x.2.2).base.union
          (placeCoord n j x.toInf.1, x.2.1))) :
    IsFramedGraph τ (k - j) (familyGraph v j β) := by
  let P := {x : Total R n l // x ∈ τ.M ∧ ∀ p : Fin R, (p : ℕ) < k - j → 0 ≤ x.1 p}
  have hmem : ∀ x : P, (placeCoord n j x.1.toInf.1, x.1.2.1) ∈ (v x.1.2.2).base.part β :=
    fun x ↦ hM.subset ⟨x.1, x.2.1, rfl⟩
  have hpos : ∀ x : P, ∀ p < k - (j : ℕ), 0 ≤ x.1.toInf.1 p := fun x p hp ↦ by
    show 0 ≤ extendZero R x.1.1 p
    simp only [extendZero]
    split_ifs with hpR
    exacts [x.2.2 ⟨p, hpR⟩ hp, le_rfl]
  obtain ⟨w₀, hw₀c, hw₀⟩ := hv.fieldFamily.exists_value
  let w : P → ConfigValue X := fun x ↦
    w₀ ⟨(_, x.1.2.2), mem_iUnion.2 ⟨β, hmem x⟩⟩
  have hwv : ∀ x : P, (v x.1.2.2).value (placeCoord n j x.1.toInf.1, x.1.2.1) = some (w x) :=
    fun x ↦ (hw₀ ⟨(_, x.1.2.2), mem_iUnion.2 ⟨β, hmem x⟩⟩).1
  have hwc : Continuous w := hw₀c.comp
    ((continuous_placeCoord_toInf.comp continuous_subtype_val).subtype_mk _)
  have hcodim : ∀ x : P, codim (w x) = j := fun x ↦ Nat.cast_injective (R := ℝ)
    (((hv.member _).standIn β _ (hmem x) _ (hwv x)).tag.symm.trans (by simp [placeCoord]))
  have hlab : ∀ x : P, ∃ a : X.Label j, (w x).1.ofTopology = ⟨j, a⟩ := fun x ↦ by
    obtain ⟨i, a, hia⟩ : ∃ i a, (w x).1.ofTopology = ⟨i, a⟩ := ⟨_, _, rfl⟩
    obtain rfl : i = j := Fin.ext ((congrArg (fun s : Σ j, X.Label j ↦ (s.1 : ℕ)) hia).symm.trans
      (hcodim x))
    exact ⟨a, hia⟩
  choose a ha using hlab
  let lab : P → WithDiscreteTopology (X.Label j) := fun x ↦ WithTopology.toTopology ⊥ (a x)
  have hlabc : Continuous lab := continuous_iff_continuousAt.2 fun x ↦
    continuousAt_const.congr ((show ∀ᶠ y in 𝓝 x, (w y).1 = (w x).1 from
      (continuous_fst.comp hwc).continuousAt.preimage_mem_nhds
        ((isOpen_discrete {(w x).1}).mem_nhds rfl)).mono fun y hy ↦
        congrArg (WithTopology.toTopology ⊥) (eq_of_heq (Sigma.mk.inj_iff.1
          ((ha x).symm.trans ((congrArg WithTopology.ofTopology hy.symm).trans (ha y)))).2))
  -- the frames
  have hfr : ∀ x : P, Function.Injective (frameMap j (w x)) ∧
      ∀ c, ∃ u ∈ verticalSpace τ.M x.1, inclLinear n R u = frameMap j (w x) c := fun x ↦ by
    obtain ⟨hli, hd⟩ := (hv.member _).frame β _ (hmem x) _ (hwv x) (by
      rw [hcodim x, coordPart_placeCoord]
      exact hpos x)
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun c ↦ ?_⟩
    · rw [frameMap_apply] at hc
      refine PiLp.ext (Fintype.linearIndependent_iff.1
        (hli.comp (Fin.cast (by rw [hcodim x])) (Fin.cast_injective _)) _ hc)
    · obtain ⟨u, hu, hue⟩ := (hV x.1 x.2.1 (frameMap j (w x) c)).2 (by
        have hm : ∀ e : Canon.Bordism.Ambient n, liftVector e = liftLinear n e := fun _ ↦ rfl
        simp only [hm, frameMap_apply, map_sum, map_smul]
        exact Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (hd _).1)
      exact ⟨u, hu, (inclLinear_eq u).trans hue⟩
  let A : P → EuclideanSpace ℝ (Fin (n - (j : ℕ))) →L[ℝ] (Fin R → ℝ) × (Fin n → ℝ) := fun x ↦
    (projLinear n R).comp (frameMap j (w x))
  have hA : ∀ x c, A x c ∈ verticalSpace τ.M x.1 ∧
      inclLinear n R (A x c) = frameMap j (w x) c := fun x c ↦ by
    obtain ⟨u, hu, hue⟩ := (hfr x).2 c
    have : A x c = u := by
      show projLinear n R (frameMap j (w x) c) = u
      rw [← hue, projLinear_inclLinear]
    exact this ▸ ⟨hu, hue⟩
  have hAinj : ∀ x, Function.Injective (A x) := fun x c c' h ↦ (hfr x).1 <| by
    rw [← (hA x c).2, h, (hA x c').2]
  have hfd : ∀ x : P, FiniteDimensional ℝ (verticalSpace τ.M x.1) := fun _ ↦ inferInstance
  have hiso : ∀ x : P, ∃ e : verticalSpace τ.M x.1 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n - (j : ℕ))),
      ∀ u, A x (e u) = u.1 := fun x ↦ by
    let ψ : EuclideanSpace ℝ (Fin (n - (j : ℕ))) →ₗ[ℝ] verticalSpace τ.M x.1 :=
      (A x).toLinearMap.codRestrict _ fun c ↦ (hA x c).1
    let e := LinearMap.linearEquivOfInjective ψ
      (fun c c' h ↦ hAinj x (congrArg Subtype.val h))
      (by rw [finrank_euclideanSpace_fin, τ.finrank_verticalSpace x.2.1])
    refine ⟨e.symm, fun u ↦ ?_⟩
    have h := congrArg Subtype.val (e.apply_symm_apply u)
    rwa [show (e (e.symm u) : (Fin R → ℝ) × (Fin n → ℝ)) = A x (e.symm u) from rfl] at h
  choose e he using hiso
  let prj : cornerBundle τ.M (k - j) → P := fun p ↦ ⟨p.1.1, p.2.1.1, p.2.2⟩
  have hprj : Continuous prj :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  let c : cornerBundle τ.M (k - j) → EuclideanSpace ℝ (Fin (n - (j : ℕ))) := fun p ↦
    e (prj p) ⟨p.1.2, p.2.1.2⟩
  have hc : Continuous c := by
    refine EmbeddedFamily.continuous_of_injective_apply (A := fun p ↦ A (prj p))
      (u := fun p ↦ p.1.2) ?_ (continuous_snd.comp continuous_subtype_val)
      (fun p ↦ hAinj _) fun p ↦ he (prj p) _
    have hsum : (fun p ↦ A (prj p)) = fun p ↦ ∑ d : Fin (n - (j : ℕ)),
        ContinuousLinearMap.smulRightL ℝ _ _ (EuclideanSpace.proj d : _ →L[ℝ] ℝ)
          (projLinear n R ((w (prj p)).2 (d.castLE (Nat.sub_le _ _)))) :=
      funext fun p ↦ ContinuousLinearMap.ext fun c ↦ by simp [A, frameMap]
    rw [hsum]
    exact continuous_finsetSum _ fun d _ ↦ (ContinuousLinearMap.continuous _).comp
      ((projLinear n R).continuous.comp ((continuous_apply _).comp
        (continuous_snd.comp (hwc.comp hprj))))
  refine ⟨fun p ↦ ⟨lab (prj p), c p⟩, ?_, fun x hx hx' ↦ ?_, Set.ext fun z ↦ ?_⟩
  · exact (Bundle.Trivial.isInducing_toProd _ _).continuous_iff.2
      (((hlabc.comp hprj).prodMk hc).congr fun _ ↦ rfl)
  · refine ⟨lab ⟨x, hx, hx'⟩, e ⟨x, hx, hx'⟩, fun p hp ↦ ?_⟩
    obtain ⟨⟨y, u⟩, hyu⟩ := p
    obtain rfl : y = x := hp
    rfl
  constructor
  · rintro ⟨u, hu, hlabz, hvec⟩
    obtain ⟨⟨⟨⟨y, t, s⟩, d⟩, ⟨b, cb⟩⟩, rfl⟩ :
        ∃ z' : X.Graph j l, z' = z := ⟨z, rfl⟩
    have hju : codim u = (j : ℕ) :=
      congrArg (fun i : Σ j, X.Label j ↦ (i.1 : ℕ)) hlabz
    obtain ⟨hypos, hym, hyv⟩ := ((hv.member s).mem_memberStrata_iff hk).1 hu
    rw [hju] at hypos hym hyv
    obtain ⟨x, hx, hxy⟩ : ((y, t, s) : TotalInf n l) ∈ Total.toInf '' τ.M := by
      rw [hM]
      exact hym
    have hx' : ∀ p : Fin R, (p : ℕ) < k - j → 0 ≤ x.1 p := fun p hp ↦ by
      have : x.toInf.1 p = x.1 p := dif_pos p.2
      rw [← this, hxy]
      exact hypos p hp
    let x' : P := ⟨x, hx, hx'⟩
    have hwu : w x' = u := by
      refine Option.some_injective _ ((hwv x').symm.trans (Eq.trans ?_ hyv))
      show (v x.2.2).value (placeCoord n j x.toInf.1, x.2.1) = _
      rw [show x.2 = (t, s) from congrArg Prod.snd hxy, hxy]
    have hd : d = frameMap j (w x') cb := by rw [hwu]; exact hvec
    refine ⟨⟨(x, A x' cb), ⟨hx, (hA x' cb).1⟩, hx'⟩, ?_⟩
    refine Prod.ext (Prod.ext hxy ?_) (TotalSpace.ext ?_ (heq_of_eq ?_))
    · exact (inclLinear_eq _).symm.trans ((hA x' cb).2.trans hd.symm)
    · refine congrArg (WithTopology.toTopology ⊥) (eq_of_heq (Sigma.mk.inj_iff.1 ?_).2) (a₁ := a x')
      exact (ha x').symm.trans ((congrArg (fun u : ConfigValue X ↦ u.1.ofTopology) hwu).trans hlabz)
    · exact hAinj x' (he x' _)
  · rintro ⟨p, rfl⟩
    let x := prj p
    refine ⟨w x, ((hv.member _).mem_memberStrata_iff hk).2 ?_, ha x, ?_⟩
    · rw [hcodim x]
      exact ⟨hpos x, hmem x, hwv x⟩
    · refine (inclLinear_eq p.1.2).symm.trans (Eq.trans ?_ (hA x (c p)).2)
      exact congrArg (inclLinear n R) (he x ⟨p.1.2, p.2.1.2⟩).symm

/-- **The graphs of a smooth family of configurations form strata.** -/
theorem isStratum_familyGraph (hk : k ≤ n) (hv : IsConfigFamily v)
    (hq : q.toFamily.member = fun s ↦ (v s).base) (j : Fin (k + 1)) :
    IsStratum (k - (j : ℕ)) q.1.1 (familyGraph v j) := by
  obtain ⟨R, τ, hτ⟩ := exists_doubles hk hv hq j
  refine ⟨R, τ, fun β γ hne ↦ Disjoint.of_image (f := Total.toInf) ?_,
    fun β ↦ ⟨(hτ β).1, ?_, isFramedGraph_familyGraph hk hv j β (τ β) (hτ β).2.1 (hτ β).2.2⟩⟩
  · rw [(hτ β).2.1, (hτ γ).2.1]
    refine Set.disjoint_left.2 fun y hy hy' ↦ ?_
    exact Set.disjoint_left.1 (q.2.2 hne) ((mem_part_of_tuple_iff hq).1 hy)
      ((mem_part_of_tuple_iff hq).1 hy')
  · intro x hx p hp
    have hmem : (placeCoord n j x.toInf.1, x.2.1) ∈ (v x.2.2).base.part β :=
      (hτ β).2.1.subset ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := exists_value_of_mem hv.fieldFamily hmem
    have hc : codim w = j := Nat.cast_injective (R := ℝ)
      (((hv.member _).standIn β _ hmem w hw).tag.symm.trans (by simp [placeCoord]))
    let y : Total R n l := (Function.update x.1 p (-(x.1 p)), x.2)
    have hfold : fold (k - j) y.toInf.1 = fold (k - j) x.toInf.1 := funext fun i ↦ by
      rcases eq_or_ne i p with rfl | hi
      · simp [fold, hp, y, Total.toInf, extendZero]
      · have : y.toInf.1 i = x.toInf.1 i := by
          show extendZero R _ i = extendZero R _ i
          simp only [extendZero]
          split_ifs with hiR
          · exact Function.update_of_ne (fun h ↦ hi (congrArg Fin.val h)) _ _
          · rfl
        simp only [fold, this]
    have hmem' := ((hv.member _).invariant β _ hmem w hw (placeCoord n j y.toInf.1)
      (hc ▸ isStandIn_placeCoord (show (j : ℕ) ≤ n by omega) _) (by
        show fold (k - codim w) _ = fold (k - codim w) _
        rw [hc, coordPart_placeCoord, coordPart_placeCoord, hfold])).1
    obtain ⟨y', hy', he⟩ : y.toInf ∈ Total.toInf '' (τ β).M := by
      rw [(hτ β).2.1]
      exact hmem'
    obtain rfl : y' = y := Total.toInf_injective he
    exact hy'

/-- **The graphs use only the coordinates of their strata.** -/
theorem familyGraph_support (hk : k ≤ n) (hv : IsConfigFamily v)
    (hq : q.toFamily.member = fun s ↦ (v s).base) (j : Fin (k + 1)) (β : Fin m)
    {z : X.Graph j l} (hz : z ∈ familyGraph v j β) {p : ℕ}
    (hp : p ∉ stratumCoords k (j : ℕ)) : z.1.1.1 p = 0 ∧ z.1.2.1 p = 0 := by
  obtain ⟨R, τ, hτ⟩ := exists_doubles hk hv hq j
  obtain ⟨hI, hM, hV⟩ := hτ β
  obtain ⟨F, -, -, hG⟩ := isFramedGraph_familyGraph hk hv j β (τ β) hM hV
  rw [hG] at hz
  obtain ⟨c, rfl⟩ := hz
  have hzero : ∀ x ∈ (τ β).M, x.toInf.1 p = 0 := fun x hx ↦ by
    have hmem : (placeCoord n j x.toInf.1, x.2.1) ∈ (v x.2.2).base.part β :=
      hM.subset ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := exists_value_of_mem hv.fieldFamily hmem
    have hc : codim w = j := Nat.cast_injective (R := ℝ)
      (((hv.member _).standIn β _ hmem w hw).tag.symm.trans (by simp [placeCoord]))
    simpa [coordPart_placeCoord] using (hv.member _).support β _ hmem w hw p (hc ▸ hp)
  refine ⟨hzero _ c.2.1.1, ?_⟩
  show extendZero R c.1.2.1 p = 0
  by_cases hpR : p < R
  · simp only [extendZero, dif_pos hpR]
    exact map_eq_zero_of_mem_tangentSpace ((τ β).submersion _ c.2.1.1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin R ↦ ℝ) ⟨p, hpR⟩).comp
        (ContinuousLinearMap.fst ℝ (Fin R → ℝ) _))
      (by
        rintro _ ⟨x, hx, rfl⟩
        have h := (hzero x hx).trans (hzero _ c.2.1.1).symm
        simpa [Total.toInf, extendZero, hpR, Total.toAmbient] using h)
      c.2.1.2
  · exact dif_neg hpR

end CobordismSingularities.Excision
