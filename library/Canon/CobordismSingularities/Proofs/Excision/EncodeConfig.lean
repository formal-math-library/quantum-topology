import Canon.CobordismSingularities.Proofs.Excision.Comparison.Configurations
import Canon.CobordismSingularities.Proofs.Excision.ConeFrames
import Canon.CobordismSingularities.Proofs.Excision.Encode

/-!
# Encoded bordisms with singularities are configurations

The stand-ins, the mirror symmetry, the supports and the frames are those of the doubles; the
collars of the strata become exact collars of the configuration.  So the members of a tuple over
an extended simplex form a family of configurations, which determines the tuple.

## Main definitions

* `CobordismSingularities.Excision.encodeConfig X hk hlink`: the encoding, into configurations.

## Main results

* `CobordismSingularities.Excision.mem_strata_encodeFields`: the folded points with values of an
  encoded bordism are the points of its graphs with their frames.
* `CobordismSingularities.Excision.isConfigFamily_encMembers`, `encMembers_injective`: the
  members of a tuple form a family of configurations, and determine it.
* `CobordismSingularities.Excision.isConfig_encodeFields`: encoded bordisms are configurations.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherBord
open CobordismLow
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

open Collar (place)

variable {n k l m r j c : ℕ} {L : Type} {K : Fin n → ℕ} {a : SimplexCategory}
  {X : SingularityShape n k}

/-- The codimension of a value with a given label. -/
theorem codim_eq {v : ConfigValue X} {j : Fin (k + 1)} {x : X.Label j}
    (h : v.1.ofTopology = ⟨j, x⟩) : codim v = (j : ℕ) :=
  congrArg (fun s : Σ j, X.Label j ↦ (s.1 : ℕ)) h

/-- A point of the orthant is its own folded point. -/
theorem fold_eq_self {x : ℕ → ℝ} (hx : ∀ p < c, 0 ≤ x p) : fold c x = x :=
  funext fun p ↦ by
    simp only [fold]
    split_ifs with hp
    exacts [abs_of_nonneg (hx p hp), rfl]

/-- A point of a graph is in the orthant. -/
theorem nonneg_of_mem_graphPoints {σ : PBordSimplex r (n - j) n K l}
    {G : Set (StratumGraph n j L l)} (hG : IsFramedGraph σ c G) {q : TotalInf n l}
    (hq : q ∈ graphPoints G) : ∀ p < c, 0 ≤ q.1 p := by
  rw [graphPoints_eq hG] at hq
  obtain ⟨x, ⟨-, hpos⟩, rfl⟩ := hq
  intro p hp
  show 0 ≤ extendZero r x.1 p
  simp only [extendZero]
  split_ifs with hpr
  exacts [hpos ⟨p, hpr⟩ hp, le_rfl]

/-- **Vertical vectors of a double are tangent to the encoded manifolds.**  At a point with a
stand-in over a point of the double of a stratum, the lift of a vertical vector of the double is
tangent to the manifolds of the tuple. -/
theorem liftVector_mem_paramTangent {A : Type*} {W : Fin (k + 1) → Type*}
    {G : ∀ j : Fin (k + 1), Fin m → Set ((TotalInf n l × A) × W j)}
    (t : StablePBordTuple n n m K l) (ht : ∀ β, t.1.2 β = encSet fun j ↦ G j β) {j : Fin (k + 1)}
    (hjn : (j : ℕ) ≤ n) (τ : PBordSimplex r (n - (j : ℕ)) n K l)
    (hτ : Total.toInf '' τ.M = foldPre (k - j) (graphPoints (⋃ β, G j β))) {y : Total r n l}
    (hy : y ∈ τ.M) {q : Canon.Bordism.Ambient n × ExtSimplex l} (hst : IsStandIn n j q.1.1)
    (hyq : y.toInf = (coordPart n q.1.1, q.1.2, q.2)) {w : (Fin r → ℝ) × (Fin n → ℝ)}
    (hw : w ∈ verticalSpace τ.M y) :
    liftVector ((extendZero r w.1, w.2) : Canon.Bordism.Ambient n) ∈
      paramTangent t.toFamily.total q := by
  obtain ⟨τ', -, hM, hV⟩ := exists_pBordSimplex_standIn (n := n) hjn τ
  let b : Total ((j : ℕ) + 2) 0 0 := (fun i ↦ q.1.1 i, fun i ↦ i.elim0, ExtSimplex.vertex 0)
  have hb : b ∈ (standInPiece (j : ℕ)).M :=
    ⟨hst.tag, (Finset.sum_range fun i ↦ q.1.1 (i + 1) ^ 2).symm.trans hst.sphere⟩
  let x : Total (n + 2 + r + 1) n l :=
    (place (doubleSlot n r) r _ y.1 + place (standInSlot n r) (j + 2) _ b.1, y.2)
  have hx : x.toInf = (q.1.1, q.1.2, q.2) := by
    refine Prod.ext (funext fun s ↦ (extendZero_place_slot hjn y.1 b.1 s).trans ?_)
      (congrArg Prod.snd hyq :)
    split_ifs with hs
    · simp only [extendZero]
      split_ifs with hs'
      · rfl
      · exact (hst.rest s (by omega) hs).symm
    · refine (congrFun (congrArg Prod.fst hyq) (s - (n + 2))).trans ?_
      show q.1.1 (n + 2 + (s - (n + 2))) = q.1.1 s
      rw [Nat.add_sub_cancel' (by omega)]
  have hxM : x ∈ τ'.M := by
    have : x.toInf ∈ Total.toInf '' τ'.M := by
      rw [hM, hx]
      exact ⟨hst, y, hy, hyq⟩
    obtain ⟨x', hx', he⟩ := this
    exact Total.toInf_injective he ▸ hx'
  have hvert : ((place (doubleSlot n r) r _ w.1 +
      place (standInSlot n r) (j + 2) (n + 2 + r + 1) 0, w.2) :
        (Fin (n + 2 + r + 1) → ℝ) × (Fin n → ℝ)) ∈ verticalSpace τ'.M x :=
    (hV y hy b hb _).2 ⟨w, hw, 0, Submodule.zero_mem _, rfl⟩
  have hev : ∀ᶠ q' in 𝓝 q, q' ∈ t.toFamily.total ↔
      q' ∈ paramBundle (Total.toInf '' τ'.M) := by
    have hopen : IsOpen ((fun q' : Canon.Bordism.Ambient n × ExtSimplex l ↦
        |q'.1.1 0 - ((j : ℕ) : ℝ)|) ⁻¹' Iio 1) :=
      isOpen_Iio.preimage (((continuous_apply 0).comp (continuous_fst.comp continuous_fst)).sub
        continuous_const).abs
    filter_upwards [hopen.mem_nhds (show |q.1.1 0 - ((j : ℕ) : ℝ)| < 1 by
      rw [hst.tag, sub_self, abs_zero]; exact one_pos)] with q' hq'
    replace hq' : |q'.1.1 0 - ((j : ℕ) : ℝ)| < 1 := hq'
    show (q' ∈ ⋃ β, paramBundle (t.1.2 β)) ↔
      (q'.1.1, q'.1.2, q'.2) ∈ Total.toInf '' τ'.M
    rw [hM, hτ, mem_iUnion]
    simp only [ht]
    show (∃ β, (q'.1.1, q'.1.2, q'.2) ∈ encSet fun j ↦ G j β) ↔
      IsStandIn n j q'.1.1 ∧ _ ∈ graphPoints (⋃ β, G j β)
    simp only [graphPoints_iUnion, mem_iUnion]
    constructor
    · rintro ⟨β, hβ⟩
      obtain ⟨j', hj', z, hz, hzq⟩ := mem_encSet.1 hβ
      obtain rfl : j' = j := by
        rw [hj'.tag, abs_sub_lt_iff] at hq'
        have h1 : ((j' : ℕ) : ℝ) < ((j : ℕ) : ℝ) + 1 := by linarith [hq'.1]
        have h2 : ((j : ℕ) : ℝ) < ((j' : ℕ) : ℝ) + 1 := by linarith [hq'.2]
        norm_cast at h1 h2
        exact Fin.ext (by omega)
      exact ⟨hj', β, z, hz, hzq⟩
    · rintro ⟨hj', β, z, hz, hzq⟩
      exact ⟨β, mem_encSet.2 ⟨j, hj', z, hz, hzq⟩⟩
  have hq : paramIncl (n + 2 + r + 1) ((x.1, x.2.1), x.2.2) = q :=
    Prod.ext (Prod.ext (congrArg Prod.fst hx : extendZero _ x.1 = q.1.1)
      (congrArg (fun y : TotalInf n l ↦ y.2.1) hx :))
      (congrArg (fun y : TotalInf n l ↦ y.2.2) hx :)
  have heq : paramTangent t.toFamily.total q =
      paramTangent (paramBundle (Total.toInf '' τ'.M)) q := by
    have h := (Continuous.prodMk_left (X := Canon.Bordism.Ambient n) q.2).continuousAt.eventually
      hev
    unfold paramTangent
    congr 1
    exact tangentConeAt_congr
      (nhdsWithin_eq_iff_eventuallyEq.2 (Filter.eventuallyEq_set.2 (h.mono fun _ he ↦ he)))
  rw [heq, ← hq, paramTangent_paramIncl (fun _ h _ hi ↦ eq_zero_of_mem_paramBundle h hi),
    paramIncl_preimage_paramBundle]
  refine ⟨_, (span_tangentConeAt_eq_verticalSpace hxM (τ'.submersion x hxM)).ge hvert, ?_⟩
  refine (inclLinear_eq _).trans (Prod.ext (funext fun s ↦ ?_) ?_)
  · refine (extendZero_place_slot hjn _ _ s).trans ?_
    show _ = if s < n + 2 then 0 else extendZero r w.1 (s - (n + 2))
    split_ifs with hs
    · simp [extendZero]
    · rfl
  · rfl


/-- **The frame at a point of the orthant is tangent to the encoded manifolds.** -/
theorem linearIndependent_and_liftVector_mem (hk : k ≤ n) (p : X.Tuple m K l) {j : Fin (k + 1)}
    (q : Canon.Bordism.Ambient n × ExtSimplex l) (hst : IsStandIn n j q.1.1)
    (hpos : ∀ d < k - (j : ℕ), 0 ≤ coordPart n q.1.1 d)
    {v : WithDiscreteTopology (X.Label j) × (Fin n → Canon.Bordism.Ambient n)}
    (hfr : IsFrameAt (⋃ β, p.1.2 j β) (coordPart n q.1.1, q.1.2, q.2) v) :
    LinearIndependent ℝ (fun d : Fin (n - (j : ℕ)) ↦ v.2 (d.castLE (Nat.sub_le _ _))) ∧
      ∀ d, liftVector (v.2 d) ∈ paramTangent (encodeTuple hk p).toFamily.total q := by
  obtain ⟨r, τ, -, hsym, hG⟩ := exists_double (p.2.1 j)
  obtain ⟨y, hy, hyq⟩ : (coordPart n q.1.1, q.1.2, q.2) ∈ Total.toInf '' τ.M := by
    rw [toInf_image_eq_foldPre hsym hG]
    obtain ⟨z, hz, hzq, -⟩ := hfr.1
    exact ⟨z, hz, hzq.trans (Prod.ext (fold_eq_self hpos).symm rfl)⟩
  obtain ⟨v', -, hv', hw⟩ := exists_frames hsym hG
  have hfold : foldPoint (k - j) y = y := Total.toInf_injective (by
    rw [toInf_foldPoint, hyq]
    exact Prod.ext (fold_eq_self hpos) rfl)
  obtain rfl : v' ⟨y, hy⟩ = v := by
    have h := hv' ⟨y, hy⟩
    rw [hfold, hyq] at h
    exact h.unique hG hfr
  obtain ⟨w, hwli, hwv⟩ := hw ⟨y, hy⟩
  let T : verticalSpace τ.M (foldPoint (k - j) y) →ₗ[ℝ] Canon.Bordism.Ambient n :=
    (Canon.Bordism.inclLinear n r).toLinearMap ∘ₗ (verticalSpace τ.M _).subtype
  have hTv : ∀ d : Fin (n - (j : ℕ)),
      (v' ⟨y, hy⟩).2 (d.castLE (Nat.sub_le _ _)) = T (w d) := fun d ↦
    ((hwv d (lt_of_lt_of_le d.2 (Nat.sub_le _ _))).trans (inclLinear_eq (w d).1).symm :)
  refine ⟨?_, fun d ↦ ?_⟩
  · rw [show (fun d : Fin (n - (j : ℕ)) ↦ (v' ⟨y, hy⟩).2 (d.castLE (Nat.sub_le _ _))) = T ∘ w
      from funext hTv]
    refine hwli.map' T (LinearMap.ker_eq_bot.2 fun x x' h ↦ Subtype.ext ?_)
    have h' := congrArg (Canon.Bordism.projLinear n r) h
    simpa [T, Canon.Bordism.projLinear_inclLinear] using h'
  have hzero : liftVector (0 : Canon.Bordism.Ambient n) = 0 := Prod.ext (funext fun p ↦ by
    simp [liftVector]) rfl
  by_cases hd : (d : ℕ) < n - (j : ℕ)
  swap
  · have h0 := hfr.2 d
    rw [dif_neg hd] at h0
    rw [h0, hzero]
    exact Submodule.zero_mem _
  have hj : (j : ℕ) ≤ n := by omega
  rw [hwv ⟨d, hd⟩ d.2]
  exact liftVector_mem_paramTangent (G := fun j β ↦ p.1.2 j β) (encodeTuple hk p) (fun _ ↦ rfl) hj τ
    (toInf_image_eq_foldPre hsym hG) hy hst hyq
    ((congrArg (fun z ↦ _ ∈ verticalSpace τ.M z) hfold).mp (w ⟨d, hd⟩).2)

/-- At a point of a part of an encoded member, its stratum and the frame in that part. -/
theorem exists_isFrameAt_of_mem_part (hk : k ≤ n) (p : X.Tuple m K l) {s : ExtSimplex l}
    {β : Fin m} {e : Canon.Bordism.Ambient n} (he : e ∈ (encMembers hk p s).base.part β)
    {v : ConfigValue X} (hv : (encMembers hk p s).value e = some v) :
    ∃ (j : Fin (k + 1)) (x : X.Label j), v.1.ofTopology = ⟨j, x⟩ ∧ IsStandIn n j e.1 ∧
      IsFrameAt (p.1.2 j β) (fold (k - j) (coordPart n e.1), e.2, s)
        (WithTopology.toTopology ⊥ x, v.2) := by
  have hq : (e, s) ∈ (encodeTuple hk p).toFamily.part β := he
  have htot : (e, s) ∈ (encodeTuple hk p).toFamily.total := mem_iUnion.2 ⟨β, hq⟩
  rw [encMembers_value hk p htot] at hv
  obtain rfl := Option.some_injective _ hv
  obtain ⟨j, x, hv, hst, hfr⟩ := isEncodedValue_encodeValue hk p ⟨(e, s), htot⟩
  obtain ⟨j', hj', z, hz, hzq⟩ := mem_encSet.1 (hq :)
  obtain rfl : j' = j := hj'.fin_eq hst
  obtain ⟨rτ, τ, -, -, hG⟩ := exists_double (p.2.1 j')
  obtain ⟨r, σ, -, hσ⟩ := p.2.1 j'
  obtain ⟨v, hv'⟩ := exists_isFrameAt (hσ β).2.1 (hσ β).2.2 hz
  rw [hzq] at hv'
  refine ⟨j', x, hv, hst, ?_⟩
  exact ((hv'.mono (subset_iUnion (fun β ↦ p.1.2 j' β) β)).unique hG hfr : v = _) ▸ hv'

/-- A point with a stand-in over a point of a graph with a frame is a point of the member with
this label and frame as value. -/
theorem mem_part_and_value_eq (hk : k ≤ n) (p : X.Tuple m K l) {s : ExtSimplex l} {β : Fin m}
    {y : ℕ → ℝ} {t : Fin n → ℝ} {v : ConfigValue X} {j : Fin (k + 1)} {x : X.Label j}
    (hv : v.1.ofTopology = ⟨j, x⟩) (hy : IsStandIn n j y)
    (hfr : IsFrameAt (p.1.2 j β) (fold (k - j) (coordPart n y), t, s)
      (WithTopology.toTopology ⊥ x, v.2)) :
    (y, t) ∈ (encMembers hk p s).base.part β ∧ (encMembers hk p s).value (y, t) = some v := by
  obtain ⟨z, hz, hzq, -⟩ := hfr.1
  have hmem : (((y, t) : Canon.Bordism.Ambient n), s) ∈ (encodeTuple hk p).toFamily.part β :=
    (mem_encSet.2 ⟨j, hy, z, hz, hzq⟩ : (y, t, s) ∈ encSet fun j ↦ p.1.2 j β)
  refine ⟨hmem, (encMembers_value hk p (mem_iUnion.2 ⟨β, hmem⟩)).trans (congrArg some ?_)⟩
  exact encodeValue_eq hk p _
    ⟨j, x, hv, hy, hfr.mono (subset_iUnion (fun β ↦ p.1.2 j β) β)⟩

/-- **The strata of an encoded member**: the points of the graphs over its parameter with their
frames. -/
theorem mem_memberStrata_encMembers (hk : k ≤ n) (p : X.Tuple m K l) (s : ExtSimplex l)
    (β : Fin m) (z : Canon.Bordism.Ambient n × ConfigValue X) :
    z ∈ memberStrata (encMembers hk p s) β ↔ ∃ (j : Fin (k + 1)) (x : X.Label j),
      z.2.1.ofTopology = ⟨j, x⟩ ∧
      IsFrameAt (p.1.2 j β) (z.1.1, z.1.2, s) (WithTopology.toTopology ⊥ x, z.2.2) := by
  constructor
  · rintro ⟨e, he, v, hv, rfl⟩
    obtain ⟨j, x, hvj, -, hfr⟩ := exists_isFrameAt_of_mem_part hk p he hv
    refine ⟨j, x, hvj, ?_⟩
    show IsFrameAt _ (fold (k - codim v) (coordPart n e.1), _, _) _
    rw [codim_eq hvj]
    exact hfr
  · rintro ⟨j, x, hv, hfr⟩
    obtain ⟨⟨u, t⟩, v⟩ := z
    obtain ⟨r, σ, -, hσ⟩ := p.2.1 j
    obtain ⟨z₀, hz₀, hz₀q, -⟩ := hfr.1
    have hfold : fold (k - j) u = u :=
      fold_eq_self (nonneg_of_mem_graphPoints (hσ β).2.2 ⟨z₀, hz₀, hz₀q⟩)
    let y : ℕ → ℝ := fun i ↦ if i = 0 then ((j : ℕ) : ℝ) else
      if i = 1 then 1 else if i < n + 2 then 0 else u (i - (n + 2))
    have hst : IsStandIn n j y := ⟨rfl, by
      rw [Finset.sum_eq_single 0 (fun i hir hi ↦ ?_) (by simp)]
      · simp [y]
      · have := Finset.mem_range.1 hir
        simp [y, show i ≠ 0 from hi, show i < n + 1 by omega],
      fun i hi hi' ↦ by simp [y, show i ≠ 0 by omega, show i ≠ 1 by omega, hi']⟩
    have hy : coordPart n y = u := funext fun i ↦ by
      simp [coordPart, y, show n + 2 + i ≠ 1 by omega]
    obtain ⟨h₁, h₂⟩ := mem_part_and_value_eq hk p (β := β) (s := s) (t := t) hv hst (by
      rw [hy, hfold]
      exact hfr)
    refine ⟨(y, t), h₁, v, h₂, ?_⟩
    show ((u, t), v) = ((fold (k - codim v) (coordPart n y), t), v)
    rw [codim_eq hv, hy, hfold]

/-- An encoded member satisfies the conditions of a configuration. -/
theorem isConfigMember_encMembers (hk : k ≤ n) (p : X.Tuple m K l) (s : ExtSimplex l) :
    IsConfigMember (encMembers hk p s) := by
  refine ⟨fun β e he v hv ↦ ?_, fun β e he v hv y hy hfold ↦ ?_, fun β e he v hv q hq ↦ ?_,
    fun β e he v hv hpos ↦ ?_⟩
  · obtain ⟨j, x, hvj, hst, -⟩ := exists_isFrameAt_of_mem_part hk p he hv
    rw [codim_eq hvj]
    exact hst
  · obtain ⟨j, x, hvj, -, hfr⟩ := exists_isFrameAt_of_mem_part hk p he hv
    simp only [foldedCoord, codim_eq hvj] at hy hfold
    rw [← hfold] at hfr
    exact mem_part_and_value_eq hk p hvj hy hfr
  · obtain ⟨j, x, hvj, -, hfr⟩ := exists_isFrameAt_of_mem_part hk p he hv
    simp only [codim_eq hvj] at hq
    obtain ⟨z, hz, hzq, -⟩ := hfr.1
    have h0 := (p.2.2.1 j β z hz q hq).1
    rw [hzq] at h0
    simp only [fold] at h0
    have hq' : ¬q < k - (j : ℕ) := fun h ↦ hq (Or.inl h)
    rwa [if_neg hq'] at h0
  · obtain ⟨j, x, hvj, hst, hfr⟩ := exists_isFrameAt_of_mem_part hk p he hv
    simp only [codim_eq hvj] at hpos
    rw [fold_eq_self hpos] at hfr
    obtain ⟨hli, hvec⟩ := linearIndependent_and_liftVector_mem hk p (e, s) hst hpos
      (hfr.mono (subset_iUnion (fun β ↦ p.1.2 j β) β))
    rw [codim_eq hvj]
    refine ⟨hli, fun d ↦ ⟨?_, fun hd ↦ ?_⟩⟩
    · have h := hvec d
      rw [(encodeTuple hk p).toFamily.paramTangent_total_eq_span] at h
      exact h
    · have h := hfr.2 d
      rwa [dif_neg (not_lt.2 hd)] at h

/-- The collars of a tuple are exact collars of its members, of locally constant width. -/
theorem hasCollars_encMembers (hk : k ≤ n) (hlink : ∀ i x, X.IsLink i x) (p : X.Tuple m K l) :
    HasCollars (encMembers hk p) := by
  intro β i q₀ hq₀
  choose ε hεc hεpos hε using fun j ↦ p.2.2.2 i j β
  let f : (Fin n → ℝ) × ExtSimplex l → ℝ := fun q ↦
    Finset.univ.inf' Finset.univ_nonempty fun j ↦ ε j q
  have hq₀' : q₀ ∈ boxFamily p.1.1 := hq₀
  have hf : ContinuousOn f (boxFamily p.1.1) :=
    ContinuousOn.finset_inf'_apply _ fun j _ ↦ hεc j
  have hf₀ : 0 < f q₀ := (Finset.lt_inf'_iff _).2 fun j _ ↦ hεpos j _ hq₀'
  obtain ⟨O, hO, hq₀O, hOf⟩ := mem_nhdsWithin.1
    ((hf q₀ hq₀').eventually (lt_mem_nhds (half_lt_self hf₀)))
  refine ⟨f q₀ / 2, half_pos hf₀, ?_⟩
  filter_upwards [hO.mem_nhds hq₀O]
  rintro ⟨t, s⟩ hqO z ht hzi hzc
  obtain ⟨⟨u, t'⟩, v⟩ := z
  obtain rfl : t' = t := ht
  have key : ∀ j : Fin ((i : ℕ) + 1), (t', s) ∈ boxFamily p.1.1 →
      ∀ z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l, z.1.1 = (u, t', s) →
        (z ∈ p.1.2 (j.castLE (Nat.succ_le_succ i.isLt.le)) β ↔
          z ∈ X.coneGraph i j (p.1.2 i.succ β)) := by
    intro j hbox z hzq
    refine hε j z ?_
    rw [hzq]
    exact hzc.trans ((show f q₀ / 2 < f (t', s) from hOf ⟨hqO, hbox⟩).trans_le
      (Finset.inf'_le _ (Finset.mem_univ j)))
  constructor
  · intro hz
    obtain ⟨j, x, hv, hfr⟩ := (mem_memberStrata_encMembers hk p s β _).1 hz
    have hji : (j : ℕ) ≤ i := (codim_eq hv) ▸ hzi
    obtain ⟨j, rfl⟩ : ∃ j' : Fin ((i : ℕ) + 1),
        j'.castLE (Nat.succ_le_succ i.isLt.le) = j :=
      ⟨⟨j, Nat.lt_succ_of_le hji⟩, rfl⟩
    have hbox : (t', s) ∈ boxFamily p.1.1 := by
      obtain ⟨z₀, hz₀, hz₀q, -⟩ := hfr.1
      have h := p.subset_box _ β hz₀
      simp only [Set.mem_ofPred_eq, hz₀q] at h
      exact h
    obtain ⟨uS, xS, fr, hS, zE, hE, r₀, hr₀, hq, hx, hd⟩ :=
      (isFrameAt_iff_cone hk hlink p (key j hbox) x v.2).1 hfr
    have huS : uS.2 = (t', s) := (congrArg Prod.snd hq).symm
    refine ⟨((uS.1, t'), (WithTopology.toTopology ⊥ ⟨i.succ, xS⟩, fr)),
      (mem_memberStrata_encMembers hk p s β _).2 ⟨i.succ, xS, rfl, ?_⟩, xS, rfl, j, zE, hE, r₀,
      hr₀, ?_, ?_, hd⟩
    · rw [show ((uS.1, t', s) : TotalInf n l) = uS from Prod.ext rfl huS.symm]
      exact hS
    · exact Prod.ext (congrArg Prod.fst hq :) rfl
    · rw [hv, hx]
  · rintro ⟨zS, hzS, x, hx, j, zE, hE, r₀, hr₀, h1, h2, h3⟩
    obtain ⟨jS, xS, hvS, hfrS⟩ := (mem_memberStrata_encMembers hk p s β _).1 hzS
    obtain ⟨rfl, hxS⟩ := Sigma.mk.inj_iff.1 (hvS.symm.trans hx)
    obtain rfl := eq_of_heq hxS
    simp only [Prod.ext_iff] at h1
    obtain ⟨hu, rfl⟩ := h1
    have hbox : (zS.1.2, s) ∈ boxFamily p.1.1 := by
      obtain ⟨z₀, hz₀, hz₀q, -⟩ := hfrS.1
      have h := p.subset_box _ β hz₀
      simp only [Set.mem_ofPred_eq, hz₀q] at h
      exact h
    refine (mem_memberStrata_encMembers hk p s β _).2 ⟨_, zE.2.proj.ofTopology, h2, ?_⟩
    exact (isFrameAt_iff_cone hk hlink p (key j hbox) _ v.2).2
      ⟨(zS.1.1, zS.1.2, s), xS, zS.2.2, hfrS, zE, hE, r₀, hr₀, Prod.ext hu rfl, rfl, h3⟩

/-- **The members of a tuple form a family of configurations.** -/
theorem isConfigFamily_encMembers (hk : k ≤ n) (hlink : ∀ i x, X.IsLink i x)
    (p : X.Tuple m K l) : IsConfigFamily (encMembers hk p) :=
  ⟨isFieldMemberFamily_encMembers hk p, isConfigMember_encMembers hk p,
    hasCollars_encMembers hk hlink p⟩

/-- The members determine the graphs. -/
theorem mem_graph_of_encMembers_eq (hk : k ≤ n) {p p' : X.Tuple m K l}
    (h : encMembers hk p = encMembers hk p') {j : Fin (k + 1)} {β : Fin m} {z : X.Graph j l}
    (hz : z ∈ p.1.2 j β) : z ∈ p'.1.2 j β := by
  obtain ⟨r, σ, -, hσ⟩ := p.2.1 j
  obtain ⟨r', σ', -, hσ'⟩ := p'.2.1 j
  obtain ⟨⟨x, fr⟩, hfr⟩ := exists_isFrameAt (hσ β).2.1 (hσ β).2.2 hz
  have hmem : ((z.1.1.1, z.1.1.2.1),
      ((WithTopology.toTopology ⊥ ⟨j, x.ofTopology⟩, fr) : ConfigValue X)) ∈
        memberStrata (encMembers hk p z.1.1.2.2) β :=
    (mem_memberStrata_encMembers hk p _ β _).2 ⟨j, x.ofTopology, rfl, hfr⟩
  rw [h] at hmem
  obtain ⟨j', x', hj', hfr'⟩ := (mem_memberStrata_encMembers hk p' _ β _).1 hmem
  obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 hj'
  obtain rfl := eq_of_heq hx
  exact (hfr'.mem_iff (hσ' β).2.2 z.1.2 z.2).2 ((hfr.mem_iff (hσ β).2.2 z.1.2 z.2).1 hz)

/-- **A tuple is determined by its members.** -/
theorem encMembers_injective (hk : k ≤ n) :
    Function.Injective (encMembers (X := X) (m := m) (K := K) (l := l) hk) := fun p p' h ↦ by
  have hf : encodeTuple hk p = encodeTuple hk p' := StablePBordTuple.toFamily_injective
    (ParamFamily.member_injective (congrArg (fun v ↦ fun s ↦ FieldMember.base (v s)) h :))
  refine Subtype.ext (Prod.ext (congrArg (fun t : StablePBordTuple n n m K l ↦ t.1.1) hf :) ?_)
  funext j β
  exact Set.ext fun z ↦
    ⟨fun hz ↦ mem_graph_of_encMembers_eq hk h hz, fun hz ↦ mem_graph_of_encMembers_eq hk h.symm hz⟩

/-- **The strata of an encoded bordism**: the points of its graphs with their frames. -/
theorem mem_strata_encodeFields (hk : k ≤ n) (p : X.Tuple m K a.len) (β : Fin m)
    (z : Point n a.len × ConfigValue X) :
    z ∈ strata (encodeFields hk p) β ↔ ∃ (j : Fin (k + 1)) (x : X.Label j),
      z.2.1.ofTopology = ⟨j, x⟩ ∧
      IsFrameAt (p.1.2 j β) (z.1.1.1, z.1.1.2, stdToExt z.1.2)
        (WithTopology.toTopology ⊥ x, z.2.2) := by
  rw [mem_strata_iff, fieldMembers_encodeFields]
  exact mem_memberStrata_encMembers hk p _ β _

/-- **Encoded bordisms are configurations.** -/
theorem isConfig_encodeFields (hk : k ≤ n) (hlink : ∀ i x, X.IsLink i x)
    (p : X.Tuple m K a.len) : IsConfig (encodeFields hk p) := by
  rw [isConfig_iff_isConfigFamily, fieldMembers_encodeFields]
  exact (isConfigFamily_encMembers hk hlink p).comp (stdIncl a.len)

variable (X) in
/-- **The encoding, into configurations.** -/
def encodeConfig (hk : k ≤ n) (hlink : ∀ i x, X.IsLink i x) :
    Functor.uncurry.obj X.bord ⟶ (configSub X).toDiagram :=
  Local.Sub.lift (encode X hk) (configSub X) fun p ↦ isConfig_encodeFields hk hlink p

end CobordismSingularities.Excision
