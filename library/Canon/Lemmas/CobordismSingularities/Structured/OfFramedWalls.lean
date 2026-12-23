import Canon.CobordismSingularities.Structured.Bord
import Canon.CobordismSingularities.Structured.OfFramedShape
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.CobordismSingularities.Structured.Shift

/-!
# The product walls of a framed bordism

Near a stratum of codimension `i + 1` a framed bordism is the product of the stratum with a link
in complementary coordinates.  These products identify the walls along the stratum with the links,
and they agree at the corners with the products inside the links; so they make a framed bordism a
bordism of the structured shape.

## Main results

* `CobordismSingularities.SingularityShape.isWallMap_productWalls`: products identify walls.
* `CobordismSingularities.SingularityShape.isNested_productWalls`: they agree at the corners.
* `CobordismSingularities.SingularityShape.isStratified_productWalls`: a framed bordism with the
  product walls is a bordism of the structured shape.
-/

open CategoryTheory Bundle HigherBord

open scoped ContDiff Topology

namespace CobordismSingularities

section Coordinates

variable {k i i' : ℕ}

/-- A link of codimension `i' + 1` moved for a link of codimension `i + 1` sits where it sits in
length `k`. -/
theorem linkCoord_linkCoord (h : i' < i) (hi : i ≤ k) (p : ℕ) :
    linkCoord k i (linkCoord i i' p) = linkCoord k i' p := by
  by_cases hp : p < i'
  · rw [linkCoord_of_lt hp, linkCoord_of_lt hp, linkCoord_of_lt (by omega)]
    omega
  · rw [linkCoord_of_le (not_lt.1 hp), linkCoord_of_le (not_lt.1 hp),
      linkCoord_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      linkBody_of_not_dvd fun h' =>
        not_dvd_linkBody i' (p - i') ((pow_dvd_pow 2 (by omega)).trans h')]

/-- A sequence moved for a link and again for a link of higher codimension sits where it is moved
to directly. -/
theorem linkEmb_linkEmb (h : i' < i) (hi : i ≤ k) (v : ℕ → ℝ) :
    linkEmb k i (linkEmb i i' v) = linkEmb k i' v := by
  funext p
  by_cases hp : ∃ q, linkCoord k i q = p
  · obtain ⟨q, rfl⟩ := hp
    rw [linkEmb_apply_linkCoord hi]
    by_cases hq : ∃ q', linkCoord i i' q' = q
    · obtain ⟨q', rfl⟩ := hq
      rw [linkEmb_apply_linkCoord h.le, linkCoord_linkCoord h hi,
        linkEmb_apply_linkCoord (h.le.trans hi)]
    · rw [linkEmb_eq_zero (fun q' hq' => hq ⟨q', hq'⟩), linkEmb_eq_zero fun q' hq' => hq
        ⟨q', linkCoord_injective hi ((linkCoord_linkCoord h hi q').trans hq')⟩]
  · rw [linkEmb_eq_zero (fun q hq => hp ⟨q, hq⟩),
      linkEmb_eq_zero fun q hq => hp ⟨_, (linkCoord_linkCoord h hi q).trans hq⟩]

/-- The radial coordinate of a codimension is not one of the coordinates of the strata of that
codimension or a greater one. -/
theorem radialCoord_notMem_stratumCoords (h : i < k) {j : ℕ} (hj : i < j) :
    radialCoord k i ∉ stratumCoords k j := by
  unfold radialCoord
  rintro (h' | ⟨h', -⟩) <;> omega

/-- A moved link has no part in the coordinates of its stratum. -/
theorem indicator_stratumCoords_linkEmb (h : i < k) {j : ℕ} (hj : i < j) (v : ℕ → ℝ) :
    (stratumCoords k j).indicator (linkEmb k i v) = 0 := by
  funext p
  by_cases hp : p ∈ stratumCoords k j
  · rw [Set.indicator_of_mem hp]
    exact linkEmb_eq_zero (fun q hq => linkCoord_notMem_stratumCoords h hj q (hq ▸ hp)) v
  · rw [Set.indicator_of_notMem hp, Pi.zero_apply]

/-- A sequence supported at the coordinates of a stratum is its part there. -/
theorem indicator_stratumCoords_eq_self {j : ℕ} {v : ℕ → ℝ}
    (hv : ∀ p ∉ stratumCoords k j, v p = 0) : (stratumCoords k j).indicator v = v :=
  Set.indicator_eq_self.2 fun p hp => not_not.1 fun hn => hp (hv p hn)

/-- A radial coordinate of a link moved in length `k`. -/
theorem linkEmb_single_radialCoord (h : i' < i) (hi : i ≤ k) (a : ℝ) :
    linkEmb k i (Pi.single (radialCoord i i') a) = Pi.single (radialCoord k i') a := by
  have hq : linkCoord k i (radialCoord i i') = radialCoord k i' := by
    rw [linkCoord_of_lt (by unfold radialCoord; omega)]
    unfold radialCoord
    omega
  funext p
  by_cases hp : ∃ q, linkCoord k i q = p
  · obtain ⟨q, rfl⟩ := hp
    rw [linkEmb_apply_linkCoord hi, ← hq]
    by_cases hqr : q = radialCoord i i'
    · rw [hqr, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hqr, Pi.single_eq_of_ne ((linkCoord_injective hi).ne hqr)]
  · rw [linkEmb_eq_zero (fun q hq => hp ⟨q, hq⟩), Pi.single_eq_of_ne]
    rintro rfl
    exact hp ⟨_, hq⟩

/-- Moving sequences is continuous. -/
theorem continuous_linkEmb (h : i ≤ k) : Continuous (linkEmb k i) := by
  refine continuous_pi fun p => ?_
  by_cases hp : ∃ q, linkCoord k i q = p
  · obtain ⟨q, rfl⟩ := hp
    simp only [linkEmb_apply_linkCoord h]
    exact continuous_apply q
  · simp only [linkEmb_eq_zero fun q hq => hp ⟨q, hq⟩]
    exact continuous_const

/-- Moving zero gives zero. -/
theorem linkEmb_zero (h : i ≤ k) : linkEmb k i 0 = 0 := by
  funext p
  by_cases hp : ∃ q, linkCoord k i q = p
  · obtain ⟨q, rfl⟩ := hp
    rw [linkEmb_apply_linkCoord h]
    rfl
  · exact linkEmb_eq_zero (fun q hq => hp ⟨q, hq⟩) _

/-- Moving sequences commutes with scalars. -/
theorem linkEmb_smul (h : i ≤ k) (c : ℝ) (v : ℕ → ℝ) :
    linkEmb k i (c • v) = c • linkEmb k i v := by
  funext p
  by_cases hp : ∃ q, linkCoord k i q = p
  · obtain ⟨q, rfl⟩ := hp
    simp only [Pi.smul_apply, linkEmb_apply_linkCoord h]
  · simp only [Pi.smul_apply, linkEmb_eq_zero fun q hq => hp ⟨q, hq⟩, smul_zero]

end Coordinates

section Strata

variable {n j c l m : ℕ} {K : Fin n → ℕ} {L : Type} {I : ∀ d : Fin n, IntSimplex (K d) l}
  {G : Fin m → Set (StratumGraph n j L l)}

/-- A graph of a stratum has one value at each vector. -/
theorem IsStratum.eq_of_fst (h : IsStratum c I G) {β : Fin m} {z z' : StratumGraph n j L l}
    (hz : z ∈ G β) (hz' : z' ∈ G β) (e : z.1 = z'.1) : z = z' := by
  obtain ⟨r, σ, -, hσ⟩ := h
  obtain ⟨-, -, F, -, -, hG⟩ := hσ β
  rw [hG] at hz hz'
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨q', rfl⟩ := hz'
  have h1 : q.1.1 = q'.1.1 := Total.toInf_injective (congrArg (fun w => w.1) e :)
  have h2 : extendZero r q.1.2.1 = extendZero r q'.1.2.1 := congrArg (fun w => w.2.1) e
  have h3 : q.1.2.2 = q'.1.2.2 := congrArg (fun w => w.2.2) e
  obtain rfl : q = q' := Subtype.ext (Prod.ext h1 (Prod.ext (extendZero_injective r h2) h3))
  rfl

/-- Near every point of a stratum there is one label. -/
theorem IsStratum.exists_isOpen_label (h : IsStratum c I G) {β : Fin m}
    {z : StratumGraph n j L l} (hz : z ∈ G β) :
    ∃ U : Set (TotalInf n l), IsOpen U ∧ z.1.1 ∈ U ∧
      ∀ z' ∈ G β, z'.1.1 ∈ U → z'.2.proj = z.2.proj := by
  obtain ⟨r, σ, -, hσ⟩ := h
  obtain ⟨-, -, F, hF, hlin, hG⟩ := hσ β
  rw [hG] at hz
  obtain ⟨q, rfl⟩ := hz
  let S : Set (Total r n l) :=
    {x | x ∈ (σ β).M ∧ ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p}
  let g : S → WithDiscreteTopology L := fun x =>
    (F ⟨(x.1, 0), ⟨x.2.1, Submodule.zero_mem _⟩, x.2.2⟩).proj
  have hg : Continuous g := (FiberBundle.continuous_proj _ _).comp
    (hF.comp (Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _))
  have hlab : ∀ q' : cornerBundle (σ β).M c,
      (F q').proj = g ⟨q'.1.1, q'.2.1.1, q'.2.2⟩ := by
    intro q'
    obtain ⟨a, e, he⟩ := hlin q'.1.1 q'.2.1.1 q'.2.2
    exact (congrArg TotalSpace.proj (he q' rfl)).trans (congrArg TotalSpace.proj
      (he ⟨(q'.1.1, 0), ⟨q'.2.1.1, Submodule.zero_mem _⟩, q'.2.2⟩ rfl)).symm
  obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.1 ((isOpen_discrete {(F q).proj}).preimage hg)
  let ρ : TotalInf n l → Total r n l := fun y => (fun p => y.1 p, y.2)
  have hρ : Continuous ρ :=
    (continuous_pi fun p => (continuous_apply _).comp continuous_fst).prodMk continuous_snd
  have he : ∀ y : Total r n l, ρ y.toInf = y := fun y =>
    Prod.ext (funext fun p => dif_pos p.isLt) rfl
  refine ⟨ρ ⁻¹' W, hW.preimage hρ, ?_, ?_⟩
  · show ρ q.1.1.toInf ∈ W
    rw [he]
    exact (Set.ext_iff.1 hWeq ⟨q.1.1, q.2.1.1, q.2.2⟩).2 (hlab q).symm
  · intro z' hz' hU
    rw [hG] at hz'
    obtain ⟨q', rfl⟩ := hz'
    change ρ q'.1.1.toInf ∈ W at hU
    rw [he] at hU
    exact (hlab q').trans ((Set.ext_iff.1 hWeq ⟨q'.1.1, q'.2.1.1, q'.2.2⟩).1 hU)

/-- The points and vectors of a stratum use finitely many coordinates. -/
theorem IsStratum.exists_bound (h : IsStratum c I G) :
    ∃ r : ℕ, ∀ β, ∀ z ∈ G β, ∀ p, r ≤ p → z.1.1.1 p = 0 ∧ z.1.2.1 p = 0 := by
  obtain ⟨r, σ, -, hσ⟩ := h
  refine ⟨r, fun β z hz p hp => ?_⟩
  obtain ⟨-, -, F, -, -, hG⟩ := hσ β
  rw [hG] at hz
  obtain ⟨q, rfl⟩ := hz
  exact ⟨dif_neg hp.not_gt, dif_neg hp.not_gt⟩

/-- The frame of a stratum read at vectors moved in the box directions by a linear automorphism
`T` that the stratum allows is again a frame of a stratum. -/
theorem IsStratum.rotateTimes (h : IsStratum c I G) (T : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (hT : ∀ β, ∀ z ∈ G β, ∀ w, (w = T z.1.2.2 ∨ w = T.symm z.1.2.2) →
      ∃ v, (((z.1.1, (z.1.2.1, w)), v) : StratumGraph n j L l) ∈ G β) :
    IsStratum c I fun β => (fun z : StratumGraph n j L l =>
      (((z.1.1, (z.1.2.1, T z.1.2.2)), z.2) : StratumGraph n j L l)) ⁻¹' G β := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  refine ⟨r, σ, hdisj, fun β => ⟨(hσ β).1, (hσ β).2.1, ?_⟩⟩
  obtain ⟨-, -, F, hF, hlin, hG⟩ := hσ β
  have hV : ∀ q ∈ cornerBundle (σ β).M c, ∀ w, (w = T q.2.2 ∨ w = T.symm q.2.2) →
      (q.1, (q.2.1, w)) ∈ cornerBundle (σ β).M c := by
    intro q hq w hw
    have hmem : ((q.1.toInf, (extendZero r q.2.1, q.2.2)), F ⟨q, hq⟩) ∈ G β :=
      hG ▸ ⟨⟨q, hq⟩, rfl⟩
    obtain ⟨v, hv⟩ := hT β _ hmem w hw
    rw [hG] at hv
    obtain ⟨q', hq'⟩ := hv
    have h1 : q'.1.1 = q.1 := Total.toInf_injective (congrArg (fun z => z.1.1) hq' :)
    have h2 : extendZero r q'.1.2.1 = extendZero r q.2.1 := congrArg (fun z => z.1.2.1) hq'
    have h3 : q'.1.2.2 = w := congrArg (fun z => z.1.2.2) hq'
    have e : q'.1 = (q.1, (q.2.1, w)) :=
      Prod.ext h1 (Prod.ext (extendZero_injective r h2) h3)
    exact e ▸ q'.2
  let φ : cornerBundle (σ β).M c → cornerBundle (σ β).M c := fun q =>
    ⟨(q.1.1, (q.1.2.1, T q.1.2.2)), hV q.1 q.2 _ (Or.inl rfl)⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        (T.continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
  refine ⟨F ∘ φ, hF.comp hφ, fun x hx hpos => ?_, ?_⟩
  · obtain ⟨a, e, he⟩ := hlin x hx hpos
    let Φ : verticalSpace (σ β).M x ≃ₗ[ℝ] verticalSpace (σ β).M x :=
      { toFun := fun u =>
          ⟨(u.1.1, T u.1.2), (hV (x, u.1) ⟨⟨hx, u.2⟩, hpos⟩ _ (Or.inl rfl)).1.2⟩
        map_add' := fun u v => Subtype.ext (Prod.ext rfl (map_add T u.1.2 v.1.2))
        map_smul' := fun t u => Subtype.ext (Prod.ext rfl (map_smul T t u.1.2))
        invFun := fun u =>
          ⟨(u.1.1, T.symm u.1.2), (hV (x, u.1) ⟨⟨hx, u.2⟩, hpos⟩ _ (Or.inr rfl)).1.2⟩
        left_inv := fun u => Subtype.ext (Prod.ext rfl (T.symm_apply_apply u.1.2))
        right_inv := fun u => Subtype.ext (Prod.ext rfl (T.apply_symm_apply u.1.2)) }
    exact ⟨a, Φ.trans e, fun q hq => he (φ q) hq⟩
  · show (fun z : StratumGraph n j L l =>
      (((z.1.1, (z.1.2.1, T z.1.2.2)), z.2) : StratumGraph n j L l)) ⁻¹' G β = _
    rw [hG]
    ext z
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨⟨(q.1.1, (q.1.2.1, T.symm q.1.2.2)), hV q.1 q.2 _ (Or.inr rfl)⟩, ?_⟩
      have h1 : q.1.2.2 = T z.1.2.2 := congrArg (fun z => z.1.2.2) hq
      refine Prod.ext (Prod.ext (congrArg (fun z => z.1.1) hq :) (Prod.ext
        (congrArg (fun z => z.1.2.1) hq :) ?_)) ?_
      · show T.symm q.1.2.2 = z.1.2.2
        rw [h1, T.symm_apply_apply]
      · refine Eq.trans ?_ (congrArg Prod.snd hq :)
        exact congrArg F (Subtype.ext (Prod.ext rfl (Prod.ext rfl (T.apply_symm_apply _))))
    · rintro ⟨q, rfl⟩
      exact ⟨φ q, rfl⟩

end Strata

section Links

variable {n k : ℕ} {X : SingularityShape n k} {i : Fin k} {x : X.Label i.succ}

/-- A time of a link: `1/2` in the looped directions, in the box. -/
theorem exists_linkTime (n i : ℕ) :
    ∃ q ∈ boxFamily (linkIntervals n i), ∀ d : Fin n, (d : ℕ) < i → q.1 d = 1 / 2 := by
  refine ⟨(fun d => if (d : ℕ) = i then 7 / 8 else 1 / 2, ExtSimplex.vertex 0), fun d => ?_,
    fun d hd => if_neg (by omega)⟩
  unfold linkIntervals
  have hlen : (d : ℕ) < i → (morphismIndex n i d).len = 1 := fun hd => by
    rw [morphismIndex_of_lt hd]
  by_cases hd : (d : ℕ) < i
  · rw [if_pos hd]
    simp only [endIntervals, Fin.val_zero, Fin.val_last, hlen hd, if_neg hd.ne, if_true,
      one_ne_zero, if_false]
    norm_num
  · rw [if_neg hd]
    by_cases hd' : (d : ℕ) = i
    · rw [if_pos hd']
      simp only [upperInterval, if_pos hd']
      norm_num
    · rw [if_neg hd']
      simp only [IntSimplex.unitFamily, if_neg hd']
      norm_num

/-- A link is unchanged by translations in its free directions. -/
theorem SingularityShape.IsLink.mem_of_time (h : X.IsLink i x) {j : Fin ((i : ℕ) + 1)}
    {z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0} (hz : z ∈ X.link i x j)
    {q : (Fin n → ℝ) × ExtSimplex 0} (hq : q ∈ boxFamily (linkIntervals n i))
    (hl : ∀ d : Fin n, (d : ℕ) < i → q.1 d = 1 / 2) :
    ((((z.1.1.1, q), z.1.2), z.2) : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0) ∈
      X.link i x j := by
  have he : q.2 = z.1.1.2.2 := by
    refine Subtype.ext (funext fun a => ?_)
    obtain rfl : a = 0 := Fin.fin_one_eq_zero a
    exact ((Fin.sum_univ_one q.2.1).symm.trans q.2.2).trans
      ((Fin.sum_univ_one z.1.1.2.2.1).symm.trans z.1.1.2.2.2).symm
  have e : q = (q.1, z.1.1.2.2) := Prod.ext rfl he
  rw [e] at hq ⊢
  exact (h.2 j z hz).2 q.1 (fun d hd => (hl d hd).trans ((h.2 j z hz).1 d hd).1.symm) hq

/-- A link is a cylinder: at a point and body vector every vector in the free directions occurs,
with the same label. -/
theorem SingularityShape.IsLink.exists_mem_vector (h : X.IsLink i x) {j : Fin ((i : ℕ) + 1)}
    {z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0} (hz : z ∈ X.link i x j)
    (w : Fin n → ℝ) (hw : ∀ d : Fin n, (d : ℕ) < i → w d = 0) :
    ∃ v, (((z.1.1, (z.1.2.1, w)), ⟨z.2.proj, v⟩) :
      X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0) ∈ X.link i x j := by
  obtain ⟨hl, -⟩ := h.2 j z hz
  have hbox := (h.1.1 j).subset_box 0 hz
  obtain ⟨r, σ, -, hσ⟩ := h.1.1 j
  obtain ⟨-, -, F, -, hlin, hG⟩ := hσ 0
  change X.link i x j = _ at hG
  have hz0 := hz
  rw [hG] at hz0
  obtain ⟨q, hq⟩ := hz0
  have hq1 : q.1.1.toInf = z.1.1 := congrArg (fun y => y.1.1) hq
  have hqt : q.1.1.2 = z.1.1.2 := congrArg (fun y : TotalInf n 0 => y.2) hq1
  have hqu : extendZero r q.1.2.1 = z.1.2.1 := congrArg (fun y => y.1.2.1) hq
  have hqw : q.1.2.2 = z.1.2.2 := congrArg (fun y => y.1.2.2) hq
  have hδ : ((0, w - q.1.2.2) : (Fin r → ℝ) × (Fin n → ℝ)) ∈
      verticalSpace (σ 0).M q.1.1 := by
    let δ := w - q.1.2.2
    let γ : ℝ → Ambient r n 0 := fun t => q.1.1.toAmbient + t • ((0, δ, 0) : Ambient r n 0)
    have hγ : HasDerivAt γ ((0, δ, 0) : Ambient r n 0) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const ((0, δ, 0) : Ambient r n 0)).const_add
        q.1.1.toAmbient
      simp only [id_eq, one_smul] at h1
      exact h1
    refine mem_tangentSpace_of_hasDerivAt hγ (by simp [γ]) ?_
    obtain ⟨W, hW, hWeq⟩ := exists_isOpen_ambient_box r (linkIntervals n i)
    have h0 : γ 0 ∈ W := by
      show q.1.1.toAmbient + (0 : ℝ) • _ ∈ W
      rw [zero_smul, add_zero]
      exact (hWeq q.1.1).2 (hqt ▸ hbox)
    refine Filter.eventually_of_mem
      (hγ.continuousAt.preimage_mem_nhds (hW.mem_nhds h0)) fun t ht => ?_
    let y : Total r n 0 := (q.1.1.1, q.1.1.2.1 + t • δ, q.1.1.2.2)
    have hy : γ t = y.toAmbient := by
      simp [γ, y, Total.toAmbient]
    rw [hy]
    refine ⟨y, ?_, rfl⟩
    have hyW : y.toAmbient ∈ W := hy ▸ ht
    have hl' : ∀ d : Fin n, (d : ℕ) < i → y.2.1 d = 1 / 2 := fun d hd => by
      show q.1.1.2.1 d + t • (w d - q.1.2.2 d) = _
      rw [hw d hd, hqw, (hl d hd).2, sub_zero, smul_zero, add_zero, hqt, (hl d hd).1]
    have hm := h.mem_of_time hz (q := y.2) ((hWeq y).1 hyW) hl'
    obtain ⟨y', hy', hyy'⟩ := IsFramedGraph.exists_mem (hσ 0).2.2 hm
    have : y' = y := Total.toInf_injective (hyy'.symm.trans
      (Prod.ext (congrArg (fun p => p.1) hq1).symm rfl))
    exact this ▸ hy'
  obtain ⟨a, e, he⟩ := hlin q.1.1 q.2.1.1 q.2.2
  have hv : ((q.1.2.1, w) : (Fin r → ℝ) × (Fin n → ℝ)) ∈
      verticalSpace (σ 0).M q.1.1 := by
    have := add_mem q.2.1.2 hδ
    convert this using 1
    exact Prod.ext (add_zero _).symm (add_sub_cancel _ _).symm
  refine ⟨e ⟨_, hv⟩, ?_⟩
  rw [hG]
  refine ⟨⟨(q.1.1, (q.1.2.1, w)), ⟨q.2.1.1, hv⟩, q.2.2⟩, ?_⟩
  refine Prod.ext (Prod.ext hq1 (Prod.ext hqu rfl)) ?_
  show F _ = ⟨z.2.proj, _⟩
  have hproj : z.2.proj = a := (congrArg (fun y => y.2.proj) hq).symm.trans
    (congrArg TotalSpace.proj (he q rfl))
  exact (he ⟨(q.1.1, (q.1.2.1, w)), ⟨q.2.1.1, hv⟩, q.2.2⟩ rfl).trans
    (congrArg (fun t => TotalSpace.mk t _) hproj.symm)

end Links

section Products

variable {n k l m : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k}
  {I : ∀ d : Fin n, IntSimplex (K d) l} {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}

/-- The box component of a vector of a link in frame coordinates vanishes in the looped
directions. -/
theorem linkDirection_of_lt (i : ℕ) (b : ℝ) (v : EuclideanSpace ℝ (Fin (n - (i + 1))))
    {d : Fin n} (hd : (d : ℕ) < i) : linkDirection n i b v d = 0 := by
  rw [linkDirection, dif_neg (by omega), if_neg (by omega)]

/-- The product with the cones along the product walls is the product with the cones. -/
theorem SingularityShape.coneGraph_productWalls (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m) :
    X.toStructured.coneGraph i j (G i.succ β) (X.productWalls G i j β) =
      X.coneGraph i j (G i.succ β) := by
  ext z
  constructor
  · rintro ⟨zS, hS, zE, ⟨zF, hF, hq, hv', h4'⟩, p, ⟨q, -, hp⟩, a, b, ha, hv, h1, h2,
      h3⟩
    obtain rfl : q = (zS.1, zE.1.1) := congrArg Prod.fst hp
    obtain rfl : productPoint k i (zS.1.1.1, zS.1.2.1) zE.1.1 = p := congrArg Prod.snd hp
    rw [hv] at hF hv'
    rw [← hq] at h1 h2
    refine ⟨zS, hS, zF, hF, a, b, ha, ?_, ?_, hv', h3.trans h4'.symm⟩
    · exact h1.trans (Prod.ext (add_assoc _ _ _).symm rfl)
    · exact h2.trans (Prod.ext (add_assoc _ _ _).symm rfl)
  · rintro ⟨zS, hS, zE, hE, a, b, ha, h1, h2, h3, h4⟩
    refine ⟨zS, hS, (((zE.1.1.1, zE.1.2.1), (b, zS.2)), zE.2), ⟨zE, hE, rfl, h3, rfl⟩,
      productPoint k i (zS.1.1.1, zS.1.2.1) (zE.1.1.1, zE.1.2.1),
      ⟨_, ⟨zS, hS, (((zE.1.1.1, zE.1.2.1), (b, zS.2)), zE.2), ⟨zE, hE, rfl, h3, rfl⟩, rfl,
        rfl⟩,
        rfl⟩, a, b, ha, rfl, ?_, ?_, h4⟩
    · exact h1.trans (Prod.ext (add_assoc _ _ _) rfl)
    · exact h2.trans (Prod.ext (add_assoc _ _ _) rfl)

/-- A point of a product wall: a point of the stratum and one of a link over its label, and their
product. -/
theorem SingularityShape.mem_productWalls {i : Fin k} {j : Fin ((i : ℕ) + 1)} {β : Fin m}
    {w : WallGraph n l} :
    w ∈ X.productWalls G i j β ↔
      w.1 ∈ X.toStructured.wallDomain i j (G i.succ β) ∧
        w.2 = productPoint k i (w.1.1.1.1, w.1.1.2.1) w.1.2 :=
  ⟨fun ⟨_, hp, e⟩ => e ▸ ⟨hp, rfl⟩, fun ⟨hp, e⟩ => ⟨w.1, hp, Prod.ext rfl e.symm⟩⟩

/-- The affine maps of a fixed linear part form a continuous family of smooth maps. -/
theorem isSmoothFamily_add {A : Type} [TopologicalSpace A] {r r' : ℕ} {U : Set A}
    (L : (Fin r → ℝ) →L[ℝ] (Fin r' → ℝ)) {c : A → Fin r' → ℝ}
    (hc : ContinuousOn c U) :
    IsSmoothFamily U fun a e => L e + c a := by
  refine ⟨fun a _ => L.contDiff.add contDiff_const, fun q => ?_⟩
  cases q with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def]
    exact (continuousMultilinearCurryFin0 ℝ (Fin r → ℝ)
      (Fin r' → ℝ)).symm.continuous.comp_continuousOn
      ((L.continuous.comp continuous_snd).continuousOn.add
        (hc.comp continuous_fst.continuousOn fun p hp => hp.1))
  | succ q =>
    have e : ∀ a : A, iteratedFDeriv ℝ (q + 1) (fun e => L e + c a) =
        iteratedFDeriv ℝ (q + 1) L := fun a => by
      funext y
      simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, fderiv_add_const]
    simp only [e]
    exact ((L.contDiff.continuous_iteratedFDeriv (mod_cast le_top)).comp
      continuous_snd).continuousOn

/-- A linear map of finitely many coordinates, moved. -/
theorem exists_linkEmb_restrict {i : ℕ} (h : i ≤ k) (r s : ℕ) :
    ∃ (r' : ℕ) (A : (Fin r → ℝ) →L[ℝ] (Fin r' → ℝ)), s ≤ r' ∧
      ∀ e, extendZero r' (A e) = linkEmb k i (extendZero r e) := by
  let r' := max s ((Finset.range r).sup (linkCoord k i) + 1)
  have hadd : ∀ e f : Fin r → ℝ, extendZero r (e + f) = extendZero r e + extendZero r f := by
    intro e f
    funext p
    simp only [extendZero, Pi.add_apply]
    split <;> simp
  have hsmul : ∀ (t : ℝ) (e : Fin r → ℝ),
      extendZero r (t • e) = t • extendZero r e := by
    intro t e
    funext p
    simp only [extendZero, Pi.smul_apply]
    split <;> simp
  refine ⟨r', LinearMap.toContinuousLinearMap
    { toFun := fun e p => linkEmb k i (extendZero r e) p
      map_add' := fun e f => by
        rw [hadd, linkEmb_add h]
        rfl
      map_smul' := fun t e => by
        rw [hsmul, linkEmb_smul h]
        rfl }, le_max_left _ _, fun e => ?_⟩
  refine extendZero_restrict (v := linkEmb k i (extendZero r e)) fun p hp => ?_
  by_cases hq : ∃ q, linkCoord k i q = p
  · obtain ⟨q, rfl⟩ := hq
    rw [linkEmb_apply_linkCoord h]
    refine dif_neg fun hqr => ?_
    have := Finset.le_sup (f := linkCoord k i) (Finset.mem_range.2 hqr)
    omega
  · exact linkEmb_eq_zero (fun q hq' => hq ⟨q, hq'⟩) _

/-- Adding the moved coordinates of a link to a point is, in finitely many coordinates, a
continuous family of affine maps along the link. -/
theorem exists_productFamily {A : Type} [TopologicalSpace A] {i : ℕ} (h : i ≤ k) (U : Set A)
    {c : A → ℕ → ℝ} (hc : Continuous c) (r s : ℕ) :
    ∃ (r' : ℕ) (Ψ : A → (Fin r → ℝ) → (Fin r' → ℝ)), IsSmoothFamily U Ψ ∧
      ∀ y, (∀ p, s ≤ p → c y p = 0) → ∀ e u : Fin r → ℝ,
        extendZero r' (Ψ y e) = linkEmb k i (extendZero r e) + c y ∧
        extendZero r' (fderiv ℝ (Ψ y) e u) = linkEmb k i (extendZero r u) := by
  obtain ⟨r', L, hs', hL⟩ := exists_linkEmb_restrict (k := k) h r s
  refine ⟨r', fun y e => L e + fun p : Fin r' => c y p, isSmoothFamily_add L (continuous_pi
    fun p : Fin r' => (continuous_apply (p : ℕ)).comp hc).continuousOn,
    fun y hy e u => ⟨?_, ?_⟩⟩
  · rw [← hL e, ← extendZero_restrict (r := r') (v := c y) fun p hp => hy p (hs'.trans hp)]
    funext p
    simp only [extendZero, Pi.add_apply]
    split <;> simp
  · rw [fderiv_add_const, L.fderiv]
    exact hL u

/-- The product walls identify the walls with the links. -/
theorem SingularityShape.isWallMap_productWalls (hX : ∀ i x, X.IsLink i x) {i : Fin k}
    (j : Fin ((i : ℕ) + 1)) (β : Fin m) {c : ℕ} (hS : IsStratum c I (G i.succ))
    (hsupp : ∀ z ∈ G i.succ β, ∀ p ∉ stratumCoords k ((i : ℕ) + 1),
      z.1.1.1 p = 0 ∧ z.1.2.1 p = 0) :
    IsWallMap k i (X.toStructured.wallDomain i j (G i.succ β)) (X.productWalls G i j β) := by
  have hk : (i : ℕ) ≤ k := i.isLt.le
  have hind : ∀ p ∈ X.toStructured.wallDomain i j (G i.succ β), ∀ q,
      q ∉ stratumCoords k ((i : ℕ) + 1) → p.1.1.1 q = 0 ∧ p.1.2.1 q = 0 := by
    rintro _ ⟨zS, hS', zE, -, -, rfl⟩ q hq
    exact hsupp zS hS' q hq
  have hpart : ∀ p ∈ X.toStructured.wallDomain i j (G i.succ β),
      (stratumCoords k ((i : ℕ) + 1)).indicator (productPoint k i (p.1.1.1, p.1.2.1) p.2).1 =
          p.1.1.1 ∧
        (stratumCoords k ((i : ℕ) + 1)).indicator (productPoint k i (p.1.1.1, p.1.2.1) p.2).2 =
          p.1.2.1 := fun p hp => by
    simp only [productPoint, Set.indicator_add', indicator_stratumCoords_linkEmb i.isLt
      (Nat.lt_succ_self (i : ℕ)), zero_add,
      indicator_stratumCoords_eq_self fun q hq => (hind p hp q hq).1,
      indicator_stratumCoords_eq_self fun q hq => (hind p hp q hq).2, and_self]
  refine ⟨fun p => productPoint k i (p.1.1.1, p.1.2.1) p.2, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Continuous.continuousOn ?_
    exact (((continuous_linkEmb hk).comp (continuous_fst.comp continuous_snd)).add
      (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk
      (((continuous_linkEmb hk).comp (continuous_snd.comp continuous_snd)).add
      (continuous_fst.comp (continuous_snd.comp continuous_fst)))
  · intro p hp q hq he
    have e0 : productPoint k i (p.1.1.1, p.1.2.1) p.2 = productPoint k i (q.1.1.1, q.1.2.1) q.2 :=
      congrArg Prod.fst he
    have e1 : p.1.1.1 = q.1.1.1 := by rw [← (hpart p hp).1, e0, (hpart q hq).1]
    have e2 : p.1.2.1 = q.1.2.1 := by rw [← (hpart p hp).2, e0, (hpart q hq).2]
    refine Prod.ext (Prod.ext (Prod.ext e1 (congrArg (fun t => t.2.1) he :))
      (Prod.ext e2 (congrArg (fun t => t.2.2) he :))) (Prod.ext ?_ ?_)
    · refine linkEmb_injective hk (add_right_cancel (b := q.1.1.1) ?_)
      have := congrArg Prod.fst e0
      simp only [productPoint, e1] at this
      exact this
    · refine linkEmb_injective hk (add_right_cancel (b := q.1.2.1) ?_)
      have := congrArg Prod.snd e0
      simp only [productPoint, e2] at this
      exact this
  · intro p hp
    have hr := radialCoord_notMem_stratumCoords i.isLt (Nat.lt_succ_self (i : ℕ))
    refine ⟨(hpart p hp).1, (hpart p hp).2, ?_, ?_⟩
    · show linkEmb k i p.2.1 _ + p.1.1.1 _ = 0
      rw [linkEmb_eq_zero (linkCoord_ne_radialCoord i.isLt), (hind p hp _ hr).1, add_zero]
    · show linkEmb k i p.2.2 _ + p.1.2.1 _ = 0
      rw [linkEmb_eq_zero (linkCoord_ne_radialCoord i.isLt), (hind p hp _ hr).2, add_zero]
  · intro p _ q _ h1 h2
    show linkEmb k i p.2.1 + p.1.1.1 = linkEmb k i q.2.1 + q.1.1.1
    rw [h1, h2]
  · intro s e
    exact ⟨{ toFun := fun v => linkEmb k i v.2 + v.1.1
             map_add' := fun v w => by
               rw [Prod.snd_add, linkEmb_add hk]
               exact add_add_add_comm _ _ _ _
             map_smul' := fun t v => by
               rw [Prod.smul_snd, linkEmb_smul hk]
               exact (smul_add t _ _).symm }, fun p _ _ _ => rfl⟩
  · intro p₀ hp₀
    obtain ⟨zS₀, hS₀, zE₀, -, -, rfl⟩ := hp₀
    obtain ⟨U, hU, hzU, hlab⟩ := hS.exists_isOpen_label hS₀
    obtain ⟨s, hs⟩ := hS.exists_bound
    obtain ⟨r, hr⟩ := ((hX i zS₀.2.proj.ofTopology).1.1 j).exists_bound
    refine ⟨U, hU, hzU, r, ?_⟩
    obtain ⟨r', Ψ, hΨ, hΨ'⟩ := exists_productFamily (k := k) hk U
      (c := fun y : TotalInf n l => y.1) continuous_fst r s
    refine ⟨r', Ψ, hΨ, ?_⟩
    rintro _ ⟨zS, hS', zE, ⟨zF, hF, hq, -, -⟩, hproj, rfl⟩ hyU h0
    have hlab' : zE.1.2.2.proj = zS₀.2.proj := hproj.trans (hlab zS hS' hyU)
    rw [hlab'] at hF
    refine ⟨fun p => zE.1.1.1 p, fun p => zE.1.1.2 p, ?_, ?_⟩
    · rw [← hq]
      exact (Prod.ext (extendZero_restrict fun p hp => (hr 0 zF hF p hp).1)
        (extendZero_restrict fun p hp => (hr 0 zF hF p hp).2)).symm
    · obtain ⟨h1, h2⟩ := hΨ' zS.1.1 (fun p hp => (hs β zS hS' p hp).1)
        (fun p => zE.1.1.1 p) (fun p => zE.1.1.2 p)
      have he1 : extendZero r (fun p => zE.1.1.1 p) = zE.1.1.1 := by
        rw [← hq]
        exact extendZero_restrict fun p hp => (hr 0 zF hF p hp).1
      have he2 : extendZero r (fun p => zE.1.1.2 p) = zE.1.1.2 := by
        rw [← hq]
        exact extendZero_restrict fun p hp => (hr 0 zF hF p hp).2
      rw [he1] at h1
      rw [he2] at h2
      refine Prod.ext h1.symm (Eq.trans ?_ h2.symm)
      show linkEmb k i zE.1.1.2 + zS.1.2.1 = _
      rw [show zS.1.2.1 = 0 from congrArg Prod.fst h0, add_zero]

/-- A link of lower codimension does not use the radial coordinate of a higher one. -/
theorem linkCoord_ne_radialCoord_of_le {i i' : ℕ} (h : i' ≤ i) (hi : i < k) (p : ℕ) :
    linkCoord k i' p ≠ radialCoord k i := by
  unfold radialCoord
  by_cases hp : p < i'
  · rw [linkCoord_of_lt hp]
    omega
  · rw [linkCoord_of_le (not_lt.1 hp)]
    omega

/-- The part in a set of coordinates of a sequence at one coordinate outside it vanishes. -/
theorem indicator_single {S : Set ℕ} {p : ℕ} (hp : p ∉ S) (a : ℝ) :
    S.indicator (Pi.single p a : ℕ → ℝ) = 0 :=
  funext fun q => by
    by_cases hq : q ∈ S
    · rw [Set.indicator_of_mem hq, Pi.single_eq_of_ne (fun h : q = p => hp (h ▸ hq))]
      rfl
    · rw [Set.indicator_of_notMem hq]
      rfl

/-- Where the strata are products with the cones the product walls agree at the corners with
those inside the links. -/
theorem SingularityShape.isNested_productWalls (hX : ∀ i x, X.IsLink i x)
    (hS : ∀ j : Fin (k + 1), IsStratum (k - (j : ℕ)) I (G j))
    (hsupp : ∀ j β, ∀ z ∈ G j β, ∀ p ∉ stratumCoords k (j : ℕ),
      z.1.1.1 p = 0 ∧ z.1.2.1 p = 0)
    (i : Fin k) (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) (β : Fin m)
    {ε : (Fin n → ℝ) × ExtSimplex l → ℝ}
    (hcol : ∀ (a : Fin k) (b : Fin ((a : ℕ) + 1)),
      (a = i ∧ (b : ℕ) = (i' : ℕ) + 1) ∨ (a = i'.castLE i.isLt.le ∧ (b : ℕ) = j) ∨
        (a = i ∧ (b : ℕ) = j) →
      ∀ z : X.Graph (b.castLE (Nat.succ_le_succ a.isLt.le)) l,
        z.1.1.1 (radialCoord k a) < ε z.1.1.2 →
          (z ∈ G (b.castLE (Nat.succ_le_succ a.isLt.le)) β ↔
            z ∈ X.coneGraph a b (G a.succ β))) :
    X.toStructured.IsNested i i' j ε (G i.succ β)
      (X.productWalls G i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β)
      (X.productWalls G i i'.succ β) (X.productWalls G (i'.castLE i.isLt.le) j β) := by
  intro zS hzS eS heS y e' p p' a a' b b' ha ha1 ha' ha'1 hv hy hp hp'
  obtain ⟨q₁, -, hy⟩ := hy
  obtain rfl : q₁ = (zS.1, eS.1.1) := congrArg Prod.fst hy
  obtain rfl : productPoint k i (zS.1.1.1, zS.1.2.1) eS.1.1 = y := congrArg Prod.snd hy
  obtain ⟨q₂, ⟨zy', hzy', zE₂, ⟨zF, hF, hFq, -, -⟩, hFproj, rfl⟩, hp⟩ := hp
  have hq₂ : (zy'.1, zE₂.1.1) = _ := congrArg Prod.fst hp
  obtain rfl : productPoint k (i'.castLE i.isLt.le) (zy'.1.1.1, zy'.1.2.1) zE₂.1.1 = p :=
    congrArg Prod.snd hp
  have hp'' : p' = productPoint i i' eS.1.1 e' := by
    obtain ⟨zS₃, -, -, zE₃, -, -, h⟩ := hp'
    exact h
  subst hp''
  obtain ⟨eF, heF, heq, heb, heval⟩ := heS
  rw [hv] at heF heb
  have he' : zE₂.1.1 = e' := congrArg Prod.snd hq₂
  -- the point on the wall of codimension `i' + 1`
  have hbi := hsupp i.succ β zS hzS (radialCoord k i)
    (radialCoord_notMem_stratumCoords i.isLt (Nat.lt_succ_self (i : ℕ)))
  let zy : X.Graph (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) l :=
    (((Pi.single (radialCoord k i) a + (productPoint k i (zS.1.1.1, zS.1.2.1) eS.1.1).1, zS.1.1.2),
      (Pi.single (radialCoord k i) b + (productPoint k i (zS.1.1.1, zS.1.2.1) eS.1.1).2,
        zS.1.2.2)), eS.2)
  have hyr : (productPoint k i (zS.1.1.1, zS.1.2.1) eS.1.1).1 (radialCoord k i) = 0 := by
    show linkEmb k i eS.1.1.1 _ + zS.1.1.1 _ = 0
    rw [linkEmb_eq_zero (linkCoord_ne_radialCoord i.isLt), hbi.1, add_zero]
  have hzy : zy ∈ G (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) β := by
    refine (hcol i i'.succ (Or.inl ⟨rfl, rfl⟩) zy ?_).2
      ⟨zS, hzS, eF, heF, a, b, ha, ?_, ?_, heb, heval.symm⟩
    · show (Pi.single (radialCoord k i) a : ℕ → ℝ) (radialCoord k i) + _ < _
      rw [Pi.single_eq_same, hyr, add_zero]
      exact ha1
    · exact Prod.ext ((congrArg (fun v => Pi.single (radialCoord k i) a + (linkEmb k i v + _))
        (congrArg Prod.fst heq).symm).trans (add_assoc _ _ _).symm) rfl
    · exact Prod.ext ((congrArg (fun v => Pi.single (radialCoord k i) b + (linkEmb k i v + _))
        (congrArg Prod.snd heq).symm).trans (add_assoc _ _ _).symm) rfl
  obtain rfl : zy' = zy :=
    (hS _).eq_of_fst hzy' hzy (congrArg Prod.fst hq₂ :)
  have hlab : zE₂.1.2.2.proj = eS.2.proj := hFproj
  rw [hlab] at hF
  obtain ⟨v, hv'⟩ := (hX (i'.castLE i.isLt.le) eS.2.proj.ofTopology).exists_mem_vector hF
    (linkDirection n (i'.castLE i.isLt.le : Fin k) b' eS.2.snd)
    fun d hd => linkDirection_of_lt _ _ _ hd
  -- the point near the corner
  let z : X.Graph ((j.castLE (Nat.succ_le_succ i'.isLt.le)).castLE
      (Nat.succ_le_succ i.isLt.le)) l :=
    (((Pi.single (radialCoord k i') a' +
          (productPoint k (i'.castLE i.isLt.le) (zy.1.1.1, zy.1.2.1) zE₂.1.1).1, zS.1.1.2),
      (Pi.single (radialCoord k i') b' +
          (productPoint k (i'.castLE i.isLt.le) (zy.1.1.1, zy.1.2.1) zE₂.1.1).2, zS.1.2.2)),
      ⟨zF.2.proj, v⟩)
  have hi' : (i' : ℕ) < k := i'.isLt.trans i.isLt
  have hzy' : zy.1.1.1 (radialCoord k i') = 0 := (hsupp _ β zy hzy (radialCoord k i')
    (radialCoord_notMem_stratumCoords hi' (Nat.lt_succ_self (i' : ℕ)))).1
  have hzj : z ∈ G ((j.castLE (Nat.succ_le_succ i'.isLt.le)).castLE
      (Nat.succ_le_succ i.isLt.le)) β := by
    refine (hcol (i'.castLE i.isLt.le) j (Or.inr (Or.inl ⟨rfl, rfl⟩)) z ?_).2
      ⟨zy, hzy, _, hv', a', b', ha', ?_, ?_, rfl, rfl⟩
    · show (Pi.single (radialCoord k i') a' : ℕ → ℝ) (radialCoord k i') +
        (linkEmb k i' zE₂.1.1.1 (radialCoord k i') + zy.1.1.1 (radialCoord k i')) < _
      rw [Pi.single_eq_same, hzy', linkEmb_eq_zero (linkCoord_ne_radialCoord hi'), add_zero,
        add_zero]
      exact ha'1
    · exact Prod.ext ((congrArg (fun v => Pi.single (radialCoord k i') a' + (linkEmb k i' v + _))
        (congrArg Prod.fst hFq).symm).trans (add_assoc _ _ _).symm) rfl
    · exact Prod.ext ((congrArg (fun v => Pi.single (radialCoord k i') b' + (linkEmb k i' v + _))
        (congrArg Prod.snd hFq).symm).trans (add_assoc _ _ _).symm) rfl
  have hza : z.1.1.1 (radialCoord k i) = a := by
    show (Pi.single (radialCoord k i') a' : ℕ → ℝ) (radialCoord k i) +
      (linkEmb k i' zE₂.1.1.1 (radialCoord k i) +
        ((Pi.single (radialCoord k i) a : ℕ → ℝ) (radialCoord k i) +
          (productPoint k i (zS.1.1.1, zS.1.2.1) eS.1.1).1 (radialCoord k i))) = a
    rw [Pi.single_eq_of_ne (by have := i'.isLt; have := i.isLt; unfold radialCoord; omega),
      linkEmb_eq_zero (linkCoord_ne_radialCoord_of_le i'.isLt.le i.isLt), Pi.single_eq_same, hyr,
      add_zero, zero_add, zero_add]
  obtain ⟨zS', hzS', zE, hE, a'', b'', -, h1, h2, h3, h4⟩ :=
    (hcol i (j.castLE (Nat.succ_le_succ i'.isLt.le)) (Or.inr (Or.inr ⟨rfl, rfl⟩)) z
      (by rw [hza]; exact ha1)).1 hzj
  have hst : ∀ j', (i : ℕ) < j' → ∀ (s t : ℝ) (u w : ℕ → ℝ),
      (stratumCoords k j').indicator (Pi.single (radialCoord k i') s + (linkEmb k i' u +
        (Pi.single (radialCoord k i) t + (linkEmb k i eS.1.1.1 + w)))) =
        (stratumCoords k j').indicator w ∧
      (stratumCoords k j').indicator (Pi.single (radialCoord k i') s + (linkEmb k i' u +
        (Pi.single (radialCoord k i) t + (linkEmb k i eS.1.1.2 + w)))) =
        (stratumCoords k j').indicator w := by
    intro j' hj' s t u w
    simp only [Set.indicator_add', indicator_single
      (radialCoord_notMem_stratumCoords hi' (i'.isLt.trans hj')),
      indicator_single (radialCoord_notMem_stratumCoords i.isLt hj'),
      indicator_stratumCoords_linkEmb hi' (i'.isLt.trans hj'),
      indicator_stratumCoords_linkEmb i.isLt hj', zero_add, and_self]
  have hS' : ∀ p ∉ stratumCoords k ((i : ℕ) + 1), zS'.1.1.1 p = 0 ∧ zS'.1.2.1 p = 0 :=
    hsupp i.succ β zS' hzS'
  have hS₀ : ∀ p ∉ stratumCoords k ((i : ℕ) + 1), zS.1.1.1 p = 0 ∧ zS.1.2.1 p = 0 :=
    hsupp i.succ β zS hzS
  obtain rfl : zS' = zS := by
    refine (hS i.succ).eq_of_fst hzS' hzS (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
    · have h := congrArg (fun x => (stratumCoords k ((i : ℕ) + 1)).indicator x.1) h1
      simp only [z, zy, productPoint, Fin.val_castLE] at h
      rw [(hst _ (Nat.lt_succ_self _) _ _ _ _).1,
        indicator_stratumCoords_eq_self fun p hp => (hS₀ p hp).1, Set.indicator_add',
        Set.indicator_add', indicator_single (radialCoord_notMem_stratumCoords i.isLt
          (Nat.lt_succ_self _)), indicator_stratumCoords_linkEmb i.isLt (Nat.lt_succ_self _),
        indicator_stratumCoords_eq_self fun p hp => (hS' p hp).1, zero_add, zero_add] at h
      exact h.symm
    · exact (congrArg (fun x => x.2) h1).symm
    · have h := congrArg (fun x => (stratumCoords k ((i : ℕ) + 1)).indicator x.1) h2
      simp only [z, zy, productPoint, Fin.val_castLE] at h
      rw [(hst _ (Nat.lt_succ_self _) _ _ _ _).2,
        indicator_stratumCoords_eq_self fun p hp => (hS₀ p hp).2, Set.indicator_add',
        Set.indicator_add', indicator_single (radialCoord_notMem_stratumCoords i.isLt
          (Nat.lt_succ_self _)), indicator_stratumCoords_linkEmb i.isLt (Nat.lt_succ_self _),
        indicator_stratumCoords_eq_self fun p hp => (hS' p hp).2, zero_add, zero_add] at h
      exact h.symm
    · exact (congrArg (fun x => x.2) h2).symm
  have hr : (Pi.single (radialCoord k i') a' : ℕ → ℝ) =
      linkEmb k i (Pi.single (radialCoord i i') a') :=
    (linkEmb_single_radialCoord i'.isLt i.isLt.le a').symm
  have hr' : (Pi.single (radialCoord k i') b' : ℕ → ℝ) =
      linkEmb k i (Pi.single (radialCoord i i') b') :=
    (linkEmb_single_radialCoord i'.isLt i.isLt.le b').symm
  have hb'' : a'' = a ∧ b'' = b := by
    constructor
    · have h := congrArg (fun x : TotalInf n l => x.1 (radialCoord k i)) h1
      rw [hza] at h
      simp only [Pi.add_apply, Pi.single_eq_same, linkEmb_eq_zero (linkCoord_ne_radialCoord i.isLt),
        hbi.1, add_zero] at h
      exact h.symm
    · have h := congrArg (fun x : (ℕ → ℝ) × (Fin n → ℝ) => x.1 (radialCoord k i)) h2
      simp only [z, zy, productPoint, Fin.val_castLE, Pi.add_apply, Pi.single_eq_same,
        linkEmb_eq_zero (linkCoord_ne_radialCoord i.isLt),
        linkEmb_eq_zero (linkCoord_ne_radialCoord_of_le i'.isLt.le i.isLt), hbi.2, add_zero,
        zero_add, Pi.single_eq_of_ne (show radialCoord k i ≠ radialCoord k i' by
          have := i'.isLt; have := i.isLt; unfold radialCoord; omega)] at h
      exact h.symm
  obtain ⟨rfl, rfl⟩ := hb''
  have key : ∀ (s t : ℝ) (u v w : ℕ → ℝ),
      linkEmb k i (Pi.single (radialCoord i i') s + (linkEmb i i' u + v)) + w =
        Pi.single (radialCoord k i') s + (linkEmb k i' u + (Pi.single (radialCoord k i) t +
          (linkEmb k i v + w))) - Pi.single (radialCoord k i) t := by
    intro s t u v w
    rw [linkEmb_add i.isLt.le, linkEmb_add i.isLt.le, linkEmb_single_radialCoord i'.isLt i.isLt.le,
      linkEmb_linkEmb i'.isLt i.isLt.le]
    abel
  have hz1 : (zE.1.1.1, zE.1.2.1) = (Pi.single (radialCoord i i') a' +
      (productPoint i i' eS.1.1 zE₂.1.1).1, Pi.single (radialCoord i i') b' +
      (productPoint i i' eS.1.1 zE₂.1.1).2) := by
    refine Prod.ext ?_ ?_ <;> refine linkEmb_injective i.isLt.le ?_
    · refine add_right_cancel (b := zS'.1.1.1) ?_
      refine (eq_sub_of_add_eq ?_).trans (key a' a'' zE₂.1.1.1 eS.1.1.1 zS'.1.1.1).symm
      rw [add_comm, ← add_assoc]
      exact (congrArg (fun x : TotalInf n l => x.1) h1).symm
    · refine add_right_cancel (b := zS'.1.2.1) ?_
      refine (eq_sub_of_add_eq ?_).trans (key b' b'' zE₂.1.1.2 eS.1.1.2 zS'.1.2.1).symm
      rw [add_comm, ← add_assoc]
      exact (congrArg (fun x : (ℕ → ℝ) × (Fin n → ℝ) => x.1) h2).symm
  subst he'
  refine ⟨(zS'.1, (zE.1.1.1, zE.1.2.1)),
    ⟨zS', hzS', (((zE.1.1.1, zE.1.2.1), (b'', zS'.2)), zE.2),
    ⟨zE, hE, rfl, h3, rfl⟩, rfl, rfl⟩, Prod.ext (Prod.ext rfl hz1) ?_⟩
  show productPoint k i (zS'.1.1.1, zS'.1.2.1) (zE.1.1.1, zE.1.2.1) = _
  rw [hz1]
  exact Prod.ext (key a' a'' zE₂.1.1.1 eS.1.1.1 zS'.1.1.1)
    (key b' b'' zE₂.1.1.2 eS.1.1.2 zS'.1.2.1)

/-- Framed strata that are products with the cones give structured strata with the product
walls. -/
theorem SingularityShape.isStratified_productWalls_of_hasCones (hX : ∀ i x, X.IsLink i x)
    (hS : ∀ j : Fin (k + 1), IsStratum (k - (j : ℕ)) I (G j)) (h : X.HasCones I G) :
    X.toStructured.IsStratified I G (X.productWalls G) := by
  obtain ⟨hsupp, hc⟩ := h
  refine ⟨fun j => hS j, hsupp,
    fun i j β => SingularityShape.isWallMap_productWalls hX j β (hS i.succ) (hsupp i.succ β),
    fun i j β => ?_, fun i i' j β => ?_⟩
  · obtain ⟨ε, hεc, hε, hcol⟩ := hc i j β
    refine ⟨ε, hεc, hε, fun z hz => ?_⟩
    rw [SingularityShape.coneGraph_productWalls]
    exact hcol z hz
  · obtain ⟨ε₁, h₁c, h₁, hcol₁⟩ := hc i i'.succ β
    obtain ⟨ε₂, h₂c, h₂, hcol₂⟩ := hc (i'.castLE i.isLt.le) j β
    obtain ⟨ε₃, h₃c, h₃, hcol₃⟩ := hc i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β
    refine ⟨fun q => min (ε₁ q) (min (ε₂ q) (ε₃ q)), h₁c.inf (h₂c.inf h₃c),
      fun q hq => lt_min (h₁ q hq) (lt_min (h₂ q hq) (h₃ q hq)),
      SingularityShape.isNested_productWalls hX hS hsupp i i' j β fun a b hab z hz => ?_⟩
    rcases hab with ⟨ea, eb⟩ | ⟨ea, eb⟩ | ⟨ea, eb⟩ <;> subst ea
    · obtain rfl : b = i'.succ := Fin.ext eb
      exact hcol₁ z (hz.trans_le (min_le_left _ _))
    · obtain rfl : b = j := Fin.ext eb
      exact hcol₂ z (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    · obtain rfl : b = j.castLE (Nat.succ_le_succ i'.isLt.le) := Fin.ext eb
      exact hcol₃ z (hz.trans_le ((min_le_right _ _).trans (min_le_right _ _)))

/-- The strata and product walls of a bordism of a framed shape form a bordism of the structured
shape. -/
theorem SingularityShape.isStratified_productWalls (hX : ∀ i x, X.IsLink i x)
    (h : X.IsTuple I G) : X.toStructured.IsStratified I G (X.productWalls G) :=
  SingularityShape.isStratified_productWalls_of_hasCones hX h.strata h.cones

end Products

end CobordismSingularities
