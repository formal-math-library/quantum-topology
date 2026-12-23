import Canon.Lemmas.Topology.RealInfinityStages
import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.LocalTriviality

noncomputable section

open Filter Set Topology

namespace RealInfinity

/-- Two points of `ℝ^∞` with the same coordinates are equal.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem ext' {x y : RealInfinity} (h : ∀ i, x i = y i) : x = y :=
  Finsupp.ext h

/-- Coordinates of a sum.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem add_apply' (x y : RealInfinity) (i : ℕ) : (x + y) i = x i + y i :=
  Finsupp.add_apply (x : ℕ →₀ ℝ) y i

/-- Coordinates of a scalar multiple.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem smul_apply' (c : ℝ) (x : RealInfinity) (i : ℕ) : (c • x) i = c * x i :=
  Finsupp.smul_apply c (x : ℕ →₀ ℝ) i

/-- Coordinates of a negative.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem neg_apply' (x : RealInfinity) (i : ℕ) : (-x) i = -x i :=
  Finsupp.neg_apply (x : ℕ →₀ ℝ) i

/-- Coordinates of a difference.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem sub_apply' (x y : RealInfinity) (i : ℕ) : (x - y) i = x i - y i :=
  Finsupp.sub_apply (x : ℕ →₀ ℝ) y i

/-- The coordinates of `0`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem zero_apply' (i : ℕ) : (0 : RealInfinity) i = 0 :=
  Finsupp.zero_apply

/-- Every point of `ℝ^∞` lies in some stage `ℝᵏ`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem exists_mem_stage (x : RealInfinity) : ∃ k, x ∈ stage k := by
  refine ⟨(x : ℕ →₀ ℝ).support.sup id + 1, fun i hi ↦ ?_⟩
  by_contra h
  have hs : i ∈ (x : ℕ →₀ ℝ).support := Finsupp.mem_support_iff.2 h
  have := Finset.le_sup (f := id) hs
  simp only [id] at this
  omega

/-- The stages increase.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem stage_mono {k m : ℕ} (h : k ≤ m) : stage k ⊆ stage m :=
  fun _ hx i hi ↦ hx i (le_trans h hi)

/-- Each stage is closed under addition.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem add_mem_stage {k : ℕ} {x y : RealInfinity} (hx : x ∈ stage k) (hy : y ∈ stage k) :
    x + y ∈ stage k := fun i hi ↦ by rw [add_apply', hx i hi, hy i hi, add_zero]

/-- Each stage is closed under scalar multiplication.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem smul_mem_stage {k : ℕ} (c : ℝ) {x : RealInfinity} (hx : x ∈ stage k) :
    c • x ∈ stage k := fun i hi ↦ by rw [smul_apply', hx i hi, mul_zero]

/-- A subset of `ℝ^∞` is open iff its trace on every stage `ℝᵏ` is open.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem isOpen_iff_stage {s : Set RealInfinity} :
    IsOpen s ↔ ∀ k, @IsOpen _ (stageTopology k) (((↑) : stage k → RealInfinity) ⁻¹' s) := by
  exact isOpen_iff_stageTopology s

/-- Each stage inclusion `ℝᵏ → ℝ^∞` is continuous.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem continuous_coe_stage (k : ℕ) :
    @Continuous _ _ (stageTopology k) _ ((↑) : stage k → RealInfinity) := by
  let _ := stageTopology k
  exact continuous_def.2 fun s hs ↦ isOpen_iff_stage.1 hs k

/-- A map out of `ℝ^∞` is continuous if it is continuous on every stage `ℝᵏ`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem continuous_of_forall_stage {Y : Type*} [TopologicalSpace Y] {f : RealInfinity → Y}
    (h : ∀ k, @Continuous _ _ (stageTopology k) _ fun x : stage k ↦ f x) : Continuous f :=
  continuous_def.2 fun _ hs ↦ isOpen_iff_stage.2 fun k ↦ continuous_def.1 (h k) _ hs

/-- A map into `ℝ^∞` with values in one stage `ℝᵏ` and continuous coordinates is continuous.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem continuous_of_mem_stage {Y : Type*} [TopologicalSpace Y] (k : ℕ) {f : Y → RealInfinity}
    (hf : ∀ y, f y ∈ stage k) (hc : ∀ i, Continuous fun y ↦ f y i) : Continuous f := by
  let _ := stageTopology k
  have h1 : Continuous fun y ↦ (⟨f y, hf y⟩ : stage k) :=
    continuous_induced_rng.2 (continuous_pi hc)
  exact (continuous_coe_stage k).comp h1

/-- The coordinates of a point of a stage depend continuously on the point.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem continuous_stage_apply (k i : ℕ) :
    @Continuous _ _ (stageTopology k) _ fun x : stage k ↦ (x : RealInfinity) i := by
  let _ := stageTopology k
  exact (continuous_apply i).comp continuous_induced_dom

/-- The box `{z | ∀ i, |zᵢ - cᵢ| < εᵢ}` about `c` with sides `ε`. For `εᵢ > 0` the boxes about
`0` form a basis of neighbourhoods of `0` in `ℝ^∞` (`hasBasis_nhds_zero`); the sides
may shrink to `0`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Gramlich and Hartnick, Final Group Topologies, Kac-Moody Groups and Pontryagin
Duality, arXiv:math/0603537, Corollary 5.7.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
def box (c : RealInfinity) (ε : ℕ → ℝ) : Set RealInfinity :=
  {z | ∀ i, |z i - c i| < ε i}

/-- Every box is open in `ℝ^∞`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Gramlich and Hartnick, Final Group Topologies, Kac-Moody Groups and Pontryagin
Duality, arXiv:math/0603537, Corollary 5.7.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem isOpen_box (c : RealInfinity) (ε : ℕ → ℝ) : IsOpen (box c ε) := by
  refine isOpen_iff_stage.2 fun k ↦ ?_
  let _ := stageTopology k
  by_cases h : ∀ i, k ≤ i → |c i| < ε i
  · have hpre : ((↑) : stage k → RealInfinity) ⁻¹' box c ε =
        ⋂ i ∈ Finset.range k, {x : stage k | |(x : RealInfinity) i - c i| < ε i} := by
      ext x
      simp only [box, mem_preimage, mem_ofPred_eq, mem_iInter, Finset.mem_range]
      refine ⟨fun hx i _ ↦ hx i, fun hx i ↦ ?_⟩
      by_cases hi : i < k
      · exact hx i hi
      · rw [x.2 i (not_lt.1 hi), zero_sub, abs_neg]
        exact h i (not_lt.1 hi)
    rw [hpre]
    exact isOpen_biInter_finset fun i _ ↦
      isOpen_lt (continuous_abs.comp ((continuous_stage_apply k i).sub continuous_const))
        continuous_const
  · simp only [not_forall, not_lt] at h
    obtain ⟨i, hi, hle⟩ := h
    have hpre : ((↑) : stage k → RealInfinity) ⁻¹' box c ε = ∅ := by
      ext x
      simp only [box, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
        not_lt]
      refine ⟨i, ?_⟩
      rw [x.2 i hi, zero_sub, abs_neg]
      exact hle
    rw [hpre]
    exact isOpen_empty

/-- One step of the inductive choice in the proof of Milnor–Stasheff Lemma 5.5: if an open set
`U ⊆ ℝ^∞` contains the closed box `{z ∈ ℝᵏ | ∀ i < k, |zᵢ| ≤ eᵢ}`, then it contains the closed box
`{z ∈ ℝᵏ⁺¹ | ∀ i < k, |zᵢ| ≤ eᵢ, |z_k| ≤ δ}` for some `δ > 0` (tube lemma).


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §1, p. 1-26, Example
(finite topology).
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem exists_box_step {U : Set RealInfinity} (hU : IsOpen U) (k : ℕ) (e : ℕ → ℝ)
    (hk : ∀ z ∈ stage k, (∀ i < k, |z i| ≤ e i) → z ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ stage (k + 1), (∀ i < k, |z i| ≤ e i) → |z k| ≤ δ → z ∈ U := by
  let _ := stageTopology (k + 1)
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 (isOpen_iff_stage.1 hU (k + 1))
  let K : Set (ℕ → ℝ) := Set.univ.pi fun i ↦ if i < k then Icc (-e i) (e i) else {0}
  have hK : IsCompact K := isCompact_univ_pi fun i ↦ by
    by_cases h : i < k
    · simp only [if_pos h]
      exact isCompact_Icc
    · simp only [if_neg h]
      exact isCompact_singleton
  have hKO : ∀ f ∈ K, f ∈ O := by
    intro f hf
    have hf' : ∀ i, k ≤ i → f i = 0 := fun i hi ↦ by
      have := hf i (mem_univ i)
      simp only [if_neg (not_lt.2 hi), mem_singleton_iff] at this
      exact this
    let z : RealInfinity := Finsupp.onFinset (Finset.range k) f fun i hi ↦
      Finset.mem_range.2 (by by_contra h; exact hi (hf' i (not_lt.1 h)))
    have hz : ∀ i, z i = f i := fun i ↦ Finsupp.onFinset_apply
    have hzk : z ∈ stage k := fun i hi ↦ by rw [hz]; exact hf' i hi
    have hzU : z ∈ U := hk z hzk fun i hi ↦ by
      have := hf i (mem_univ i)
      simp only [if_pos hi, mem_Icc] at this
      rw [hz]
      exact abs_le.2 this
    have hmem : (⟨z, stage_mono (Nat.le_succ k) hzk⟩ : stage (k + 1)) ∈
        (fun x : stage (k + 1) ↦ ⇑(x : RealInfinity)) ⁻¹' O := by
      rw [hOU]
      exact hzU
    have hzf : ⇑z = f := funext hz
    rw [← hzf]
    exact hmem
  have hn : IsOpen {p : (ℕ → ℝ) × ℝ | Function.update p.1 k p.2 ∈ O} :=
    hO.preimage (continuous_update k)
  have hsub : K ×ˢ ({0} : Set ℝ) ⊆ {p : (ℕ → ℝ) × ℝ | Function.update p.1 k p.2 ∈ O} := by
    rintro ⟨f, t⟩ ⟨hf, ht⟩
    rw [mem_singleton_iff] at ht
    subst ht
    have hfk : f k = 0 := by
      have := hf k (mem_univ k)
      simp only [lt_irrefl, if_false, mem_singleton_iff] at this
      exact this
    show Function.update f k 0 ∈ O
    rw [← hfk, Function.update_eq_self]
    exact hKO f hf
  obtain ⟨u, v, -, hv, hKu, h0v, huv⟩ :=
    generalized_tube_lemma hK (isCompact_singleton (x := (0 : ℝ))) hn hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨δ / 2, half_pos hδ, fun z hz hb hzk ↦ ?_⟩
  let f : ℕ → ℝ := Function.update (⇑z) k 0
  have hfK : f ∈ K := fun i _ ↦ by
    by_cases hik : i = k
    · subst hik
      simp [f]
    · simp only [f, Function.update_of_ne hik]
      by_cases hi : i < k
      · simp only [if_pos hi, mem_Icc]
        exact abs_le.1 (hb i hi)
      · simp only [if_neg hi, mem_singleton_iff]
        exact hz i (by omega)
  have hzv : z k ∈ v := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith)
  have hp := huv (mk_mem_prod (hKu hfK) hzv)
  simp only [mem_ofPred_eq, f, Function.update_idem, Function.update_eq_self] at hp
  have hmem : (⟨z, hz⟩ : stage (k + 1)) ∈ (fun x : stage (k + 1) ↦ ⇑(x : RealInfinity)) ⁻¹' O :=
    hp
  rw [hOU] at hmem
  exact hmem

/-- Every open set of `ℝ^∞` containing `0` contains a box `{z | ∀ i, |zᵢ| < εᵢ}` with all
`εᵢ > 0`: the sides are chosen one coordinate at a time, as the compact neighbourhoods are in the
proof of Milnor–Stasheff Lemma 5.5.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §1, p. 1-26, Example
(finite topology).
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem exists_box_subset {U : Set RealInfinity} (hU : IsOpen U) (h0 : (0 : RealInfinity) ∈ U) :
    ∃ ε : ℕ → ℝ, (∀ i, 0 < ε i) ∧ box 0 ε ⊆ U := by
  choose δ hδpos hδU using exists_box_step hU
  have good0 : ∀ z ∈ stage 0, (∀ i < 0, |z i| ≤ (fun _ ↦ (1 : ℝ)) i) → z ∈ U := by
    intro z hz _
    have : z = 0 := ext' fun i ↦ by rw [hz i (Nat.zero_le i), zero_apply']
    rw [this]
    exact h0
  let seq : (k : ℕ) → {e : ℕ → ℝ // (∀ i, 0 < e i) ∧
      ∀ z ∈ stage k, (∀ i < k, |z i| ≤ e i) → z ∈ U} := fun k ↦
    Nat.rec (motive := fun k ↦ {e : ℕ → ℝ // (∀ i, 0 < e i) ∧
        ∀ z ∈ stage k, (∀ i < k, |z i| ≤ e i) → z ∈ U})
      ⟨fun _ ↦ 1, fun _ ↦ one_pos, good0⟩
      (fun k s ↦ ⟨Function.update s.1 k (δ k s.1 s.2.2), fun i ↦ by
          by_cases hik : i = k
          · subst hik
            rw [Function.update_self]
            exact hδpos _ _ _
          · rw [Function.update_of_ne hik]
            exact s.2.1 i,
        fun z hz hb ↦ hδU k s.1 s.2.2 z hz
          (fun i hi ↦ by
            have := hb i (by omega)
            rwa [Function.update_of_ne (by omega)] at this)
          (by
            have := hb k (by omega)
            rwa [Function.update_self] at this)⟩) k
  let ε : ℕ → ℝ := fun i ↦ (seq (i + 1)).1 i
  have hcons : ∀ k i, i < k → (seq k).1 i = ε i := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · rw [← ih i h]
        show Function.update (seq k).1 k _ i = _
        rw [Function.update_of_ne (ne_of_lt h)]
      · subst h
        rfl
  refine ⟨ε, fun i ↦ (seq (i + 1)).2.1 i, fun z hz ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_mem_stage z
  refine (seq k).2.2 z hk fun i hi ↦ ?_
  rw [hcons k i hi]
  have := hz i
  rw [zero_apply', sub_zero] at this
  exact le_of_lt this

/-- The boxes `{z | ∀ i, |zᵢ| < εᵢ}`, `εᵢ > 0`, form a basis of neighbourhoods of `0` in `ℝ^∞`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Gramlich and Hartnick, Final Group Topologies, Kac-Moody Groups and Pontryagin
Duality, arXiv:math/0603537, Corollary 5.7.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem hasBasis_nhds_zero :
    (𝓝 (0 : RealInfinity)).HasBasis (fun ε : ℕ → ℝ ↦ ∀ i, 0 < ε i) (box 0) := by
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨ε, hε, hb⟩ ↦ mem_of_superset
    ((isOpen_box 0 ε).mem_nhds fun i ↦ ?_) hb⟩⟩
  · obtain ⟨V, hVU, hV, h0⟩ := mem_nhds_iff.1 hU
    obtain ⟨ε, hε, hb⟩ := exists_box_subset hV h0
    exact ⟨ε, hε, hb.trans hVU⟩
  · rw [zero_apply', sub_zero, abs_zero]
    exact hε i

/-- Translation `z ↦ a + z` is continuous on `ℝ^∞`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem continuous_const_add' (a : RealInfinity) : Continuous fun z : RealInfinity ↦ a + z := by
  obtain ⟨m, hm⟩ := exists_mem_stage a
  refine continuous_of_forall_stage fun k ↦ ?_
  let _ := stageTopology k
  refine continuous_of_mem_stage (max k m)
    (fun z ↦ add_mem_stage (stage_mono (le_max_right k m) hm) (stage_mono (le_max_left k m) z.2))
    fun i ↦ ?_
  simp only [add_apply']
  exact continuous_const.add (continuous_stage_apply k i)

/-- Scaling `z ↦ c • z` is continuous on `ℝ^∞`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem continuous_const_smul' (c : ℝ) : Continuous fun z : RealInfinity ↦ c • z := by
  refine continuous_of_forall_stage fun k ↦ ?_
  let _ := stageTopology k
  refine continuous_of_mem_stage k (fun z ↦ smul_mem_stage c z.2) fun i ↦ ?_
  simp only [smul_apply']
  exact continuous_const.mul (continuous_stage_apply k i)

/-- For a fixed vector `m`, the ray map `a ↦ a • m`, `ℝ → ℝ^∞`, is continuous.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem continuous_smul_const' (m : RealInfinity) : Continuous fun a : ℝ ↦ a • m := by
  obtain ⟨k, hk⟩ := exists_mem_stage m
  refine continuous_of_mem_stage k (fun a ↦ smul_mem_stage a hk) fun i ↦ ?_
  simp only [smul_apply']
  exact continuous_id.mul continuous_const

/-- `ℝ^∞` with the direct-limit topology is a topological additive group.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
scoped instance instIsTopologicalAddGroup : IsTopologicalAddGroup RealInfinity := by
  refine IsTopologicalAddGroup.of_comm_of_nhds_zero ?_ ?_ ?_
  · rw [(hasBasis_nhds_zero.prod hasBasis_nhds_zero).tendsto_iff hasBasis_nhds_zero]
    intro ε hε
    refine ⟨(fun i ↦ ε i / 2, fun i ↦ ε i / 2), ⟨fun i ↦ half_pos (hε i),
      fun i ↦ half_pos (hε i)⟩, fun p hp i ↦ ?_⟩
    have h1 := hp.1 i
    have h2 := hp.2 i
    simp only [zero_apply', sub_zero] at h1 h2 ⊢
    show |(p.1 + p.2) i| < ε i
    rw [add_apply']
    calc |p.1 i + p.2 i| ≤ |p.1 i| + |p.2 i| := abs_add_le _ _
      _ < ε i / 2 + ε i / 2 := add_lt_add h1 h2
      _ = ε i := add_halves _
  · rw [hasBasis_nhds_zero.tendsto_iff hasBasis_nhds_zero]
    intro ε hε
    refine ⟨ε, hε, fun z hz i ↦ ?_⟩
    have := hz i
    simp only [zero_apply', sub_zero] at this ⊢
    rw [neg_apply', abs_neg]
    exact this
  · intro x₀
    let h : RealInfinity ≃ₜ RealInfinity :=
      { toEquiv := Equiv.addLeft x₀
        continuous_toFun := continuous_const_add' x₀
        continuous_invFun := continuous_const_add' (-x₀) }
    have := h.map_nhds_eq 0
    change map (fun x ↦ x₀ + x) (𝓝 0) = 𝓝 (x₀ + 0) at this
    rw [add_zero] at this
    exact this.symm

/-- `ℝ^∞` with the direct-limit topology is a topological vector space: scalar multiplication
`ℝ × ℝ^∞ → ℝ^∞` is continuous.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
scoped instance instContinuousSMul : ContinuousSMul ℝ RealInfinity := by
  refine ContinuousSMul.of_nhds_zero ?_ (fun m ↦ ?_) (fun a ↦ ?_)
  · rw [((Metric.nhds_basis_ball (x := (0 : ℝ))).prod hasBasis_nhds_zero).tendsto_iff
      hasBasis_nhds_zero]
    intro ε hε
    refine ⟨(1, ε), ⟨one_pos, hε⟩, fun p hp i ↦ ?_⟩
    have h1 : |p.1| < 1 := by
      have := hp.1
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at this
    have h2 := hp.2 i
    simp only [zero_apply', sub_zero] at h2 ⊢
    rw [smul_apply', abs_mul]
    calc |p.1| * |p.2 i| ≤ 1 * |p.2 i| := mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
      _ = |p.2 i| := one_mul _
      _ < ε i := h2
  · have := (continuous_smul_const' m).tendsto 0
    rwa [zero_smul] at this
  · have := (continuous_const_smul' a).tendsto 0
    rwa [smul_zero] at this

/-- `ℝ^∞` is Hausdorff: the coordinate map `ℝ^∞ → ℝ^ℕ` is continuous and injective.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of Direct Limit Lie Theory, arXiv:math/0403093, 1.8; Friedman,
Singular intersection homology.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
scoped instance instT2Space : T2Space RealInfinity := by
  refine T2Space.of_injective_continuous (f := fun x : RealInfinity ↦ (⇑x : ℕ → ℝ))
    (fun x y h ↦ ext' fun i ↦ congrFun h i) ?_
  refine continuous_of_forall_stage fun k ↦ ?_
  let _ := stageTopology k
  exact continuous_pi fun i ↦ continuous_stage_apply k i

/-- The standard bilinear form `⟪x, y⟫ = ∑ᵢ xᵢ yᵢ` on `ℝ^∞` (a finite sum, over the support of
`x`), defined directly: no inner product space structure is put on `ℝ^∞`. It is symmetric
(`form_comm`), positive definite (`form_self_pos`) and continuous for the direct-limit topology
(`continuous_form`).


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, §1.5 and Example 1.1.4 (the orthogonal
projection `p : ℝ^∞ → X₀`).
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
def form : LinearMap.BilinForm ℝ RealInfinity :=
  have hs : ∀ {k : ℕ} {x : RealInfinity}, x ∈ stage k → ∀ y : RealInfinity,
      ((x : ℕ →₀ ℝ).sum fun i a ↦ a * y i) = ∑ i ∈ Finset.range k, x i * y i := by
    intro k x hx y
    refine Finsupp.sum_of_support_subset _ (fun i hi ↦ ?_) _ fun i _ ↦ zero_mul _
    rw [Finset.mem_range]
    by_contra h
    exact (Finsupp.mem_support_iff.1 hi) (hx i (not_lt.1 h))
  LinearMap.mk₂ ℝ (fun x y ↦ (x : ℕ →₀ ℝ).sum fun i a ↦ a * y i)
    (fun x₁ x₂ y ↦ by
      obtain ⟨k, h1⟩ := exists_mem_stage x₁
      obtain ⟨m, h2⟩ := exists_mem_stage x₂
      have h1' := stage_mono (le_max_left k m) h1
      have h2' := stage_mono (le_max_right k m) h2
      rw [hs (add_mem_stage h1' h2'), hs h1', hs h2', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [add_apply', add_mul])
    (fun c x y ↦ by
      obtain ⟨k, hk⟩ := exists_mem_stage x
      rw [hs (smul_mem_stage c hk), hs hk, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_apply', mul_assoc])
    (fun x y₁ y₂ ↦ by
      obtain ⟨k, hk⟩ := exists_mem_stage x
      rw [hs hk, hs hk, hs hk, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [add_apply', mul_add])
    (fun c x y ↦ by
      obtain ⟨k, hk⟩ := exists_mem_stage x
      rw [hs hk, hs hk, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_apply']; ring)

/-- The value of the standard form.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem form_apply (x y : RealInfinity) : form x y = (x : ℕ →₀ ℝ).sum fun i a ↦ a * y i :=
  rfl

/-- On the stage `ℝᵏ` the standard form is the finite sum `∑_{i < k} xᵢ yᵢ`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem form_eq_sum_range {k : ℕ} {x : RealInfinity} (hx : x ∈ stage k) (y : RealInfinity) :
    form x y = ∑ i ∈ Finset.range k, x i * y i := by
  rw [form_apply]
  refine Finsupp.sum_of_support_subset _ (fun i hi ↦ ?_) _ fun i _ ↦ zero_mul _
  rw [Finset.mem_range]
  by_contra h
  exact (Finsupp.mem_support_iff.1 hi) (hx i (not_lt.1 h))

/-- The standard form is symmetric.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem form_comm (x y : RealInfinity) : form x y = form y x := by
  obtain ⟨k, hk⟩ := exists_mem_stage x
  obtain ⟨m, hm⟩ := exists_mem_stage y
  rw [form_eq_sum_range (stage_mono (le_max_left k m) hk),
    form_eq_sum_range (stage_mono (le_max_right k m) hm)]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The standard form is positive definite.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem form_self_pos {x : RealInfinity} (hx : x ≠ 0) : 0 < form x x := by
  obtain ⟨k, hk⟩ := exists_mem_stage x
  rw [form_eq_sum_range hk]
  have hi : ∃ i, x i ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    exact hx (ext' fun i ↦ by rw [h i, zero_apply'])
  obtain ⟨i, hi⟩ := hi
  have hik : i < k := by
    by_contra h
    exact hi (hk i (not_lt.1 h))
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
    ⟨i, Finset.mem_range.2 hik, mul_self_pos.2 hi⟩

/-- For fixed `y`, the map `x ↦ ⟪x, y⟫` is continuous on `ℝ^∞`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem continuous_form_left (y : RealInfinity) : Continuous fun x : RealInfinity ↦ form x y := by
  refine continuous_of_forall_stage fun k ↦ ?_
  let _ := stageTopology k
  have h : (fun x : stage k ↦ form (x : RealInfinity) y) =
      fun x : stage k ↦ ∑ i ∈ Finset.range k, (x : RealInfinity) i * y i :=
    funext fun x ↦ form_eq_sum_range x.2 y
  rw [h]
  exact continuous_finsetSum _ fun i _ ↦ (continuous_stage_apply k i).mul continuous_const

/-- The quadratic form `x ↦ ⟪x, x⟫` is continuous on `ℝ^∞`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem continuous_form_self : Continuous fun x : RealInfinity ↦ form x x := by
  refine continuous_of_forall_stage fun k ↦ ?_
  let _ := stageTopology k
  have h : (fun x : stage k ↦ form (x : RealInfinity) x) =
      fun x : stage k ↦ ∑ i ∈ Finset.range k, (x : RealInfinity) i * (x : RealInfinity) i :=
    funext fun x ↦ form_eq_sum_range x.2 _
  rw [h]
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_stage_apply k i).mul (continuous_stage_apply k i)

/-- The standard form `ℝ^∞ × ℝ^∞ → ℝ` is jointly continuous (by polarisation, from the continuity
of the quadratic form and of addition).


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem continuous_form : Continuous fun p : RealInfinity × RealInfinity ↦ form p.1 p.2 := by
  have hpol : ∀ x y : RealInfinity,
      form x y = (form (x + y) (x + y) - form (x - y) (x - y)) / 4 := by
    intro x y
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    rw [form_comm y x]
    ring
  have h : (fun p : RealInfinity × RealInfinity ↦ form p.1 p.2) = fun p ↦
      (form (p.1 + p.2) (p.1 + p.2) - form (p.1 - p.2) (p.1 - p.2)) / 4 :=
    funext fun p ↦ hpol p.1 p.2
  rw [h]
  exact ((continuous_form_self.comp continuous_add).sub
    (continuous_form_self.comp continuous_sub)).div_const 4

variable (X : Submodule ℝ RealInfinity) [FiniteDimensional ℝ X]

/-- The Gram map of a finite-dimensional subspace `X ⊆ ℝ^∞`: `v ↦ (⟪v, bⱼ⟫)ⱼ`, for the basis `b`
of `X` chosen by `Module.finBasis`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
def gramMap : RealInfinity →ₗ[ℝ] (Fin (Module.finrank ℝ X) → ℝ) :=
  LinearMap.pi fun j ↦ form.flip (Module.finBasis ℝ X j : RealInfinity)

/-- The value of the Gram map.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem gramMap_apply (v : RealInfinity) (j : Fin (Module.finrank ℝ X)) :
    gramMap X v j = form v (Module.finBasis ℝ X j) :=
  rfl

/-- On `X` itself the Gram map is injective (the form is positive definite).


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem gramMap_comp_subtype_injective : Function.Injective (gramMap X ∘ₗ X.subtype) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  have hψ : (form (w : RealInfinity)).comp X.subtype = 0 :=
    (Module.finBasis ℝ X).ext fun j ↦ by
      have := congrFun hw j
      simpa [gramMap_apply] using this
  have h0 : form (w : RealInfinity) w = 0 := by
    have := LinearMap.congr_fun hψ w
    simpa using this
  by_contra hne
  exact (form_self_pos fun h ↦ hne (Subtype.ext h)).ne' h0

/-- The Gram map restricted to `X`, as a linear isomorphism `X ≃ ℝⁿ`, `n = dim X`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
def gramEquiv : X ≃ₗ[ℝ] (Fin (Module.finrank ℝ X) → ℝ) :=
  LinearMap.linearEquivOfInjective (gramMap X ∘ₗ X.subtype) (gramMap_comp_subtype_injective X)
    (by rw [Module.finrank_fin_fun])

/-- The orthogonal projection `p : ℝ^∞ → X` onto a finite-dimensional subspace `X`, for the
standard form: `p v` is the unique point of `X` with `⟪p v, w⟫ = ⟪v, w⟫` for all `w ∈ X`
(`form_orthProj`, `orthProj_eq_of_forall`). It is a continuous linear map for the direct-limit
topology of `ℝ^∞`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, §1.5 (the orthogonal projection `p :
ℝ^∞ → X₀`).
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
def orthProj : RealInfinity →L[ℝ] X :=
  ⟨(gramEquiv X).symm.toLinearMap ∘ₗ gramMap X, by
    have h1 : Continuous ((gramEquiv X).symm.toLinearMap) :=
      LinearMap.continuous_of_finiteDimensional _
    have h2 : Continuous (gramMap X) :=
      continuous_pi fun j ↦ continuous_form_left _
    exact h1.comp h2⟩

/-- The Gram map does not see the difference between `v` and its projection.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem gramMap_orthProj (v : RealInfinity) :
    gramMap X (orthProj X v : RealInfinity) = gramMap X v :=
  (gramEquiv X).apply_symm_apply (gramMap X v)

/-- The defining property of the orthogonal projection: `⟪p v, w⟫ = ⟪v, w⟫` for `w ∈ X`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem form_orthProj (v : RealInfinity) {w : RealInfinity} (hw : w ∈ X) :
    form (orthProj X v : RealInfinity) w = form v w := by
  have h : (form (orthProj X v : RealInfinity)).comp X.subtype = (form v).comp X.subtype :=
    (Module.finBasis ℝ X).ext fun j ↦ by
      have := congrFun (gramMap_orthProj X v) j
      simpa [gramMap_apply] using this
  exact LinearMap.congr_fun h ⟨w, hw⟩

/-- `v - p v` is orthogonal to `X`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem form_sub_orthProj (v : RealInfinity) {w : RealInfinity} (hw : w ∈ X) :
    form (v - orthProj X v) w = 0 := by
  rw [map_sub form v (orthProj X v : RealInfinity), LinearMap.sub_apply, form_orthProj X v hw,
    sub_self]

/-- Uniqueness: a point `u ∈ X` with `⟪u, w⟫ = ⟪v, w⟫` for all `w ∈ X` is the projection of `v`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem orthProj_eq_of_forall (v : RealInfinity) {u : RealInfinity} (hu : u ∈ X)
    (h : ∀ w ∈ X, form u w = form v w) : (orthProj X v : RealInfinity) = u := by
  have hd : (orthProj X v : RealInfinity) - u ∈ X := X.sub_mem (orthProj X v).2 hu
  have h0 : form ((orthProj X v : RealInfinity) - u) ((orthProj X v : RealInfinity) - u) = 0 := by
    rw [map_sub form (orthProj X v : RealInfinity) u, LinearMap.sub_apply,
      form_orthProj X v hd, h _ hd, sub_self]
  by_contra hne
  exact (form_self_pos (sub_ne_zero.2 hne)).ne' h0

/-- The orthogonal projection fixes the points of `X`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem orthProj_of_mem {v : RealInfinity} (hv : v ∈ X) : (orthProj X v : RealInfinity) = v :=
  orthProj_eq_of_forall X v hv fun _ _ ↦ rfl

end RealInfinity
