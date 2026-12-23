/-
Tests for the topology on the vertices of the spaces of embedded bordisms.
-/
import Canon.Bordism.Higher.VertexSpace
import Canon.Bordism.Higher.SubmanifoldSpace.Sanity
import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.Bordism.Higher.GraphBox
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Tests for the topology on the vertices of the spaces of embedded bordisms

A vertex is known from its rescaled submanifold and its intervals, so the map defining the
topology is an embedding and the space is `T1`; the end points of every interval, the inner ones
included, are continuous. The boxes `(a, a + 1)^d` form a continuous family in `a`: all of them
rescale to the whole unit cube. The rescaled submanifold of the box `(a, b)^d` is the whole unit
cube, whatever `a` and `b`. The line `v = t - c` over `(a, b)` rescales to the line
`v = a + (b - a) t - c` over `(0, 1)`, and such lines move continuously with `c`.
-/

noncomputable section

namespace HigherBord

namespace VertexSpaceSanity

open Set Filter
open scoped ContDiff Topology

variable {r n d : ℕ} {k : Fin d → ℕ}

/-- The pair that defines the topology, with the submanifold as a point of its space. -/
def pair (σ : PBordVertexSpace r n d k) :
    ↥(SubmanifoldSpace (unitSlab r d) n) × (∀ i, (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ)) :=
  (PBordSimplex.rescaled σ, PBordSimplex.endPoints σ)

theorem isInducing_pair : Topology.IsInducing (pair (r := r) (n := n) (k := k)) := ⟨rfl⟩

/-- The end points of all the intervals depend continuously on the vertex. -/
theorem continuous_endPoints :
    Continuous fun σ : PBordVertexSpace r n d k => PBordSimplex.endPoints σ :=
  continuous_snd.comp isInducing_pair.continuous

/-- The rescaled submanifold and the intervals determine the vertex: the map that topologises
the vertices is an inclusion. -/
theorem injective_pair : Function.Injective (pair (r := r) (n := n) (k := k)) := by
  intro σ τ h
  have hend : PBordSimplex.endPoints σ = PBordSimplex.endPoints τ := congrArg Prod.snd h
  have hI : σ.I = τ.I := funext fun i => IntSimplex.ext
    (funext fun j => funext fun s => by
      rw [ExtSimplex.eq_vertex_zero s]; exact congrFun (congrArg Prod.fst (congrFun hend i)) j)
    (funext fun j => funext fun s => by
      rw [ExtSimplex.eq_vertex_zero s]; exact congrFun (congrArg Prod.snd (congrFun hend i)) j)
  have hM : σ.unscale ⁻¹' σ.base = τ.unscale ⁻¹' τ.base :=
    congrArg Subtype.val (congrArg Prod.fst h)
  have hside : σ.side = τ.side := funext fun i => by simp only [PBordSimplex.side, hI]
  have hun : σ.unscale = τ.unscale := funext fun y => by simp only [PBordSimplex.unscale, hside]
  have hsurj : Function.Surjective σ.unscale := fun y =>
    ⟨(y.1, fun i => (y.2 i - (σ.side i).1) / (σ.side i).2), Prod.ext rfl (funext fun i => by
      simp only [PBordSimplex.unscale, mul_div_cancel₀ _ (σ.side_pos i).ne']; ring)⟩
  rw [← hun] at hM
  have hbase : σ.base = τ.base := hsurj.preimage_injective hM
  refine PBordSimplex.ext hI (Set.ext fun x => ?_)
  obtain ⟨v, t, s⟩ := x
  rw [ExtSimplex.eq_vertex_zero s]
  exact Set.ext_iff.1 hbase (v, t)

theorem isEmbedding_pair : Topology.IsEmbedding (pair (r := r) (n := n) (k := k)) :=
  ⟨isInducing_pair, injective_pair⟩

theorem isOpen_unitSlab : IsOpen (unitSlab r d) := by
  rw [unitSlab, ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage ((continuous_apply i).comp continuous_snd)

/-- The vertices form a `T1` space. -/
theorem t1Space : T1Space (PBordVertexSpace r n d k) := by
  have := SubmanifoldSpaceSanity.t1Space (d := n) (isOpen_unitSlab (r := r) (d := d))
  exact isEmbedding_pair.t1Space

/-- The box `(a, b)^d`, with one interval in each direction, as a vertex of the bordisms of
dimension `d` in `ℝ^0 × ℝ^d`. -/
def boxVertex (d : ℕ) (a b : ℝ) (h : a < b) : PBordVertexSpace 0 d d fun _ => 0 :=
  PBordSimplex.box fun _ : Fin d => IntSimplex.const 0 0 a b h

/-- Every box rescales to the whole unit cube. -/
theorem rescaled_boxVertex (d : ℕ) (a b : ℝ) (h : a < b) :
    Subtype.val (PBordSimplex.rescaled (boxVertex d a b h)) = unitSlab 0 d := by
  refine subset_antisymm (PBordSimplex.rescaled (boxVertex d a b h)).2.1 fun y hy i => ?_
  obtain ⟨h0, h1⟩ := hy i
  have hw : 0 < b - a := sub_pos.2 h
  show a < a + (b - a) * y.2 i ∧ a + (b - a) * y.2 i < b
  exact ⟨by nlinarith, by nlinarith⟩

/-- The box `(a, a + 1)^d` depends continuously on `a`. -/
theorem continuous_slidingBox (d : ℕ) :
    Continuous fun a : ℝ => boxVertex d a (a + 1) (lt_add_one a) := by
  refine isInducing_pair.continuous_iff.2 (Continuous.prodMk ?_ ?_)
  · exact continuous_of_const fun a a' =>
      Subtype.ext ((rescaled_boxVertex d a _ _).trans (rescaled_boxVertex d a' _ _).symm)
  · exact continuous_pi fun i => (continuous_pi fun _ => continuous_id).prodMk
      (continuous_pi fun _ => continuous_id.add continuous_const)

/-- The intervals are not rescaled: boxes with different end points are different points of the
space, and a neighbourhood of one misses the other. -/
theorem not_specializes_boxVertex (d : ℕ) [NeZero d] {a a' : ℝ} (h : a ≠ a') :
    ¬ boxVertex d a (a + 1) (lt_add_one a) ⤳ boxVertex d a' (a' + 1) (lt_add_one a') := by
  intro hsp
  exact h (congrFun (congrArg Prod.fst (congrFun
    ((hsp.map continuous_endPoints).eq) (0 : Fin d))) 0)

/-! ### Moving submanifolds -/

/-- The height of a point of the box, as a linear form. -/
abbrev height : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0

/-- The line `v = t - c` over the interval `(a, b)`, as a vertex of the bordisms of dimension one
in `ℝ × ℝ`. -/
def lineVertex (c a b : ℝ) (h : a < b) : PBordVertexSpace 1 1 1 fun _ => 0 :=
  let I : Fin 1 → IntSimplex 0 0 := fun _ => IntSimplex.const 0 0 a b h
  { I := I
    M := {x | x.2 ∈ boxFamily I ∧ x.1 0 = height x.2.1 - c}
    subset_box := fun _ hx => hx.1
    isBounded := isBounded_fst_graphBox height I c
    isClosed := fun _ hx hbox => mem_graphBox_of_mem_closure height I c hx hbox
    proper := fun _ hK hKc => isCompact_inter_preimage_of_isBounded
      (isBounded_fst_graphBox height I c)
      (fun _ hx hbox => mem_graphBox_of_mem_closure height I c hx hbox) hK hKc
    submersion := fun x hx => isSubmersiveOnAt_graphBox_simplexProj height I c x hx.1 hx.2
    cut_submersive := fun i _ x hx _ _ =>
      isSubmersiveOnAt_graphBox_cutProj height I c i x hx.1 hx.2 }

/-- The box rescaling moves the line `v = t - c` over `(a, b)` to the line
`v = a + (b - a) t - c` over `(0, 1)`. -/
theorem mem_rescaled_lineVertex {c a b : ℝ} (h : a < b) {y : (Fin 1 → ℝ) × (Fin 1 → ℝ)} :
    y ∈ Subtype.val (PBordSimplex.rescaled (lineVertex c a b h)) ↔
      y.2 0 ∈ Ioo (0 : ℝ) 1 ∧ y.1 0 = a + (b - a) * y.2 0 - c := by
  refine ⟨fun hy => ⟨(PBordSimplex.rescaled (lineVertex c a b h)).2.1 hy 0, hy.2⟩,
    fun hy => ⟨fun i => ?_, hy.2⟩⟩
  obtain ⟨⟨h0, h1⟩, -⟩ := hy
  have hw : 0 < b - a := sub_pos.2 h
  rw [Fin.fin_one_eq_zero i]
  show a < a + (b - a) * y.2 0 ∧ a + (b - a) * y.2 0 < b
  exact ⟨by nlinarith, by nlinarith⟩

/-- The lines `v = t - c` over `(0, 1)` move continuously to `v = t` as `c` tends to `0`: the
submanifold of a vertex may move. -/
theorem tendsto_movingLine : Tendsto (fun c : ℝ => lineVertex c 0 1 one_pos) (𝓝 0)
    (𝓝 (lineVertex 0 0 1 one_pos)) := by
  refine isInducing_pair.tendsto_nhds_iff.2 ?_
  refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
  refine tendsto_nhds.2 fun s hs hmem => ?_
  let L := PBordSimplex.rescaled (lineVertex 0 0 1 one_pos)
  obtain ⟨K, k, ε, hK, hKU, hεc, hε, hsub⟩ := SubmanifoldSpaceSanity.isOpen_iff.1 hs L hmem
  have hT : IsCompact ((fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) => y.2 0) '' K) :=
    hK.image (by fun_prop)
  obtain ⟨η, hη, hη2, hKη⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ p ∈ K, η ≤ p.2 0 ∧ p.2 0 ≤ 1 - η := by
    obtain ⟨l, hl⟩ : ∃ l : ℝ, 0 < l ∧ ∀ t ∈ (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) => y.2 0) '' K,
        l ≤ t ∧ t ≤ 1 - l := by
      rcases Set.eq_empty_or_nonempty ((fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) => y.2 0) '' K) with
        he | hne
      · exact ⟨1, one_pos, by simp [he]⟩
      obtain ⟨p, hp, hlo⟩ := hT.exists_isMinOn hne continuousOn_id
      obtain ⟨q, hq, hhi⟩ := hT.exists_isMaxOn hne continuousOn_id
      obtain ⟨p', hp', hpe⟩ := id hp
      obtain ⟨q', hq', hqe⟩ := id hq
      have hp1 : 0 < p := hpe ▸ (hKU hp' 0).1
      have hq1 : q < 1 := hqe ▸ (hKU hq' 0).2
      refine ⟨min p (1 - q), lt_min hp1 (sub_pos.2 hq1), fun z hz => ⟨?_, ?_⟩⟩
      · exact (min_le_left _ _).trans (hlo hz)
      · have h1 : z ≤ q := hhi hz
        have h2 : min p (1 - q) ≤ 1 - q := min_le_right _ _
        linarith
    refine ⟨min l (1 / 4), lt_min hl.1 (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun p hp => ?_⟩
    have := hl.2 _ ⟨p, hp, rfl⟩
    constructor <;> linarith [min_le_left l (1 / 4)]
  let φ : ContDiffBump (1 / 2 : ℝ) :=
    ⟨1 / 2 - η, 1 / 2 - η / 2, by linarith, by linarith⟩
  have hφ1 : ∀ t, η ≤ t → t ≤ 1 - η → φ t = 1 := fun t h1 h2 => φ.one_of_mem_closedBall <| by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> simp only [φ] <;> linarith
  let G : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
    fun y => (fun _ => -φ (y.2 0), 0)
  have hG : ContDiff ℝ ∞ G := by
    refine (contDiff_pi.2 fun _ => (φ.contDiff.comp ?_).neg).prodMk contDiff_const
    fun_prop
  let S : Set L.1 := {x | η / 2 ≤ x.1.2 0 ∧ x.1.2 0 ≤ 1 - η / 2}
  have hzero : ∀ x : L.1, x ∉ S → ∀ i, iteratedFDeriv ℝ i G x.1 = 0 := by
    intro x hx i
    have hout : x.1.2 0 ∈ (tsupport φ)ᶜ := by
      rw [φ.tsupport_eq, mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, abs_le]
      simp only [φ]
      intro h
      exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
    have hc : Continuous fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) => y.2 0 := by fun_prop
    have hev : G =ᶠ[𝓝 x.1] fun _ => 0 := by
      filter_upwards [((isClosed_tsupport φ).isOpen_compl.preimage hc).mem_nhds hout] with p hp
      simp [G, image_eq_zero_of_notMem_tsupport hp, Prod.ext_iff, funext_iff]
    rw [(hev.iteratedFDeriv ℝ i).self_of_nhds]
    simp
  have hSc : IsCompact S := by
    let e : Icc (η / 2) (1 - η / 2) → L.1 := fun t =>
      ⟨(fun _ => t.1, fun _ => t.1), (mem_rescaled_lineVertex one_pos).2
        ⟨⟨by linarith [t.2.1], by linarith [t.2.2]⟩, by simp⟩⟩
    have he : Continuous e := by
      refine Continuous.subtype_mk ?_ _
      fun_prop
    convert isCompact_range he
    ext x
    constructor
    · intro hx
      refine ⟨⟨x.1.2 0, hx⟩, Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))⟩
      · rw [Fin.fin_one_eq_zero i]
        have := ((mem_rescaled_lineVertex one_pos).1 x.2).2
        simp only [e]
        linarith
      · rw [Fin.fin_one_eq_zero i]
    · rintro ⟨t, rfl⟩
      exact t.2
  let B : L.1 → ℝ := fun x => ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i G x.1‖
  have hBc : Continuous fun x => B x / ε x := (continuous_finsetSum _ fun i _ =>
    ((hG.continuous_iteratedFDeriv (m := i) (mod_cast le_top)).comp
      continuous_subtype_val).norm).div hεc fun x => (hε x).ne'
  obtain ⟨C, hC⟩ := (hSc.image hBc).bddAbove
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / (|C| + 1) by positivity)]
    with c hc
  let g : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) × (Fin 1 → ℝ) := fun p => c • G p
  let j : L.1 → (Fin 1 → ℝ) × (Fin 1 → ℝ) := fun x => x.1 + g x.1
  have hj1 : ∀ x : L.1, (j x).1 0 = x.1.2 0 - c * φ (x.1.2 0) := fun x => by
    have := ((mem_rescaled_lineVertex one_pos).1 x.2).2
    simp [j, g, G, this, sub_eq_add_neg]
  have hj2 : ∀ x : L.1, (j x).2 = x.1.2 := fun x => by simp [j, g, G]
  refine hsub ⟨j, ⟨?_, ?_, fun x => ?_⟩, fun x => ?_, ?_⟩
  · have hjc : Continuous j :=
      continuous_subtype_val.add ((hG.continuous.const_smul c).comp continuous_subtype_val)
    refine Topology.IsEmbedding.of_comp (g := fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => (p.2, p.2))
      hjc (by fun_prop) ?_
    have : (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => (p.2, p.2)) ∘ j = Subtype.val := by
      funext x
      refine Prod.ext (funext fun i => ?_) (hj2 x)
      have := ((mem_rescaled_lineVertex one_pos).1 x.2).2
      rw [Fin.fin_one_eq_zero i]
      simp [hj2, this]
    rw [this]
    exact Topology.IsEmbedding.subtypeVal
  · rintro _ ⟨x, rfl⟩ i
    rw [hj2]
    exact L.2.1 x.2 i
  · refine ⟨fun p => p + g p, contDiff_id.add (hG.const_smul c),
      Eventually.of_forall fun _ => rfl, fun v hv hdv => ?_⟩
    have hd : HasFDerivAt (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => p + g p)
        (ContinuousLinearMap.id ℝ _ + c • fderiv ℝ G x.1) x.1 :=
      (hasFDerivAt_id _).add (((hG.differentiable (by simp)) _).hasFDerivAt.const_smul c)
    have hG2 : (fderiv ℝ G x.1 v).2 = 0 := by
      have h2 : HasFDerivAt (fun p => (G p).2) ((ContinuousLinearMap.snd ℝ _ _).comp
          (fderiv ℝ G x.1)) x.1 :=
        hasFDerivAt_snd.comp x.1 ((hG.differentiable (by simp)) _).hasFDerivAt
      have := congrArg (fun L => L v)
        (h2.unique (hasFDerivAt_const (0 : Fin 1 → ℝ) x.1))
      simpa using this
    rw [hd.fderiv] at hdv
    have h2 : v.2 = 0 := by
      have h := congrArg Prod.snd hdv
      simpa [hG2] using h
    have hF : IsLocalEquation L.1 x.1 fun y (_ : Fin 1) => y.1 0 - y.2 0 := by
      refine ⟨by fun_prop, fun z => ⟨(fun _ => z 0, 0), ?_⟩, unitSlab 1 1, isOpen_unitSlab,
        L.2.1 x.2, ?_⟩
      · have hd1 : HasFDerivAt (fun (y : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (_ : Fin 1) => y.1 0 - y.2 0)
            (ContinuousLinearMap.pi fun _ => height.comp (ContinuousLinearMap.fst ℝ _ _) -
              height.comp (ContinuousLinearMap.snd ℝ _ _)) x.1 :=
          hasFDerivAt_pi.2 fun _ => (height.comp (ContinuousLinearMap.fst ℝ _ _) -
              height.comp (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt
        rw [hd1.fderiv]
        funext i
        simp [Fin.fin_one_eq_zero i]
      · ext y
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, funext_iff, Pi.zero_apply,
          forall_const, sub_eq_zero]
        refine and_congr_left fun hy => ?_
        rw [show y ∈ L.1 ↔ _ from mem_rescaled_lineVertex one_pos]
        simp [(hy 0).1, (hy 0).2]
    have h1 := tangentSpace_le_ker hF hv
    have hd1 : HasFDerivAt (fun (y : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (_ : Fin 1) => y.1 0 - y.2 0)
        (ContinuousLinearMap.pi fun _ => height.comp (ContinuousLinearMap.fst ℝ _ _) -
          height.comp (ContinuousLinearMap.snd ℝ _ _)) x.1 :=
      hasFDerivAt_pi.2 fun _ => (height.comp (ContinuousLinearMap.fst ℝ _ _) -
          height.comp (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hd1.fderiv] at h1
    refine Prod.ext (funext fun i => ?_) h2
    have := congrFun h1 0
    simpa [Fin.fin_one_eq_zero i, h2] using this
  · refine ⟨g, hG.const_smul c, Eventually.of_forall fun y => (add_sub_cancel_left _ _).symm,
      fun i hi => ?_⟩
    rw [show g = c • G from rfl, iteratedFDeriv_const_smul_apply
      ((hG.of_le (mod_cast le_top)).contDiffAt), norm_smul]
    by_cases hx : x ∈ S
    · have h1 : ‖iteratedFDeriv ℝ i G x.1‖ ≤ B x :=
        Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i G x.1‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      have h2 : B x / ε x < |C| + 1 := by linarith [hC ⟨x, hx, rfl⟩, le_abs_self C]
      have h3 : |c| < 1 / (|C| + 1) := by simpa [dist_eq_norm] using hc
      rw [div_lt_iff₀ (hε x)] at h2
      rw [lt_div_iff₀ (by positivity)] at h3
      calc ‖c‖ * ‖iteratedFDeriv ℝ i G x.1‖ ≤ |c| * ((|C| + 1) * ε x) := by
            rw [Real.norm_eq_abs]
            gcongr
            linarith
        _ < ε x := by
            rw [← mul_assoc]
            exact (mul_lt_iff_lt_one_left (hε x)).2 h3
    · simpa [hzero x hx i] using hε x
  · ext p
    constructor
    · rintro ⟨hp, hpK⟩
      obtain ⟨ht, hv⟩ := (mem_rescaled_lineVertex one_pos).1 hp
      refine ⟨⟨⟨(fun _ => p.2 0, p.2), (mem_rescaled_lineVertex one_pos).2 ⟨ht, by simp⟩⟩, ?_⟩,
        hpK⟩
      refine Prod.ext (funext fun i => ?_) (hj2 _)
      rw [Fin.fin_one_eq_zero i, hj1]
      simp [hφ1 _ (hKη p hpK).1 (hKη p hpK).2, hv]
    · rintro ⟨⟨x, rfl⟩, hxK⟩
      have h := hKη _ hxK
      rw [hj2] at h
      refine ⟨(mem_rescaled_lineVertex one_pos).2 ⟨?_, ?_⟩, hxK⟩
      · rw [hj2]
        exact L.2.1 x.2 0
      · rw [hj1, hj2, hφ1 _ h.1 h.2]
        simp

end VertexSpaceSanity

end HigherBord

end
