/-
An embedded ribbon graph read in space by curves, vectors and squares.
-/
import Canon.Bridge.Proofs.CGP.State.Realises
import Canon.Bridge.Proofs.CGP.State.Thickening.Back.Combinatorics
import Canon.Bridge.Proofs.Skein.Ribbon.GraphDrawing
import Canon.Lemmas.RibbonGraph.Tail.Cross
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# An embedded ribbon graph read in space

An embedded ribbon graph in an open set that a map embeds in space is read there by smooth
curves, smooth band vectors and smooth squares.  The normals are the vector products of velocity
and band vector, turned into the band vectors near the free ends; the band vectors represent
them in the sense of `CGP.InCone`, and at the places of coupons they are the fronts of the
squares.

## Main definitions

* `Canon.EmbeddedRibbonGraph.IsReading`: the map reads the graph.
* `Canon.EmbeddedRibbonGraph.IsReading.strand`, `framing`, `plaque`: the curves, normals and
  squares.

## Main results

* `Canon.EmbeddedRibbonGraph.IsReading.inCone_framing`: the band represents the normal.
* `Canon.EmbeddedRibbonGraph.IsReading.isLegAt`: an attached end is a leg.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open RibbonGraphB (det3 cross3 unitSquare level outward)

noncomputable section

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (T : EmbeddedRibbonGraph κ Coupon I M)

/-- The map `f` embeds the open set `D`, which contains the graph, in space. -/
structure IsReading (f : M → ℝ × ℝ × ℝ) (D : Set M) : Prop where
  isOpen : IsOpen D
  image_subset : T.image ⊆ D
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f D
  injOn : InjOn f D
  injective_mfderiv : ∀ x ∈ D, Function.Injective (mfderiv I 𝓘(ℝ, ℝ × ℝ × ℝ) f x)

variable (f : M → ℝ × ℝ × ℝ)

/-- A tangent vector read in space. -/
def readVec (I : ModelWithCorners ℝ E H) (x : M) (v : E) : ℝ × ℝ × ℝ :=
  mfderiv I 𝓘(ℝ, ℝ × ℝ × ℝ) f x v

/-- The parameters in the unit interval are parameters of every strand. -/
theorem Icc_subset_domain' (e : T.Strand) : Icc (0 : ℝ) 1 ⊆ T.domain e := by
  rcases e with i | i
  exacts [subset_univ _, le_rfl]

/-- A point of a strand is a point of the graph. -/
theorem curve_mem (e : T.Strand) {t : ℝ} (ht : t ∈ T.domain e) : T.curve e t ∈ T.image :=
  Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)

/-- A point of a coupon is a point of the graph. -/
theorem coupon_mem (c : Fin T.numCoupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    T.coupon c q ∈ T.image :=
  Or.inr (mem_iUnion.2 ⟨c, q, RibbonSkein.OtherBridge.unitSquare_eq ▸ hq, rfl⟩)

variable {T f} {D : Set M}

namespace IsReading

variable (h : T.IsReading f D)
include h

/-- The curve and the vectors of a strand read in space, with smooth extensions. -/
theorem exists_strand (e : T.Strand) :
    ∃ γ β : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ β ∧
      (e.isLeft = true → Function.Periodic γ 1 ∧ Function.Periodic β 1) ∧
      ∀ t ∈ T.domain e, γ t = f (T.curve e t) ∧ β t = readVec f I (T.curve e t) (T.band e t).2 ∧
        deriv γ t = readVec f I (T.curve e t) (T.velocity e t) ∧
        LinearIndependent ℝ ![deriv γ t, β t] := by
  have hband : ContMDiffOn 𝓘(ℝ) I.tangent ∞ (T.band e) (T.domain e) := by
    rcases e with i | i
    exacts [(T.isFramedLinkBand.smooth i).contMDiffOn, T.smooth_edge i]
  have hcurve : ContMDiffOn 𝓘(ℝ) I ∞ (T.curve e) (T.domain e) :=
    (Bundle.contMDiff_proj _).comp_contMDiffOn hband
  have hmaps : MapsTo (T.curve e) (T.domain e) D := fun t ht => h.image_subset (T.curve_mem e ht)
  have hu : UniqueDiffOn ℝ (T.domain e) := by
    rcases e with i | i
    exacts [uniqueDiffOn_univ, uniqueDiffOn_Icc zero_lt_one]
  have hsmooth : ContDiffOn ℝ ∞
      (fun t => (f (T.curve e t), readVec f I (T.curve e t) (T.band e t).2)) (T.domain e) := by
    refine ContDiffOn.prodMk
      (contMDiffOn_iff_contDiffOn.1 (h.contMDiffOn.comp hcurve hmaps)) ?_
    have hT := h.contMDiffOn.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      h.isOpen.uniqueMDiffOn
    refine contMDiffOn_iff_contDiffOn.1 (((contMDiff_snd_tangentBundle_modelSpace (ℝ × ℝ × ℝ)
      𝓘(ℝ, ℝ × ℝ × ℝ)).comp_contMDiffOn (hT.comp hband fun t ht => hmaps ht)).congr
      fun t ht => ?_)
    exact (congrArg (fun z => z.2) (tangentMapWithin_eq_tangentMap
      (h.isOpen.uniqueMDiffWithinAt (hmaps ht))
      ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds (hmaps ht))).mdifferentiableAt
        (by simp))) :).symm
  obtain ⟨g, hg, hper, hge⟩ : ∃ g : ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ContDiff ℝ ∞ g ∧
      (e.isLeft = true → Function.Periodic g 1) ∧
      ∀ t ∈ T.domain e, g t = (f (T.curve e t), readVec f I (T.curve e t) (T.band e t).2) := by
    rcases e with i | i
    · refine ⟨_, contDiffOn_univ.1 hsmooth, fun _ t => ?_, fun t _ => rfl⟩
      show (f (T.loop i (t + 1)).proj, readVec f I (T.loop i (t + 1)).proj (T.loop i (t + 1)).2) = _
      rw [T.isFramedLinkBand.periodic i t]
      rfl
    · obtain ⟨g, hg, hge⟩ := Canon.exists_contDiff_eqOn_Icc zero_lt_one hsmooth
      exact ⟨g, hg, fun h => by simp at h, hge⟩
  refine ⟨fun t => (g t).1, fun t => (g t).2, contDiff_fst.comp hg, contDiff_snd.comp hg,
    fun he => ⟨fun t => congrArg Prod.fst (hper he t), fun t => congrArg Prod.snd (hper he t)⟩,
    fun t ht => ?_⟩
  have hd : deriv (fun t => (g t).1) t = readVec f I (T.curve e t) (T.velocity e t) := by
    have h₁ := mfderiv_comp_mfderivWithin t ((h.contMDiffOn.contMDiffAt
      (h.isOpen.mem_nhds (hmaps ht))).mdifferentiableAt (by simp))
      ((hcurve t ht).mdifferentiableWithinAt (by simp))
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hu t ht))
    rw [mfderivWithin_eq_fderivWithin] at h₁
    have hg₁ : ContDiff ℝ ∞ fun t => (g t).1 := contDiff_fst.comp hg
    rw [← (hg₁.differentiable (by simp) t).derivWithin (hu t ht),
      derivWithin_congr (fun s hs => congrArg Prod.fst (hge s hs))
        (congrArg Prod.fst (hge t ht))]
    exact DFunLike.congr_fun h₁ (1 : ℝ)
  refine ⟨congrArg Prod.fst (hge t ht), congrArg Prod.snd (hge t ht), hd, ?_⟩
  simp only [hd, show (g t).2 = _ from congrArg Prod.snd (hge t ht)]
  have hind : LinearIndependent ℝ (![T.velocity e t, (T.band e t).2] : Fin 2 → E) := by
    rcases e with i | i
    · rw [velocity, domain, Sum.elim_inl, mfderivWithin_univ]
      exact T.isFramedLinkBand.independent i t
    · exact T.independent_edge i t ht
  set L : E →L[ℝ] ℝ × ℝ × ℝ := mfderiv I 𝓘(ℝ, ℝ × ℝ × ℝ) f (T.curve e t)
  have hL : Function.Injective L := h.injective_mfderiv _ (hmaps ht)
  rw [LinearIndependent.pair_iff]
  intro s r hsr
  refine LinearIndependent.pair_iff.1 hind s r (hL ?_)
  exact (L.map_add _ _).trans ((congrArg₂ (· + ·) (L.map_smul s _) (L.map_smul r _)).trans
    (hsr.trans L.map_zero.symm))

/-- The curve of a strand. -/
def strand (e : T.Strand) : ℝ → ℝ × ℝ × ℝ :=
  (h.exists_strand e).choose

/-- The band vectors along a strand. -/
def vectors (e : T.Strand) : ℝ → ℝ × ℝ × ℝ :=
  (h.exists_strand e).choose_spec.choose

/-- The curves are smooth. -/
theorem contDiff_strand (e : T.Strand) : ContDiff ℝ ∞ (h.strand e) :=
  (h.exists_strand e).choose_spec.choose_spec.1

/-- The vectors are smooth. -/
theorem contDiff_vectors (e : T.Strand) : ContDiff ℝ ∞ (h.vectors e) :=
  (h.exists_strand e).choose_spec.choose_spec.2.1

/-- On closed strands both are periodic. -/
theorem periodic (i : Fin T.numLoops) :
    Function.Periodic (h.strand (Sum.inl i)) 1 ∧ Function.Periodic (h.vectors (Sum.inl i)) 1 :=
  (h.exists_strand (Sum.inl i)).choose_spec.choose_spec.2.2.1 rfl

/-- The curve is the core read in space. -/
theorem strand_eq (e : T.Strand) {t : ℝ} (ht : t ∈ T.domain e) :
    h.strand e t = f (T.curve e t) :=
  ((h.exists_strand e).choose_spec.choose_spec.2.2.2 t ht).1

/-- The vectors are the band read in space. -/
theorem vectors_eq (e : T.Strand) {t : ℝ} (ht : t ∈ T.domain e) :
    h.vectors e t = readVec f I (T.curve e t) (T.band e t).2 :=
  ((h.exists_strand e).choose_spec.choose_spec.2.2.2 t ht).2.1

/-- The velocity is the one of the core read in space. -/
theorem deriv_strand (e : T.Strand) {t : ℝ} (ht : t ∈ T.domain e) :
    deriv (h.strand e) t = readVec f I (T.curve e t) (T.velocity e t) :=
  ((h.exists_strand e).choose_spec.choose_spec.2.2.2 t ht).2.2.1

/-- Velocity and band vector are independent. -/
theorem linearIndependent (e : T.Strand) {t : ℝ} (ht : t ∈ T.domain e) :
    LinearIndependent ℝ ![deriv (h.strand e) t, h.vectors e t] :=
  ((h.exists_strand e).choose_spec.choose_spec.2.2.2 t ht).2.2.2

omit h in
open Classical in
/-- The share of the band vector in the normal: one near the free ends. -/
def share : T.Strand → ℝ → ℝ :=
  Sum.elim (fun _ _ => 0) fun i s =>
    (if ∃ k, T.endpoint (i, 0) = Sum.inr k then Real.smoothTransition (2 - 6 * s) else 0) +
      if ∃ k, T.endpoint (i, 1) = Sum.inr k then Real.smoothTransition (2 - 6 * (1 - s)) else 0

omit h in
/-- The share is smooth and lies in the unit interval. -/
theorem share_spec (e : T.Strand) :
    ContDiff ℝ ∞ (share e) ∧ ∀ s, share e s ∈ Icc (0 : ℝ) 1 := by
  rcases e with i | i
  · exact ⟨contDiff_const, fun s => by simp [share]⟩
  refine ⟨?_, fun s => ?_⟩
  · refine ContDiff.add ?_ ?_ <;> split_ifs <;>
      first
        | exact contDiff_const
        | exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · have h0 := Real.smoothTransition.nonneg (2 - 6 * s)
    have h1 := Real.smoothTransition.nonneg (2 - 6 * (1 - s))
    have h2 := Real.smoothTransition.le_one (2 - 6 * s)
    have h3 := Real.smoothTransition.le_one (2 - 6 * (1 - s))
    have h4 : Real.smoothTransition (2 - 6 * s) = 0 ∨
        Real.smoothTransition (2 - 6 * (1 - s)) = 0 := by
      rcases le_or_gt s (1 / 2) with hs | hs
      · exact Or.inr (Real.smoothTransition.zero_of_nonpos (by linarith))
      · exact Or.inl (Real.smoothTransition.zero_of_nonpos (by linarith))
    simp only [share, Sum.elim_inr]
    split_ifs <;> constructor <;> rcases h4 with h4 | h4 <;> linarith

omit h in
/-- At an attached end the share is zero. -/
theorem share_attached {i : Fin T.numEdges} {b : Fin 2} {x : Σ c, (T.label c).Port}
    (hb : T.endpoint (i, b) = Sum.inl x) : share (Sum.inr i) ((b : ℕ) : ℝ) = 0 := by
  have h : Real.smoothTransition (2 - 6 : ℝ) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  fin_cases b <;> simp_all [share]

omit h in
/-- Near a free end the share is one. -/
theorem eventually_share {i : Fin T.numEdges} {b : Fin 2} {k : Fin T.numEnds}
    (hb : T.endpoint (i, b) = Sum.inr k) :
    ∀ᶠ s in 𝓝 ((b : ℕ) : ℝ), share (Sum.inr i) s = 1 := by
  fin_cases b
  · filter_upwards [gt_mem_nhds (show ((0 : ℕ) : ℝ) < 1 / 6 by norm_num)] with s hs
    rw [share, Sum.elim_inr, if_pos ⟨k, hb⟩,
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - 6 * s by linarith)]
    split_ifs
    · rw [Real.smoothTransition.zero_of_nonpos (show 2 - 6 * (1 - s) ≤ 0 by linarith), add_zero]
    · rw [add_zero]
  · filter_upwards [lt_mem_nhds (show (5 / 6 : ℝ) < ((1 : ℕ) : ℝ) by norm_num)] with s hs
    rw [share, Sum.elim_inr, if_pos (α := ℝ) (c := ∃ k, T.endpoint (i, 1) = Sum.inr k) ⟨k, hb⟩,
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - 6 * (1 - s) by linarith)]
    split_ifs
    · rw [Real.smoothTransition.zero_of_nonpos (show 2 - 6 * s ≤ 0 by linarith), zero_add]
    · rw [zero_add]

/-- The normal. -/
def framing (e : T.Strand) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 - share e s) • cross3 (deriv (h.strand e) s) (h.vectors e s) + share e s • h.vectors e s

/-- The normals are smooth. -/
theorem contDiff_framing (e : T.Strand) : ContDiff ℝ ∞ (h.framing e) :=
  ((contDiff_const.sub (share_spec e).1).smul
    (RibbonGraphB.ContDiff.cross3 ((contDiff_infty_iff_deriv.1 (h.contDiff_strand e)).2)
      (h.contDiff_vectors e))).add ((share_spec e).1.smul (h.contDiff_vectors e))

/-- On closed strands the normals are periodic. -/
theorem periodic_framing (i : Fin T.numLoops) : Function.Periodic (h.framing (Sum.inl i)) 1 :=
  fun t => by
  have hd : deriv (h.strand (Sum.inl i)) (t + 1) = deriv (h.strand (Sum.inl i)) t := by
    rw [← deriv_comp_add_const (h.strand (Sum.inl i)) 1 t]
    exact congrArg (deriv · t) (funext (h.periodic i).1)
  simp only [framing, share, Sum.elim_inl, hd, (h.periodic i).2 t]

/-- **The band represents the normal.** -/
theorem inCone_framing (e : T.Strand) {t : ℝ} (ht : t ∈ T.domain e) :
    CGP.InCone (deriv (h.strand e) t) (h.vectors e t) (h.framing e t) := by
  rcases ((share_spec e).2 t).2.lt_or_eq with hlt | heq
  · left
    have he : det3 (deriv (h.strand e) t) (h.vectors e t) (h.framing e t) = (1 - share e t) *
        det3 (deriv (h.strand e) t) (h.vectors e t)
          (cross3 (deriv (h.strand e) t) (h.vectors e t)) := by
      simp only [framing, det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    rw [he]
    exact mul_pos (by linarith) (RibbonGraphB.det3_cross3_pos (h.linearIndependent e ht))
  · rw [show h.framing e t = h.vectors e t by simp [framing, heq]]
    exact CGP.inCone_self _ _

/-- Velocity and normal are independent. -/
theorem linearIndependent_framing (e : T.Strand) {t : ℝ} (ht : t ∈ T.domain e) :
    LinearIndependent ℝ ![deriv (h.strand e) t, h.framing e t] := by
  rcases ((share_spec e).2 t).2.lt_or_eq with hlt | heq
  · refine RibbonSkein.OtherBridge.linearIndependent_of_det3_ne_zero
      (b := h.vectors e t) (ne_of_gt ?_)
    rcases h.inCone_framing e ht with hd | ⟨b, -, c, hc⟩
    · exact hd
    · exfalso
      have h0 := RibbonGraphB.det3_cross3_pos (h.linearIndependent e ht)
      have := CGP.det3_middle_eq_zero (deriv (h.strand e) t) (h.framing e t) b c
      rw [← hc] at this
      simp only [framing, det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at this h0
      nlinarith [mul_pos (sub_pos.2 hlt) h0]
  · rw [show h.framing e t = h.vectors e t by simp [framing, heq]]
    exact h.linearIndependent e ht

/-- A coupon read in space, with a smooth extension. -/
theorem exists_plaque (c : Fin T.numCoupons) :
    ∃ K : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ K ∧ (∀ q ∈ unitSquare, K q = f (T.coupon c q)) ∧
      ∀ q ∈ unitSquare, ∀ w, fderiv ℝ K q w =
        readVec f I (T.coupon c q) (differential 𝓘(ℝ, ℝ × ℝ) I (T.coupon c) q w) := by
  have hO : IsOpen (T.coupon c ⁻¹' D) := h.isOpen.preimage (T.smooth_coupon c).continuous
  have hsq : unitSquare ⊆ T.coupon c ⁻¹' D := fun q hq => h.image_subset (T.coupon_mem c hq)
  have hdiff : ∀ q ∈ T.coupon c ⁻¹' D, ContDiffAt ℝ ∞ (f ∘ T.coupon c) q := fun q hq =>
    contMDiffAt_iff_contDiffAt.1 ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hq)).comp q
      (T.smooth_coupon c q))
  have hcpt : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  obtain ⟨W, hW, hKW, hWO⟩ := exists_open_between_and_isCompact_closure hcpt hO hsq
  obtain ⟨χ, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, ℝ × ℝ)
    (isClosed_compl_iff.2 hW) hcpt.isClosed (disjoint_compl_left_iff_subset.2 hKW)
  have hK : ContDiff ℝ ∞ fun q => χ q • (f ∘ T.coupon c) q :=
    contDiff_iff_contDiffAt.2 fun q => by
      by_cases hq : q ∈ T.coupon c ⁻¹' D
      · exact χ.contMDiff.contDiff.contDiffAt.smul (hdiff q hq)
      · refine (contDiffAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hq (hWO.1 h)] with p hp
        simp [show χ p = 0 from hχ.1 fun h => hp (subset_closure h)]
  have hKeq : ∀ q ∈ unitSquare, χ q • (f ∘ T.coupon c) q = f (T.coupon c q) := fun q hq => by
    simp [show χ q = 1 from hχ.2.1 hq]
  refine ⟨_, hK, hKeq, fun q hq w => ?_⟩
  have hu := RibbonSkein.OtherBridge.uniqueDiffOn_unitSquare q hq
  have h₁ := mfderiv_comp q ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds
    (hsq hq))).mdifferentiableAt (by simp)) ((T.smooth_coupon c q).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h₁
  rw [← (hK.differentiable (by simp) q).fderivWithin hu,
    fderivWithin_congr (f := f ∘ T.coupon c) (fun p hp => (hKeq p hp)) (hKeq q hq),
    ((hdiff q (hsq hq)).differentiableAt (by simp)).fderivWithin hu, h₁]
  rfl

/-- The square of a coupon. -/
def plaque (c : Fin T.numCoupons) : ℝ × ℝ → ℝ × ℝ × ℝ :=
  (h.exists_plaque c).choose

/-- The squares are smooth. -/
theorem contDiff_plaque (c : Fin T.numCoupons) : ContDiff ℝ ∞ (h.plaque c) :=
  (h.exists_plaque c).choose_spec.1

/-- The square is the coupon read in space. -/
theorem plaque_eq (c : Fin T.numCoupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    h.plaque c q = f (T.coupon c q) :=
  (h.exists_plaque c).choose_spec.2.1 q hq

/-- Its differential. -/
theorem fderiv_plaque (c : Fin T.numCoupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) (w : ℝ × ℝ) :
    fderiv ℝ (h.plaque c) q w =
      readVec f I (T.coupon c q) (differential 𝓘(ℝ, ℝ × ℝ) I (T.coupon c) q w) :=
  (h.exists_plaque c).choose_spec.2.2 q hq w

/-- **An attached end is a leg at its place.** -/
theorem isLegAt {i : Fin T.numEdges} {b : Fin 2} {c : Fin T.numCoupons} {p : (T.label c).Port}
    (hp : T.endpoint (i, b) = Sum.inl ⟨c, p⟩) :
    RibbonGraphB.IsLegAt (h.strand (Sum.inr i)) (h.framing (Sum.inr i)) (h.plaque c)
      (decide (b = 1)) p.isRight ((T.label c).portPoint p).1 := by
  obtain ⟨-, hdir, hproj, a, β, ha, hab, hvel, hband⟩ := T.attached i b c p hp
  have hsq : (T.label c).portPoint p ∈ unitSquare := by
    rcases p with j | j <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
      simp only [CouponLabel.portPoint, Sum.elim_inl, Sum.elim_inr] <;>
      first
        | positivity
        | (rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_succ j.2.le)
        | simp
  have hlev : ((T.label c).portPoint p).2 = level p.isRight := by
    rcases p with j | j <;> simp [CouponLabel.portPoint, RibbonGraphB.level]
  have hpt : ((((T.label c).portPoint p).1, level p.isRight) : ℝ × ℝ) =
      (T.label c).portPoint p := Prod.ext rfl hlev.symm
  have hlv : level (decide (b = 1)) = ((b : ℕ) : ℝ) := by
    fin_cases b <;> simp [RibbonGraphB.level]
  have hmem : ((b : ℕ) : ℝ) ∈ T.domain (Sum.inr i) := by
    fin_cases b <;> simp [domain]
  unfold RibbonGraphB.IsLegAt
  simp only [hpt, hlv]
  have hx : T.curve (Sum.inr i) ((b : ℕ) : ℝ) = T.coupon c ((T.label c).portPoint p) := hproj
  set L : E →L[ℝ] ℝ × ℝ × ℝ :=
    mfderiv I 𝓘(ℝ, ℝ × ℝ × ℝ) f (T.coupon c ((T.label c).portPoint p))
  have h1 : deriv (h.strand (Sum.inr i)) ((b : ℕ) : ℝ) =
      a • fderiv ℝ (h.plaque c) ((T.label c).portPoint p) (0, 1) := by
    rw [h.deriv_strand _ hmem, h.fderiv_plaque c hsq, hx]
    exact (congrArg L hvel).trans (L.map_smul a _)
  have h2 : h.vectors (Sum.inr i) ((b : ℕ) : ℝ) =
      β • fderiv ℝ (h.plaque c) ((T.label c).portPoint p) (1, 0) := by
    rw [h.vectors_eq _ hmem, h.fderiv_plaque c hsq, hx]
    exact (congrArg L hband).trans (L.map_smul β _)
  have hf : h.framing (Sum.inr i) ((b : ℕ) : ℝ) =
      cross3 (deriv (h.strand (Sum.inr i)) ((b : ℕ) : ℝ))
        (h.vectors (Sum.inr i) ((b : ℕ) : ℝ)) := by
    simp [framing, share_attached hp]
  have hpos := RibbonGraphB.det3_cross3_pos (h.linearIndependent (Sum.inr i) hmem)
  rw [← hf, h1, h2, RibbonSkein.OtherBridge.det3_smul_swap] at hpos
  refine ⟨?_, ⟨0, -outward (decide (b = 1)) * a * outward p.isRight, ?_, ?_⟩, ?_⟩
  · rw [h.strand_eq _ hmem, h.plaque_eq c hsq, hx]
  · rw [hdir]
    rcases p with j | j
    · simp only [CouponLabel.portEnd, Sum.elim_inl] at ha
      cases hb : (((T.label c).bottom).get j).2 <;>
        simp_all [CouponLabel.arrives, RibbonGraphB.outward]
    · simp only [CouponLabel.portEnd, Sum.elim_inr] at ha
      cases hb : (((T.label c).top).get j).2 <;>
        simp_all [CouponLabel.arrives, RibbonGraphB.outward]
  · have ho : outward p.isRight * outward p.isRight = 1 := by
      cases p.isRight <;> simp [RibbonGraphB.outward]
    rw [h1, zero_smul, zero_add, smul_smul]
    congr 1
    rw [mul_assoc _ (outward p.isRight), ho, mul_one]
  · exact pos_of_mul_pos_right hpos (neg_nonneg.2 hab.le)

end IsReading

end Canon.EmbeddedRibbonGraph

end
