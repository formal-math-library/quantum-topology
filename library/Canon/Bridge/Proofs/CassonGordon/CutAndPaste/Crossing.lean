/-
Smooth spheres crossing a wall, and moving a sphere so that it crosses one.
-/
import Canon.Bridge.Proofs.CassonGordon.Balls
import Canon.Bridge.Proofs.Waldhausen.SphereComponents
import Canon.Other.Proofs.Lemmas.Analysis.MorseSard
import Canon.Other.Proofs.Lemmas.Manifold.KeepingFlow
import Canon.Other.Proofs.Lemmas.Manifold.Regular.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Regular.PairArcs

/-!
# Crossing a wall

A set crosses the level of a function at a point when a curve in it runs through the point with
the function changing at non-zero speed.  This is kept when the set is changed away from the
point, and for a regular level it says that the two functions have independent differentials.  A
small motion makes a level sphere cross a regular wall at all of its common points, which then
form a one-manifold.

## Main definitions

* `CassonGordon.Crosses`

## Main results

* `CassonGordon.Crosses.surjective_pair`
* `CassonGordon.exists_crossing_move`
* `CassonGordon.hasArcs_inter_wall`
-/

open Set Metric Filter Function Topology MeasureTheory Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {φ f : N → ℝ} {Z Z' : Set N} {x : N}

/-- A curve in the set runs through the point with the function changing at non-zero speed. -/
def Crosses (φ : N → ℝ) (Z : Set N) (x : N) : Prop :=
  ∃ c : ℝ → N, c 0 = x ∧ MDifferentiableAt 𝓘(ℝ) (𝓡 3) c 0 ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ Z) ∧ deriv (φ ∘ c) 0 ≠ 0

/-- Crossing at a point only depends on the set near it. -/
theorem Crosses.of_eventually (h : Crosses φ Z x) (hZ : ∀ᶠ y in 𝓝 x, y ∈ Z → y ∈ Z') :
    Crosses φ Z' x := by
  obtain ⟨c, h0, hc, hcZ, hd⟩ := h
  have hev : ∀ᶠ y in 𝓝 (c 0), y ∈ Z → y ∈ Z' := by rwa [h0]
  exact ⟨c, h0, hc, (hcZ.and (hc.continuousAt.tendsto.eventually hev)).mono
    fun t ht => ht.2 ht.1, hd⟩

/-- A set crossing a level has points off it. -/
theorem Crosses.exists_ne_zero (h : Crosses φ Z x) : ∃ y ∈ Z, φ y ≠ 0 := by
  obtain ⟨c, -, -, hcZ, hd⟩ := h
  by_contra! hall
  have he : φ ∘ c =ᶠ[𝓝 0] fun _ => (0 : ℝ) := hcZ.mono fun t ht => hall _ ht
  exact hd (he.deriv_eq.trans (deriv_const 0 0))

/-- The derivative of a function along a curve. -/
theorem hasDerivAt_comp_curve {g : N → ℝ} {c : ℝ → N} (hc : MDifferentiableAt 𝓘(ℝ) (𝓡 3) c 0)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (c 0)) :
    HasDerivAt (g ∘ c) (mvfderiv (𝓡 3) g (c 0) (mfderiv 𝓘(ℝ) (𝓡 3) c 0 (1 : ℝ))) 0 := by
  let L : ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (c 0)).comp (mfderiv 𝓘(ℝ) (𝓡 3) c 0)
  have h : HasFDerivAt (g ∘ c) L 0 := (hg.hasMFDerivAt.comp 0 hc.hasMFDerivAt).hasFDerivAt
  exact h.hasDerivAt

/-- Where a regular level crosses another level the differentials are independent. -/
theorem Crosses.surjective_pair (h : Crosses φ Z x) (hφ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) φ x)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (hfr : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hZ : ∀ᶠ y in 𝓝 x, y ∈ Z → f y = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, φ y)) x) := by
  obtain ⟨c, rfl, hc, hcZ, hd⟩ := h
  set v := mfderiv 𝓘(ℝ) (𝓡 3) c 0 (1 : ℝ)
  have hfv : mvfderiv (𝓡 3) f (c 0) v = 0 := (hasDerivAt_comp_curve hc hf).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      ((hcZ.and (hc.continuousAt.tendsto.eventually hZ)).mono fun t ht => ht.2 ht.1))
  have hφv : mvfderiv (𝓡 3) φ (c 0) v ≠ 0 := by
    rw [(hasDerivAt_comp_curve hc hφ).deriv] at hd
    exact hd
  obtain ⟨w, hw⟩ : ∃ w, mvfderiv (𝓡 3) f (c 0) w ≠ 0 := by
    by_contra! hall
    exact hfr (ContinuousLinearMap.ext hall)
  refine (surjective_mfderiv_pair_iff hf hφ).2 fun a b => ?_
  refine ⟨(a / mvfderiv (𝓡 3) f (c 0) w) • w +
    ((b - a / mvfderiv (𝓡 3) f (c 0) w * mvfderiv (𝓡 3) φ (c 0) w) /
      mvfderiv (𝓡 3) φ (c 0) v) • v, ?_, ?_⟩ <;>
    simp only [map_add, map_smul, smul_eq_mul, hfv, mul_zero, add_zero] <;> field_simp
  ring

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- A function smooth on an open set agrees about a compact part of it with one smooth
everywhere. -/
theorem exists_contMDiff_eqOn {V : Set N} (hV : IsOpen V)
    (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ V) {K : Set N} (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ (g : N → ℝ) (R : Set N), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ IsOpen R ∧ K ⊆ R ∧ R ⊆ V ∧
      EqOn g φ R := by
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3)
    hV.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKV) (n := (⊤ : ℕ∞))
  obtain ⟨R, hR, hKR, hR1⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  rw [eventually_nhdsSet_iff_forall] at hχ0
  refine ⟨fun y => χ y * φ y, R ∩ V, fun y => ?_, hR.inter hV, subset_inter hKR hKV,
    inter_subset_right, fun y hy => by simp [hR1 y hy.1]⟩
  by_cases hy : y ∈ V
  · exact (χ.contMDiff y).mul (hφ.contMDiffAt (hV.mem_nhds hy))
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hχ0 y hy] with z hz
    simp [hz]

omit [T2Space N] [CompactSpace N] in
/-- A regular level in an open set has plane charts. -/
theorem hasPlaneCharts_wall {V : Set N} (hV : IsOpen V) (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ V)
    (hreg : ∀ x ∈ V, φ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x ≠ 0) :
    HasPlaneCharts {x // x ∈ {y | y ∈ V ∧ φ y = 0}} := by
  classical
  rintro ⟨x, hxV, hx0⟩
  obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x v ≠ (0 : ℝ) := by
    by_contra! h
    exact hreg x hxV hx0 (ContinuousLinearMap.ext h)
  obtain ⟨ψ, hxψ, hψV, hψφ, -, -⟩ := exists_levelCoordinates hV hφ hxV hv
  let S := {y // y ∈ {y | y ∈ V ∧ φ y = 0}}
  have hmem : ∀ w : ℂ, (w, (0 : ℝ)) ∈ ψ.target → ψ.symm (w, 0) ∈ V ∧ φ (ψ.symm (w, 0)) = 0 :=
    fun w hw => ⟨hψV (ψ.map_target hw), by
      rw [← hψφ _ (ψ.map_target hw), ψ.right_inv hw]⟩
  have hval : ∀ y : S, (y : N) ∈ ψ.source → ((ψ y).1, (0 : ℝ)) = ψ y := fun y hy =>
    Prod.ext rfl (((hψφ _ hy).trans y.2.2).symm)
  let g : ℂ → S := fun w =>
    if h : (w, (0 : ℝ)) ∈ ψ.target then ⟨ψ.symm (w, 0), hmem w h⟩ else ⟨x, hxV, hx0⟩
  have hg : ∀ w (h : (w, (0 : ℝ)) ∈ ψ.target), (g w : N) = ψ.symm (w, 0) := fun w h => by
    simp [g, dif_pos h]
  refine ⟨{
    toFun := fun y => (ψ y).1
    invFun := g
    source := Subtype.val ⁻¹' ψ.source
    target := {w | (w, (0 : ℝ)) ∈ ψ.target}
    map_source' := fun y hy => show ((ψ y).1, (0 : ℝ)) ∈ ψ.target from
      hval y hy ▸ ψ.map_source hy
    map_target' := fun w hw => show (g w : N) ∈ ψ.source from hg w hw ▸ ψ.map_target hw
    left_inv' := fun y hy => Subtype.ext <| by
      rw [hg _ (hval y hy ▸ ψ.map_source hy), hval y hy, ψ.left_inv hy]
    right_inv' := fun w hw => by rw [hg w hw, ψ.right_inv hw]
    open_source := ψ.open_source.preimage continuous_subtype_val
    open_target := ψ.open_target.preimage (by fun_prop)
    continuousOn_toFun := continuous_fst.comp_continuousOn
      (ψ.continuousOn.comp continuous_subtype_val.continuousOn fun y hy => hy)
    continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
      ((ψ.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
        fun w hw => hw).congr fun w hw => hg w hw) }, hxψ⟩

omit [T2Space N] [CompactSpace N] in
/-- Almost every small height of a function is crossed by a level sphere wherever it takes it. -/
private theorem exists_regularHeight (hZ : IsLevelSphere Z) {V : Set N} (hV : IsOpen V)
    (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ V) {P : ℝ → Prop} (hP : ∀ᶠ a in 𝓝 0, P a) :
    ∃ a, P a ∧ ∀ z ∈ Z, z ∈ V → φ z = a → Crosses φ Z z := by
  obtain ⟨-, U, f, hU, hf, hr, hZe⟩ := id hZ
  have hcoord : ∀ x : Z, ∃ ψ : OpenPartialHomeomorph N (ℂ × ℝ), (x : N) ∈ ψ.source ∧
      ψ.source ⊆ U ∧ (∀ y ∈ ψ.source, (ψ y).2 = f y) ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ψ.symm ψ.target := fun x => by
    obtain ⟨hxU, hx0⟩ := hZe.subset x.2
    obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ) := by
      by_contra! h
      exact hr x hxU hx0 (ContinuousLinearMap.ext h)
    exact exists_levelCoordinates hU hf hxU hv
  choose ψ hψx hψU hψf hψ hψ' using hcoord
  obtain ⟨t, hcov⟩ := hZ.isCompact.elim_finite_subcover (fun x => (ψ x).source)
    (fun x => (ψ x).open_source) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hψx ⟨x, hx⟩⟩
  let g : Z → ℂ → ℝ := fun x w => φ ((ψ x).symm (w, 0))
  let O : Z → Set ℂ := fun x => (fun w => ((w, 0) : ℂ × ℝ)) ⁻¹'
    ((ψ x).target ∩ (ψ x).symm ⁻¹' V)
  have hO : ∀ x, IsOpen (O x) := fun x =>
    ((ψ x).isOpen_inter_preimage_symm hV).preimage (by fun_prop)
  have hg : ∀ x, ContDiffOn ℝ ∞ (g x) (O x) := fun x => contMDiffOn_iff_contDiffOn.1
    (hφ.comp ((hψ' x).comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
      fun w hw => hw.1) fun w hw => hw.2)
  set C : Set ℝ := ⋃ x ∈ t, g x '' {w ∈ O x | fderiv ℝ (g x) w = 0}
  have hC : volume C = 0 := (measure_biUnion_null_iff t.countable_toSet).2 fun x _ =>
    volume_image_critical_eq_zero (hO x) (hg x)
  obtain ⟨η, hη, hPη⟩ := Metric.eventually_nhds_iff_ball.1 hP
  obtain ⟨a, ha, haC⟩ : ∃ a ∈ ball (0 : ℝ) η, a ∉ C := by
    by_contra! h
    have h1 := measure_mono_null h hC
    rw [Real.volume_ball] at h1
    simp [hη.not_ge] at h1
  refine ⟨a, hPη a ha, fun z hzZ hzV hza => ?_⟩
  obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (hcov hzZ)
  set w₀ := (ψ x z).1
  have hw₀ : ((w₀, 0) : ℂ × ℝ) = ψ x z :=
    Prod.ext rfl (((hψf x z hzx).trans (hZe.subset hzZ).2).symm)
  have hzw : (ψ x).symm (w₀, 0) = z := by rw [hw₀, (ψ x).left_inv hzx]
  have hwO : w₀ ∈ O x :=
    ⟨show ((w₀, 0) : ℂ × ℝ) ∈ (ψ x).target by rw [hw₀]; exact (ψ x).map_source hzx,
      by rwa [mem_preimage, hzw]⟩
  obtain ⟨b, hb⟩ : ∃ b, fderiv ℝ (g x) w₀ b ≠ 0 := by
    by_contra! hall
    exact haC (mem_iUnion₂.2 ⟨x, hxt, w₀, ⟨hwO, ContinuousLinearMap.ext hall⟩,
      show φ ((ψ x).symm (w₀, 0)) = a by rw [hzw, hza]⟩)
  have hline : HasDerivAt (fun s : ℝ => w₀ + s • b) b 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add w₀
  have hpoint : ((w₀ + (0 : ℝ) • b, (0 : ℝ)) : ℂ × ℝ) = (w₀, 0) := by simp
  refine ⟨fun s => (ψ x).symm (w₀ + s • b, 0), by simp [hzw], ?_, ?_, ?_⟩
  · refine MDifferentiableAt.comp (0 : ℝ) (g := (ψ x).symm) ?_
      ((hline.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).differentiableAt.mdifferentiableAt)
    rw [hpoint]
    exact ((hψ' x).contMDiffAt ((ψ x).open_target.mem_nhds hwO.1)).mdifferentiableAt (by simp)
  · filter_upwards [hline.continuousAt.preimage_mem_nhds
      ((hO x).mem_nhds (by simpa using hwO))] with s hs
    refine hZe.superset ⟨hψU x ((ψ x).map_target hs.1), ?_⟩
    rw [← hψf x _ ((ψ x).map_target hs.1), (ψ x).right_inv hs.1]
  · have h := (((hg x).contDiffAt ((hO x).mem_nhds hwO)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    change deriv (g x ∘ fun s : ℝ => w₀ + s • b) 0 ≠ 0
    rwa [h.deriv]

omit [CompactSpace N] in
/-- A small motion makes a sphere cross a regular wall everywhere they meet. -/
theorem exists_crossing_move {U A B V W : Set N} (hA : IsOpen A) (hB : IsOpen B)
    (hV : IsOpen V) (hU : IsOpen U) (hW : IsOpen W)
    (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ V)
    (hreg : ∀ x ∈ V, φ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x ≠ 0)
    (hcover : U = A ∪ B ∪ {x | x ∈ V ∧ φ x = 0})
    (hdA : ∀ x ∈ V, φ x = 0 → x ∉ A) (hdB : ∀ x ∈ V, φ x = 0 → x ∉ B)
    (hZ : IsLevelSphere Z) (hZU : Z ⊆ U) (hZW : Z ∩ {x | x ∈ V ∧ φ x = 0} ⊆ W) :
    ∃ Ψ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N, Ψ '' Z ⊆ U ∧ Ψ '' Z ∩ {x | x ∈ V ∧ φ x = 0} ⊆ W ∧
      ∀ x ∈ Ψ '' Z, x ∈ V → φ x = 0 → Crosses φ (Ψ '' Z) x := by
  set S := {x | x ∈ V ∧ φ x = 0}
  have hK : IsCompact (Z ∩ S) := by
    rw [show Z ∩ S = Z \ (A ∪ B) from Set.ext fun x => ⟨fun h => ⟨h.1, fun h' =>
      h'.elim (hdA x h.2.1 h.2.2) (hdB x h.2.1 h.2.2)⟩,
      fun h => ⟨h.1, ((hcover ▸ hZU) h.1).resolve_left h.2⟩⟩]
    exact hZ.isCompact.diff (hA.union hB)
  obtain ⟨Φ, X, δ, Ω, hc, hKΩ, hΩV, hδ⟩ := exists_isFlowCollar hV hφ hK (fun x hx => hx.2.1)
    (fun x hx => hreg x hx.2.1 hx.2.2) fun x hx => hx.2.2
  let G : Set (ℝ × N) := (fun p => Φ (-p.1) p.2) ⁻¹' (A ∪ B) ∪
    ((fun p => Φ (-p.1) p.2) ⁻¹' (W ∩ U) ∩
      Prod.snd ⁻¹' (Ω ∩ (fun y => |φ y|) ⁻¹' Iio (δ / 2)))
  have hflow : Continuous fun p : ℝ × N => Φ (-p.1) p.2 :=
    hc.continuous_flow.comp (continuous_fst.neg.prodMk continuous_snd)
  have hG : IsOpen G := ((hA.union hB).preimage hflow).union (((hW.inter hU).preimage hflow).inter
    ((hc.smooth.continuousOn.abs.isOpen_inter_preimage hc.isOpen isOpen_Iio).preimage
      continuous_snd))
  have hev : ∀ᶠ a in 𝓝 (0 : ℝ), (∀ z ∈ Z, (a, z) ∈ G) ∧ |a| < δ / 2 := by
    refine Eventually.and ?_ ((continuous_abs.tendsto (0 : ℝ)).eventually_lt_const
      (by simpa using half_pos hδ))
    refine hZ.isCompact.eventually_forall_of_forall_eventually fun z hz => hG.mem_nhds ?_
    rcases (hcover ▸ hZU) hz with h | h
    · exact Or.inl (show Φ (-0) z ∈ A ∪ B by rwa [neg_zero, hc.zero])
    · refine Or.inr ⟨?_, hKΩ ⟨hz, h⟩, ?_⟩
      · show Φ (-0) z ∈ W ∩ U
        rw [neg_zero, hc.zero]
        exact ⟨hZW ⟨hz, h⟩, hZU hz⟩
      · show |φ z| < δ / 2
        rw [h.2, abs_zero]
        exact half_pos hδ
  obtain ⟨a, ⟨haG, haδ⟩, hcross⟩ := exists_regularHeight hZ hV hφ hev
  let Ψ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N :=
    ⟨⟨Φ (-a), Φ a, fun x => by rw [← hc.add, add_neg_cancel, hc.zero],
      fun x => by rw [← hc.add, neg_add_cancel, hc.zero]⟩,
      hc.contMDiff_time (-a), hc.contMDiff_time a⟩
  have hlevel : ∀ z ∈ Z, Φ (-a) z ∈ S → z ∈ Ω ∧ φ z = a ∧ Φ (-a) z ∈ W := fun z hz hzS => by
    rcases haG z hz with h | ⟨⟨hW', -⟩, hzΩ, hzφ⟩
    · exact (h.elim (hdA _ hzS.1 hzS.2) (hdB _ hzS.1 hzS.2)).elim
    · have hzφ' : |φ z| < δ / 2 := hzφ
      have := (hc.move z hzΩ (-a) (by
        rw [abs_lt] at hzφ' haδ ⊢
        constructor <;> linarith)).2
      rw [hzS.2] at this
      exact ⟨hzΩ, by linarith, hW'⟩
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases haG z hz with h | ⟨h, -⟩
    · exact hcover.superset (Or.inl h)
    · exact h.2
  · rintro _ ⟨⟨z, hz, rfl⟩, hzS⟩
    exact (hlevel z hz hzS).2.2
  · rintro _ ⟨z, hz, rfl⟩ hxV hx0
    obtain ⟨hzΩ, hza, -⟩ := hlevel z hz ⟨hxV, hx0⟩
    obtain ⟨c, hc0, hcd, hcZ, hder⟩ := hcross z hz (hΩV hzΩ) hza
    refine ⟨Φ (-a) ∘ c, congrArg (Φ (-a)) hc0,
      ((hc.contMDiff_time (-a)).mdifferentiableAt (by simp)).comp 0 hcd,
      hcZ.mono fun t ht => mem_image_of_mem _ ht, ?_⟩
    have heq : φ ∘ (Φ (-a) ∘ c) =ᶠ[𝓝 (0 : ℝ)] fun t => φ (c t) - a := by
      filter_upwards [hcd.continuousAt.preimage_mem_nhds
        ((hc.smooth.continuousOn.abs.isOpen_inter_preimage hc.isOpen isOpen_Iio).mem_nhds
          (show c 0 ∈ Ω ∩ (fun y => |φ y|) ⁻¹' Iio (δ / 2) from
            hc0.symm ▸ ⟨hzΩ, by rw [mem_preimage, hza]; exact haδ⟩))] with t ht
      have h1 : |φ (c t)| < δ / 2 := ht.2
      show φ (Φ (-a) (c t)) = _
      rw [(hc.move (c t) ht.1 (-a) (by
        rw [abs_lt] at h1 haδ ⊢
        constructor <;> linarith)).2, ← sub_eq_add_neg]
    rw [heq.deriv_eq, deriv_sub_const]
    exact hder

/-- The common points of a crossing sphere and a wall have arcs. -/
theorem hasArcs_inter_wall (hZ : IsLevelSphere Z) {V : Set N} (hV : IsOpen V)
    (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ V) (hK : IsCompact (Z ∩ {x | x ∈ V ∧ φ x = 0}))
    (hcross : ∀ x ∈ Z, x ∈ V → φ x = 0 → Crosses φ Z x) :
    HasArcs ↥(Z ∩ {x | x ∈ V ∧ φ x = 0}) := by
  set K := Z ∩ {x | x ∈ V ∧ φ x = 0}
  obtain ⟨-, U, f, hU, hf, hr, hZe⟩ := id hZ
  obtain ⟨f', R₁, hf', hR₁, hKR₁, hR₁U, hf'eq⟩ :=
    exists_contMDiff_eqOn hU hf hK fun x hx => (hZe.subset hx.1).1
  obtain ⟨φ', R₂, hφ', hR₂, hKR₂, hR₂V, hφ'eq⟩ :=
    exists_contMDiff_eqOn hV hφ hK fun x hx => hx.2.1
  have heq : {x | x ∈ R₁ ∩ R₂ ∧ f' x = 0 ∧ φ' x = 0} = K := by
    ext x
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨hZe.superset ⟨hR₁U h1, (hf'eq h1).symm.trans h3⟩, hR₂V h2, (hφ'eq h2).symm.trans h4⟩
    · intro hx
      exact ⟨⟨hKR₁ hx, hKR₂ hx⟩, (hf'eq (hKR₁ hx)).trans (hZe.subset hx.1).2,
        (hφ'eq (hKR₂ hx)).trans hx.2.2⟩
  rw [← heq]
  refine hasArcs_pairZeros_inter hf' hφ' (hR₁.inter hR₂) fun x hx h1 h2 => ?_
  have hxK : x ∈ K := heq.subset ⟨hx, h1, h2⟩
  obtain ⟨hxU, hx0⟩ := hZe.subset hxK.1
  have hev1 : f' =ᶠ[𝓝 x] f := hf'eq.eventuallyEq_of_mem (hR₁.mem_nhds hx.1)
  have hev2 : φ' =ᶠ[𝓝 x] φ := hφ'eq.eventuallyEq_of_mem (hR₂.mem_nhds hx.2)
  rw [(hev1.prodMk hev2).mfderiv_eq]
  exact (hcross x hxK.1 hxK.2.1 hxK.2.2).surjective_pair
    ((hφ.contMDiffAt (hV.mem_nhds hxK.2.1)).mdifferentiableAt (by simp))
    ((hf.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)) (hr x hxU hx0)
    (Eventually.of_forall fun y hy => (hZe.subset hy).2)

end CassonGordon
