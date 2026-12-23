/-
Still stages of round flat events are carried stretches.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Basic
import Canon.FoamCategories.Ball.Proofs.Spliced.RimFlow
import Canon.Lemmas.FloerLinks.EventValues.Proofs.RimArcs
import Canon.Lemmas.FloerLinks.PlanarStep.RestingMotion
import Canon.Lemmas.FloerLinks.Picture.Existence
import Canon.Lemmas.FloerLinks.SameLink.Proofs.Relink
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RestingColumn
import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Bridge.Proofs.Knot.Movie.Exist.Existence

/-!
# Still stages

A cobordism that is flat over a compact set and has no critical point of the time is in general
position at all times, so its picture moves by a flow of the plane that fixes everything outside a
larger compact set.  The diagram of the first link is carried along by this flow, so over a round
disc about the set the stage is shaped.

## Main results

* `FloerLinks.EventValues.IsFlatOver.isGenericOver_of_regular`: general position at the times
  without critical points.
* `FloerLinks.EventValues.IsFlatOver.isGenericOver_univ`: general position at all times.
* `FloerLinks.EventValues.IsFlatOver.exists_carryingFlow`: the flow and the moving link.
* `FloerLinks.EventValues.diagramSupport_inter_subset`: no segment outside touches a clean rim.
* `FloerLinks.EventValues.exists_stillStep`: **still stages are shaped**.
-/

noncomputable section

open FoamCat Set Filter GlFoam Canon Canon.LinkCobordism
open scoped Manifold ContDiff Topology NNReal

namespace FloerLinks.EventValues

open FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n m : ℕ} {V : Set (ℝ × ℝ)} {z₀ : ℝ}
  {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {S : Knot.LinkCobordism K L}

/-- A flat cobordism rests outside the set, as a surface of the slab. -/
theorem IsFlatOver.rest_toSlab (hS : IsFlatOver S V z₀) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ V →
      ((x, t) ∈ S.toSlab.carrier ↔ x ∈ K.toPeriodOne.image) := fun t ht x hx => by
  rw [Knot.Link.image_toPeriodOne]
  exact ⟨fun h => (hS.rest t ht x hx).1 h.1, fun h => ⟨(hS.rest t ht x hx).2 h, ht⟩⟩

/-- A point over a closed set that is approached from outside is a point of the first link that
stays on the surface, along both the link and the time. -/
theorem IsFlatOver.mem_tangentSpan_of_approached (hS : IsFlatOver S V z₀)
    {p : SpaceTime} (hp : p ∈ S.toSlab.carrier) (hV : shadowPoint p ∈ V)
    (hfr : ∃ᶠ q in 𝓝[S.toSlab.carrier] p, shadowPoint q ∉ V) :
    ∃ (i : Fin n) (u : ℝ), p.1 = K.toPeriodOne.curve i u ∧
      ((deriv (K.toPeriodOne.curve i) u, 0) : SpaceTime) ∈ tangentSpan S.toSlab.carrier p ∧
      ((0, 1) : SpaceTime) ∈ tangentSpan S.toSlab.carrier p := by
  set M := K.toPeriodOne with hM
  let A : Fin n → Set ℝ := fun i => {u | M.shadow i u ∉ V}
  -- it is a point of the link that is a limit from outside
  have hcl : p.1 ∈ ⋃ i, M.curve i '' closure (A i ∩ Icc 0 1) := by
    refine (isClosed_iUnion_of_finite fun i => ((isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal inter_subset_right isClosed_Icc)).image (M.smooth i).continuous).isClosed)
      |>.mem_of_frequently_of_tendsto (b := 𝓝[S.toSlab.carrier] p) ?_
        ((continuous_fst.tendsto p).mono_left nhdsWithin_le_nhds)
    refine (hfr.and_eventually self_mem_nhdsWithin).mono fun q ⟨hq, hqS⟩ => ?_
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((hS.rest_toSlab q.2 hqS.2 q.1 hq).1 hqS)
    refine mem_iUnion.2 ⟨i, s - ⌊s⌋,
      subset_closure ⟨?_, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    · show M.shadow i (s - ⌊s⌋) ∉ V
      rw [sub_eq_add_neg, ← Int.cast_neg, M.shadow_add_int, Link.shadow, hs]
      exact hq
    · rw [sub_eq_add_neg, ← Int.cast_neg, M.curve_add_int, hs]
  obtain ⟨i, u, hu, he⟩ := mem_iUnion.1 hcl
  have huA : u ∉ A i := fun h => h (by rw [Link.shadow, he]; exact hV)
  have huI : u ∈ closure (A i) := closure_mono inter_subset_left hu
  -- the points of the link near it from outside are on all slices
  have hall : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ closure (A i), ((M.curve i v, s) : SpaceTime) ∈
      S.toSlab.carrier := fun s hs v hv =>
    closure_minimal (s := A i) (fun w hw => (hS.rest_toSlab s hs _ hw).2 (mem_iUnion.2 ⟨i, w, rfl⟩))
      (S.toSlab.isCompact.isClosed.preimage ((M.smooth i).continuous.prodMk continuous_const)) hv
  refine ⟨i, u, he.symm, ?_, ?_⟩
  · have h := mem_tangentSpan_of_hasDerivWithinAt (S := S.toSlab.carrier) (A := closure (A i))
      (γ := fun v => ((M.curve i v, p.2) : SpaceTime))
      (((M.smooth i).differentiable (by simp) u).hasDerivAt.prodMk
        (hasDerivAt_const u p.2)).hasDerivWithinAt
      (accPt_iff_frequently_nhdsNE.2 (frequently_nhdsWithin_iff.2
        ((mem_closure_iff_frequently.1 huI).mono fun v hv =>
          ⟨subset_closure hv, fun (e : v = u) => huA (e ▸ hv)⟩)))
      fun v hv => hall p.2 hp.2 v hv
    rwa [show ((M.curve i u, p.2) : SpaceTime) = p from Prod.ext he rfl] at h
  · have h := mem_tangentSpan_of_hasDerivWithinAt (S := S.toSlab.carrier) (A := Icc (0 : ℝ) 1)
      (γ := fun s => ((p.1, s) : SpaceTime))
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt
      (uniqueDiffOn_Icc one_pos p.2 hp.2).accPt fun s hs => he ▸ hall s hs u huI
    exact h

/-- **Over a flat set the picture is in general position at the times without critical points.** -/
theorem IsFlatOver.isGenericOver_of_regular (hS : IsFlatOver S V z₀) (hV : IsClosed V)
    (hP : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf K) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hreg : ∀ p : SpaceTime, p.2 = τ → ¬ S.toSlab.IsCriticalPoint p) :
    S.toSlab.IsGenericOver τ univ := by
  obtain ⟨P, hP⟩ := hP
  have hgen := hP.isGeneric_toPeriodOne
  obtain ⟨hout, hcross, htriple⟩ :=
    isGenericOver_of_resting (T := S.toSlab) one_pos hV hS.rest_toSlab hgen hτ
  have hone : ∀ p ∈ S.toSlab.carrier, ∀ q ∈ S.toSlab.carrier, p.2 = q.2 →
      shadowPoint p = shadowPoint q → shadowPoint p ∈ V → p = q := fun p hp q hq ht he hpV => by
    obtain ⟨e0, e1⟩ := Prod.mk.inj he
    refine Prod.ext ?_ ht
    ext j
    fin_cases j
    exacts [e0, e1, (hS.height p.2 hp.2 p.1 hpV hp.1).trans
      (hS.height q.2 hq.2 q.1 (show shadowPoint q ∈ V from he ▸ hpV) hq.1).symm]
  refine ⟨fun p hpX => ⟨hreg p hpX.2.1, ?_⟩, fun p hpX q hqX he hne => ?_,
    fun p hpX q hqX w hwX he he' => ?_⟩
  · obtain ⟨hp, hpt, -⟩ := hpX
    by_cases hpV : shadowPoint p ∈ V
    swap
    · exact (hout p ⟨hp, hpt, hpV⟩).2
    intro v hv hv2 hv01
    by_cases hev : ∀ᶠ q in 𝓝[S.toSlab.carrier] p, shadowPoint q ∈ V
    · -- the height is constant near it
      have hz : ∀ᶠ q in 𝓝[S.toSlab.carrier] p, q.1 2 = p.1 2 := by
        filter_upwards [hev, self_mem_nhdsWithin] with q hq hqS
        exact (hS.height q.2 hqS.2 q.1 hq hqS.1).trans
          (hS.height p.2 hp.2 p.1 hpV hp.1).symm
      have h2 : v.1 2 = 0 := tangentSpan_le_ker
        ((EuclideanSpace.proj (2 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).hasFDerivAt hz hv
      obtain ⟨h0, h1⟩ := Prod.mk.inj hv01
      refine Prod.ext ?_ hv2
      ext j
      fin_cases j
      exacts [h0, h1, h2]
    · -- it is approached along the link
      obtain ⟨i, u, he, hu, hw⟩ :=
        hS.mem_tangentSpan_of_approached hp hpV (not_eventually.1 hev)
      obtain ⟨v₀, v₁, hli, hspan, -⟩ := S.toSlab.exists_curves hp
      set M := K.toPeriodOne with hM
      have hli' : LinearIndependent ℝ ![((0, 1) : SpaceTime), (deriv (M.curve i) u, 0)] := by
        refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
        simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk,
          zero_add, add_zero, Prod.mk_eq_zero, smul_eq_zero] at hxy
        exact ⟨hxy.2, hxy.1.resolve_right (M.deriv_ne_zero i u)⟩
      have hle : Submodule.span ℝ ({(0, 1), (deriv (M.curve i) u, 0)} : Set SpaceTime) =
          tangentSpan S.toSlab.carrier p := by
        refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) (le_of_eq ?_)
        · rintro x (rfl | rfl)
          exacts [hw, hu]
        · rw [hspan, ← Matrix.range_cons_cons_empty, ← Matrix.range_cons_cons_empty,
            finrank_span_eq_card hli, finrank_span_eq_card hli']
      rw [← hle, Submodule.mem_span_pair] at hv
      obtain ⟨x, y, rfl⟩ := hv
      obtain rfl : x = 0 := by simpa using hv2
      have hd := ((M.smooth i).differentiable (by simp) u).hasDerivAt
      have hds : deriv (M.shadow i) u = (deriv (M.curve i) u 0, deriv (M.curve i) u 1) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt u hd).prodMk
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt u hd)).deriv
      have hy : y • deriv (M.shadow i) u = 0 := by
        rw [hds]
        simpa [shadowPoint, Prod.ext_iff] using hv01
      rw [(smul_eq_zero.1 hy).resolve_right (hgen.1 i u)]
      simp
  · obtain ⟨hp, hpt, -⟩ := hpX
    obtain ⟨hq, hqt, -⟩ := hqX
    by_cases hpV : shadowPoint p ∈ V
    · exact absurd (hone p hp q hq (hpt.trans hqt.symm) he hpV) hne
    · exact hcross p ⟨hp, hpt, hpV⟩ q ⟨hq, hqt, he ▸ hpV⟩ he hne
  · obtain ⟨hp, hpt, -⟩ := hpX
    obtain ⟨hq, hqt, -⟩ := hqX
    obtain ⟨hw, hwt, -⟩ := hwX
    by_cases hpV : shadowPoint p ∈ V
    · exact .inl (hone p hp q hq (hpt.trans hqt.symm) he hpV)
    · exact htriple p ⟨hp, hpt, hpV⟩ q ⟨hq, hqt, he ▸ hpV⟩ w ⟨hw, hwt, he' ▸ hpV⟩ he he'

/-- **Over a flat set without critical points the picture is in general position.** -/
theorem IsFlatOver.isGenericOver_univ (hS : IsFlatOver S V z₀) (hV : IsClosed V)
    (hP : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf K)
    (hstill : ∀ p, ¬ S.toSlab.IsCriticalPoint p) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    S.toSlab.IsGenericOver τ univ :=
  hS.isGenericOver_of_regular hV hP hτ fun p _ => hstill p

/-- **A velocity of the picture** of a still stage that vanishes outside an open set about the
flat set. -/
theorem IsFlatOver.exists_stillVelocity (hS : IsFlatOver S V z₀) (hVc : IsCompact V)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hVO : V ⊆ O)
    (hP : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf K)
    (hstill : ∀ p, ¬ S.toSlab.IsCriticalPoint p) :
    ∃ (Y : (ℝ × ℝ) × ℝ → ℝ × ℝ) (w : SpaceTime → ℝ) (W : Set SpaceTime),
      ContDiff ℝ ∞ Y ∧ HasCompactSupport Y ∧ (∀ y ∉ O, ∀ t, Y (y, t) = 0) ∧
      ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ IsOpen W ∧
      (∀ p : SpaceTime, p.2 ∈ Icc (0 : ℝ) 1 → p ∈ W) ∧
      ∀ p ∈ S.toSlab.carrier, p ∈ W →
        liftVelocity (Y (shadowTime p)) (w p) ∈ tangentSpan S.toSlab.carrier p := by
  set T := S.toSlab with hT
  have hgen := fun τ hτ => hS.isGenericOver_univ hVc.isClosed hP hstill (τ := τ) hτ
  -- a velocity of the picture
  obtain ⟨R, hR, hbig⟩ : ∃ R > 0, ∀ p ∈ T.carrier, (p.1 0) ^ 2 + (p.1 1) ^ 2 < R ^ 2 := by
    obtain ⟨B, hB⟩ := T.isCompact.bddAbove_image (f := fun p : SpaceTime =>
      (p.1 0) ^ 2 + (p.1 1) ^ 2) (by fun_prop : Continuous _).continuousOn
    refine ⟨|B| + 1, by positivity, fun p hp => ?_⟩
    have h := hB (mem_image_of_mem _ hp)
    nlinarith [le_abs_self B, abs_nonneg B]
  obtain ⟨X, OX, hX, hXc, -, hZX, -, -, hXtan⟩ := exists_planeField (T := T) (c := (0 : ℝ × ℝ))
    (c₀ := (0 : ℝ × ℝ)) (r := R) (ρ := R + 1) (a := 0) (b := 1) (U₀ := univ)
    (fun p hp _ h => absurd h (by simpa using (hbig p hp).ne))
    (fun p hp _ _ _ h => absurd h (by simpa using (hbig p hp).ne))
    (fun p hp _ => show ((p.1 0 - 0) ^ 2 + (p.1 1 - 0) ^ 2 : ℝ) < (R + 1) ^ 2 by
      nlinarith [hbig p hp])
    (fun y hy => lt_of_le_of_lt (α := ℝ) hy (by nlinarith))
    isClosed_univ hgen
  -- cut off outside the set
  obtain ⟨χ, hχ, hχ1, -, hχO⟩ := exists_contDiff_bump hVc hO hVO
  let Y : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun x => χ x.1 • X x
  have hY : ContDiff ℝ ∞ Y := (hχ.comp contDiff_fst).smul hX
  have hYc : HasCompactSupport Y := hXc.mono' fun x hx => subset_tsupport X fun h =>
    hx (by simp [Y, h])
  have hYtan : ∀ p ∈ T.carrier, shadowTime p ∈ (univ : Set ((ℝ × ℝ) × ℝ)) →
      ∃ z, liftVelocity (Y (shadowTime p)) z ∈ tangentSpan T.carrier p := fun p hp _ => by
    obtain ⟨z, hz⟩ := hXtan p hp (hZX ⟨mem_univ _, T.mem_slab p hp⟩)
    refine ⟨χ (shadowPoint p) * z, ?_⟩
    by_cases hpV : shadowPoint p ∈ V
    · have h1 : χ (shadowPoint p) = 1 := hχ1.self_of_nhdsSet _ hpV
      simpa [Y, h1] using hz
    have hw : ((0, 1) : SpaceTime) ∈ tangentSpan T.carrier p :=
      mem_tangentSpan_of_hasDerivWithinAt (A := Icc (0 : ℝ) 1)
        (γ := fun t => ((p.1, t) : SpaceTime))
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt
        (uniqueDiffOn_Icc one_pos p.2 hp.2).accPt fun t ht =>
          (hS.rest_toSlab t ht _ hpV).2 ((hS.rest_toSlab p.2 hp.2 _ hpV).1 hp)
    convert add_mem (Submodule.smul_mem _ (χ (shadowPoint p)) hz)
      (Submodule.smul_mem _ (1 - χ (shadowPoint p)) hw) using 1
    refine Prod.ext ?_ (by simp [liftVelocity])
    ext j
    fin_cases j <;> simp [liftVelocity, Y]
  obtain ⟨w, W, hw, hwc, hW, hZW, hwtan⟩ := T.exists_heightField hY
    (isClosed_univ.prod isClosed_Icc : IsClosed ((univ : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1))
    isOpen_univ (subset_univ _)
    (fun p hp hpZ => (hgen _ hpZ.2).1 p ⟨hp, rfl, mem_univ _⟩) hYtan
  refine ⟨Y, w, W, hY, hYc, fun y hy t => ?_, hw, hwc, hW,
    fun p hp => hZW (show shadowTime p ∈ (univ : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1 from
      ⟨mem_univ _, hp⟩), hwtan⟩
  show χ y • X (y, t) = 0
  rw [image_eq_zero_of_notMem_tsupport fun h => hy (hχO h), zero_smul]

/-- **The picture of a still stage is carried by a flow of the plane** that fixes what is outside
an open set about the flat set, and the links on the way are the moved first link. -/
theorem IsFlatOver.exists_carryingFlow (hS : IsFlatOver S V z₀) (hVc : IsCompact V)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hVO : V ⊆ O)
    (hP : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf K)
    (hstill : ∀ p, ¬ S.toSlab.IsCriticalPoint p) :
    ∃ (G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
      (Φ : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      Continuous (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2) ∧ (∀ y, G 0 y = y) ∧
      (∀ t, ∀ y ∉ O, G t y = y) ∧
      (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ q.1 i q.2) ∧ Φ 0 = K ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier) ∧
      (∀ t i u, G t (planeProj (Φ 0 i u)) = planeProj (Φ t i u)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, S.toSlab.IsSliceAt t (Φ t).toPeriodOne := by
  set T := S.toSlab with hT
  obtain ⟨Y, w, W, hY, hYc, hYO, hw, hwc, hW, hZW, hwtan⟩ :=
    hS.exists_stillVelocity hVc hO hVO hP hstill
  obtain ⟨KY, hKY⟩ := (hY.of_le (by simp) : ContDiff ℝ 1 Y).lipschitzWith_of_hasCompactSupport
    hYc one_ne_zero
  obtain ⟨BY, hBY⟩ := hYc.exists_bound_of_continuous hY.continuous
  obtain ⟨P, hPs, hP0, hPa, hP, hPt⟩ := exists_unitSpeedFlow hY hKY hBY
  obtain ⟨Kw, hKw⟩ := (hw.of_le (by simp) : ContDiff ℝ 1 w).lipschitzWith_of_hasCompactSupport
    hwc one_ne_zero
  obtain ⟨Bw, hBw⟩ := hwc.exists_bound_of_continuous hw.continuous
  let ι : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => !₂[z.1.1, z.1.2, z.2]
        map_add' := fun y z => by ext j; fin_cases j <;> simp
        map_smul' := fun s z => by ext j; fin_cases j <;> simp }
  let u : SpaceTime → EuclideanSpace ℝ (Fin 3) := fun p => ι (Y (shadowTime p), w p)
  have hu : ContDiff ℝ ∞ u := ι.contDiff.comp ((hY.comp shadowTime.contDiff).prodMk hw)
  have hKu : LipschitzWith (‖ι‖₊ * max (KY * ‖shadowTime‖₊) Kw) u :=
    ι.lipschitz.comp ((hKY.comp shadowTime.lipschitz).prodMk hKw)
  have hBu : ∀ p, ‖u p‖ ≤ ‖ι‖ * max BY Bw := fun p =>
    (ι.le_opNorm _).trans (mul_le_mul_of_nonneg_left (max_le_max (hBY _) (hBw _)) (norm_nonneg _))
  obtain ⟨Ψ, hΨs, hΨ0, hΨa, hΨ, hΨt⟩ := exists_unitSpeedFlow hu hKu hBu
  have hKV : LipschitzWith KY fun x => (Y x, (1 : ℝ)) := LipschitzWith.of_dist_le_mul fun p q => by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hKY.dist_le_mul p q
  have hproj : ∀ t p, shadowTime (Ψ t p) = P t (shadowTime p) := fun t p => congrFun
    (integralCurve_unique hKV (γ := fun t => shadowTime (Ψ t p))
      (δ := fun t => P t (shadowTime p)) (fun v => by
        have h := shadowTime.hasFDerivAt.comp_hasDerivAt v (hΨ p v)
        rwa [show ((u (Ψ v p), 1) : SpaceTime) =
          liftVelocity (Y (shadowTime (Ψ v p))) (w (Ψ v p)) from rfl,
          shadowTime_liftVelocity] at h)
      (hP _) (t₀ := 0) (by simp [hΨ0, hP0])) t
  let F : T.SurfaceFlow W :=
    { flow := Ψ
      velocity := u
      contDiff_velocity := hu
      contDiff_flow := hΨs
      flow_zero := hΨ0
      flow_add := hΨa
      hasDerivAt_flow := hΨ
      flow_time := hΨt
      isOpen := hW
      tangent := fun p hp hpW => hwtan p hp hpW }
  have horbit : ∀ p ∈ T.carrier, ∀ σ ∈ Icc (0 : ℝ) 1, Ψ (σ - p.2) p ∈ T.carrier :=
    fun p hp σ hσ => (F.mem_of_cylinder one_pos subset_rfl (D := univ)
      (fun q _ hqt _ => hZW q hqt)
      (fun _ _ _ => mem_univ _) hp (T.mem_slab p hp) (mem_univ _) σ hσ).1
  -- the motions
  let g : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun t =>
    { toFun := fun y => (P t (y, 0)).1
      invFun := fun y => (P (-t) (y, t)).1
      left_inv := fun y => by
        show (P (-t) ((P t (y, 0)).1, t)).1 = y
        rw [show ((P t (y, 0)).1, t) = P t (y, 0) from Prod.ext rfl (by simp [hPt]), ← hPa,
          neg_add_cancel, hP0]
      right_inv := fun y => by
        show (P t ((P (-t) (y, t)).1, 0)).1 = y
        rw [show ((P (-t) (y, t)).1, (0 : ℝ)) = P (-t) (y, t) from Prod.ext rfl (by simp [hPt]),
          ← hPa, add_neg_cancel, hP0]
      continuous_toFun := (hPs.continuous.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))).fst
      continuous_invFun := (hPs.continuous.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))).fst }
  let f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun t x => (Ψ t (x, 0)).1
  let f' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun t x => (Ψ (-t) (x, t)).1
  have hf : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => f q.1 q.2 :=
    (hΨs.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).fst
  have hf' : ∀ t, ContDiff ℝ ∞ (f' t) := fun t =>
    (hΨs.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).fst
  have hft : ∀ t, ContDiff ℝ ∞ (f t) := fun t => hf.comp (contDiff_const.prodMk contDiff_id)
  have hleft : ∀ t x, f' t (f t x) = x := fun t x => by
    show (Ψ (-t) ((Ψ t (x, 0)).1, t)).1 = x
    rw [show ((Ψ t (x, 0)).1, t) = Ψ t (x, 0) from Prod.ext rfl (by simp [hΨt]), ← hΨa,
      neg_add_cancel, hΨ0]
  have hd : ∀ t x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (f t) x) := fun t x => by
    rw [mfderiv_eq_fderiv]
    have hid := fderiv_comp x ((hf' t).differentiable (by simp) (f t x))
      ((hft t).differentiable (by simp) x)
    rw [show f' t ∘ f t = id from funext (hleft t), fderiv_id] at hid
    exact Function.LeftInverse.injective (g := fderiv ℝ (f' t) (f t x))
      fun v => (congr($hid v)).symm
  let Φ : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n := fun t =>
    K.map (f t) (hft t).contMDiff (Function.LeftInverse.injective (hleft t)) (hd t)
  have hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ q.1 i q.2 := fun i =>
    hf.comp (contDiff_fst.prodMk ((K.contDiff i).comp contDiff_snd))
  have hf0 : ∀ x, f 0 x = x := fun x => by simp [f, hΨ0]
  have hΦ0 : Φ 0 = K := Knot.Link.ext fun i u => hf0 _
  have hzero : ∀ x, (x, (0 : ℝ)) ∈ T.carrier ↔ x ∈ K.carrier := fun x => by
    rw [← Knot.Link.image_toPeriodOne K]
    exact Set.ext_iff.1 T.slice_zero.1 x
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier := fun t ht x => by
    rw [Knot.Link.carrier_map]
    refine ⟨fun hx => ⟨f' t x, (hzero _).1 ?_, ?_⟩, ?_⟩
    · have h := horbit (x, t) ⟨hx, ht⟩ 0 (left_mem_Icc.2 zero_le_one)
      rw [show (0 : ℝ) - ((x, t) : SpaceTime).2 = -t from zero_sub t] at h
      rwa [show ((f' t x, 0) : SpaceTime) = Ψ (-t) (x, t) from
        Prod.ext rfl (by simp [hΨt])]
    · show (Ψ t ((Ψ (-t) (x, t)).1, 0)).1 = x
      rw [show ((Ψ (-t) (x, t)).1, (0 : ℝ)) = Ψ (-t) (x, t) from Prod.ext rfl (by simp [hΨt]),
        ← hΨa, add_neg_cancel, hΨ0]
    · rintro ⟨y, hy, rfl⟩
      have h := horbit (y, 0) ((hzero y).2 hy) t ht
      rw [show t - ((y, (0 : ℝ)) : SpaceTime).2 = t from sub_zero t] at h
      rw [show ((f t y, t) : SpaceTime) = Ψ t (y, 0) from Prod.ext rfl (by simp [hΨt])]
      exact h.1
  refine ⟨g, Φ, ?_, fun y => ?_, fun t y hy => ?_, hΦ, hΦ0, hmem, fun t i u => ?_, fun t ht => ?_⟩
  · exact (hPs.continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).fst
  · show (P 0 (y, 0)).1 = y
    rw [hP0]
  · have hzero' : ∀ s, Y (y, s) = 0 := hYO y hy
    have h := congrFun (integralCurve_unique hKV (γ := fun v => P v (y, 0))
      (δ := fun v => (y, v)) (hP _) (fun v => by
        rw [hzero']
        exact (hasDerivAt_const v y).prodMk (hasDerivAt_id v)) (t₀ := 0) (hP0 _)) t
    exact congrArg Prod.fst h
  · show (P t (planeProj (Φ 0 i u), 0)).1 = planeProj (f t (K i u))
    rw [hΦ0]
    exact congrArg Prod.fst (hproj t (K i u, 0)).symm
  · refine Canon.LinkCobordism.isTracedBy_of_slice_eq (T := T)
      (c := fun i τ s => (Φ τ).toPeriodOne.curve i s)
      (fun i => (hΦ i).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
      (fun i τ s => (Φ τ).toPeriodOne.deriv_ne_zero i s) (fun τ hτ => ?_) ?_ t ht
    · refine (Set.ext fun x => ?_).trans (Φ τ).image_toPeriodOne.symm
      exact ⟨fun hx => (hmem τ hτ x).1 hx.1, fun hx => ⟨(hmem τ hτ x).2 hx, hτ⟩⟩
    · rw [hΦ0]
      exact T.slice_zero.isTracedSlice

/-- The interior of a round disc is the open one. -/
private theorem interior_disc {c : ℝ × ℝ} {r : ℝ} (hr : r ≠ 0) :
    interior (Canon.roundDisc c r) = Canon.openRoundDisc c r :=
  Set.ext fun _ => (MorseFlat.mem_interior_iff_discFun hr).trans sub_neg

/-- **No segment outside touches a clean rim**: over the disc a diagram has its segments in it
alone. -/
theorem diagramSupport_inter_subset {X : DrawnLink} {o c : ℝ × ℝ} {ρ r : ℝ} {M : ℕ} (hr : r ≠ 0)
    (hfit : FitsDisc X.diagram (Canon.roundDisc o ρ) M)
    (himg : X.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hclean : X.link.toPeriodOne.HasCleanRim c r) :
    diagramSupport X.diagram ∩ Canon.roundDisc o ρ ⊆
      discSupport X.diagram (Canon.roundDisc o ρ) := by
  rintro q ⟨hq, hqU⟩
  by_contra hdisc
  -- near the point the diagram avoids the interior
  obtain ⟨D, hD⟩ : ∃ D : Set (ℝ × ℝ), D = ⋃ e ∈ {e | InDisc X.diagram (Canon.roundDisc o ρ) e},
      segment ℝ (X.diagram.tail e) (X.diagram.head e) := ⟨_, rfl⟩
  have hDcl : IsClosed D := hD ▸ Set.Finite.isClosed_biUnion (toFinite _) fun e _ => by
    rw [← convexHull_pair]
    exact ((finite_singleton _).insert _).isClosed_convexHull (𝕜 := ℝ)
  have hqD : q ∉ D := fun h => by
    obtain ⟨e, he, hqe⟩ := mem_iUnion₂.1 (hD ▸ h)
    exact hdisc (mem_iUnion₂.2 ⟨_, ⟨e, he, rfl⟩, hqe⟩)
  obtain ⟨x, hx, hxq⟩ : X.chart q ∈ planeProj '' X.link.carrier :=
    Placement.image_support X.draws ▸ mem_image_of_mem _ hq
  set M' := X.link.toPeriodOne with hM'
  obtain ⟨i, u, hu⟩ : ∃ i u, M'.curve i u = x := by
    have h := (Knot.Link.image_toPeriodOne X.link).superset hx
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
    exact ⟨i, u, hu⟩
  have hsh : M'.shadow i u = X.chart q := by rw [← hxq, ← hu]; rfl
  have houter : ∀ v, X.chart.symm (M'.shadow i v) ∉ D →
      M'.shadow i v ∉ Canon.openRoundDisc c r := fun v hv hlt => by
    obtain ⟨q', hq', e⟩ : M'.shadow i v ∈ X.chart '' diagramSupport X.diagram := by
      rw [Placement.image_support X.draws]
      exact ⟨_, (Knot.Link.image_toPeriodOne X.link).subset (mem_iUnion.2 ⟨i, v, rfl⟩), rfl⟩
    obtain ⟨e', he'⟩ := mem_iUnion.1 hq'
    have hnot : ¬ InDisc X.diagram (Canon.roundDisc o ρ) e' := fun h => hv (by
      rw [← e, Homeomorph.symm_apply_apply, hD]
      exact mem_iUnion₂.2 ⟨e', h, he'⟩)
    have hint : q' ∈ interior (Canon.roundDisc o ρ) := by
      rw [← X.chart.injective.mem_set_image, X.chart.image_interior, himg, e]
      exact (interior_disc hr).superset hlt
    exact notMem_interior_of_not_inDisc hfit hnot he' hint
  have hev : ∀ᶠ v in 𝓝 u, r ^ 2 ≤ M'.sqDist c i v := by
    have hc : Continuous (M'.shadow i) :=
      ((contDiff_euclidean.1 (M'.smooth i) 0).continuous.prodMk
        (contDiff_euclidean.1 (M'.smooth i) 1).continuous)
    filter_upwards [(X.chart.symm.continuous.comp hc).continuousAt.preimage_mem_nhds
      (hDcl.isOpen_compl.mem_nhds (show X.chart.symm (M'.shadow i u) ∉ D by
        rwa [hsh, Homeomorph.symm_apply_apply]))] with v hv
    exact not_lt.1 (houter v hv)
  have hat : M'.sqDist c i u = r ^ 2 := le_antisymm
    (show M'.shadow i u ∈ Canon.roundDisc c r from hsh ▸ himg ▸ mem_image_of_mem _ hqU)
    hev.self_of_nhds
  have hmin : IsLocalMin (M'.sqDist c i) u := hev.mono fun v hv => hat ▸ hv
  refine (hclean i u hat).1 ?_
  have hd := hmin.deriv_eq_zero
  rw [(M'.hasDerivAt_sqDist_self c i u).deriv] at hd
  linarith

/-- **A still stage is shaped.** -/
theorem exists_stillStep {X : DrawnLink} {o c : ℝ × ℝ} {ρ r : ℝ}
    (hfit : AgreeOutside X.diagram X.diagram (Canon.roundDisc o ρ) X.diagram.numCrossings)
    (himg : X.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hclean : X.link.toPeriodOne.HasCleanRim c r) (hVc : IsCompact V)
    (hV : V ⊆ Canon.openRoundDisc c r) {l : ℕ}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    {S' : Knot.LinkCobordism X.link L'} (hS : IsFlatOver S' V z₀)
    (hstill : ∀ p, ¬ S'.toSlab.IsCriticalPoint p) :
    ∃ (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd : Draws X.diagram L' h),
      EqOn h X.chart (interior (Canon.roundDisc o ρ))ᶜ ∧
      IsShapedMovie N k (Canon.roundDisc o ρ) (Canon.roundDisc c r) X
        ⟨X.diagram, X.uncoloured, X.apart, l, L', h, hd⟩ S' := by
  obtain ⟨-, hP, -⟩ := id X.draws
  have hr : r ≠ 0 := fun h0 => by
    obtain ⟨-, -, ⟨q, hq⟩, -⟩ := hfit
    have h := mem_image_of_mem X.chart hq
    rw [X.chart.image_interior, himg, h0] at h
    have hs : Canon.roundDisc c 0 ⊆ {c} := fun y hy => by
      replace hy : (y.1 - c.1) ^ 2 + (y.2 - c.2) ^ 2 ≤ (0 : ℝ) ^ 2 := hy
      exact Prod.ext (by nlinarith [sq_nonneg (y.2 - c.2)]) (by nlinarith [sq_nonneg (y.1 - c.1)])
    simpa using interior_mono hs h
  obtain ⟨G, Φ, hG, hG0, hGout, hΦ, hΦ0, hmem, hGΦ, hslice⟩ := hS.exists_carryingFlow hVc
    (isOpen_lt (f := fun y : ℝ × ℝ => (y.1 - c.1) ^ 2 + (y.2 - c.2) ^ 2) (by fun_prop)
      continuous_const) hV hP hstill
  have hgen := fun τ hτ => hS.isGenericOver_univ hVc.isClosed hP hstill (τ := τ) hτ
  have hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ P : Diagram.PlaneDiagram X.numComponents,
      P.IsProjectionOf (Φ t) := fun t ht =>
    Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne
      ((hslice t ht).isGeneric (hgen t ht))
  have hdraw : ∀ t ∈ Icc (0 : ℝ) 1, Draws X.diagram (Φ t) (X.chart.trans (G t)) := fun t ht =>
    PlanarStep.draws_followingMotion (hΦ0.symm ▸ X.draws) hΦ hreg hG hG0
      (fun t _ i s => hGΦ t i s) ht
  -- the diagram on the last link
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨P₁, hP₁⟩ : ∃ P : Diagram.PlaneDiagram l, P.IsProjectionOf L' :=
    Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne
      ((show S'.toSlab.IsSliceAt 1 L'.toPeriodOne from S'.toSlab.slice_one).isGeneric (hgen 1 h1))
  obtain ⟨D₁, k₁, hu₁, ha₁, hd₁⟩ := Picture.exists_drawnLink_of_isProjectionOf hP₁
  let A : DrawnLink := ⟨D₁, hu₁, ha₁, l, L', k₁, hd₁⟩
  let B : DrawnLink := ⟨X.diagram, X.uncoloured, X.apart, X.numComponents, Φ 1,
    X.chart.trans (G 1), hdraw 1 h1⟩
  obtain ⟨C, hC⟩ := (Knot.LinkCobordism.cylinder A.link).exists_sameFrames_of_isSliceAt
    (M₀ := A.link) (M₁ := B.link) (Knot.LinkCobordism.cylinder A.link).toSlab.slice_zero
    (IsSliceAt.transfer S'.toSlab.slice_one (hslice 1 h1)
      (Knot.LinkCobordism.cylinder A.link).toSlab.slice_one)
  have hd : Draws X.diagram L' (X.chart.trans (G 1)) := SameLink.draws_of_sameFrames (X := A)
    (X' := B) hC
  have hfix : ∀ t, EqOn (X.chart.trans (G t)) X.chart (interior (Canon.roundDisc o ρ))ᶜ :=
    fun t y hy => hGout t _ fun hlt => hy (by
      rw [← X.chart.injective.mem_set_image, X.chart.image_interior, himg]
      exact (interior_disc hr).superset hlt)
  refine ⟨_, hd, hfix 1, isShapedMovie_of_carried hfit
    (diagramSupport_inter_subset hr hfit.2.2.2.2.2.1 himg hclean)
    (fun q _ => by rw [← himg, X.chart.injective.mem_set_image]) (Φ := Φ) ⟨hΦ, hmem⟩
    (H := fun t => X.chart.trans (G t))
    (hG.comp (continuous_fst.prodMk (X.chart.continuous.comp continuous_snd))) hdraw
    (fun t _ => (hfix t).mono fun y hy => hy.2)
    (fun y _ => hG0 _) (fun _ _ => rfl) fun t ht x hx => hS.rest t ht x fun hxV => hx ?_⟩
  exact le_of_lt (α := ℝ) (show (x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2 < r ^ 2 from hV hxV)

end FloerLinks.EventValues

end
