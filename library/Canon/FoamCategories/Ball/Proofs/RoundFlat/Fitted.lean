/-
Inner drawings placed by a similarity on the rim of a small disc.
-/
import Canon.Lemmas.FloerLinks.Adapted.Proofs.Fitted

/-!
# Inner drawings with a round small disc

The part of a link over a round disc is drawn in a given round disc, the chart agreeing on the rim
with a given chart, as by `Adapted.exists_fitted`; here the chart is moreover, on the rim of the
small disc, the similarity that takes this disc onto its place, as the standard pieces of a
critical point need.

## Main results

* `FloerLinks.EventValues.exists_fittedSimilar`: the inner drawing.
-/

open Set Filter Topology GlFoam FoamCat
open AffineMap (lineMap)
open Canon (circlePlanePoint)
open FloerLinks.MorseFlat FloerLinks.Adapted
open scoped Manifold

noncomputable section

namespace FloerLinks.EventValues

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {o c c' : ℝ × ℝ} {ρ r r' : ℝ}

/-- **Inner drawings with a round small disc.**  The part of a link over a round disc is drawn in
a given round disc with a chart that agrees on the rim with a given one and is a similarity on the
rim of a small disc. -/
theorem exists_fittedSimilar {P : Diagram.PlaneDiagram n} (hP : P.IsProjectionOf L) (hρ : 0 < ρ)
    (hL : CrossesRim L c r) {H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hH : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = H x)
    (hHU : H '' roundDisc o ρ = roundDisc c r) (hL' : CrossesRim L c' r')
    (hsub : roundDisc c' r' ⊆ interior (roundDisc c r)) :
    ∃ (E : DrawnDiagram) (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (o' : ℝ × ℝ) (ρ' : ℝ)
      (ci : Fin E.numEdges → Fin n) (ui : Fin E.numEdges → ℝ → ℝ),
      CrossingsApart E ∧ g '' roundDisc o ρ = roundDisc c r ∧
      EqOn g H (frontier (roundDisc o ρ)) ∧
      RunsAlong E (InDisc E (roundDisc o ρ)) L g (roundDisc c r) ci ui ∧
      (∀ f, InDisc E (roundDisc o ρ) f ∨
        segment ℝ (E.tail f) (E.head f) ∩ interior (roundDisc o ρ) = ∅) ∧
      (∀ x, convexHull ℝ (corners E x) ⊆ interior (roundDisc o ρ) ∨
        Disjoint (convexHull ℝ (corners E x)) (roundDisc o ρ)) ∧
      0 < ρ' ∧ roundDisc o' ρ' ⊆ interior (roundDisc o ρ) ∧
      g '' roundDisc o' ρ' = roundDisc c' r' ∧
      (∀ p ∈ frontier (roundDisc o' ρ'), g p = c' + (r' / ρ') • (p - o')) ∧
      ∀ f, InDisc E (roundDisc o' ρ') f ∨
        segment ℝ (E.tail f) (E.head f) ∩ interior (roundDisc o' ρ') = ∅ := by
  classical
  have hr := hL.radius_pos
  have hr' := hL'.radius_pos
  -- the small disc is well inside
  obtain ⟨a, ha, hsmall⟩ : ∃ a < r ^ 2, ∀ z ∈ roundDisc c' r',
      (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 < a := by
    obtain ⟨w, hw, hmax⟩ := (isCompact_roundDisc c' r').exists_isMaxOn
      ⟨c', show (c'.1 - c'.1) ^ 2 + (c'.2 - c'.2) ^ 2 ≤ r' ^ 2 by nlinarith [sq_nonneg r']⟩
      (f := fun z : ℝ × ℝ => (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2) (by fun_prop)
    have hlt : (w.1 - c.1) ^ 2 + (w.2 - c.2) ^ 2 < r ^ 2 :=
      sub_neg.1 ((mem_interior_iff_discFun hr.ne').1 (hsub hw))
    obtain ⟨a, h1, h2⟩ := exists_between hlt
    exact ⟨a, h2, fun z hz => (hmax hz).trans_lt h1⟩
  -- the twist that puts the rim points in place
  obtain ⟨φ, hφc, hφm, hφt, hHφ⟩ := exists_rimLift hH hρ hr hHU
  obtain ⟨ψ, hψm, hψt, hφψ⟩ := exists_angleInverse hφc hφm hφt
  let X := {x | ∃ i t, planeProj (L i t) = x ∧ discFun c r x = 0}
  have : Finite X := hL.finite_rimPoints.to_subtype
  choose θ hθ using fun x : X =>
    exists_angle hr (show discFun c r x.1 = 0 by obtain ⟨-, -, -, h⟩ := x.2; exact h)
  obtain ⟨T, τ, hT, hτ⟩ := exists_twist hr ha (lt_add_one (r ^ 2)) θ hψm hψt
  -- scaling onto the given disc
  set k : ℝ := ρ / r with hk
  have hk0 : 0 < k := div_pos hρ hr
  let Sc : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := ((Homeomorph.addRight (-c)).trans
    (Homeomorph.smulOfNeZero k hk0.ne')).trans (Homeomorph.addLeft o)
  have hSc : ∀ z, Sc z = o + k • (z - c) := fun z => by simp [Sc, sub_eq_add_neg]
  let M : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := T.trans Sc
  have hscale : ∀ (e : ℝ × ℝ) (R : ℝ) z,
      discFun (Sc e) (k * R) (M z) = k ^ 2 * discFun e R (T z) := fun e R z => by
    simp only [M, Homeomorph.trans_apply, hSc, discFun, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
    ring
  have hkr : k * r = ρ := by rw [hk, div_mul_cancel₀ _ hr.ne']
  have hrim : ∀ t, M (circlePlanePoint c r t) = circlePlanePoint o ρ (τ t) := fun t => by
    rw [show M (circlePlanePoint c r t) = Sc (T (circlePlanePoint c r t)) from rfl, hT.rim, hSc,
      ← hkr]
    ext <;> simp [circlePlanePoint] <;> ring
  have hMouter : ∀ z, discFun o ρ (M z) = k ^ 2 * discFun c r z := fun z => by
    rw [show o = Sc c by simp [hSc], ← hkr, hscale]
    simp only [discFun, hT.sqDist_eq]
  have hfixT : ∀ z, (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 ≤ a → T z = z := fun z hz =>
    hT.apply_of_notMem z fun h => h.1.not_ge hz
  -- the small disc and its copy
  have hinner : ∀ z, discFun (Sc c') (k * r') (M z) ≤ 0 ∨ discFun c' r' z ≤ 0 → T z = z := by
    rintro z (h | h)
    · rw [hscale] at h
      refine hfixT z ?_
      rw [← hT.sqDist_eq]
      exact (hsmall _ (mem_roundDisc_iff_discFun.2
        (nonpos_of_mul_nonpos_right h (by positivity)))).le
    · exact hfixT z (hsmall z (mem_roundDisc_iff_discFun.2 h)).le
  have hiff : ∀ z, discFun (Sc c') (k * r') (M z) ≤ 0 ↔ discFun c' r' z ≤ 0 := fun z => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hfix := hinner z (.inl h)
      rw [hscale, hfix] at h
      exact nonpos_of_mul_nonpos_right h (by positivity)
    · rw [hscale, hinner z (.inr h)]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) h
  set W := roundDisc (Sc c') (k * r') with hW
  have hka : k ^ 2 * a < ρ ^ 2 := by
    rw [← hkr, mul_pow]
    exact mul_lt_mul_of_pos_left ha (by positivity)
  have hin' : ∀ z ∈ W, (z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2 ≤ k ^ 2 * a := fun z hz => by
    obtain ⟨w, rfl⟩ := M.surjective z
    have hw := hsmall w (mem_roundDisc_iff_discFun.2 ((hiff w).1 (mem_roundDisc_iff_discFun.1 hz)))
    have he := hMouter w
    simp only [discFun] at he
    nlinarith [mul_le_mul_of_nonneg_left hw.le (sq_nonneg k), hkr]
  have hin : W ⊆ interior (roundDisc o ρ) := fun z hz =>
    lt_mem_interior ((hin' z hz).trans_lt hka)
  -- a drawing of the moved link
  have hMfun : ⇑M = (fun w => o + k • (w - c)) ∘ ⇑T := funext fun w => by simp [M, hSc]
  obtain ⟨L₂, P₂, hP₂, hrel⟩ := exists_shiftedLink hP (T := M)
    (by rw [hMfun]; exact ContDiff.comp (by fun_prop) hT.contDiff) fun z => by
    have h1 : HasFDerivAt (fun w => o + k • (w - c))
        (k • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (T z) :=
      (((hasFDerivAt_id (T z)).sub_const c).const_smul k).const_add o
    rw [hMfun, (h1.comp z (hT.contDiff.differentiable (by simp) z).hasFDerivAt).fderiv]
    exact fun v w h => hT.regular z (smul_right_injective (ℝ × ℝ) hk0.ne' (by simpa using h))
  have hLo : CrossesRim L₂ o ρ := hL.shifted hρ hrel (pow_ne_zero 2 hk0.ne') fun z hz =>
    ⟨(mul_eq_zero.1 ((hMouter z).symm.trans hz)).resolve_left (pow_ne_zero 2 hk0.ne'),
      Eventually.of_forall hMouter⟩
  have hLi : CrossesRim L₂ (Sc c') (k * r') :=
    hL'.shifted (mul_pos hk0 hr') hrel (pow_ne_zero 2 hk0.ne') fun z hz => by
      have hfix := hinner z (.inl hz.le)
      rw [hscale, hfix] at hz
      have hz0 := (mul_eq_zero.1 hz).resolve_left (pow_ne_zero 2 hk0.ne')
      have hopen : IsOpen {w : ℝ × ℝ | (w.1 - c.1) ^ 2 + (w.2 - c.2) ^ 2 < a} :=
        isOpen_lt (by fun_prop) continuous_const
      refine ⟨hz0, (hopen.eventually_mem (hsmall z (mem_roundDisc_iff_discFun.2 hz0.le))).mono
        fun w hw => ?_⟩
      rw [hscale, hfixT w (show _ ≤ a from le_of_lt hw)]
  let cc : Bool → ℝ × ℝ := fun l => bif l then o else Sc c'
  let rr : Bool → ℝ := fun l => bif l then ρ else k * r'
  have hcc : ∀ l, CrossesRim L₂ (cc l) (rr l) := fun l => by cases l <;> simp [cc, rr, hLo, hLi]
  have hfr : Disjoint (frontier (roundDisc o ρ)) (frontier W) := disjoint_left.2 fun z hz hz' =>
    hz.2 (hin ((isCompact_roundDisc _ _).isClosed.frontier_subset hz'))
  obtain ⟨E, h, -, hEA, hdraw, hl⟩ := exists_draws_fitsRims hP₂ (c := cc) (r := rr)
    (fun l => (hcc l).radius_pos) (fun l l' hne => by
      cases l <;> cases l'
      exacts [absurd rfl hne, hfr.symm, hfr, absurd rfl hne])
    (fun l => (hcc l).transverse) fun l => (hcc l).injective
  obtain ⟨hid, himg, -, hseg, hhull⟩ := hl true
  obtain ⟨hid', himg', -, hseg', -⟩ := hl false
  change EqOn h id (frontier (roundDisc o ρ)) at hid
  change EqOn h id (frontier W) at hid'
  change h '' roundDisc o ρ = roundDisc o ρ at himg
  change h '' W = W at himg'
  obtain ⟨ci, ui, hrun⟩ := exists_runsAlong_inDisc hdraw hLo himg hseg
  -- the correction along the rim, away from the small disc
  set U := roundDisc o ρ with hU
  obtain ⟨ε, hε, hbound⟩ := exists_rimBound (κ := {f // InDisc E U f}) hρ (fun f => E.tail f.1)
    (fun f => E.head f.1) (fun f => E.tail_ne_head f.1) fun f t ht h0 =>
      ((mem_interior_iff_discFun hρ.ne').1 ((strictConvex_roundDisc o ρ).openSegment_subset f.2.1
        f.2.2 (E.tail_ne_head f.1) (lineMap_mem_openSegment ℝ _ _ ht))).ne h0
  have hrimpt : ∀ (f : {f // InDisc E U f}), ∀ w ∈ ({E.tail f.1, E.head f.1} : Set (ℝ × ℝ)),
      discFun o ρ w = 0 → ∃ x : X, w = circlePlanePoint o ρ (ψ (θ x)) := by
    intro f w hw h0
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (0 : ℝ) 1, w = lineMap (E.tail f.1) (E.head f.1) s := by
      rcases hw with rfl | rfl
      exacts [⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩]
    have e1 := (hrun.1 f.1 f.2).2.2 s hs
    rw [hid ((mem_frontier_iff_discFun hρ.ne').2 h0), id, (hrel _ _).1] at e1
    have hz : discFun c r (planeProj (L (ci f.1) (ui f.1 s))) = 0 := by
      have := hMouter (planeProj (L (ci f.1) (ui f.1 s)))
      rw [e1, h0] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero 2 hk0.ne')
    obtain ⟨x, hx⟩ : ∃ x : X, x.1 = planeProj (L (ci f.1) (ui f.1 s)) :=
      ⟨⟨_, _, _, rfl, hz⟩, rfl⟩
    exact ⟨x, by rw [← e1, ← hτ x, ← hx, ← hrim, hθ x]⟩
  obtain ⟨K, hKrim, hKS, hKκ, hKU⟩ := exists_rimCorrection hρ (fun x : X => ψ (θ x))
    (η := τ ∘ φ) ((hT.continuous_angle hr).comp hφc) (hT.strictMono.comp hφm)
    (fun x => by simp [hφt, hT.turn]) (fun x => by simp [hφψ, hτ])
    (S := ⋃ f : {f // InDisc E U f}, segment ℝ (E.tail f.1) (E.head f.1)) hka hε fun z hz => by
      obtain ⟨f, hf⟩ := mem_iUnion.1 hz
      rcases hbound f z hf with h' | ⟨w, hw, h0, h'⟩
      · exact .inl h'
      · obtain ⟨x, rfl⟩ := hrimpt f w hw h0
        exact .inr ⟨x, h'⟩
  have hg : ∀ z, (K.trans (h.trans M.symm)) z = M.symm (h (K z)) := fun z => rfl
  refine ⟨E, K.trans (h.trans M.symm), Sc c', k * r', ci, ui, hEA, ?_, fun z hz => ?_,
    ⟨fun e he => ⟨(hrun.1 e he).1, (hrun.1 e he).2.1, fun s hs => ?_⟩,
      fun e e' he he' het => ?_, fun i t ht => ?_, fun x hxo hxu s hs s' hs' heq => ?_⟩,
    hseg, hhull, mul_pos hk0 hr', hin, ?_, fun p hp => ?_, hseg'⟩
  · rw [show ⇑(K.trans (h.trans M.symm)) = ⇑M.symm ∘ ⇑h ∘ ⇑K from rfl, image_comp, image_comp,
      hKU, himg]
    ext z
    rw [M.image_symm, mem_preimage, mem_roundDisc_iff_discFun, mem_roundDisc_iff_discFun, hMouter]
    exact ⟨fun h => nonpos_of_mul_nonpos_right h (by positivity),
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k)⟩
  · obtain ⟨x, rfl⟩ := exists_angle hρ ((mem_frontier_iff_discFun hρ.ne').1 hz)
    rw [hg, hKrim, hid ((mem_frontier_iff_discFun hρ.ne').2
      (sub_eq_zero.2 (Canon.sqDist_circlePlanePoint _ _ _))), id, hHφ, Homeomorph.symm_apply_eq]
    rw [hrim]
    rfl
  · rw [hg, hKS _ (mem_iUnion.2 ⟨⟨e, he⟩,
      segment_eq_image_lineMap ℝ (E.tail e) (E.head e) ▸ mem_image_of_mem _ hs⟩),
      ← (hrun.1 e he).2.2 s hs, (hrel _ _).1, Homeomorph.symm_apply_apply]
  · have h' := hrun.2.1 e e' he he' het
    refine eq_of_planeProj_eq (M.injective ?_) ?_
    · rw [← (hrel _ _).1, ← (hrel _ _).1, h']
    · rw [← (hrel _ _).2, ← (hrel _ _).2, h']
  · have hmem : planeProj (L₂ i t) ∈ U := by
      rw [(hrel i t).1, mem_roundDisc_iff_discFun, hMouter]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) (mem_roundDisc_iff_discFun.1 ht)
    obtain ⟨e, he, s, hs, h'⟩ := hrun.2.2.1 i t hmem
    refine ⟨e, he, s, hs, eq_of_planeProj_eq (M.injective ?_) ?_⟩
    · rw [← (hrel _ _).1, ← (hrel _ _).1, h']
    · rw [← (hrel _ _).2, ← (hrel _ _).2, h']
  · rw [← (hrel _ _).2, ← (hrel _ _).2]
    exact hrun.2.2.2 x hxo hxu s hs s' hs' heq
  · rw [show ⇑(K.trans (h.trans M.symm)) = ⇑M.symm ∘ ⇑h ∘ ⇑K from rfl, image_comp, image_comp,
      EqOn.image_eq_self (fun z hz => hKκ z (hin' z hz)), himg']
    ext z
    rw [M.image_symm, mem_preimage, mem_roundDisc_iff_discFun, mem_roundDisc_iff_discFun, hiff]
  · have hpW : p ∈ W := (isCompact_roundDisc _ _).isClosed.frontier_subset hp
    rw [hg, hKκ p (hin' p hpW), hid' hp, id, Homeomorph.symm_apply_eq]
    set z := c' + (r' / (k * r')) • (p - Sc c') with hz
    have hz' : z = c' + k⁻¹ • (p - Sc c') := by
      rw [hz, div_mul_cancel_right₀ hr'.ne']
    have hSz : Sc z = p := by
      rw [hSc z, hz', smul_sub, smul_add, smul_inv_smul₀ hk0.ne', hSc c', smul_sub]
      abel
    have hd : k ^ 2 * discFun c' r' z = 0 := by
      have h0 := (mem_frontier_iff_discFun (mul_pos hk0 hr').ne').1 hp
      rw [← hSz] at h0
      rw [← h0]
      simp only [hSc, discFun, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
      ring
    show p = Sc (T z)
    rw [hinner z (.inr ((mul_eq_zero.1 hd).resolve_left (pow_ne_zero 2 hk0.ne')).le), hSz]

end FloerLinks.EventValues

end
