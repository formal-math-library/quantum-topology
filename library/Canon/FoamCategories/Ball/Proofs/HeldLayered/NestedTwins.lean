/-
Twin drawings over a disc that are twins over a larger concentric disc too.
-/
import Canon.FoamCategories.Ball.Proofs.ApartTwinDrawings
import Canon.FoamCategories.Ball.Proofs.GluedDrawings
import Canon.FoamCategories.Ball.Proofs.NestedDrawings
import Canon.FoamCategories.Ball.Proofs.Spliced.Drawing
import Canon.FoamCategories.Ball.Proofs.WindowHeld
import Canon.Lemmas.FloerLinks.Adapted.Proofs.FittedOutside
import Canon.Lemmas.FloerLinks.Adapted.Proofs.RunsAlongMap

/-!
# Nested twins

Twins over a disc of two links that agree outside it and cross a larger concentric rim are redrawn
outside the disc: one outer drawing, fitted to the common chart on the rim, has every segment and
crossing on one side of the larger rim, and with the two insides it gives twins over both discs.

## Main results

* `FloerLinks.Adapted.exists_fittedNested`: an outer drawing sided by a larger concentric rim.
* `FloerLinks.LocalMaps.exists_nestedTwins`: **twins over two concentric discs.**
-/

noncomputable section

open Set Filter Topology GlFoam FoamCat
open AffineMap (lineMap)
open Canon (circlePlanePoint)
open FloerLinks.MorseFlat
open scoped Manifold ContDiff

namespace FloerLinks.Adapted

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {o c : ℝ × ℝ} {ρ r r' : ℝ}

/-- **Fitted outer drawings with a second rim.**  The part of a link outside a round disc is drawn
outside a given round disc with a chart that agrees on the rim with a given one, every segment and
crossing on one side of a larger concentric rim that the link crosses. -/
theorem exists_fittedNested {P : Diagram.PlaneDiagram n} (hP : P.IsProjectionOf L) (hρ : 0 < ρ)
    (hL : CrossesRim L c r) {H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hH : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = H x)
    (hHU : H '' roundDisc o ρ = roundDisc c r) (hL' : CrossesRim L c r') (hlt : r < r') :
    ∃ (D : DrawnDiagram) (H₁ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (ρ' : ℝ)
      (co : Fin D.numEdges → Fin n) (uo : Fin D.numEdges → ℝ → ℝ),
      D.IsUncoloured ∧ CrossingsApart D ∧ (∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = H₁ x) ∧
      H₁ '' roundDisc o ρ = roundDisc c r ∧ EqOn H₁ H (frontier (roundDisc o ρ)) ∧
      RunsAlong D (fun e => ¬InDisc D (roundDisc o ρ) e) L H₁ (interior (roundDisc c r))ᶜ co uo ∧
      (∀ e, InDisc D (roundDisc o ρ) e ∨
        segment ℝ (D.tail e) (D.head e) ∩ interior (roundDisc o ρ) = ∅) ∧
      (∀ x, convexHull ℝ (corners D x) ⊆ interior (roundDisc o ρ) ∨
        Disjoint (convexHull ℝ (corners D x)) (roundDisc o ρ)) ∧
      ρ < ρ' ∧ H₁ '' roundDisc o ρ' = roundDisc c r' ∧
      (∀ e, InDisc D (roundDisc o ρ') e ∨
        segment ℝ (D.tail e) (D.head e) ∩ interior (roundDisc o ρ') = ∅) ∧
      ∀ x, convexHull ℝ (corners D x) ⊆ interior (roundDisc o ρ') ∨
        Disjoint (convexHull ℝ (corners D x)) (roundDisc o ρ') := by
  classical
  have hr := hL.radius_pos
  have hr' := hL'.radius_pos
  have hsq : r ^ 2 < r' ^ 2 := pow_lt_pow_left₀ hlt hr.le two_ne_zero
  obtain ⟨b, hb, hb'⟩ := exists_between hsq
  -- the twist that puts the rim points in place
  obtain ⟨φ, hφc, hφm, hφt, hHφ⟩ := exists_rimLift hH hρ hr hHU
  obtain ⟨ψ, hψm, hψt, hφψ⟩ := exists_angleInverse hφc hφm hφt
  let X := {x | ∃ i t, planeProj (L i t) = x ∧ discFun c r x = 0}
  have : Finite X := hL.finite_rimPoints.to_subtype
  choose θ hθ using fun x : X =>
    exists_angle hr (show discFun c r x.1 = 0 by obtain ⟨-, -, -, h⟩ := x.2; exact h)
  obtain ⟨T, τ, hT, hτ⟩ := exists_twist (c := c) hr
    (sub_lt_self (r ^ 2) (half_pos (pow_pos hr 2))) hb θ hψm hψt
  -- scaling onto the given disc
  set k : ℝ := ρ / r with hk
  have hk0 : 0 < k := div_pos hρ hr
  let Sc : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := ((Homeomorph.addRight (-c)).trans
    (Homeomorph.smulOfNeZero k hk0.ne')).trans (Homeomorph.addLeft o)
  have hSc : ∀ z, Sc z = o + k • (z - c) := fun z => by simp [Sc, sub_eq_add_neg]
  let M : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := T.trans Sc
  have hMR : ∀ R z, discFun o (k * R) (M z) = k ^ 2 * discFun c R z := fun R z => by
    have hsqT := hT.sqDist_eq z
    simp only [M, Homeomorph.trans_apply, hSc, discFun, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
    linear_combination k ^ 2 * hsqT
  have hkr : k * r = ρ := by rw [hk, div_mul_cancel₀ _ hr.ne']
  set ρ' := k * r' with hρ'def
  have hρ' : 0 < ρ' := mul_pos hk0 hr'
  have hρlt : ρ < ρ' := hkr ▸ mul_lt_mul_of_pos_left hlt hk0
  have hrim : ∀ t, M (circlePlanePoint c r t) = circlePlanePoint o ρ (τ t) := fun t => by
    rw [show M (circlePlanePoint c r t) = Sc (T (circlePlanePoint c r t)) from rfl, hT.rim, hSc,
      ← hkr]
    ext <;> simp [circlePlanePoint] <;> ring
  have hMouter : ∀ z, discFun o ρ (M z) = k ^ 2 * discFun c r z := fun z => hkr ▸ hMR r z
  have hfixT : ∀ z, b ≤ (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 → T z = z := fun z hz =>
    hT.apply_of_notMem z fun h => h.2.not_ge hz
  have hMfun : ⇑M = (fun w => o + k • (w - c)) ∘ ⇑T := funext fun w => by simp [M, hSc]
  obtain ⟨L₂, P₂, hP₂, hrel⟩ := exists_shiftedLink hP (T := M)
    (by rw [hMfun]; exact ContDiff.comp (by fun_prop) hT.contDiff) fun z => by
    have h1 : HasFDerivAt (fun w => o + k • (w - c))
        (k • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (T z) :=
      (((hasFDerivAt_id (T z)).sub_const c).const_smul k).const_add o
    rw [hMfun, (h1.comp z (hT.contDiff.differentiable (by simp) z).hasFDerivAt).fderiv]
    exact fun v w h => hT.regular z (smul_right_injective (ℝ × ℝ) hk0.ne' (by simpa using h))
  have hshift : ∀ R, 0 < R → CrossesRim L c R → CrossesRim L₂ o (k * R) := fun R hR hc =>
    hc.shifted (mul_pos hk0 hR) hrel (pow_ne_zero 2 hk0.ne') fun z hz =>
      ⟨(mul_eq_zero.1 ((hMR R z).symm.trans hz)).resolve_left (pow_ne_zero 2 hk0.ne'),
        Eventually.of_forall (hMR R)⟩
  have hLo : CrossesRim L₂ o ρ := hkr ▸ hshift r hr hL
  have hLi : CrossesRim L₂ o ρ' := hshift r' hr' hL'
  -- the drawing of the moved link
  let rr : Bool → ℝ := fun l => bif l then ρ else ρ'
  have hcc : ∀ l, CrossesRim L₂ o (rr l) := fun l => by cases l <;> simp [rr, hLo, hLi]
  have hfr : Disjoint (frontier (roundDisc o ρ)) (frontier (roundDisc o ρ')) :=
    disjoint_left.2 fun z hz hz' => by
      rw [mem_frontier_iff_discFun hρ.ne'] at hz
      rw [mem_frontier_iff_discFun hρ'.ne'] at hz'
      simp only [discFun] at hz hz'
      linarith [pow_lt_pow_left₀ hρlt hρ.le two_ne_zero]
  obtain ⟨D, h, hD, hDA, hdraw, hl⟩ := exists_draws_fitsRims hP₂ (c := fun _ => o) (r := rr)
    (fun l => (hcc l).radius_pos) (fun l l' hne => by
      cases l <;> cases l'
      exacts [absurd rfl hne, hfr.symm, hfr, absurd rfl hne])
    (fun l => (hcc l).transverse) fun l => (hcc l).injective
  obtain ⟨hid, himg, -, hseg, hhull⟩ := hl true
  obtain ⟨-, himg', -, hseg', hhull'⟩ := hl false
  set U := roundDisc o ρ with hU
  set W := roundDisc o ρ' with hW
  change EqOn h id (frontier U) at hid
  change h '' U = U at himg
  change h '' W = W at himg'
  obtain ⟨co, uo, hrun⟩ := exists_runsAlong_not_inDisc hdraw hLo himg
  -- the chart over the given link
  have hMimg : ∀ R, M.symm '' roundDisc o (k * R) = roundDisc c R := fun R => by
    ext z
    rw [M.image_symm, mem_preimage, mem_roundDisc_iff_discFun, mem_roundDisc_iff_discFun, hMR,
      mul_nonpos_iff_pos_imp_nonpos]
    exact ⟨fun h => h.1 (by positivity), fun h => ⟨fun _ => h, fun _ => by positivity⟩⟩
  set hh := h.trans M.symm with hhdef
  have hhU : hh '' U = roundDisc c r := by
    rw [show ⇑hh = ⇑M.symm ∘ ⇑h from rfl, image_comp, himg, hU, ← hkr, hMimg]
  have hhiso : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = hh x := by
    refine exists_planeIsotopy_trans hdraw.1 (g := M.symm) ?_
    obtain ⟨χ, hχ⟩ := exists_planeIsotopy_scale (inv_pos.2 hk0) (c - k⁻¹ • o)
    obtain ⟨χ', hχ'⟩ : ∃ χ' : PlaneIsotopy, ∀ x, χ'.toFun 1 x = T.symm x := by
      refine exists_planeIsotopy_of_fixed T.symm (r := |c.1| + |c.2| + 2 * (b + 1)) fun p hp =>
        T.symm_apply_eq.2 (hfixT p (not_lt.1 fun hlt => hp ?_)).symm
      have hb0 : 0 ≤ b + 1 := by nlinarith [sq_nonneg r]
      have h₁ : |p.1 - c.1| ≤ b + 1 := abs_le_of_sq_le_sq
        (by nlinarith [sq_nonneg (p.2 - c.2), sq_nonneg r]) hb0
      have h₂ : |p.2 - c.2| ≤ b + 1 := abs_le_of_sq_le_sq
        (by nlinarith [sq_nonneg (p.1 - c.1), sq_nonneg r]) hb0
      have h₃ := abs_sub_abs_le_abs_sub p.1 c.1
      have h₄ := abs_sub_abs_le_abs_sub p.2 c.2
      have h₅ : (|p.1| + |p.2|) ^ 2 ≤ (|c.1| + |c.2| + 2 * (b + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      show (p.1 - 0) ^ 2 + (p.2 - 0) ^ 2 ≤ _
      nlinarith [sq_abs p.1, sq_abs p.2, mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2)]
    obtain ⟨χ'', hχ''⟩ := exists_planeIsotopy_trans
      (h := (Homeomorph.smulOfNeZero k⁻¹ (inv_ne_zero hk0.ne')).trans
        (Homeomorph.addRight (c - k⁻¹ • o))) ⟨χ, hχ⟩ ⟨χ', hχ'⟩
    refine ⟨χ'', fun x => (hχ'' x).trans ?_⟩
    refine congrArg T.symm (Eq.symm ?_)
    refine Sc.symm_apply_eq.2 ?_
    rw [hSc]
    simp [smul_smul, hk0.ne', smul_add, smul_sub]
    abel
  -- the correction along the rim
  obtain ⟨ε, hε, hbound⟩ := exists_rimBound (κ := {f // ¬InDisc D U f}) hρ (fun f => D.tail f.1)
    (fun f => D.head f.1) (fun f => D.tail_ne_head f.1) fun f t ht h0 => by
      rcases hrun.end_of_rim hLo (σ := 1) (fun e he s hs => by
          rw [one_mul]
          exact (discFun_map hρ.ne' himg _).2 fun hx => eq_empty_iff_forall_notMem.1
            ((hseg e).resolve_left he) _
            ⟨segment_eq_image_lineMap ℝ (D.tail e) (D.head e) ▸ mem_image_of_mem _ hs, hx⟩)
        one_ne_zero f.2 (Ioo_subset_Icc_self ht) (by
          rw [hid ((mem_frontier_iff_discFun hρ.ne').2 h0)]
          exact h0) with ⟨h1, -⟩ | ⟨h1, -⟩
      exacts [ht.2.ne h1, ht.1.ne' h1]
  have hrimpt : ∀ (f : {f // ¬InDisc D U f}), ∀ w ∈ ({D.tail f.1, D.head f.1} : Set (ℝ × ℝ)),
      discFun o ρ w = 0 → ∃ x : X, w = circlePlanePoint o ρ (ψ (θ x)) := by
    intro f w hw h0
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (0 : ℝ) 1, w = lineMap (D.tail f.1) (D.head f.1) s := by
      rcases hw with rfl | rfl
      exacts [⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩]
    have e1 := (hrun.1 f.1 f.2).2.2 s hs
    rw [hid ((mem_frontier_iff_discFun hρ.ne').2 h0), id, (hrel _ _).1] at e1
    have hz : discFun c r (planeProj (L (co f.1) (uo f.1 s))) = 0 := by
      have := hMouter (planeProj (L (co f.1) (uo f.1 s)))
      rw [e1, h0] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero 2 hk0.ne')
    obtain ⟨x, hx⟩ : ∃ x : X, x.1 = planeProj (L (co f.1) (uo f.1 s)) :=
      ⟨⟨_, _, _, rfl, hz⟩, rfl⟩
    exact ⟨x, by rw [← e1, ← hτ x, ← hx, ← hrim, hθ x]⟩
  obtain ⟨K, hKiso, hKH, hKS, hKU⟩ := exists_chartCorrection hhiso hH hρ hr hhU hHU
    (fun x : X => ψ (θ x)) (fun x => by
      rw [hHφ, hφψ, hhdef, Homeomorph.trans_apply,
        hid ((mem_frontier_iff_discFun hρ.ne').2
          (sub_eq_zero.2 (Canon.sqDist_circlePlanePoint _ _ _))),
        id, Homeomorph.symm_apply_eq, hrim, hτ])
    (S := (⋃ f : {f // ¬InDisc D U f}, segment ℝ (D.tail f.1) (D.head f.1)) ∪ (interior W)ᶜ)
    (lt_min hε (sub_pos.2 hρlt)) fun z hz => by
      rcases hz with hz | hz
      · obtain ⟨f, hf⟩ := mem_iUnion.1 hz
        rcases hbound f z hf with h' | ⟨w, hw, h0, h'⟩
        · exact .inl ((min_le_left _ _).trans h')
        · obtain ⟨x, rfl⟩ := hrimpt f w hw h0
          exact .inr ⟨x, (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans h'⟩
      · refine .inl ((min_le_right _ _).trans ?_)
        rw [mem_compl_iff, hW, mem_interior_iff_discFun hρ'.ne', not_lt] at hz
        have hz' : ρ' ≤ √((z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2) :=
          Real.le_sqrt_of_sq_le (sub_nonneg.1 hz)
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
  have hKW : K '' W = W := by
    have hout : ∀ z, z ∉ W → K z = z := fun z hz =>
      hKS z (.inr fun h => hz (interior_subset h))
    ext z
    rw [K.image_eq_preimage_symm, mem_preimage]
    constructor <;> intro hz <;> by_contra hn
    · exact hn (by rwa [K.symm_apply_eq.2 (hout z hn).symm] at hz)
    · have := hout _ hn
      rw [K.apply_symm_apply] at this
      exact hn (this ▸ hz)
  refine ⟨D, K.trans hh, ρ', co, uo, hD, hDA, exists_planeIsotopy_trans hKiso hhiso,
    ?_, hKH, ⟨fun e he => ⟨(hrun.1 e he).1, (hrun.1 e he).2.1, fun s hs => ?_⟩,
      fun e e' he he' het => ?_, fun i t ht => ?_, fun x hxo hxu s hs s' hs' heq => ?_⟩,
    hseg, hhull, hρlt, ?_, hseg', hhull'⟩
  · rw [show ⇑(K.trans hh) = ⇑hh ∘ ⇑K from rfl, image_comp, hKU, hhU]
  · show _ = M.symm (h (K _))
    rw [hKS _ (.inl (mem_iUnion.2 ⟨⟨e, he⟩,
      segment_eq_image_lineMap ℝ (D.tail e) (D.head e) ▸ mem_image_of_mem _ hs⟩)),
      ← (hrun.1 e he).2.2 s hs, (hrel _ _).1, Homeomorph.symm_apply_apply]
  · have h' := hrun.2.1 e e' he he' het
    refine eq_of_planeProj_eq (M.injective ?_) ?_
    · rw [← (hrel _ _).1, ← (hrel _ _).1, h']
    · rw [← (hrel _ _).2, ← (hrel _ _).2, h']
  · have hmem : planeProj (L₂ i t) ∈ (interior U)ᶜ := fun hin => ht (by
      rw [(hrel i t).1, hU, mem_interior_iff_discFun hρ.ne', hMouter] at hin
      exact (mem_interior_iff_discFun hr.ne').2 (neg_of_mul_neg_right hin (sq_nonneg k)))
    obtain ⟨e, he, s, hs, h'⟩ := hrun.2.2.1 i t hmem
    refine ⟨e, he, s, hs, eq_of_planeProj_eq (M.injective ?_) ?_⟩
    · rw [← (hrel _ _).1, ← (hrel _ _).1, h']
    · rw [← (hrel _ _).2, ← (hrel _ _).2, h']
  · rw [← (hrel _ _).2, ← (hrel _ _).2]
    exact hrun.2.2.2 x hxo hxu s hs s' hs' heq
  · rw [show ⇑(K.trans hh) = ⇑hh ∘ ⇑K from rfl, image_comp, hKW, show ⇑hh = ⇑M.symm ∘ ⇑h from rfl,
      image_comp, himg', hW, hρ'def, hMimg]

end FloerLinks.Adapted

namespace FloerLinks.LocalMaps

open FloerLinks.Adapted

set_option maxSynthPendingDepth 3

/-- **Nested twins.**  Twins over a disc of two links that agree outside it, the second crossing a
larger concentric rim, have the same insides in twins over both discs, the crossings outside the
larger disc numbered first. -/
theorem exists_nestedTwins {L L' : Canon.Link} (hL : L.IsGeneric) (hL' : L'.IsGeneric)
    {c : ℝ × ℝ} {r r₁ : ℝ} (hag : L.AgreesOn L' (Canon.openRoundDisc c r)ᶜ)
    (hcr : CrossesRim (Knot.Link.ofPeriodOne L' (Equiv.refl _)) c r) (hlt : r < r₁)
    (hcr₁ : CrossesRim (Knot.Link.ofPeriodOne L' (Equiv.refl _)) c r₁)
    {E : Drawn L} {B : Drawn L'} {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ} (htw : IsTwin c r E B o ρ m) :
    ∃ (E₁ : Drawn L) (B₁ : Drawn L') (o₁ : ℝ × ℝ) (ρ₁ : ℝ) (m₁ n₁ : ℕ),
      IsTwin c r E₁ B₁ o ρ m₁ ∧
      SameInside E.diagram E₁.diagram (Canon.roundDisc o ρ) m m₁ ∧
      SameInside B.diagram B₁.diagram (Canon.roundDisc o ρ) m m₁ ∧
      EqOn E.chart E₁.chart (Canon.roundDisc o ρ) ∧ EqOn B.chart B₁.chart (Canon.roundDisc o ρ) ∧
      IsTwin c r₁ E₁ B₁ o₁ ρ₁ n₁ ∧
      Canon.roundDisc o ρ ⊆ Canon.roundDisc o₁ ρ₁ ∧ n₁ ≤ m₁ := by
  have hρ := htw.radius_pos
  have hr := hcr.radius_pos
  have hsq : r ^ 2 < r₁ ^ 2 := pow_lt_pow_left₀ hlt hr.le two_ne_zero
  have hcrL := crossesRim_of_agreesOn hag hcr
  have hcrL₁ := crossesRim_of_agreesOn
    (hag.mono (compl_subset_compl.2 fun x hx => lt_trans hx hsq)) hcr₁
  have hag' := hag.symm
  obtain ⟨-, -, -, -, -, hfitE, hfitB, -, -⟩ := id htw.agree
  -- the new outside
  obtain ⟨P, hP⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne
    (L := Knot.Link.ofPeriodOne L' (Equiv.refl _))
    (by rw [Knot.Link.toPeriodOne_ofPeriodOne]; exact hL')
  obtain ⟨D₀, H₁, ρ₁, co, uo, hD₀, hD₀A, hH₁, hH₁U, hH₁eq, hrun₀, hseg₀, hhull₀, hρρ₁,
    hH₁U₁, hseg₁, hhull₁⟩ :=
    exists_fittedNested hP hρ hcr B.draws.1 htw.chart_disc' hcr₁ hlt
  have hρ₁ : 0 < ρ₁ := hρ.trans hρρ₁
  have hsub : FoamCat.roundDisc o ρ ⊆ FoamCat.roundDisc o ρ₁ := fun z hz =>
    le_trans (show _ ≤ ρ ^ 2 from hz) (pow_le_pow_left₀ hρ.le hρρ₁.le 2)
  obtain ⟨σ, m₁, n₁, hn, hfit, hfit₁⟩ :=
    exists_renumber_fitsNested D₀ hsub hseg₀ hhull₀ hseg₁ hhull₁
  set D := renumber D₀ σ with hDdef
  have hDA : CrossingsApart D := MoveStep.crossingsApart_renumber hD₀A σ
  have hrun := runsAlong_renumber hrun₀ σ
  rw [interior_roundDisc_eq hr.ne'] at hrun
  have hoff : ∀ y : Fin D.numCrossings, (y : ℕ) < m₁ →
      Disjoint (corners D y) (FoamCat.roundDisc o ρ) := fun y hy => by
    rcases hhull₀ (σ.symm y) with hin | hd
    · exact absurd (hfit.2.2.1 y hy) fun he => eq_empty_iff_forall_notMem.1 he _
        ⟨subset_convexHull ℝ _ (mem_insert _ _), hin (subset_convexHull ℝ _ (mem_insert _ _))⟩
    · exact hd.mono_left (subset_convexHull ℝ _)
  have hDout : ∀ e, ¬InDisc D (FoamCat.roundDisc o ρ) e → ∀ v ∈ Icc (0 : ℝ) 1,
      H₁ (lineMap (D.tail e) (D.head e) v) ∉ Canon.openRoundDisc c r :=
    fun e he v hv => chart_notMem hr.ne' hH₁U hfit he hv
  have hfront : EqOn E.chart B.chart (frontier (FoamCat.roundDisc o ρ)) := fun z hz =>
    htw.eqOn fun h => hz.2 (by rw [interior_roundDisc_eq hρ.ne']; exact h)
  -- the second link
  obtain ⟨cB, uB, hinnB⟩ := exists_runsAlong_inDisc B.draws hcr htw.chart_disc' hfitB.2.1
  obtain ⟨B₁, hagB, hsameB, hrimB, houtB, hinB, himgB⟩ := exists_drawn_glued hL' hρ hcr
    (show D.IsUncoloured from hD₀) hDA hfit B.apart hfitB (.inr hoff) hH₁ hH₁U htw.chart_disc'
    hH₁eq.symm (fun e _ => ⟨co e⟩) (fun f _ => ⟨cB f⟩) (fun _ => ⟨co, uo, hrun⟩)
    fun _ => ⟨cB, uB, hinnB⟩
  -- the first link
  obtain ⟨cE, uE, hinnE⟩ := exists_runsAlong_inDisc E.draws hcrL htw.chart_disc hfitE.2.1
  obtain ⟨E₁, hagE, hsameE, hrimE, houtE, hinE, himgE⟩ := exists_drawn_glued hL hρ hcrL
    (show D.IsUncoloured from hD₀) hDA hfit E.apart hfitE (.inr hoff) hH₁ hH₁U htw.chart_disc
    (hfront.trans hH₁eq.symm)
    (fun e he => by
      have h0 := (hrun.1 e he).2.2 0 (left_mem_Icc.2 zero_le_one)
      obtain ⟨i, -⟩ := mem_iUnion.1 ((hag'.mem_iff _ (by
        show planeProj _ ∈ _
        rw [h0]
        exact hDout e he 0 (left_mem_Icc.2 zero_le_one))).2
          (exists_curve_eq L' (co e) (uo e 0)).2)
      exact ⟨i⟩)
    (fun f _ => ⟨cE f⟩) (fun hne => hrun.exists_agreesOn hDout hag')
    fun _ => ⟨cE, uE, hinnE⟩
  -- the larger disc
  have hout : ∀ {L : Canon.Link} (A : Drawn L),
      AgreeOutside D A.diagram (FoamCat.roundDisc o ρ) m₁ →
      AgreeOutside D A.diagram (FoamCat.roundDisc o ρ₁) n₁ := fun A h =>
    agreeOutside_of_subset h (strictConvex_roundDisc o ρ₁) (isCompact_roundDisc o ρ₁) hfit₁ hsub hn
  have himg₁ : ∀ {f : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}, EqOn f H₁ (interior (FoamCat.roundDisc o ρ))ᶜ →
      f '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r →
      f '' FoamCat.roundDisc o ρ₁ = FoamCat.roundDisc c r₁ := fun {f} hf himg => by
    have hd : EqOn f H₁ (FoamCat.roundDisc o ρ₁ \ FoamCat.roundDisc o ρ) := fun z hz =>
      hf fun h => hz.2 (interior_subset h)
    rw [← union_sdiff_cancel hsub, image_union, himg, hd.image_eq, ← hH₁U, ← image_union,
      union_sdiff_cancel hsub, hH₁U₁]
  have hcompl : (Canon.openRoundDisc o ρ₁)ᶜ ⊆ (interior (FoamCat.roundDisc o ρ))ᶜ :=
    compl_subset_compl.2 fun z hz => by
      rw [interior_roundDisc_eq hρ.ne'] at hz
      exact lt_trans hz (pow_lt_pow_left₀ hρρ₁ hρ.le two_ne_zero)
  have himgB₁ := himg₁ houtB himgB
  have himgE₁ := himg₁ houtE himgE
  refine ⟨E₁, B₁, o, ρ₁, m₁, n₁, ⟨hρ, hagE.symm.trans hagB, hrimE, hrimB, himgE, himgB, ?_⟩,
    hsameE, hsameB, hinE.symm, hinB.symm, ⟨hρ₁, (hout E₁ hagE).symm.trans (hout B₁ hagB),
      touchesRimAtEnds_of_draws E₁.draws hcrL₁ himgE₁,
      touchesRimAtEnds_of_draws B₁.draws hcr₁ himgB₁, himgE₁, himgB₁,
      (houtE.trans houtB.symm).mono hcompl⟩, hsub, hn⟩
  rw [← interior_roundDisc_eq hρ.ne']
  exact houtE.trans houtB.symm

end FloerLinks.LocalMaps

end
