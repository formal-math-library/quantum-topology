/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.StripTangle.StableRows

/-!
# Moving pictures of tangles in the strip

A picture in the strip is the projection of a tangle.  It moves by isotopies of the strip and the
second and third Reidemeister moves when the tangle moves in such a way that its projection stays
immersed; the first move would pass a cusp.  The diagrams in rows that are read off the two ends of
such a motion give one tangle in the strip: Turaev's moves without the first one are enough.

## Main results

* `TangleB.exists_generic_immersed_family`: such a motion can be put in general position.
* `TangleB.regularEq_of_isProjImmersed`: its ends read diagrams that differ by regular moves.
-/

open Autonomous.WordCat (Slab Gen IsPath)
open Diagram Diagram.Sliced
open Filter MeasureTheory Reidemeister.Smooth Set
open TangleB.RibbonCat (sig)
open scoped ContDiff Topology

namespace TangleB

variable {a c : ℕ} {F G : ℝ → TangleB a c} {η ζ : ℝ} {W W' : List (Slab sig)}

/-! ### General position -/

/-- The velocities of an immersed family make an angle with the direction of the projection that is
bounded from below. -/
theorem exists_mul_norm_deriv_lt (hF : IsSmoothFamily F) (h₀ : ∀ u ≤ 0, F u = F 0)
    (h₁ : ∀ u, 1 ≤ u → F u = F 1) (hi : ∀ u, (F u).IsProjImmersed) :
    ∃ ε > 0, ∀ u k, ∀ t ∈ familyDomain k,
      ε * ‖deriv (familyCurve F k u) t‖ < ‖deriv (projCurve F k u) t‖ := by
  have key : ∀ k : Fin a ⊕ Fin c, ∃ ε > 0, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ε ≤ ‖deriv (projCurve F k z.1) z.2‖ / (1 + ‖deriv (familyCurve F k z.1) z.2‖) := by
    intro k
    refine (isCompact_Icc.prod isCompact_Icc).exists_forall_le' (Continuous.continuousOn ?_)
      fun z hz => ?_
    · exact (contDiff_deriv_moving (hF.contDiff_projCurve k)).continuous.norm.div
        (continuous_const.add (contDiff_deriv_moving (hF.contDiff_familyCurve k)).continuous.norm)
        fun z => by positivity
    · exact div_pos (norm_pos_iff.2 ((isProjImmersed_iff_forall_deriv_projCurve F z.1).1 (hi z.1) k
        z.2 (mem_familyDomain_of_mem_Icc k hz.2))) (by positivity)
  choose ε hε hle using key
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_forall_le_of_finite ε hε
  refine ⟨δ, hδ, fun u k t ht => ?_⟩
  obtain ⟨u', hu', hFu⟩ := exists_mem_Icc_eq h₀ h₁ u
  obtain ⟨n, hn⟩ := exists_sub_int_mul_mem_Icc ht
  have hcurve : familyCurve F k u = fun s => familyCurve F k u' (s - n * familyPeriod k) := by
    funext s
    rw [(periodic_familyCurve F k u').sub_int_mul_eq n]
    cases k <;> simp only [familyCurve, hFu]
  have hd : deriv (familyCurve F k u) t =
      deriv (familyCurve F k u') (t - n * familyPeriod k) := by
    rw [hcurve, deriv_comp_sub_const]
  have h := (hδε k).trans (hle k (u', t - n * familyPeriod k) ⟨hu', hn⟩)
  rw [deriv_projCurve] at h ⊢
  rw [hd]
  rw [le_div_iff₀ (by positivity)] at h
  linarith

/-- A perturbation of an immersed family is immersed if the derivative of the field is small. -/
theorem IsPertFamily.isProjImmersed {S D : ℕ} {cut : ℝ × ℝ × ℝ → ℝ}
    {p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)} (h : IsPertFamily S D cut p F G)
    (hF : IsSmoothFamily F) (hcut : ContDiff ℝ ∞ cut) {ε : ℝ}
    (hε : ∀ u k, ∀ t ∈ familyDomain k,
      ε * ‖deriv (familyCurve F k u) t‖ < ‖deriv (projCurve F k u) t‖)
    (hp : ∀ q ∈ closedBox (F 0).width (F 0).height, ‖fderiv ℝ (pertVec S D cut p) q‖ < ε) (u : ℝ) :
    (G u).IsProjImmersed := by
  refine (isProjImmersed_iff_forall_deriv_projCurve G u).2 fun k t ht h0 => ?_
  have hlt := hε u k t ht
  set v := deriv (familyCurve F k u) t
  set A := fderiv ℝ (pertVec S D cut p) (familyCurve F k u t)
  have hd : deriv (familyCurve G k u) t = v + damping u • A v := by
    have h₁ := ((contDiff_pertVec_right hcut p).differentiable (by simp)
      (familyCurve F k u t)).hasFDerivAt
    have h₂ := (differentiable_familyCurve F k u t).hasDerivAt
    rw [funext (h.curve_eq u k)]
    exact (h₂.add ((h₁.comp_hasDerivAt t h₂).const_smul (damping u))).deriv
  rw [deriv_projCurve] at hlt h0
  rw [hd] at h0
  have e : ‖proj v‖ = |damping u| * ‖proj (A v)‖ := by
    rw [← Real.norm_eq_abs, ← norm_smul, ← norm_neg, ← sub_eq_zero.1
      (show damping u • proj (A v) - -proj v = 0 from
        (sub_neg_eq_add _ _).trans ((add_comm _ _).trans h0))]
  have hA : ‖proj (A v)‖ ≤ ε * ‖v‖ :=
    (max_le_max le_rfl (le_max_right _ _)).trans
      (A.le_of_opNorm_le (hp _ (hF.familyCurve_mem_closedBox u ht)).le v)
  have := mul_le_of_le_one_left (norm_nonneg (proj (A v))) (abs_damping_le_one u)
  linarith

/-- **General position of immersed families.**  An immersed smooth family with fixed end points and
collars, constant before the time `0` and after the time `1`, can be replaced by an immersed family
with the same ends that has nondegenerate defects and generic heights at all times between. -/
theorem exists_generic_immersed_family (hF : IsSmoothFamily F) (hE : HasFixedEnds F)
    (hcol : IsCollared F η ζ) (h₀ : ∀ u ≤ 0, F u = F 0) (h₁ : ∀ u, 1 ≤ u → F u = F 1)
    (hi : ∀ u, (F u).IsProjImmersed) :
    ∃ G : ℝ → TangleB a c, IsSmoothFamily G ∧ HasFixedEnds G ∧ G 0 = F 0 ∧ G 1 = F 1 ∧
      (∃ η' ζ', IsCollared G η' ζ') ∧ (∀ u, (G u).IsProjImmersed) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, HasNondegenerateDefects G u ∧ HasGenericHeights G u := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ, 42 < S := ⟨43, by norm_num⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, 23 ≤ D := ⟨23, le_refl _⟩
  have hζ : 0 < ζ := hcol.2.2.1
  have hcol2 : IsCollared F η (2 * (ζ / 2)) := by
    rwa [mul_div_cancel₀ ζ (two_ne_zero' ℝ)]
  obtain ⟨m, hm, hmargin⟩ := exists_family_margin hF h₀ h₁
  obtain ⟨ε, hε, hspeed⟩ := exists_mul_norm_deriv_lt hF h₀ h₁ hi
  have hcut : ContDiff ℝ ∞ (boxCut m (ζ / 2) (F 0).width (F 0).height) := contDiff_boxCut _ _ _ _
  have hm4 : 0 < min m (ζ / 4) := lt_min hm (by linarith)
  have hm2 : min m (ζ / 4) ≤ ζ / 2 / 2 := (min_le_right _ _).trans (by linarith)
  -- almost every small perturbation has generic jets at the good families of points
  have hθ : ∀ k : Fin a ⊕ Fin c, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      damping q.1 * boxCut m (ζ / 2) (F 0).width (F 0).height (familyCurve F k q.1 q.2) :=
    fun k => (contDiff_damping.comp contDiff_fst).mul (hcut.comp (hF.contDiff_familyCurve k))
  have hFs : ∀ k : Fin a ⊕ Fin c, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      spaceEquiv (familyCurve F k q.1 q.2) :=
    fun k => spaceEquiv.contDiff.comp (hF.contDiff_familyCurve k)
  have hcs : ∀ k : Fin a ⊕ Fin c, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      planeEquiv (projCurve F k q.1 q.2) :=
    fun k => planeEquiv.contDiff.comp (hF.contDiff_projCurve k)
  have hae := ae_genericJetsOn (S := S) (D := D) hS hD
    (θ := fun u k t => damping u * boxCut m (ζ / 2) (F 0).width (F 0).height (familyCurve F k u t))
    (F := fun u k t => spaceEquiv (familyCurve F k u t))
    (c := fun u k t => planeEquiv (projCurve F k u t)) hθ hFs hcs Measure.addHaar
  have hae' := ae_heightJetsOn (S := S) (D := D) hS hD
    (θ := fun u k t => damping u * boxCut m (ζ / 2) (F 0).width (F 0).height (familyCurve F k u t))
    (F := fun u k t => spaceEquiv (familyCurve F k u t))
    (c := fun u k t => planeEquiv (projCurve F k u t)) hθ hFs hcs Measure.addHaar
  obtain ⟨p, ⟨hp, hp'⟩, hgen, hgen'⟩ := exists_and_of_eventually_of_ae Measure.addHaar _
    ((eventually_isSmallPert (S := S) (D := D) hcut (F 0).width (F 0).height hm4).and
      (eventually_pertVec_small hcut (isCompact_closedBox (F 0).width (F 0).height) hε))
    (hae.and hae')
  obtain ⟨G, hG⟩ := exists_isPertFamily hF hm.le (by positivity : (0 : ℝ) ≤ ζ / 2)
    (min_le_left _ _) ((min_le_right _ _).trans (by linarith)) hp
  have hGs : IsSmoothFamily G := hG.isSmoothFamily hcut hF
  rw [← hG.planeEquiv_projCurve] at hgen hgen'
  exact ⟨G, hGs, hG.hasFixedEnds (by positivity) hF hE, hG.zero_eq, hG.one_eq,
    hG.isCollared hF hcol2 h₀ h₁ hm2 hp, hG.isProjImmersed hF hcut hspeed fun q hq => (hp' q hq).2,
    fun u hu => ⟨hasNondegenerateDefects_of_genericJetsOn hGs hgen fun n κ τ hmem hne hs =>
        hG.goodPts hF hcol2 hm2 hp hmargin hu κ τ hmem hne hs,
      hasGenericHeights_of_heightJetsOn hGs hgen' fun n κ τ hmem hne hs =>
        hG.goodPts_of_node hF hcol2 hm2 hp hmargin hu κ τ hmem hne hs⟩⟩

/-- **Diagrams along an immersed family in general position** differ by regular moves. -/
theorem regularEq_of_generic_immersed_family (hG : IsSmoothFamily G) (hE : HasFixedEnds G)
    (hcol : IsCollared G η ζ) (hi : ∀ u, (G u).IsProjImmersed)
    (hgen : ∀ u ∈ Icc (0 : ℝ) 1, HasNondegenerateDefects G u ∧ HasGenericHeights G u)
    (hW : (G 0).IsMorseWord W) (hW' : (G 1).IsMorseWord W') :
    RegularEq (G 0).botWord.length (G 0).topWord.length (slabRows W) (slabRows W') := by
  set J : ℝ → Set (List (List Elementary)) := fun u => {V | ∃ W, (G u).IsMorseWord W ∧
    RegularEq (G 0).botWord.length (G 0).topWord.length (slabRows W) V} with hJ
  have key : J 0 = J 1 := by
    refine eq_of_forall_isMorseAt_eq hG hgen hW.isMorseAt hW'.isMorseAt fun e he => ?_
    have hends := IsCollared.deriv_arc_snd_snd_ne_zero hcol e
    obtain ⟨l, l', W₀, hl, hl', h⟩ := isRowStable_of_isProjImmersed hG (hgen e he).1 (hgen e he).2
      (hi e) (G e).height_pos le_rfl le_rfl ((G e).exists_isLevelWord_of_face hends (.inl rfl))
      ((G e).exists_isLevelWord_of_face hends (.inr rfl))
    obtain rfl := hl.eq_botWord.trans (HasFixedEnds.botWord_topWord_eq hG hE e).1
    obtain rfl := hl'.eq_topWord.trans (HasFixedEnds.botWord_topWord_eq hG hE e).2
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
    have hJW : ∀ u, |u - e| < ε → IsMorseAt G u → J u =
        {V | RegularEq (G 0).botWord.length (G 0).topWord.length (slabRows W₀) V} := by
      intro u hu hm
      obtain ⟨V, hV, hr⟩ := h (by rwa [Real.dist_eq]) hm
      rw [hG.height_eq e u] at hV
      ext X
      exact ⟨fun ⟨V', hV', h⟩ => hr.symm.trans (hV.unique hV' ▸ h), fun h => ⟨V, hV, hr.trans h⟩⟩
    exact ⟨ε, hε, fun u v _ _ hmu hmv hu hv => (hJW u hu hmu).trans (hJW v hv hmv).symm⟩
  have h : slabRows W' ∈ J 1 := ⟨W', hW', .refl ?_⟩
  · obtain ⟨V, hV, h⟩ := key ▸ h
    exact hV.unique hW ▸ h
  · rw [← (HasFixedEnds.botWord_topWord_eq hG hE 1).1,
      ← (HasFixedEnds.botWord_topWord_eq hG hE 1).2]
    exact isSliced_slabRows hW'.isPath

/-- A reparametrised family with collars has collars. -/
theorem IsCollared.comp (h : IsCollared F η ζ) (θ : ℝ → ℝ) : IsCollared (fun u => F (θ u)) η ζ :=
  ⟨h.1, h.2.1, h.2.2.1, fun _ => h.2.2.2.1 _, fun _ => h.2.2.2.2.1 _, fun _ => h.2.2.2.2.2.1 _,
    fun _ => h.2.2.2.2.2.2 _⟩

/-- **Moving pictures of tangles in the strip.**  If the projections of a smooth family of tangles
with fixed end points and collars are immersed from the time `0` to the time `1`, then the diagrams
in rows of its members at these two times differ by regular moves. -/
theorem regularEq_of_isProjImmersed (hF : IsSmoothFamily F) (hE : HasFixedEnds F)
    (hcol : IsCollared F η ζ) (hi : ∀ u ∈ Icc (0 : ℝ) 1, (F u).IsProjImmersed)
    (hW : (F 0).IsMorseWord W) (hW' : (F 1).IsMorseWord W') :
    RegularEq (F 0).botWord.length (F 0).topWord.length (slabRows W) (slabRows W') := by
  have h₀ : ∀ u ≤ (0 : ℝ), F (Real.smoothTransition u) = F 0 := fun u hu => by
    rw [Real.smoothTransition.zero_of_nonpos hu]
  have h₁ : ∀ u, (1 : ℝ) ≤ u → F (Real.smoothTransition u) = F 1 := fun u hu => by
    rw [Real.smoothTransition.one_of_one_le hu]
  obtain ⟨G, hG, hGE, hG₀, hG₁, ⟨η', ζ', hGc⟩, hGi, hgen⟩ :=
    exists_generic_immersed_family (F := fun u => F (Real.smoothTransition u))
      (hF.comp Real.smoothTransition.contDiff) (hE.comp _) (hcol.comp _)
      (fun u hu => (h₀ u hu).trans (h₀ 0 le_rfl).symm)
      (fun u hu => (h₁ u hu).trans (h₁ 1 le_rfl).symm) fun u =>
        hi _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  rw [h₀ 0 le_rfl] at hG₀
  rw [h₁ 1 le_rfl] at hG₁
  rw [← hG₀] at hW ⊢
  rw [← hG₁] at hW'
  refine regularEq_of_generic_immersed_family hG hGE hGc hGi (fun u hu => ?_) hW hW'
  obtain rfl | h := eq_or_lt_of_le hu.1
  · exact ⟨hW.isMorseAt.generic.hasNondegenerateDefects, hW.isMorseAt.hasGenericHeights⟩
  obtain rfl | h' := eq_or_lt_of_le hu.2
  · exact ⟨hW'.isMorseAt.generic.hasNondegenerateDefects, hW'.isMorseAt.hasGenericHeights⟩
  exact hgen u ⟨h, h'⟩

end TangleB
