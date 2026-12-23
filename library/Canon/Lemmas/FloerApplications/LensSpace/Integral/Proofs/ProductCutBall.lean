/-
Lemmas only: a product over a cut page, glued along a disc of its two ends, is a cut ball.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CutBall
import Canon.Lemmas.FloerApplications.Contact.Diagram.SpaceCoord
import Canon.Lemmas.FloerApplications.Contact.Diagram.PageCut
import Canon.Lemmas.FloerApplications.LensSpace.Integral.TopShift
import Canon.Lemmas.SingularHomology.KnotComplement

/-!
# Products over a cut page as cut balls

Let a body be the product of a page with an interval, glued only along a closed disc of the bottom
and one of the top, where the page is cut by arcs that miss the disc of the bottom.  After the top
is moved off its disc, the products of the arcs with the interval and the glued disc cut the body
into a ball.  The surface of a cut ball off the curves is connected, as a sphere stays connected
off disjoint closed discs.

## Main results

* `FarFloer.LensSpace.exists_homeomorph_norm_eq`: a linear equivalence can be rescaled to keep
  the norms.
* `FarFloer.LensSpace.disjoint_curves_of_isBallCut`,
  `FarFloer.LensSpace.isConnected_sdiff_curves`: the curves of a cut ball.
* `FarFloer.LensSpace.exists_isBallCut_product`: the product as a cut ball.
-/

open Set Metric Filter Function Topology CategoryTheory
open scoped unitInterval

noncomputable section

namespace FarFloer.LensSpace

/-- Rescaled along the rays, a linear equivalence keeps the norms and stays continuous. -/
theorem norm_rayScale_and_continuous {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E ≃L[ℝ] F) :
    (∀ x, ‖(‖x‖ / ‖u x‖) • u x‖ = ‖x‖) ∧ Continuous fun x => (‖x‖ / ‖u x‖) • u x := by
  have hn : ∀ x, ‖(‖x‖ / ‖u x‖) • u x‖ = ‖x‖ := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by simpa using hx)]
  refine ⟨hn, continuous_iff_continuousAt.2 fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt]
    simp only [norm_zero, zero_div, zero_smul]
    exact squeeze_zero_norm (fun y => (hn y).le) tendsto_norm_zero
  · exact (continuous_norm.continuousAt.div u.continuous.norm.continuousAt
      (by simpa using hx)).smul u.continuous.continuousAt

/-- Rescaled along the rays, a linear equivalence of normed spaces keeps the norms. -/
theorem exists_homeomorph_norm_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    ∃ f : E ≃ₜ F, ∀ x, ‖f x‖ = ‖x‖ := by
  obtain ⟨hn, hc⟩ := norm_rayScale_and_continuous e
  obtain ⟨hn', hc'⟩ := norm_rayScale_and_continuous e.symm
  refine ⟨{ toFun := fun x => (‖x‖ / ‖e x‖) • e x
            invFun := fun y => (‖y‖ / ‖e.symm y‖) • e.symm y
            left_inv := fun x => ?_
            right_inv := fun y => ?_
            continuous_toFun := hc
            continuous_invFun := hc' }, hn⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have h1 : ‖e x‖ ≠ 0 := by simpa using hx
      have h2 : ‖x‖ ≠ 0 := by simpa using hx
      simp only [hn x, map_smul, e.symm_apply_apply, norm_smul, norm_div, norm_norm, smul_smul]
      rw [show ‖x‖ / (‖x‖ / ‖e x‖ * ‖x‖) * (‖x‖ / ‖e x‖) = 1 by field_simp, one_smul]
  · rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have h1 : ‖e.symm y‖ ≠ 0 := by simpa using hy
      have h2 : ‖y‖ ≠ 0 := by simpa using hy
      simp only [hn' y, map_smul, e.apply_symm_apply, norm_smul, norm_div, norm_norm,
        smul_smul]
      rw [show ‖y‖ / (‖y‖ / ‖e.symm y‖ * ‖y‖) * (‖y‖ / ‖e.symm y‖) = 1 by field_simp, one_smul]

/-- The plane as pairs. -/
def planeCoord : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0, x 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => !₂[y.1, y.2]
      left_inv := fun x => by ext k; fin_cases k <;> rfl
      right_inv := fun _ => rfl }

section Curves

open BorderedFloer.Gluing

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {U F : Set X} {c : ι → Set X}
  {G : EuclideanSpace ℝ (Fin 3) → X}
  {d : ι × Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}

/-- The curves of a cut ball are disjoint. -/
theorem disjoint_curves_of_isBallCut (h : IsBallCut U F c G d) {i j : ι} (hij : i ≠ j) :
    Disjoint (c i) (c j) := by
  refine disjoint_left.2 fun q hi hj => ?_
  rw [← h.rim_eq (i, true)] at hi
  obtain ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩ := hi
  obtain ⟨b, θ', hθ', he⟩ := h.exists_eq_disc_of_mem_curve
    (h.disc_mem_closedBall _ (sphere_subset_closedBall hθ)) hj
  exact hij (congrArg Prod.fst
    (h.disc_injective (sphere_subset_closedBall hθ) (sphere_subset_closedBall hθ') he).1)

/-- **The surface of a cut ball off its curves is connected.** -/
theorem isConnected_sdiff_curves [Finite ι] (h : IsBallCut U F c G d) :
    IsConnected (F \ ⋃ i, c i) := by
  obtain ⟨g, hg⟩ := exists_homeomorph_norm_eq (EuclideanSpace.equiv (Fin 2) ℝ)
  obtain ⟨μ, ⟨e⟩⟩ := Finite.exists_equiv_fin (ι × Bool)
  let S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  -- the cube onto a disc
  have hmem : ∀ u : Fin 2 → I,
      g.symm (fun k => 2 * (u k : ℝ) - 1) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      fun u => by
    rw [mem_closedBall_zero_iff, ← hg, g.apply_symm_apply, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun k => abs_le.2 ⟨by linarith [(u k).2.1], by linarith [(u k).2.2]⟩
  let K : Fin μ → Set S := fun j => Subtype.val ⁻¹' (d (e.symm j) '' closedBall 0 1)
  have hKc : ∀ j, IsClosed (K j) := fun j =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      (h.continuousOn_disc _)).isClosed.preimage continuous_subtype_val
  have hKd : Pairwise (Function.onFun Disjoint K) := fun j k hjk => by
    refine Disjoint.preimage _ (disjoint_left.2 ?_)
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    exact hjk (e.symm.injective (h.disc_injective hw hz he).1.symm)
  have hKp : ∀ j, IsPathConnected (K j)ᶜ := fun j => by
    let γ : C(Fin 2 → I, S) := ⟨fun u => ⟨d (e.symm j) (g.symm fun k => 2 * (u k : ℝ) - 1),
        h.mapsTo_disc _ (hmem u)⟩, Continuous.subtype_mk ((h.continuousOn_disc _).comp_continuous
          (g.symm.continuous.comp (by fun_prop)) hmem) _⟩
    have hγ : Injective γ := fun u v he => by
      have h1 := g.symm.injective (h.disc_injective (hmem u) (hmem v) (congrArg Subtype.val he)).2
      funext k
      exact Subtype.ext (by linarith [congrFun h1 k])
    have hrange : K j = range γ := by
      ext x
      constructor
      · rintro ⟨z, hz, he⟩
        have hzk : ∀ k, |g z k| ≤ 1 := fun k =>
          (norm_le_pi_norm (g z) k).trans ((hg z).trans_le (mem_closedBall_zero_iff.1 hz))
        refine ⟨fun k => ⟨(g z k + 1) / 2, by linarith [(abs_le.1 (hzk k)).1],
          by linarith [(abs_le.1 (hzk k)).2]⟩, Subtype.ext ?_⟩
        show d (e.symm j) (g.symm fun k => 2 * ((g z k + 1) / 2) - 1) = _
        rw [← he]
        congr 1
        refine g.injective ?_
        rw [g.apply_symm_apply]
        funext k
        ring
      · rintro ⟨u, rfl⟩
        exact ⟨_, hmem u, rfl⟩
    rw [hrange]
    exact (SingularHomology.isAcyclic_compl_range_of_homeomorph_cube_of_homeomorph_sphere
      (n := 2) (ModuleCat.of ℤ ℤ) (Homeomorph.refl S) (Homeomorph.refl _) γ hγ).1
  have : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  have hpc := SingularHomology.isPathConnected_compl_iUnion (ModuleCat.of ℤ ℤ) (S := S)
    (AlgebraicTopology.isZero_singularHomologyFunctor_sphere one_ne_zero
      (by norm_num : (1 : ℕ) ≠ 2))
    μ K hKc hKd hKp
  have himg : F \ ⋃ i, c i = (fun x : S => G x) '' (⋃ j, K j)ᶜ := by
    ext q
    constructor
    · rintro ⟨hq, hnc⟩
      obtain ⟨x, hx, rfl⟩ := h.image_eq.ge (h.subset hq)
      refine ⟨⟨x, ((h.mem_iff hx).1 hq).1⟩, fun hm => ?_, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      exact (h.unique_of_notMem_curve hx hx hq hnc rfl).2 _ hj
    · rintro ⟨⟨x, hx⟩, hn, rfl⟩
      have hoff : ∀ p, x ∉ d p '' closedBall 0 1 := fun p hp =>
        hn (mem_iUnion.2 ⟨e p, show x ∈ d (e.symm (e p)) '' closedBall 0 1 by
          rwa [e.symm_apply_apply]⟩)
      refine ⟨(h.mem_iff (sphere_subset_closedBall hx)).2
        ⟨hx, fun p hp => hoff p (image_mono ball_subset_closedBall hp)⟩, fun hm => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      obtain ⟨b, θ, hθ, he⟩ := h.exists_eq_disc_of_mem_curve (sphere_subset_closedBall hx) hi
      exact hoff _ ⟨θ, sphere_subset_closedBall hθ, he.symm⟩
  rw [himg]
  exact hpc.isConnected.image _ (h.continuousOn_map.comp_continuous continuous_subtype_val
    fun x => sphere_subset_closedBall x.2).continuousOn

end Curves

variable {X : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X] {κ : Type*} [Finite κ]

/-- **A glued product over a cut page is a cut ball.**  The page `Y` with rim `R` is cut by `Q`
along the arcs `α`; the body `U` is the product with the interval glued by `P` along `δ₀` on the
bottom and `δ₁` on the top; the bottom disc misses the arcs and `δ` is a disc off the rim that
holds the top disc pushed in along the collar. -/
theorem exists_isBallCut_product {Y R : Set X} {π : X → ℂ} {Q : ℂ → X}
    {a : κ × Bool → ℝ → ℂ} {α : κ → ℝ → X} (hQ : Contact.IsPageCut R π Q a α)
    (hY : R ∪ {q | π q = -1} = Y) {c : X × ℝ → X} (hc : IsRimCollar Y R c)
    {U F : Set X} {P : X × ℝ → X} (hP : ContinuousOn P (Y ×ˢ Icc 0 1))
    (hU : P '' Y ×ˢ Icc 0 1 = U) (hFU : F ⊆ U)
    {δ₀ δ₁ δ : ℂ → X} (hδ₀ : ContinuousOn δ₀ (closedBall 0 1))
    (hδ₀i : InjOn δ₀ (closedBall 0 1)) (hδ₀Y : MapsTo δ₀ (closedBall 0 1) Y)
    (hoff : ∀ z ∈ closedBall (0 : ℂ) 1, δ₀ z ∉ ⋃ i, α i '' Icc (-1) 1)
    (hδ₁ : ContinuousOn δ₁ (closedBall 0 1)) (hδ₁i : InjOn δ₁ (closedBall 0 1))
    (hδ₁Y : MapsTo δ₁ (closedBall 0 1) Y)
    (hglue : ∀ z ∈ closedBall (0 : ℂ) 1, P (δ₁ z, 1) = P (δ₀ z, 0))
    (heq : ∀ p ∈ Y ×ˢ Icc (0 : ℝ) 1, ∀ p' ∈ Y ×ˢ Icc (0 : ℝ) 1, P p = P p' → p = p' ∨
      ∃ z ∈ closedBall (0 : ℂ) 1,
        (p = (δ₀ z, 0) ∧ p' = (δ₁ z, 1)) ∨ (p = (δ₁ z, 1) ∧ p' = (δ₀ z, 0)))
    (hF : ∀ p ∈ Y ×ˢ Icc (0 : ℝ) 1, P p ∈ F ↔ (p.1 ∈ R ∨ p.2 = 0 ∨ p.2 = 1) ∧
      ¬ (p.2 = 0 ∧ p.1 ∈ δ₀ '' ball 0 1) ∧ ¬ (p.2 = 1 ∧ p.1 ∈ δ₁ '' ball 0 1))
    (hδc : ContinuousOn δ (closedBall 0 1)) (hδi : InjOn δ (closedBall 0 1))
    (hδY : MapsTo δ (closedBall 0 1) Y) (hδo : IsClosed (Y \ δ '' ball 0 1))
    (hδR : Disjoint R (δ '' ball 0 1))
    (hpush : ∀ z ∈ closedBall (0 : ℂ) 1, collarPush c R (δ₁ z) ∈ δ '' ball 0 1) :
    ∃ (C : Option κ → Set X) (G : EuclideanSpace ℝ (Fin 3) → X)
      (d : Option κ × Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      BorderedFloer.Gluing.IsBallCut U F C G d ∧
        C none = (fun z => P (δ₀ z, 0)) '' sphere 0 1 := by
  classical
  have hQY : ∀ {z}, z ∈ closedBall (0 : ℂ) 1 → Q z ∈ Y := fun hz =>
    hY ▸ hQ.image_eq.le (mem_image_of_mem Q hz)
  set A : Set X := ⋃ i, α i '' Icc (-1) 1 with hA
  have hAc : IsClosed A := isClosed_iUnion_of_finite fun i => by
    have : ContinuousOn (α i) (Icc (-1) 1) :=
      (hQ.continuousOn.comp (hQ.continuousOn_side (i, true)) fun s hs =>
        hQ.side_mem_closedBall _ hs).congr fun s hs => (hQ.apply_side i true s hs).symm
    exact (isCompact_Icc.image_of_continuousOn this).isClosed
  have hside : ∀ {z}, z ∈ closedBall (0 : ℂ) 1 → ∀ {p : κ × Bool} {s}, s ∈ Icc (-1 : ℝ) 1 →
      z = a p s → Q z ∈ A := fun {z} _ {p} {s} hs he =>
    mem_iUnion.2 ⟨p.1, s, hs, by rw [he, hQ.apply_side p.1 p.2 s hs]⟩
  have huniq : ∀ {z z'}, z ∈ closedBall (0 : ℂ) 1 → z' ∈ closedBall (0 : ℂ) 1 → Q z = Q z' →
      Q z ∉ A → z = z' := fun hz hz' he hn =>
    (hQ.eq_or_of_apply_eq hz hz' he).resolve_right fun ⟨i, b, s, hs, h1, _⟩ => hn (hside hz hs h1)
  -- some point of the big disc is off the arcs
  have hne : ∃ z ∈ ball (0 : ℂ) 1, δ z ∉ A := by
    by_contra! hall
    obtain ⟨z₀, hz₀, he₀⟩ : δ 0 ∈ Q '' closedBall 0 1 := by
      rw [hQ.image_eq, hY]
      exact hδY (mem_closedBall_self zero_le_one)
    obtain ⟨W, hW, hWeq⟩ := continuousOn_iff_isClosed.1 hQ.continuousOn _ hδo
    have hz₀W : z₀ ∈ Wᶜ := fun hm => ((hWeq.symm ▸ ⟨hm, hz₀⟩ :
      z₀ ∈ Q ⁻¹' (Y \ δ '' ball 0 1) ∩ closedBall 0 1).1).2
      ⟨0, mem_ball_self one_pos, he₀.symm⟩
    have hcl : z₀ ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball _ one_ne_zero]
    obtain ⟨z, hzW, hz⟩ := mem_closure_iff.1 hcl _ hW.isOpen_compl hz₀W
    have hzb := ball_subset_closedBall hz
    have hQz : Q z ∈ δ '' ball 0 1 := by
      by_contra hn
      have hmem : z ∈ Q ⁻¹' (Y \ δ '' ball 0 1) ∩ closedBall 0 1 := ⟨⟨hQY hzb, hn⟩, hzb⟩
      rw [hWeq] at hmem
      exact hzW hmem.1
    obtain ⟨w, hw, hwe⟩ := hQz
    obtain ⟨i, s, hs, he⟩ := mem_iUnion.1 (hwe ▸ hall w hw)
    obtain ⟨b, rfl⟩ := hQ.exists_eq_side hzb hs he.symm
    exact (mem_ball_zero_iff.1 hz).ne (hQ.norm_side _ s hs)
  obtain ⟨Ξ, hΞc, hΞb, hΞ0, hΞbd, hΞA⟩ := exists_topShift hc hδc hδi hδY hδo hδR
    ((isCompact_closedBall _ _).image_of_continuousOn hδ₁) hδ₁Y.image_subset
    (forall_mem_image.2 hpush) hAc hne
  -- the product over the disc
  set T := closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 with hT
  set Φ : ℂ × ℝ → X × ℝ := fun p => Ξ (Q p.1, p.2) with hΦdef
  have hQT : MapsTo (fun p : ℂ × ℝ => (Q p.1, p.2)) T (Y ×ˢ Icc 0 1) := fun p hp =>
    ⟨hQY hp.1, hp.2⟩
  have hΦT : MapsTo Φ T (Y ×ˢ Icc 0 1) := hΞb.mapsTo.comp hQT
  have hΦc : ContinuousOn Φ T := hΞc.comp
    ((hQ.continuousOn.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd) hQT
  have hΦsurj : ∀ y ∈ Y ×ˢ Icc (0 : ℝ) 1, ∃ p ∈ T, Φ p = y := fun y hy => by
    obtain ⟨⟨q, s⟩, ⟨hq, hs⟩, rfl⟩ := hΞb.surjOn hy
    obtain ⟨z, hz, rfl⟩ := (hQ.image_eq.trans hY).ge hq
    exact ⟨(z, s), ⟨hz, hs⟩, rfl⟩
  have hΦeq : ∀ {p p'}, p ∈ T → p' ∈ T → Φ p = Φ p' → p.2 = p'.2 ∧ Q p.1 = Q p'.1 :=
    fun hp hp' he => by
      have h1 := hΞb.injOn (hQT hp) (hQT hp') he
      exact ⟨(Prod.ext_iff.1 h1).2, (Prod.ext_iff.1 h1).1⟩
  -- the two glued discs in the product
  set top : Bool → ℂ → X × ℝ := fun b z => if b then (δ₀ z, 0) else (δ₁ z, 1) with htop
  have htopc : ∀ b, ContinuousOn (top b) (closedBall 0 1) := fun b => by
    cases b
    exacts [hδ₁.prodMk continuousOn_const, hδ₀.prodMk continuousOn_const]
  have htopi : ∀ {b b' z z'}, z ∈ closedBall (0 : ℂ) 1 → z' ∈ closedBall (0 : ℂ) 1 →
      top b z = top b' z' → b = b' ∧ z = z' := fun {b b' z z'} hz hz' he => by
    cases b <;> cases b' <;> simp only [htop, Bool.false_eq_true, if_false, if_true,
      Prod.mk.injEq] at he
    · exact ⟨rfl, hδ₁i hz hz' he.1⟩
    · exact absurd he.2 one_ne_zero
    · exact absurd he.2 zero_ne_one
    · exact ⟨rfl, hδ₀i hz hz' he.1⟩
  have htopY : ∀ b, MapsTo (top b) (closedBall 0 1) (Y ×ˢ Icc 0 1) := fun b z hz => by
    cases b
    exacts [⟨hδ₁Y hz, zero_le_one, le_rfl⟩, ⟨hδ₀Y hz, le_rfl, zero_le_one⟩]
  have hmiss : ∀ {b p z}, p ∈ T → z ∈ closedBall (0 : ℂ) 1 → Φ p = top b z → Q p.1 ∉ A := by
    intro b p z hp hz he hm
    cases b
    · exact hΞA _ ⟨hm, hQY hp.1⟩ _ hp.2 _ (mem_image_of_mem _ hz) he
    · have h0 : Φ p = Ξ (δ₀ z, 0) := he.trans (hΞ0 _ (hδ₀Y hz)).symm
      have h1 : Q p.1 = δ₀ z := congrArg Prod.fst
        (hΞb.injOn (hQT hp) ⟨hδ₀Y hz, le_rfl, zero_le_one⟩ h0)
      exact hoff z hz (h1 ▸ hm)
  have hone : ∀ {b p p' z}, p ∈ T → p' ∈ T → z ∈ closedBall (0 : ℂ) 1 → Φ p = top b z →
      Φ p' = top b z → p = p' := fun {b p p' z} hp hp' hz he he' => by
    obtain ⟨h2, h1⟩ := hΦeq hp hp' (he.trans he'.symm)
    exact Prod.ext (huniq hp.1 hp'.1 h1 (hmiss hp hz he)) h2
  have hlift : ∀ b, ∃ ℓ : ℂ → ℂ × ℝ, ContinuousOn ℓ (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ℓ z ∈ T ∧ Φ (ℓ z) = top b z := fun b => by
    set T' := T ∩ Φ ⁻¹' (top b '' closedBall 0 1) with hT'
    have hT'c : IsCompact T' := ((isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset
      (hΦc.preimage_isClosed_of_isClosed (isClosed_closedBall.prod isClosed_Icc)
        ((isCompact_closedBall _ _).image_of_continuousOn (htopc b)).isClosed) inter_subset_left
    have hinj : InjOn Φ T' := by
      rintro p ⟨hp, z, hz, he⟩ p' ⟨hp', -⟩ hpp
      exact hone hp hp' hz he.symm (hpp ▸ he.symm)
    have hsub : ∀ z ∈ closedBall (0 : ℂ) 1, top b z ∈ Φ '' T' := fun z hz => by
      obtain ⟨p, hp, he⟩ := hΦsurj _ (htopY b hz)
      exact ⟨p, ⟨hp, z, hz, he.symm⟩, he⟩
    refine ⟨fun z => invFunOn Φ T' (top b z),
      (Jordan.continuousOn_invFunOn hT'c (hΦc.mono inter_subset_left) hinj).comp (htopc b) hsub,
      fun z hz => ⟨(invFunOn_mem (hsub z hz)).1, invFunOn_eq (hsub z hz)⟩⟩
  choose ℓ hℓc hℓ using hlift
  -- coordinates
  obtain ⟨f, hf⟩ := exists_homeomorph_norm_eq Contact.spaceCoord
  obtain ⟨g, hg⟩ := exists_homeomorph_norm_eq planeCoord
  let w : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  set cyl : EuclideanSpace ℝ (Fin 3) → ℂ × ℝ := fun x => ((f x).1, ((f x).2 + 1) / 2) with hcyl
  set mk : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => f.symm (p.1, 2 * p.2 - 1) with hmk
  have hcm : ∀ p, cyl (mk p) = p := fun p => by
    simp only [hcyl, hmk, f.apply_symm_apply]
    ext <;> simp
  have hmc : ∀ x, mk (cyl x) = x := fun x => by
    simp only [hcyl, hmk]
    rw [show 2 * (((f x).2 + 1) / 2) - 1 = (f x).2 by ring, Prod.mk.eta, f.symm_apply_apply]
  have hnorm : ∀ x, ‖x‖ = max ‖(f x).1‖ |(f x).2| := fun x => by
    rw [← hf x, Prod.norm_def, Real.norm_eq_abs]
  have hcylT : ∀ {x}, x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → cyl x ∈ T :=
      fun {x} hx => by
    rw [mem_closedBall_zero_iff, hnorm, max_le_iff, abs_le] at hx
    exact ⟨mem_closedBall_zero_iff.2 hx.1, by simp only [hcyl]; linarith [hx.2.1],
      by simp only [hcyl]; linarith [hx.2.2]⟩
  have hmkT : ∀ {p}, p ∈ T → mk p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun {p} hp => by
    rw [mem_closedBall_zero_iff, hnorm]
    simp only [hmk, f.apply_symm_apply, max_le_iff, abs_le]
    exact ⟨mem_closedBall_zero_iff.1 hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hsphere : ∀ {p}, p ∈ T →
      (mk p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1) :=
    fun {p} hp => by
      rw [mem_sphere_zero_iff_norm, hnorm]
      simp only [hmk, f.apply_symm_apply]
      constructor
      · intro he
        rcases max_choice ‖p.1‖ |2 * p.2 - 1| with hm | hm <;> rw [hm] at he
        · exact Or.inl he
        · rcases abs_eq (zero_le_one (α := ℝ)) |>.1 he with h' | h'
          · exact Or.inr (Or.inr (by linarith))
          · exact Or.inr (Or.inl (by linarith))
      · have h2 : |2 * p.2 - 1| ≤ 1 := abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
        rintro (h' | h' | h')
        · rw [h', max_eq_left h2]
        all_goals rw [h']; norm_num; exact mem_closedBall_zero_iff.1 hp.1
  have hgv : ∀ {v}, v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      (g v).1 ∈ Icc (-1 : ℝ) 1 ∧ ((g v).2 + 1) / 2 ∈ Icc (0 : ℝ) 1 := fun {v} hv => by
    rw [mem_closedBall_zero_iff, ← hg, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_le, abs_le] at hv
    exact ⟨hv.1, by linarith [hv.2.1], by linarith [hv.2.2]⟩
  have hwv : ∀ {v}, v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      w v ∈ closedBall (0 : ℂ) 1 := fun hv => by simpa using hv
  set pt : Option κ × Bool → EuclideanSpace ℝ (Fin 2) → ℂ × ℝ := fun o v =>
    o.1.elim (ℓ o.2 (w v)) fun i => (a (i, o.2) (g v).1, ((g v).2 + 1) / 2) with hpt
  set d : Option κ × Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun o v => mk (pt o v) with hd
  set G : EuclideanSpace ℝ (Fin 3) → X := fun x => P (Φ (cyl x)) with hG
  have hptT : ∀ o, MapsTo (pt o) (closedBall 0 1) T := by
    rintro ⟨_ | i, b⟩ v hv
    · exact (hℓ b _ (hwv hv)).1
    · exact ⟨hQ.side_mem_closedBall _ (hgv hv).1, (hgv hv).2⟩
  have hGd : ∀ o v, G (d o v) = P (Φ (pt o v)) := fun o v => by simp only [hG, hd, hcm]
  -- the boundary of the product
  have hbd : ∀ {p}, p ∈ T → ((Φ p).1 ∈ R ∨ (Φ p).2 = 0 ∨ (Φ p).2 = 1 ↔
      (‖p.1‖ = 1 ∧ ∀ o, p.1 ∉ a o '' Ioo (-1) 1) ∨ p.2 = 0 ∨ p.2 = 1) := fun {p} hp => by
    rw [hΦdef, hΞbd _ (hQT hp)]
    exact or_congr (hQ.mem_iff hp.1) Iff.rfl
  have hsph : ∀ o, MapsTo (d o) (closedBall 0 1) (sphere 0 1) := by
    rintro ⟨_ | i, b⟩ v hv <;> refine (hsphere (hptT _ hv)).2 ?_
    · have hb : (top b (w v)).1 ∈ R ∨ (top b (w v)).2 = 0 ∨ (top b (w v)).2 = 1 := by
        cases b <;> simp [htop]
      rw [← (hℓ b _ (hwv hv)).2] at hb
      exact ((hbd (hptT (none, b) hv)).1 hb).imp_left And.left
    · exact Or.inl (hQ.norm_side _ _ (hgv hv).1)
  have hdinj : ∀ {o o' v v'}, v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      v' ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → d o v = d o' v' → o = o' ∧ v = v' := by
    rintro ⟨o, b⟩ ⟨o', b'⟩ v v' hv hv' he
    have hpp : pt (o, b) v = pt (o', b') v' := by
      have := congrArg cyl he
      rwa [hd, hcm, hcm] at this
    rcases o with _ | i <;> rcases o' with _ | j <;> simp only [hpt, Option.elim] at hpp
    · have h1 := congrArg Φ hpp
      rw [(hℓ b _ (hwv hv)).2, (hℓ b' _ (hwv hv')).2] at h1
      obtain ⟨rfl, h2⟩ := htopi (hwv hv) (hwv hv') h1
      exact ⟨rfl, w.injective h2⟩
    · exact absurd (hside (hℓ b _ (hwv hv)).1.1 (hgv hv').1 (congrArg Prod.fst hpp))
        (hmiss (hℓ b _ (hwv hv)).1 (hwv hv) (hℓ b _ (hwv hv)).2)
    · exact absurd (hside (hℓ b' _ (hwv hv')).1.1 (hgv hv).1 (congrArg Prod.fst hpp).symm)
        (hmiss (hℓ b' _ (hwv hv')).1 (hwv hv') (hℓ b' _ (hwv hv')).2)
    · rw [Prod.ext_iff] at hpp
      obtain ⟨h1, h2⟩ := hpp
      have hp : ((i, b) : κ × Bool) = (j, b') := by
        by_contra hne'
        exact disjoint_left.1 (hQ.disjoint_side hne') ⟨_, (hgv hv).1, rfl⟩
          ⟨_, (hgv hv').1, h1.symm⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact ⟨rfl, g.injective (Prod.ext (hQ.injOn_side _ (hgv hv).1 (hgv hv').1 h1)
        (by linarith))⟩
  have happly : ∀ (o : Option κ) v, v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      G (d (o, true) v) = G (d (o, false) v) := fun o v hv => by
    rw [hGd, hGd]
    rcases o with _ | i
    · simp only [hpt, Option.elim]
      rw [(hℓ true _ (hwv hv)).2, (hℓ false _ (hwv hv)).2]
      simpa [htop] using (hglue _ (hwv hv)).symm
    · simp only [hpt, Option.elim, hΦdef, hQ.apply_side i _ _ (hgv hv).1]
  -- a point over a disc is on it
  have honTop : ∀ {x b z}, x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      z ∈ closedBall (0 : ℂ) 1 → Φ (cyl x) = top b z → x = d (none, b) (w.symm z) :=
    fun {x b z} hx hz he => by
      simp only [hd, hpt, Option.elim, w.apply_symm_apply]
      rw [← hone (hcylT hx) (hℓ b z hz).1 hz he (hℓ b z hz).2, hmc]
  have honSide : ∀ {x i b} {τ : ℝ}, x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      τ ∈ Icc (-1 : ℝ) 1 → (cyl x).1 = a (i, b) τ →
      g.symm (τ, 2 * (cyl x).2 - 1) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        x = d (some i, b) (g.symm (τ, 2 * (cyl x).2 - 1)) := fun {x i b τ} hx hτ he => by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, ← hg, g.apply_symm_apply, Prod.norm_def]
      exact max_le (abs_le.2 hτ) (abs_le.2 ⟨by linarith [(hcylT hx).2.1],
        by linarith [(hcylT hx).2.2]⟩)
    · simp only [hd, hpt, Option.elim, g.apply_symm_apply]
      rw [← he, show (2 * (cyl x).2 - 1 + 1) / 2 = (cyl x).2 by ring, Prod.mk.eta, hmc]
  refine ⟨fun o => G '' (d (o, true) '' sphere 0 1), G, d, ⟨hFU, ?_, ?_, fun o => ?_, hsph, hdinj,
    happly, ?_, ?_, ?_⟩, ?_⟩
  · exact hP.comp (hΦc.comp (by fun_prop : Continuous cyl).continuousOn fun x hx => hcylT hx)
      fun x hx => hΦT (hcylT hx)
  · rw [← hU]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_image_of_mem P (hΦT (hcylT hx))
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨p, hp, rfl⟩ := hΦsurj y hy
      exact ⟨mk p, hmkT hp, by simp only [hG, hcm]⟩
  · refine (by fun_prop : Continuous mk).comp_continuousOn ?_
    rcases o with ⟨_ | i, b⟩
    · exact (hℓc b).comp w.continuous.continuousOn fun v hv => hwv hv
    · exact ((hQ.continuousOn_side _).comp g.continuous.fst.continuousOn
        fun v hv => (hgv hv).1).prodMk (by fun_prop)
  · intro x y hx hy he
    rcases heq _ (hΦT (hcylT hx)) _ (hΦT (hcylT hy)) he with h1 | ⟨z, hz, h1 | h1⟩
    · obtain ⟨h2, h3⟩ := hΦeq (hcylT hx) (hcylT hy) h1
      rcases hQ.eq_or_of_apply_eq (hcylT hx).1 (hcylT hy).1 h3 with h4 | ⟨i, b, τ, hτ, h4, h5⟩
      · exact Or.inl (by rw [← hmc x, ← hmc y, Prod.ext h4 h2])
      · obtain ⟨hv, hxd⟩ := honSide hx hτ h4
        obtain ⟨-, hyd⟩ := honSide hy hτ h5
        rw [← h2] at hyd
        exact Or.inr ⟨some i, b, _, hv, hxd, hyd⟩
    · exact Or.inr ⟨none, true, _, by simpa using hz, honTop hx hz (by simpa [htop] using h1.1),
        honTop hy hz (by simpa [htop] using h1.2)⟩
    · exact Or.inr ⟨none, false, _, by simpa using hz, honTop hx hz (by simpa [htop] using h1.1),
        honTop hy hz (by simpa [htop] using h1.2)⟩
  · intro x hx
    have hp := hcylT hx
    refine (hF _ (hΦT hp)).trans ?_
    rw [hbd hp]
    have hsx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
        ‖(cyl x).1‖ = 1 ∨ (cyl x).2 = 0 ∨ (cyl x).2 = 1 := by
      simpa only [hmc] using hsphere hp
    constructor
    · rintro ⟨hb, hn0, hn1⟩
      refine ⟨hsx.2 (hb.imp_left And.left), ?_⟩
      rintro ⟨o, b⟩ ⟨v, hv, rfl⟩
      have hv' := ball_subset_closedBall hv
      simp only [hd, hcm] at hb hn0 hn1
      rcases o with _ | i
      · simp only [hpt, Option.elim, (hℓ b _ (hwv hv')).2] at hn0 hn1
        have hmem : w v ∈ ball (0 : ℂ) 1 := by simpa using hv
        cases b
        · exact hn1 ⟨rfl, mem_image_of_mem δ₁ hmem⟩
        · exact hn0 ⟨rfl, mem_image_of_mem δ₀ hmem⟩
      · rw [mem_ball_zero_iff, ← hg, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_lt, abs_lt] at hv
        simp only [hpt, Option.elim] at hb
        rcases hb with hb | hb | hb
        · exact hb.2 (i, b) ⟨_, hv.1, rfl⟩
        all_goals linarith [hv.2.1, hv.2.2]
    · rintro ⟨hs, hoffd⟩
      refine ⟨?_, fun h0 => ?_, fun h1 => ?_⟩
      · rcases hsx.1 hs with h' | h'
        · by_cases hside' : ∀ o, (cyl x).1 ∉ a o '' Ioo (-1) 1
          · exact Or.inl ⟨h', hside'⟩
          · push Not at hside'
            obtain ⟨⟨i, b⟩, τ, hτ, he⟩ := hside'
            by_contra hnot
            rw [not_or, not_or] at hnot
            obtain ⟨-, hxd⟩ := honSide hx (Ioo_subset_Icc_self hτ) he.symm
            refine hoffd (some i, b) ⟨_, ?_, hxd.symm⟩
            rw [mem_ball_zero_iff, ← hg, g.apply_symm_apply, Prod.norm_def]
            have h0 := lt_of_le_of_ne hp.2.1 (Ne.symm hnot.2.1)
            have h1 := lt_of_le_of_ne hp.2.2 hnot.2.2
            exact max_lt (abs_lt.2 hτ) (abs_lt.2 ⟨by linarith, by linarith⟩)
        · exact Or.inr h'
      · obtain ⟨hs0, z, hz, he⟩ := h0
        refine hoffd (none, true) ⟨w.symm z, by simpa using hz,
          (honTop hx (ball_subset_closedBall hz) ?_).symm⟩
        exact Prod.ext (by simp [htop, he]) (by simpa [htop] using hs0)
      · obtain ⟨hs1, z, hz, he⟩ := h1
        refine hoffd (none, false) ⟨w.symm z, by simpa using hz,
          (honTop hx (ball_subset_closedBall hz) ?_).symm⟩
        exact Prod.ext (by simp [htop, he]) (by simpa [htop] using hs1)
  · rintro ⟨o, b⟩
    cases b
    · rw [image_image, image_image]
      exact (image_congr fun v hv => (happly o v (sphere_subset_closedBall hv)).symm)
    · rfl
  · show G '' (d (none, true) '' sphere 0 1) = _
    rw [image_image]
    ext q
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨w v, by simpa using hv, ?_⟩
      beta_reduce
      rw [hGd]
      simp only [hpt, Option.elim, (hℓ true _ (hwv (sphere_subset_closedBall hv))).2, htop, if_true]
    · rintro ⟨z, hz, rfl⟩
      have hz' := sphere_subset_closedBall hz
      refine ⟨w.symm z, by simpa using hz, ?_⟩
      beta_reduce
      rw [hGd]
      simp only [hpt, Option.elim, w.apply_symm_apply, (hℓ true z hz').2, htop, if_true]

end FarFloer.LensSpace
