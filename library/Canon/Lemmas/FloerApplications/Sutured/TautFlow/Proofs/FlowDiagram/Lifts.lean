/-
Orbits of a side and of a copy of it.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Reverse
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Pullback
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Speed
import Canon.Lemmas.Sutured.DiagramOfField.HeightFlow

/-!
# Orbits that miss a changed part

A field on a copy of a side is that of the side off a closed part whose image the orbits out of a
point miss.  Then the curves of the field out of the point never meet the part: they are the orbits
of the side, also when they are run through with another speed.

## Main results

* `FarFloer.Sutured.TautFlow.mem_unstableIn_of_curve`
* `FarFloer.Sutured.TautFlow.exists_curve_of_mem_unstableIn`
* `FarFloer.Sutured.TautFlow.mem_unstableIn_iff_tendsto`, `mem_stableIn_iff_tendsto`
* `FarFloer.Sutured.TautFlow.exists_flow_eq_of_segment`
-/

noncomputable section

open Set Filter Function Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : _root_.Sutured.SuturedManifold o} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {e : M → N}
  {X : N → EuclideanSpace ℝ (Fin 3)} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {U : Set N}
  {W : Set M} {p : M} {σ : ℝ → ℝ} {c : ℝ → M}

/-- A change of the starting time of a curve with a speed. -/
theorem hasMFDerivWithinAt_shift {A : Type*} [TopologicalSpace A] {H E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H A] {c : ℝ → A} {S S' : Set ℝ} {T t : ℝ} {v : TangentSpace I (c (t + T))}
    (hc : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c S (t + T) ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hS : MapsTo (fun u => u + T) S' S) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u => c (u + T)) S' t ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  refine (hc.comp t (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
    ((hasDerivAt_id t).add_const T).hasFDerivAt.hasFDerivWithinAt) fun u hu => hS hu).congr_mfderiv
      ?_
  change ((1 : ℝ →L[ℝ] ℝ).smulRight (show E from v)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℝ)) =
    (1 : ℝ →L[ℝ] ℝ).smulRight (show E from v)
  ext
  simp

variable (hc : γ.IsSideCopy oN h s e) (hWU : e '' W ⊆ U)
  (hw : ∀ q ∉ W, (show E3 from mfderiv (𝓡∂ 3) (𝓡 3) e q (w q)) = X (e q))
include hc hw

/-- A curve with a positive speed, one far back, whose past lies off the part comes from the set
out of its origin. -/
theorem mem_unstableIn_of_curve_off (hσ : ContinuousOn σ (Iic 0)) (hpos : ∀ t ≤ 0, 0 < σ t)
    (h1 : ∀ᶠ t in atBot, σ t = 1)
    (hcd : ∀ t ≤ (0 : ℝ), HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c (Iic 0) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ t • w (c t))))
    (hoff : ∀ t ≤ 0, c t ∉ W ∧ (𝓡∂ 3).IsInteriorPoint (c t))
    (hlim : Tendsto c atBot (𝓝 p)) : e (c 0) ∈ unstableIn h X (e p) := by
  have hd : ∀ t ≤ (0 : ℝ), HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 3) (e ∘ c) (Iic 0) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ t • (show TangentSpace (𝓡 3) ((e ∘ c) t) from X (e (c t))))) :=
    fun t ht => by
      refine (((hc.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt t
        (hcd t ht)).congr_mfderiv ?_
      obtain ⟨D, hD⟩ : ∃ D : E3 →L[ℝ] E3, D = mfderiv (𝓡∂ 3) (𝓡 3) e (c t) := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v : E3, v = w (c t) := ⟨_, rfl⟩
      rw [← hD, ← hv]
      change D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (σ t • v)) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (σ t • X (e (c t)))
      refine ContinuousLinearMap.ext_ring ?_
      show D ((1 : ℝ) • σ t • v) = (1 : ℝ) • (σ t • X (e (c t)))
      rw [one_smul, one_smul, map_smul]
      exact congrArg (σ t • ·) ((show D v = _ by rw [hD, hv]; rfl).trans (hw _ (hoff t ht).1))
  obtain ⟨τ, hτ0, hτ⟩ := exists_reparam_Iic (I := 𝓡 3) (X := fun y => X y) hσ hpos h1 hd
  refine ⟨(e ∘ c) ∘ τ, hτ, fun t ht => ?_, by simp [hτ0], ?_⟩
  · exact (isSideCopy_signs hc _).2.1 (hoff _ ((τ.monotone (mem_Iic.1 ht)).trans_eq hτ0)).2
  · exact ((hc.contMDiff.continuous.tendsto p).comp hlim).comp τ.tendsto_atBot

include hWU in
/-- A curve with a positive speed, one far back, from a point off the part never meets the part
and comes from the set out of its origin. -/
theorem mem_unstableIn_of_curve (hW : IsClosed W) (hU : IsOpen U)
    (hZU : ∀ x ∈ U, x ∉ unstableIn h X (e p)) (hp : p ∉ W) (hσ : ContinuousOn σ (Iic 0))
    (hpos : ∀ t ≤ 0, 0 < σ t) (h1 : ∀ᶠ t in atBot, σ t = 1)
    (hcd : ∀ t ≤ (0 : ℝ), HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c (Iic 0) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ t • w (c t))))
    (hint : ∀ t ≤ 0, c t ∈ W ∨ (𝓡∂ 3).IsInteriorPoint (c t))
    (hlim : Tendsto c atBot (𝓝 p)) :
    e (c 0) ∈ unstableIn h X (e p) ∧ ∀ t ≤ 0, c t ∉ W := by
  have step : ∀ T ≤ (0 : ℝ), (∀ t ≤ T, c t ∉ W) → e (c T) ∈ unstableIn h X (e p) := by
    intro T hT hoff
    have hmap : MapsTo (fun u => u + T) (Iic (0 : ℝ)) (Iic 0) := fun u hu =>
      show u + T ≤ 0 by linarith [mem_Iic.1 hu]
    have := mem_unstableIn_of_curve_off hc hw (σ := fun t => σ (t + T))
      (c := fun t => c (t + T))
      (hσ.comp (continuous_id.add continuous_const).continuousOn hmap)
      (fun t ht => hpos _ (hmap (mem_Iic.2 ht)))
      ((tendsto_atBot_add_const_right _ T tendsto_id).eventually h1)
      (fun t ht => hasMFDerivWithinAt_shift (hcd _ (hmap (mem_Iic.2 ht))) hmap)
      (fun t ht => ⟨hoff _ (by linarith), (hint _ (by linarith)).resolve_left
        (hoff _ (by linarith))⟩)
      (hlim.comp (tendsto_atBot_add_const_right _ T tendsto_id))
    simpa using this
  suffices hall : ∀ t ≤ 0, c t ∉ W from ⟨step 0 le_rfl hall, hall⟩
  by_contra! hne
  obtain ⟨t₀, ht₀, hW₀⟩ := hne
  have hcont : ContinuousOn c (Iic 0) := fun t ht => (hcd t ht).continuousWithinAt
  obtain ⟨T, hT⟩ := eventually_atBot.1 (hlim.eventually (hW.isOpen_compl.mem_nhds hp))
  set S := Icc (min T t₀) 0 ∩ c ⁻¹' W
  have hScl : IsClosed S := (hcont.mono Icc_subset_Iic_self).preimage_isClosed_of_isClosed
    isClosed_Icc hW
  have hSne : S.Nonempty := ⟨t₀, ⟨min_le_right _ _, ht₀⟩, hW₀⟩
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset hScl inter_subset_left
  obtain ⟨t₁, ⟨ht₁, hW₁⟩, hmin⟩ := hSc.exists_isLeast hSne
  obtain ⟨t₂, hU₂, ht₂⟩ := ((((hc.contMDiff.continuous.comp_continuousOn hcont) t₁
    (mem_Iic.2 ht₁.2)).mono_left (nhdsWithin_mono _ fun u (hu : u ∈ Iio t₁) =>
      mem_Iic.2 ((le_of_lt hu).trans ht₁.2))).eventually
    (hU.mem_nhds (hWU (mem_image_of_mem e hW₁)))).and (self_mem_nhdsWithin (s := Iio t₁))
      |>.exists
  refine hZU _ hU₂ (step t₂ ((le_of_lt ht₂).trans ht₁.2) fun t ht htW => ?_)
  have hlt : t < t₁ := ht.trans_lt ht₂
  rcases le_or_gt (min T t₀) t with h' | h'
  · exact hlt.not_ge (hmin ⟨⟨h', hlt.le.trans ht₁.2⟩, htW⟩)
  · exact hT t (h'.le.trans (min_le_left _ _)) htW

/-- A curve of the side in the open side off the part lifts to a curve of the field. -/
theorem exists_lift {γ' : ℝ → N} {S : Set ℝ} (hS : UniqueMDiffOn 𝓘(ℝ, ℝ) S) [Nonempty M]
    (hγ : IsMIntegralCurveOn (I := 𝓡 3) γ' (fun y => X y) S)
    (hpos : ∀ t ∈ S, 0 < h (γ' t)) (hoff : ∀ t ∈ S, γ' t ∉ e '' W) :
    ∃ c : ℝ → M, IsMIntegralCurveOn c w S ∧
      ∀ t ∈ S, e (c t) = γ' t ∧ c t ∉ W ∧ (𝓡∂ 3).IsInteriorPoint (c t) := by
  classical
  set g := invFun e
  have hg : ∀ y, 0 ≤ h y → e (g y) = y := fun y hy =>
    invFun_eq (hc.range_eq.superset hy)
  have heq : ∀ t ∈ S, e (g (γ' t)) = γ' t := fun t ht => hg _ (hpos t ht).le
  have hint : ∀ t ∈ S, (𝓡∂ 3).IsInteriorPoint (g (γ' t)) := fun t ht =>
    (isSideCopy_signs hc _).2.2 ((heq t ht).symm ▸ hpos t ht)
  have hnW : ∀ t ∈ S, g (γ' t) ∉ W := fun t ht hW => hoff t ht ⟨_, hW, heq t ht⟩
  refine ⟨fun t => g (γ' t), fun t ht => ?_, fun t ht => ⟨heq t ht, hnW t ht, hint t ht⟩⟩
  have hcont : ContinuousWithinAt (fun t => g (γ' t)) S t :=
    hc.isEmbedding.isInducing.continuousWithinAt_iff.2
      ((hγ t ht).continuousWithinAt.congr heq (heq t ht))
  obtain ⟨Ψ, hpΨ, hΨ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
    (I := 𝓡∂ 3) (J := 𝓡 3) (n := ∞) (by simp) (hint t ht) (Eventually.of_forall hc.contMDiff)
    (bijective_mfderiv_of_injective hc.injective_mfderiv _)
  have hev : (fun u => g (γ' u)) =ᶠ[𝓝[S] t] fun u => Ψ.symm (γ' u) := by
    filter_upwards [hcont.eventually (Ψ.open_source.mem_nhds hpΨ), self_mem_nhdsWithin]
      with u hu huS
    have h1 : Ψ.toPartialEquiv (g (γ' u)) = γ' u := (hΨ hu).symm.trans (heq u huS)
    exact (Ψ.toPartialEquiv.left_inv hu).symm.trans (congrArg Ψ.symm h1)
  have hmem : γ' t ∈ Ψ.target := by
    rw [← heq t ht, hΨ hpΨ]
    exact Ψ.toPartialEquiv.map_source hpΨ
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun u => g (γ' u)) S t := by
    refine MDifferentiableWithinAt.congr_of_eventuallyEq ?_ hev (hev.self_of_nhdsWithin ht)
    exact ((Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp_mdifferentiableWithinAt t (hγ t ht).mdifferentiableWithinAt
  have h1 := ((hc.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt t
    hd.hasMFDerivWithinAt
  have h2 := (hγ t ht).congr_of_eventuallyEq
    (show (fun u => e (g (γ' u))) =ᶠ[𝓝[S] t] γ' from eventually_nhdsWithin_of_forall heq)
    (heq t ht)
  have h3 := (hS t ht).eq h1 h2
  refine hd.hasMFDerivWithinAt.congr_mfderiv (ContinuousLinearMap.ext fun r => ?_)
  refine hc.injective_mfderiv _ ?_
  obtain ⟨D, hD⟩ : ∃ D : E3 →L[ℝ] E3, D = mfderiv (𝓡∂ 3) (𝓡 3) e (g (γ' t)) := ⟨_, rfl⟩
  have e1 : D (show E3 from mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun u => g (γ' u)) S t r) =
      (show E3 from ((1 : ℝ →L[ℝ] ℝ).smulRight (show E3 from X (γ' t))) r) := by
    rw [hD]; exact DFunLike.congr_fun h3 r
  have e2 : D (show E3 from w (g (γ' t))) = X (γ' t) := by
    rw [hD]; exact (hw _ (hnW t ht)).trans (congrArg X (heq t ht))
  rw [← hD]
  show D _ = D ((show ℝ from r) • (show E3 from w (g (γ' t))))
  rw [map_smul, e1, e2]
  rfl

include hWU in
/-- A point of the set out of a point is the end of a curve of the field out of it, in the interior
and off the part. -/
theorem exists_curve_of_mem_unstableIn (hZU : ∀ x ∈ U, x ∉ unstableIn h X (e p)) {q : M}
    (hq : e q ∈ unstableIn h X (e p)) :
    ∃ c : ℝ → M, IsMIntegralCurveOn c w (Iic 0) ∧ c 0 = q ∧
      (∀ t ≤ 0, c t ∉ W ∧ (𝓡∂ 3).IsInteriorPoint (c t)) ∧ Tendsto c atBot (𝓝 p) := by
  have : Nonempty M := ⟨q⟩
  obtain ⟨γ', hγ, hpos, h0, hlim⟩ := hq
  have hoff : ∀ t ∈ Iic (0 : ℝ), γ' t ∉ e '' W := fun t ht hW => by
    have hmap : MapsTo (fun u => u + t) (Iic (0 : ℝ)) (Iic 0) := fun u hu =>
      show u + t ≤ 0 by linarith [mem_Iic.1 hu, mem_Iic.1 ht]
    exact hZU _ (hWU hW) ⟨fun u => γ' (u + t),
      fun u hu => hasMFDerivWithinAt_shift (hγ _ (hmap hu)) hmap, fun u hu => hpos _ (hmap hu),
      by simp, hlim.comp (tendsto_atBot_add_const_right _ t tendsto_id)⟩
  obtain ⟨c, hcw, hceq⟩ := exists_lift hc hw (uniqueDiffOn_convex (convex_Iic (0 : ℝ))
    (by rw [interior_Iic]; exact nonempty_Iio)).uniqueMDiffOn hγ hpos hoff
  refine ⟨c, hcw, hc.isEmbedding.injective ((hceq 0 self_mem_Iic).1.trans h0),
    fun t ht => (hceq t ht).2, ?_⟩
  exact hc.isEmbedding.isInducing.tendsto_nhds_iff.2 (hlim.congr'
    ((eventually_le_atBot 0).mono fun t ht => (hceq t ht).1.symm))

section Flow

variable {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {Θ : ℝ → M → M} {μ : M → ℝ}
  (hΘ : _root_.Sutured.IsHeightFlow v f Θ) (hv : ∀ q, v q = μ q • w q) (hμ : Continuous μ)
  (hμpos : ∀ q, (𝓡∂ 3).IsInteriorPoint q → 0 < μ q)
include hΘ hv hμ hμpos

include hWU in
/-- The set out of a point holds the points whose orbits come from it, for every positive speed
that is one at it. -/
theorem mem_unstableIn_iff_tendsto (hW : IsClosed W) (hU : IsOpen U)
    (hZU : ∀ x ∈ U, x ∉ unstableIn h X (e p)) (hp : p ∉ W) (hμ1 : ∀ᶠ r in 𝓝 p, μ r = 1)
    {q : M} (hq : (𝓡∂ 3).IsInteriorPoint q) :
    e q ∈ unstableIn h X (e p) ↔ Tendsto (fun t => Θ t q) atBot (𝓝 p) := by
  constructor
  · intro hx
    obtain ⟨c, hcw, h0, hoff, hlim⟩ := exists_curve_of_mem_unstableIn hc hWU hw hZU hx
    obtain ⟨τ, hτ0, hτ⟩ := exists_reparam_Iic (I := 𝓡∂ 3) (X := v) (c := c)
      (ρ := fun t => (μ (c t))⁻¹)
      ((hμ.comp_continuousOn hcw.continuousOn).inv₀ fun t ht => (hμpos _ (hoff t ht).2).ne')
      (fun t ht => inv_pos.2 (hμpos _ (hoff t ht).2))
      ((hlim.eventually hμ1).mono fun t ht => by simp [ht])
      fun t ht => by
        rw [hv]
        rw [show (μ (c t))⁻¹ • μ (c t) • w (c t) = w (c t) from
          inv_smul_smul₀ (hμpos _ (hoff t ht).2).ne' (show E3 from w (c t))]
        exact hcw t ht
    refine (hlim.comp τ.tendsto_atBot).congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    have h1 := hΘ.eq_flow_of_Icc (hτ.mono fun u (hu : u ∈ Icc t 0) => mem_Iic.2 hu.2)
      (right_mem_Icc.2 ht)
    simp only [comp_apply, hτ0, h0, zero_sub] at h1
    rw [h1, hΘ.flow_flow_neg]
    rfl
  · intro hlim
    have := (mem_unstableIn_of_curve hc hWU hw (c := fun t => Θ t q) (σ := fun t => μ (Θ t q)) hW hU
      hZU hp (hμ.comp (hΘ.continuous_orbit q)).continuousOn
      (fun t _ => hμpos _ ((hΘ.mem_interior_iff t q).2 hq)) (hlim.eventually hμ1)
      (fun t _ => hv (Θ t q) ▸ (hΘ.isMIntegralCurve q t).hasMFDerivWithinAt)
      (fun t _ => Or.inr ((hΘ.mem_interior_iff t q).2 hq)) hlim).1
    rwa [hΘ.map_zero] at this

include hWU in
/-- The set into a point holds the points whose orbits tend to it. -/
theorem mem_stableIn_iff_tendsto (hW : IsClosed W) (hU : IsOpen U)
    (hZU : ∀ x ∈ U, x ∉ stableIn h X (e p)) (hp : p ∉ W) (hμ1 : ∀ᶠ r in 𝓝 p, μ r = 1)
    {q : M} (hq : (𝓡∂ 3).IsInteriorPoint q) :
    e q ∈ stableIn h X (e p) ↔ Tendsto (fun t => Θ t q) atTop (𝓝 p) := by
  have hn : ∀ r ∉ W, (show E3 from mfderiv (𝓡∂ 3) (𝓡 3) e r (-w r)) = -X (e r) := fun r hr =>
    (map_neg (mfderiv (𝓡∂ 3) (𝓡 3) e r) (w r)).trans (congrArg Neg.neg (hw r hr))
  rw [← unstableIn_neg h X (e p)] at hZU ⊢
  rw [mem_unstableIn_iff_tendsto (X := fun y => -X y) (w := fun r => -w r) hc hWU hn hΘ.neg
    (fun r => (congrArg Neg.neg (hv r)).trans (smul_neg _ _).symm) hμ hμpos hW hU hZU hp hμ1 hq]
  exact ⟨fun h' => (h'.comp tendsto_neg_atTop_atBot).congr fun t => by simp,
    fun h' => h'.comp tendsto_neg_atBot_atTop⟩

/-- A segment of an orbit of the side off the part lies on an orbit of the flow. -/
theorem exists_flow_eq_of_segment {γ' : ℝ → N} {a b : ℝ} [Nonempty M]
    (hγ : IsMIntegralCurveOn (I := 𝓡 3) γ' (fun y => X y) (uIcc a b))
    (hseg : ∀ t ∈ uIcc a b, 0 < h (γ' t) ∧ γ' t ∉ e '' W) {q : M} (hq : e q = γ' a) :
    ∃ t, e (Θ t q) = γ' b := by
  rcases eq_or_ne a b with rfl | hne
  · exact ⟨0, by rw [hΘ.map_zero, hq]⟩
  obtain ⟨c, hcw, hceq⟩ := exists_lift hc hw (uniqueDiffOn_convex (convex_uIcc a b)
    (by rw [uIcc, interior_Icc]; exact nonempty_Ioo.2 (inf_lt_sup.2 hne))).uniqueMDiffOn hγ
    (fun t ht => (hseg t ht).1) fun t ht => (hseg t ht).2
  rw [uIcc] at hcw hceq
  have hpos : ∀ t ∈ Icc (a ⊓ b) (a ⊔ b), 0 < μ (c t) := fun t ht => hμpos _ (hceq t ht).2.2
  obtain ⟨τ, hτ⟩ := exists_reparam_Icc (I := 𝓡∂ 3) (X := v) (c := c)
    (ρ := fun t => (μ (c t))⁻¹) inf_le_sup
    ((hμ.comp_continuousOn hcw.continuousOn).inv₀ fun t ht => (hpos t ht).ne')
    (fun t ht => inv_pos.2 (hpos t ht)) fun t ht => by
      rw [hv, show (μ (c t))⁻¹ • μ (c t) • w (c t) = w (c t) from
        inv_smul_smul₀ (hpos t ht).ne' (show E3 from w (c t))]
      exact hcw t ht
  have h1 := hΘ.eq_flow_of_Icc hτ (right_mem_Icc.2 (τ.symm.monotone inf_le_sup))
  simp only [comp_apply, OrderIso.apply_symm_apply] at h1
  set T := τ.symm (a ⊔ b) - τ.symm (a ⊓ b)
  rcases le_total a b with hab | hab
  · rw [inf_eq_left.2 hab, sup_eq_right.2 hab] at h1
    refine ⟨T, ?_⟩
    rw [hc.isEmbedding.injective (hq.trans (hceq a (by simp [hab])).1.symm), ← h1]
    exact (hceq b (by simp [hab])).1
  · rw [inf_eq_right.2 hab, sup_eq_left.2 hab] at h1
    refine ⟨-T, ?_⟩
    rw [hc.isEmbedding.injective (hq.trans (hceq a (by simp [hab])).1.symm), h1,
      hΘ.flow_neg_flow]
    exact (hceq b (by simp [hab])).1

end Flow

end FarFloer.Sutured.TautFlow

end
