/-
The operators of the curves of a pinching are near those of the limit curve.
-/
import Canon.Lemmas.BareCurves.Linear.Comparison
import Canon.Lemmas.BareCurves.Linear.Leibniz
import Canon.Lemmas.BareCurves.Linear.SmallTerms
import Canon.Lemmas.BareCurves.Neck.CommonPart
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.PinchedMaps

/-!
# The operators of the curves of a pinching

The operators of the curves of a pinching are near those of the limit curve with one more unknown,
the residue at the node, and one more equation, for the jump.

## Main result

* `BareCurves.Pinching.eventually_isPinchedAt`: the operators are near.
-/

open Filter FloerAnalysis.Orientation Manifold Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  {J' : ℝ → EndoField E X} {u : S → X} {I : S → E →L[ℝ] E} {v : ℝ → BareMap (range i)}
  (P : Pinching J' i u I v)

omit [IsManifold (𝓡 3) ∞ M] in
/-- Over the thin parts the operators are the operators of the bundle with the terms of order
zero. -/
private theorem bundleOperator_eq_zero {r : ℝ} (hr : IsNormalRotation (J' r) (v r).toFun (P.turn r))
    (hA : P.term r ∈ bundlePotentials (J' r) (v r).toFun fun p => -(P.turn r p).comp (P.turn r p))
    {w : (v r).carrier → E} (hw : IsSmoothAlong (v r).toFun w) {p : (v r).carrier} {t s : ℝ}
    (hts : s = 0 ∨ t = 1) (hc : bundleOperator (J' r) (v r).toFun
        (fun p => -(P.turn r p).comp (P.turn r p)) (P.term r) (fun q => P.turn r q (w q)) p =
      (P.turn r p).comp (bundleOperator (J' r) (v r).toFun
        (fun p => -(P.turn r p).comp (P.turn r p)) (P.term r) w p))
    (h0 : P.operator r t s w p = 0) : bundleOperator (J' r) (v r).toFun
      (fun p => -(P.turn r p).comp (P.turn r p)) (fun p => t • P.term r p) w p = 0 := by
  refine ContinuousLinearMap.ext fun a => ?_
  have h1 := (hr.2 p (linearisedEquation (J' r) (v r).toFun w p a)).2.1
  have h2 := (hr.2 p (linearisedEquation (J' r) (v r).toFun (fun q => P.turn r q (w q)) p a)).2.1
  have h3 := ((hA w hw).2 p a).1
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => P.turn r p (L a)) hc
  have h5 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L a) h0
  simp only [bundleOperator, Pinching.operator, normalOperator, add_apply, smul_apply, neg_apply,
    sub_apply, ContinuousLinearMap.comp_apply, map_add, map_neg, map_smul, h1, h2, zero_apply,
    neg_neg] at h3 h4 h5 ⊢
  rcases hts with rfl | rfl
  · linear_combination (norm := module) h5
  · linear_combination (norm := module) h5 + (s / 2) • (h4 - h3)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The operators over the common part, carried back. -/
private theorem symm_operator {r : ℝ} {K : Set S}
    (h : IsCommonPart (J' 0) (J' r) i u (v r).toFun K (P.map r) (P.inv r) (P.transport r)
      (P.transportInv r) I (P.turn r)) {p : S} (hp : p ∈ K) (hA : P.term r (P.map r p) = 0)
    {z : S → E} {w : (v r).carrier → E} {a b : EuclideanSpace ℝ (Fin 2)} {g g' : E}
    (hg : linearisedEquation (J' 0) u z p a + g =
      P.transportInv r p (linearisedEquation (J' r) (v r).toFun w (P.map r p) b))
    (hg' : linearisedEquation (J' 0) u (fun q => I q (z q)) p a + g' = P.transportInv r p
      (linearisedEquation (J' r) (v r).toFun (fun q => P.turn r q (w q)) (P.map r p) b))
    (t s : ℝ) : P.transportInv r p (P.operator r t s w (P.map r p) b) =
      normalOperator (J' 0) u I s z p a - (1 - s / 2) • I p (I p g) - (s / 2) • I p g' := by
  simp only [Pinching.operator, normalOperator, hA, add_apply, smul_apply, neg_apply, zero_apply,
    ContinuousLinearMap.comp_apply, map_add, map_neg, map_smul, h.symm_turn hp, ← hg, ← hg',
    ContinuousLinearMap.comp_zero, add_zero, smul_zero, sub_zero]
  module

variable [FiniteDimensional ℝ E]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Complex maps into the normal planes carry antilinear forms to forms with values there. -/
private theorem comp_mem_bundleForms {J : EndoField E X} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    {B : S → E →L[ℝ] E} (hB : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => B p (w p))
    (hB' : ∀ p e, -I p (I p (B p e)) = B p e ∧ B p (structureAt J (u p) e) =
      structureAt J (u p) (B p e)) {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hf : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ fun v : TangentBundle (𝓡∂ 2) S =>
      (⟨u v.1, f v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X))
    (hf' : ∀ p a, f p (turn a) = -structureAt J (u p) (f p a)) :
    (fun p => (B p).comp (f p)) ∈ bundleForms J u fun p => -(I p).comp (I p) := by
  refine ⟨contMDiff_field_apply hu hB (Bundle.contMDiff_proj _) hf, fun p a => ⟨(hB' p _).1, ?_⟩⟩
  rw [ContinuousLinearMap.comp_apply, hf', map_neg, (hB' p _).2]
  rfl

variable [CompactSpace S]

/-- Off the discs the equation along the curves of a pinching is the equation along the limit curve
up to a small form. -/
private theorem eventually_exists_form (hJ : IsSmoothFamily J' 0)
    (hu : IsBorderedCurve (J' 0) i u) (hI : IsNormalRotation (J' 0) u I)
    {U0 : Submodule ℝ (S → E)} (hU : (U0 : Set _) = normalSections u i I)
    {T0 : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hT : (T0 : Set _) = bundleForms (J' 0) u fun p => -(I p).comp (I p)) {W V : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : Realisation U0 T0 (pointForms S E) W V)
    (hsmall : ∀ {Θ : Type} [TopologicalSpace Θ] (τ₀ : Θ)
      (G : Θ → (S → E) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E), IsSmallTerm u τ₀ G →
        ∀ ε > 0, ∀ᶠ τ in 𝓝 τ₀, ∀ (w : U0) (f : T0), f.1 = G τ w.1 → ‖R.tgt f‖ ≤ ε * ‖R.emb w‖)
    {χ : S → ℝ} (hχ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ χ) (hχP : tsupport χ ⊆ P.discᶜ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] 0, ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ normalSections (v r).toFun i (P.turn r),
      ∀ z : U0, (∀ p ∉ P.disc, z.1 p = P.transportInv r p (w (P.map r p))) →
        ∀ g : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E, (∀ p ∉ P.disc, ∀ a b,
          P.transport r p (curveDeriv u p a) = curveDeriv (v r).toFun (P.map r p) b →
            P.operator r t s w (P.map r p) b = P.transport r p (g p a)) →
        ∃ f : T0, ‖R.tgt f‖ ≤ ε * ‖R.emb z‖ ∧
          ∀ p, f.1 p = χ p • (g p - normalOperator (J' 0) u I s z.1 p) := by
  have hK : tsupport χ ⊆ (interior P.disc)ᶜ := hχP.trans (compl_subset_compl.2 interior_subset)
  obtain ⟨O, hO, Γ, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    (P.isTransport.mono hK).exists_forall_linearisedEquation hJ
      (by rwa [P.path_zero]) (isClosed_tsupport χ) fun p hp =>
        P.isTransport.eventually_contMDiffAt (by rw [P.path_zero]; exact hu.contMDiff) (hK hp)
  rw [P.path_zero] at h1 h2 h3 h4 h5 h6 h7 h8
  have hΓ : IsSmallTerm u (⟨0, mem_of_mem_nhds hO⟩ : O) fun τ => Γ τ :=
    ⟨fun τ => h1 τ τ.2, fun τ => h2 τ τ.2, fun τ => h3 τ τ.2, fun w hw =>
      (h6 w hw).comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        fun q => ⟨q.1.2, trivial⟩, h7⟩
  have hB₁ (w) (hw : IsSmoothAlong u w) :
      IsSmoothAlong u fun p => ((-χ p) • (I p).comp (I p)) (w p) :=
    isSmoothAlong_smul hχ.neg (hI.1 _ (hI.1 w hw))
  have hB₂ (w) (hw : IsSmoothAlong u w) : IsSmoothAlong u fun p => (χ p • I p) (w p) :=
    isSmoothAlong_smul hχ (hI.1 w hw)
  have h9 {Q : O → Prop} (hQ : ∀ᶠ τ in 𝓝 ⟨0, mem_of_mem_nhds hO⟩, Q τ) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ hr : r ∈ O, Q ⟨r, hr⟩ := nhdsWithin_le_nhds (by
    rw [← map_nhds_subtype_coe_eq_nhds (mem_of_mem_nhds hO) hO]
    exact eventually_map.2 (hQ.mono fun τ hτ => ⟨τ.2, hτ⟩))
  filter_upwards [h9 (hsmall _ _ (hΓ.comp hu.contMDiff hB₁ (C := fun _ => .id ℝ E)
      fun w hw => hw) (ε / 2) (half_pos hε)),
    h9 (hsmall _ _ (hΓ.comp hu.contMDiff hB₂ hI.1) (ε / 2) (half_pos hε)),
    P.eventually_isCommonPart, P.isBorderedCurve, P.isBoundaryRotation, P.term_map,
    P.contMDiffAt_map] with r ⟨hr, h10⟩ ⟨_, h11⟩ h12 h13 h14 h15 h16 t s hs w hw z hz g hg
  have hz' : z.1 ∈ normalSections u i I := hU ▸ z.2
  have hr₁ : ∀ᶠ p in 𝓝ˢ (tsupport χ), (v r).toFun (P.map r p) = P.path r p :=
    eventually_nhdsSet_iff_forall.2 fun p hp => (h16 p (hK hp)).2.2.1.mono fun q hq => hq.2.1
  have hr₂ : P.discᶜ ∈ 𝓝ˢ (tsupport χ) := P.isClosed_disc.isOpen_compl.mem_nhdsSet.2 hχP
  have hr₃ {q} (hq : q ∉ P.disc) : w (P.map r q) = P.transport r q (z.1 q) := by
    rw [hz q hq, (h12.symm_apply q (fun h => hq (interior_subset h)) _).2]
  -- the equation over the common part
  have h17 (p) (hp : p ∈ tsupport χ) (a) : g p a - normalOperator (J' 0) u I s z.1 p a =
      -(1 - s / 2) • I p (I p (Γ r z.1 p a)) -
        (s / 2) • I p (Γ r (fun q => I q (z.1 q)) p a) := by
    obtain ⟨b, hb⟩ := h12.map_curveDeriv p (hK hp) a
    have h18 := symm_operator P h12 (hK hp) (h15 p (hK hp))
      (h8 r hr (P.map r) h13.contMDiff h13.isHolomorphic (fun q hq => (h16 q (hK hq)).1) hr₁ z.1 w
        hz'.1 hw.1 (mem_of_superset hr₂ fun q hq => hr₃ hq) p hp a b hb.symm)
      (h8 r hr (P.map r) h13.contMDiff h13.isHolomorphic (fun q hq => (h16 q (hK hq)).1) hr₁
        (fun q => I q (z.1 q)) (fun q => P.turn r q (w q)) (hI.1 _ hz'.1) (h14.1.1 _ hw.1)
        (mem_of_superset hr₂ fun q hq => ?_) p hp a b hb.symm) t s
    · rw [hg p (hχP hp) a b hb, (h12.symm_apply p (hK hp) _).1] at h18
      rw [h18]
      module
    · change P.turn r _ (w (P.map r q)) = _
      rw [hr₃ hq, h12.turn_map q fun h => hq (interior_subset h)]
  have hI3 (p e) := (hI.2 p e).2.1
  have hIJ (p e) := (hI.2 p e).2.2
  have hT' (f) (hf : f ∈ bundleForms (J' 0) u fun p => -(I p).comp (I p)) : f ∈ T0 := by
    rwa [← SetLike.mem_coe, hT]
  let f₁ : T0 := ⟨fun p => ((-χ p) • (I p).comp (I p)).comp (Γ r z.1 p), hT' _
    (comp_mem_bundleForms hu.contMDiff hB₁ (fun p e => by simp [hI3, hIJ]) (h4 r hr _ hz'.1)
      fun p a => h5 r hr _ p a hz'.1)⟩
  let f₂ : T0 := ⟨fun p => (χ p • I p).comp (Γ r (fun q => I q (z.1 q)) p), hT' _
    (comp_mem_bundleForms hu.contMDiff hB₂ (fun p e => by simp [hI3, hIJ])
      (h4 r hr _ (hI.1 _ hz'.1)) fun p a => h5 r hr _ p a (hI.1 _ hz'.1))⟩
  refine ⟨(1 - s / 2) • f₁ - (s / 2) • f₂, ?_, fun p => ContinuousLinearMap.ext fun a => ?_⟩
  · have h18 := h10 z f₁ rfl
    have h19 := h11 z f₂ rfl
    rw [map_sub, map_smul, map_smul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]),
      Real.norm_of_nonneg (by linarith [hs.1])]
    nlinarith [hs.1, hs.2, norm_nonneg (R.emb z), norm_nonneg (R.tgt f₁), norm_nonneg (R.tgt f₂)]
  · change (1 - s / 2) • ((-χ p) • I p (I p (Γ r z.1 p a))) -
      (s / 2) • (χ p • I p (Γ r (fun q => I q (z.1 q)) p a)) =
        χ p • (g p a - normalOperator (J' 0) u I s z.1 p a)
    by_cases hp : p ∈ tsupport χ
    · rw [h17 p hp]
      module
    · simp [image_eq_zero_of_notMem_tsupport hp]

/-- **The operators of the curves of a pinching** are near those of the limit curve with one more
unknown and one more equation.  The hypotheses on the spaces `W` and `V` are the properties of the
realisation of the operators along the limit curve. -/
theorem Pinching.eventually_isPinchedAt (hJ : IsSmoothFamily J' 0) (hu : IsBorderedCurve (J' 0) i u)
    (hI : IsBoundaryRotation (J' 0) i u I) {U0 : Submodule ℝ (S → E)}
    {T0 : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hU : (U0 : Set _) = normalSections u i I)
    (hT : (T0 : Set _) = bundleForms (J' 0) u fun p => -(I p).comp (I p)) {W V : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : Realisation U0 T0 (pointForms S E) W V)
    {L : bundlePotentials (J' 0) u (fun p => -(I p).comp (I p)) → W →L[ℝ] V}
    (hL : ∀ A, R.Realises (bundleOperator (J' 0) u (fun p => -(I p).comp (I p)) A.1) (L A))
    (htgt : ∀ {Θ : Type} [TopologicalSpace Θ] (f : Θ → T0),
      (Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S =>
        (⟨u q.2.1, (f q.1).1 q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) →
          Continuous fun τ => R.tgt (f τ))
    (hunif : ∀ l : S → E →L[ℝ] ℝ, (∀ w, IsSmoothAlong u w → Continuous fun p => l p (w p)) →
      ∃ C, ∀ (w : U0) p, |l p (w.1 p)| ≤ C * ‖R.emb w‖)
    (hsmall : ∀ {Θ : Type} [TopologicalSpace Θ] (τ₀ : Θ)
      (G : Θ → (S → E) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      (∀ τ w w', IsSmoothAlong u w → IsSmoothAlong u w' → G τ (w + w') = G τ w + G τ w') →
      (∀ τ (c : ℝ) w, IsSmoothAlong u w → G τ (c • w) = c • G τ w) →
      (∀ τ w p, IsSmoothAlong u w → w p = 0 → alongDeriv u w p = 0 → G τ w p = 0) →
      (∀ w, IsSmoothAlong u w → Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S =>
        (⟨u q.2.1, G q.1 w q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) →
      (∀ w, IsSmoothAlong u w → G τ₀ w = 0) → ∀ ε > 0, ∀ᶠ τ in 𝓝 τ₀, ∀ (w : U0) (f : T0),
        f.1 = G τ w.1 → ‖R.tgt f‖ ≤ ε * ‖R.emb w‖)
    {A : ℝ → bundlePotentials (J' 0) u fun p => -(I p).comp (I p)}
    (hA : ∀ s, ∀ w ∈ normalSections u i I, normalOperator (J' 0) u I s w =
      bundleOperator (J' 0) u (fun p => -(I p).comp (I p)) (A s).1 w)
    {m : W →L[ℝ] ℝ} (hm : ∀ z : U0, m (R.emb z) = P.jump z.1) {χ : T0} (hχ : χ.1 = P.pole)
    {F : Finset T0} (hF : ∀ f ∈ F, ∀ p ∈ P.largeDisc, f.1 p = 0) {G : Finset ((S → E) → ℝ)}
    (hG : ∀ q ∈ G, ∃ p ∉ P.largeDisc, ∃ a : E →L[ℝ] ℝ, q = fun w => a (w p)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] 0, ∃ (Ψ : (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) →
        (v r).carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)
      (Θ : ((S → E) → ℝ) → ((v r).carrier → E) → ℝ),
      (∀ f ∈ F, Ψ f.1 ∈ bundleForms (J' r) (v r).toFun (fun p => -(P.turn r p).comp (P.turn r p)) ∧
        Ψ (fun p => (I p).comp (f.1 p)) = fun p => (P.turn r p).comp (Ψ f.1 p)) ∧
      (∀ q ∈ G, Θ q ∈ pointForms (v r).carrier E ∧ ∀ q' ∈ G,
        (∀ z ∈ normalSections u i I, q (fun p => I p (z p)) = -q' z) →
          ∀ w ∈ normalSections (v r).toFun i (P.turn r),
            Θ q (fun p => P.turn r p (w p)) = -Θ q' w) ∧
      ∀ U0' : Submodule ℝ ((v r).carrier → E),
        (U0' : Set _) = normalSections (v r).toFun i (P.turn r) →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, s = 0 ∨ t = 1 →
          IsPinchedAt R (L (A s)) F G ε (R.tgt χ) m (t * P.ratio r) (P.operator r t s) U0' Ψ Θ
            (P.residue r) := by
  obtain ⟨k, n, η, l, C, hη, hl, hsplit⟩ := P.splits
  obtain ⟨ζ, hζ, hζs, hζ1⟩ := exists_contMDiff_cutoff (I := 𝓡∂ 2)
    (isOpen_interior.isClosed_compl : IsClosed (interior P.largeDisc)ᶜ)
    P.isClosed_disc.isOpen_compl (compl_subset_compl.2 P.disc_subset)
  choose B hB using fun j => hunif (l j) (hl j)
  have hT' {f} : f ∈ T0 ↔ f ∈ bundleForms (J' 0) u fun p => -(I p).comp (I p) := by
    rw [← SetLike.mem_coe, hT]
  obtain ⟨C₂, hC₂⟩ := exists_norm_tgt_le hu.contMDiff.continuous
    (fun f hf => (hT'.1 hf).1.continuous) htgt (fun j => hT'.2 (hη j).1)
  set C₁ := ∑ j, |B j|
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun j _ => abs_nonneg _
  set ε₁ := ε / (2 * ((C₁ + 1) * (|C₂| + 1))) with hε₁
  filter_upwards [hsplit ε₁ (by positivity), eventually_exists_form P hJ hu hI.1 hU hT R
      (fun τ₀ G hG => hsmall τ₀ G hG.1 hG.2 hG.3 hG.4 hG.5) hζ hζs (half_pos hε),
    P.eventually_isCommonPart, P.isBorderedCurve, P.isBoundaryRotation, P.term_mem, P.commute,
    P.tendsto_ratio.eventually_ge_atTop 0] with r h1 h2 h3 h4 h5 h6 h7 h8
  have hD : P.largeDiscᶜ ⊆ P.discᶜ := compl_subset_compl.2 (P.disc_subset.trans interior_subset)
  have hK : P.discᶜ ⊆ (interior P.disc)ᶜ := compl_subset_compl.2 interior_subset
  have hF' (f) (hf : f ∈ F) (p) (hp : p ∉ P.largeDiscᶜ) : f.1 p = 0 := hF f hf p (not_not.1 hp)
  refine ⟨carryForm u (v r).toFun (P.map r) (P.inv r) (P.transport r) (P.transportInv r)
    P.largeDiscᶜ, fun q w => q fun p => P.transportInv r p (w (P.map r p)), fun f hf => ⟨?_, ?_⟩,
    fun q hq => ⟨?_, fun q' hq' hqq w hw => ?_⟩, fun U0' hU' t ht s hs hts w hw c hc => ?_⟩
  · refine h3.carryForm_mem hu.injective (hF' f hf) hu.contMDiff h4.contMDiff h4.injective
      hu.isHolomorphic h4.isHolomorphic ?_ (hT'.1 f.2)
    rw [closure_compl, interior_compl]
    exact compl_subset_compl.2 ((closure_minimal interior_subset P.isClosed_disc).trans
      P.disc_subset)
  · exact h3.carryForm_comp (hD.trans hK)
  · obtain ⟨p, hp, a, rfl⟩ := hG q hq
    exact ⟨P.map r p, a.comp (P.transportInv r p), rfl⟩
  · obtain ⟨p, hp, a, rfl⟩ := hG q hq
    obtain ⟨p', hp', a', rfl⟩ := hG q' hq'
    have h9 := hqq _ (h3.smul_mem_normalSections hu hw hζ (hζs.trans hK))
    have h10 (p) (hp : p ∉ P.largeDisc) : ζ p = 1 :=
      hζ1.self_of_nhdsSet p fun h => hp (interior_subset h)
    beta_reduce at h9 ⊢
    rw [h10 p hp, h10 p' hp', one_smul, one_smul] at h9
    rw [← h9, h3.symm_turn (hK (hD hp))]
  have hw' : w ∈ normalSections (v r).toFun i (P.turn r) := hU' ▸ hw
  -- the section over the discs
  obtain ⟨z, hz, x, a, hz1, hz2, hz3, hz4⟩ := h1 t ht w hw' fun p hp =>
    bundleOperator_eq_zero P h5.1 h6 hw'.1 hts (h7 w hw' p hp) (by
      rw [hc]
      simp [carryForm, hp])
  let z' : U0 := ⟨z, by rwa [← SetLike.mem_coe, hU]⟩
  obtain ⟨ha, -, hj, hres⟩ := hz4 (C₁ * ‖R.emb z'‖) fun j p _ => (hB j z' p).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun j => |B j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j))) (norm_nonneg _))
  obtain ⟨f, hf1, hf2⟩ := h2 t s hs w hw' z' hz1 (fun p => ∑ f ∈ F, c f • f.1 p)
    fun p hp a b hab => by
      rw [hc]
      simp only [Finset.sum_apply, Pi.smul_apply, sum_apply, smul_apply, map_sum, map_smul]
      exact Finset.sum_congr rfl fun f hf =>
        congrArg (c f • ·) (h3.carryForm_apply hu.injective (hF' f hf) (hK hp) hab)
  let Φ : T0 := ⟨_, (hL (A s)).mapsTo z'⟩ + x • χ - ∑ f ∈ F, c f • f
  have h9 : R.tgt Φ = L (A s) (R.emb z') + x • R.tgt χ - ∑ f ∈ F, c f • R.tgt f := by
    simp [Φ, map_sum, (hL (A s)).comm]
  have h10 (p) : (Φ + f).1 p = ∑ j, a j p • η j p := by
    have h11 : (Φ + f).1 p = normalOperator (J' 0) u I s z p + x • P.pole p -
        ∑ f ∈ F, c f • f.1 p + ζ p • (∑ f ∈ F, c f • f.1 p - normalOperator (J' 0) u I s z p) := by
      rw [← hf2, hA s z hz, ← hχ]
      simp [Φ, z']
    rw [h11]
    by_cases hp : p ∈ P.largeDisc
    · have h12 : normalOperator (J' 0) u I s z p = normalOperator (J' 0) u I 0 z p := by
        have h13 := P.normalOperator_one z hz p hp
        refine ContinuousLinearMap.ext fun b => ?_
        replace h13 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L b) h13
        simp only [normalOperator, add_apply, smul_apply, neg_apply, map_add, map_smul,
          ContinuousLinearMap.comp_apply] at h13 ⊢
        linear_combination (norm := module) s • h13
      have h14 : ∑ f ∈ F, c f • f.1 p = 0 :=
        Finset.sum_eq_zero fun f hf => by rw [hF f hf p hp, smul_zero]
      have h15 : ζ p • normalOperator (J' 0) u I 0 z p = 0 := by
        by_cases hp' : p ∈ P.disc
        · rw [image_eq_zero_of_notMem_tsupport fun h => hζs h hp', zero_smul]
        · have h16 := hz2 p hp
          simp only [P.pole_mem.2 p hp', fun j => (hη j).2 p hp', smul_zero, add_zero,
            Finset.sum_const_zero] at h16
          rw [h16, smul_zero]
      rw [h12, hz2 p hp, h14, sub_zero, zero_sub, smul_neg, h15, neg_zero, add_zero]
    · have h12 : ζ p = 1 := hζ1.self_of_nhdsSet p fun h => hp (interior_subset h)
      simp [h12, P.pole_mem.2 p (hD hp), fun j => (hη j).2 p (hD hp)]
  have h11 := hC₂ a (ε₁ * (C₁ * ‖R.emb z'‖)) (by positivity) ha (Φ + f) h10
  -- the estimates
  have h12 : ε₁ * ((C₁ + 1) * (|C₂| + 1)) = ε / 2 := by
    rw [hε₁]
    field_simp
  have h13 : ε₁ * C₁ ≤ ε / 2 := by
    rw [← h12]
    gcongr
    nlinarith [abs_nonneg C₂]
  have h14 : C₂ * (ε₁ * C₁) ≤ ε / 2 := by
    rw [← h12, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_right (le_abs_self C₂) hC₁, abs_nonneg C₂]
  have h15 : ‖R.emb z'‖ ≤ ‖R.emb z'‖ + |x| + ∑ f ∈ F, |c f| := by
    have := Finset.sum_nonneg fun f (_ : f ∈ F) => abs_nonneg (c f)
    linarith [abs_nonneg x]
  have h16 : ε₁ * (C₁ * ‖R.emb z'‖) ≤ ε * ‖R.emb z'‖ := by
    rw [← mul_assoc]
    gcongr
    linarith
  refine ⟨z', x, ?_, ?_, ?_, fun q hq => ?_, fun hz0 _ _ => hz3 (congrArg Subtype.val hz0)⟩
  · rw [← h9, ← add_sub_cancel_right (R.tgt Φ) (R.tgt f), ← map_add]
    refine (norm_sub_le _ _).trans ((add_le_add h11 hf1).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left h15 hε.le)))
    rw [← mul_assoc ε₁, ← mul_assoc C₂]
    nlinarith [norm_nonneg (R.emb z')]
  · have h17 : 0 ≤ t * P.ratio r := mul_nonneg ht.1 h8
    rw [hm, mul_right_comm ε]
    exact hj.trans ((mul_right_comm _ _ _).trans_le
      (mul_le_mul_of_nonneg_right (h16.trans (mul_le_mul_of_nonneg_left h15 hε.le)) (by linarith)))
  · exact hres.trans (h16.trans (mul_le_mul_of_nonneg_left h15 hε.le))
  · obtain ⟨p, hp, b, rfl⟩ := hG q hq
    beta_reduce
    rw [← hz1 p (hD hp), sub_self, abs_zero]
    exact mul_nonneg hε.le ((norm_nonneg _).trans h15)

end BareCurves

end
