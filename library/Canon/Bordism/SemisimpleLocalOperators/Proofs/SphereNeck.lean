/-
Closed manifolds with a neck between two given bordisms.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.Drawn
import Canon.Lemmas.Bordism.GluingDomains
import Canon.Lemmas.BordismPresentation.Generation.Translation.Surface
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.SupportedExtension

/-!
# Necks

Two bordisms `V : M → N` and `U : N → P` with empty outer ends `M` and `P` form a closed manifold,
in which the seam `N` has a bicollar.  Parametrised by the whole line and drawn out, this is a neck
between the two.

## Main definitions

* `RefinedNotions.IsNeck K β V U`: the closed manifold `K` consists of `V`, the neck `β` and `U`.

## Main results

* `RefinedNotions.exists_seamBand`: the bicollar of the seam, as a band over the line.
* `RefinedNotions.exists_slide`: a band may be slid along itself.
* `RefinedNotions.exists_isNeck`: two bordisms with empty outer ends have a neck between them.
* `RefinedNotions.IsNeck.reverse`: the neck seen from the other side.
-/

open Set Function Filter Topology BordismB BordismB.HandleCalculus.RoundAlgebra
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {V : BordismB M N} {U : BordismB N P}
  {X : BordismB M P} {j₁ : V.carrier → X.carrier} {j₂ : U.carrier → X.carrier}

/-- The part of the bicollar of a gluing near the seam, as a band over the whole line. -/
theorem exists_seamBand (h : IsGluing V U X j₁ j₂) :
    ∃ β : ℝ × N.carrier → X.carrier,
      IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β ∧ Injective β ∧
      (∀ p, (Manifold.lineOrientation.prod N.orientation).PreservesAt X.orientation β p) ∧
      (∀ y, β (0, y) = j₁ (V.outEnd y)) ∧ (∀ p, β p ∈ range j₁ ↔ p.1 ≤ 0) ∧
      ∀ p, β p ∈ range j₂ ↔ 0 ≤ p.1 := by
  set B := bicollar V U j₁ j₂ with hB
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set N.carrier),
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ B (t, y) ∧
        (Manifold.lineOrientation.prod N.orientation).PreservesAt X.orientation B (t, y) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have h1 := h.isLocalDiffeomorphAt_bicollar y
    refine Filter.Eventually.and ?_ ((h.preservesAt_bicollar y).eventually
      (h1.contMDiffAt.of_le (by simp)))
    obtain ⟨Φ, hΦ, hΦe⟩ := h1
    filter_upwards [Φ.open_source.mem_nhds hΦ] with z hz
    exact ⟨Φ, hz, hΦe⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  let τ : ℝ → ℝ := fun t => 4 * ε * squash t
  have hτ : ∀ t, dist (τ t) 0 < ε := fun t => by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (by positivity)]
    nlinarith [abs_squash_lt t]
  have hτd : ∀ t, HasDerivAt τ (4 * ε * (1 / (1 + t ^ 2) / 8)) t := fun t =>
    (hasDerivAt_squash t).const_mul _
  have hτp : ∀ t : ℝ, 0 < 4 * ε * (1 / (1 + t ^ 2) / 8) := fun t => by positivity
  have hτs : ContDiff ℝ ∞ τ := contDiff_const.mul contDiff_squash
  have hle : ∀ {t}, τ t ≤ 0 ↔ t ≤ 0 := fun {t} => by
    rw [← squash_nonpos_iff (t := t)]
    exact ⟨fun h => by by_contra hc; push Not at hc; nlinarith [mul_pos (mul_pos four_pos hε) hc],
      fun h => mul_nonpos_of_nonneg_of_nonpos (by positivity) h⟩
  have hge : ∀ {t}, 0 ≤ τ t ↔ 0 ≤ t := fun {t} => by
    rw [← squash_nonneg_iff (t := t)]
    exact ⟨fun h => by
        by_contra hc
        push Not at hc
        nlinarith [mul_neg_of_pos_of_neg (mul_pos four_pos hε) hc],
      fun h => mul_nonneg (by positivity) h⟩
  have hk : ∀ {s t : ℝ} {x y : N.carrier}, 0 ≤ s → 0 ≤ t →
      (Manifold.halfLineMk s, x) = (Manifold.halfLineMk t, y) → s = t ∧ x = y :=
    fun hs ht e => ⟨(Manifold.halfLineCoord_mk_of_nonneg hs).symm.trans
      ((congrArg Manifold.halfLineCoord (Prod.ext_iff.1 e).1).trans
        (Manifold.halfLineCoord_mk_of_nonneg ht)), (Prod.ext_iff.1 e).2⟩
  have hcross : ∀ {p : ℝ × N.carrier} {w₁ w₂}, j₁ w₁ = j₂ w₂ →
      (0 ≤ p.1 → w₂ = U.inCollar (Manifold.halfLineMk p.1, p.2) → p.1 = 0) ∧
      (p.1 ≤ 0 → w₁ = V.outCollar (Manifold.halfLineMk (-p.1), p.2) → p.1 = 0) :=
      fun {p w₁ w₂} e => by
    obtain ⟨y, rfl, rfl⟩ := (h.eq_iff _ _).1 e
    exact ⟨fun h0 e' => (hk le_rfl h0 (U.injective_inCollar e')).1.symm,
      fun h0 e' => neg_eq_zero.1 (hk le_rfl (neg_nonneg.2 h0) (V.injective_outCollar e')).1.symm⟩
  have hl : ∀ p, B p ∈ range j₁ ↔ p.1 ≤ 0 := fun p => by
    refine ⟨fun ⟨w, hw⟩ => ?_, fun hp => ⟨_, (IsGluing.bicollar_of_nonpos hp p.2).symm⟩⟩
    by_contra hc
    push Not at hc
    exact hc.ne' ((hcross (p := p) (hw.trans (h.bicollar_of_nonneg hc.le p.2))).1 hc.le rfl)
  have hr : ∀ p, B p ∈ range j₂ ↔ 0 ≤ p.1 := fun p => by
    refine ⟨fun ⟨w, hw⟩ => ?_, fun hp => ⟨_, (h.bicollar_of_nonneg hp p.2).symm⟩⟩
    by_contra hc
    push Not at hc
    exact hc.ne ((hcross (p := p)
      ((IsGluing.bicollar_of_nonpos hc.le p.2).symm.trans hw.symm)).2 hc.le rfl)
  have hBi : Injective B := fun p q e => by
    rcases le_total p.1 0 with hp | hp
    · have hq := (hl q).1 (e ▸ (hl p).2 hp)
      have e' := h.injective_left ((IsGluing.bicollar_of_nonpos hp p.2).symm.trans
        (e.trans (IsGluing.bicollar_of_nonpos hq q.2)))
      obtain ⟨h1, h2⟩ := hk (neg_nonneg.2 hp) (neg_nonneg.2 hq) (V.injective_outCollar e')
      exact Prod.ext (neg_injective h1) h2
    · have hq := (hr q).1 (e ▸ (hr p).2 hp)
      have e' := h.injective_right ((h.bicollar_of_nonneg hp p.2).symm.trans
        (e.trans (h.bicollar_of_nonneg hq q.2)))
      obtain ⟨h1, h2⟩ := hk hp hq (U.injective_inCollar e')
      exact Prod.ext h1 h2
  have hid : ∀ p : ℝ × N.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m))
      (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ (Prod.map τ (id : N.carrier → N.carrier)) p :=
    fun p => IsLocalDiffeomorphAt.prodMap
    (RoundModel.lineMap_spec hτs (hτd p.1) (hτp p.1).ne')
    ((Diffeomorph.refl (𝓡 m) _ ∞).isLocalDiffeomorph p.2)
  refine ⟨B ∘ Prod.map τ id, fun p => (hid p).comp _ _ (hball (hτ p.1) p.2 (mem_univ _)).1,
    hBi.comp (Injective.prodMap (fun a b e => injective_squash
      (mul_left_cancel₀ (by positivity : (4 * ε : ℝ) ≠ 0) e)) injective_id), fun p => ?_,
    fun y => ?_, fun p => (hl _).trans hle, fun p => (hr _).trans hge⟩
  · exact Manifold.Orientation.PreservesAt.comp (hball (hτ p.1) p.2 (mem_univ _)).2
      (Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hτd p.1) (hτp p.1) _)
        (N.orientation.preservesAt_id p.2) (hτd p.1).differentiableAt.mdifferentiableAt
        mdifferentiableAt_id)
      ((hball (hτ p.1) p.2 (mem_univ _)).1.mdifferentiableAt (by simp))
      ((hid p).mdifferentiableAt (by simp))
  · show B (τ 0, y) = _
    have h0 : τ 0 = 0 := by simp [τ, squash]
    rw [h0, hB, IsGluing.bicollar_of_nonpos le_rfl, neg_zero]
    rfl

/-- A band may be slid along itself by a unit of length, keeping the points off the band. -/
theorem exists_slide [Nonempty N.carrier] {K : ClosedOrientedManifold (m + 1)}
    {β : ℝ × N.carrier → K.carrier}
    (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞ β) (hi : Injective β)
    (ho : ∀ p, (Manifold.lineOrientation.prod N.orientation).PreservesAt K.orientation β p) :
    ∃ (φ : ℝ ≃ ℝ) (Φ : K.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ K.carrier),
      StrictMono φ ∧ φ 0 = 1 ∧ (∀ p, Φ (β p) = β (φ p.1, p.2)) ∧ (∀ x ∉ range β, Φ x = x) ∧
      K.orientation.Preserves K.orientation Φ := by
  obtain ⟨φ, h01, hφo, C, hC, -, hφC⟩ := Manifold.exists_diffeomorph_apply_eq_compactlySupported
    (I := 𝓘(ℝ, ℝ)) (M := ℝ) isOpen_univ isPreconnected_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
  have hmono : StrictMono φ := by
    rcases φ.continuous.strictMono_of_inj φ.injective with h | h
    · exact h
    obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : ℝ)
    have hout : ∀ t, R < |t| → φ t = t := fun t ht => hφC t fun hc => by
      have := hR hc
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      linarith
    have h1 := hout (|R| + 1) (by rw [abs_of_pos (by positivity)]; linarith [le_abs_self R])
    have h2 := hout (|R| + 2) (by rw [abs_of_pos (by positivity)]; linarith [le_abs_self R])
    have h3 := h (show |R| + 1 < |R| + 2 by linarith)
    rw [h1, h2] at h3
    linarith
  let g : (ℝ × N.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 m), 𝓘(ℝ, ℝ).prod (𝓡 m)⟯ (ℝ × N.carrier) :=
    φ.prodCongr (Diffeomorph.refl (𝓡 m) N.carrier ∞)
  obtain ⟨Φ, -, hΦ, -, hout⟩ := Manifold.exists_diffeomorph_family_extend (P := ℝ)
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hβ.contMDiff.continuous hi hβ.isOpenMap)
    hβ.contMDiff (fun p => ((hβ p).mfderivToContinuousLinearEquiv (by simp)).bijective)
    (g := fun _ => g) (g.contMDiff.comp contMDiff_snd) (fun _ => g.bijective)
    (fun _ p => ((g.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).bijective)
    (hC.prod isCompact_univ) fun _ p hp => Prod.ext (hφC _ fun hc => hp ⟨hc, mem_univ _⟩) rfl
  refine ⟨φ.toEquiv, Φ 0, hmono, h01, hΦ 0,
    fun x hx => hout 0 x fun h => hx (image_subset_range _ _ h), ?_⟩
  refine Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun x => ?_
  by_cases hx : x ∈ range β
  · obtain ⟨p, rfl⟩ := hx
    refine Manifold.Orientation.PreservesAt.of_comp_right (j := β) (w := p) (ψ := Φ 0) (ho p) ?_
      ((Φ 0).contMDiff.mdifferentiableAt (by simp)) ((hβ p).mdifferentiableAt (by simp))
    rw [show Φ 0 ∘ β = β ∘ g from funext (hΦ 0)]
    exact Manifold.Orientation.PreservesAt.comp (ho _)
      (Manifold.Orientation.PreservesAt.prodMap (hφo _ _) (N.orientation.preservesAt_id p.2)
        (φ.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_id)
      ((hβ _).mdifferentiableAt (by simp)) (g.contMDiff.mdifferentiableAt (by simp))
  · refine (K.orientation.preservesAt_id x).congr_of_eventuallyEq ?_
    have hcl : IsClosed (β '' (C ×ˢ univ)) :=
      ((hC.prod isCompact_univ).image hβ.contMDiff.continuous).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)] with z hz
    exact (hout 0 z hz).symm

/-- The closed manifold `K` consists of the bordism `V`, a neck `β` and the bordism `U`: they are
drawn over disjoint subsets of it, which meet the band `β` in the heights below `-4` and above `4`
and cover its complement. -/
def IsNeck (K : ClosedOrientedManifold (m + 1)) (β : ℝ × N.carrier → K.carrier)
    (V : BordismB M N) (U : BordismB N P) : Prop :=
  (IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞ β ∧ Injective β ∧
    ∀ p, (Manifold.lineOrientation.prod N.orientation).PreservesAt K.orientation β p) ∧
  ∃ (S T : Set K.carrier) (a : M.carrier → K.carrier) (b : P.carrier → K.carrier),
    IsDrawn K.orientation V S a (fun y => β (-4, y)) ∧
    IsDrawn K.orientation U T (fun y => β (4, y)) b ∧
    (∀ p, β p ∈ S ↔ p.1 ≤ -4) ∧ (∀ p, β p ∈ T ↔ 4 ≤ p.1) ∧ Disjoint S T ∧
    S ∪ T ∪ range β = univ

/-- A drawing of a bordism draws its reverse for the opposite orientation. -/
theorem isDrawn_reverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X} {W : BordismB M N}
    {S : Set X} {a : M.carrier → X} {b : N.carrier → X} (h : IsDrawn o W S a b) :
    IsDrawn (-o) W.reverse S b a := by
  obtain ⟨ι, ⟨h1, h2, h3, h4⟩, hr, ha, hb⟩ := h
  exact ⟨ι, ⟨h1, h2, h3, fun w => (h4 w).neg⟩, hr, hb, ha⟩

/-- A drawing of the reverse of a bordism draws the bordism for the opposite orientation. -/
theorem isDrawn_of_reverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X} {W : BordismB M N}
    {S : Set X} {a : M.carrier → X} {b : N.carrier → X} (h : IsDrawn o W.reverse S b a) :
    IsDrawn (-o) W S a b := by
  obtain ⟨ι, ⟨h1, h2, h3, h4⟩, hr, hb, ha⟩ := h
  exact ⟨ι, ⟨h1, h2, h3, fun w => Manifold.Orientation.preservesAt_neg_left_iff.1 (h4 w)⟩, hr, ha,
    hb⟩

/-- **The neck seen from the other side.** -/
theorem IsNeck.reverse {K : ClosedOrientedManifold (m + 1)} {β : ℝ × N.carrier → K.carrier}
    {V : BordismB M N} {U : BordismB P N} (h : IsNeck K β V U.reverse) :
    IsNeck K.reverse (fun p : ℝ × N.carrier => β (-p.1, p.2)) U V.reverse := by
  obtain ⟨⟨hd, hi, ho⟩, S, T, a, b, hV, hU, hS, hT, hdis, hcov⟩ := h
  have hneg : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (Prod.map Neg.neg id : ℝ × N.carrier → ℝ × N.carrier) :=
    ((Diffeomorph.mk (_root_.Equiv.neg ℝ) contDiff_neg.contMDiff contDiff_neg.contMDiff).prodCongr
      (Diffeomorph.refl (𝓡 m) N.carrier ∞)).isLocalDiffeomorph
  have hn : ∀ p : ℝ × N.carrier, (Manifold.lineOrientation.prod N.orientation).PreservesAt
      (-(Manifold.lineOrientation.prod N.orientation)) (Prod.map Neg.neg id) p := fun p => by
    rw [← Manifold.Orientation.neg_prod]
    exact Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg p.1)
        (by norm_num) _)
      (N.orientation.preservesAt_id p.2) (hasDerivAt_neg p.1).differentiableAt.mdifferentiableAt
      mdifferentiableAt_id
  refine ⟨⟨fun p => (hneg p).comp _ _ (hd _),
    hi.comp (neg_injective.prodMap injective_id), fun p =>
      Manifold.Orientation.PreservesAt.comp (f := Prod.map Neg.neg id) (ho _).neg (hn p)
        ((hd _).mdifferentiableAt (by simp)) ((hneg p).mdifferentiableAt (by simp))⟩,
    T, S, b, a, (isDrawn_of_reverse hU).congr rfl rfl (funext fun y => by simp only [neg_neg]),
    isDrawn_reverse hV, fun p => (hT _).trans le_neg, fun p => (hS _).trans neg_le_neg_iff,
    hdis.symm, ?_⟩
  refine eq_univ_of_forall fun x => ?_
  rcases eq_univ_iff_forall.1 hcov x with (h | h) | ⟨p, rfl⟩
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr ⟨(-p.1, p.2), by simp⟩

/-- **Two bordisms with empty outer ends form a closed manifold with a neck between them.** -/
theorem exists_isNeck [IsEmpty M.carrier] [IsEmpty P.carrier] [Nonempty N.carrier]
    (V : BordismB M N) (U : BordismB N P) :
    ∃ (K : ClosedOrientedManifold (m + 1)) (β : ℝ × N.carrier → K.carrier), IsNeck K β V U := by
  obtain ⟨X, j₁, j₂, hG⟩ := exists_isGluing V U
  obtain ⟨β₁, hd, hi, ho, h0, hl, hr⟩ := exists_seamBand hG
  let K := BordismPresentation.Generation.toSurface X
  let σ := BordismPresentation.Generation.surfaceEquiv X
  have hσ : ∀ x, X.orientation.PreservesAt K.orientation σ x :=
    BordismPresentation.Generation.preserves_surfaceEquiv X
  have hβd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞ (σ ∘ β₁) := fun p =>
    (hd p).comp _ _ (σ.isLocalDiffeomorph _)
  have hβi : Injective (σ ∘ β₁) := σ.injective.comp hi
  have hβo : ∀ p, (Manifold.lineOrientation.prod N.orientation).PreservesAt K.orientation
      (σ ∘ β₁) p := fun p => Manifold.Orientation.PreservesAt.comp (hσ _) (ho p)
    (σ.contMDiff.mdifferentiableAt (by simp)) ((hd p).mdifferentiableAt (by simp))
  obtain ⟨φ, Φ, hφ, hφ0, hΦ, hΦout, hΦo⟩ := exists_slide hβd hβi hβo
  have hV : IsDrawn K.orientation V (σ '' range j₁) (σ ∘ j₁ ∘ V.inEnd) (σ ∘ j₁ ∘ V.outEnd) :=
    IsDrawn.map (W := V) ⟨j₁, hG.isDomain_left, rfl, fun _ => rfl, fun _ => rfl⟩ isOpen_univ
      (subset_univ _) σ.injective.injOn fun x _ => ⟨σ.isLocalDiffeomorph x, hσ x⟩
  have hU : IsDrawn K.orientation U (Φ '' (σ '' range j₂)) (Φ ∘ σ ∘ j₂ ∘ U.inEnd)
      (Φ ∘ σ ∘ j₂ ∘ U.outEnd) :=
    (IsDrawn.map (W := U) ⟨j₂, hG.isDomain_right, rfl, fun _ => rfl, fun _ => rfl⟩ isOpen_univ
      (subset_univ _) σ.injective.injOn fun x _ => ⟨σ.isLocalDiffeomorph x, hσ x⟩).map isOpen_univ
      (subset_univ _) Φ.injective.injOn fun x _ => ⟨Φ.isLocalDiffeomorph x, hΦo x⟩
  let l : ℝ → ℝ := fun t => (t + 4) / 8
  have hl' : ∀ t, HasDerivAt l (1 / 8) t := fun t => ((hasDerivAt_id t).add_const 4).div_const 8
  have hls : ContDiff ℝ ∞ l := (contDiff_id.add contDiff_const).div_const 8
  have hld : ∀ p : ℝ × N.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m))
      (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ (Prod.map l (id : N.carrier → N.carrier)) p := fun p =>
    IsLocalDiffeomorphAt.prodMap (RoundModel.lineMap_spec hls (hl' p.1) (by norm_num))
      ((Diffeomorph.refl (𝓡 m) _ ∞).isLocalDiffeomorph p.2)
  have hS : ∀ q, σ (β₁ q) ∈ σ '' range j₁ ↔ q.1 ≤ 0 := fun q =>
    σ.injective.mem_set_image.trans (hl q)
  have hT : ∀ q, σ (β₁ q) ∈ Φ '' (σ '' range j₂) ↔ 1 ≤ q.1 := fun q => by
    have e : Φ (σ (β₁ (φ.symm q.1, q.2))) = σ (β₁ q) :=
      (hΦ (φ.symm q.1, q.2)).trans (by rw [φ.apply_symm_apply]; rfl)
    rw [← e]
    refine (Φ.injective.mem_set_image.trans (σ.injective.mem_set_image.trans (hr _))).trans ?_
    rw [← hφ.le_iff_le, hφ0, φ.apply_symm_apply]
  refine ⟨K, (σ ∘ β₁) ∘ Prod.map l id, ⟨fun p => (hld p).comp _ _ (hβd _),
      hβi.comp (Injective.prodMap (fun a b e => ?_) injective_id), fun p =>
        Manifold.Orientation.PreservesAt.comp (hβo _) (Manifold.Orientation.PreservesAt.prodMap
          (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hl' p.1) (by norm_num) _)
          (N.orientation.preservesAt_id p.2) (hl' p.1).differentiableAt.mdifferentiableAt
          mdifferentiableAt_id) ((hβd _).mdifferentiableAt (by simp))
          ((hld p).mdifferentiableAt (by simp))⟩,
    _, _, _, _, hV.congr rfl rfl (funext fun y => ?_), hU.congr rfl (funext fun y => ?_) rfl,
    fun p => (hS _).trans ?_, fun p => (hT _).trans ?_, ?_, ?_⟩
  · simpa [l] using e
  · show σ (j₁ (V.outEnd y)) = σ (β₁ (l (-4), y))
    rw [← h0]
    simp [l]
  · have e : j₂ (U.inEnd y) = β₁ (0, y) := ((h0 y).trans ((hG.eq_iff _ _).2 ⟨y, rfl, rfl⟩)).symm
    show Φ (σ (j₂ (U.inEnd y))) = σ (β₁ (l 4, y))
    rw [e]
    refine (hΦ (0, y)).trans ?_
    show σ (β₁ (φ 0, y)) = _
    rw [hφ0]
    norm_num [l]
  · show (p.1 + 4) / 8 ≤ 0 ↔ _
    constructor <;> intro h <;> linarith
  · show 1 ≤ (p.1 + 4) / 8 ↔ _
    constructor <;> intro h <;> linarith
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩ ⟨x, ⟨_, ⟨v, rfl⟩, rfl⟩, e⟩
    by_cases hx : σ (j₂ v) ∈ range (σ ∘ β₁)
    · obtain ⟨q, hq⟩ := hx
      have h1 : Φ (σ (j₂ v)) = σ (β₁ (φ q.1, q.2)) := by rw [← hq]; exact hΦ q
      have h2 : 0 ≤ q.1 := (hr q).1 ⟨v, (σ.injective hq).symm⟩
      have h3 := (hS (φ q.1, q.2)).1 ⟨j₁ w, ⟨w, rfl⟩, e.symm.trans h1⟩
      have h4 := hφ.monotone h2
      rw [hφ0] at h4
      linarith
    · rw [hΦout _ hx] at e
      obtain ⟨y, rfl, rfl⟩ := (hG.eq_iff _ _).1 (σ.injective e).symm
      exact hx ⟨(0, y), congrArg σ ((h0 y).trans (σ.injective e).symm)⟩
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ range (σ ∘ β₁)
    · obtain ⟨q, rfl⟩ := hx
      exact Or.inr ⟨(8 * q.1 - 4, q.2), by simp [l]⟩
    · obtain ⟨z, rfl⟩ := σ.surjective x
      rcases hG.exists_eq z with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl (Or.inl ⟨_, ⟨w, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨_, ⟨_, ⟨w, rfl⟩, rfl⟩, hΦout _ hx⟩)

end RefinedNotions
