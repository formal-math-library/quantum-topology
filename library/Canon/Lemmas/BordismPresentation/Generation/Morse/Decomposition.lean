/-
Decomposing bordisms along the levels of a Morse function.
-/
import Canon.Lemmas.Bordism.CutBoth
import Canon.Lemmas.Bordism.RegularBicollar
import Canon.Lemmas.Bordism.RegularInterval
import Canon.Lemmas.BordismPresentation.Generation.Assembly.DiffeoClasses
import Canon.Lemmas.BordismPresentation.Generation.Morse.Existence
import Canon.Lemmas.Manifold.MorseInvariance

/-!
# Decomposition of bordisms into pieces with one critical point

A regular level of a Morse function cuts a bordism into two bordisms on which the function is
again a Morse function.  Cutting between the critical values writes every morphism of the bordism
category, in every dimension, as a composite of classes of diffeomorphisms and of classes of
bordisms with a Morse function with a single critical point.

## Main results

* `BordismPresentation.IsMorseFunctionOn.comp`: restriction of a Morse function to a part of a
  bordism.
* `BordismPresentation.IsMorseFunctionOn.exists_bicollar`: the bicollar of a regular level.
* `BordismPresentation.IsMorseFunctionOn.exists_comp_eq`: cutting at a regular level.
* `BordismPresentation.IsMorseFunctionOn.diffeoClasses_mk`: without critical points the class is
  the class of a diffeomorphism.
* `BordismPresentation.Generation.morphismProperty_eq_top_of_one_critical_point`: a property of
  morphisms which is stable under composition, holds for diffeomorphisms and holds for pieces with
  one critical point holds for all morphisms.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module CategoryTheory BordismB

noncomputable section

namespace BordismPresentation

variable {m : ℕ} {M N : ClosedOrientedManifold m}

namespace IsMorseFunctionOn

variable {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}

/-- A Morse function takes its values in the interval of its ends. -/
theorem apply_mem_Icc (h : IsMorseFunctionOn W f a b) (x : W.carrier) : f x ∈ Icc a b := by
  by_cases hx : x ∈ (𝓡∂ (m + 1)).boundary W.carrier
  · rw [W.boundary_eq] at hx
    rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨ε, hε, hf⟩ := h.inCollar
      rw [hf p (by rw [show p.1.1 0 = 0 from hp]; exact hε), show p.1.1 0 = 0 from hp, add_zero]
      exact left_mem_Icc.2 h.lt.le
    · obtain ⟨ε, hε, hf⟩ := h.outCollar
      rw [hf p (by rw [show p.1.1 0 = 0 from hp]; exact hε), show p.1.1 0 = 0 from hp, sub_zero]
      exact right_mem_Icc.2 h.lt.le
  · exact Ioo_subset_Icc_self (h.mem_Ioo x hx)

/-- Points with values strictly between those of the two ends are interior points. -/
theorem isInteriorPoint_of_mem_Ioo (h : IsMorseFunctionOn W f a b) {x : W.carrier}
    (hx : f x ∈ Ioo a b) : (𝓡∂ (m + 1)).IsInteriorPoint x := by
  refine ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hb => ?_
  have hb' : x ∈ (𝓡∂ (m + 1)).boundary W.carrier := hb
  rw [W.boundary_eq] at hb'
  rcases hb' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨ε, hε, hf⟩ := h.inCollar
    rw [hf p (by rw [show p.1.1 0 = 0 from hp]; exact hε), show p.1.1 0 = 0 from hp, add_zero] at hx
    exact hx.1.false
  · obtain ⟨ε, hε, hf⟩ := h.outCollar
    rw [hf p (by rw [show p.1.1 0 = 0 from hp]; exact hε), show p.1.1 0 = 0 from hp, sub_zero] at hx
    exact hx.2.false

/-- The values at the critical points lie strictly between those of the two ends. -/
theorem apply_mem_Ioo_of_isCriticalPoint (h : IsMorseFunctionOn W f a b) {x : W.carrier}
    (hx : Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x) : f x ∈ Ioo a b :=
  h.mem_Ioo x fun hb =>
    ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1 (h.isInteriorPoint hx) hb

/-- **Restriction of a Morse function to a part of a bordism.**  A smooth map `j` of a bordism
`W'` into `W`, a local diffeomorphism in the interior, along which a Morse function is adapted to
the collars of `W'`, pulls it back to a Morse function whose critical points are the points sent
to critical points. -/
theorem comp (h : IsMorseFunctionOn W f a b) {M' N' : ClosedOrientedManifold m}
    {W' : BordismB M' N'} {j : W'.carrier → W.carrier} {a' b' : ℝ} (hab : a' < b')
    (hj : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j)
    (hloc : ∀ w, w ∉ (𝓡∂ (m + 1)).boundary W'.carrier →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j w)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M'.carrier, p.1.1 0 < ε →
      f (j (W'.inCollar p)) = a' + p.1.1 0)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N'.carrier, p.1.1 0 < ε →
      f (j (W'.outCollar p)) = b' - p.1.1 0)
    (hmem : ∀ w, w ∉ (𝓡∂ (m + 1)).boundary W'.carrier → f (j w) ∈ Ioo a' b') :
    IsMorseFunctionOn W' (f ∘ j) a' b' ∧
      {w | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (f ∘ j) w} =
        j ⁻¹' {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x} := by
  obtain ⟨ε₁, hε₁, hin'⟩ := hin
  obtain ⟨ε₂, hε₂, hout'⟩ := hout
  have hfd : ∀ y, MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f y := fun y =>
    (h.contMDiff y).mdifferentiableAt (by simp)
  have hjd : ∀ x, MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j x := fun x =>
    (hj x).mdifferentiableAt (by simp)
  have hint : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (f ∘ j) x →
      x ∉ (𝓡∂ (m + 1)).boundary W'.carrier := by
    intro x hx hb
    rw [W'.boundary_eq] at hb
    rcases hb with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · refine Manifold.not_isCriticalPoint_of_comp_eventuallyEq (a := a') (σ := 1) one_ne_zero
        ((W'.isLocalDiffeomorph_inCollar p).contMDiffAt.mdifferentiableAt (by simp)) ?_ hx
      have hopen : IsOpen {q : EuclideanHalfSpace 1 × M'.carrier |
          Manifold.halfLineCoord q.1 < ε₁} :=
        isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
      filter_upwards [hopen.mem_nhds (show Manifold.halfLineCoord p.1 < ε₁ by
        rw [show Manifold.halfLineCoord p.1 = 0 from hp]; exact hε₁)] with q hq
      rw [Function.comp_apply, Function.comp_apply, hin' q hq, one_mul]
      rfl
    · refine Manifold.not_isCriticalPoint_of_comp_eventuallyEq (a := b') (σ := -1)
        (neg_ne_zero.2 one_ne_zero)
        ((W'.isLocalDiffeomorph_outCollar p).contMDiffAt.mdifferentiableAt (by simp)) ?_ hx
      have hopen : IsOpen {q : EuclideanHalfSpace 1 × N'.carrier |
          Manifold.halfLineCoord q.1 < ε₂} :=
        isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
      filter_upwards [hopen.mem_nhds (show Manifold.halfLineCoord p.1 < ε₂ by
        rw [show Manifold.halfLineCoord p.1 = 0 from hp]; exact hε₂)] with q hq
      rw [Function.comp_apply, Function.comp_apply, hout' q hq, neg_one_mul, ← sub_eq_add_neg]
      rfl
  have hcrit : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (f ∘ j) x ↔
      Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f (j x) := by
    refine fun x => ⟨fun hx =>
      (Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hloc x (hint x hx))
        (hfd _)).1 hx, ?_⟩
    rintro ⟨hd, h0⟩
    refine ⟨hd.comp x (hjd x), ?_⟩
    rw [mfderiv_comp x hd (hjd x), h0]
    exact ContinuousLinearMap.zero_comp _
  refine ⟨⟨h.contMDiff.comp hj, hab, ⟨ε₁, hε₁, hin'⟩, ⟨ε₂, hε₂, hout'⟩, hmem, fun x hx => ?_⟩,
    Set.ext hcrit⟩
  exact (Manifold.isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt
    (hloc x (hint x hx)) (Eventually.of_forall fun y => h.contMDiff y)
    (((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right (hint x hx))
    (h.isInteriorPoint ((hcrit x).1 hx))).2 (h.nondegenerate _ ((hcrit x).1 hx))

/-- **The bicollar of a regular level.**  A level without critical points, strictly between the
values of the ends, is a closed oriented manifold with a bicollar on which the function is the
level plus the first coordinate. -/
theorem exists_bicollar (h : IsMorseFunctionOn W f a b) {c : ℝ} (hac : a < c) (hcb : c < b)
    (hreg : ∀ x, f x = c → ¬ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x) :
    ∃ (L : ClosedOrientedManifold m) (δ : ℝ) (β : ℝ × L.carrier → W.carrier),
      0 < δ ∧ a + δ < c ∧ c + δ < b ∧
      (∀ p : ℝ × L.carrier, |p.1| < δ →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p) ∧
      InjOn β {p | |p.1| < δ} ∧
      (∀ p : ℝ × L.carrier, |p.1| < δ →
        (Manifold.lineOrientation.prod L.orientation).PreservesAt W.orientation β p) ∧
      (∀ p : ℝ × L.carrier, |p.1| < δ → f (β p) = c + p.1) ∧
      ∀ x, |f x - c| < δ → x ∈ β '' {p | |p.1| < δ} :=
  exists_bicollar_of_regular W h.contMDiff (fun _ hx => h.isInteriorPoint_of_mem_Ioo hx) hac hcb
    hreg

/-- **Cutting at a regular level.**  A level without critical points writes the class of `W` as
the composite of the classes of two bordisms with Morse functions, whose critical points are
those below and above the level. -/
theorem exists_comp_eq (h : IsMorseFunctionOn W f a b)
    (hinj : InjOn f {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x}) {c : ℝ} (hac : a < c)
    (hcb : c < b) (hreg : ∀ x, f x = c → ¬ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x) :
    ∃ (L : ClosedOrientedManifold m) (W₁ : BordismB M L) (W₂ : BordismB L N)
      (f₁ : W₁.carrier → ℝ) (f₂ : W₂.carrier → ℝ),
      (Hom.mk W₁).comp (Hom.mk W₂) = Hom.mk W ∧
      IsMorseFunctionOn W₁ f₁ a c ∧ IsMorseFunctionOn W₂ f₂ c b ∧
      InjOn f₁ {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f₁ x} ∧
      InjOn f₂ {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f₂ x} ∧
      {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f₁ x}.ncard =
        {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x ∧ f x < c}.ncard ∧
      {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f₂ x}.ncard =
        {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x ∧ c < f x}.ncard := by
  obtain ⟨L, δ, β, hδ, hac', hcb', hβ, hβinj, hβo, hfβ, hcover⟩ :=
    h.exists_bicollar hac hcb hreg
  obtain ⟨εi, hεi, hfin⟩ := h.inCollar
  obtain ⟨εo, hεo, hfout⟩ := h.outCollar
  obtain ⟨W₁, W₂, j₁, j₂, hG, hj₁, hj₂, hr₁, hr₂, ⟨ε₁, hε₁, hc₁⟩, ε₂, hε₂, hc₂⟩ :=
    exists_isGluing_both_of_bicollar W β (fun x => f x - c) hδ
      (h.contMDiff.continuous.sub continuous_const) hβ hβinj hβo
      (fun p hp => by rw [hfβ p hp]; ring) hcover
      ⟨min εi (c - δ - a), lt_min hεi (by linarith), fun p hp => by
        linarith [hfin p (hp.trans_le (min_le_left _ _)),
          hp.trans_le (min_le_right εi (c - δ - a))]⟩
      ⟨min εo (b - c - δ), lt_min hεo (by linarith), fun p hp => by
        linarith [hfout p (hp.trans_le (min_le_left _ _)),
          hp.trans_le (min_le_right εo (b - c - δ))]⟩
  obtain ⟨εi', hεi', hji⟩ := hG.exists_inCollar
  obtain ⟨εo', hεo', hjo⟩ := hG.exists_outCollar
  have hle : ∀ w, f (j₁ w) ≤ c := fun w => by
    have h1 : j₁ w ∈ {x | f x - c ≤ 0} := hr₁ ▸ mem_range_self w
    exact sub_nonpos.1 h1
  have hge : ∀ w, c ≤ f (j₂ w) := fun w => by
    have h1 : j₂ w ∈ {x | 0 ≤ f x - c} := hr₂ ▸ mem_range_self w
    exact sub_nonneg.1 h1
  -- a point of level `c` is a point of the seam in both parts
  have hlevel : ∀ x, f x = c → ∃ y : L.carrier,
      x = j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) ∧
      x = j₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) := by
    intro x hx
    obtain ⟨w₁, hw₁⟩ : x ∈ range j₁ := by rw [hr₁]; exact sub_nonpos.2 hx.le
    obtain ⟨w₂, hw₂⟩ : x ∈ range j₂ := by rw [hr₂]; exact sub_nonneg.2 hx.ge
    obtain ⟨y, rfl, rfl⟩ := (hG.eq_iff w₁ w₂).1 (hw₁.trans hw₂.symm)
    exact ⟨y, hw₁.symm, hw₂.symm⟩
  have hz : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨hM₁, hcr₁⟩ := h.comp (W' := W₁) (j := j₁) hac hj₁
    (fun w hw => hG.isLocalDiffeomorphAt_left w fun hmem =>
      hw (by rw [W₁.boundary_eq]; exact Or.inr hmem))
    ⟨min εi εi', lt_min hεi hεi', fun p hp => by
      rw [hji p (hp.trans_le (min_le_right _ _)), hfin p (hp.trans_le (min_le_left _ _))]⟩
    ⟨min ε₁ δ, lt_min hε₁ hδ, fun p hp => by
      have h0 : |-(p.1.1 0)| < δ := by
        rw [abs_neg, abs_of_nonneg (show 0 ≤ p.1.1 0 from p.1.2)]
        exact hp.trans_le (min_le_right _ _)
      rw [hc₁ p (hp.trans_le (min_le_left _ _)), hfβ (-(p.1.1 0), p.2) h0, ← sub_eq_add_neg]⟩
    (fun w hw => by
      rw [W₁.boundary_eq] at hw
      refine ⟨lt_of_le_of_ne (h.apply_mem_Icc _).1 fun he => ?_,
        lt_of_le_of_ne (hle w) fun he => ?_⟩
      · by_cases hb : j₁ w ∈ (𝓡∂ (m + 1)).boundary W.carrier
        · rw [W.boundary_eq] at hb
          rcases hb with ⟨p, hp, hpx⟩ | ⟨p, hp, hpx⟩
          · refine hw (Or.inl ⟨p, hp, hG.injective_left ?_⟩)
            rw [hji p (by rw [show p.1.1 0 = 0 from hp]; exact hεi'), hpx]
          · rw [← hpx, hfout p (by rw [show p.1.1 0 = 0 from hp]; exact hεo),
              show p.1.1 0 = 0 from hp, sub_zero] at he
            exact h.lt.ne he
        · exact (h.mem_Ioo _ hb).1.ne he
      · obtain ⟨y, hy, -⟩ := hlevel _ he
        exact hw (Or.inr ⟨_, hz, (hG.injective_left hy).symm⟩))
  obtain ⟨hM₂, hcr₂⟩ := h.comp (W' := W₂) (j := j₂) hcb hj₂
    (fun w hw => hG.isLocalDiffeomorphAt_right w fun hmem =>
      hw (by rw [W₂.boundary_eq]; exact Or.inl hmem))
    ⟨min ε₂ δ, lt_min hε₂ hδ, fun p hp => by
      have h0 : |p.1.1 0| < δ := by
        rw [abs_of_nonneg (show 0 ≤ p.1.1 0 from p.1.2)]
        exact hp.trans_le (min_le_right _ _)
      rw [hc₂ p (hp.trans_le (min_le_left _ _)), hfβ (p.1.1 0, p.2) h0]⟩
    ⟨min εo εo', lt_min hεo hεo', fun p hp => by
      rw [hjo p (hp.trans_le (min_le_right _ _)), hfout p (hp.trans_le (min_le_left _ _))]⟩
    (fun w hw => by
      rw [W₂.boundary_eq] at hw
      refine ⟨lt_of_le_of_ne (hge w) fun he => ?_,
        lt_of_le_of_ne (h.apply_mem_Icc _).2 fun he => ?_⟩
      · obtain ⟨y, -, hy⟩ := hlevel _ he.symm
        exact hw (Or.inl ⟨_, hz, (hG.injective_right hy).symm⟩)
      · by_cases hb : j₂ w ∈ (𝓡∂ (m + 1)).boundary W.carrier
        · rw [W.boundary_eq] at hb
          rcases hb with ⟨p, hp, hpx⟩ | ⟨p, hp, hpx⟩
          · rw [← hpx, hfin p (by rw [show p.1.1 0 = 0 from hp]; exact hεi),
              show p.1.1 0 = 0 from hp, add_zero] at he
            exact h.lt.ne he
          · refine hw (Or.inr ⟨p, hp, hG.injective_right ?_⟩)
            rw [hjo p (by rw [show p.1.1 0 = 0 from hp]; exact hεo'), hpx]
        · exact (h.mem_Ioo _ hb).2.ne he)
  refine ⟨L, W₁, W₂, f ∘ j₁, f ∘ j₂, Hom.mk_comp_mk_eq_of_isGluing hG, hM₁, hM₂,
    ?_, ?_, ?_, ?_⟩
  · rw [hcr₁]
    exact fun x hx y hy he => hG.injective_left (hinj hx hy he)
  · rw [hcr₂]
    exact fun x hx y hy he => hG.injective_right (hinj hx hy he)
  · rw [hcr₁, ← ncard_image_of_injective _ hG.injective_left, image_preimage_eq_inter_range, hr₁]
    congr 1
    ext x
    exact ⟨fun hx => ⟨hx.1, lt_of_le_of_ne (sub_nonpos.1 hx.2) fun he => hreg x he hx.1⟩,
      fun hx => ⟨hx.1, sub_nonpos.2 hx.2.le⟩⟩
  · rw [hcr₂, ← ncard_image_of_injective _ hG.injective_right, image_preimage_eq_inter_range, hr₂]
    congr 1
    ext x
    exact ⟨fun hx => ⟨hx.1, lt_of_le_of_ne (sub_nonneg.1 hx.2) fun he => hreg x he.symm hx.1⟩,
      fun hx => ⟨hx.1, sub_nonneg.2 hx.2.le⟩⟩

/-- A bordism with a Morse function without critical points is in the class of a diffeomorphism. -/
theorem diffeoClasses_mk (h : IsMorseFunctionOn W f a b)
    (h0 : ∀ x, ¬ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x) :
    Generation.diffeoClasses m (Hom.mk W : M ⟶ N) := by
  obtain ⟨ψ, hψ, he⟩ := W.exists_equiv_ofDiffeo_of_mfderiv_ne_zero h.lt h.contMDiff h.inCollar
    h.outCollar h.mem_Ioo fun x hx => h0 x ⟨(h.contMDiff x).mdifferentiableAt (by simp), hx⟩
  exact ⟨ψ, hψ, Hom.mk_eq_mk he⟩

end IsMorseFunctionOn

namespace Generation

/-- **The Morse decomposition.**  A property of morphisms of the bordism category which is stable
under composition, contains the classes of diffeomorphisms and contains the class of every bordism
with a Morse function with exactly one critical point contains every morphism. -/
theorem morphismProperty_eq_top_of_one_critical_point
    (P : MorphismProperty (ClosedOrientedManifold m)) [P.IsStableUnderComposition]
    (hdiffeo : diffeoClasses m ≤ P)
    (hone : ∀ ⦃M N : ClosedOrientedManifold m⦄ (W : BordismB M N) (f : W.carrier → ℝ) (a b : ℝ)
      (x₀ : W.carrier), IsMorseFunctionOn W f a b →
      {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x} = {x₀} → P (Hom.mk W : M ⟶ N)) :
    P = ⊤ := by
  suffices key : ∀ n, ∀ ⦃M N : ClosedOrientedManifold m⦄ (W : BordismB M N) (f : W.carrier → ℝ)
      (a b : ℝ), IsMorseFunctionOn W f a b →
      InjOn f {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x} →
      {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x}.ncard = n → P (Hom.mk W : M ⟶ N) by
    refine eq_top_iff.2 fun M N x _ => ?_
    obtain ⟨W, rfl⟩ := Hom.exists_rep x
    obtain ⟨f, hf, hinj⟩ := exists_isMorseFunctionOn W
    exact key _ W f 0 1 hf hinj rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro M N W f a b h hinj hn
  let C : Set W.carrier := {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x}
  have hfin : C.Finite := h.finite_criticalPoints
  rcases C.eq_empty_or_nonempty with hC | hne
  · exact hdiffeo _ (h.diffeoClasses_mk (eq_empty_iff_forall_notMem.1 hC))
  obtain ⟨x₀, hx₀, hmin⟩ := hfin.exists_minimalFor f C hne
  have hlt : ∀ x ∈ C \ {x₀}, f x₀ < f x := fun x hx =>
    lt_of_le_of_ne ((le_total (f x₀) (f x)).elim id fun h' => hmin hx.1 h')
      fun he => hx.2 (hinj hx.1 hx₀ he.symm)
  rcases (C \ {x₀}).eq_empty_or_nonempty with hC | hne'
  · exact hone W f a b x₀ h
      (subset_antisymm (sdiff_eq_empty.1 hC) (singleton_subset_iff.2 hx₀))
  obtain ⟨x₁, hx₁, hmin₁⟩ := (hfin.sdiff (t := {x₀})).exists_minimalFor f _ hne'
  obtain ⟨c, hc₀, hc₁⟩ := exists_between (hlt x₁ hx₁)
  have hreg : ∀ x, f x = c → ¬ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x := by
    intro x hx hcx
    by_cases he : x = x₀
    · exact hc₀.ne (he ▸ hx)
    · have := (le_total (f x₁) (f x)).elim id fun h' => hmin₁ (j := x) ⟨hcx, he⟩ h'
      linarith
  obtain ⟨L, W₁, W₂, f₁, f₂, hcomp, hM₁, hM₂, hi₁, hi₂, hn₁, hn₂⟩ := h.exists_comp_eq hinj
    ((h.apply_mem_Ioo_of_isCriticalPoint hx₀).1.trans hc₀)
    (hc₁.trans (h.apply_mem_Ioo_of_isCriticalPoint hx₁.1).2) hreg
  rw [← hcomp]
  refine P.comp_mem _ _ (ih _ ?_ W₁ f₁ a c hM₁ hi₁ rfl) (ih _ ?_ W₂ f₂ c b hM₂ hi₂ rfl)
  · rw [hn₁, ← hn]
    refine ncard_lt_ncard ⟨fun x hx => hx.1, fun hsub => ?_⟩ hfin
    exact (hsub hx₁.1).2.not_gt hc₁
  · rw [hn₂, ← hn]
    refine ncard_lt_ncard ⟨fun x hx => hx.1, fun hsub => ?_⟩ hfin
    exact (hsub hx₀).2.not_gt hc₀

end Generation

end BordismPresentation
