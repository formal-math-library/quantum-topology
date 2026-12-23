/-
Cutting bordisms into parts and gluing them back.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Part
import Canon.Lemmas.Bordism.GluingMaps

/-!
# Cutting into parts

The two pieces of a gluing along a regular level are the parts of the glued bordism on either
side of the level.  A regular level cuts a bordism into two parts, every interval with regular
ends has a part, and Morse functions on two composable bordisms with the same middle value glue.

## Main results

* `BordismPresentation.IsMorseFunctionOn.isPart_of_isGluing`: the pieces of a gluing are parts.
* `BordismPresentation.IsMorseFunctionOn.exists_cut`: cutting at a regular level.
* `BordismPresentation.IsMorseFunctionOn.exists_isPart`: parts between regular levels exist.
* `BordismPresentation.exists_isGluing_isPart`: gluing two Morse functions.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB

noncomputable section

namespace BordismB.IsGluing

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The inverse of the first inclusion of a gluing is smooth on the first piece. -/
theorem contMDiffOn_invFun_left [Nonempty W₁.carrier] (h : IsGluing W₁ W₂ X j₁ j₂) :
    ContMDiffOn (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (invFun j₁) (range j₁) := by
  rintro _ ⟨w, rfl⟩
  have hinv := leftInverse_invFun h.injective_left
  by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
  · obtain ⟨y, rfl⟩ := (mem_outSeam_iff W₁ w).1 hw
    rw [← h.bicollar_zero y]
    have hB := h.isLocalDiffeomorphAt_bicollar y
    set βi := hB.localInverse with hβi
    have hev : ∀ᶠ x in 𝓝[range j₁] (bicollar W₁ W₂ j₁ j₂ (0, y)), (βi x).1 ≤ 0 ∧
        invFun j₁ x = W₁.outCollar (Manifold.halfLineMk (-(βi x).1), (βi x).2) := by
      filter_upwards [nhdsWithin_le_nhds hB.localInverse_eventuallyEq_right,
        self_mem_nhdsWithin] with x hx hxr
      have hx' : bicollar W₁ W₂ j₁ j₂ ((βi x).1, (βi x).2) = x := hx
      rcases le_or_gt (βi x).1 0 with hs | hs
      · refine ⟨hs, ?_⟩
        rw [bicollar_of_nonpos hs] at hx'
        conv_lhs => rw [← hx']
        exact hinv _
      · exfalso
        rw [h.bicollar_of_nonneg hs.le] at hx'
        obtain ⟨w', hw'⟩ := hxr
        obtain ⟨z, -, hz⟩ := (h.eq_iff w' _).1 (hw'.trans hx'.symm)
        have h1 := congrArg Manifold.halfLineCoord
          (congrArg Prod.fst (W₂.injective_inCollar hz))
        rw [Manifold.halfLineCoord_mk_of_nonneg hs.le,
          Manifold.halfLineCoord_mk_of_nonneg le_rfl] at h1
        exact hs.ne' h1
    have hβs : ContMDiffWithinAt (𝓡∂ (m + 1)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ βi (range j₁)
        (bicollar W₁ W₂ j₁ j₂ (0, y)) := hB.localInverse_contMDiffAt.contMDiffWithinAt
    have hmem : bicollar W₁ W₂ j₁ j₂ (0, y) ∈ range j₁ := ⟨_, (h.bicollar_zero y).symm⟩
    obtain ⟨hle, heq⟩ := hev.self_of_nhdsWithin hmem
    refine ContMDiffWithinAt.congr_of_eventuallyEq
      (W₁.isLocalDiffeomorph_outCollar.contMDiff.contMDiffAt.comp_contMDiffWithinAt _
        ((Manifold.contMDiffWithinAt_iff_halfLineCoord_comp.2 ?_).prodMk
          (contMDiff_snd.contMDiffAt.comp_contMDiffWithinAt _ hβs)))
      (hev.mono fun x hx => hx.2) heq
    refine (contDiff_neg.contMDiff.contMDiffAt.comp_contMDiffWithinAt _
      (contMDiff_fst.contMDiffAt.comp_contMDiffWithinAt _ hβs)).congr_of_eventuallyEq
      (hev.mono fun x hx => ?_) ?_
    · exact Manifold.halfLineCoord_mk_of_nonneg (neg_nonneg.2 hx.1)
    · exact Manifold.halfLineCoord_mk_of_nonneg (neg_nonneg.2 hle)
  · have hj := h.isLocalDiffeomorphAt_left w hw
    refine ContMDiffWithinAt.congr_of_eventuallyEq hj.localInverse_contMDiffAt.contMDiffWithinAt
      ?_ ((hinv w).trans (hj.localInverse_left_inv hj.localInverse_mem_target).symm)
    filter_upwards [nhdsWithin_le_nhds hj.localInverse_eventuallyEq_right] with x hx
    have hx' : j₁ (hj.localInverse x) = x := hx
    conv_lhs => rw [← hx']
    exact hinv _

/-- The inverse of the second inclusion of a gluing is smooth on the second piece. -/
theorem contMDiffOn_invFun_right [Nonempty W₂.carrier] (h : IsGluing W₁ W₂ X j₁ j₂) :
    ContMDiffOn (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (invFun j₂) (range j₂) := by
  rintro _ ⟨w, rfl⟩
  have hinv := leftInverse_invFun h.injective_right
  by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
  · obtain ⟨y, rfl⟩ := (mem_inSeam_iff W₂ w).1 hw
    rw [← h.seam y, ← h.bicollar_zero y]
    have hB := h.isLocalDiffeomorphAt_bicollar y
    set βi := hB.localInverse with hβi
    have hev : ∀ᶠ x in 𝓝[range j₂] (bicollar W₁ W₂ j₁ j₂ (0, y)), 0 ≤ (βi x).1 ∧
        invFun j₂ x = W₂.inCollar (Manifold.halfLineMk (βi x).1, (βi x).2) := by
      filter_upwards [nhdsWithin_le_nhds hB.localInverse_eventuallyEq_right,
        self_mem_nhdsWithin] with x hx hxr
      have hx' : bicollar W₁ W₂ j₁ j₂ ((βi x).1, (βi x).2) = x := hx
      rcases le_or_gt 0 (βi x).1 with hs | hs
      · refine ⟨hs, ?_⟩
        rw [h.bicollar_of_nonneg hs] at hx'
        conv_lhs => rw [← hx']
        exact hinv _
      · exfalso
        rw [bicollar_of_nonpos hs.le] at hx'
        obtain ⟨w', hw'⟩ := hxr
        obtain ⟨z, hz, -⟩ := (h.eq_iff _ w').1 (hx'.trans hw'.symm)
        have h1 := congrArg Manifold.halfLineCoord
          (congrArg Prod.fst (W₁.injective_outCollar hz))
        rw [Manifold.halfLineCoord_mk_of_nonneg (neg_nonneg.2 hs.le),
          Manifold.halfLineCoord_mk_of_nonneg le_rfl] at h1
        exact hs.ne (neg_eq_zero.1 h1)
    have hβs : ContMDiffWithinAt (𝓡∂ (m + 1)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ βi (range j₂)
        (bicollar W₁ W₂ j₁ j₂ (0, y)) := hB.localInverse_contMDiffAt.contMDiffWithinAt
    have hmem : bicollar W₁ W₂ j₁ j₂ (0, y) ∈ range j₂ :=
      ⟨_, (h.seam y).symm.trans (h.bicollar_zero y).symm⟩
    obtain ⟨hle, heq⟩ := hev.self_of_nhdsWithin hmem
    refine ContMDiffWithinAt.congr_of_eventuallyEq
      (W₂.isLocalDiffeomorph_inCollar.contMDiff.contMDiffAt.comp_contMDiffWithinAt _
        ((Manifold.contMDiffWithinAt_iff_halfLineCoord_comp.2 ?_).prodMk
          (contMDiff_snd.contMDiffAt.comp_contMDiffWithinAt _ hβs)))
      (hev.mono fun x hx => hx.2) heq
    refine (contMDiff_fst.contMDiffAt.comp_contMDiffWithinAt _ hβs).congr_of_eventuallyEq
      (hev.mono fun x hx => ?_) ?_
    · exact Manifold.halfLineCoord_mk_of_nonneg hx.1
    · exact Manifold.halfLineCoord_mk_of_nonneg hle
  · have hj := h.isLocalDiffeomorphAt_right w hw
    refine ContMDiffWithinAt.congr_of_eventuallyEq hj.localInverse_contMDiffAt.contMDiffWithinAt
      ?_ ((hinv w).trans (hj.localInverse_left_inv hj.localInverse_mem_target).symm)
    filter_upwards [nhdsWithin_le_nhds hj.localInverse_eventuallyEq_right] with x hx
    have hx' : j₂ (hj.localInverse x) = x := hx
    conv_lhs => rw [← hx']
    exact hinv _

end BordismB.IsGluing

namespace BordismPresentation

variable {m : ℕ} {M N L : ClosedOrientedManifold m}

namespace IsMorseFunctionOn

variable {X : BordismB M N} {W₁ : BordismB M L} {W₂ : BordismB L N}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} {f : X.carrier → ℝ} {a b c : ℝ}

/-- **The pieces of a gluing are parts**, when near the seam the function is the level plus the
coordinate of the bicollar and off it the two pieces lie on the two sides of the level. -/
theorem isPart_of_isGluing (h : IsMorseFunctionOn X f a b) (hG : IsGluing W₁ W₂ X j₁ j₂)
    (hac : a < c) (hcb : c < b)
    (hseam : ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℝ × L.carrier, |q.1| < ε →
      f (bicollar W₁ W₂ j₁ j₂ q) = c + q.1)
    (hlt : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} → f (j₁ w) < c)
    (hgt : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} → c < f (j₂ w)) :
    IsPart X f a c W₁ j₁ ∧ IsPart X f c b W₂ j₂ := by
  obtain ⟨ε, hε, hs⟩ := hseam
  obtain ⟨εi, hεi, hfi⟩ := h.inCollar
  obtain ⟨εo, hεo, hfo⟩ := h.outCollar
  obtain ⟨εi', hεi', hji⟩ := hG.exists_inCollar
  obtain ⟨εo', hεo', hjo⟩ := hG.exists_outCollar
  have hzero : ∀ y, f (j₁ (W₁.outCollar (Manifold.halfLineMk 0, y))) = c := fun y => by
    rw [← hG.bicollar_zero y, hs _ (by simpa using hε), add_zero]
  have hle : ∀ w, f (j₁ w) ≤ c := fun w => by
    by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff W₁ w).1 hw
      exact (hzero y).le
    · exact (hlt w hw).le
  have hge : ∀ w, c ≤ f (j₂ w) := fun w => by
    by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (IsGluing.mem_inSeam_iff W₂ w).1 hw
      rw [← hG.seam y]
      exact (hzero y).ge
    · exact (hgt w hw).le
  have hn₁ : ∀ w, w ∉ (𝓡∂ (m + 1)).boundary W₁.carrier →
      w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := fun w hw hw' =>
    hw (by rw [W₁.boundary_eq]; exact Or.inr hw')
  have hn₂ : ∀ w, w ∉ (𝓡∂ (m + 1)).boundary W₂.carrier →
      w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun w hw hw' =>
    hw (by rw [W₂.boundary_eq]; exact Or.inl hw')
  constructor
  · refine ⟨hac, hG.contMDiff_left, hG.injective_left, fun [_] => hG.contMDiffOn_invFun_left,
      fun w hw => hG.isLocalDiffeomorphAt_left w (hn₁ w hw),
      fun w hw => hG.preservesAt_left w (hn₁ w hw), ?_, ⟨min εi εi', lt_min hεi hεi', fun p hp => by
        rw [hji p (hp.trans_le (min_le_right _ _)), hfi p (hp.trans_le (min_le_left _ _))]⟩,
      ⟨ε, hε, fun p hp => ?_⟩, fun w hw => ⟨(h.mem_Ioo _ fun hb =>
        hw ((hG.left_mem_boundary_iff w).1 hb).1).1, hlt w (hn₁ w hw)⟩⟩
    · refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨w, rfl⟩
        exact ⟨(h.apply_mem_Icc _).1, hle w⟩
      · rcases hG.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · exact mem_range_self w
        · by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
          · obtain ⟨y, rfl⟩ := (IsGluing.mem_inSeam_iff W₂ w).1 hw
            exact ⟨_, hG.seam y⟩
          · exact absurd hx.2 (hgt w hw).not_ge
    · have h0 : 0 ≤ p.1.1 0 := p.1.2
      have h1 := hs (-(p.1.1 0), p.2) (by rw [abs_neg, abs_of_nonneg h0]; exact hp)
      rw [IsGluing.bicollar_of_nonpos (neg_nonpos.2 h0), neg_neg] at h1
      have hp' : p = (Manifold.halfLineMk (p.1.1 0), p.2) :=
        Prod.ext (Manifold.halfLineMk_coord p.1).symm rfl
      exact (congrArg (fun q => f (j₁ (W₁.outCollar q))) hp').trans
        (h1.trans (sub_eq_add_neg _ _).symm)
  · refine ⟨hcb, hG.contMDiff_right, hG.injective_right, fun [_] => hG.contMDiffOn_invFun_right,
      fun w hw => hG.isLocalDiffeomorphAt_right w (hn₂ w hw),
      fun w hw => hG.preservesAt_right w (hn₂ w hw), ?_, ⟨ε, hε, fun p hp => ?_⟩,
      ⟨min εo εo', lt_min hεo hεo', fun p hp => by
        rw [hjo p (hp.trans_le (min_le_right _ _)), hfo p (hp.trans_le (min_le_left _ _))]⟩,
      fun w hw => ⟨hgt w (hn₂ w hw), (h.mem_Ioo _ fun hb =>
        hw ((hG.right_mem_boundary_iff w).1 hb).1).2⟩⟩
    · refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨w, rfl⟩
        exact ⟨hge w, (h.apply_mem_Icc _).2⟩
      · rcases hG.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
          · obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff W₁ w).1 hw
            exact ⟨_, (hG.seam y).symm⟩
          · exact absurd hx.1 (hlt w hw).not_ge
        · exact mem_range_self w
    · have h0 : 0 ≤ p.1.1 0 := p.1.2
      have h1 := hs (p.1.1 0, p.2) (by rw [abs_of_nonneg h0]; exact hp)
      rw [hG.bicollar_of_nonneg h0] at h1
      have hp' : p = (Manifold.halfLineMk (p.1.1 0), p.2) :=
        Prod.ext (Manifold.halfLineMk_coord p.1).symm rfl
      exact (congrArg (fun q => f (j₂ (W₂.inCollar q))) hp').trans h1

variable {W : BordismB M N} {f : W.carrier → ℝ}

/-- **Cutting at a regular level**: a regular level cuts a bordism into the part below and the
part above, glued along the level. -/
theorem exists_cut (h : IsMorseFunctionOn W f a b) (hac : a < c) (hcb : c < b)
    (hreg : ∀ x, f x = c → ¬ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x) :
    ∃ (L : ClosedOrientedManifold m) (W₁ : BordismB M L) (W₂ : BordismB L N)
      (j₁ : W₁.carrier → W.carrier) (j₂ : W₂.carrier → W.carrier),
      IsGluing W₁ W₂ W j₁ j₂ ∧ IsPart W f a c W₁ j₁ ∧ IsPart W f c b W₂ j₂ ∧
      (∀ x, j₁ (W₁.inEnd x) = W.inEnd x) ∧ (∀ y, j₂ (W₂.outEnd y) = W.outEnd y) ∧
      (∀ z, j₁ (W₁.outEnd z) = j₂ (W₂.inEnd z)) ∧
      (Hom.mk W₁).comp (Hom.mk W₂) = Hom.mk W := by
  obtain ⟨L, δ, β, hδ, hac', hcb', hβ, hβinj, hβo, hfβ, hcover⟩ :=
    h.exists_bicollar hac hcb hreg
  obtain ⟨εi, hεi, hfin⟩ := h.inCollar
  obtain ⟨εo, hεo, hfout⟩ := h.outCollar
  obtain ⟨W₁, W₂, j₁, j₂, hG, -, -, hr₁, hr₂, ⟨ε₁, hε₁, hc₁⟩, ε₂, hε₂, hc₂⟩ :=
    exists_isGluing_both_of_bicollar W β (fun x => f x - c) hδ
      (h.contMDiff.continuous.sub continuous_const) hβ hβinj hβo
      (fun p hp => by rw [hfβ p hp]; ring) hcover
      ⟨min εi (c - δ - a), lt_min hεi (by linarith), fun p hp => by
        linarith [hfin p (hp.trans_le (min_le_left _ _)),
          hp.trans_le (min_le_right εi (c - δ - a))]⟩
      ⟨min εo (b - c - δ), lt_min hεo (by linarith), fun p hp => by
        linarith [hfout p (hp.trans_le (min_le_left _ _)),
          hp.trans_le (min_le_right εo (b - c - δ))]⟩
  have hcoord : ∀ {s : ℝ}, 0 ≤ s → (Manifold.halfLineMk s).1 0 = s := fun hs =>
    Manifold.halfLineCoord_mk_of_nonneg hs
  obtain ⟨hP₁, hP₂⟩ := h.isPart_of_isGluing hG hac hcb
    ⟨min δ (min ε₁ ε₂), lt_min hδ (lt_min hε₁ hε₂), fun q hq => by
      have hqδ := hq.trans_le (min_le_left _ _)
      have hq' := abs_lt.1 (hq.trans_le (min_le_right _ _))
      rw [← hfβ q hqδ]
      rcases le_total q.1 0 with hs | hs
      · rw [← Prod.mk.eta (p := q), IsGluing.bicollar_of_nonpos hs, hc₁ _ (by
          rw [hcoord (neg_nonneg.2 hs)]; linarith [min_le_left ε₁ ε₂]),
          hcoord (neg_nonneg.2 hs), neg_neg]
      · rw [← Prod.mk.eta (p := q), hG.bicollar_of_nonneg hs, hc₂ _ (by
          rw [hcoord hs]; linarith [min_le_right ε₁ ε₂]), hcoord hs]⟩
    (fun w hw => by
      have h1 : j₁ w ∈ {x | f x - c ≤ 0} := hr₁ ▸ mem_range_self w
      refine lt_of_le_of_ne (sub_nonpos.1 h1) fun he => hw ?_
      obtain ⟨w', hw'⟩ : j₁ w ∈ range j₂ := hr₂ ▸ sub_nonneg.2 he.ge
      obtain ⟨y, hy, -⟩ := (hG.eq_iff w w').1 hw'.symm
      exact (IsGluing.mem_outSeam_iff W₁ w).2 ⟨y, hy⟩)
    (fun w hw => by
      have h1 : j₂ w ∈ {x | 0 ≤ f x - c} := hr₂ ▸ mem_range_self w
      refine lt_of_le_of_ne (sub_nonneg.1 h1) fun he => hw ?_
      obtain ⟨w', hw'⟩ : j₂ w ∈ range j₁ := hr₁ ▸ sub_nonpos.2 he.ge
      obtain ⟨y, -, hy⟩ := (hG.eq_iff w' w).1 hw'
      exact (IsGluing.mem_inSeam_iff W₂ w).2 ⟨y, hy⟩)
  refine ⟨L, W₁, W₂, j₁, j₂, hG, hP₁, hP₂, fun x => ?_, fun y => hG.outCollar_zero y,
    fun z => hG.seam z, Hom.mk_comp_mk_eq_of_isGluing hG⟩
  obtain ⟨e, he, hj⟩ := hG.exists_inCollar
  exact hj _ (by rw [hcoord le_rfl]; exact he)

/-- **Parts between regular levels exist.** -/
theorem exists_isPart (h : IsMorseFunctionOn W f a b) {d : ℝ} (hac : a ≤ c) (hcd : c < d)
    (hdb : d ≤ b) (hc : ∀ x, f x = c → ¬ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x)
    (hd : ∀ x, f x = d → ¬ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x) :
    ∃ (A B : ClosedOrientedManifold m) (V : BordismB A B) (j : V.carrier → W.carrier),
      IsPart W f c d V j := by
  obtain ⟨A, B, V, j, hV⟩ : ∃ (A B : ClosedOrientedManifold m) (V : BordismB A B)
      (j : V.carrier → W.carrier), IsPart W f c b V j := by
    rcases hac.eq_or_lt with rfl | hac
    · exact ⟨M, N, W, id, h.isPart_id⟩
    · obtain ⟨L, W₁, W₂, j₁, j₂, -, -, hP, -⟩ := h.exists_cut hac (hcd.trans_le hdb) hc
      exact ⟨L, N, W₂, j₂, hP⟩
  rcases hdb.eq_or_lt with rfl | hdb
  · exact ⟨A, B, V, j, hV⟩
  · obtain ⟨hM, hcrit⟩ := hV.isMorseFunctionOn h
    obtain ⟨L, W₁, W₂, j₁, j₂, -, hP, -⟩ := hM.exists_cut hcd hdb
      fun v hv hv' => hd (j v) hv (hcrit.le hv' :)
    exact ⟨A, L, W₁, j ∘ j₁, hV.comp hP le_rfl hdb.le⟩

end IsMorseFunctionOn

/-- **Gluing two Morse functions**: Morse functions on two composable bordisms with the same
middle value make a Morse function on a gluing, of which the two bordisms are parts. -/
theorem exists_isGluing_isPart {W₁ : BordismB M L} {W₂ : BordismB L N} {f₁ : W₁.carrier → ℝ}
    {f₂ : W₂.carrier → ℝ} {a b c : ℝ} (h₁ : IsMorseFunctionOn W₁ f₁ a c)
    (h₂ : IsMorseFunctionOn W₂ f₂ c b) :
    ∃ (X : BordismB M N) (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier)
      (f : X.carrier → ℝ), IsGluing W₁ W₂ X j₁ j₂ ∧ IsMorseFunctionOn X f a b ∧
      f ∘ j₁ = f₁ ∧ f ∘ j₂ = f₂ ∧ IsPart X f a c W₁ j₁ ∧ IsPart X f c b W₂ j₂ ∧
      (Hom.mk W₁).comp (Hom.mk W₂) = Hom.mk X := by
  obtain ⟨X, j₁, j₂, hG⟩ := exists_isGluing W₁ W₂
  obtain ⟨ε₁, hε₁, ho⟩ := h₁.outCollar
  obtain ⟨ε₂, hε₂, hi⟩ := h₂.inCollar
  have hcoord : ∀ {s : ℝ}, 0 ≤ s → (Manifold.halfLineMk s).1 0 = s := fun hs =>
    Manifold.halfLineCoord_mk_of_nonneg hs
  have hv₁ : ∀ y, f₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) = c := fun y => by
    rw [ho _ (by rw [hcoord le_rfl]; exact hε₁), hcoord le_rfl, sub_zero]
  have hv₂ : ∀ y, f₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) = c := fun y => by
    rw [hi _ (by rw [hcoord le_rfl]; exact hε₂), hcoord le_rfl, add_zero]
  have hf : ∀ y, f₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) =
      f₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) := fun y => (hv₁ y).trans (hv₂ y).symm
  have hbic : ∀ q : ℝ × L.carrier, |q.1| < min ε₁ ε₂ →
      bicollar W₁ W₂ f₁ f₂ q = c + q.1 := fun q hq => by
    have hq' := abs_lt.1 hq
    unfold BordismB.bicollar
    split_ifs with hs
    · rw [ho _ (by rw [hcoord (neg_nonneg.2 hs)]; linarith [min_le_left ε₁ ε₂]),
        hcoord (neg_nonneg.2 hs), sub_neg_eq_add]
    · rw [hi _ (by rw [hcoord (not_le.1 hs).le]; linarith [min_le_right ε₁ ε₂]),
        hcoord (not_le.1 hs).le]
  set f := hG.desc f₁ f₂ with hfdef
  have hfl : f ∘ j₁ = f₁ := funext (hG.desc_left f₁ f₂)
  have hfr : f ∘ j₂ = f₂ := funext (hG.desc_right hf)
  have hsmooth : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f := by
    refine hG.contMDiff_desc hf h₁.contMDiff h₂.contMDiff fun y => ?_
    refine (((contDiff_const (c := c)).add contDiff_id).contMDiff.comp contMDiff_fst).contMDiffAt
      (x := ((0 : ℝ), y)) |>.congr_of_eventuallyEq (f₁ := bicollar W₁ W₂ f₁ f₂) ?_
    have hopen : IsOpen {q : ℝ × L.carrier | |q.1| < min ε₁ ε₂} :=
      isOpen_lt continuous_fst.abs continuous_const
    filter_upwards [hopen.mem_nhds (show |((0 : ℝ), y).1| < min ε₁ ε₂ by
      simpa using lt_min hε₁ hε₂)] with q hq
    exact hbic q hq
  have hval₁ : ∀ w, f (j₁ w) = f₁ w := hG.desc_left f₁ f₂
  have hval₂ : ∀ w, f (j₂ w) = f₂ w := hG.desc_right hf
  -- points of the seam are regular
  have hseam : ∀ y, ¬ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f
      (j₁ (W₁.outCollar (Manifold.halfLineMk 0, y))) := fun y => by
    refine Manifold.not_isCriticalPoint_of_comp_eventuallyEq (c := j₁ ∘ W₁.outCollar) (a := c)
      (σ := -1) (neg_ne_zero.2 one_ne_zero)
      ((hG.contMDiff_left.comp W₁.isLocalDiffeomorph_outCollar.contMDiff).mdifferentiableAt
        (by simp)) ?_
    filter_upwards [setOf_coord_lt_mem_nhds hε₁ y] with q hq
    rw [Function.comp_apply, Function.comp_apply, hval₁, ho q hq, neg_one_mul, ← sub_eq_add_neg]
    rfl
  have hM : IsMorseFunctionOn X f a b := by
    refine ⟨hsmooth, h₁.lt.trans h₂.lt, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨e, he, hj⟩ := hG.exists_inCollar
      obtain ⟨e', he', hi'⟩ := h₁.inCollar
      exact ⟨min e e', lt_min he he', fun p hp => by
        rw [← hj p (hp.trans_le (min_le_left _ _)), hval₁, hi' p (hp.trans_le (min_le_right _ _))]⟩
    · obtain ⟨e, he, hj⟩ := hG.exists_outCollar
      obtain ⟨e', he', ho'⟩ := h₂.outCollar
      exact ⟨min e e', lt_min he he', fun p hp => by
        rw [← hj p (hp.trans_le (min_le_left _ _)), hval₂, ho' p (hp.trans_le (min_le_right _ _))]⟩
    · rcases hG.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · rw [hval₁]
        by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
        · obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff W₁ w).1 hw
          rw [hv₁]
          exact ⟨h₁.lt, h₂.lt⟩
        · obtain ⟨h3, h4⟩ := h₁.mem_Ioo w fun hb => hx ((hG.left_mem_boundary_iff w).2 ⟨hb, hw⟩)
          exact ⟨h3, h4.trans h₂.lt⟩
      · rw [hval₂]
        by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
        · obtain ⟨y, rfl⟩ := (IsGluing.mem_inSeam_iff W₂ w).1 hw
          rw [hv₂]
          exact ⟨h₁.lt, h₂.lt⟩
        · obtain ⟨h3, h4⟩ := h₂.mem_Ioo w fun hb => hx ((hG.right_mem_boundary_iff w).2 ⟨hb, hw⟩)
          exact ⟨h₁.lt.trans h3, h4⟩
    · have hd : ∀ z, MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f z := fun z =>
        (hsmooth z).mdifferentiableAt (by simp)
      rcases hG.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · have hw : w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := fun hw => by
          obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff W₁ w).1 hw
          exact hseam y hx
        have hl := hG.isLocalDiffeomorphAt_left w hw
        have hc := (Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hl (hd _)).2 hx
        rw [hfl] at hc
        refine (Manifold.isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hl
          (Eventually.of_forall fun z => hsmooth z) (h₁.isInteriorPoint hc)
          ((hl.isInteriorPoint_iff (by simp)).1 (h₁.isInteriorPoint hc))).1 ?_
        rw [hfl]
        exact h₁.nondegenerate w hc
      · have hw : w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun hw => by
          obtain ⟨y, rfl⟩ := (IsGluing.mem_inSeam_iff W₂ w).1 hw
          rw [← hG.seam y] at hx
          exact hseam y hx
        have hl := hG.isLocalDiffeomorphAt_right w hw
        have hc := (Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hl (hd _)).2 hx
        rw [hfr] at hc
        refine (Manifold.isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hl
          (Eventually.of_forall fun z => hsmooth z) (h₂.isInteriorPoint hc)
          ((hl.isInteriorPoint_iff (by simp)).1 (h₂.isInteriorPoint hc))).1 ?_
        rw [hfr]
        exact h₂.nondegenerate w hc
  obtain ⟨hP₁, hP₂⟩ := hM.isPart_of_isGluing hG h₁.lt h₂.lt
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun q hq => (hG.desc_bicollar hf q).trans (hbic q hq)⟩
    (fun w hw => by
      rw [hval₁]
      refine lt_of_le_of_ne (h₁.apply_mem_Icc w).2 fun he => hw ?_
      by_cases hb : w ∈ (𝓡∂ (m + 1)).boundary W₁.carrier
      · rw [W₁.boundary_eq] at hb
        refine hb.resolve_left ?_
        rintro ⟨p, hp, rfl⟩
        have hp' : p = (Manifold.halfLineMk 0, p.2) := Prod.ext (Manifold.halfLine_ext
          (hp.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)) rfl
        rw [hp'] at he
        exact h₁.lt.ne ((h₁.isPart_id.apply_inEnd p.2).symm.trans he)
      · exact absurd he (h₁.mem_Ioo w hb).2.ne)
    (fun w hw => by
      rw [hval₂]
      refine lt_of_le_of_ne (h₂.apply_mem_Icc w).1 fun he => hw ?_
      by_cases hb : w ∈ (𝓡∂ (m + 1)).boundary W₂.carrier
      · rw [W₂.boundary_eq] at hb
        refine hb.resolve_right ?_
        rintro ⟨p, hp, rfl⟩
        have hp' : p = (Manifold.halfLineMk 0, p.2) := Prod.ext (Manifold.halfLine_ext
          (hp.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)) rfl
        rw [hp'] at he
        exact h₂.lt.ne' ((h₂.isPart_id.apply_outEnd p.2).symm.trans he.symm)
      · exact absurd he (h₂.mem_Ioo w hb).1.ne)
  exact ⟨X, j₁, j₂, f, hG, hM, hfl, hfr, hP₁, hP₂, Hom.mk_comp_mk_eq_of_isGluing hG⟩

end BordismPresentation
