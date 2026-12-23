/-
Spheres of a layer without a pair bound balls when those of its two parts do.
-/
import Canon.Bridge.Proofs.CassonGordon.CutAndPaste
import Canon.Bridge.Proofs.CassonGordon.Squeeze
import Canon.Bridge.Proofs.Waldhausen.InjectsInBody
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar

/-!
# Spheres of a layer without a pair

Suppose that the spheres of both open parts of a layer bound balls, that both parts have
compressing bands and that there is no pair.  A sphere of the layer without a ball has a parallel
copy without one.  Through the squeezes of the discs of the two bands each copy has, at every time,
a loop of one kind near the surface, by cutting and pasting; this contradicts the absence of a
pair just as for compressing discs of a boundary.

## Main results

* `CassonGordon.exists_parallelSphere`
* `CassonGordon.ballsIn_body`
-/

open Set Metric Filter Function Topology Canon
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace CassonGordon

open WaldhausenSphere

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] {h f₀ f₂ : N → ℝ}

omit [CompactSpace N] in
/-- A level sphere in an open set has a disjoint copy there under a diffeomorphism, and the two
together are nowhere dense. -/
theorem exists_parallelSphere {Z O : Set N} (hZ : IsLevelSphere Z) (hO : IsOpen O) (hZO : Z ⊆ O) :
    ∃ Ψ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N,
      Disjoint Z (Ψ '' Z) ∧ Ψ '' Z ⊆ O ∧ Dense (Z ∪ Ψ '' Z)ᶜ := by
  obtain ⟨U, f, hU, hf, hreg, hZf⟩ := hZ.exists_levelFunction
  obtain ⟨Φ, X, δ, Ω, hc, hZΩ, hΩU, hδ⟩ := exists_isFlowCollar hU hf hZ.isCompact
    (fun x hx => (hZf.subset hx).1) (fun x hx => hreg x (hZf.subset hx).1 (hZf.subset hx).2)
    fun x hx => (hZf.subset hx).2
  have hmove : ∀ x ∈ Z, ∀ t : ℝ, |t| < δ → t ≠ 0 → Φ t x ∉ Z := fun x hx t ht ht0 hmem => by
    have h2 := (hc.flow_mem (hZΩ hx) (hZf.subset hx).2 ht).2.1
    rw [(hZf.subset hmem).2] at h2
    exact ht0 h2.symm
  have hint : ∀ x ∈ Z, x ∈ closure Zᶜ := fun x hx => by
    refine mem_closure_of_tendsto (f := fun t => Φ t x) (b := 𝓝[≠] (0 : ℝ)) ?_ ?_
    · have ht : Continuous fun t => Φ t x :=
        hc.continuous_flow.comp (continuous_id.prodMk continuous_const)
      simpa only [hc.zero] using (ht.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (continuous_abs.continuousAt.eventually_mem
          (Iio_mem_nhds (show |(0 : ℝ)| < δ by simpa)))] with t ht ht'
      exact hmove x hx t ht' ht
  obtain ⟨ε, hε, hεδ, hεO⟩ : ∃ ε, 0 < ε ∧ ε < δ ∧ ∀ x ∈ Z, Φ ε x ∈ O := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ Z, Φ t x ∈ O :=
      hZ.isCompact.eventually_forall_of_forall_eventually fun x hx =>
        hc.continuous_flow.continuousAt.eventually_mem
          (hO.mem_nhds (by simpa only [hc.zero] using hZO hx))
    obtain ⟨t, ⟨htO, htδ⟩, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      ((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds) |>.and
      (self_mem_nhdsWithin (α := ℝ) (s := Ioi 0) (a := (0 : ℝ)))).exists
    exact ⟨t, ht0, htδ, htO⟩
  let Ψ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N :=
    { toFun := Φ ε
      invFun := Φ (-ε)
      left_inv := fun x => by rw [← hc.add, neg_add_cancel, hc.zero]
      right_inv := fun x => by rw [← hc.add, add_neg_cancel, hc.zero]
      contMDiff_toFun := hc.contMDiff_time ε
      contMDiff_invFun := hc.contMDiff_time (-ε) }
  refine ⟨Ψ, disjoint_left.2 fun y hy ⟨x, hx, hxy⟩ => ?_, image_subset_iff.2 hεO, ?_⟩
  · exact hmove x hx ε (by rwa [abs_of_pos hε]) hε.ne' ((show Φ ε x = y from hxy).symm ▸ hy)
  have hd : Dense Zᶜ := fun x =>
    (em (x ∈ Z)).elim (hint x) fun hx => subset_closure hx
  have hd' : Dense (Ψ '' Z)ᶜ := by
    show Dense (Ψ.toHomeomorph '' Z)ᶜ
    rw [← image_compl_eq Ψ.toHomeomorph.bijective]
    exact Ψ.toHomeomorph.surjective.denseRange.dense_image Ψ.toHomeomorph.continuous hd
  rw [compl_union]
  exact hd.inter_of_isOpen_left hd' hZ.isCompact.isClosed.isOpen_compl

/-- **Spheres of a layer without a pair**: if both open parts have spheres bounding balls and both
parts have compressing bands, the spheres of the open layer bound balls. -/
theorem ballsIn_body (hl : IsLayer f₀ h f₂) (hsi : ¬ HasPair f₀ h f₂)
    (ha : ∃ a : Band h, a.IsEssential ∧ a.IsNullIn (lower f₀ h))
    (hb : ∃ b : Band h, b.IsEssential ∧ b.IsNullIn (upper h f₂))
    (hA : BallsIn {x | f₀ x < 0 ∧ 0 < h x}) (hB : BallsIn {x | h x < 0 ∧ 0 < f₂ x}) :
    BallsIn {x | f₀ x < 0 ∧ 0 < f₂ x} := by
  intro Z hZ hZO
  by_contra hno
  obtain ⟨a, ha, haA⟩ := ha
  obtain ⟨b, hb, hbB⟩ := hb
  obtain ⟨ea, hea, hea', hea0, heaO, heaδ⟩ := exists_discChart_lower hl haA
  obtain ⟨eb, heb, heb', heb0, hebO, hebδ⟩ := exists_discChart_upper hl hbB
  set O : Set N := {x | f₀ x < 0 ∧ 0 < f₂ x}
  have hh := hl.contMDiff.continuous
  have hf0 := hl.contMDiff₀.continuous
  have hf2 := hl.contMDiff₂.continuous
  have hO : IsOpen O := (isOpen_lt hf0 continuous_const).inter (isOpen_lt continuous_const hf2)
  have hab : ∀ x, 0 ≤ f₀ x → 0 < f₂ x := fun x hx =>
    hl.pos_of_nonneg x (hl.pos_of_nonneg₀ x hx).le
  -- a sphere without ball has a kind
  have hkind : ∀ Y, IsLevelSphere Y → Y ⊆ O → ¬ BoundsSmoothBallIn univ Y →
      HasLoopNear (lower f₀ h) {x | h x = 0} (Y ∩ {x | h x = 0}) ∨
        HasLoopNear (upper h f₂) {x | h x = 0} (Y ∩ {x | h x = 0}) := by
    intro Y hY hYO hYno
    by_contra hcon
    simp only [not_or, HasLoopNear, not_forall, not_not] at hcon
    obtain ⟨⟨W₁, hW₁, hXW₁, hfill₁⟩, W₂, hW₂, hXW₂, hfill₂⟩ := hcon
    have hS : {x | x ∈ O ∧ h x = 0} = {x | h x = 0} := by
      ext x
      exact ⟨fun hx => hx.2, fun (hx : h x = 0) => ⟨⟨not_le.1 fun h0 =>
        (hl.pos_of_nonneg₀ x h0).ne' hx, hl.pos_of_nonneg x hx.ge⟩, hx⟩⟩
    refine hYno (boundsSmoothBallIn_of_cut (φ := h) (A := {x | f₀ x < 0 ∧ 0 < h x})
      (B := {x | h x < 0 ∧ 0 < f₂ x}) hO
      ((isOpen_lt hf0 continuous_const).inter (isOpen_lt continuous_const hh))
      ((isOpen_lt hh continuous_const).inter (isOpen_lt continuous_const hf2)) hO
      (disjoint_left.2 fun x hx hx' => hx.2.not_gt hx'.1) hl.contMDiff.contMDiffOn
      (fun x _ => hl.regular x) ?_ (fun x hx => ⟨And.right, fun h1 => ⟨hx.1, h1⟩⟩)
      (fun x hx => ⟨And.left, fun h1 => ⟨h1, hx.2⟩⟩) (hW₁.inter hW₂) ?_ ?_ hA hB hY hYO ?_)
    · ext x
      constructor
      · intro hx
        rcases lt_trichotomy (h x) 0 with h1 | h1 | h1
        exacts [.inl (.inr ⟨h1, hx.2⟩), .inr ⟨hx, h1⟩, .inl (.inl ⟨hx.1, h1⟩)]
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, -⟩)
        exacts [⟨h1, hl.pos_of_nonneg x h2.le⟩,
          ⟨not_le.1 fun h0 => (hl.pos_of_nonneg₀ x h0).not_gt h1, h2⟩, h1]
    · rw [hS]
      intro F hF hFA hFW
      refine hfill₁ F hF (hFA.mono_right ?_) (hFW.mono_right fun x hx => ⟨hx.1, hx.2.1⟩)
      rintro x (hx | hx)
      exacts [⟨hx.1.le, hx.2.le⟩, ⟨(hS.superset hx).1.1.le, hx.ge⟩]
    · rw [hS]
      intro F hF hFA hFW
      refine hfill₂ F hF (hFA.mono_right ?_) (hFW.mono_right fun x hx => ⟨hx.1, hx.2.2⟩)
      rintro x (hx | hx)
      exacts [⟨hx.1.le, hx.2.le⟩, ⟨hx.le, (hS.superset hx).1.2.le⟩]
    · rw [hS]
      exact fun x hx => ⟨hXW₁ hx, hXW₂ hx⟩
  -- two copies and the two motions
  obtain ⟨Ψ₀, hdisj, hΨO, hdense⟩ := exists_parallelSphere hZ hO hZO
  have hmaps : ∀ {e : OpenPartialHomeomorph (ℂ × ℝ) N},
      (∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ), 0 < -(f₀ (e p) * f₂ (e p))) →
        MapsTo e (closedBall 0 1 ×ˢ {0}) O := fun he p hp => (pos_neg_mul_iff hab _).1 (he p hp)
  have hKc : IsClosed (Z ∪ Ψ₀ '' Z) :=
    (hZ.isCompact.union (hZ.image Ψ₀).isCompact).isClosed
  obtain ⟨Φa, hΦa0, hΦaΨ, hΦa⟩ :=
    exists_smoothSqueeze hea hea' hea0 hO (hmaps heaO) hKc hdense
  obtain ⟨Φb, hΦb0, hΦbΨ, hΦb⟩ :=
    exists_smoothSqueeze heb heb' heb0 hO (hmaps hebO) hKc hdense
  have hinj : ∀ {Φ : C(I × N, N)}, (∀ t, ∃ Ψ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N,
      (∀ x ∉ O, Ψ x = x) ∧ ∀ x, Φ (t, x) = Ψ x) → ∀ t, Injective fun x => Φ (t, x) :=
    fun hΦ t => by
      obtain ⟨Ψ, -, hΨ⟩ := hΦ t
      intro x y hxy
      simp only [hΨ] at hxy
      exact Ψ.injective hxy
  refine not_forall_hasLoopNear hl hsi ha haA hb hbB hZ.isCompact (hZ.image Ψ₀).isCompact hdisj
    Φa Φb hΦa0 hΦb0 (hinj hΦaΨ) (hinj hΦbΨ) (fun x hx => heaδ ▸ hΦa x (.inl hx))
    (fun x hx => hebδ ▸ hΦb x (.inl hx)) fun Φ hΦ K hK t => ?_
  obtain ⟨Ψ, hΨfix, hΨ⟩ : ∃ Ψ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N,
      (∀ x ∉ O, Ψ x = x) ∧ ∀ x, Φ (t, x) = Ψ x := by
    rcases hΦ with rfl | rfl
    exacts [hΦaΨ t, hΦbΨ t]
  have hKb : IsLevelSphere K ∧ K ⊆ O ∧ ¬ BoundsSmoothBallIn univ K := by
    rcases hK with rfl | rfl
    · exact ⟨hZ, hZO, hno⟩
    · exact ⟨hZ.image Ψ₀, hΨO, fun hb =>
        hno (BoundsSmoothBallIn.of_image Ψ₀ (fun _ hy => absurd (mem_univ _) hy) hb)⟩
  simp only [hΨ]
  refine hkind _ (hKb.1.image Ψ) ?_ fun hb =>
    hKb.2.2 (BoundsSmoothBallIn.of_image Ψ (fun _ hy => absurd (mem_univ _) hy) hb)
  rintro _ ⟨x, hx, rfl⟩
  by_contra hn
  have hx' : Ψ x = x := Ψ.injective (hΨfix _ hn)
  change Ψ x ∉ O at hn
  rw [hx'] at hn
  exact hn (hKb.2.1 hx)

end CassonGordon
