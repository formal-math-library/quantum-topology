import Canon.CobordismLow.Framed.TwoBordism
import Canon.Lemmas.CobordismLow.Submanifold

/-!
# Framings over a band of heights in which a surface is a product

If a framed surface is, over a band of heights, the product of an interval with its part at one
level, then the framing read at that level frames the product of the line with that part, and the
framing of the surface is isotopic, by reparametrisation of the height inside the band, to one
which is constant in height near the level.

## Main definitions

* `CobordismLow.FramedSurface.level`: the height-invariant surface through a level.
* `CobordismLow.FramedSurface.reheight`: the framing read at reparametrised heights.

## Main results

* `CobordismLow.FramedSurface.isEquivalent_reheight`: reparametrising is an equivalence.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedSurface

/-- The heights strictly between two values. -/
def betweenHeights (a b : ℝ) : Set SurfaceSpace := {q | q.1 ∈ Ioo a b}

/-- The band between two heights is open. -/
theorem isOpen_betweenHeights (a b : ℝ) : IsOpen (betweenHeights a b) :=
  isOpen_Ioo.preimage continuous_fst

/-- The points between two heights are those above the one and below the other. -/
theorem betweenHeights_eq (a b : ℝ) : betweenHeights a b = aboveHeight a ∩ belowHeight b :=
  rfl

/-- Two framed surfaces with the same carrier are equivalent if an isotopy of framings joins the
framing of the first to that of the second. -/
theorem IsEquivalent.of_framingIsotopy {S T : FramedSurface} (hc : S.carrier = T.carrier)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) {H : ℝ → SurfaceSpace → Fin 2 → SurfaceSpace}
    (hH : T.IsFramingIsotopy K H) (h0 : ∀ p ∈ T.carrier, H 0 p = S.frame p)
    (h1 : ∀ p ∈ T.carrier, H 1 p = T.frame p) : S.IsEquivalent T := by
  refine ⟨K, hK, id, id, ⟨hc ▸ mapsTo_id _, hc ▸ mapsTo_id _, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    ⟨contDiffOn_id, contDiffOn_id⟩, ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, H, hH, fun p hp ↦ ?_, h1⟩
  funext i
  rw [h0 p hp]
  exact (fderivWithin_apply_of_eventuallyEq_id .rfl rfl
    ((S.isTangentFrame p (hc ▸ hp)).2.2 i)).symm

variable (S : FramedSurface) {k₁ k₂ c : ℝ}

/-- `S` is, between the heights `k₁` and `k₂`, the product with its part at the height `c`. -/
def IsProductOver (k₁ k₂ c : ℝ) : Prop :=
  c ∈ Ioo k₁ k₂ ∧ ∀ q ∈ betweenHeights k₁ k₂, q ∈ S.carrier ↔ (c, q.2) ∈ S.carrier

variable {S}

/-- In a product band, points at the other heights of the band are on the surface together. -/
theorem IsProductOver.mem_iff (h : S.IsProductOver k₁ k₂ c) {s : ℝ} (hs : s ∈ Ioo k₁ k₂)
    (u : ℝ × Ambient) : (s, u) ∈ S.carrier ↔ (c, u) ∈ S.carrier :=
  h.2 (s, u) hs

/-- Near a point at any height, the product through the level is a translate of the surface. -/
theorem IsProductOver.eventually_translate (h : S.IsProductOver k₁ k₂ c) {s : ℝ}
    (hs : s ∈ Ioo k₁ k₂) (p : SurfaceSpace) :
    ∀ᶠ q in 𝓝 p, q - (p.1 - s, (0 : ℝ × Ambient)) ∈ S.carrier ↔ (c, q.2) ∈ S.carrier := by
  have hopen : IsOpen {q : SurfaceSpace | q.1 - (p.1 - s) ∈ Ioo k₁ k₂} :=
    isOpen_Ioo.preimage (continuous_fst.sub continuous_const)
  filter_upwards [hopen.mem_nhds (show p.1 - (p.1 - s) ∈ Ioo k₁ k₂ by simpa using hs)] with q hq
  refine (h.2 (q - (p.1 - s, 0)) hq).trans ?_
  rw [show (q - (p.1 - s, (0 : ℝ × Ambient))).2 = q.2 from sub_zero _]

/-- The framing at any height of a product band frames the product through the level. -/
theorem IsProductOver.isTangentFrame (h : S.IsProductOver k₁ k₂ c) {s : ℝ} (hs : s ∈ Ioo k₁ k₂)
    {p : SurfaceSpace} (hp : (c, p.2) ∈ S.carrier) :
    IsTangentFrame {q : SurfaceSpace | (c, q.2) ∈ S.carrier} p (S.frame (s, p.2)) := by
  have ht := (S.isTangentFrame _ ((h.mem_iff hs _).2 hp)).translate (p.1 - s, (0 : ℝ × Ambient))
  rw [show ((s, p.2) : SurfaceSpace) + (p.1 - s, 0) = p by ext <;> simp] at ht
  exact (isTangentFrame_congr (h.eventually_translate hs p)).1 ht

/-- The height-invariant framed surface through the part of `S` at the level `c`, with the framing
read at that level. -/
def level (h : S.IsProductOver k₁ k₂ c) : FramedSurface where
  carrier := {q | (c, q.2) ∈ S.carrier}
  frame q := S.frame (c, q.2)
  isSubmanifold := IsSubmanifold.of_local fun p _ ↦
    ⟨_, S.isSubmanifold.translate (p.1 - c, (0 : ℝ × Ambient)),
      (h.eventually_translate h.1 p).mono fun _ hq ↦ hq.symm⟩
  contDiffOn_frame :=
    S.contDiffOn_frame.comp (contDiff_const.prodMk contDiff_snd).contDiffOn fun _ hq ↦ hq
  isTangentFrame _ hp := h.isTangentFrame h.1 hp
  frame_eq_zero _ hp := S.frame_eq_zero _ hp

/-- The surface through a level is invariant in height. -/
theorem isHeightInvariant_level (h : S.IsProductOver k₁ k₂ c) :
    (level h).IsHeightInvariant := by
  intro a
  have hsnd : ∀ q : SurfaceSpace, (q - (a, ((0, 0) : ℝ × Ambient))).2 = q.2 := fun q ↦ by simp
  refine FramedSurface.ext (Set.ext fun q ↦ ?_) (funext fun q ↦ ?_)
  · show (c, (q - (a, ((0, 0) : ℝ × Ambient))).2) ∈ S.carrier ↔ _
    rw [hsnd]
    rfl
  · show S.frame (c, (q - (a, ((0, 0) : ℝ × Ambient))).2) = _
    rw [hsnd]
    rfl

/-- A map of heights that moves heights only inside a band keeps each point of a surface which is
a product over that band on, or off, the surface. -/
theorem IsProductOver.mem_reheight_iff (h : S.IsProductOver k₁ k₂ c) {φ : ℝ → ℝ}
    (hout : ∀ s ∉ Ioo k₁ k₂, φ s = s) (hin : MapsTo φ (Ioo k₁ k₂) (Ioo k₁ k₂))
    (q : SurfaceSpace) : (φ q.1, q.2) ∈ S.carrier ↔ q ∈ S.carrier := by
  by_cases hq : q.1 ∈ Ioo k₁ k₂
  · rw [h.mem_iff (hin hq), h.2 q hq]
  · rw [hout _ hq]

/-- The framing read at reparametrised heights is a tangent frame. -/
theorem IsProductOver.isTangentFrame_reheight (h : S.IsProductOver k₁ k₂ c) {φ : ℝ → ℝ}
    (hout : ∀ s ∉ Ioo k₁ k₂, φ s = s) (hin : MapsTo φ (Ioo k₁ k₂) (Ioo k₁ k₂))
    {p : SurfaceSpace} (hp : p ∈ S.carrier) :
    IsTangentFrame S.carrier p (S.frame (φ p.1, p.2)) := by
  by_cases hq : p.1 ∈ Ioo k₁ k₂
  · refine (isTangentFrame_congr ?_).1 (h.isTangentFrame (hin hq) ((h.2 p hq).1 hp))
    exact ((isOpen_betweenHeights k₁ k₂).eventually_mem hq).mono fun q hq' ↦ (h.2 q hq').symm
  · simpa [hout _ hq] using S.isTangentFrame p hp

/-- A surface which is a product over a band, with its framing read at heights reparametrised
inside the band. -/
def reheight (h : S.IsProductOver k₁ k₂ c) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hout : ∀ s ∉ Ioo k₁ k₂, φ s = s) (hin : MapsTo φ (Ioo k₁ k₂) (Ioo k₁ k₂)) :
    FramedSurface where
  carrier := S.carrier
  frame q := S.frame (φ q.1, q.2)
  isSubmanifold := S.isSubmanifold
  contDiffOn_frame := S.contDiffOn_frame.comp
    ((hφ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun q hq ↦ (h.mem_reheight_iff hout hin q).2 hq
  isTangentFrame _ hp := h.isTangentFrame_reheight hout hin hp
  frame_eq_zero _ hp := S.frame_eq_zero _ (fun hq ↦ hp ((h.mem_reheight_iff hout hin _).1 hq))

/-- Reparametrising the heights inside a product band gives an equivalent framed surface, if the
framing does not depend on the height at the times outside an interval. -/
theorem isEquivalent_reheight (h : S.IsProductOver k₁ k₂ c) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hout : ∀ s ∉ Ioo k₁ k₂, φ s = s) (hin : MapsTo φ (Ioo k₁ k₂) (Ioo k₁ k₂)) {R : ℝ}
    (hR : ∀ q ∈ betweenHeights k₁ k₂, R < |q.2.1| → S.frame q = S.frame (c, q.2)) :
    S.IsEquivalent (reheight h hφ hout hin) := by
  set ψ : ℝ → ℝ → ℝ := fun τ s ↦ s + max 0 (min 1 τ) * (φ s - s)
  have hψout : ∀ τ, ∀ s ∉ Ioo k₁ k₂, ψ τ s = s := fun τ s hs ↦ by simp [ψ, hout s hs]
  have hψin : ∀ τ, MapsTo (ψ τ) (Ioo k₁ k₂) (Ioo k₁ k₂) := fun τ s hs ↦
    (convex_Ioo k₁ k₂).add_smul_sub_mem (t := max 0 (min 1 τ)) hs (hin hs)
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine IsEquivalent.of_framingIsotopy (H := fun τ q ↦ S.frame (ψ τ q.1, q.2)) rfl
    ((isCompact_Icc (a := k₁) (b := k₂)).prod (isCompact_Icc (a := -R) (b := R)))
    ⟨?_, fun τ ↦ ?_, fun τ p hp ↦ h.isTangentFrame_reheight (hψout τ) (hψin τ) hp,
      fun τ p _ hK ↦ ?_⟩ (fun p _ ↦ by simp [ψ]) fun p _ ↦ by simp [ψ, reheight]
  · have hg : Continuous fun x : ℝ × SurfaceSpace ↦ ((ψ x.1 x.2.1, x.2.2) : SurfaceSpace) := by
      have := hφ.continuous
      fun_prop
    exact S.contDiffOn_frame.continuousOn.comp hg.continuousOn
      fun x hx ↦ (h.mem_reheight_iff (hψout x.1) (hψin x.1) x.2).2 hx.2
  · exact S.contDiffOn_frame.comp (((contDiff_fst.add (contDiff_const.mul
      ((hφ.comp contDiff_fst).sub contDiff_fst))).prodMk contDiff_snd)).contDiffOn
      fun q hq ↦ (h.mem_reheight_iff (hψout τ) (hψin τ) q).2 hq
  · show S.frame (ψ τ p.1, p.2) = S.frame (φ p.1, p.2)
    by_cases hp : p.1 ∈ Ioo k₁ k₂
    · have ht : R < |p.2.1| := by
        by_contra ht
        exact hK ⟨Ioo_subset_Icc_self hp, abs_le.1 (not_lt.1 ht)⟩
      rw [hR (ψ τ p.1, p.2) (hψin τ hp) ht, hR (φ p.1, p.2) (hin hp) ht]
    · rw [hψout τ _ hp, hout _ hp]

end FramedSurface

open FramedSurface

namespace FramedTwoBordism

variable {X Y : FramedPoints} {M N : FramedBordism X Y} (S : FramedTwoBordism M N)

end FramedTwoBordism

end CobordismLow
