import Canon.CobordismLow.Framed.TwoBordism
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Isotopies of framings

Isotopies of framings relative to the outside of a part `K` of the plane can be reversed,
concatenated and reparametrised. Two framings are isotopic when all their convex combinations are
framings.

## Main definitions

* `CobordismLow.FramedSurface.FramingsIsotopic`: two framings are joined by an isotopy.
* `CobordismLow.FramedSurface.withFrame`: a surface with another framing.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

section TangentFrame

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} {S : Set V} {p : V}
  {v : Fin d → V}

/-- The image of a tangent frame under an injective linear map that keeps its vectors tangent is
a tangent frame. -/
theorem IsTangentFrame.linearMap_comp (hv : IsTangentFrame S p v) (L : V →ₗ[ℝ] V)
    (hL : Function.Injective L)
    (hmem : ∀ i, L (v i) ∈ Submodule.span ℝ (tangentConeAt ℝ S p)) :
    IsTangentFrame S p (fun i ↦ L (v i)) :=
  ⟨hv.1, hv.2.1.map' L (LinearMap.ker_eq_bot.2 hL), hmem⟩

end TangentFrame

namespace FramedSurface

variable {T : FramedSurface} {K K' : Set (ℝ × ℝ)}
  {A B C A' B' : SurfaceSpace → Fin 2 → SurfaceSpace}
  {H : ℝ → SurfaceSpace → Fin 2 → SurfaceSpace}

/-- An isotopy relative to the outside of `K` is one relative to the outside of any larger
set. -/
theorem IsFramingIsotopy.mono (h : T.IsFramingIsotopy K H) (hK : K ⊆ K') :
    T.IsFramingIsotopy K' H :=
  ⟨h.1, h.2.1, h.2.2.1, fun τ p hp hpK ↦ h.2.2.2 τ p hp fun hp' ↦ hpK (hK hp')⟩

/-- An isotopy reparametrised by a continuous change of parameter. -/
theorem IsFramingIsotopy.comp_param (h : T.IsFramingIsotopy K H) {r : ℝ → ℝ} (hr : Continuous r) :
    T.IsFramingIsotopy K fun τ ↦ H (r τ) :=
  ⟨h.1.comp ((hr.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun _ hx ↦ ⟨trivial, hx.2⟩,
    fun _ ↦ h.2.1 _, fun _ ↦ h.2.2.1 _, fun _ ↦ h.2.2.2 _⟩

/-- Two framings of the surface `T` are joined by an isotopy of framings relative to the outside
of `K`. -/
def FramingsIsotopic (T : FramedSurface) (K : Set (ℝ × ℝ))
    (A B : SurfaceSpace → Fin 2 → SurfaceSpace) : Prop :=
  ∃ H, T.IsFramingIsotopy K H ∧ EqOn (H 0) A T.carrier ∧ EqOn (H 1) B T.carrier

/-- A framing which is the given one outside `K` is isotopic to itself. -/
theorem framingsIsotopic_refl (hA : ContDiffOn ℝ ∞ A T.carrier)
    (hA' : ∀ p ∈ T.carrier, IsTangentFrame T.carrier p (A p))
    (hAK : ∀ p ∈ T.carrier, heightTime p ∉ K → A p = T.frame p) : T.FramingsIsotopic K A A :=
  ⟨fun _ ↦ A, ⟨hA.continuousOn.comp continuousOn_snd fun _ hx ↦ hx.2, fun _ ↦ hA, fun _ ↦ hA',
    fun _ ↦ hAK⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The framing of a surface is isotopic to itself. -/
theorem framingsIsotopic_frame (T : FramedSurface) (K : Set (ℝ × ℝ)) :
    T.FramingsIsotopic K T.frame T.frame :=
  framingsIsotopic_refl T.contDiffOn_frame T.isTangentFrame fun _ _ _ ↦ rfl

/-- Isotopies of framings can be run backwards. -/
theorem FramingsIsotopic.symm (h : T.FramingsIsotopic K A B) : T.FramingsIsotopic K B A := by
  obtain ⟨H, hH, h0, h1⟩ := h
  refine ⟨_, hH.comp_param (continuous_const.sub continuous_id : Continuous fun τ ↦ (1 : ℝ) - τ),
    fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · simp [h1 hp]
  · simp [h0 hp]

/-- Isotopies of framings can be concatenated. -/
theorem FramingsIsotopic.trans (h : T.FramingsIsotopic K A B) (h' : T.FramingsIsotopic K B C) :
    T.FramingsIsotopic K A C := by
  classical
  obtain ⟨H, hH, h0, h1⟩ := h
  obtain ⟨H', hH', h0', h1'⟩ := h'
  refine ⟨fun τ ↦ if τ ≤ 1 / 2 then H (2 * τ) else H' (2 * τ - 1), ⟨?_, fun τ ↦ ?_, fun τ ↦ ?_,
    fun τ ↦ ?_⟩, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hc : ContinuousOn (fun x : ℝ × SurfaceSpace ↦
        if x.1 ≤ 1 / 2 then H (2 * x.1) x.2 else H' (2 * x.1 - 1) x.2) (univ ×ˢ T.carrier) := by
      refine ContinuousOn.if ?_
        ((hH.comp_param (continuous_const_mul 2)).1.mono inter_subset_left)
        ((hH'.comp_param ((continuous_const_mul 2).sub continuous_const)).1.mono inter_subset_left)
      rintro x ⟨⟨-, hx⟩, hx'⟩
      have hhalf : x.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hx'
      norm_num [hhalf, h1 hx, h0' hx]
    exact hc.congr fun x _ ↦ ite_apply ..
  · by_cases hτ : τ ≤ 1 / 2 <;> simp only [hτ, if_true, if_false]
    exacts [hH.2.1 _, hH'.2.1 _]
  · by_cases hτ : τ ≤ 1 / 2 <;> simp only [hτ, if_true, if_false]
    exacts [hH.2.2.1 _, hH'.2.2.1 _]
  · by_cases hτ : τ ≤ 1 / 2 <;> simp only [hτ, if_true, if_false]
    exacts [hH.2.2.2 _, hH'.2.2.2 _]
  · norm_num [h0 hp]
  · norm_num [h1' hp]

/-- Isotopic framings stay isotopic relative to the outside of a larger set. -/
theorem FramingsIsotopic.mono (h : T.FramingsIsotopic K A B) (hK : K ⊆ K') :
    T.FramingsIsotopic K' A B :=
  let ⟨H, hH, h0, h1⟩ := h
  ⟨H, hH.mono hK, h0, h1⟩

/-- Isotopy of framings only depends on their values on the surface. -/
theorem FramingsIsotopic.congr (h : T.FramingsIsotopic K A B) (hA : EqOn A A' T.carrier)
    (hB : EqOn B B' T.carrier) : T.FramingsIsotopic K A' B' :=
  let ⟨H, hH, h0, h1⟩ := h
  ⟨H, hH, h0.trans hA, h1.trans hB⟩

/-- Two framings, equal to the given one outside `K`, all of whose convex combinations are
framings are isotopic. -/
theorem framingsIsotopic_of_segment (hA : ContDiffOn ℝ ∞ A T.carrier)
    (hB : ContDiffOn ℝ ∞ B T.carrier)
    (h : ∀ p ∈ T.carrier, ∀ r ∈ Icc (0 : ℝ) 1,
      IsTangentFrame T.carrier p ((1 - r) • A p + r • B p))
    (hAK : ∀ p ∈ T.carrier, heightTime p ∉ K → A p = T.frame p)
    (hBK : ∀ p ∈ T.carrier, heightTime p ∉ K → B p = T.frame p) :
    T.FramingsIsotopic K A B := by
  set c : ℝ → ℝ := fun τ ↦ max 0 (min 1 τ)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  refine ⟨fun τ p ↦ (1 - c τ) • A p + c τ • B p, ⟨?_, fun τ ↦ ?_, fun τ p hp ↦ ?_,
    fun τ p hp hpK ↦ ?_⟩, fun p _ ↦ ?_, fun p _ ↦ ?_⟩
  · exact ((continuous_const.sub (hc.comp continuous_fst)).continuousOn.smul
        (hA.continuousOn.comp continuousOn_snd fun _ hx ↦ hx.2)).add
      ((hc.comp continuous_fst).continuousOn.smul
        (hB.continuousOn.comp continuousOn_snd fun _ hx ↦ hx.2))
  · exact (hA.const_smul (1 - c τ)).add (hB.const_smul (c τ))
  · exact h p hp _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · change (1 - c τ) • A p + c τ • B p = T.frame p
    rw [hAK p hp hpK, hBK p hp hpK, ← add_smul, sub_add_cancel, one_smul]
  · simp [c]
  · simp [c]

/-- The framed surface with the same points and the framing `F`. -/
def withFrame (T : FramedSurface) (F : SurfaceSpace → Fin 2 → SurfaceSpace)
    (hF : ContDiffOn ℝ ∞ F T.carrier)
    (hF' : ∀ p ∈ T.carrier, IsTangentFrame T.carrier p (F p)) : FramedSurface where
  carrier := T.carrier
  frame := T.carrier.indicator F
  isSubmanifold := T.isSubmanifold
  contDiffOn_frame := hF.congr fun _ hp ↦ indicator_of_mem hp _
  isTangentFrame p hp := by rw [indicator_of_mem hp]; exact hF' p hp
  frame_eq_zero _ hp := indicator_of_notMem hp _

/-- The new framing, at a point of the surface. -/
theorem frame_withFrame (T : FramedSurface) (F : SurfaceSpace → Fin 2 → SurfaceSpace) (hF hF')
    {p : SurfaceSpace} (hp : p ∈ T.carrier) : (T.withFrame F hF hF').frame p = F p :=
  indicator_of_mem hp _

variable {e : SurfaceSpace} {φ ψ : SurfaceSpace → SurfaceSpace →L[ℝ] ℝ}

end FramedSurface

end CobordismLow
