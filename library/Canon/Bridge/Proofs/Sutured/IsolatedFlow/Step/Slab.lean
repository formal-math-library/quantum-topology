/-
A straight piece with a flow extended over the slab of its sheet.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.ExactSign
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Fingers.Transfer
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Isolation
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SlabReading

/-!
# Flows extended over the slab

A piece has a slab flow along a sheet when, at the end of a finger family of its sign, a side flow
extends a flow of a thin cut with an isolated state over the slab of the sheet, for a flow along
the sheet with vanishing pattern, and the slab reads as a middle band about it.  The extended state is isolated, so the piece has an isolated
flow.  If the flows along sheets with exact signs extend so over thin cuts, a straight piece with
a flow along its sheet and thin cuts with isolated flows has a slab flow.

## Main definitions

* `Canon.Sutured.Piece.HasSlabFlow`

## Main results

* `Canon.Sutured.Piece.HasSlabFlow.hasIsolatedFlow`
* `Canon.Sutured.Piece.exists_hasSlabFlow`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N}

/-- At the end of a finger family of the sign of `Q` a side flow extends, over the slab of the
sheet `φ = 1`, a flow of a thin cut with an isolated state, with one zero of each kind in the
middle and outside for each saddle of a flow along the sheet with vanishing pattern, and the slab
reads as a middle band about the sheet. -/
def HasSlabFlow (o : Manifold.Orientation (𝓡 3) N) (Q : Piece N) (φ : N → ℂ) : Prop :=
  ∃ (S : ℝ → N → ℝ) (δ : ℝ) (G : SheetFlow o Q.height (S 1) φ)
    (F : SideFlow o Q.height (S 1))
    (F₀ : SideFlow o (Q.cutHeight φ δ) fun x => cutGauge φ x * S 1 x - Q.height x * (φ x).im)
    (lo hi : SideFlow.SlabIndex F₀.size G.size ≃ Fin F.size) (x₀ : Set N)
    (c : ℝ),
    Q.IsSheet φ ∧ Q.IsFingerFamily φ S ∧ S 0 = Q.sign ∧ Q.IsAdmissibleWidth φ δ ∧
      G.HasVanishingPattern ∧ F.IsSlabExtension F₀ (Q.sheet φ) lo hi ∧ F₀.IsIsolated x₀ ∧
        F.IsSlabReading G lo hi c

variable [T2Space N] [CompactSpace N] [PreconnectedSpace N] {Q : Piece N} {φ : N → ℂ}

/-- A piece with a slab flow has an isolated flow. -/
theorem HasSlabFlow.hasIsolatedFlow (hQ : HasSlabFlow o Q φ) :
    HasIsolatedFlow o Q.height Q.sign := by
  obtain ⟨S, δ, G, F, F₀, lo, hi, x₀, c, hφ, hS, hS0, hδ, -, hE, hx₀, -⟩ := hQ
  have hend : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S 1) :=
    hS.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hiso := hE.isIsolated_extendedState Q.isCompactSide hend (hδ.2 δ ⟨hδ.1, le_rfl⟩).1
    (((contMDiff_cutGauge hφ.contMDiff).mul hend).sub
      (Q.isCompactSide.contMDiff.mul hφ.contMDiff_im)) hx₀
  have h := HasIsolatedFlow.of_family (H := fun _ => Q.height) (S := fun t => S (1 - t))
    (Q.isCompactSide.contMDiff.comp contMDiff_snd)
    (hS.contMDiff.comp (((contMDiff_const (c := (1 : ℝ))).sub contMDiff_fst).prodMk contMDiff_snd))
    (fun _ _ => Q.isCompactSide) (fun t _ => hS.transverse (1 - t))
    (o := o) (by simpa using ⟨F, _, hiso⟩)
  simpa [hS0] using h

/-- **The slab flow of a straight piece.**  If the flows along sheets whose sign is exact next to
the rim extend over thin cuts with isolated flows, thin cuts with isolated flows of a straight
piece with a flow along its sheet with vanishing pattern give it a slab flow. -/
theorem exists_hasSlabFlow
    (hextend : ∀ {Q : Piece N} {φ : N → ℂ} {S : ℝ → N → ℝ} (T : SheetTube Q.height φ),
      Q.IsSheet φ → Q.MeetsEdge φ → Q.filled = ∅ → Q.IsFingerFamily φ S →
      (∀ᶠ y in 𝓝ˢ (Q.rim φ), rateAlong T.field (S 1) y = 0) →
      ∀ G : SheetFlow o Q.height (S 1) φ,
        (∀ᶠ y in 𝓝ˢ (Q.rim φ), φ y = 1 → rateAlong G.field Q.height y = -(S 1 y)) →
        G.HasVanishingPattern →
        ∃ e > 0, ∀ δ ∈ Ioc 0 e, Q.IsAdmissibleWidth φ δ →
          HasIsolatedFlow o (Q.cutHeight φ δ)
            (fun x => cutGauge φ x * S 1 x - Q.height x * (φ x).im) →
          ∃ (F : SideFlow o Q.height (S 1))
            (F₀ : SideFlow o (Q.cutHeight φ δ)
              fun x => cutGauge φ x * S 1 x - Q.height x * (φ x).im)
            (lo hi : SideFlow.SlabIndex F₀.size G.size ≃ Fin F.size) (x₀ : Set N) (c : ℝ),
            F.IsSlabExtension F₀ (Q.sheet φ) lo hi ∧ F₀.IsIsolated x₀ ∧
              F.IsSlabReading G lo hi c)
    {v : N → EuclideanSpace ℝ (Fin 3)} (hφ : Q.IsSheet φ) (hm : Q.MeetsEdge φ)
    (hf : Q.filled = ∅)
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) N))
    (hvS : ∀ᶠ x in 𝓝ˢ (Q.sheet φ), φ x ∈ Complex.slitPlane ∧
      rateAlong v (fun y => (φ y).arg) x = 1)
    (hvR : ∀ᶠ x in 𝓝ˢ (Q.rim φ), rateAlong v Q.height x = 0 ∧ rateAlong v Q.sign x = 0)
    (G : SheetFlow o Q.height Q.sign φ) (hG : G.HasVanishingPattern) :
    ∃ e > 0, ∀ δ ∈ Ioc 0 e, Q.IsAdmissibleWidth φ δ →
      HasIsolatedFlow o (Q.cutHeight φ δ) (Q.cutSign φ) → HasSlabFlow o Q φ := by
  obtain ⟨T, rfl⟩ := exists_sheetTube Q.isCompactSide.contMDiff hφ.contMDiff hφ.norm_eq_one hv hvS
    (hvR.mono fun x hx => hx.1)
  obtain ⟨S, hS, hS0, -, hinv, hexact, G', hG', -, hpat⟩ :=
    G.exists_exactSign hφ T (hvR.mono fun x hx => hx.2)
  obtain ⟨e₁, he₁, hext⟩ := hextend T hφ hm hf hS hinv G' (hG'.symm ▸ hexact) (hpat hG)
  obtain ⟨e₂, he₂, hwidth⟩ := hS.exists_width_hasIsolatedFlow (o := o) hφ
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun δ hδ hadm hflow => ?_⟩
  obtain ⟨F, F₀, lo, hi, x₀, c, hE, hx₀, hread⟩ := hext δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ hadm
    (hwidth δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩ (hadm.2 δ ⟨hadm.1, le_rfl⟩).1
      (by rw [hS0]; exact hflow))
  exact ⟨S, δ, G', F, F₀, lo, hi, x₀, c, hφ, hS, hS0, hadm, hpat hG, hE, hx₀, hread⟩

end Canon.Sutured.Piece

end
