/-
The first piece of a least Seifert surface has no two odd parts when hat homology modulo two has
rank at most one from the genus on.
-/
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.ExteriorFlow
import Canon.KnotFloer.Proofs.Fibred.SlabKnotEnd
import Canon.KnotFloer.Proofs.Fibred.TwoPartsKnotEnd

/-!
# No two parts in the first piece

Two odd parts of a flow of the exterior of a least Seifert surface cut along it pass to a thin cut
of the exterior with two meridians as sutures, over the slab of the surface and back along the
fingers to a knot end, where they avoid the middle fibres.  So the first piece of a knot with
positive genus whose hat homology modulo two has rank at most one at each level from the genus on
has no two parts.

## Main results

* `FarFloer.FibredDetection.isHatKnotComplex_of_unorientedEquivalent`
* `FarFloer.FibredDetection.not_hasTwoParts_firstPiece`
-/

noncomputable section

open Set Filter Function Topology
open Canon Canon.Sutured FloerAnalysis
open Metric (sphere)
open scoped Manifold ContDiff DirectSum

namespace FarFloer.FibredDetection

open SideFlow (mid)

/-- A hat complex of a knot is one of every knot isotopic to it up to the direction. -/
theorem isHatKnotComplex_of_unorientedEquivalent
    {K L : _root_.Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.UnorientedEquivalent L) {H : GridConcordance.FilteredComplex}
    (hH : GridConcordance.IsHatKnotComplex K H) : GridConcordance.IsHatKnotComplex L H := by
  have key : ∀ {J : _root_.Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      J.IsotopicB L → GridConcordance.IsHatKnotComplex J H →
        GridConcordance.IsHatKnotComplex L H := fun hi hJ =>
    ⟨hJ.1.imp fun _ ⟨G, hG⟩ => ⟨G, hG.of_isotopic hi⟩,
      fun n G hG => hJ.2 n G (hG.of_isotopic hi.symm)⟩
  exact (_root_.Knot.Link.unorientedEquivalent_iff.1 h).elim (key · hH)
    (key · hH.reverse)

variable {K : _root_.Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **No two parts in the first piece.** Let the hat homology modulo two of a knot of positive genus
have rank at most one at each level from the genus on.  Then the exterior of a least Seifert
surface of it, cut along the surface, has no two odd parts. -/
theorem not_hasTwoParts_firstPiece {H : GridConcordance.FilteredComplex}
    (hH : GridConcordance.IsHatKnotComplex K H)
    (hrank : ∀ a : ℤ, (_root_.Knot.genus K : ℤ) ≤ a → FloerAnalysis.Grid.levelRank H a ≤ 1)
    (hpos : 0 < _root_.Knot.genus K) {k : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : SeifertSurface k.toPeriodOneKnot.1} (hk : K.IsotopicB k.toSphere)
    (hF : F.HasGenus (_root_.Knot.genus K))
    {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
    (hX : IsSurfaceExterior F τ E φ) {ε : ℝ} (hε : E.IsAdmissibleWidth φ ε)
    {P₀ : Piece SphereThree} (hheight : P₀.height = E.cutHeight φ ε)
    (hsgn : ∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
      (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) :
    ¬ HasTwoParts sphereFlowOrientation P₀.height P₀.sign := by
  intro hP
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨E₁, hh, hf₁, hsign, hbd, hsheet⟩ := hX.exists_meridianExterior
  obtain ⟨δ, ⟨hadm₁, -, T, hTs, hT0, hT1, hTt⟩, hδ⟩ :=
    ((hX.eventually_exists_signFamily hh hsign hbd).and (Ioc_mem_nhdsGT hε.1)).exists
  have hcut : E₁.cutHeight φ δ = E.cutHeight φ δ := by
    funext x
    simp [Piece.cutHeight, hh]
  have hE0 := hε.2 ε ⟨hε.1, le_rfl⟩
  -- the two parts at a thin cut of the exterior with two meridians
  have t₁ : Transfers sphereFlowOrientation P₀.height P₀.sign (E.cutHeight φ ε) (E.cutSign φ) :=
    transfers_of_diffeomorph (Diffeomorph.refl (𝓡 3) SphereThree ∞)
      (fun x => Manifold.Orientation.preservesAt_id _ x) P₀.isCompactSide hE0.1 P₀.contMDiff_sign
      (Piece.contMDiff_cutSign hX.isSheet.contMDiff)
      (fun x hx hs => P₀.transverse x hx (by simp [hs])) hE0.2
      (fun x => by rw [hheight]; rfl) (fun x => by rw [hheight]; rfl)
      fun x hx => ⟨((hsgn x hx).1).symm, ((hsgn x hx).2).symm⟩
  have t₃ : Transfers sphereFlowOrientation (E.cutHeight φ δ) (E.cutSign φ) (E₁.cutHeight φ δ)
      (E₁.cutSign φ) := by
    have h := transfers_of_family (o := sphereFlowOrientation)
      (H := fun _ => E₁.cutHeight φ δ) (S := T)
      ((Piece.contMDiff_cutHeight hX.isSheet.contMDiff δ).comp contMDiff_snd) hTs
      (fun _ _ => (hadm₁.2 δ ⟨hadm₁.1, le_rfl⟩).1) hTt
    rw [hT0, hT1] at h
    rwa [hcut] at h ⊢
  obtain ⟨F₁, C₁, C₂, ⟨x, hx⟩, h₁, h₂, hd⟩ :=
    ((t₁.trans (transfers_of_mem hε hX.isSheet.contMDiff hδ)).trans t₃).hasTwoParts hP
  -- over the slab and back along the fingers to a knot end
  obtain ⟨C, f, htot, hav, -⟩ := exists_slabKnotEnd hX hh hsign hsheet hadm₁ F₁ hx
  refine false_of_twoParts_knotEnd C hX hpos hF (htot.image h₁) (htot.image h₂) ?_ ?_
    (isHatKnotComplex_of_unorientedEquivalent
      (hk.unorientedEquivalent_of_carrier_eq C.carrier_eq) hH) hrank
  · exact disjoint_image_image fun y hy z hz he => disjoint_left.1 hd hy
      ((htot.injOn (h₁.state y hy) (h₂.state z hz) he).symm ▸ hz)
  · rintro y (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) z
    exacts [hav w (h₁.state w hw) z, hav w (h₂.state w hw) z]

end FarFloer.FibredDetection

end
