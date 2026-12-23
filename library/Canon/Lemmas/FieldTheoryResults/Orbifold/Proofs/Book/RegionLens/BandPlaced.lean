/-
Bands placed in a lens are regular.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PlacementRegular
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.BookChart
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Straightened
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.JoinRegular
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensBand

/-!
# The charts of the lenses are positive

Inside, the chart of a lens is the straight point of the chart of the region at a time decreasing
with the height.  The first has a positive Jacobian at every height and straight coordinates
reverse the orientation, so the chart keeps it, and so does a band read through it in a bordism
placed as the complement of the handlebodies.

## Main results

* `FieldTheoryResults.Orbifold.IsLensFamily.regularAt_inside`: the chart of a lens keeps the orientation.
* `FieldTheoryResults.Orbifold.IsLensFamily.regularAt_band`: so does a band in the complement.
* `FieldTheoryResults.Orbifold.IsLensComplement.band_bottom`: at the bottom it runs along the collar.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff
open RibbonGraphB (spaceOrientation)
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookSchedule bookWord slots monodromy_bookWord)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (bookChart toSpace straightPoint straightDomain)

universe w' v'

noncomputable section

namespace FieldTheoryResults.Orbifold

section Inside

variable {n : ℕ} {ι : Type} {X : Type v'} [TopologicalSpace X] {x₀ : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {g a : ι → ℕ} {δ : ∀ j, RegionIndex (g j) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K : ι → ℝ × ℝ × ℝ → ℂ} {P : Presentation φ w t d V.orientation γ}
  {hL : IsRegionLayout w g a} {b κ : ℝ} {ρ : C(page n, ℝ)}
  {Φ : ∀ j, C(closedRounded (g j), V.carrier)} (hΦ : IsLensFamily P hL δ K b κ ρ Φ)
  (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅)
include hΦ hB

/-- **Inside a lens the chart is a local diffeomorphism that keeps the orientation.** -/
theorem IsLensFamily.regularAt_inside (j : ι) {p : ℝ × ℝ × ℝ} (hp : p ∈ openRounded (g j)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        (fun q => bookChart P.quot (bookWord w) (bookSchedule w).time
          (toSpace (K j q) (-(κ * q.2.2)))) p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt V.orientation
        (fun q => bookChart P.quot (bookWord w) (bookSchedule w).time
          (toSpace (K j q) (-(κ * q.2.2)))) p := by
  have : BoundarylessManifold (𝓡∂ (2 + 1)) V.carrier :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hB
  set L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => toSpace (K j q) (-(κ * q.2.2)) with hLdef
  have hy : p ∈ closedRounded (g j) := le_of_lt (show p.2.2 ^ 2 < _ from hp)
  -- the point is over the inside of the region, next to the seam
  obtain ⟨x, q, e, hlt, hin⟩ := hΦ.exists_of_mem_openRounded (y := ⟨p, hy⟩) hp
  have habs : |κ * p.2.2| < b := hΦ.depth_mul_abs_lt ⟨p, hy⟩
  have hb : 0 < b := (abs_nonneg _).trans_lt habs
  have hb4 := hΦ.margin_le
  have hmem : straightPoint (L p) ∈
      straightDomain (centres (bookWord w) ((bookSchedule w).time (Int.fract (L p).2.2))) := by
    have hz : straightPoint (L p) ∈ straightDomain (centres (bookWord w) 0) := by
      rw [show straightPoint (L p) = K j p from Complex.ext rfl rfl,
        show centres (bookWord w) 0 = slots n from funext fun k => Braid.strand_zero _ k, ← e]
      exact hin.2
    show straightPoint (L p) ∈
      straightDomain (centres (bookWord w) ((bookSchedule w).time (Int.fract (-(κ * p.2.2)))))
    obtain ⟨h₁, h₂⟩ := abs_lt.1 habs
    rcases le_or_gt (κ * p.2.2) 0 with h | h
    · rwa [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩, hΦ.time_start _ (by linarith)]
    · have e' : Int.fract (-(κ * p.2.2)) = -(κ * p.2.2) + 1 := by
        rw [← Int.fract_add_one, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
      rwa [e', hΦ.time_end _ (by linarith), Cell.centres_length, Cell.straightDomain_comp]
  obtain ⟨hC, hCo⟩ := Cell.isLocalDiffeomorphAt_bookChart P (monodromy_bookWord w) hb
    hΦ.time_start hΦ.time_end (Stages.contDiff_staircase _ _) hmem
  -- the Jacobian is negative
  have hK : ∀ᶠ v in 𝓝 p, ContDiffAt ℝ ∞ (K j) v :=
    eventually_of_mem ((isOpen_openRounded _).mem_nhds hp) fun v hv =>
      ((hΦ.isChart j).contDiffOn).contDiffAt ((isOpen_openRounded _).mem_nhds hv)
  have hLsm : ∀ᶠ v in 𝓝 p, ContDiffAt ℝ ∞ L v := hK.mono fun v hv =>
    (Complex.reCLM.contDiff.contDiffAt.comp v hv).prodMk
      ((Complex.imCLM.contDiff.contDiffAt.comp v hv).prodMk
        (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => -(κ * q.2.2)).contDiffAt)
  have hd : ∀ v, fderiv ℝ L p v =
      ((fderiv ℝ (K j) p v).re, (fderiv ℝ (K j) p v).im, -(κ * v.2.2)) := fun v => by
    have hk := (hK.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hs : HasFDerivAt (fun q : ℝ × ℝ × ℝ => -(κ * q.2.2))
        (-(κ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
      ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt).const_mul κ).neg
    rw [show fderiv ℝ L p = _ from
      ((Complex.reCLM.hasFDerivAt.comp p hk).prodMk
        ((Complex.imCLM.hasFDerivAt.comp p hk).prodMk hs)).fderiv]
    rfl
  have hneg : RibbonGraphB.det3 (fderiv ℝ L p (1, 0, 0)) (fderiv ℝ L p (0, 1, 0))
      (fderiv ℝ L p (0, 0, 1)) < 0 := by
    rw [hd, hd, hd]
    simp only [RibbonGraphB.det3, mul_zero, mul_one, neg_zero]
    nlinarith [mul_pos ((hΦ.isChart j).cross_pos p hp) hΦ.depth_pos]
  have hLd := DefectTQFT.isLocalDiffeomorphAt_of_det3_ne_zero hLsm hneg.ne
  refine ⟨IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) V.carrier hLd hC,
    hCo.comp ?_ (hC.mdifferentiableAt (by simp)) (hLd.mdifferentiableAt (by simp))⟩
  refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl (D := fderiv ℝ L p)
    mfderiv_eq_fderiv ?_
  have hdet := (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord).det_comp
    (fderiv ℝ L p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord)
  rw [Module.Basis.det_self, mul_one, RibbonGraphB.det_spaceBasis] at hdet
  simp only [Function.comp_apply, RibbonGraphB.spaceBasis_apply.1,
    RibbonGraphB.spaceBasis_apply.2.1, RibbonGraphB.spaceBasis_apply.2.2,
    ContinuousLinearMap.coe_coe] at hdet
  rw [← hdet]
  exact hneg

end Inside

section Band

variable {n : ℕ} {ι : Type} {X : Type v'} [TopologicalSpace X] {x₀ : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ A₀ A₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {g a : ι → ℕ} {δ : ∀ j, RegionIndex (g j) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K : ι → ℝ × ℝ × ℝ → ℂ} {P : Presentation φ w t d V.orientation γ}
  {hL : IsRegionLayout w g a} {m κ : ℝ} {ρ : C(page n, ℝ)}
  {Φ : ∀ j, C(closedRounded (g j), V.carrier)} {W : BordismB A₀ A₁}
  {e : ∀ i, (atomSurface (g i)).surface.carrier → A₀.carrier} {j : C(W.carrier, V.carrier)}
  (hW : IsLensComplement Φ W e j) {i : ι}
  {b : C((BordismB.cylinder (atomSurface (g i)).surface).carrier, closedRounded (g i))}
  {β : C((BordismB.cylinder (atomSurface (g i)).surface).carrier, W.carrier)}
  (hβ : ∀ z, j (β z) = Φ i (b z))
include hW hβ

/-- **A band read in the complement is a local diffeomorphism that keeps the orientation** where
the band is one in space. -/
theorem IsLensFamily.regularAt_band (hΦ : IsLensFamily P hL δ K m κ ρ Φ)
    (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅)
    {z : (BordismB.cylinder (atomSurface (g i)).surface).carrier}
    (hz : β z ∉ (𝓡∂ (2 + 1)).boundary W.carrier) (hopen : (b z).1 ∈ openRounded (g i))
    (hd : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun z => (b z).1) z)
    (ho : (BordismB.cylinder (atomSurface (g i)).surface).orientation.PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (fun z => (b z).1) z) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ β z ∧
      (BordismB.cylinder (atomSurface (g i)).surface).orientation.PreservesAt
        W.orientation β z := by
  obtain ⟨hF, hFo⟩ := hΦ.regularAt_inside hB i hopen
  obtain ⟨hjd, hjo⟩ := hW.regular _ hz
  have heq : (fun z => bookChart P.quot (bookWord w) (bookSchedule w).time
      (toSpace (K i (b z).1) (-(κ * (b z).1.2.2)))) =ᶠ[𝓝 z] j ∘ β := by
    filter_upwards [(continuous_subtype_val.comp b.continuous).continuousAt.preimage_mem_nhds
      ((isOpen_openRounded _).mem_nhds hopen)] with y hy
    rw [comp_apply, hβ, hΦ.apply_inside i (b y) hy]
  have hjβ := Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) V.carrier hd hF) heq
  have hβd := Manifold.isLocalDiffeomorphAt_of_comp_left hW.injective hjd hjβ
  refine ⟨hβd, Manifold.Orientation.PreservesAt.of_comp_left hjo ?_
    (hjd.mdifferentiableAt (by simp)) (hβd.mdifferentiableAt (by simp))⟩
  exact (Manifold.Orientation.PreservesAt.comp (f := fun z => (b z).1) hFo ho
    (hF.mdifferentiableAt (by simp))
    (hd.mdifferentiableAt (by simp))).congr_of_eventuallyEq heq

/-- **At its bottom a band runs along the collar of the complement.** -/
theorem IsLensComplement.band_bottom
    (hb : ∀ᶠ s in 𝓝[≥] (0 : ℝ), ∀ p,
      b ((BordismB.cylinder (atomSurface (g i)).surface).inCollar (Manifold.halfLineMk s, p)) =
        collarPoint (g i) p (-s)) :
    ∀ᶠ s in 𝓝[≥] (0 : ℝ), ∀ p,
      β ((BordismB.cylinder (atomSurface (g i)).surface).inCollar (Manifold.halfLineMk s, p)) =
        W.inCollar (Manifold.halfLineMk s, e i p) := by
  filter_upwards [hb, hW.collar i] with s hs hs' p
  exact hW.injective (by rw [hβ, hs, hs' p])

end Band

end FieldTheoryResults.Orbifold

end
