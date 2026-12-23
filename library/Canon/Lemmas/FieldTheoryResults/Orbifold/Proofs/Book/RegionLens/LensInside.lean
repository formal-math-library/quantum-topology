/-
Inside, the lenses of a layout are charts.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PlacementRegular
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensFamily

/-!
# The inside of a lens

Inside, a lens is the chart of its region with the depth, in the straight coordinates of the book
next to the seam, so it is a local diffeomorphism there.

## Main results

* `FieldTheoryResults.Orbifold.IsLensFamily.exists_isLocalDiffeomorphAt`: the local diffeomorphism.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookSchedule bookWord slots monodromy_bookWord)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (bookChart toSpace straightPoint straightDomain)

universe w' v'

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} {ι : Type} {X : Type v'} [TopologicalSpace X] {x₀ : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {g a : ι → ℕ} {δ : ∀ j, RegionIndex (g j) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K : ι → ℝ × ℝ × ℝ → ℂ} {P : Presentation φ w t d V.orientation γ}
  {hL : IsRegionLayout w g a} {b κ : ℝ} {ρ : C(page n, ℝ)}
  {Φ : ∀ j, C(closedRounded (g j), V.carrier)}

/-- **Inside, a lens is a local diffeomorphism.** -/
theorem IsLensFamily.exists_isLocalDiffeomorphAt (hΦ : IsLensFamily P hL δ K b κ ρ Φ) (j : ι)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ openRounded (g j)) :
    ∃ F : ℝ × ℝ × ℝ → V.carrier,
      (∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, ∀ hq : q ∈ closedRounded (g j), Φ j ⟨q, hq⟩ = F q) ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ F p := by
  set S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => toSpace (K j q) (-(κ * q.2.2))
  have hO := (isOpen_openRounded (g j)).mem_nhds hp
  refine ⟨bookChart P.quot (bookWord w) (bookSchedule w).time ∘ S,
    Filter.mem_of_superset hO fun q hq hq' => hΦ.apply_inside j ⟨q, hq'⟩ hq, ?_⟩
  -- the straight coordinates are a chart at the point
  have hc : p ∈ closedRounded (g j) := le_of_lt (α := ℝ) hp
  obtain ⟨x, q, e, -, hin⟩ := hΦ.exists_of_mem_openRounded (j := j) (y := ⟨p, hc⟩) hp
  have hdom : straightPoint (S p) ∈ straightDomain (centres (bookWord w) 0) := by
    rw [show straightPoint (S p) = K j p from Complex.ext rfl rfl, ← e,
      show centres (bookWord w) 0 = slots n from funext fun k => Braid.strand_zero _ k]
    exact hin.2
  have hb := abs_lt.1 (hΦ.depth_mul_abs_lt (j := j) ⟨p, hc⟩)
  have hb4 := hΦ.margin_le
  have hfract : straightPoint (S p) ∈
      straightDomain (centres (bookWord w) ((bookSchedule w).time (Int.fract (S p).2.2))) := by
    have ht : (S p).2.2 = -(κ * p.2.2) := rfl
    rcases le_or_gt 0 (S p).2.2 with h | h
    · rwa [Int.fract_eq_self.2 ⟨h, by linarith⟩, hΦ.time_start _ (by linarith)]
    · have e : Int.fract (S p).2.2 = (S p).2.2 + 1 := by
        rw [← Int.fract_add_one, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
      rwa [e, hΦ.time_end _ (by linarith), Cell.centres_length, Cell.straightDomain_comp]
  -- the chart of the region with the depth
  have hsm : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ S q := Filter.mem_of_superset hO fun q hq => by
    have hK := (hΦ.isChart j).contDiffOn.contDiffAt ((isOpen_openRounded _).mem_nhds hq)
    exact (Complex.reCLM.contDiff.contDiffAt.comp q hK).prodMk
      ((Complex.imCLM.contDiff.contDiffAt.comp q hK).prodMk
        (contDiffAt_const.mul (contDiffAt_snd.comp q contDiffAt_snd)).neg)
  have hKd := ((hΦ.isChart j).contDiffOn.contDiffAt hO).differentiableAt (by simp) |>.hasFDerivAt
  have hd : HasFDerivAt S ((Complex.reCLM.comp (fderiv ℝ (K j) p)).prod
      ((Complex.imCLM.comp (fderiv ℝ (K j) p)).prod (-(κ •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))) p :=
    (Complex.reCLM.hasFDerivAt.comp p hKd).prodMk ((Complex.imCLM.hasFDerivAt.comp p hKd).prodMk
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.const_mul κ).neg)
  refine IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) V.carrier
    (DefectTQFT.isLocalDiffeomorphAt_of_det3_ne_zero hsm ?_)
    (Cell.isLocalDiffeomorphAt_bookChart P (monodromy_bookWord w) (δ := b)
      (by linarith) hΦ.time_start hΦ.time_end (Stages.contDiff_staircase _ _) hfract).1
  have hκ := mul_pos hΦ.depth_pos ((hΦ.isChart j).cross_pos p hp)
  rw [hd.fderiv]
  simp only [RibbonGraphB.det3, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', neg_apply, smul_apply,
    smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
  intro h
  linarith

end FieldTheoryResults.Orbifold

end
