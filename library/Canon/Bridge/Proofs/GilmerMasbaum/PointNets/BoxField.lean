/-
The field of a box in the inner piece.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.LowerFields
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The field of a box in the inner piece

Coordinates of a half space in the inner piece with positive Jacobian in space give it a field:
the vertical of the coordinates in their box, and elsewhere the field which space shows as a fixed
vertical vector.  Along a curve off the boundary it is smooth when, where the curve leaves the
box, space shows the vertical of the coordinates as that vector.

## Main results

* `GilmerMasbaum.exists_boxField`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace GilmerMasbaum

open Canon (standardHandlebodyUnion openUnitInterval IsBoundaryCollar standardHandlebodyOrientation)
open Canon.Skein (vertical)
open Canon.Skein.LineKink (Space)

variable {g : ℕ} {S : BordismB.ExtendedSurface}
  {c : S.surface.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g]}
  (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation S.surface.toOther.reverse.orientation)
    (standardHandlebodyOrientation [g]) c)
  {p₀ : standardHandlebodyUnion [g]} {w : ℝ}

/-- The inner piece off its boundary is the open core in space. -/
theorem innerMap_mem_openCore {p : (innerPiece hc p₀ w).toBordismB.carrier}
    (hp : (𝓡∂ (2 + 1)).IsInteriorPoint p) : innerMap hc w p ∈ openCore c w := by
  have hmem : innerMap hc w p ∈ collarCore c w := (range_innerMap hc w).le (mem_range_self p)
  have hnf : innerMap hc w p ∉ frontier (collarCore c w) := by
    rw [frontier_collarCore hc, ← mem_boundary_innerPiece_iff]
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hp
  rw [← interior_collarCore hc]
  by_contra hni
  exact hnf ⟨subset_closure hmem, hni⟩

/-- **The field of a box.** -/
theorem exists_boxField [Nonempty S.surface.carrier]
    {ψ : Space → (innerPiece hc p₀ w).toBordismB.carrier}
    (hψ : ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ ψ {q | q 1 ≤ 2}) (hψi : InjOn ψ {q | q 1 ≤ 2})
    (hdet : ∀ q : Space, q 1 < 2 →
      0 < LinearMap.det (fderiv ℝ (innerMap hc w ∘ ψ) q).toLinearMap) (κ₀ : ℝ) :
    ∃ Z : (innerPiece hc p₀ w).toBordismB.carrier → Space,
      (∀ q : Space, q 1 < 2 → Z (ψ q) = mfderiv (𝓡 3) (𝓡∂ 3) ψ q vertical ∧
        (show Space from mfderiv (𝓡∂ (2 + 1)) (𝓡 3) (innerMap hc w) (ψ q) (Z (ψ q))) =
          fderiv ℝ (innerMap hc w ∘ ψ) q vertical) ∧
      (∀ p, (𝓡∂ (2 + 1)).IsInteriorPoint p → p ∉ ψ '' {q | q 1 < 2} →
        (show Space from mfderiv (𝓡∂ (2 + 1)) (𝓡 3) (innerMap hc w) p (Z p)) = κ₀ • vertical) ∧
      ∀ (γ : ℝ → (innerPiece hc p₀ w).toBordismB.carrier) (σ : ℝ),
        ContMDiffAt 𝓘(ℝ) (𝓡∂ (2 + 1)) ∞ γ σ → (𝓡∂ (2 + 1)).IsInteriorPoint (γ σ) →
        (γ σ ∈ ψ '' {q | q 1 < 2} ∨ ∀ᶠ s in 𝓝 σ, ∀ q : Space, q 1 < 2 → ψ q = γ s →
          fderiv ℝ (innerMap hc w ∘ ψ) q vertical = κ₀ • vertical) →
        ContMDiffAt 𝓘(ℝ) (𝓡∂ (2 + 1)).tangent ∞
          (fun s => (⟨γ s, Z (γ s)⟩ : TangentBundle (𝓡∂ (2 + 1)) _)) σ := by
  classical
  obtain ⟨R, hR, hRj⟩ := exists_innerRetraction (p₀ := p₀) hc (w := w)
  set U : Set Space := {q | q 1 < 2}
  have hU : IsOpen U := isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const
  have hψU : ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ ψ U := hψ.mono fun q (hq : q 1 < 2) => le_of_lt hq
  let Z : (innerPiece hc p₀ w).toBordismB.carrier → Space := fun p =>
    if h : p ∈ ψ '' U then mfderiv (𝓡 3) (𝓡∂ 3) ψ h.choose vertical
    else mfderiv (𝓡 3) (𝓡∂ (2 + 1)) R (innerMap hc w p) (κ₀ • vertical)
  have hj : ∀ z, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡 3) (innerMap hc w) z := fun z =>
    (contMDiff_innerMap (p₀ := p₀) hc w z).mdifferentiableAt (by simp)
  have hbox : ∀ q : Space, q 1 < 2 → Z (ψ q) = mfderiv (𝓡 3) (𝓡∂ 3) ψ q vertical := by
    intro q hq
    have h : ψ q ∈ ψ '' U := mem_image_of_mem _ hq
    have e : h.choose = q :=
      hψi (le_of_lt (show h.choose 1 < 2 from h.choose_spec.1)) hq.le h.choose_spec.2
    refine (dif_pos h).trans ?_
    exact congrArg (fun z => (mfderiv (𝓡 3) (𝓡∂ 3) ψ z vertical : Space)) e
  have himg : ∀ q : Space, q 1 < 2 →
      (show Space from mfderiv (𝓡∂ (2 + 1)) (𝓡 3) (innerMap hc w) (ψ q) (Z (ψ q))) =
        fderiv ℝ (innerMap hc w ∘ ψ) q vertical := by
    intro q hq
    rw [← mfderiv_eq_fderiv, mfderiv_comp q (hj _)
      ((hψU.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)), hbox q hq]
    rfl
  have hpull : ∀ p : (innerPiece hc p₀ w).toBordismB.carrier,
      (𝓡∂ (2 + 1)).IsInteriorPoint p → ∀ v : Space,
      (show Space from mfderiv (𝓡∂ (2 + 1)) (𝓡 3) (innerMap hc w) p
        (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) R (innerMap hc w p) v)) = v := by
    intro p hp v
    have hx := innerMap_mem_openCore hc hp
    have hRp : R (innerMap hc w p) = p :=
      injective_innerMap hc w (hRj _ (openCore_subset_collarCore w hx))
    have hRx := (hR.contMDiffAt (mem_of_superset ((isOpen_openCore hc w).mem_nhds hx)
      (openCore_subset_collarCore w))).mdifferentiableAt (by simp)
    have hev : innerMap hc w ∘ R =ᶠ[𝓝 (innerMap hc w p)] id :=
      eventually_of_mem ((isOpen_openCore hc w).mem_nhds hx) fun v hv =>
        hRj v (openCore_subset_collarCore w hv)
    have h := mfderiv_comp (innerMap hc w p) (hj _) hRx
    rw [hev.mfderiv_eq, mfderiv_id, hRp] at h
    exact (DFunLike.congr_fun h v).symm
  refine ⟨Z, fun q hq => ⟨hbox q hq, himg q hq⟩, fun p hp hn => ?_, fun γ σ hγ hint hcase => ?_⟩
  · rw [show Z p = _ from dif_neg hn]
    exact hpull p hp _
  have hγev : ∀ᶠ s in 𝓝 σ, innerMap hc w (γ s) ∈ openCore c w :=
    ((contMDiff_innerMap (p₀ := p₀) hc w).continuous.continuousAt.comp
      hγ.continuousAt).preimage_mem_nhds
        ((isOpen_openCore hc w).mem_nhds (innerMap_mem_openCore hc hint))
  rcases hcase with ⟨q₀, hq₀, hq₀σ⟩ | hcase
  · -- inside the box the coordinates of the curve are smooth
    set F : Space → Space := innerMap hc w ∘ ψ
    have hF : ContDiffAt ℝ ∞ F q₀ :=
      ((contMDiff_innerMap (p₀ := p₀) hc w).contMDiffAt.comp q₀
        (hψU.contMDiffAt (hU.mem_nhds hq₀))).contDiffAt
    set D := (fderiv ℝ F q₀).toContinuousLinearEquivOfDetNeZero
      (show (fderiv ℝ F q₀).det ≠ 0 from (hdet q₀ hq₀).ne')
    have hF' : HasFDerivAt F (D : Space →L[ℝ] Space) q₀ := by
      rw [show (D : Space →L[ℝ] Space) = fderiv ℝ F q₀ from rfl]
      exact (hF.differentiableAt (by simp)).hasFDerivAt
    set Φ := hF.toOpenPartialHomeomorph F hF' (by simp)
    have hmem : q₀ ∈ Φ.source := hF.mem_toOpenPartialHomeomorph_source hF' (by simp)
    have hlocal : ContDiffAt ℝ ∞ Φ.symm (F q₀) := hF.to_localInverse hF' (by simp)
    set G : ℝ → Space := fun s => innerMap hc w (γ s)
    have hG : ContDiffAt ℝ ∞ G σ :=
      ((contMDiff_innerMap (p₀ := p₀) hc w).contMDiffAt.comp σ hγ).contDiffAt
    have hGσ : G σ = F q₀ := (congrArg (innerMap hc w) hq₀σ).symm
    set r : ℝ → Space := fun s => Φ.symm (G s)
    have hr : ContDiffAt ℝ ∞ r σ := (hGσ ▸ hlocal).comp σ hG
    have hrσ : r σ = q₀ := by
      simp only [r, hGσ]
      exact Φ.left_inv hmem
    have hev : ∀ᶠ s in 𝓝 σ, r s ∈ U ∧ ψ (r s) = γ s := by
      have htarget : ∀ᶠ s in 𝓝 σ, G s ∈ Φ.target :=
        hG.continuousAt.preimage_mem_nhds
          (Φ.open_target.mem_nhds (hGσ ▸ Φ.map_source hmem))
      filter_upwards [hr.continuousAt.preimage_mem_nhds (hU.mem_nhds (hrσ.symm ▸ hq₀)),
        htarget] with s hs ht
      exact ⟨hs, injective_innerMap hc w (Φ.right_inv ht)⟩
    have hv : ContMDiffAt 𝓘(ℝ) (𝓡 3).tangent ∞
        (fun s : ℝ => (⟨r s, vertical⟩ : TangentBundle (𝓡 3) Space)) σ :=
      (Bundle.contMDiffAt_totalSpace
        (f := fun s : ℝ => (⟨r s, vertical⟩ : TangentBundle (𝓡 3) Space))).2
        ⟨hr.contMDiffAt, (contMDiffAt_const (c := (vertical : Space))).congr_of_eventuallyEq
          (Eventually.of_forall fun s => by simp)⟩
    have hT := (hψU.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hU.uniqueMDiffOn).contMDiffAt
      ((hU.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
        (show (⟨r σ, vertical⟩ : TangentBundle (𝓡 3) Space).1 ∈ U from hrσ.symm ▸ hq₀))
    refine (hT.comp σ hv).congr_of_eventuallyEq ?_
    filter_upwards [hev] with s hs
    simp only [comp_apply]
    rw [tangentMapWithin_eq_tangentMap (hU.uniqueMDiffWithinAt hs.1)
      ((hψU.contMDiffAt (hU.mem_nhds hs.1)).mdifferentiableAt (by simp))]
    simp only [tangentMap]
    rw [← hs.2, hbox _ hs.1]
  · -- outside it is the fixed vector
    have hO := isOpen_openCore hc w
    have hv : ContMDiffAt 𝓘(ℝ) (𝓡 3).tangent ∞
        (fun s : ℝ => (⟨innerMap hc w (γ s), κ₀ • vertical⟩ : TangentBundle (𝓡 3) Space)) σ :=
      (Bundle.contMDiffAt_totalSpace
        (f := fun s : ℝ =>
          (⟨innerMap hc w (γ s), κ₀ • vertical⟩ : TangentBundle (𝓡 3) Space))).2
        ⟨(contMDiff_innerMap (p₀ := p₀) hc w).contMDiffAt.comp σ hγ,
          (contMDiffAt_const (c := (κ₀ • vertical : Space))).congr_of_eventuallyEq
            (Eventually.of_forall fun s => by simp)⟩
    have hT := ((hR.mono (openCore_subset_collarCore w)).contMDiffOn_tangentMapWithin (m := ∞)
      le_rfl hO.uniqueMDiffOn).contMDiffAt ((hO.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
        (show (⟨innerMap hc w (γ σ), κ₀ • vertical⟩ : TangentBundle (𝓡 3) Space).1 ∈ openCore c w
          from innerMap_mem_openCore hc hint))
    refine (hT.comp σ hv).congr_of_eventuallyEq ?_
    filter_upwards [hcase, hγev] with s hs hsO
    simp only [comp_apply]
    rw [tangentMapWithin_eq_tangentMap (hO.uniqueMDiffWithinAt hsO) ((hR.contMDiffAt
      (mem_of_superset (hO.mem_nhds hsO) (openCore_subset_collarCore w))).mdifferentiableAt
        (by simp))]
    simp only [tangentMap]
    have hγs : R (innerMap hc w (γ s)) = γ s :=
      injective_innerMap hc w (hRj _ (openCore_subset_collarCore w hsO))
    refine Bundle.TotalSpace.ext hγs.symm (heq_of_eq ?_)
    show Z (γ s) = (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) R (innerMap hc w (γ s)) (κ₀ • vertical) : Space)
    by_cases hmem : γ s ∈ ψ '' U
    · obtain ⟨q, hq, hqs⟩ := hmem
      have hintq : (𝓡∂ (2 + 1)).IsInteriorPoint (γ s) := by
        refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
        obtain ⟨⟨u, x⟩, ⟨hu, -⟩, hux⟩ := (mem_boundary_innerPiece_iff hc w (γ s)).1 hb
        rw [← hux, lineCollar_mem_openCore_iff hc, show u = w from hu] at hsO
        exact lt_irrefl w hsO
      refine injective_mfderiv_innerMap hc w (γ s) ?_
      refine Eq.trans ?_ (hpull _ hintq _).symm
      rw [← hqs, ← hs q hq hqs]
      exact himg q hq
    · exact dif_neg hmem

end GilmerMasbaum

end
