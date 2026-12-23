/-
A figure shown by the straight picture of the edge, turned.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.MovedFigure
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Shown
import Canon.DefectTQFT.Proofs.FRS.Factorisation.StripMap
import Canon.Lemmas.Analysis.GermPush
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.EdgePicture.Straight

/-!
# Turning the straight picture in space

An isotopy of the plane supported in the open square, run along the thickness of the column and
complete near the slice, is a diffeomorphism of space.  Moved by it, a figure shown over a band by
planar lines and rectangles is shown there by their images and is unchanged off the band.  With
the isotopy of the turn this takes the straight picture of the edge to a drawing with the value of
the edge.

## Main results

* `DefectTQFT.FRS.exists_planeMoved`: a figure moved by an isotopy of the plane.
* `DefectTQFT.FRS.exists_edgePictureTurned`: the straight picture turned.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Function DGGPR Manifold CompactFamily
open RibbonGraphB (PlanarCurves Diagram det3 unitSquare IsSameCoupon smoothStep outward level)
open DGGPR.Spanning (column)
open scoped ContDiff Manifold Topology

noncomputable section

universe v

namespace DefectTQFT.FRS

section Plane

/-- The map which runs the isotopy `φ` along the thickness, complete near the middle. -/
def thickened (φ : ℝ → ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, φ (smoothStep (1 / 4) (1 / 3) p.1 * (1 - smoothStep (2 / 3) (3 / 4) p.1)) p.2)

variable {K : Set (ℝ × ℝ)} {φ : ℝ → ℝ × ℝ → ℝ × ℝ}

theorem thickened_eq_self (hφ : IsIsotopy K φ) {p : ℝ × ℝ × ℝ}
    (hp : p ∉ Icc (1 / 4 : ℝ) (3 / 4) ×ˢ K) : thickened φ p = p := by
  refine Prod.ext rfl ?_
  by_cases hs : p.1 ∈ Icc (1 / 4 : ℝ) (3 / 4)
  · exact hφ.eq_self _ _ fun h => hp ⟨hs, h⟩
  · rcases not_and_or.1 hs with h | h
    · show φ _ p.2 = _
      rw [RibbonGraphB.smoothStep_of_le (by norm_num) (not_le.1 h).le, zero_mul, hφ.zero]
    · show φ _ p.2 = _
      rw [RibbonGraphB.smoothStep_of_ge (a := 2 / 3) (by norm_num) (not_le.1 h).le, sub_self,
        mul_zero, hφ.zero]

theorem contDiff_thickened (hφ : IsIsotopy K φ) : ContDiff ℝ ∞ (thickened φ) :=
  contDiff_fst.prodMk (hφ.contDiff.comp
    ((((RibbonGraphB.contDiff_smoothStep _ _).comp contDiff_fst).mul
      (contDiff_const.sub ((RibbonGraphB.contDiff_smoothStep _ _).comp contDiff_fst))).prodMk
        contDiff_snd))

theorem bijective_thickened (hφ : IsIsotopy K φ) : Bijective (thickened φ) := by
  refine ⟨fun p q h => ?_, fun p => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have h₁ : p.1 = q.1 := h₁
    refine Prod.ext h₁ ((hφ.bijective
      (smoothStep (1 / 4) (1 / 3) q.1 * (1 - smoothStep (2 / 3) (3 / 4) q.1))).1 ?_)
    show φ _ p.2 = φ _ q.2
    have h₂ : φ _ p.2 = φ _ q.2 := h₂
    rw [h₁] at h₂
    exact h₂
  · obtain ⟨x, hx⟩ := (hφ.bijective
      (smoothStep (1 / 4) (1 / 3) p.1 * (1 - smoothStep (2 / 3) (3 / 4) p.1))).2 p.2
    exact ⟨(p.1, x), Prod.ext rfl hx⟩

/-- The differential of the thickened isotopy keeps the levels. -/
theorem fderiv_thickened (hφ : IsIsotopy K φ) (p : ℝ × ℝ × ℝ) :
    ∃ w : ℝ × ℝ, ∀ v : ℝ × ℝ × ℝ, fderiv ℝ (thickened φ) p v = (v.1,
      v.1 • w + fderiv ℝ (φ (smoothStep (1 / 4) (1 / 3) p.1 *
        (1 - smoothStep (2 / 3) (3 / 4) p.1))) p.2 v.2) := by
  have hd := (contDiff_thickened hφ).differentiable (by simp) p
  refine ⟨(fderiv ℝ (thickened φ) p (1, 0)).2, fun v => ?_⟩
  set τ := smoothStep (1 / 4) (1 / 3) p.1 * (1 - smoothStep (2 / 3) (3 / 4) p.1)
  have h₁ : (fderiv ℝ (thickened φ) p v).1 = v.1 := by
    have h : HasFDerivAt (fun q => (thickened φ q).1) _ p := hd.hasFDerivAt.fst
    exact congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] ℝ => L v) (h.unique hasFDerivAt_fst)
  have h₂ : ∀ x : ℝ × ℝ, (fderiv ℝ (thickened φ) p (0, x)).2 = fderiv ℝ (φ τ) p.2 x := fun x => by
    have h : HasFDerivAt (fun y => thickened φ (p.1, y))
        ((fderiv ℝ (thickened φ) p).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) p.2 :=
      hd.hasFDerivAt.comp (f := fun y => (p.1, y)) p.2 (hasFDerivAt_prodMk_right p.1 p.2)
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L x) (h.snd.unique
      ((hφ.contDiff_apply τ).differentiable (by simp) p.2).hasFDerivAt)
  refine Prod.ext h₁ ?_
  conv_lhs => rw [show v = v.1 • ((1, 0) : ℝ × ℝ × ℝ) + (0, v.2) from Prod.ext (by simp) (by simp)]
  rw [map_add, map_smul, Prod.snd_add, Prod.smul_snd, h₂]

theorem det3_thickened (hφ : IsIsotopy K φ) (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (thickened φ) p (1, 0, 0)) (fderiv ℝ (thickened φ) p (0, 1, 0))
      (fderiv ℝ (thickened φ) p (0, 0, 1)) := by
  obtain ⟨w, hw⟩ := fderiv_thickened hφ p
  set τ := smoothStep (1 / 4) (1 / 3) p.1 * (1 - smoothStep (2 / 3) (3 / 4) p.1)
  have h := hφ.det_pos τ p.2
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two] at h
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd] at h
  rw [hw, hw, hw]
  simp [det3]
  linarith

theorem thickened_middle (p : ℝ × ℝ) : thickened φ (1 / 2, p) = (1 / 2, φ 1 p) := by
  simp only [thickened]
  rw [RibbonGraphB.smoothStep_of_ge (a := 1 / 4) (by norm_num) (by norm_num),
    RibbonGraphB.smoothStep_of_le (b := 3 / 4) (by norm_num) (by norm_num), sub_zero,
    _root_.one_mul]

theorem fderiv_thickened_middle (hφ : IsIsotopy K φ) (p : ℝ × ℝ) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (thickened φ) (1 / 2, p) v = (v.1, fderiv ℝ (φ 1) p v.2) := by
  have he : thickened φ =ᶠ[𝓝 ((1 / 2, p) : ℝ × ℝ × ℝ)] fun q => (q.1, φ 1 q.2) := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds (Ioo_mem_nhds
      (show (1 / 3 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 2 / 3 by norm_num))] with q hq
    simp only [thickened]
    rw [RibbonGraphB.smoothStep_of_ge (a := 1 / 4) (by norm_num) hq.1.le,
      RibbonGraphB.smoothStep_of_le (b := 3 / 4) (by norm_num) hq.2.le, sub_zero, _root_.one_mul]
  have h : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (q.1, φ 1 q.2))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((fderiv ℝ (φ 1) p).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (1 / 2, p) :=
    hasFDerivAt_fst.prodMk (((hφ.contDiff_apply 1).differentiable (by simp) p).hasFDerivAt.comp
      (f := Prod.snd) ((1 / 2 : ℝ), p) (hasFDerivAt_snd (𝕜 := ℝ)))
  rw [he.fderiv_eq, h.fderiv]
  rfl

theorem mapLines_curveLines {C : Type*} (hφ : IsIsotopy K φ) {curve : ℝ → ℝ × ℝ}
    (hcurve : ContDiff ℝ ∞ curve) (I : Set ℝ) (Z : C) :
    mapLines (φ 1) (curveLines curve I Z) = curveLines (φ 1 ∘ curve) I Z := by
  have hd : ∀ s, deriv (φ 1 ∘ curve) s = fderiv ℝ (φ 1) (curve s) (deriv curve s) := fun s =>
    fderiv_comp_deriv s ((hφ.contDiff_apply 1).differentiable (by simp) _)
      (hcurve.differentiable (by simp) s)
  refine Set.ext fun e => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨s, hs, a, ha, rfl⟩, rfl⟩
    exact ⟨s, hs, a, ha, Prod.ext rfl (Prod.ext (by rw [hd]; exact map_smul _ a _) rfl)⟩
  · rintro ⟨s, hs, a, ha, rfl⟩
    exact ⟨_, ⟨s, hs, a, ha, rfl⟩, Prod.ext rfl (Prod.ext (by rw [hd]; exact map_smul _ a _) rfl)⟩

/-- An isotopy supported in the open square keeps the lines of the modules outside it. -/
theorem mapLines_bandLines {C : Type*} (hφ : IsIsotopy K φ) (hK : K ⊆ Ioo 0 1 ×ˢ Ioo 0 1)
    (M N : C) (a : ℝ) : mapLines (φ 1) (bandLines M N a) = bandLines M N a := by
  refine (image_congr fun e he => ?_).trans (image_id' _)
  have hne : e.1 ∉ K := fun h => he.2.2.elim (fun h' => (hK h).2.1.not_ge h')
    fun h' => (hK h).2.2.not_ge h'
  have hev : φ 1 =ᶠ[𝓝 e.1] id := hφ.eventually_eq_self 1 hne
  rw [hev.fderiv_eq, fderiv_id, hev.self_of_nhds]
  rfl

end Plane

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

omit [RigidCategory C] in
/-- **A figure moved by an isotopy of the plane** supported in the open square: off a band which
contains the square it is unchanged, and where it was shown by lines and rectangles it is shown by
their images. -/
theorem exists_planeMoved (D : Double X) (Γ : ColumnChart X) {K : Set (ℝ × ℝ)}
    {φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hφ : IsIsotopy K φ) (hK : K ⊆ Ioo 0 1 ×ˢ Ioo 0 1) :
    ∃ g : X.carrier × ℝ → X.carrier × ℝ,
      (∀ (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface) j,
        D.IsConnectingManifold W j → ∃ j', D.IsConnectingManifold W j' ∧
          ∀ T : BordismFigure C W.carrier, readFigure j' T = pushRead g (readFigure j T)) ∧
      ∀ S : Set X.carrier, (∀ p ∈ unitSquare, Γ p ∈ S) →
        ∀ F : Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
            TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
          Set ((unitSquare → X.carrier × ℝ) × Arrow C),
        figureOver Sᶜ (pushRead g F) = figureOver Sᶜ F ∧
        ∀ (L : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)) (B : Set ((unitSquare → ℝ × ℝ) × Arrow C)),
          (∀ e ∈ L, e.1 ∈ Γ.dom) → (∀ β ∈ B, ∀ q, β.1 q ∈ Γ.dom) → IsShownOver S F Γ L B →
          IsShownOver S (pushRead g F) Γ (mapLines (φ 1) L)
            ((fun β => (φ 1 ∘ β.1, β.2)) '' B) := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_isSpaceMap_columnMap D Γ
  obtain ⟨U, hUd, hΦ⟩ := hδ' δ ⟨hδ, le_rfl⟩
  set Φ := columnMap Γ δ with hΦdef
  set K₃ : Set (ℝ × ℝ × ℝ) := Icc (1 / 4 : ℝ) (3 / 4) ×ˢ K with hK₃def
  have hK₃c : IsCompact K₃ := isCompact_Icc.prod hφ.isCompact
  have hsq : K ⊆ unitSquare := hK.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hK₃ : K₃ ⊆ U := fun p hp => hΦ.column_subset
    ⟨⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, (hsq hp.2).1⟩,
      by linarith [(hsq hp.2).2.1], by linarith [(hsq hp.2).2.2]⟩
  obtain ⟨g, hgi, hgs, hg, hgout, hmove⟩ := hΦ.exists_moved (contDiff_thickened hφ)
    (bijective_thickened hφ) (det3_thickened hφ) hK₃c hK₃ fun p hp => thickened_eq_self hφ hp
  have hcl : IsClosed (Φ '' K₃) :=
    (hK₃c.image_of_continuousOn (hΦ.contMDiffOn.continuousOn.mono hK₃)).isClosed
  refine ⟨g, hmove, fun S hS F => ?_⟩
  have hK₃S : ∀ y ∈ Φ '' K₃, y.1 ∈ S := by
    rintro _ ⟨p, hp, rfl⟩
    exact hS _ (hsq hp.2)
  have hgS : ∀ y : X.carrier × ℝ, (g y).1 ∈ S ↔ y.1 ∈ S := fun y => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hy
      rw [hgout y fun h' => hy (hK₃S y h')] at h
      exact hy h
    · by_contra hy
      have := hgi (hgout _ fun h' => hy (hK₃S _ h'))
      exact hy (this.symm ▸ h)
  have hfix : ∀ z : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C, z.1.1 ∉ S →
      (⟨g z.1, mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g z.1 z.2.1,
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g z.1 z.2.2.1, z.2.2.2⟩ :
          Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
            TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) = z := fun z hz => by
    have hev : g =ᶠ[𝓝 z.1] id :=
      eventually_of_mem (hcl.isOpen_compl.mem_nhds fun h => hz (hK₃S _ h)) hgout
    exact Network.figurePoint_ext hev.self_of_nhds
      (by rw [hev.mfderiv_eq, mfderiv_id]; rfl) (by rw [hev.mfderiv_eq, mfderiv_id]; rfl)
  refine ⟨Prod.ext (Set.ext fun z => ⟨?_, fun hz => ?_⟩) (Set.ext fun x => ⟨?_, fun hx => ?_⟩),
    fun L B hL hB h => ?_⟩
  · rintro ⟨⟨z, hz, rfl⟩, hzS⟩
    have hzS : (g z.1).1 ∉ S := hzS
    have hn : z.1.1 ∉ S := fun h => hzS ((hgS _).2 h)
    dsimp only
    rw [hfix z hn]
    exact ⟨hz, hn⟩
  · exact ⟨⟨z, hz.1, hfix z hz.2⟩, hz.2⟩
  · rintro ⟨⟨x, hx, rfl⟩, hxS⟩
    have hn : ∀ q, (x.1 q).1 ∉ S := fun q h => hxS q ((hgS _).2 h)
    have he : (g ∘ x.1, x.2) = x := Prod.ext
      (funext fun q => hgout _ fun h' => hn q (hK₃S _ h')) rfl
    show (g ∘ x.1, x.2) ∈ (figureOver Sᶜ F).2
    rw [he]
    exact ⟨hx, hn⟩
  · exact ⟨⟨x, hx.1, Prod.ext (funext fun q => hgout _ fun h' => hx.2 q (hK₃S _ h')) rfl⟩, hx.2⟩
  -- the differential over the slice
  have hslice : ∀ p ∈ Γ.dom, ((1 / 2 : ℝ), p) ∈ U → g (Γ p, 0) = (Γ (φ 1 p), 0) ∧
      ∀ (w : ℝ × ℝ) (t : ℝ), (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (Γ p, 0)
          ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Γ p w, t) : EuclideanSpace ℝ (Fin 2) × ℝ) :
            EuclideanSpace ℝ (Fin 2) × ℝ) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Γ (φ 1 p) (fderiv ℝ (φ 1) p w), t) := by
    intro p hpd hp
    have hb := bijective_thickened hφ
    have hp' : ((1 / 2 : ℝ), φ 1 p) ∈ U := by
      rw [← thickened_middle]
      by_contra h
      exact h ((hb.1 (thickened_eq_self hφ fun h' => h (hK₃ h'))).symm ▸ hp)
    have e0 : Φ (1 / 2, p) = (Γ p, 0) := columnMap_half p
    refine ⟨by rw [← e0, hg _ hp, thickened_middle]; exact columnMap_half _, fun w t => ?_⟩
    have hd : ∀ q ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ q := fun q hq =>
      (hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen.mem_nhds hq)).mdifferentiableAt (by simp)
    have hev : g ∘ Φ =ᶠ[𝓝 ((1 / 2, p) : ℝ × ℝ × ℝ)] Φ ∘ thickened φ :=
      eventually_of_mem (hΦ.isOpen.mem_nhds hp) hg
    have hT : thickened φ (1 / 2, p) ∈ U := by rw [thickened_middle]; exact hp'
    have hv : ∀ v : ℝ × ℝ × ℝ,
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (Φ (1 / 2, p))
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (1 / 2, p) v) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (thickened φ (1 / 2, p))
          (fderiv ℝ (thickened φ) (1 / 2, p) v) : EuclideanSpace ℝ (Fin 2) × ℝ) := fun v => by
      have h1 := mfderiv_comp ((1 / 2 : ℝ), p) (hgs.mdifferentiableAt (by simp)) (hd _ hp)
      have h2 := mfderiv_comp ((1 / 2 : ℝ), p) (hd _ hT)
        ((contDiff_thickened hφ).contMDiff.mdifferentiableAt (by simp))
      rw [hev.mfderiv_eq, h2, mfderiv_eq_fderiv] at h1
      exact (congrArg (fun f => f v) h1).symm
    have hc := hv (t / (δ * 2), w)
    rw [fderiv_thickened_middle hφ, thickened_middle, hΦdef] at hc
    rw [mfderiv_columnMap hpd, mfderiv_columnMap (hUd _ hp'), columnMap_half] at hc
    have ht : δ * (2 * (t / (δ * 2))) = t := by field_simp
    rw [ht] at hc
    exact hc
  have hcoupon : ∀ β ∈ B, ∀ q, g (Γ (β.1 q), 0) = (Γ (φ 1 (β.1 q)), 0) := fun β hβ q => by
    by_cases hq : ((1 / 2 : ℝ), β.1 q) ∈ U
    · exact (hslice _ (hB β hβ q) hq).1
    have hn : β.1 q ∉ K := fun hk => hq (hK₃ ⟨⟨by norm_num, by norm_num⟩, hk⟩)
    rw [hφ.eq_self 1 _ hn, hgout]
    rintro ⟨p, hp, e⟩
    exact hn (Γ.injOn (hUd p (hK₃ hp)) (hB β hβ q) (congrArg Prod.fst e) ▸ hp.2)
  have hline : ∀ e ∈ L, g (Γ e.1, 0) = (Γ (φ 1 e.1), 0) ∧
      ∀ (w : ℝ × ℝ) (t : ℝ), (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (Γ e.1, 0)
          ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Γ e.1 w, t) : EuclideanSpace ℝ (Fin 2) × ℝ) :
            EuclideanSpace ℝ (Fin 2) × ℝ) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Γ (φ 1 e.1) (fderiv ℝ (φ 1) e.1 w), t) := fun e he => by
    by_cases hq : ((1 / 2 : ℝ), e.1) ∈ U
    · exact hslice _ (hL e he) hq
    have hn : e.1 ∉ K := fun hk => hq (hK₃ ⟨⟨by norm_num, by norm_num⟩, hk⟩)
    have hn' : ((Γ e.1, 0) : X.carrier × ℝ) ∉ Φ '' K₃ := by
      rintro ⟨p, hp, e'⟩
      exact hn (Γ.injOn (hUd p (hK₃ hp)) (hL e he) (congrArg Prod.fst e') ▸ hp.2)
    have hev : g =ᶠ[𝓝 (Γ e.1, 0)] id := eventually_of_mem (hcl.isOpen_compl.mem_nhds hn') hgout
    have hev' : φ 1 =ᶠ[𝓝 e.1] id := hφ.eventually_eq_self 1 hn
    refine ⟨by rw [hev.self_of_nhds, hev'.self_of_nhds]; rfl, fun w t => ?_⟩
    rw [hev.mfderiv_eq, mfderiv_id, hev'.fderiv_eq, hev'.self_of_nhds, fderiv_id]
    rfl
  have hsmul : ∀ e ∈ L, ∀ (c : ℝ) (w : ℝ × ℝ) (t : ℝ),
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (Γ e.1, 0)
          ((c • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Γ e.1 w, t) : EuclideanSpace ℝ (Fin 2) × ℝ) :
            EuclideanSpace ℝ (Fin 2) × ℝ) =
        (c • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Γ (φ 1 e.1) (fderiv ℝ (φ 1) e.1 w), t) :=
      fun e he c w t => by
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Γ e.1 (c • w) =
        c • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Γ e.1 w := map_smul _ c w
    have h2 := (hline e he).2 (c • w) t
    rw [h1] at h2
    refine h2.trans (Prod.ext ?_ rfl)
    rw [map_smul]
    exact map_smul _ c _
  constructor
  · refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨z, hz, rfl⟩, hzS⟩
      obtain ⟨e, he, β, hβ, c, rfl⟩ := h.lines.subset ⟨hz, (hgS _).1 hzS⟩
      obtain ⟨e₁, e₂⟩ := hline e he
      exact ⟨_, ⟨e, he, rfl⟩, β, hβ, c,
        Network.figurePoint_ext e₁ (e₂ _ _) (hsmul e he c e.2.1 β)⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, β, hβ, c, rfl⟩
      obtain ⟨e₁, e₂⟩ := hline e he
      obtain ⟨hz, hzS⟩ : (⟨(Γ e.1, 0),
          ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Γ e.1 e.2.1, 0) : EuclideanSpace ℝ (Fin 2) × ℝ),
          ((c • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Γ e.1 e.2.1, β) : EuclideanSpace ℝ (Fin 2) × ℝ),
          e.2.2⟩ : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
            TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈ (figureOver S F).1 :=
        h.lines.symm.subset ⟨e, he, β, hβ, c, rfl⟩
      refine ⟨⟨_, hz, Network.figurePoint_ext e₁ (e₂ _ _) (hsmul e he c e.2.1 β)⟩, ?_⟩
      · show (Γ (φ 1 e.1), (0 : ℝ)).1 ∈ S
        rw [← e₁]
        exact (hgS _).2 hzS
  · refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨⟨x, hx, rfl⟩, hxS⟩
      obtain ⟨β, hβ, hc, hsame⟩ := h.coupons.subset ⟨hx, fun q => (hgS _).1 (hxS q)⟩
      refine ⟨_, ⟨β, hβ, rfl⟩, hc, ?_⟩
      have := hsame.comp_left g
      rwa [show g ∘ (fun q => (Γ (β.1 q), (0 : ℝ))) = fun q => (Γ (φ 1 (β.1 q)), (0 : ℝ)) from
        funext (hcoupon β hβ)] at this
    · rintro ⟨_, ⟨β, hβ, rfl⟩, hc, ρ, hρ, hρ'⟩
      obtain ⟨hx, hxS⟩ : ((fun q => (Γ (β.1 (ρ q)), (0 : ℝ))), x.2) ∈ (figureOver S F).2 :=
        h.coupons.symm.subset ⟨β, hβ, hc, ρ, fun q => rfl, hρ'⟩
      have e : g ∘ (fun q => (Γ (β.1 (ρ q)), (0 : ℝ))) = x.1 :=
        funext fun q => (hcoupon β hβ (ρ q)).trans (hρ q).symm
      exact ⟨⟨_, hx, Prod.ext e rfl⟩, fun q => e ▸ (hgS _).2 (hxS q)⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (h.split x hx).imp (fun h' q => (hgS _).2 (h' q)) fun h' q hq => h' q ((hgS _).1 hq)

variable {θ : 𝟭 C ≅ 𝟭 C}

/-- **The straight picture of the edge turned.**  A connecting manifold moved by `g` reads the
figures pushed by `g`; this keeps what is off a band around the square and takes the straight
picture there to a drawing with the value of the edge. -/
theorem exists_edgePictureTurned (hθ : TensorCat.IsRibbon θ) (D : Double X) (Γ : ColumnChart X) :
    ∃ (g : X.carrier × ℝ → X.carrier × ℝ) (P : PlanarCurves edgeGraph),
      (∀ (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface) j,
        D.IsConnectingManifold W j → ∃ j', D.IsConnectingManifold W j' ∧
          ∀ T : BordismFigure C W.carrier, readFigure j' T = pushRead g (readFigure j T)) ∧
      (∀ {B M N : C} (vM : M ⟶ B ⊗ M) (vN : N ⟶ B ⊗ N) (p : B ⊗ B ⟶ 𝟙_ C),
        P.IsGood (edgeColouring vM vN p) (stripEnds M N) (stripEnds M N) ∧
          (∀ d, ∀ z ∈ unitSquare, fderiv ℝ (P.across d) z (0, 1) = 0) ∧
          ∀ T : Diagram (stripEnds M N) (stripEnds M N),
            T.shape = P.shape (edgeColouring vM vN p) →
            T.presentedVal hθ (isCentred_stripEnds M N) (isCentred_stripEnds M N) =
              (edgeDrawing vM vN p).presentedVal hθ (isCentred_stripEnds M N)
                (isCentred_stripEnds M N)) ∧
      ∀ S : Set X.carrier, (∀ p ∈ unitSquare, Γ p ∈ S) →
        ∀ F : Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
            TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
          Set ((unitSquare → X.carrier × ℝ) × Arrow C),
        figureOver Sᶜ (pushRead g F) = figureOver Sᶜ F ∧
        ∀ (col : edgeGraph.Colouring C) (M N : C) (a : ℝ),
          (∀ e ∈ bandLines M N a, e.1 ∈ Γ.dom) →
          IsShownOver S F Γ
            ((⋃ i, curveLines (straightCurve i) (Icc 0 1) (col.ribbon i)) ∪ bandLines M N a)
            (range fun d => ((fun z : unitSquare => straightSquare d z),
              Arrow.mk (col.coupon d))) →
          IsShownOver S (pushRead g F) Γ
            ((⋃ i, curveLines (P.curve i) (Icc 0 1) (col.ribbon i)) ∪ bandLines M N a)
            (range fun d => ((fun z : unitSquare => P.square d z), Arrow.mk (col.coupon d))) := by
  obtain ⟨K, φ, hφ, hK, hcurve, hsquare⟩ := exists_isIsotopy_straight
  obtain ⟨g, hmove, hg⟩ := exists_planeMoved D Γ hφ hK
  refine ⟨g, edgeTurnFamily 1, hmove, fun vM vN p =>
    ⟨edgeTurnFamily_isGood (right_mem_Icc.2 zero_le_one) vM vN p, fun d z _ => ?_,
      presentedVal_edgeTurnFamily hθ vM vN p⟩, fun S hS F => ⟨(hg S hS F).1, ?_⟩⟩
  · exact (RibbonGraphB.fderiv_across_gridCurves (G := edgeGraph) d z (0, 1)).trans (by simp)
  intro col M N a hband h
  have hsq : unitSquare ⊆ Γ.dom := unitSquare_subset_columnRect.trans Γ.rect_subset
  have h' := (hg S hS F).2 _ _ (fun e he => ?_) (fun β hβ q => ?_) h
  · have hL : mapLines (φ 1) ((⋃ i, curveLines (straightCurve i) (Icc 0 1) (col.ribbon i)) ∪
        bandLines M N a) = (⋃ i, curveLines ((edgeTurnFamily 1).curve i) (Icc 0 1) (col.ribbon i)) ∪
          bandLines M N a := by
      rw [mapLines, image_union, image_iUnion]
      refine congrArg₂ _ (iUnion_congr fun i => ?_) (mapLines_bandLines hφ hK M N a)
      show mapLines (φ 1) _ = _
      rw [mapLines_curveLines hφ (contDiff_straightCurve i)]
      exact congrArg (fun c => curveLines c (Icc 0 1) (col.ribbon i)) (funext (hcurve i))
    rw [hL, ← range_comp] at h'
    have hB : ((fun β : (unitSquare → ℝ × ℝ) × Arrow C => (φ 1 ∘ β.1, β.2)) ∘ fun d =>
        ((fun z : unitSquare => straightSquare d z), Arrow.mk (col.coupon d))) = fun d =>
        ((fun z : unitSquare => (edgeTurnFamily 1).square d z), Arrow.mk (col.coupon d)) :=
      funext fun d => Prod.ext (funext fun z => hsquare d z z.2) rfl
    rw [hB] at h'
    exact h'
  · rcases he with he | he
    · obtain ⟨i, s, hs, a', -, rfl⟩ := mem_iUnion.1 he
      exact hsq (straightCurve_mem i hs)
    · exact hband e he
  · obtain ⟨d, rfl⟩ := hβ
    exact hsq (straightSquare_mem d q.2)

end DefectTQFT.FRS

end
