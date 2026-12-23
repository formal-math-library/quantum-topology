/-
Equivariant maps between flat covers descend to maps carrying the measured foliations.
-/
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Affine
import Canon.Lemmas.Surface.FlatCover.LiftBasic
import Canon.Lemmas.Surface.FlatCover.Natural
import Canon.FurtherTheorems.PseudoAnosov

/-!
# Descent of linear maps between flat covers

Let the atlases of two flat covers be lifted from the natural atlases of two pairs of measured
foliations.  A homeomorphism of the cover which is linear in natural coordinates and keeps the
singular points covers a homeomorphism which carries one pair to the other.

* `FurtherTheorems.PseudoAnosov.exists_point_eq_iff`: the singular points of the cover.
* `FurtherTheorems.PseudoAnosov.isIsotopicUpToScaling_of_lift`: the descent.
-/

open Complex Set Topology Filter Surface Surface.FlatCover

namespace FurtherTheorems.PseudoAnosov

variable {S Sbar X G : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [TopologicalSpace X]
  [Group G] [MulAction G X] {ι : S → Sbar} {F F' : TransverseMeasuredFoliations ι} {p : X → S}
  {D D' : FlatCover G X}

/-- The singular points of the cover lie over those of the surface. -/
theorem exists_point_eq_iff (hp : IsLocalHomeomorph p) (hD : D.charts = liftCharts p F.charts)
    (x : X) : (∃ q, D.point q = some x) ↔ p x ∈ F.singular := by
  constructor
  · rintro ⟨q, hq⟩
    by_contra hx
    obtain ⟨e, he, hxe⟩ := F.exists_chart _ hx
    obtain ⟨E, hE, hxE, -⟩ := exists_mem_liftCharts hp he hxe
    exact D.notMem_source q x hq E (hD ▸ hE) hxE
  · intro hx
    by_contra! hq
    obtain ⟨E, hE, hxE⟩ := D.exists_chart x hq
    rw [hD] at hE
    obtain ⟨e, he, hsub, -⟩ := hE
    exact disjoint_left.1 (F.disjoint_singular e he) (hsub hxE) hx

/-- **Descent.** A homeomorphism of the cover which is linear in natural coordinates covers one
which carries the pairs of foliations.  If this is isotopic to the identity, the pairs are isotopic
up to scaling. -/
theorem isIsotopicUpToScaling_of_lift (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hD : D.charts = liftCharts p F'.charts) (hD' : D'.charts = liftCharts p F.charts) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {H : X ≃ₜ X} {h : S ≃ₜ S} (hh : ∀ x, p (H x) = h (p x))
    (hiso : h.IsotopicB (Homeomorph.refl S))
    (hpoint : ∀ x, (∃ q, D'.point q = some x) ↔ ∃ q, D.point q = some (H x))
    (haff : ∀ x, (∀ q, D'.point q ≠ some x) → IsAffineAt D D' a b H x) :
    IsIsotopicUpToScaling F F' := by
  have hl := hp.isLocalHomeomorph
  have hsing : ∀ y, y ∈ F.singular ↔ h y ∈ F'.singular := fun y => by
    obtain ⟨x, rfl⟩ := hs y
    rw [← exists_point_eq_iff hl hD', hpoint, exists_point_eq_iff hl hD, hh]
  refine ⟨h, a, b, hiso, ha, hb, ?_, fun e he e' he' y hy hy' => ?_⟩
  · ext z
    rw [h.image_eq_preimage_symm, mem_preimage, hsing, h.apply_symm_apply]
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨r, hr, f, f', σ, hf, rfl, hf', hH⟩ := haff x fun q hq =>
    disjoint_left.1 (F.disjoint_singular e he) hy ((exists_point_eq_iff hl hD' x).1 ⟨q, hq⟩)
  have h0 : (0 : ℂ) ∈ Ioo (-r) r ×ℂ Ioo (-r) r := by simp [mem_reProdIm, hr]
  have h0' : (0 : ℂ) ∈ Ioo (-(a * r)) (a * r) ×ℂ Ioo (-(b * r)) (b * r) := by
    simp [mem_reProdIm, hr, ha, hb]
  have hU := (isOpen_Ioo (a := -r) (b := r)).reProdIm (isOpen_Ioo (a := -r) (b := r))
  have hU' := (isOpen_Ioo (a := -(a * r)) (b := a * r)).reProdIm
    (isOpen_Ioo (a := -(b * r)) (b := b * r))
  have hmap : map (p ∘ f) (𝓝 0) = 𝓝 (p (f 0)) := by
    rw [← map_map, D'.map_nhds_eq hf hU h0, hl.map_nhds_eq]
  rw [hD'] at hf
  rw [hD] at hf'
  have hH0 : h (p (f 0)) = p (f' 0) := by
    rw [← hh]
    simpa using congrArg p (hH 0 ⟨by linarith, hr⟩ 0 ⟨by linarith, hr⟩)
  obtain ⟨σ₁, c₁, h1⟩ := hf.comp.exists_reading F.compatible h0 he hy
  obtain ⟨σ₂, c₂, h2⟩ := hf'.comp.exists_reading F'.compatible h0' he' (by
    rwa [Function.comp_apply, ← hH0])
  rw [hU.nhdsWithin_eq h0] at h1
  rw [hU'.nhdsWithin_eq h0'] at h2
  have hlin : Tendsto (fun z : ℂ => ((a * z.re : ℝ) : ℂ) + ((σ : ℤ) * (b * z.im) : ℝ) * I) (𝓝 0)
      (𝓝 0) := by
    have : Continuous fun z : ℂ => ((a * z.re : ℝ) : ℂ) + ((σ : ℤ) * (b * z.im) : ℝ) * I := by
      fun_prop
    simpa using this.tendsto 0
  refine ⟨σ₂ * σ₁, σ₂ * σ * σ₁, c₂.re - ((σ₂ * σ₁ : ℤˣ) : ℤ) * a * c₁.re,
    c₂.im - ((σ₂ * σ * σ₁ : ℤˣ) : ℤ) * b * c₁.im, ?_⟩
  rw [← hmap, eventually_map]
  filter_upwards [h1, hlin.eventually h2, hU.mem_nhds h0] with z hz1 hz2 hz
  have hHz := congrArg p (hH z.re hz.1 z.im hz.2)
  rw [re_add_im, hh] at hHz
  simp only [Function.comp_apply] at hz1 hz2 ⊢
  rw [hHz, hz1.2, hz2.2]
  have hσ : ((σ₁ : ℤ) : ℝ) * σ₁ = 1 := by
    rcases Int.units_eq_one_or σ₁ with rfl | rfl <;> simp
  have hre : ∀ (τ : ℤˣ) (w c : ℂ), (((τ : ℤ) : ℂ) * w + c).re = (τ : ℤ) * w.re + c.re := by simp
  have him : ∀ (τ : ℤˣ) (w c : ℂ), (((τ : ℤ) : ℂ) * w + c).im = (τ : ℤ) * w.im + c.im := by simp
  have h3 : (((a * z.re : ℝ) : ℂ) + ((σ : ℤ) * (b * z.im) : ℝ) * I).re = a * z.re := by simp
  have h4 : (((a * z.re : ℝ) : ℂ) + ((σ : ℤ) * (b * z.im) : ℝ) * I).im = (σ : ℤ) * (b * z.im) := by
    simp
  rw [hre, hre, him, him, h3, h4]
  push_cast
  exact ⟨by linear_combination -((σ₂ : ℤ) : ℝ) * a * z.re * hσ,
    by linear_combination -((σ₂ : ℤ) : ℝ) * (σ : ℤ) * b * z.im * hσ⟩

end FurtherTheorems.PseudoAnosov
