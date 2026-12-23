/-
A double sheet stays near the repeated point of the limiting tuple.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.Cluster
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleSheetLog

/-!
# Where a double sheet lies

When late tuples over a half disc have one entry in an open set and the others in sets disjoint
from it, the preimages in it form a sheet.  A double sheet is connected and has two points over
the centre, so it avoids that set; hence it lies near the entries that occur twice, which on the
edge is the puncture.

## Main results

* `BorderedFloer.Strips.East.IsDoubleSheet.notMem_of_tuple`: it avoids the isolated entries.
* `BorderedFloer.Strips.East.IsDoubleSheet.mem_of_tuple`: it lies in the set of the others.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer SectorPuncture FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East

/-- A half annulus is preconnected. -/
theorem isPreconnected_half_annulus {r₁ r : ℝ} (hr₁ : 0 ≤ r₁) :
    IsPreconnected (annulus r₁ r ∩ {z | 0 ≤ z.im}) := by
  have h : annulus r₁ r ∩ {z : ℂ | 0 ≤ z.im} =
      (fun x : ℝ × ℝ => (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I)) ''
        (Ioo r₁ r ×ˢ Icc 0 π) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(‖z‖, z.arg), ⟨h1, Complex.arg_nonneg_iff.2 h2, Complex.arg_le_pi z⟩,
        Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨ρ, t⟩, ⟨hρ, ht⟩, rfl⟩
      have h0 : 0 ≤ ρ := hr₁.trans hρ.1.le
      refine ⟨by simpa [annulus, abs_of_nonneg h0] using hρ, show (0 : ℝ) ≤ _ from ?_⟩
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg h0 (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_Icc).image _
    (Continuous.continuousOn (by fun_prop))

namespace IsDoubleSheet

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {t R p q : ℝ} {τ : ℂ → X}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {N : Fin H.genus → Set H.Surface}

/-- **A double sheet avoids an entry that occurs once.** -/
theorem notMem_of_tuple (hτ : IsDoubleSheet Pm Pp v t R p q τ)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hT : IsTautological H Pm Pp u v w) (hR0 : 0 < R)
    (hR : R ≤ 1) (hN : ∀ i, IsOpen (N i)) {i₀ : Fin H.genus}
    (hdis : ∀ i, i ≠ i₀ → Disjoint (N i₀) (N i))
    (hnear : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∃ P,
      SymmetricProductSpace.mk P = atPoint H w (eastPoint t ζ) ∧ ∀ i, P i ∈ N i)
    {r : ℝ} (hpr : p < r) (hqr : q < r) (hrR : 2 * r + |q - p| ≤ R) :
    ∀ z ∈ annulus (p * q / r) r ∩ {z : ℂ | 0 ≤ z.im}, u (τ z) ∉ N i₀ := by
  obtain ⟨hp, hq⟩ := hτ.pos
  have hr : 0 < r := hp.trans hpr
  set A := annulus (p * q / r) r ∩ {z : ℂ | 0 ≤ z.im}
  have hAD : A ⊆ doubleDomain p q R := annulus_subset_doubleDomain hp hq hr hrR
  obtain ⟨σ, hσ, hσN⟩ := exists_sheet_of_tuple h hT hR0 hR hN hdis hnear
  have hD : ∀ z ∈ A, doubleCover p q z ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im} := fun z hz =>
    ⟨(hAD hz).2.2, doubleCover_im_nonneg hp.le hq.le hz.2⟩
  set W : Set H.Surface := ⋃ i ∈ ({i₀}ᶜ : Set (Fin H.genus)), N i
  have hW : IsOpen W := isOpen_biUnion fun i _ => hN i
  have hdW : Disjoint (N i₀) W := disjoint_iUnion₂_right.2 fun i hi => hdis i hi
  have hc : ContinuousOn (fun z => u (τ z)) A :=
    h.continuous.1.comp_continuousOn (hτ.continuousOn.mono hAD)
  have hcover : (fun z => u (τ z)) '' A ⊆ N i₀ ∪ W := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi⟩ := ((hσN _ (hD z hz)).2 _ (hτ.lifts z (hAD hz)).1 (hτ.lifts z (hAD hz)).2).1
    rcases eq_or_ne i i₀ with rfl | hne
    · exact Or.inl hi
    · exact Or.inr (mem_biUnion hne hi)
  intro z hz hmem
  -- then all of it is in the set, but there are two points over the origin
  have hall : ∀ w ∈ A, u (τ w) ∈ N i₀ := fun w hw =>
    ((isPreconnected_half_annulus (div_pos (mul_pos hp hq) hr).le).image
      _ hc).subset_left_of_subset_union
      (hN i₀) hW hdW hcover ⟨_, mem_image_of_mem _ hz, hmem⟩ (mem_image_of_mem _ hw)
  have hr₁p : p * q / r < p := (div_lt_iff₀ hr).2 (mul_lt_mul_of_pos_left hqr hp)
  have hr₁q : p * q / r < q := (div_lt_iff₀ hr).2 (by
    rw [mul_comm p q]; exact mul_lt_mul_of_pos_left hpr hq)
  have hpA : (p : ℂ) ∈ A := ⟨by simpa [annulus, abs_of_pos hp] using ⟨hr₁p, hpr⟩,
    show (0 : ℝ) ≤ (p : ℂ).im by simp⟩
  have hqA : ((-q : ℝ) : ℂ) ∈ A := ⟨by simpa [annulus, abs_of_pos hq] using ⟨hr₁q, hqr⟩,
    show (0 : ℝ) ≤ ((-q : ℝ) : ℂ).im by simp⟩
  have h0 : ∀ w ∈ A, doubleCover p q w = 0 → σ 0 = τ w := fun w hw he => by
    have := ((hσN _ (hD w hw)).2 _ (hτ.lifts w (hAD hw)).1 (hτ.lifts w (hAD hw)).2).2 (hall w hw)
    rwa [he] at this
  have e := hτ.injOn (hAD hpA) (hAD hqA)
    ((h0 _ hpA ((doubleCover_eq_zero_iff (hAD hpA).1).2 (Or.inl rfl))).symm.trans
      (h0 _ hqA ((doubleCover_eq_zero_iff (hAD hqA).1).2 (Or.inr (by push_cast; rfl)))))
  have := Complex.ofReal_injective e
  linarith

/-- **A double sheet lies near the repeated entries.**  If all entries outside an open set occur
once, it lies in that set. -/
theorem mem_of_tuple (hτ : IsDoubleSheet Pm Pp v t R p q τ)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hT : IsTautological H Pm Pp u v w) (hR0 : 0 < R)
    (hR : R ≤ 1) (hN : ∀ i, IsOpen (N i)) {O : Set H.Surface}
    (hO : ∀ i, N i ⊆ O ∨ ∀ j, j ≠ i → Disjoint (N i) (N j))
    (hnear : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∃ P,
      SymmetricProductSpace.mk P = atPoint H w (eastPoint t ζ) ∧ ∀ i, P i ∈ N i)
    {r : ℝ} (hpr : p < r) (hqr : q < r) (hrR : 2 * r + |q - p| ≤ R) :
    ∀ z ∈ annulus (p * q / r) r ∩ {z : ℂ | 0 ≤ z.im}, u (τ z) ∈ O := fun z hz => by
  obtain ⟨hp, hq⟩ := hτ.pos
  have hzD := annulus_subset_doubleDomain hp hq (hp.trans hpr) hrR hz
  obtain ⟨hP, hv⟩ := hτ.lifts z hzD
  obtain ⟨P, hPw, hPN⟩ := hnear _ ⟨hzD.2.2, doubleCover_im_nonneg hp.le hq.le hz.2⟩
  obtain ⟨w', hw', hpts, -⟩ := h.exists_isTautological
  obtain rfl := hT.unique hw'
  have hmem : u (τ z) ∈ SymmetricProductSpace.points
    (atPoint H w (eastPoint t (doubleCover p q z))) := by
    rw [atPoint, hpts _ (eastPoint_mem_strip t ((mem_ball_zero_iff.1 hzD.2.2).le.trans hR)
      (doubleCover_im_nonneg hp.le hq.le hz.2)) _, Complex.re_add_im]
    exact ⟨τ z, hP, hv, rfl⟩
  rw [← hPw, SymmetricProductSpace.mem_points_mk] at hmem
  obtain ⟨i, hi⟩ := hmem
  rcases hO i with hsub | hd
  · exact hsub (hi ▸ hPN i)
  · exact absurd (hi ▸ hPN i) (hτ.notMem_of_tuple h hT hR0 hR hN hd hnear hpr hqr hrR z hz)

end IsDoubleSheet

end BorderedFloer.Strips.East
