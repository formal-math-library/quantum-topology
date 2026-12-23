/-
Coordinates and parameters of the window of a slide.
-/
import Canon.Bridge.Proofs.Kirby.ParallelTube
import Canon.Lemmas.Kirby.SlideHandlebody.WindowPath
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CircleInterpolation

/-!
# The window of a slide

Two framed curves at the sides of a band have coordinates about the annulus below the second one
in which a thin slab meets of the band only a strip along the side `x = 1`.  Together with a
change of parameter of the circle that puts the two ends of that strip opposite each other, and a
width of the rounded corners of the caps, these coordinates are the data of the window.

## Main definitions

* `Kirby.SlideHandlebody.SlideWindow`: the data.
* `Kirby.SlideHandlebody.SlideWindow.slab`: the parameters of the slab.

## Main results

* `Kirby.SlideHandlebody.SlideWindow.exists_window`: the data exist.
-/

noncomputable section

open Set Function Canon Canon.Skein.Slide
open scoped ContDiff

namespace Kirby.SlideHandlebody

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {S : Set (EuclideanSpace ℝ (Fin 3))}

/-- The data of the window of a slide. -/
structure SlideWindow (D : SlideData S) where
  /-- Coordinates about the annulus. -/
  G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The thickness of the slab. -/
  η : ℝ
  /-- The profile of the depth. -/
  g : ℝ → ℝ
  /-- The parameter of the circle. -/
  rho : CircleReparam
  /-- The width of the rounded corners. -/
  eps : ℝ
  smooth_G : ContDiff ℝ ∞ G
  periodic_G : ∀ (t : ℝ) (y : ℝ × ℝ), G (t + 1, y) = G (t, y)
  annulus_G : ∀ t a, G (t, a, 0) = D.b t - (D.width - a) • D.vb t
  side_G : ∀ t ∈ Icc (5 / 64 : ℝ) (11 / 64), ∀ b,
    G (t, D.width, b) = D.φ !₂[1 + b, 2 - 16 * t, 0]
  η_pos : 0 < η
  η_le : η ≤ 1 / 4
  regular_G : ∀ t, ∀ a ∈ Icc (-η) (D.width + η), ∀ b : ℝ, |b| ≤ η →
    Injective (fderiv ℝ G (t, a, b))
  injective_G : ∀ t, ∀ a ∈ Icc (-η) (D.width + η), ∀ b : ℝ, |b| ≤ η →
    ∀ u, ∀ a' ∈ Icc (-η) (D.width + η), ∀ b' : ℝ, |b'| ≤ η →
      G (t, a, b) = G (u, a', b') → a = a' ∧ b = b' ∧ ∃ k : ℤ, u = t + k
  notMem_G : ∀ t, ∀ a ∈ Icc (-η) (D.width + η), ∀ b : ℝ, |b| ≤ η →
    G (t, a, b) ∉ S ∪ range D.a
  band_G : ∀ x y : ℝ, -1 ≤ x → x ≤ 1 - η → |y| ≤ 1 → (|y| ≤ 3 / 4 ∨ x ≤ 0) →
    ∀ t, ∀ a ∈ Icc (-η) (D.width + η), ∀ b : ℝ, |b| < η → G (t, a, b) ≠ D.φ !₂[x, y, 0]
  smooth_g : ContDiff ℝ ∞ g
  deriv_g : ∀ x, 0 < deriv g x
  g_zero : g 0 = 0
  g_one : g 1 = D.width
  g_mem : ∀ x, g x ∈ Icc (-η) (D.width + η)
  rho_zero : rho.toFun 0 = 23 / 256
  rho_half : rho.toFun (1 / 2) = 41 / 256
  eps_pos : 0 < eps
  eps_le : eps ≤ 1 / 256
  lt_quarter : 41 / 256 + eps < rho.toFun (3 / 4)
  quarter_lt : rho.toFun (3 / 4) < 279 / 256 - eps
  share_left : shiftShare eps (7 / 256) < η / 32
  share_right : 1 - η / 32 < shiftShare eps (9 / 256)

namespace SlideWindow

/-- The parameters of the slab. -/
def slab {D : SlideData S} (C : SlideWindow D) : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 ∈ Icc (-C.η) (D.width + C.η) ∧ |p.2.2| ≤ C.η}

/-- A change of parameter of the circle with the two ends of the strip opposite. -/
theorem exists_rho :
    ∃ ρ : CircleReparam, ρ.toFun 0 = 23 / 256 ∧ ρ.toFun (1 / 2) = 41 / 256 := by
  let t : ℕ → ℝ := fun k => k / 2
  let p : ℕ → ℝ := fun k => if k = 0 then 23 / 256 else if k = 1 then 41 / 256 else 279 / 256
  obtain ⟨h, hh⟩ := CircleReparam.exists_through (n := 2) (t := t) (p := p)
    (fun a _ b _ hab => by simp only [t]; gcongr)
    (fun a ha b hb hab => by
      simp only [mem_Iic] at ha hb
      interval_cases a <;> interval_cases b <;> first | omega | norm_num [p])
    (by simp [t]) (by norm_num [p])
  exact ⟨h, by simpa [t, p] using hh 0 (by norm_num), by simpa [t, p] using hh 1 (by norm_num)⟩

/-- **The data exist.** -/
theorem exists_window (D : SlideData S) : Nonempty (SlideWindow D) := by
  obtain ⟨G, hG, hGp, hline, hreg, hside⟩ := D.exists_parallelCoordinates
  have hw := D.width_pos
  have hsA : ∀ a ∈ Icc 0 D.width, D.width - a ∈ Icc 0 D.width := fun a ha =>
    ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hinj : ∀ a ∈ Icc 0 D.width, ∀ a' ∈ Icc 0 D.width, ∀ t u,
      G (t, a, 0) = G (u, a', 0) → a = a' ∧ ∃ k : ℤ, u = t + k := fun a ha a' ha' t u h => by
    rw [hline, hline] at h
    obtain ⟨e, k, hk⟩ := D.injective_annulus _ (hsA a ha) _ (hsA a' ha') t u h
    exact ⟨by linarith, k, hk⟩
  have hC₁ : IsClosed (S ∪ range D.a) := D.isClosed_spectators.union
    (D.periodic_a.compact_of_continuous one_ne_zero D.smooth_a.continuous).isClosed
  obtain ⟨η₀, hη₀, h₀⟩ := exists_pos_injective_near_slab hG hGp hw.le
    (fun t a ha => hreg t a ha) hinj hC₁ fun t a ha h => by
      rw [hline] at h
      rcases h with h | ⟨u, hu⟩
      · exact D.spectators_annulus _ (hsA a ha) t h
      · exact D.annulus_ne_a _ (hsA a ha) t u hu.symm
  obtain ⟨η₁, hη₁, hη₁0, hη₁4⟩ : ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ η₀ ∧ η₁ ≤ 1 / 4 :=
    ⟨min η₀ (1 / 4), lt_min hη₀ (by norm_num), min_le_left _ _, min_le_right _ _⟩
  set C₂ : Set E3 := (fun p : ℝ × ℝ => D.φ !₂[p.1, p.2, 0]) ''
    (Icc (-1) (1 - η₁) ×ˢ Icc (-1) 1) with hC₂def
  have hcC₂ : IsCompact C₂ := (isCompact_Icc.prod isCompact_Icc).image
    (D.smooth_chart.continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
      fin_cases k <;> simp <;> fun_prop)))
  obtain ⟨η₂, hη₂, h₂⟩ := exists_pos_injective_near_slab hG hGp hw.le
    (fun t a ha => hreg t a ha) hinj hcC₂.isClosed fun t a ha h => by
      obtain ⟨⟨x, y⟩, ⟨⟨x0, x1⟩, y0, y1⟩, hxy⟩ := h
      have hq : (!₂[x, y, 0] : E3) ∈ bandCube := fun k => by
        fin_cases k <;> simp only [abs_le] <;> constructor <;>
          simp <;> linarith
      rw [hline] at hxy
      rcases (hsA a ha).1.eq_or_lt with h0 | h0
      · rw [← h0, zero_smul, sub_zero] at hxy
        have := (D.cube_b t _ hq hxy).1
        simp at this
        linarith
      · exact D.annulus_ne_band _ ⟨h0, (hsA a ha).2⟩ t _ hq (by simp) hxy
  obtain ⟨η, hη, hηη₁, hηη₂⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₁ ∧ η ≤ η₂ :=
    ⟨min η₁ η₂, lt_min hη₁ hη₂, min_le_left _ _, min_le_right _ _⟩
  have hsub : ∀ (ξ : ℝ), η ≤ ξ → ∀ a, a ∈ Icc (-η) (D.width + η) →
      a ∈ Icc (-ξ) (D.width + ξ) := fun ξ h a ha =>
    ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hsub₀ := hsub η₀ (hηη₁.trans hη₁0)
  obtain ⟨g, hg, hgd, hg0, hg1, hgm⟩ := SlideData.exists_discProfile hw hη
  obtain ⟨ρ, hρ0, hρ2⟩ := exists_rho
  have hq1 : 41 / 256 < ρ.toFun (3 / 4) := hρ2 ▸ ρ.strictMono (by norm_num)
  have hq2 : ρ.toFun (3 / 4) < 279 / 256 := by
    have := ρ.strictMono (show (3 / 4 : ℝ) < 0 + 1 by norm_num)
    rw [ρ.map_add_one, hρ0] at this
    linarith
  obtain ⟨ε, hε, hεb, hεl, hεr⟩ := exists_shiftShare_bounds (δ := η / 32) (by linarith)
    (b := min (1 / 256) (min (ρ.toFun (3 / 4) - 41 / 256) (279 / 256 - ρ.toFun (3 / 4)) / 2))
    (lt_min (by norm_num) (half_pos (lt_min (by linarith) (by linarith))))
  have hεm := hεb.trans (min_le_right _ _)
  have hgap₁ := min_le_left (ρ.toFun (3 / 4) - 41 / 256) (279 / 256 - ρ.toFun (3 / 4))
  have hgap₂ := min_le_right (ρ.toFun (3 / 4) - 41 / 256) (279 / 256 - ρ.toFun (3 / 4))
  refine ⟨{
    G := G, η := η, g := g, rho := ρ, eps := ε, smooth_G := hG, periodic_G := hGp
    annulus_G := hline, side_G := hside, η_pos := hη, η_le := hηη₁.trans hη₁4
    regular_G := fun t a ha b hb =>
      (h₀ t a (hsub₀ a ha) b (hb.trans (hηη₁.trans hη₁0))).1
    injective_G := fun t a ha b hb u a' ha' b' hb' =>
      (h₀ t a (hsub₀ a ha) b (hb.trans (hηη₁.trans hη₁0))).2.2 u a' (hsub₀ a' ha') b'
        (hb'.trans (hηη₁.trans hη₁0))
    notMem_G := fun t a ha b hb => (h₀ t a (hsub₀ a ha) b (hb.trans (hηη₁.trans hη₁0))).2.1
    band_G := ?_
    smooth_g := hg, deriv_g := hgd, g_zero := hg0, g_one := hg1, g_mem := hgm
    rho_zero := hρ0, rho_half := hρ2, eps_pos := hε, eps_le := hεb.trans (min_le_left _ _)
    lt_quarter := by linarith
    quarter_lt := by linarith
    share_left := hεl, share_right := hεr }⟩
  intro x y hx0 hx hy hyx t a ha b hb e
  rcases le_or_gt x (1 - η₁) with hx1 | hx1
  · exact (h₂ t a (hsub η₂ hηη₂ a ha) b (hb.le.trans hηη₂)).2.1
      ⟨(x, y), ⟨⟨hx0, hx1⟩, abs_le.1 hy⟩, e.symm⟩
  · rcases hyx with hy' | hy'
    · obtain ⟨y0, y1⟩ := abs_le.1 hy'
      have hs := hside ((2 - y) / 16) ⟨by linarith, by linarith⟩ (x - 1)
      rw [show 1 + (x - 1) = x by ring, show 2 - 16 * ((2 - y) / 16) = y by ring] at hs
      obtain ⟨-, hb', -⟩ := (h₀ t a (hsub₀ a ha) b (hb.le.trans (hηη₁.trans hη₁0))).2.2
        ((2 - y) / 16) D.width ⟨by linarith, by linarith⟩ (x - 1)
        (abs_le.2 ⟨by linarith, by linarith⟩) (e.trans hs.symm)
      linarith [(abs_lt.1 hb).1]
    · linarith

end SlideWindow

end Kirby.SlideHandlebody

end
