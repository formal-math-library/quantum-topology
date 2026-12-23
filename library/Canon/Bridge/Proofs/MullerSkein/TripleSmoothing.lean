/-
The lift of a smoothing moved to the standard smoothing of ribbons.
-/
import Canon.Bridge.Proofs.MullerSkein.TripleField
import Canon.Bridge.Proofs.MullerSkein.TripleWindow

/-!
# The lift of a smoothing in standard position

Let a link have, in a window, the shape of a smoothing, and let its heights there be zero.  Its
lift is isotopic to a tangle with the same points outside the window and, inside, the vertical
bands over the standard smoothing at a small scale, read in the window after a straightening.

## Main results

* `Canon.MarkedSurface.exists_isotopicB_standardSmoothing`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {χ : EuclideanSpace ℝ (Fin 2) → S.carrier}

/-- **The lift of a smoothing in standard position.** -/
theorem exists_isotopicB_standardSmoothing (hS : S.BoundaryMarked) (hχ : IsPlanarWindow S χ)
    {X : Link S} {G : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ} (hG : IsLineField S G)
    {r k κ : ℝ} (hk : 0 < k) (hk' : k ≤ 1 / 12) (hκ : κ = 1 ∨ κ = -1)
    {F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : IsSquareMove F)
    (hX : X.image ∩ χ '' modelSquare = χ '' (smoothingLine κ ∩ modelSquare))
    (hG0 : ∀ z ∈ modelSquare, ∀ u, G (χ z) u = 0)
    (H : IsLiftHeight X (fieldHeight G X) r) :
    ∃ T : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier),
      (liftTangle hS H).IsotopicB T ∧
      (∀ y ∉ χ '' modelSquare, ∀ h : ℝ,
        (y, h) ∈ T.1.1 ↔ ∃ u ∈ X.directions y, |h - G y u| ≤ r) ∧
      (∀ z ∈ modelSquare, ∀ h : ℝ,
        (χ (F 1 z), h) ∈ T.1.1 ↔ z ∈ scaledLine k κ ∧ |h| ≤ r) ∧
      ∀ l p, p ∈ T.1.2 l ↔ p ∈ T.1.1 ∧ p.1 ∈ S.marked := by
  obtain ⟨D, hD, hDimg⟩ := exists_isSquareMove_smoothingLine hk hk' hκ
  have hM := hF.comp hD
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set M := windowMove χ (fun s z => F s (D s z)) 1
  have hMout : ∀ {y}, y ∉ χ '' modelSquare → M y = y := fun hy =>
    hM.windowMove_of_notMem_square 1 hχ.2.1 hy
  have hMin : ∀ z, M (χ z) = χ (F 1 (D 1 z)) := fun z => hχ.windowMove_apply 1 z
  have hMinj := hχ.injective_windowMove hM h1
  have hMsq : ∀ {y}, M y ∈ χ '' modelSquare ↔ y ∈ χ '' modelSquare := by
    intro y
    constructor
    · intro hy
      by_contra h
      exact h (hMout h ▸ hy)
    · rintro ⟨z, hz, rfl⟩
      rw [hMin]
      exact mem_image_of_mem χ ((hM.mem_modelSquare_iff h1).2 hz)
  have hmarked : ∀ {y}, y ∈ S.marked → y ∉ χ '' modelSquare := fun hy ⟨z, _, e⟩ =>
    (hχ.2.2 z).2.1 (e ▸ hy)
  refine ⟨_, hχ.isotopicB_windowMove hM (liftTangle hS H), fun y hy h => ?_, fun z hz h => ?_,
    fun l p => ?_⟩
  · rw [← mem_liftTangle_field_iff hS hG H (p := (y, h))]
    constructor
    · rintro ⟨⟨x, h'⟩, hx, e⟩
      obtain ⟨e1, rfl⟩ := Prod.mk.inj e
      have hx' : x ∉ χ '' modelSquare := fun hxs => hy (by rw [← e1]; exact hMsq.2 hxs)
      obtain rfl : x = y := (hMout hx').symm.trans e1
      exact hx
    · exact fun hx => ⟨(y, h), hx, Prod.ext (hMout hy) rfl⟩
  · constructor
    · rintro ⟨⟨x, h'⟩, hx, e⟩
      obtain ⟨e1, rfl⟩ := Prod.mk.inj e
      obtain ⟨w, hw, rfl⟩ : x ∈ χ '' modelSquare := hMsq.1 (by
        rw [show M x = χ (F 1 z) from e1]
        exact mem_image_of_mem χ ((hF.mem_modelSquare_iff h1).2 hz))
      obtain ⟨u, hu, hle⟩ := (mem_liftTangle_field_iff hS hG H).1 hx
      obtain ⟨w', hw', e'⟩ := hX.le ⟨CurveDiagram.mem_image_of_mem_directions hu,
        mem_image_of_mem χ hw⟩
      obtain rfl := hχ.2.1 e'
      have e2 : D 1 w' = z := hF.injective 1 h1 (hχ.2.1 ((hMin w').symm.trans e1))
      refine ⟨e2 ▸ (hDimg.le (mem_image_of_mem _ hw')).1, ?_⟩
      rwa [hG0 w' hw'.2, sub_zero] at hle
    · rintro ⟨hzl, hle⟩
      obtain ⟨w, hw, e⟩ := hDimg.ge ⟨hzl, hz⟩
      obtain ⟨u, hu⟩ := CurveDiagram.exists_directions_of_mem_image
        (hX.ge (mem_image_of_mem χ hw)).1
      refine ⟨(χ w, h), (mem_liftTangle_field_iff hS hG H).2 ⟨u, hu, ?_⟩, Prod.ext ?_ rfl⟩
      · rwa [hG0 w hw.2, sub_zero]
      · rw [Prod.map_fst, show windowMove χ (fun s z => F s (D s z)) 1 (χ w) = _ from hMin w, e]
  · constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hq1, hq2⟩ := (mem_liftTangle_ends_iff hS H l).1 hq
      exact ⟨mem_image_of_mem _ hq1, show M q.1 ∈ S.marked by
        rwa [hMout (hmarked hq2)]⟩
    · rintro ⟨⟨q, hq, rfl⟩, hm⟩
      have hm' : M q.1 ∈ S.marked := hm
      have hq' : q.1 ∉ χ '' modelSquare := fun hs => hmarked hm' (hMsq.2 hs)
      rw [hMout hq'] at hm'
      exact ⟨q, (mem_liftTangle_ends_iff hS H l).2 ⟨hq, hm'⟩, rfl⟩

end Canon.MarkedSurface
