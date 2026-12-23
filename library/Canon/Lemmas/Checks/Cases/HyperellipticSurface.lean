/-
A space glued from the two affine pieces of a hyperelliptic curve is a closed surface.
-/
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType

/-!
# Spaces glued from the two affine pieces of a hyperelliptic curve

A Hausdorff space covered by continuous injective copies of the affine curves `y² = f(x)` and
`v² = h(u)`, which meet where `x u = 1` and `v x^(g+1) = y`, is the hyperelliptic model of genus
`g`, so a closed surface of that genus.

## Main results

* `Checks.HyperellipticSurface.nonempty_homeomorph_curve`: the homeomorphism.
-/

open FloerAnalysis.Diag.Hyperelliptic

namespace Checks.HyperellipticSurface

variable {g : ℕ}

/-- A finite point with first coordinate not zero lies in the second piece. -/
theorem mem_piece_true {r : Curve g} (h : r ∈ piece false) (h0 : (coords false r).1 ≠ 0) :
    r ∈ piece true := by
  obtain ⟨p, q, Y, hpq, -, hr⟩ := exists_enc r
  obtain ⟨hf, ht, hcf, -⟩ := coords_of_eq_enc hpq hr
  rw [hcf (hf.1 h)] at h0
  exact ht.2 (div_ne_zero_iff.1 h0).1

/-- **A space glued from the two affine pieces is the hyperelliptic curve.** -/
theorem nonempty_homeomorph_curve {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (a : ∀ k : Bool, {c : ℂ × ℂ // c.2 ^ 2 = poly g k c.1} → Y) (ha : ∀ k, Continuous (a k))
    (hinj : ∀ k, Function.Injective (a k)) (hsurj : ∀ y, ∃ k c, a k c = y)
    (hglue : ∀ c d, a false c = a true d ↔
      c.1.1 * d.1.1 = 1 ∧ d.1.2 * c.1.1 ^ (g + 1) = c.1.2) :
    Nonempty (Y ≃ₜ Curve g) := by
  -- the points of a piece, read in its coordinates
  let F : Curve g → Y := fun r => a (exists_mem_piece r).choose
    ⟨coords _ r, (coords_spec (exists_mem_piece r).choose_spec).1⟩
  have hft : ∀ (r : Curve g) (h : r ∈ piece false) (h' : r ∈ piece true),
      a false ⟨coords false r, (coords_spec h).1⟩ = a true ⟨coords true r, (coords_spec h').1⟩ := by
    intro r h h'
    obtain ⟨h0, h1⟩ := coords_of_ne Bool.false_ne_true h h'
    refine (hglue _ _).2 ?_
    simp only [h1]
    exact ⟨mul_inv_cancel₀ h0, div_mul_cancel₀ _ (pow_ne_zero _ h0)⟩
  have hF : ∀ (k : Bool) (r : Curve g) (h : r ∈ piece k),
      F r = a k ⟨coords k r, (coords_spec h).1⟩ := by
    intro k r h
    have key : ∀ (k' : Bool) (h' : r ∈ piece k'),
        a k' ⟨coords k' r, (coords_spec h').1⟩ = a k ⟨coords k r, (coords_spec h).1⟩ := by
      intro k' h'
      cases k <;> cases k'
      · rfl
      · exact (hft r h h').symm
      · exact hft r h' h
      · rfl
    exact key _ (exists_mem_piece r).choose_spec
  have hcont : Continuous F := by
    refine continuous_iff_continuousAt.2 fun r => ?_
    obtain ⟨k, hk⟩ := exists_mem_piece r
    refine ContinuousOn.continuousAt (s := piece k) ?_ ((isOpen_piece k).mem_nhds hk)
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((ha k).comp
      ((continuousOn_iff_continuous_domRestrict.1 (continuousOn_coords k)).subtype_mk
      fun s => (coords_spec s.2).1)).congr fun s => (hF k s.1 s.2).symm
  have hbij : Function.Bijective F := by
    constructor
    · intro r s hrs
      have same : ∀ k, r ∈ piece k → s ∈ piece k → r = s := by
        intro k hr hs
        rw [hF k r hr, hF k s hs] at hrs
        have hc : coords k r = coords k s := congrArg Subtype.val (hinj k hrs)
        exact val_injective (by rw [← (coords_spec hr).2, ← (coords_spec hs).2, hc])
      have cross : ∀ r s : Curve g, F r = F s → r ∈ piece false → s ∈ piece true →
          r ∈ piece true := fun r s hrs hr hs => by
        rw [hF _ r hr, hF _ s hs] at hrs
        exact mem_piece_true hr (left_ne_zero_of_mul_eq_one ((hglue _ _).1 hrs).1)
      obtain ⟨k, hr⟩ := exists_mem_piece r
      obtain ⟨l, hs⟩ := exists_mem_piece s
      cases k <;> cases l
      · exact same _ hr hs
      · exact same _ (cross r s hrs hr hs) hs
      · exact same _ hr (cross s r hrs.symm hs hr)
      · exact same _ hr hs
    · intro y
      obtain ⟨k, c, rfl⟩ := hsurj y
      obtain ⟨r, -, hr, hc⟩ := exists_point c.2
      refine ⟨r, ?_⟩
      rw [hF k r hr]
      exact congrArg (a k) (Subtype.ext hc)
  exact ⟨(hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij)).symm⟩

end Checks.HyperellipticSurface
