/-
Every closed braid of a word in which every generator occurs bounds a connected oriented surface.
-/
import Canon.Lemmas.Braid.ClosedBraid.Connected
import Canon.Lemmas.Braid.ClosedBraid.CorrectionPath
import Canon.Lemmas.Braid.ClosedBraid.Reads
import Canon.Lemmas.Knot.ComplexLevelSurface

/-!
# A Seifert surface of a closed braid

Let `w` be a word in the Artin generators on `n ≥ 1` strands in which every generator occurs,
and `L` a closed braid of `w`.  Then `L` is the oriented boundary of a compact connected oriented
surface smoothly embedded in `ℝ³`.

The surface is a level set.  On every half-plane through the axis of the closed braid the map
`V = ρ² + h² - 1 - 2 h i` of the radius `ρ` and the height `h` is an injective complex
coordinate, and the product `Φ₀` of the factors `V - V (strand)` over the strands is a smooth
complex function on `ℝ³` whose zero set is the closed braid
(`Braid.ClosedBraid.exists_contDiff_strandProduct`, `Braid.ClosedBraid.eq_zero_iff_and_det_eq`).
A factor `E` of modulus one (`Braid.ClosedBraid.exists_contDiff_isCorrection`) makes the
argument of `Φ = Φ₀ E` constant on a segment joining the two strands of a letter, at a suitable
angle of the letter, for every value of the argument in the left half-plane
(`Braid.ClosedBraid.IsCorrection.exists_path`).  So the closed braid together with the set where
`Φ` takes its values on a ray contains a connected set through all the strands
(`Braid.ClosedBraid.isConnected_carrier_union`), and the general construction
`Knot.exists_isOrientedSurface_of_complex` applies.

## Main results

* `Braid.IsClosedBraidFrom.exists_contDiff_complex`: the complex function of a closed braid.
* `Braid.IsClosedBraidFrom.exists_isOrientedSurface`: the surface.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set

namespace Braid

open ClosedBraid

/-- **The complex function of a closed braid.**  Let `L` be a closed braid of a word `w` on
`n ≥ 1` strands in which every generator occurs.  Then there is a smooth complex function `Φ` on
`ℝ³` whose zero set is `L`, with positive real part far away, whose differential along `L`
induces the positive orientation of the normal planes, and such that for every direction `u` of
negative real part the link lies in a connected subset of the union of the link with the set
where `Φ` takes its values on the ray `ℝ_{>0} u`.  The function is the product of the factors
`V - V (strand)` of the strands, where `V` is the complex coordinate `pageMap` of the half-planes
through the axis, times a factor of modulus one that straightens its argument between the two
strands of every letter. -/
theorem IsClosedBraidFrom.exists_contDiff_complex {n : ℕ} (hn : 0 < n)
    {w : List (Fin (n - 1) × Bool)} (hw : ∀ i : Fin (n - 1), ∃ b, (i, b) ∈ w) {m : ℕ}
    {f : Fin m → Fin n} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraidFrom w f L) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ∞ Φ ∧ (∀ x, Φ x = 0 ↔ x ∈ L.carrier) ∧
      (∃ R : ℝ, ∀ x, R ≤ ‖x‖ → 0 < (Φ x).re) ∧
      (∀ c t, ∃ κ : ℝ, 0 < κ ∧ ∀ a b : EuclideanSpace ℝ (Fin 3),
        (Matrix.of ![a.ofLp, b.ofLp, (deriv (L c) t).ofLp]).det =
          κ * (conj (fderiv ℝ Φ (L c t) a) * fderiv ℝ Φ (L c t) b).im) ∧
      ∀ u : ℂ, ‖u‖ = 1 → u.re < 0 →
        ∃ S, IsConnected S ∧ L.carrier ⊆ S ∧ S ⊆ L.carrier ∪ Knot.rayLevel Φ u := by
  obtain ⟨Φ₀, hΦ₀, hprod, haxis, R₀, hR₀⟩ := exists_contDiff_strandProduct
    (isConfLoop_strandPos w) (fun k θ => one_le_strandPos_fst w k θ)
  obtain ⟨hzero₀, hor₀⟩ := eq_zero_iff_and_det_eq h hΦ₀ hprod haxis
  obtain ⟨E, hE, hE1, ⟨R₁, hR₁⟩, hcorr⟩ := exists_contDiff_isCorrection w
  have hE0 : ∀ x, E x ≠ 0 := fun x hx => by
    have := hE1 x
    rw [hx, norm_zero] at this
    exact zero_ne_one this
  refine ⟨fun x => Φ₀ x * E x, hΦ₀.mul hE, fun x => ?_, ⟨max R₀ R₁, fun x hx => ?_⟩,
    fun c t => ?_, fun u hu hu' => ?_⟩
  · show Φ₀ x * E x = 0 ↔ x ∈ L.carrier
    rw [← hzero₀ x, mul_eq_zero]
    exact ⟨fun hx => hx.resolve_right (hE0 x), Or.inl⟩
  · show 0 < (Φ₀ x * E x).re
    rw [hR₁ x (le_trans (le_max_right _ _) hx), mul_one]
    exact hR₀ x (le_trans (le_max_left _ _) hx)
  · obtain ⟨κ, hκ, hdet⟩ := hor₀ c t
    refine ⟨κ, hκ, fun a b => ?_⟩
    have h0 : Φ₀ (L c t) = 0 := (hzero₀ _).2 (L.apply_mem_carrier c t)
    have hd : ∀ v, fderiv ℝ (fun x => Φ₀ x * E x) (L c t) v =
        E (L c t) * fderiv ℝ Φ₀ (L c t) v := by
      intro v
      rw [fderiv_fun_mul (hΦ₀.differentiable (by simp)).differentiableAt
        (hE.differentiable (by simp)).differentiableAt, h0]
      simp
    rw [hdet a b, hd a, hd b, map_mul]
    have hnorm : conj (E (L c t)) * E (L c t) = 1 := by
      rw [Complex.conj_mul', hE1]
      simp
    have : conj (E (L c t)) * conj (fderiv ℝ Φ₀ (L c t) a) *
        (E (L c t) * fderiv ℝ Φ₀ (L c t) b) =
        conj (fderiv ℝ Φ₀ (L c t) a) * fderiv ℝ Φ₀ (L c t) b := by
      calc _ = conj (E (L c t)) * E (L c t) *
            (conj (fderiv ℝ Φ₀ (L c t) a) * fderiv ℝ Φ₀ (L c t) b) := by ring
        _ = _ := by rw [hnorm, one_mul]
    rw [this]
  · choose θ hθ k k' hk hk' γ hγc hγ0 hγ1 hγ using fun j => hcorr.exists_path j hu hu'
    have hcar := IsClosedBraid.carrier_eq (⟨f, h⟩ : IsClosedBraid w L)
    have hJ : ∀ j, IsConnected ((fun s => cyl (γ j s) (θ j)) '' Icc (0 : ℝ) 1) := by
      intro j
      refine (isConnected_Icc zero_le_one).image _ ?_
      have hc : Continuous fun p : ℝ × ℝ => cyl p (θ j) :=
        (contDiff_cyl contDiff_id contDiff_const).continuous
      exact hc.comp_continuousOn (hγc j)
    refine ⟨L.carrier ∪ ⋃ j, (fun s => cyl (γ j s) (θ j)) '' Icc (0 : ℝ) 1,
      isConnected_carrier_union hn hw h _ hJ fun j => ?_, subset_union_left, ?_⟩
    · refine ⟨θ j, Ioo_subset_Icc_self (hθ j), k j, k' j, hk j, hk' j,
        ⟨0, left_mem_Icc.2 zero_le_one, congrArg (fun p => cyl p (θ j)) (hγ0 j)⟩,
        ⟨1, right_mem_Icc.2 zero_le_one, congrArg (fun p => cyl p (θ j)) (hγ1 j)⟩⟩
    · apply union_subset subset_union_left
      apply iUnion_subset
      rintro j _ ⟨s, hs, rfl⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · left
        show cyl (γ j 0) (θ j) ∈ L.carrier
        rw [hγ0, hcar]
        exact ⟨k j, θ j, rfl⟩
      rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · left
        show cyl (γ j 1) (θ j) ∈ L.carrier
        rw [hγ1, hcar]
        exact ⟨k' j, θ j, rfl⟩
      · right
        obtain ⟨hge, r, hr, hval⟩ := hγ j s ⟨hs0, hs1⟩
        refine ⟨r, hr, ?_⟩
        show Φ₀ (cyl (γ j s) (θ j)) * E (cyl (γ j s) (θ j)) = r • u
        rw [← hval, hprod _ _ hge]

/-- **A closed braid bounds a connected oriented surface.**  Let `L` be a closed braid of a word
on `n ≥ 1` strands in which every generator occurs.  Then there are a compact connected surface
`F` smoothly embedded in `ℝ³` with boundary `L` and a smooth field `ν` of unit normals of `F`
for which the orientation of `F` induces the direction of every component of `L`. -/
theorem IsClosedBraidFrom.exists_isOrientedSurface {n : ℕ} (hn : 0 < n)
    {w : List (Fin (n - 1) × Bool)} (hw : ∀ i : Fin (n - 1), ∃ b, (i, b) ∈ w) {m : ℕ}
    {f : Fin m → Fin n} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraidFrom w f L) :
    ∃ F ν, Knot.IsSeifertMatrix.IsOrientedSurface L F ν := by
  obtain ⟨Φ, hΦ, hzero, hfar, hor, hconn⟩ := h.exists_contDiff_complex hn hw
  exact Knot.exists_isOrientedSurface_of_complex L hΦ hzero hfar hor hconn

end Braid
