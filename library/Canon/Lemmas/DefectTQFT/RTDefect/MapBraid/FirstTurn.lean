/-
The braid of a map of the sphere and the paths to the marked points.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.BraidMap
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Turned

/-!
# Paths to marked points

A map that acts on loops like a braid carries a path to a marked point to the path along the strand
of the braid, up to full turns around the end of the strand.

## Main results

* `DefectTQFT.RTDefect.exists_zpow_of_commute`: what commutes with the loop around a point.
* `DefectTQFT.RTDefect.exists_turn_eq`: the images of the paths to the marked points.
-/

open OnePoint Set
open Braid (BraidGroup artinRepresentation)
open Published3 (closedBraidLongitude.strand)

noncomputable section

namespace DefectTQFT.RTDefect

variable {N : ℕ}

/-- A loop on the sphere that commutes with the loop around a marked point is a power of it. -/
theorem exists_zpow_of_commute {j : Fin N} {v : FreeGroup (Fin (N - 1))}
    (h : Commute v (crossWord N (.of j))) : ∃ n : ℤ, v = crossWord N (.of j) ^ n := by
  rcases Nat.lt_or_ge (j + 1) N with hj | hj
  · let s : FreeGroup (Fin (N - 1)) →* FreeGroup (Fin N) :=
      FreeGroup.lift fun i => (((List.finRange N).take (i + 1)).map FreeGroup.of).prod⁻¹
    have hs {i : ℕ} (hi : i < N) :
        s (gap N i) = (((List.finRange N).take i).map FreeGroup.of).prod⁻¹ := by
      rcases i.eq_zero_or_pos with rfl | h0
      · simp
      · rw [gap, dif_pos ⟨h0, hi⟩]
        refine FreeGroup.lift_apply_of.trans ?_
        rw [Nat.sub_add_cancel h0]
    have hsj : s (crossWord N (.of j)) = .of j := by
      rw [crossWord_of, map_mul, map_inv, hs j.2, hs hj, prod_take_succ]
      group
    have hv : crossWord N (s v) = v := by
      refine DFunLike.congr_fun (FreeGroup.ext_hom ((crossWord N).comp s) (.id _) fun i => ?_) v
      rw [MonoidHom.comp_apply, show s (.of i) = _ from FreeGroup.lift_apply_of, map_inv,
        crossWord_prod_take (by omega), inv_inv, gap, dif_pos (by omega)]
      rfl
    obtain ⟨n, hn⟩ := FreeGroup.exists_zpow_eq_of_commute_of (hsj ▸ h.map s)
    exact ⟨n, by rw [← hv, hn, map_zpow]⟩
  · have hj : (j : ℕ) + 1 = N := by omega
    rw [crossWord_of, hj, gap_self, inv_one, mul_one] at h ⊢
    by_cases h0 : 0 < (j : ℕ) ∧ (j : ℕ) < N
    · rw [gap, dif_pos h0] at h ⊢
      exact FreeGroup.exists_zpow_eq_of_commute_of h
    · have : IsEmpty (Fin (N - 1)) := by
        rw [show N - 1 = 0 by omega]
        infer_instance
      exact ⟨0, Subsingleton.elim _ _⟩

open Path.Homotopic.Quotient in
/-- **Paths to marked points.**  Let a map act on the loops like the braid `β`.  It carries the path
straight to a point above the marked point `j` to the path along the strand of `β`, which then turns
around the end of the strand. -/
theorem exists_turn_eq (hN : 1 ≤ N) {β : BraidGroup N} {g : C(Unmarked N, Unmarked N)}
    {ε : Path.Homotopic.Quotient (above N) (g (above N))}
    (hε : ∀ w, ε.trans ((wordPath N w).map g) = (wordPath N (artinRepresentation N β w)).trans ε)
    {j : Fin N} {a b : Unmarked N} {γ : Path.Homotopic.Quotient (above N) a}
    {γ' : Path.Homotopic.Quotient (above N) b} (hγ : IsOff γ) (hγ' : IsOff γ')
    {τ : Path.Homotopic.Quotient a a} (hτ : IsAbout j (Real.pi / 2) (Real.pi / 2 + 2 * Real.pi) τ)
    {ψ : ℝ} (hτ' : IsAbout (BraidGroup.toPerm N β j) ψ (ψ + 2 * Real.pi) (τ.map g))
    {δ : Path.Homotopic.Quotient b (g a)}
    (hδ : IsAbout (BraidGroup.toPerm N β j) (Real.pi / 2) ψ δ) :
    ∃ k : ℤ, ε.trans (γ.map g) = (wordPath N (closedBraidLongitude.strand β j *
      .of (BraidGroup.toPerm N β j) ^ k)).trans (γ'.trans δ) := by
  obtain ⟨V, hV⟩ := exists_isPathValue hN
  set j' := BraidGroup.toPerm N β j
  have hmap {x y z : Unmarked N} (p : Path.Homotopic.Quotient x y)
      (q : Path.Homotopic.Quotient y z) : (p.trans q).map g = (p.map g).trans (q.map g) := by
    induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
    induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
    rw [← mk_trans, ← mk_map, Path.map_trans]
    rfl
  have h1 : (ε.trans (γ.map g)).trans (τ.map g) =
      (wordPath N (artinRepresentation N β (.of j))).trans (ε.trans (γ.map g)) := by
    rw [trans_assoc, ← hmap, IsAbout.wordPath_of hγ hτ, hmap, ← trans_assoc, hε, trans_assoc]
  have h2 : (γ'.trans δ).trans (τ.map g) = (wordPath N (.of j')).trans (γ'.trans δ) := by
    rw [trans_assoc, IsAbout.wordPath_zpow hγ' 1 (by simpa using hδ.trans hτ') hδ, zpow_one]
  set L := closedBraidLongitude.strand β j
  have hL : artinRepresentation N β (.of j) = L * .of j' * L⁻¹ :=
    (Published3.closedBraidLongitude.existsUnique_isStrandLongitude β j).choose_spec.1.1
  replace h1 := congrArg (V _ _) h1
  replace h2 := congrArg (V _ _) h2
  rw [hV.trans, hV.trans (wordPath _ _), hV.wordPath] at h1 h2
  set D := V _ _ (ε.trans (γ.map g))
  set T := V _ _ (τ.map g)
  set d := V _ _ (γ'.trans δ)
  obtain ⟨k, hk⟩ := exists_zpow_of_commute (j := j') (v := (crossWord N L)⁻¹ * D * d⁻¹) (by
    rw [hL, map_mul, map_mul, map_inv] at h1
    have h3 : d⁻¹ * crossWord N (.of j') = T * d⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h2, mul_inv_cancel_right]
    show (crossWord N L)⁻¹ * D * d⁻¹ * _ = _ * ((crossWord N L)⁻¹ * D * d⁻¹)
    rw [mul_assoc, h3, mul_assoc, ← mul_assoc D, h1]
    group)
  refine ⟨k, (hV.bijective _ _).injective ?_⟩
  rw [hV.trans (wordPath _ _), hV.wordPath, map_mul, map_zpow, ← hk]
  show D = _ * d
  group

end DefectTQFT.RTDefect
