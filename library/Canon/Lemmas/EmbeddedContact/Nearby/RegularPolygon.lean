/-
Polygons of regular linear equations on a punctured surface.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.PolygonPath
import Canon.Lemmas.EmbeddedContact.Nearby.TermBound

/-!
# Polygons of regular linear equations

If the solutions of all linear equations on the sides of a polygon are bounded, with one constant,
and the last corner is regular, then all equations on the sides are regular.

## Main result

* `EmbeddedContact.exists_regular_polygon`: the path.
-/

universe u

open FarFloer.Taubes Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ}
  {hY : IsSurfaceField v σ l Y} {θ : v.Domain → ℂ} {N : ℕ → v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {n : ℕ}

/-- **A polygon of regular equations.** -/
theorem exists_regular_polygon (hθ : Continuous θ) (hθs : tsupport θ ⊆ v.interior) (hn : 0 < n)
    (hN : ∀ j ≤ n, IsBoundedTerm v (N j)) {C : ℝ} (hC : 0 < C) (h : ∀ j < n, ∀ t ∈ Icc (0 : ℝ) 1,
      HasTermBound hY θ (fun z => (1 - t) • N j z + t • N (j + 1) z) C)
    (hreg : IsRegularTerm hY θ (N n)) : ∃ D : ℝ → v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ,
      D 0 = N 0 ∧ D 1 = N n ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| < δ → ∀ z ∈ v.interior, ‖D x z - D y z‖ ≤ ε) ∧
      ∀ x, IsRegularTerm hY θ (D x) ∧ ∃ j < n, ∃ t ∈ Icc (0 : ℝ) 1,
        D x = fun z => (1 - t) • N j z + t • N (j + 1) z := by
  have h1 (j : ℕ) (hj : j ≤ n) : IsRegularTerm hY θ (N j) := by
    induction hj using Nat.decreasingInduction with
    | self => exact hreg
    | of_succ j hj ih =>
      have h2 := isRegularTerm_of_hasTermBound hθ hθs (hN j hj.le) (hN (j + 1) hj) hC (h j hj) ih
        (left_mem_Icc.2 zero_le_one)
      exact (congrArg (IsRegularTerm hY θ) (funext fun z => by module)).mp h2
  obtain ⟨L, hL, hLj⟩ : ∃ L : List (v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ), L.length = n + 1 ∧
    ∀ (j : ℕ) (hj : j < L.length), L[j] = N j := ⟨(List.range (n + 1)).map N, by simp, by simp⟩
  have hL' (j : ℕ) (hj : j ≤ n) : polygonPath L j = N j :=
    (polygonPath_natCast (by omega)).trans (hLj j (by omega))
  obtain ⟨b, hb⟩ : ∃ b, ∀ j ≤ n, ∀ z ∈ v.interior, ‖N j z‖ ≤ b := by
    choose! b hb using fun j hj => (hN j hj).exists_norm_le
    obtain ⟨c, hc⟩ := ((Finset.range (n + 1)).image b).exists_le
    exact ⟨c, fun j hj z hz => (hb j hj z hz).trans
      (hc _ (Finset.mem_image_of_mem _ (Finset.mem_range_succ_iff.2 hj)))⟩
  refine ⟨fun x => polygonPath L (n * x), by simpa using hL' 0 n.zero_le,
    by simpa using hL' n le_rfl, fun ε hε => ⟨ε / (2 * |b| * n + 1), by positivity,
      fun x y hxy z hz => ?_⟩, fun x => ?_⟩
  · have h2 (t : ℝ) : polygonPath L t z = polygonPath (L.map fun B => B z) t :=
      map_polygonPath (LinearMap.proj z) L t
    dsimp only
    rw [h2, h2]
    refine (norm_polygonPath_sub_le (L := 2 * |b|) (by positivity) (fun j hj => ?_) _ _).trans ?_
    · rw [List.length_map] at hj
      rw [List.getElem_map, List.getElem_map, hLj, hLj]
      linarith [norm_sub_le (N j z) (N (j + 1) z), hb j (by omega) z hz, hb (j + 1) (by omega) z hz,
        le_abs_self b]
    · rw [lt_div_iff₀ (by positivity)] at hxy
      rw [← mul_sub, abs_mul, Nat.abs_cast]
      linarith [abs_nonneg (x - y)]
  · obtain ⟨j, hj, t, ht, h2⟩ := exists_polygonPath_eq (l := L) (by omega) (n * x)
    rw [hLj, hLj] at h2
    refine ⟨?_, j, by omega, t, ht, h2⟩
    have h3 := isRegularTerm_of_hasTermBound hθ hθs (hN j (by omega)) (hN (j + 1) (by omega)) hC
      (h j (by omega)) (h1 (j + 1) (by omega)) ht
    exact (congrArg (IsRegularTerm hY θ) h2).mpr h3

end EmbeddedContact
