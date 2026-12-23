/-
The closed braid of a word followed by a positive full twist with a new last strand.
-/
import Canon.Lemmas.Braid.MeridianStrand.Dip
import Canon.Lemmas.Braid.MeridianStrand.Meridian
import Canon.Lemmas.Manifold3.SlamDunk.HasMeridian

/-!
# A positive full twist with a new strand adds a meridian

Let `u` be a word whose permutation fixes the last slot. The closed braid of `u` with one more
strand that goes once around the last, by two positive crossings, is the closed braid of `u` with
the counterclockwise meridian of the component of its last strand added.

## Main results

* `Braid.MeridianStrand.exists_hasMeridian_of_twisted`.
-/

open scoped Manifold

namespace Braid.MeridianStrand

open ClosedBraid

variable {n : ℕ} (u : List (Fin (n + 1 - 1) × Bool)) (i : Fin (n + 1 + 1 - 1)) (b : Bool)

/-- The full twist does not change the permutation. -/
theorem strandPerm_twisted : strandPerm (twisted u i b) = strandPerm (u.map liftLetter) := by
  rw [twisted, strandPerm_append, strandPerm_twist, one_mul]

variable {m : ℕ} {f : Fin m → Fin (n + 1)}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- **A strand that goes once around the last adds a meridian.** The closed braid of `u`, with a
new last strand that goes once around the old last strand by two positive crossings, is isotopic to
the closed braid of `u` with the counterclockwise meridian of the component of its last strand. -/
theorem exists_hasMeridian_of_twisted (hi : i.val = n)
    (hlast : strandPerm u (Fin.last n) = Fin.last n) (hK : IsClosedBraidFrom u f K) {j : Fin m}
    (hj : f j = Fin.last n) :
    ∃ (K₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (K₂ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + 1)),
      K.IsotopicB K₁ ∧ K₁.HasMeridian j K₂ ∧ K₂.IsotopicB L ∧
        IsClosedBraidFrom (twisted u i true)
          (Fin.snoc (fun c => (f c).castSucc) (Fin.last (n + 1))) L := by
  obtain ⟨_, ⟨hf, -⟩, -⟩ := hK.exists_innerStrand (Fin.last m)
  rw [Fin.insertNth_last', ← strandPerm_twisted u i true] at hf
  set g : Fin (m + 1) → Fin (n + 1 + 1) := Fin.snoc (fun c => (f c).castSucc) (Fin.last (n + 1))
    with hg
  have hL := isClosedBraidFrom_closedBraid (twisted u i true) g hf
  obtain ⟨Ls, hiso, hLs⟩ := exists_isotopicB_point u hi hL
  -- the old strands, with a thin tube
  have hK₁ : ∀ c t, Ls.sublink Fin.castSuccEmb c t =
      point u true (f c).castSucc (Function.minimalPeriod (strandPerm u) (f c) * t) := fun c t => by
    refine (hLs c.castSucc t).trans ?_
    rw [hg, Fin.snoc_castSucc, strandPerm_twisted, minimalPeriod_map_liftLetter_castSucc]
  have hH := confHomotopic_dip u true
  have hc := hH.isConfLoop_right
  obtain ⟨ε, hε, hε1, T, hT, hTp⟩ := exists_tube_pageDisc (Ls.sublink Fin.castSuccEmb)
    (fun c => minimalPeriod_pos _ (f c))
    (P := fun c θ => (radius u (f c).castSucc θ, height u true (f c).castSucc θ))
    (fun c => (hc.contDiff_r _).prodMk (hc.contDiff_z _)) (fun c θ => hc.pos _ _) hK₁ one_pos
  -- the circle of the last strand shrinks to the meridian of the tube
  have h1 : (1 : ℝ) ≤ √(1 + (1 / 2) ^ 2) := Real.one_le_sqrt.2 (by norm_num)
  have h0 : (√(1 + (1 / 2 : ℝ) ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  obtain ⟨K₂, hiso₂, hq, ho⟩ := exists_isotopicB_circle u hlast hf hLs (q := Fin.last m)
    (Fin.snoc_last _ _) (ρ := ε * (√(1 + (1 / 2) ^ 2))⁻¹ / 2) (by positivity)
    (by nlinarith [inv_nonneg.2 (zero_le_one.trans h1)]) (-(Real.pi / 2))
  refine ⟨_, K₂, _, isotopic_of_confHomotopic hH f hK.1 K _ hK.2 hK₁,
    ⟨fun c t => ho _ (Fin.castSucc_lt_last c).ne t, T.toSphere, hT, fun t => congrArg _ ?_⟩,
    (hiso.trans hiso₂).symm, hL⟩
  have hnorm : ‖Complex.exp (t * Complex.I) / 2‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_ofNat]
  rw [hq, ← sub_eq_add_neg, hTp, Knot.univBall_zero_apply hε, hnorm, pageDisc, hK₁, hj, mul_zero,
    point_castSucc_last_zero u hlast]
  ext k
  fin_cases k <;>
    simp [circle, cyl, sign, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two] <;> ring

end Braid.MeridianStrand
