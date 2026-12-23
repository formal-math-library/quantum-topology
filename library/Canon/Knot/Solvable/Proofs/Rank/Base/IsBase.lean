/-
The base knots and their fillings.
-/
import Canon.Knot.Solvable.Proofs.Rank.Base.Band
import Canon.Knot.Solvable.Proofs.Rank.Base.Surface
import Canon.Knot.Solvable.Proofs.Rank.Family
import Canon.Lemmas.TopologicalTheories.Rank.Base.BaseForm
import Canon.Lemmas.TopologicalTheories.Rank.Base.BaseModel
import Canon.Lemmas.TopologicalTheories.Rank.Combination.TowerSum

/-!
# The base knots

The knot with Seifert matrix of diagonal `-2`, `-m` on a genus one surface has a zero surgery that
bounds a `0`-solution of second Betti number two with the twisted intersection form of the base
knot with parameter `m`: the four-ball and the solid torus times the circle glued along a band
about the surface.

Route: `FarTopology.Rank.Base.exists_baseSurface`, `FarTopology.Rank.Base.exists_baseBand`,
`FarTopology.Rank.Base.exists_baseTubes`, `FarTopology.Rank.Base.exists_baseModel`,
`FarTopology.Rank.Base.exists_baseForm`.

## Main results

* `FarTopology.Rank.Base.exists_isBase`: the base filling for every positive parameter.
* `FarTopology.Rank.exists_hasChainFilling_basePrime`: the base knots of the family.
-/

open Set Metric Topology Knot AlgebraicTopology
open TopologicalFour.InfiniteRank (pullCochain)
open Surface (StandardCut.carrier)
open scoped Manifold Real

noncomputable section

namespace FarTopology.Rank.Base

/-- The parameter of a positive height below half the width is in the unit interval. -/
theorem bandParam_mem_Ioo {δ u : ℝ} (h0 : 0 < u) (hu : u < δ / 2) :
    bandParam δ u ∈ Ioo (0 : ℝ) 1 := by
  have h1 := abs_bandParam_lt_one (δ := δ) (u := u) (by rwa [abs_of_pos h0])
  refine ⟨div_pos h0 (by rw [abs_of_pos h0]; linarith), (abs_lt.1 h1).2⟩

/-- Opposite heights have opposite parameters. -/
theorem bandParam_neg (δ u : ℝ) : bandParam δ (-u) = -bandParam δ u := by
  simp [bandParam, neg_div]

/-- The parameters about a height that is zero or farther from zero than the radius keep its
sign. -/
theorem bandParam_sign {δ c r x : ℝ} (hr : 0 < r) (hcr : |c| + r < δ / 2) (hc : c = 0 ∨ r < |c|)
    (h : bandParam δ (c - r) < x ∧ x < bandParam δ (c + r) ∧ |x| < 1) :
    |x| < 1 ∧ (0 < bandParam δ c → 0 < x) ∧ (bandParam δ c < 0 → x < 0) := by
  have h0 : bandParam δ 0 = 0 := by simp [bandParam]
  refine ⟨h.2.2, fun hp => ?_, fun hn => ?_⟩
  · rcases hc with rfl | hc
    · rw [h0] at hp; exact absurd hp (lt_irrefl _)
    have hc0 : 0 < c := by
      by_contra hle
      rw [not_lt] at hle
      have hd : 0 < δ - |c| := by linarith [abs_nonneg c]
      exact absurd hp (not_lt.2 (div_nonpos_of_nonpos_of_nonneg hle hd.le))
    rw [abs_of_pos hc0] at hc hcr
    exact (bandParam_mem_Ioo (δ := δ) (sub_pos.2 hc) (by linarith)).1.trans h.1
  · rcases hc with rfl | hc
    · rw [h0] at hn; exact absurd hn (lt_irrefl _)
    have hc0 : c < 0 := by
      by_contra hle
      rw [not_lt] at hle
      have hd : 0 < δ - |c| := by linarith [abs_nonneg c]
      exact absurd hn (not_lt.2 (div_nonneg hle hd.le))
    rw [abs_of_neg hc0] at hc hcr
    have h1 := (bandParam_mem_Ioo (δ := δ) (u := -(c + r)) (by linarith) (by linarith)).1
    rw [bandParam_neg] at h1
    linarith [h.2.1]

/-- **The base knots with their fillings.** -/
theorem exists_isBase {m : ℕ} (hm : 1 ≤ m) :
    ∃ (K : Link (𝓡 3) CappedTube.Sphere₃ 1) (T : Tube K) (W : Type) (_ : TopologicalSpace W)
      (i : C(T.ZeroSurgerySpace, W)) (z : singularChain W 4), T.IsZeroFramed ∧ IsBase m i z := by
  obtain ⟨k, F, ν, hor, e, σ, ε₀, he, hσ, hε, hlk⟩ := exists_baseSurface (-2) (-(m : ℤ))
  obtain ⟨T, δ, β, r, hT, hδ, hβ, hrim, htor, hpush, hinj⟩ := exists_baseBand hor e he
  obtain ⟨η, hη, hηδ, sx, sy, hovals, hrims, htable⟩ :=
    exists_baseTubes hor e hσ hlk hδ hpush hinj
  have habs : ∀ q : ℝ, |q| ≤ 1 / 2 → |q * η| + η / 32 < η := fun q hq => by
    rw [abs_mul, abs_of_pos hη]
    nlinarith
  have hoval : ∀ q : ℝ, |q| ≤ 1 / 2 → q = 0 ∨ 1 / 32 < |q| →
      ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (Tk : Tube K),
        IsBandTube β ovalFamily Tk (bandParam δ (q * η)) ∧
        SignType.sign (Tk.coreFrameDet 0) = sx ∧
        (K 0 : ℝ → EuclideanSpace ℝ (Fin 3)) =
          IsSeifertMatrix.pushOff ν (q * η) (fun t => σ (0, t)) := fun q hq hq' => by
    obtain ⟨K, Tk, ρ, s, hρb, hρ, hρm, hρ0, hs, hsm, hs0, hsb, hK, htube, -, hsign⟩ :=
      hovals (q * η) (η / 32) (by linarith) (habs q hq)
    refine ⟨K, Tk, ⟨ρ, s, hρ, hρm, hρ0, hρb, hs, hsm, hs0, fun y => bandParam_sign
      (by linarith : (0 : ℝ) < η / 32) (by linarith [habs q hq])
      (hq'.imp (fun h => by rw [h, zero_mul]) fun h => ?_) (hsb y),
      fun t z _ => htube t z⟩, hsign, hK⟩
    rw [abs_mul, abs_of_pos hη]
    nlinarith
  have hrim' : ∀ q : ℝ, |q| ≤ 1 / 2 → 1 / 32 < |q| →
      ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (Tk : Tube K),
        IsBandTube β rimFamily Tk (bandParam δ (q * η)) ∧
        SignType.sign (Tk.coreFrameDet 0) = sy ∧
        (K 0 : ℝ → EuclideanSpace ℝ (Fin 3)) =
          IsSeifertMatrix.pushOff ν (q * η) (fun t => σ (t - π / 2, π)) := fun q hq hq' => by
    obtain ⟨K, Tk, ρ, s, hρb, hρ, hρm, hρ0, hs, hsm, hs0, hsb, hK, htube, hsign⟩ :=
      hrims (q * η) (η / 32) (by linarith) (habs q hq)
    refine ⟨K, Tk, ⟨ρ, s, hρ, hρm, hρ0, hρb, hs, hsm, hs0, fun y => bandParam_sign
      (by linarith : (0 : ℝ) < η / 32) (by linarith [habs q hq])
      (Or.inr ?_) (hsb y), fun t z _ => htube t z⟩, hsign, hK⟩
    rw [abs_mul, abs_of_pos hη]
    nlinarith
  obtain ⟨K₀, T₀, ρ₀, s₀, hρ₀b, hρ₀, -, -, hs₀, -, -, hs₀b, hK₀, htube₀, hlk₀, -⟩ :=
    hovals 0 (η / 32) (by linarith) (by rw [abs_zero]; linarith)
  obtain ⟨W, tW, j, j₂, p, i, z, μ, ψ, hj, hglue, hmeet, ⟨hWc, hWm, -⟩, -, -, hz, hrank, hsol, -,
    -, ha₂, haj, hμ, hψ, ha, haψ⟩ := exists_baseModel hT β hβ r hrim htor T₀ (by rw [hlk₀]; rfl)
      hρ₀ hρ₀b hs₀ (fun y => (hs₀b y).2.2) htube₀
  have : T2Space W := hWm.t2Space
  have h := IsSeamGlued.of_model hβ r hrim htor hj hglue hmeet
  -- the tubes of the classes
  obtain ⟨C₀, U₀, hU₀, hU₀s, hC₀⟩ := hoval 0 (by norm_num) (Or.inl rfl)
  obtain ⟨C₁, U₁, hU₁, hU₁s, hC₁⟩ := hoval (1 / 8) (by norm_num) (Or.inr (by norm_num))
  have hq : ∀ (q : ℝ) (i : Fin 2), |![q, -q] i| = |q| := fun q i => by fin_cases i <;> simp
  choose Cy Uy hUy hUys hCy using fun i => hrim' (![1 / 2, -(1 / 2)] i)
    (by rw [hq]; norm_num) (by rw [hq]; norm_num)
  choose Cy' Uy' hUy' hUys' hCy' using fun i => hrim' (![1 / 4, -(1 / 4)] i)
    (by rw [hq]; norm_num) (by rw [hq]; norm_num)
  have hlt : ∀ q : ℝ, |q| ≤ 1 / 2 → |q * η| < η := fun q hq => by linarith [habs q hq]
  rw [zero_mul, show bandParam δ 0 = 0 by simp [bandParam]] at hU₀
  rw [zero_mul] at hC₀
  have hU₁' := bandParam_mem_Ioo (δ := δ) (u := 1 / 8 * η) (by linarith) (by linarith)
  have hd := bandParam_mem_Ioo (δ := δ) (u := 1 / 2 * η) (by linarith) (by linarith)
  have hd' := bandParam_mem_Ioo (δ := δ) (u := 1 / 4 * η) (by linarith) (by linarith)
  have hdd : bandParam δ (1 / 2 * η) ≠ bandParam δ (1 / 4 * η) := fun h => by
    have := (bandParam_strictMonoOn δ).injOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h
    linarith
  obtain ⟨t, ht, φ, hφ, hform⟩ := exists_baseForm h ha haj ha₂ hz hm hU₁' hd hd' hdd U₀ U₁ hU₀ hU₁
    Uy Uy' (fun i => by
      have := hUy i
      fin_cases i
      · exact this
      · simpa [bandParam_neg, neg_mul] using this)
    (fun i => by
      have := hUy' i
      fin_cases i
      · exact this
      · simpa [bandParam_neg, neg_mul] using this)
    hU₀s hU₁s hUys hUys' (ε := -ε₀) (by rcases hε with rfl | rfl <;> simp)
    (by
      rw [hC₀, hC₁]
      exact ((htable 0 (1 / 8 * η) (by rwa [abs_zero]) (hlt _ (by norm_num))).1
        (by linarith : (0 : ℝ) < 1 / 8 * η).ne).1)
    (fun i i' => by
      rw [hCy, hCy']
      refine ((htable _ _ (hlt _ (by rw [hq]; norm_num)) (hlt _ (by rw [hq]; norm_num))).1
        fun h => ?_).2
      have := congrArg abs (mul_right_cancel₀ hη.ne' h)
      rw [hq, hq] at this
      norm_num at this)
    (fun i => by
      rw [hC₀, hCy]
      have h2 := htable 0 (![1 / 2, -(1 / 2)] i * η) (by rwa [abs_zero])
        (hlt _ (by rw [hq]; norm_num))
      fin_cases i
      · exact h2.2.1 (show (0 : ℝ) < 1 / 2 * η by linarith)
      · exact h2.2.2 (show -(1 / 2) * η < (0 : ℝ) by linarith))
  exact ⟨k.toSphere, T, W, tW, i, t • z, hT, hsol,
    isRelativeFundamentalCycle_zsmul hz (Int.isUnit_iff.2 ht), hrank, μ, ψ, _, hμ, hψ, ha, haψ,
    φ, hφ, hform⟩

end FarTopology.Rank.Base

namespace FarTopology.Rank

/-- **The base knots of the family.** -/
theorem exists_hasChainFilling_basePrime (j : ℕ) :
    ∃ K : Link (𝓡 3) CappedTube.Sphere₃ 1, HasChainFilling (basePrime j) 0 K := by
  obtain ⟨K, T, W, tW, i, z, hT, h⟩ := Base.exists_isBase (prime_basePrime j).one_le
  exact ⟨K, T, W, tW, i, z, hT, h⟩

end FarTopology.Rank

end
