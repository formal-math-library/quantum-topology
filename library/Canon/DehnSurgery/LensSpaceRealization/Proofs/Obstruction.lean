/-
Greene's obstruction: a lens space surgery gives a parameter on the Berge list.
-/
import Canon.Lemmas.FloerApplications.LensSpace.AffineShift.Basic
import Canon.Lemmas.FloerApplications.LensSpace.Glue.Class
import Canon.Lemmas.FloerApplications.LensSpace.LSpaceKnot.Proofs.Bounds
import Canon.Lemmas.FloerApplications.LensSpace.Torsion.Recover
import Canon.Lemmas.FloerApplications.LensSpace.UnknotSurgery
import Canon.Lemmas.FloerApplications.LensSpace.Proofs.Walker
import Canon.Lemmas.Greene.ContinuedFraction
import Canon.Surgery.UnknotCharacterisation.Proofs.LensLSpace

/-!
# The obstruction to lens space surgeries

If a surgery of slope `p` on a knot is the oriented lens space `L(p, q)` and the Alexander
polynomial satisfies the torsion identity of the class `k`, `q k² ≡ -1`, then some `k'` on the
Berge list has `q' k'² ≡ -1` with `L(p, q') = L(p, q)`, and a second such knot of class `± k'` has
the same Alexander polynomial.  The lens space is an L-space, so the torsion coefficients of the
knot are non-negative and decrease to zero; the Walker invariant fixes the constant of the affine
equation of least squares, and the changemaker does the rest, the bound `2 g ≤ p + 1` on the
degree `g` included.

## Main results

* `FarFloer.LensSpace.exists_leastSquare_of_lensSpace_surgery`: the least squares of the surgery.
* `FarFloer.LensSpace.exists_isBergeParameter_and_alexander_unique_of_lensSpace_surgery`: the
  parameter, with the Alexander polynomial determined by it.
* `FarFloer.LensSpace.exists_isBergeParameter_of_lensSpace_surgery`: the parameter.
-/

open Metric
open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace FarFloer.LensSpace

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

/-- Non-negative torsion coefficients that do not vanish below `g` make the folded torsion
positive on the half range once `p < 2 g`. -/
theorem toNat_foldedTorsion_pos {Δ : ℤ[T;T⁻¹]} {p g : ℕ} (hp : 0 < p) (hg : p < 2 * g)
    (hzero : ∀ s, torsionCoeff Δ s = 0 ↔ (g : ℤ) ≤ |s|) (hnn : ∀ s, 0 ≤ torsionCoeff Δ s)
    {i : ℕ} (hi : 2 * i ≤ p) : 0 < (foldedTorsion Δ p i).toNat := by
  have hne := mt (hzero i).1 (by rw [Int.abs_natCast]; omega)
  have hnn0 := hnn i
  have hfin : {m : ℤ | torsionCoeff Δ ((i : ℤ) + p * m) ≠ 0}.Finite := by
    refine (Set.finite_Icc (-((g + i : ℕ) : ℤ)) (g + i : ℕ)).subset fun m hm => ?_
    have hlt : |(i : ℤ) + p * m| < g := not_le.1 (mt (hzero _).2 hm)
    rw [abs_lt] at hlt
    constructor <;> push_cast <;> nlinarith
  have hle : torsionCoeff Δ ((i : ℤ) + p * 0) ≤ foldedTorsion Δ p i :=
    single_le_finsum (0 : ℤ) hfin fun m => hnn _
  rw [mul_zero, add_zero] at hle
  omega

/-- For non-negative torsion coefficients vanishing exactly from `g` on and decreasing, the folded
torsion on the half range is all positive or decreasing to zero. -/
theorem toNat_foldedTorsion_spec {Δ : ℤ[T;T⁻¹]} {p g : ℕ} (hp : 0 < p)
    (htop : ∀ j : ℤ, (g : ℤ) < j → Δ.coeff j = 0)
    (hzero : ∀ s, torsionCoeff Δ s = 0 ↔ (g : ℤ) ≤ |s|) (hnn : ∀ s, 0 ≤ torsionCoeff Δ s)
    (hanti : Antitone fun i : ℕ => (torsionCoeff Δ i).toNat) :
    (∀ i : ℕ, 2 * i ≤ p → 0 < (foldedTorsion Δ p i).toNat) ∨
      (AntitoneOn (fun i : ℕ => (foldedTorsion Δ p i).toNat) {i | 2 * i ≤ p} ∧
        (foldedTorsion Δ p (p / 2 : ℕ)).toNat = 0) := by
  by_cases h : 2 * g ≤ p
  · have heq : ∀ i : ℕ, 2 * i ≤ p → foldedTorsion Δ p i = torsionCoeff Δ i := fun i hi =>
      foldedTorsion_eq (by omega) (fun j hj => htop j (by omega)) (by omega)
    refine .inr ⟨fun i hi j hj hij => ?_, ?_⟩
    · simpa only [heq i hi, heq j hj] using hanti hij
    · rw [heq _ (by omega), (hzero _).2 (by rw [Int.abs_natCast]; omega), Int.toNat_zero]
  · exact .inl fun i hi => toNat_foldedTorsion_pos hp (by omega) hzero hnn hi

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {p : ℕ} {q : ℤ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L}
  {Δ : ℤ[T;T⁻¹]}

/-- **The least squares of a lens space surgery.**  On a string of numerator `p` and denominator
`q` they are, along a labelling of step `1 / k`, those of a surgery with the folded torsion as
torsion numbers, and these are non-negative and positive or decreasing to zero. -/
theorem exists_leastSquare_of_lensSpace_surgery (hT : T.IsZeroFramed) (hp : 2 ≤ p)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![1] oM)
    (hL : Manifold3.IsOrientedLensSpace p q oL) (h : M ≃ₜ L) (hh : oM.HomeomorphPreserves oL h)
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ)
    {k : ℤ} (hk : (p : ℤ) ∣ q * k ^ 2 + 1)
    (hid : ∃ (η : ℤˣ) (j : ZMod p), AddMonoidAlgebra.mapDomain (Int.cast : ℤ → ZMod p) Δ *
          (AddMonoidAlgebra.single (k : ZMod p) 1 - 1) *
          (AddMonoidAlgebra.single ((q * k : ℤ) : ZMod p) 1 - 1) =
        (η : ℤ) • (AddMonoidAlgebra.single j 1 * (AddMonoidAlgebra.single 1 1 - 1) ^ 2))
    {l : List ℤ} (hl : ∀ b ∈ l, (2 : ℤ) ≤ b) (hnum : Greene.num l = p)
    (hden : Greene.den l ≡ q [ZMOD p]) :
    ∃ (g : ℕ) (N a : ℤ), 2 * g ≤ p + 1 ∧ (∀ j : ℤ, (g : ℤ) < j → Δ.coeff j = 0) ∧
      (∀ i : ℕ, ((foldedTorsion Δ p i).toNat : ℤ) = foldedTorsion Δ p i) ∧
      ((∀ i : ℕ, 2 * i ≤ p → 0 < (foldedTorsion Δ p i).toNat) ∨
        (AntitoneOn (fun i : ℕ => (foldedTorsion Δ p i).toNat) {i | 2 * i ≤ p} ∧
          (foldedTorsion Δ p (p / 2 : ℕ)).toNat = 0)) ∧
      (∀ i : ℕ, i ≤ p → (foldedTorsion Δ p (p - i : ℕ)).toNat = (foldedTorsion Δ p i).toNat) ∧
      Even (N + Greene.num l + Greene.den l + 1) ∧ a * k ≡ 1 [ZMOD p] ∧
      ∀ i : ℕ, i ≤ p → leastSquare l (N + 2 * a * i) =
        l.length + 1 + 8 * (foldedTorsion Δ p i).toNat - (2 * (i : ℚ) - p) ^ 2 / p := by
  have hΓ := gamma_eq_of_lensSpace_surgery hT hp hM hL h hh hΔ.1
  have : NeZero p := ⟨by omega⟩
  obtain ⟨-, π, hπ, -⟩ := id hL
  -- the lens space is an L-space
  obtain ⟨e, -⟩ := hπ.exists_homeomorph_lensSpace
  have := hπ.compactSpace
  have := hπ.connectedSpace
  have := hπ.t2Space (by omega)
  have := h.symm.compactSpace
  have := h.symm.t2Space
  have : ConnectedSpace M := h.symm.surjective.connectedSpace h.symm.continuous
  have hLS : HeegaardFloer.IsLSpace M :=
    Knot.isLSpace_lensSpace_of_homeomorph (by omega) (hπ.isCoprime (by omega)) (e.trans h.symm)
  have hc : ∀ x : ℤ, (![x] : Fin 1 → ℤ) = fun _ => x := fun x =>
    funext fun i => by fin_cases i; rfl
  rw [hc, hc] at hM
  obtain ⟨g, hgg, hzero, hnn, -⟩ := exists_genus_of_isLSpace hT (by omega) hM hLS hΔ
  have htop : ∀ j : ℤ, (g : ℤ) < j → Δ.coeff j = 0 := fun j hj => by
    by_contra hne
    exact absurd (hgg.2 hne) (by omega)
  have hnat : ∀ i : ℕ, ((foldedTorsion Δ p i).toNat : ℤ) = foldedTorsion Δ p i := fun _ =>
    Int.toNat_of_nonneg (finsum_nonneg fun m => hnn _)
  obtain ⟨a, φ₀, ha, heqn⟩ :=
    exists_affine_leastSquare_eq hp hk hl hnum hden hΔ.2.1 hΔ.2.2 hid hΓ
  have hdich := toNat_foldedTorsion_spec (p := p) (by omega) htop hzero hnn
    (antitone_and_isLeast_of_isLSpace hT (by omega) hM hLS hΔ).1
  have hsymm : ∀ i : ℕ, i ≤ p →
      (foldedTorsion Δ p (p - i : ℕ)).toNat = (foldedTorsion Δ p i).toNat := fun i hi => by
    rw [Nat.cast_sub hi, ← foldedTorsion_neg Δ p (i : ℤ), ← foldedTorsion_add_self Δ p (-i),
      neg_add_eq_sub]
  have hN : Even (1 - (p : ℤ) - Greene.den l + 2 * φ₀ + Greene.num l + Greene.den l + 1) :=
    ⟨1 + φ₀, by rw [hnum]; ring⟩
  have heq : ∀ i : ℕ, i ≤ p → leastSquare l (1 - p - Greene.den l + 2 * φ₀ + 2 * a * i) =
      l.length + 1 + 8 * (foldedTorsion Δ p i).toNat - (2 * (i : ℚ) - p) ^ 2 / p := fun i hi => by
    rw [show 1 - (p : ℤ) - Greene.den l + 2 * φ₀ + 2 * a * i =
      1 - p - Greene.den l + 2 * (φ₀ + a * i) by ring, heqn i hi, ← hnat i]
    rfl
  refine ⟨g, 1 - p - Greene.den l + 2 * φ₀, a, ?_, htop, hnat, hdich, hsymm, hN, ha, heq⟩
  -- by the changemaker some folded torsion vanishes, so `2 g ≤ p + 1`
  by_contra hlt
  obtain ⟨i, hi, h0⟩ := exists_zero_of_leastSquare hl hnum hp hN
    (T := fun i => (foldedTorsion Δ p i).toNat) fun i hi => by
      rcases le_total i (p - i) with e | e
      · rw [min_eq_left e, heq i hi]; ring
      · rw [min_eq_right e, hsymm i hi, heq i hi]; ring
  exact (toNat_foldedTorsion_pos (by omega) (by omega) hzero hnn hi).ne' h0

/-- **Greene's obstruction, with uniqueness.**  A knot with a surgery of slope `p`
orientation-preservingly homeomorphic to `L(p, q)` gives `k` on the Berge list with `q₁ k² ≡ -1`
and `L(p, q₁) = L(p, q)`, and every knot with that lens space surgery and the torsion identity of
the class `± k` has the Alexander polynomial of the given one. -/
theorem exists_isBergeParameter_and_alexander_unique_of_lensSpace_surgery (hT : T.IsZeroFramed)
    (hp : 2 ≤ p)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![1] oM)
    (hL : Manifold3.IsOrientedLensSpace p q oL) (h : M ≃ₜ L) (hh : oM.HomeomorphPreserves oL h)
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ)
    (hid : ∃ (k : ℤ) (η : ℤˣ) (j : ZMod p), (p : ℤ) ∣ q * k ^ 2 + 1 ∧
      AddMonoidAlgebra.mapDomain (Int.cast : ℤ → ZMod p) Δ *
          (AddMonoidAlgebra.single (k : ZMod p) 1 - 1) *
          (AddMonoidAlgebra.single ((q * k : ℤ) : ZMod p) 1 - 1) =
        (η : ℤ) • (AddMonoidAlgebra.single j 1 * (AddMonoidAlgebra.single 1 1 - 1) ^ 2)) :
    ∃ k q₁ : ℤ, Greene.IsBergeParameter p k ∧ (p : ℤ) ∣ q₁ * k ^ 2 + 1 ∧
      Manifold3.IsOrientedLensSpace p q₁ oL ∧
      ∀ (B : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T' : Knot.Tube B),
        T'.IsZeroFramed →
        ∀ {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
          [IsManifold (𝓡 3) ∞ M'] (oM' : Manifold.Orientation (𝓡 3) M'),
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![(p : ℤ)] ![1] oM' →
        ∀ h' : M' ≃ₜ L, oM'.HomeomorphPreserves oL h' →
        ∀ (Δ' : ℤ[T;T⁻¹]), Alexander.IsNormalizedAlexanderPolynomial ↥B.complement Δ' →
        ∀ (k' : ℤ) (η : ℤˣ) (j : ZMod p), ((p : ℤ) ∣ k' - k ∨ (p : ℤ) ∣ k' + k) →
          AddMonoidAlgebra.mapDomain (Int.cast : ℤ → ZMod p) Δ' *
              (AddMonoidAlgebra.single (k' : ZMod p) 1 - 1) *
              (AddMonoidAlgebra.single ((q₁ * k' : ℤ) : ZMod p) 1 - 1) =
            (η : ℤ) • (AddMonoidAlgebra.single j 1 * (AddMonoidAlgebra.single 1 1 - 1) ^ 2) →
          Δ' = Δ := by
  -- the linear lattice
  obtain ⟨l, hl, hnum, hden⟩ := Greene.exists_string (p : ℤ) (q % p)
    (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))
    (by
      obtain ⟨-, π, hπ, -⟩ := id hL
      obtain ⟨a, b, hab⟩ := hπ.isCoprime (by omega)
      exact ⟨a + b * (q / p), b, by linear_combination hab + b * Int.emod_def q p⟩)
  have hdq : Greene.den l ≡ q [ZMOD p] := hden ▸ Int.mod_modEq q p
  obtain ⟨k₀, η, j, hk₀, hid⟩ := hid
  obtain ⟨g, N, a, hg, htop, hnat, hdich, hsymm, hN, -, heqn⟩ :=
    exists_leastSquare_of_lensSpace_surgery hT hp hM hL h hh hΔ hk₀ ⟨η, j, hid⟩ hl hnum hdq
  obtain ⟨k, l₀, hl₀, hk, hdvd, huniq⟩ :=
    exists_isBergeParameter_forall_eq hl hnum hp hN hsymm heqn hdich
  have htwo : ∀ b ∈ l₀, (2 : ℤ) ≤ b := fun b hb => hl b (by
    rcases hl₀ with rfl | rfl <;> simpa using hb)
  have hnum₀ : Greene.num l₀ = p := by
    rcases hl₀ with rfl | rfl <;> simp [Greene.num_reverse, hnum]
  have hLd := isOrientedLensSpace_of_modEq hL hdq.symm
  have hL₀ : Manifold3.IsOrientedLensSpace p (Greene.den l₀) oL := by
    rcases hl₀ with rfl | rfl
    · exact hLd
    · exact isOrientedLensSpace_of_mul_modEq_one hLd (Int.modEq_iff_dvd.2 (by
        rw [← hnum, dvd_sub_comm]; exact Greene.num_dvd_den_mul_den_reverse l))
  refine ⟨k, Greene.den l₀, hk, hdvd, hL₀,
    fun B T' hT' M' _ _ _ oM' hM' h' hh' Δ' hΔ' k' η' j' hk' hid' => ?_⟩
  have hk'' : (p : ℤ) ∣ Greene.den l₀ * k' ^ 2 + 1 := by
    rw [show Greene.den l₀ * k' ^ 2 + 1 =
      Greene.den l₀ * k ^ 2 + 1 + Greene.den l₀ * ((k' - k) * (k' + k)) by ring]
    refine dvd_add hdvd (dvd_mul_of_dvd_right ?_ _)
    rcases hk' with e | e
    · exact dvd_mul_of_dvd_left e _
    · exact dvd_mul_of_dvd_right e _
  obtain ⟨g', N', a', hg', htop', hnat', -, hsymm', hN', ha', heqn'⟩ :=
    exists_leastSquare_of_lensSpace_surgery hT' hp hM' hL₀ h' hh' hΔ' hk'' ⟨η', j', hid'⟩ htwo
      hnum₀ rfl
  have hak : (p : ℤ) ∣ a' * k - 1 ∨ (p : ℤ) ∣ a' * k + 1 := by
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 ha'
    rcases hk' with ⟨d, hd⟩ | ⟨d, hd⟩
    · exact .inl ⟨-c - a' * d, by linear_combination -hc - a' * hd⟩
    · exact .inr ⟨c + a' * d, by linear_combination hc + a' * hd⟩
  have key := huniq N' a' _ hN' hsymm' hak heqn'
  have hsum : ∀ f : ℤ[T;T⁻¹], LaurentPolynomial.invert f = f → ∀ s, f.coeff (-s) = f.coeff s :=
    fun f hf s => by conv_rhs => rw [← hf, LaurentPolynomial.invert_apply]
  refine eq_of_foldedTorsion_eq (p := p) (hsum _ hΔ'.2.1)
    ((coeff_sum_eq_eval₂_one Δ').trans hΔ'.2.2) (hsum _ hΔ.2.1)
    ((coeff_sum_eq_eval₂_one Δ).trans hΔ.2.2) (by omega) hg' htop' hg htop fun i hi => ?_
  rw [← hnat' i, ← hnat i, key i (by omega)]

/-- **Greene's obstruction.**  A knot with a surgery of slope `p` orientation-preservingly
homeomorphic to `L(p, q)` gives a parameter `k` on the Berge list with `q₁ k² ≡ -1` and
`L(p, q₁) = L(p, q)`, once its Alexander polynomial satisfies the torsion identity. -/
theorem exists_isBergeParameter_of_lensSpace_surgery (hT : T.IsZeroFramed) (hp : 2 ≤ p)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![1] oM)
    (hL : Manifold3.IsOrientedLensSpace p q oL) (h : M ≃ₜ L) (hh : oM.HomeomorphPreserves oL h)
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ)
    (hid : ∃ (k : ℤ) (η : ℤˣ) (j : ZMod p), (p : ℤ) ∣ q * k ^ 2 + 1 ∧
      AddMonoidAlgebra.mapDomain (Int.cast : ℤ → ZMod p) Δ *
          (AddMonoidAlgebra.single (k : ZMod p) 1 - 1) *
          (AddMonoidAlgebra.single ((q * k : ℤ) : ZMod p) 1 - 1) =
        (η : ℤ) • (AddMonoidAlgebra.single j 1 * (AddMonoidAlgebra.single 1 1 - 1) ^ 2)) :
    ∃ k q₁ : ℤ, Greene.IsBergeParameter p k ∧ (p : ℤ) ∣ q₁ * k ^ 2 + 1 ∧
      Manifold3.IsOrientedLensSpace p q₁ oL := by
  obtain ⟨k, q₁, hk, hdvd, hL₁, -⟩ :=
    exists_isBergeParameter_and_alexander_unique_of_lensSpace_surgery hT hp hM hL h hh hΔ hid
  exact ⟨k, q₁, hk, hdvd, hL₁⟩

end FarFloer.LensSpace

end
