/-
Knots with an L-space surgery: the staircase and the torsion coefficients.
-/
import Canon.Lemmas.FloerApplications.LensSpace.LSpaceKnot.Moments
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LSpaceOfTriangles
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles

/-!
# L-space surgeries

Let a surgery of integral slope `p ≥ 1` on a knot in the three-sphere be an L-space.  The exact
triangle and the large surgeries make the complex of the knot a staircase, so the torsion
coefficients `tₛ` of its normalised Alexander polynomial are non-negative, fall by steps of zero
or one from `s = 0` on and first vanish at the degree `g` of the polynomial.

## Main results

* `FarFloer.LensSpace.exists_staircase_of_isLSpace`: the staircase.
* `FarFloer.LensSpace.exists_genus_of_isLSpace`: the torsion coefficients.
-/

noncomputable section

open Module LaurentPolynomial HeegaardFloer KnotFloer FloerAnalysis
open scoped Manifold ContDiff ENNReal

namespace FarFloer.LensSpace

open Metric (sphere)
open HeegaardFloer.IsKnotFilteredComplex (eulerSum)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {p : ℕ}

/-- **The complex of a knot with an L-space surgery** of slope `p ≥ 1` is a staircase, and its
torsion sums are non-negative. -/
theorem exists_staircase_of_isLSpace (hT : T.IsZeroFramed) (hp : 1 ≤ p)
    (hY : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
      (fun _ => 1) o) (hL : IsLSpace Y) :
    ∃ (G : Type) (_ : Fintype G) (C : KnotComplex G),
      Surgery.IsStaircaseOf K (infinityDifferential C.differential) C.alexander
        C.maslov ∧
      ∀ s, 0 ≤ PlusCone.torsionSum C s := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have h2 : (2 : ℝ≥0∞) < 3 := by norm_num
  have h3 : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hfacts : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ q ∈ z, q ∉ ⋃ i, ⋃ c, Set.range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ q ∈ z, φ q = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun L _ => HS.TriangleFacts M z J L :=
    fun _ Δ _ => Δ.holdsForGenericPaths_triangleFacts
  have hfred := fun (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (i j l : Fin 4)
      (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) =>
    Δ.hasTriangleFredholm_and_index_complexStructurePath h2 h3 hij hjl hil 1
  obtain ⟨G, _, C, hst⟩ := Surgery.exists_isStaircaseOf_of_isLSpace
    (Isotopy.areEquivalent_of_triangles_and_models hfacts
      (Isotopy.hasBandModels_of_fredholm h2 h3 hfred))
    (fun D D' z z' hz hD hD' h => HS.areEquivalent_of_triangles h2 h3 hfred hfacts D D' z z' hz hD
      hD' h)
    (fun _ _ _ _ _ _ _ h₀ _ _ _ _ _ _ h₁ =>
      (Surgery.exists_hat_triangle_of_fredholm h2 h3 hfred hfacts h₀ h₁).2)
    (Surgery.exists_linearEquiv_hatSurgeryHomology_of_triangles hfacts
      (MinusLaws.exists_minusComplex_invariant_of_triangles hfacts K))
    (p := (p : ℤ)) (by exact_mod_cast hp) ⟨hT, o, hY⟩ hL
  refine ⟨G, inferInstance, C, hst, fun s => ?_⟩
  have hanti : Antitone (PlusCone.torsionSum C) := antitone_int_of_succ_le fun t => by
    have h := torsionSum_sub_succ hst.sum_negOnePow (C := C) t
    rcases levelSum_le_eq_zero_or_one hst.sq hst.fil hst.shift hst.deg hst.hook
      hst.sum_negOnePow t with e | e <;> omega
  refine le_trans (le_of_eq ?_) (hanti (show s ≤ s + (∑ x, |C.alexander x - s|) from
    le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => abs_nonneg _)))
  rw [PlusCone.torsionSum, finsum_eq_sum_of_fintype]
  refine (Finset.sum_eq_zero fun x hx => ?_).symm
  have := Finset.single_le_sum (fun y _ => abs_nonneg (C.alexander y - s)) hx
  have := le_abs_self (C.alexander x - s)
  rw [max_eq_left (by omega), mul_zero]

/-- **The torsion coefficients of a knot with an L-space surgery.**  With `g` the degree of the
normalised Alexander polynomial, the `tₛ` vanish exactly for `g ≤ |s|`, are
non-negative and fall from `s = 0` on by steps of zero or one. -/
theorem exists_genus_of_isLSpace (hT : T.IsZeroFramed) (hp : 1 ≤ p)
    (hY : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
      (fun _ => 1) o) (hL : IsLSpace Y) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) :
    ∃ g : ℕ, IsGreatest {j : ℤ | Δ.coeff j ≠ 0} g ∧
      (∀ s, torsionCoeff Δ s = 0 ↔ (g : ℤ) ≤ |s|) ∧ (∀ s, 0 ≤ torsionCoeff Δ s) ∧
      ∀ s, 0 ≤ s → torsionCoeff Δ (s + 1) ≤ torsionCoeff Δ s ∧
        torsionCoeff Δ s ≤ torsionCoeff Δ (s + 1) + 1 := by
  obtain ⟨G, _, C, hst, hnn⟩ := exists_staircase_of_isLSpace hT hp hY hL
  obtain ⟨-, -, t, ⟨ht, htop⟩, ht1⟩ := hst.alexander_shape hΔ
  have hE : Δ = eulerSum C.maslov C.alexander :=
    (Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K).unique hΔ
      hst.isNormalizedAlexanderPolynomial_eulerSum
  have hsym : ∀ n, Δ.coeff (-n) = Δ.coeff n := fun n => by
    conv_rhs => rw [← hΔ.2.1]
    simp
  have ht0 : 0 ≤ t := by
    have := htop (show Δ.coeff (-t) ≠ 0 by rw [hsym]; exact ht)
    omega
  lift t to ℕ using ht0 with g
  have hcs : ∀ s, torsionCoeff Δ s = PlusCone.torsionSum C |s| := fun s => by
    rw [hE, ← torsionCoeff_eulerSum_of_nonneg (abs_nonneg s)]
    simp only [torsionCoeff, abs_abs]
  have hstep : ∀ s, 0 ≤ s → torsionCoeff Δ (s + 1) ≤ torsionCoeff Δ s ∧
      torsionCoeff Δ s ≤ torsionCoeff Δ (s + 1) + 1 := fun s hs => by
    have h := torsionSum_sub_succ hst.sum_negOnePow (C := C) s
    rw [hcs, hcs, abs_of_nonneg hs, abs_of_nonneg (by omega : 0 ≤ s + 1)]
    rcases levelSum_le_eq_zero_or_one hst.sq hst.fil hst.shift hst.deg hst.hook
      hst.sum_negOnePow s with e | e <;> omega
  have htorsion : ∀ s, torsionCoeff Δ s = 0 ↔ (g : ℤ) ≤ |s| := fun s => by
    refine ⟨fun h0 => ?_, fun h => torsionCoeff_eq_zero fun j hj => ?_⟩
    · by_contra hlt
      have hanti : ∀ (k : ℕ) (a : ℤ), 0 ≤ a → torsionCoeff Δ (a + k) ≤ torsionCoeff Δ a := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          intro a ha
          have := (hstep (a + k) (by omega)).1
          have := ih a ha
          push_cast
          rw [← add_assoc]
          omega
      have h1 : torsionCoeff Δ ((g : ℤ) - 1) = 1 := by
        rw [torsionCoeff, Finsupp.sum, Finset.sum_eq_single (g : ℤ) (fun j hj hne => ?_)
          fun hg => (ht (Finsupp.notMem_support_iff.1 hg)).elim,
          abs_of_nonneg (by have := abs_nonneg s; omega), ht1]
        · norm_num
        · have := htop (Finsupp.mem_support_iff.1 hj)
          have := abs_nonneg s
          rw [abs_of_nonneg (by omega), max_eq_right (by omega), zero_mul]
      have h2 := hanti ((g : ℤ) - 1 - |s|).toNat |s| (abs_nonneg s)
      rw [Int.toNat_of_nonneg (by omega), show |s| + ((g : ℤ) - 1 - |s|) = g - 1 by ring, h1,
        hcs |s|, abs_abs, ← hcs, h0] at h2
      omega
    · by_contra hne
      have := htop hne
      omega
  exact ⟨g, ⟨ht, htop⟩, htorsion, fun s => hcs s ▸ hnn _, hstep⟩

/-- With `V i = tᵢ` the torsion coefficients are antitone and first vanish at the degree. -/
theorem antitone_and_isLeast_of_isLSpace (hT : T.IsZeroFramed) (hp : 1 ≤ p)
    (hY : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
      (fun _ => 1) o) (hL : IsLSpace Y) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) :
    Antitone (fun i : ℕ => (torsionCoeff Δ i).toNat) ∧
      ∃ g : ℕ, IsGreatest {j : ℤ | Δ.coeff j ≠ 0} g ∧
        IsLeast {i : ℕ | (torsionCoeff Δ i).toNat = 0} g ∧
        ∀ i : ℕ, ((torsionCoeff Δ i).toNat : ℤ) = torsionCoeff Δ i := by
  obtain ⟨g, hg, hz, hnn, hstep⟩ := exists_genus_of_isLSpace hT hp hY hL hΔ
  have hcast : ∀ i : ℕ, ((torsionCoeff Δ i).toNat : ℤ) = torsionCoeff Δ i := fun i =>
    Int.toNat_of_nonneg (hnn i)
  refine ⟨antitone_nat_of_succ_le fun i => ?_, g, hg, ⟨?_, fun i hi => ?_⟩, hcast⟩
  · have := (hstep i (by omega)).1
    push_cast
    omega
  · simp [(hz g).2 (le_abs_self _)]
  · have := (hz i).1 (by
      have := hcast i
      rw [show (torsionCoeff Δ i).toNat = 0 from hi] at this
      omega)
    rw [Int.abs_natCast] at this
    omega

end FarFloer.LensSpace

end
