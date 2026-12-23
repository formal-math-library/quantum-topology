/-
The square of a differential of signed counts of orbits of discs.
-/
import Canon.FloerAnalysis.Juxtaposition
import Canon.HeegaardFloer.Holomorphic.Orientation
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.ZMod.Basic

/-!
# The square of the signed differential

Where the orbits of the counted discs between two generators are finite in number, the signed
count is the sum of their signs.
The coefficient of the square of the differential is then the sum over the broken pairs of
counted discs, so the square vanishes as soon as the signed pairs over each class cancel.

## Main results

* `FarFloer.Signs.signedCount_eq_finsum`: the count as a sum over the orbits.
* `FarFloer.Signs.signedDifferential_signedDifferential_eq_zero`: the square of the differential.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (o : CoherentOrientation 𝒥 Tα Tβ)
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **The signed count is the sum over the orbits** of the counted classes, when these orbits are
finite in number. -/
theorem signedCount_eq_finsum {x y : ↥(Tα ∩ Tβ)} {P : WhitneyClass Tα Tβ (x : X) y → Prop}
    (hfin : Finite (Σ φ : {φ // P φ},
      ↥(unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ.1))) :
    o.signedCount J x y P =
      ∑ᶠ t : Σ φ : {φ // P φ}, ↥(unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ.1),
        o.diskSign J t.1.1 t.2.1 := by
  classical
  have := Fintype.ofFinite (Σ φ : {φ // P φ},
    ↥(unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ.1))
  set U := fun φ => unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ
  unfold CoherentOrientation.signedCount
  rw [finsum_eq_sum_of_support_subset _
    (s := Finset.univ.image fun t : Σ φ : {φ // P φ}, ↥(U φ.1) => t.1.1) ?_,
    finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to
      (t := Finset.univ.image fun t : Σ φ : {φ // P φ}, ↥(U φ.1) => t.1.1)
        (g := fun t : Σ φ : {φ // P φ}, ↥(U φ.1) => t.1.1)
      fun t ht => Finset.mem_image_of_mem _ ht]
  · refine Finset.sum_congr rfl fun φ hφ => ?_
    obtain ⟨⟨⟨φ', hφ'⟩, O₀⟩, -, rfl⟩ := Finset.mem_image.1 hφ
    rw [if_pos hφ', ← finsum_set_coe_eq_finsum_mem,
      Finset.sum_subtype (p := fun t : Σ φ : {φ // P φ}, ↥(U φ.1) => t.1.1 = φ') _ (by simp),
      ← finsum_eq_sum_of_fintype]
    let e : ↥(U φ') ≃ {t : Σ φ : {φ // P φ}, ↥(U φ.1) // t.1.1 = φ'} :=
      Equiv.ofBijective (fun O => ⟨⟨⟨φ', hφ'⟩, O⟩, rfl⟩) ⟨fun O O' h => by simpa using h, by
        rintro ⟨⟨⟨φ, hφ⟩, O⟩, h⟩
        obtain rfl : φ = φ' := h
        exact ⟨O, rfl⟩⟩
    rw [← finsum_comp_equiv e]
    exact finsum_congr fun O => rfl
  · intro φ hne
    rw [Function.mem_support] at hne
    split_ifs at hne with hφ
    · obtain ⟨O, hO, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hne
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨⟨φ, hφ⟩, O, hO⟩, Finset.mem_univ _, rfl⟩)
    · exact absurd rfl hne

/-- Products of sums over pairs that cancel over each value of a map add up to zero. -/
theorem sum_finsum_mul_finsum_eq_zero {ι χ : Type*} [Fintype ι] {A B : ι → Type*}
    [∀ i, Finite (A i)] [∀ i, Finite (B i)] (f : ∀ i, A i → ℤ) (g : ∀ i, B i → ℤ)
    (j : ∀ i, A i → B i → χ)
    (h : ∀ c, ∑ᶠ t : {t : Σ i, A i × B i // j t.1 t.2.1 t.2.2 = c},
      f t.1.1 t.1.2.1 * g t.1.1 t.1.2.2 = 0) :
    ∑ i, (∑ᶠ a, f i a) * ∑ᶠ b, g i b = 0 := by
  classical
  have := fun i => Fintype.ofFinite (A i)
  have := fun i => Fintype.ofFinite (B i)
  simp only [finsum_eq_sum_of_fintype, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [← Fintype.sum_sigma' fun (i : ι) (t : A i × B i) => f i t.1 * g i t.2,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image
      fun t : Σ i, A i × B i => j t.1 t.2.1 t.2.2) (g := fun t => j t.1 t.2.1 t.2.2)
      fun t ht => Finset.mem_image_of_mem _ ht]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [Finset.sum_subtype (p := fun t : Σ i, A i × B i => j t.1 t.2.1 t.2.2 = c) _ (by simp),
    ← finsum_eq_sum_of_fintype]
  exact h c

variable {P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop} {G : Set ↥(Tα ∩ Tβ)}

/-- **The differential squares to zero** on finitely many generators, when the orbits of counted
discs are finite in number and the signed broken pairs over each class cancel. -/
theorem signedDifferential_signedDifferential_eq_zero [Finite G]
    (hfin : ∀ x y : ↥G, Finite (Σ φ : {φ // P x y φ},
      ↥(unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x.1 : X) y.1 φ.1)))
    (hpairs : ∀ (x v : ↥G) (χ : WhitneyClass Tα Tβ (x.1 : X) v.1),
      ∑ᶠ t : {t : Σ y : ↥G, (Σ φ : {φ // P x y φ},
            ↥(unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x.1 : X) y.1 φ.1)) ×
          Σ ψ : {ψ // P y v ψ},
            ↥(unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (y.1 : X) v.1 ψ.1) //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        o.diskSign J t.1.2.1.1.1 t.1.2.1.2.1 * o.diskSign J t.1.2.2.1.1 t.1.2.2.2.1 = 0)
    (c : ↥G →₀ ℤ) : o.signedDifferential J P G (o.signedDifferential J P G c) = 0 := by
  classical
  have := Fintype.ofFinite ↥G
  have hd : ∀ a b : ↥G, o.signedDifferential J P G (Finsupp.single a 1) b =
      o.signedCount J a b (P a b) := fun a b => by
    simp [CoherentOrientation.signedDifferential, finsum_eq_sum_of_fintype,
      Finsupp.finsetSum_apply, Finsupp.single_apply]
  suffices h : o.signedDifferential J P G ∘ₗ o.signedDifferential J P G = 0 from
    LinearMap.congr_fun h c
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun v => ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply, Finsupp.coe_zero,
    Pi.zero_apply]
  generalize hD : o.signedDifferential J P G = D at hd ⊢
  rw [← Finsupp.univ_sum_single (D (Finsupp.single x 1)), map_sum, Finsupp.finsetSum_apply]
  have hy : ∀ y : ↥G, D (Finsupp.single y (D (Finsupp.single x 1) y)) v =
      o.signedCount J x y (P x y) * o.signedCount J y v (P y v) := fun y => by
    rw [← mul_one (D (Finsupp.single x 1) y), ← Finsupp.smul_single', map_smul, Finsupp.smul_apply,
      hd, hd, smul_eq_mul]
  simp only [hy, signedCount_eq_finsum o (hfin x _), signedCount_eq_finsum o (hfin _ v)]
  have := fun y => hfin x y
  have := fun y => hfin y v
  exact sum_finsum_mul_finsum_eq_zero (ι := ↥G)
    (fun y (t : Σ φ : {φ // P x y φ},
      ↥(unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x.1 : X) y.1 φ.1)) =>
        o.diskSign J t.1.1 t.2.1)
    (fun y (t : Σ ψ : {ψ // P y v ψ},
      ↥(unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (y.1 : X) v.1 ψ.1)) =>
        o.diskSign J t.1.1 t.2.1)
    (fun y s t => juxtapose s.1.1 t.1.1) (hpairs x v)

end FarFloer.Signs
