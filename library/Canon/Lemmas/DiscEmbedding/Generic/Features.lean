import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Features of degree at most two on the plane

The six monomials of degree at most two in the two real coordinates of `ℂ` tell up to three
distinct points apart linearly; multiplied by a function they do so where it is not zero, and
vanish where it is zero.  Perturbations by these six functions are enough for general position of surfaces in a
four-manifold relative to a closed part.

## Main definitions and results

* `DiscEmbedding.quadFeatures χ`: the six monomials times `χ`.
* `DiscEmbedding.linearIndependent_quadFeatures`: distinct points have independent features.
* `DiscEmbedding.surjective_featureSums`: independent features move their points independently.
-/

open Function Set
open scoped ContDiff

noncomputable section

namespace DiscEmbedding

/-- The monomials of degree at most two in the two coordinates. -/
def monomials (z : ℂ) : Fin 6 → ℝ :=
  ![1, z.re, z.im, z.re * z.re, z.re * z.im, z.im * z.im]

/-- The monomials times a function. -/
def quadFeatures (χ : ℂ → ℝ) (z : ℂ) : Fin 6 → ℝ := χ z • monomials z

theorem contDiff_monomials {n : WithTop ℕ∞} : ContDiff ℝ n monomials := by
  have h1 : ContDiff ℝ n Complex.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ n Complex.im := Complex.imCLM.contDiff
  refine contDiff_pi.2 fun j => ?_
  fin_cases j
  exacts [contDiff_const, h1, h2, h1.mul h1, h1.mul h2, h2.mul h2]

theorem contDiff_quadFeatures {n : WithTop ℕ∞} {χ : ℂ → ℝ} (hχ : ContDiff ℝ n χ) :
    ContDiff ℝ n (quadFeatures χ) :=
  hχ.smul contDiff_monomials

/-- A linear functional on the features, read as a quadratic function, can be prescribed at three
distinct points. -/
theorem exists_dot_monomials_eq {z : Fin 3 → ℂ} (hz : Injective z) (i : Fin 3) :
    ∃ c : Fin 6 → ℝ, ∀ l, ∑ j, c j * monomials (z l) j = if l = i then 1 else 0 := by
  -- the product of the two linear forms which vanish at one other point each and are `1` at `z i`
  have hline : ∀ l, l ≠ i → ∃ a b c : ℝ, a + b * (z l).re + c * (z l).im = 0 ∧
      a + b * (z i).re + c * (z i).im = 1 := fun l hl => by
    have hne : z i - z l ≠ 0 := sub_ne_zero.2 fun h => hl (hz h).symm
    have hd : 0 < Complex.normSq (z i - z l) := Complex.normSq_pos.2 hne
    set d := z i - z l with hdef
    refine ⟨-(d.re * (z l).re + d.im * (z l).im) / Complex.normSq d, d.re / Complex.normSq d,
      d.im / Complex.normSq d, by field_simp; ring, ?_⟩
    field_simp
    simp only [hdef, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  obtain ⟨l₁, l₂, h₁, h₂, hcov⟩ : ∃ l₁ l₂, l₁ ≠ i ∧ l₂ ≠ i ∧ ∀ l, l = i ∨ l = l₁ ∨ l = l₂ := by
    fin_cases i
    exacts [⟨1, 2, by decide⟩, ⟨0, 2, by decide⟩, ⟨0, 1, by decide⟩]
  obtain ⟨a, b, c, hl₁, hi₁⟩ := hline l₁ h₁
  obtain ⟨a', b', c', hl₂, hi₂⟩ := hline l₂ h₂
  refine ⟨![a * a', a * b' + b * a', a * c' + c * a', b * b', b * c' + c * b', c * c'],
    fun l => ?_⟩
  have hs : ∀ w : ℂ, ∑ j, ![a * a', a * b' + b * a', a * c' + c * a', b * b', b * c' + c * b',
      c * c'] j * monomials w j =
      (a + b * w.re + c * w.im) * (a' + b' * w.re + c' * w.im) := fun w => by
    simp [Fin.sum_univ_six, monomials]
    ring
  rw [hs]
  rcases hcov l with rfl | rfl | rfl
  · rw [hi₁, hi₂, if_pos rfl, one_mul]
  · rw [hl₁, zero_mul, if_neg h₁]
  · rw [hl₂, mul_zero, if_neg h₂]

/-- Distinct points at which the function is not zero have independent features. -/
theorem linearIndependent_quadFeatures {χ : ℂ → ℝ} {n : ℕ} (hn : n ≤ 3) {z : Fin n → ℂ}
    (hz : Injective z) (hχ : ∀ i, χ (z i) ≠ 0) :
    LinearIndependent ℝ fun i => quadFeatures χ (z i) := by
  -- extend to three distinct points
  have key : ∀ i, ∃ c : Fin 6 → ℝ, ∀ l, ∑ j, c j * monomials (z l) j = if l = i then 1 else 0 := by
    intro i
    obtain ⟨z', hz', hext⟩ : ∃ z' : Fin 3 → ℂ, Injective z' ∧
        ∀ l, z' (Fin.castLE hn l) = z l := by
      obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ℂ (n + 3)
      have hfree : ∃ p : Fin 3 → ℂ, Injective p ∧ ∀ a l, p a ≠ z l := by
        classical
        have hcard : 3 ≤ (s \ Finset.univ.image z).card := by
          have := Finset.le_card_sdiff (Finset.univ.image z) s
          have := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := z)
          simp only [Finset.card_univ, Fintype.card_fin] at this
          omega
        obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hcard
        refine ⟨fun a => (t.equivFinOfCardEq ht).symm a, Subtype.val_injective.comp
          (Equiv.injective _), fun a l h => ?_⟩
        exact (Finset.mem_sdiff.1 (hts ((t.equivFinOfCardEq ht).symm a).2)).2
          (Finset.mem_image.2 ⟨l, Finset.mem_univ l, h.symm⟩)
      obtain ⟨p, hp, hpz⟩ := hfree
      refine ⟨fun a => if h : (a : ℕ) < n then z ⟨a, h⟩ else p a, fun a b hab => ?_, fun l => ?_⟩
      · dsimp only at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (Fin.mk.injEq _ _ _ _ ▸ hz hab)
        · exact absurd hab.symm (hpz b ⟨a, ha⟩)
        · exact absurd hab (hpz a ⟨b, hb⟩)
        · exact hp hab
      · simp
    obtain ⟨c, hc⟩ := exists_dot_monomials_eq hz' (Fin.castLE hn i)
    exact ⟨c, fun l => by simpa [hext, (Fin.castLE_injective hn).eq_iff] using hc (Fin.castLE hn l)⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨c, hc⟩ := key i
  have h2 := congrArg (fun v : Fin 6 → ℝ => ∑ j, c j * v j) hg
  simp only [Finset.sum_apply, Pi.smul_apply, quadFeatures, smul_eq_mul, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, Finset.mul_sum] at h2
  rw [Finset.sum_comm] at h2
  have h3 : ∀ l, ∑ j, c j * (g l * (χ (z l) * monomials (z l) j)) =
      if l = i then g i * χ (z i) else 0 := fun l => by
    rw [show ∑ j, c j * (g l * (χ (z l) * monomials (z l) j)) =
      g l * χ (z l) * ∑ j, c j * monomials (z l) j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hc l]
    split_ifs with h <;> simp [h]
  simp only [h3, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  exact (mul_eq_zero.1 h2).resolve_right (hχ i)

/-- The nonzero features at up to three distinct points are independent. -/
theorem linearIndependent_quadFeatures_ne_zero {χ : ℂ → ℝ} {n : ℕ} (hn : n ≤ 3) {z : Fin n → ℂ}
    (hz : ∀ i l, χ (z i) ≠ 0 → χ (z l) ≠ 0 → z i = z l → i = l) :
    LinearIndependent ℝ fun i : {i // quadFeatures χ (z i) ≠ 0} => quadFeatures χ (z i) := by
  classical
  have hne : ∀ i : {i // quadFeatures χ (z i) ≠ 0}, χ (z i) ≠ 0 := fun i h =>
    i.2 (by rw [quadFeatures, h, zero_smul])
  let e := (Fintype.equivFin {i // quadFeatures χ (z i) ≠ 0}).symm
  refine (linearIndependent_equiv e).1 ?_
  exact linearIndependent_quadFeatures (z := fun i => z (e i))
    ((Fintype.card_subtype_le _).trans (by simpa using hn))
    (fun a b h => e.injective (Subtype.ext (hz _ _ (hne _) (hne _) h))) fun i => hne (e i)

/-- Independent features move their points independently. -/
theorem surjective_featureSums {W : Type*} [AddCommGroup W] [Module ℝ W] {J : ℕ} {ι : Type*}
    [Fintype ι] {a : ι → Fin J → ℝ} (ha : LinearIndependent ℝ a) :
    Surjective fun δ : Fin J → W => fun i => ∑ j, a i j • δ j := by
  classical
  intro w
  have hex : ∀ i, ∃ c : Fin J → ℝ, ∀ l, ∑ j, a l j * c j = if l = i then 1 else 0 := fun i => by
    obtain ⟨f, hf⟩ := LinearMap.exists_extend
      ((Finsupp.lapply i).comp ha.repr : Submodule.span ℝ (range a) →ₗ[ℝ] ℝ)
    refine ⟨fun j => f (Pi.single j 1), fun l => ?_⟩
    have hal : a l = ∑ j, a l j • (Pi.single j (1 : ℝ) : Fin J → ℝ) := by
      ext j; simp [Pi.single_apply]
    have h := LinearMap.congr_fun hf ⟨a l, Submodule.subset_span (mem_range_self l)⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lapply_apply,
      ha.repr_eq_single l ⟨a l, Submodule.subset_span (mem_range_self l)⟩ rfl] at h
    rw [hal, map_sum] at h
    simpa [Finsupp.single_apply] using h
  choose c hc using hex
  refine ⟨fun j => ∑ i, c i j • w i, funext fun l => ?_⟩
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, hc]

end DiscEmbedding
