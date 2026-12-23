/-
Piecewise-linear isotopies of homeomorphisms of a disc times a torus.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.TorusGroup
import Canon.Lemmas.PL.SelectionAlgebra

/-!
# Piecewise-linear isotopies of a disc times a torus

Isotopy is an equivalence relation on the piecewise-linear homeomorphisms of `[0, 1]^j × T^q` that
fix the boundary.

## Main results

* `KirbySiebenmann.IsIsotopic.refl`, `KirbySiebenmann.IsIsotopic.symm`,
  `KirbySiebenmann.IsIsotopic.trans`: isotopy is an equivalence relation.
* `KirbySiebenmann.IsIsotopic.cover`: lifts of isotopic homeomorphisms to a covering are isotopic.
-/

open Set Topology

namespace KirbySiebenmann

variable {ι : Type*} [Finite ι] {S : Set ι} {f g h : (ι → ℝ) ≃ₜ (ι → ℝ)}

/-- An isotopy, as a map of pairs of a time and a point. -/
theorem isIsotopic_iff : IsIsotopic S f g ↔ ∃ F : ℝ × (ι → ℝ) → ι → ℝ, Continuous F ∧
    (∀ p, PL.IsAffineSelectionAt id F p) ∧ (∀ t, ∃ e ∈ torusGroup S, ∀ x, e x = F (t, x)) ∧
      (∀ x, F (0, x) = f x) ∧ ∀ x, F (1, x) = g x :=
  ⟨fun ⟨H, h⟩ => ⟨Function.uncurry H, h⟩, fun ⟨F, h⟩ => ⟨Function.curry F, h⟩⟩

/-- A piecewise-linear change of the time and the point keeps a map piecewise linear. -/
theorem isAffineSelectionAt_comp {F : ℝ × (ι → ℝ) → ι → ℝ}
    (hF : ∀ p, PL.IsAffineSelectionAt id F p) (a : ℝ × (ι → ℝ) →ᵃ[ℝ] ℝ × (ι → ℝ))
    (p : ℝ × (ι → ℝ)) : PL.IsAffineSelectionAt id (F ∘ a) p := by
  cases nonempty_fintype ι
  exact (hF (a p)).comp (f' := a)
    (PL.isAffineSelectionAt_of_eventually_eq_affine a (.of_forall fun _ => rfl))
    a.continuous_of_finiteDimensional.continuousAt

/-- A homeomorphism is isotopic to itself. -/
theorem IsIsotopic.refl (hf : f ∈ torusGroup S) : IsIsotopic S f f :=
  isIsotopic_iff.2 ⟨f ∘ Prod.snd, f.continuous.comp continuous_snd, fun p =>
    (hf.1 p.2).comp (f' := Prod.snd) (PL.isAffineSelectionAt_of_eventually_eq_affine AffineMap.snd
      (.of_forall fun _ => rfl)) continuousAt_snd, fun _ => ⟨f, hf, fun _ => rfl⟩, fun _ => rfl,
    fun _ => rfl⟩

/-- Isotopy is symmetric. -/
theorem IsIsotopic.symm (hfg : IsIsotopic S f g) : IsIsotopic S g f := by
  obtain ⟨F, hc, hF, hS, h0, h1⟩ := isIsotopic_iff.1 hfg
  let a : ℝ × (ι → ℝ) →ᵃ[ℝ] ℝ × (ι → ℝ) :=
    ((AffineMap.const ℝ ℝ (1 : ℝ) - AffineMap.id ℝ ℝ).comp AffineMap.fst).prod AffineMap.snd
  have ha (t : ℝ) (x : ι → ℝ) : a (t, x) = (1 - t, x) := rfl
  refine isIsotopic_iff.2 ⟨F ∘ a, ?_, isAffineSelectionAt_comp hF a, fun t => ?_, fun x => ?_,
    fun x => ?_⟩
  · cases nonempty_fintype ι
    exact hc.comp a.continuous_of_finiteDimensional
  · obtain ⟨e, he, h⟩ := hS (1 - t)
    exact ⟨e, he, fun x => (h x).trans (congrArg F (ha t x)).symm⟩
  · simp [ha, h1]
  · simp [ha, h0]

/-- Isotopy is transitive. -/
theorem IsIsotopic.trans (hfg : IsIsotopic S f g) (hgh : IsIsotopic S g h) : IsIsotopic S f h := by
  cases nonempty_fintype ι
  obtain ⟨F, hc, hF, hS, h0, h1⟩ := isIsotopic_iff.1 hfg
  obtain ⟨G, hc', hG, hS', h0', h1'⟩ := isIsotopic_iff.1 hgh
  let a : ℝ × (ι → ℝ) →ᵃ[ℝ] ℝ × (ι → ℝ) := ((2 : ℝ) • AffineMap.fst).prod AffineMap.snd
  let b : ℝ × (ι → ℝ) →ᵃ[ℝ] ℝ × (ι → ℝ) :=
    ((2 : ℝ) • AffineMap.fst - AffineMap.const ℝ _ (1 : ℝ)).prod AffineMap.snd
  have ha (t : ℝ) (x : ι → ℝ) : a (t, x) = (2 * t, x) := rfl
  have hb (t : ℝ) (x : ι → ℝ) : b (t, x) = (2 * t - 1, x) := rfl
  refine isIsotopic_iff.2 ⟨fun p => if p.1 ≤ 1 / 2 then F (a p) else G (b p), ?_, fun p =>
    (isAffineSelectionAt_comp hF a p).ite (isAffineSelectionAt_comp hG b p) _, fun t => ?_,
      fun x => ?_, fun x => ?_⟩
  · refine (hc.comp a.continuous_of_finiteDimensional).if_le
      (hc'.comp b.continuous_of_finiteDimensional) continuous_fst continuous_const fun p hp => ?_
    obtain ⟨t, x⟩ := p
    obtain rfl : t = 1 / 2 := hp
    simp [ha, hb, h1, h0']
  · by_cases ht : t ≤ 1 / 2
    · obtain ⟨e, he, h⟩ := hS (2 * t)
      exact ⟨e, he, fun x => (h x).trans (if_pos ht).symm⟩
    · obtain ⟨e, he, h⟩ := hS' (2 * t - 1)
      exact ⟨e, he, fun x => (h x).trans (if_neg ht).symm⟩
  · simp [ha, h0]
  · refine (if_neg (by norm_num)).trans ?_
    norm_num [hb, h1']

/-- Homeomorphisms `a` and `b` around isotopic ones. -/
theorem IsIsotopic.mul {T : Set ι} {a b : (ι → ℝ) ≃ₜ (ι → ℝ)}
    (ha : ∀ x, PL.IsAffineSelectionAt id a x) (hb : ∀ x, PL.IsAffineSelectionAt id b x)
    (hab : ∀ e ∈ torusGroup S, a * e * b ∈ torusGroup T) (hfg : IsIsotopic S f g) :
    IsIsotopic T (a * f * b) (a * g * b) := by
  cases nonempty_fintype ι
  obtain ⟨F, hc, hF, hS, h0, h1⟩ := isIsotopic_iff.1 hfg
  refine isIsotopic_iff.2 ⟨fun p => a (F (p.1, b p.2)), a.continuous.comp (hc.comp (by fun_prop)),
    fun p => ?_, fun t => ?_, fun x => congrArg a (h0 (b x)), fun x => congrArg a (h1 (b x))⟩
  · have h2 : PL.IsAffineSelectionAt id (fun q : ℝ × (ι → ℝ) => (q.1, b q.2)) p := .prodMk
      (PL.isAffineSelectionAt_of_eventually_eq_affine AffineMap.fst (.of_forall fun _ => rfl))
      ((hb p.2).comp (f' := Prod.snd) (PL.isAffineSelectionAt_of_eventually_eq_affine AffineMap.snd
        (.of_forall fun _ => rfl)) continuousAt_snd)
    have hcb : Continuous fun q : ℝ × (ι → ℝ) => (q.1, b q.2) := by fun_prop
    exact (ha _).comp (f' := fun q : ℝ × (ι → ℝ) => F (q.1, b q.2))
      ((hF _).comp (f' := fun q : ℝ × (ι → ℝ) => (q.1, b q.2)) h2 hcb.continuousAt)
      (hc.comp hcb).continuousAt
  · obtain ⟨e, he, h⟩ := hS t
    exact ⟨_, hab e he, fun x => congrArg a (h (b x))⟩

/-- Lifts of isotopic homeomorphisms to a covering are isotopic. -/
theorem IsIsotopic.cover {c : ι → ℝˣ} (hc : IsCovering S c) (hfg : IsIsotopic S f g) :
    IsIsotopic S (toCover c f) (toCover c g) :=
  hfg.mul (fun x => by simpa only [← stretch_inv] using isAffineSelectionAt_stretch c⁻¹ x)
    (isAffineSelectionAt_stretch c) fun _ he => toCover_mem hc he

end KirbySiebenmann
