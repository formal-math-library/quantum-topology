/-
The product of bounded sets of quantum observables.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.Operations
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.FlowBound
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Observables
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.BoundedTensor

/-!
# The product is bounded

At small scales uniform in bounded sets of factors the product of observables on disjoint opens is
the product of series.  So it has supports in the union of common supports of the factors and is
bounded there on each test kernel, and the flow carries the bounds to every parametrix.

## Main results

* `BVTheory.distSupport_seriesObservableMul_subset`: the support of a product of series.
* `BVTheory.QuantisationOf.exists_bound_seriesObservableMul`: products of series are bounded.
* `BVTheory.QuantisationOf.isScalarlyBounded_image2_productOf`: products of bounded sets.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- A product of series has in each coefficient its support among the points of the supports of
the coefficients of no higher order and degree. -/
theorem distSupport_seriesObservableMul_subset {E : FieldBundle n M} {A B : Series E} {p q : ℤ}
    (hA : ∀ j l, A j l ∈ observableTerms E l univ p)
    (hB : ∀ j l, B j l ∈ observableTerms E l univ q)
    {C : Set M} (hC : IsCompact C) {i m : ℕ}
    (hAC : ∀ j ≤ i, ∀ l ≤ m, distSupport (A j l) ⊆ univ.pi fun _ => C)
    (hBC : ∀ j ≤ i, ∀ l ≤ m, distSupport (B j l) ⊆ univ.pi fun _ => C) :
    distSupport (seriesObservableMul A B i m) ⊆ univ.pi fun _ => C := by
  have h : seriesObservableMul A B i m ∈ observableTerms E m C (p + q) := by
    rw [seriesObservableMul, Finset.sum_apply]
    refine Submodule.sum_mem _ fun r hr => ?_
    rw [observableMul_eq_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr hs
    exact mulTerm_mem
      ⟨(hA _ _).1, ⟨C, subset_rfl, hC, hAC _ (by omega) _ (by omega)⟩, (hA _ _).2.2⟩
      ⟨(hB _ _).1, ⟨C, subset_rfl, hC, hBC _ (by omega) _ (by omega)⟩, (hB _ _).2.2⟩
  obtain ⟨C', hC', -, hs⟩ := h.2.1
  exact hs.trans (pi_mono fun _ _ => hC')

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)

/-- **Products of series of bounded sets of observables are bounded** at every parametrix. -/
theorem QuantisationOf.exists_bound_seriesObservableMul
    (hex : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
    (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W) {U V : Set M} {p q : ℤ}
    {B B' : Set (QuantumSeries G)} (hB : B ⊆ {O | I.IsObservable U p O.family})
    (hB' : B' ⊆ {O | I.IsObservable V q O.family}) (hb : IsBoundedObservables U B)
    (hb' : IsBoundedObservables V B') (Ψ : Parametrix G) (i m : ℕ) {v : Kernel T.bundle m}
    (hv : IsSmoothKernel v) : ∃ c : ℝ, ∀ O ∈ B, ∀ O' ∈ B',
      |seriesObservableMul (O.family Ψ) (O'.family Ψ) i m v| ≤ c := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hlow : ∀ {B₀ : Set (QuantumSeries G)} {U₀ : Set M} {p₀ : ℤ} (j l : ℕ),
      B₀ ⊆ {O | I.IsObservable U₀ p₀ O.family} → IsBoundedObservables U₀ B₀ →
      (∃ D : Set M, IsCompact D ∧ ∀ O ∈ B₀, distSupport (O.family Ψ j l) ⊆ univ.pi fun _ => D) ∧
        ∀ u : Kernel T.bundle l, IsSmoothKernel u →
          ∃ c : ℝ, ∀ O ∈ B₀, |O.family Ψ j l u| ≤ c := fun {B₀ U₀ p₀} j l h₁ h₂ => by
    obtain ⟨D, hD, hDs⟩ := I.exists_common_compact (exists_difference_supported hex) hwithin h₁ h₂.2
      (j, l) Ψ
    exact ⟨⟨D, hD, hDs⟩, fun u hu => exists_bound_smoothKernel (S := B₀)
      (F := fun O => O.family Ψ j l) (fun O hO => (h₁ hO).isDistribution Ψ j l)
      (isCompact_univ_pi fun _ => hD) hDs (h₂.1 (j, l) Ψ) hu⟩
  obtain ⟨c, hc⟩ := exists_bound_sum (S := B ×ˢ B') (Finset.HasAntidiagonal.antidiagonal i)
    (f := fun r o => observableMul (o.1.family Ψ r.1) (o.2.family Ψ r.2) m v) fun r _ => by
    obtain ⟨c, hc⟩ := exists_bound_observableMul (S := B) (S' := B')
      (A := fun O => O.family Ψ r.1) (B := fun O => O.family Ψ r.2)
      (fun O hO l => (hB hO).isDistribution Ψ r.1 l) (fun O hO l => (hB' hO).isDistribution Ψ r.2 l)
      m (fun l _ => (hlow r.1 l hB hb).1) (fun l _ => (hlow r.2 l hB' hb').1)
      (fun l _ => (hlow r.1 l hB hb).2) (fun l _ => (hlow r.2 l hB' hb').2) hv
    exact ⟨c, fun o ho => hc _ ho.1 _ ho.2⟩
  refine ⟨c, fun O hO O' hO' => ?_⟩
  rw [seriesObservableMul, Finset.sum_apply, Finset.sum_apply]
  exact hc (O, O') ⟨hO, hO'⟩

/-- **The product takes pairs of bounded sets of observables on disjoint opens to bounded sets.** -/
theorem QuantisationOf.isScalarlyBounded_image2_productOf
    (hex : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
    (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    (hprod : ∀ {U V W : Opens M}, U ≤ W → V ≤ W → Disjoint U V → ∀ p q,
      ∀ A : QuantumSeries G, I.IsObservable U p A.family → ∀ B : QuantumSeries G,
        I.IsObservable V q B.family → ∃ R : QuantumSeries G, I.IsObservable W (p + q) R.family ∧
        I.IsSmallScaleProduct A.family B.family R.family ∧
          I.IsObservableProduct A.family B.family R.family)
    {U V W : Opens M} (hU : U ≤ W) (hV : V ≤ W) (hUV : Disjoint U V) {p q : ℤ}
    {B B' : Set (QuantumSeries G)} (hB : B ⊆ {O | I.IsObservable U p O.family})
    (hB' : B' ⊆ {O | I.IsObservable V q O.family})
    (hbd : IsScalarlyBounded (ObservableProbe.eval (G := G) (U := (U : Set M))) B)
    (hbd' : IsScalarlyBounded (ObservableProbe.eval (G := G) (U := (V : Set M))) B') :
    IsScalarlyBounded (ObservableProbe.eval (G := G) (U := (W : Set M)))
      (Set.image2 I.productOf B B') := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hPc : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
      IsPropagatorDifference Φ Ψ P → IsContractionKernel P := fun _ _ _ h => h.isContractionKernel
  have hP := exists_difference_supported hex
  obtain ⟨hs, hb⟩ := (I.isScalarlyBounded_iff_observables hex hwithin U.isOpen hB).1 hbd
  obtain ⟨hs', hb'⟩ := (I.isScalarlyBounded_iff_observables hex hwithin V.isOpen hB').1 hbd'
  have hspec : ∀ O ∈ B, ∀ O' ∈ B', I.IsObservable W (p + q) (I.productOf O O').family ∧
      I.IsSmallScaleProduct O.family O'.family (I.productOf O O').family := fun O hO O' hO' => by
    obtain ⟨R, hR, h, -⟩ := hprod hU hV hUV p q O (hB hO) O' (hB' hO')
    rw [I.productOf_eq hex hwithin hR h]
    exact ⟨hR, h⟩
  have hR : Set.image2 I.productOf B B' ⊆ {O | I.IsObservable W (p + q) O.family} :=
    image2_subset_iff.2 fun O hO O' hO' => (hspec O hO O' hO').1
  have hdisj : Disjoint (U : Set M) (V : Set M) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Opens.coe_inf, hUV.eq_bot, Opens.coe_bot]
  -- at small scales uniform in the factors the product is that of series
  have hmul : ∀ a : ℕ × ℕ, ∃ Z, IsDiagonalNhd Z ∧ ∀ O ∈ B, ∀ O' ∈ B', ∀ Ψ : Parametrix G,
      Ψ.IsWithin Z →
        I.productOf O O' a Ψ = seriesObservableMul (O.family Ψ) (O'.family Ψ) a.1 a.2 := by
    intro a
    obtain ⟨Z, hZ, L, -, h⟩ := I.exists_common_eq_mul hPc hex hwithin U.isOpen V.isOpen hdisj
      (B := QuantumSeries.family '' B) (B' := QuantumSeries.family '' B')
      (by rintro _ ⟨O, hO, rfl⟩; exact hB hO) (by rintro _ ⟨O, hO, rfl⟩; exact hB' hO)
      (fun b => let ⟨C, hCU, hC, X, _, hX, _, h⟩ := hs b
        ⟨C, hCU, hC, X, hX, by rintro _ ⟨O, hO, rfl⟩ Φ hΦ; exact h O hO Φ fun x hx => hΦ hx.1⟩)
      (fun b => let ⟨C, hCU, hC, X, _, hX, _, h⟩ := hs' b
        ⟨C, hCU, hC, X, hX, by rintro _ ⟨O, hO, rfl⟩ Φ hΦ; exact h O hO Φ fun x hx => hΦ hx.1⟩) a
    exact ⟨Z, hZ, fun O hO O' hO' Ψ hΨ => h _ (mem_image_of_mem _ hO) _ (mem_image_of_mem _ hO')
      W (p + q) _ (hspec O hO O' hO').1 (hspec O hO O' hO').2 Ψ (IsSmallOver.of_subset hΨ L)⟩
  choose Z hZ hmul using hmul
  have hsR : HasSupportsOverCompacts (W : Set M) (Set.image2 I.productOf B B') := by
    refine I.hasSupportsOverCompacts_of_common hP hwithin W.isOpen hR fun a => ?_
    obtain ⟨s, hsw⟩ := exists_finset_weight_le (2 * a.1 + a.2)
    choose C hCU hC X _ hX _ hCs using fun b : s => hs b.1
    choose C' hCU' hC' X' _ hX' _ hCs' using fun b : s => hs' b.1
    refine ⟨(⋃ b, C b) ∪ ⋃ b, C' b, union_subset ((iUnion_subset hCU).trans hU)
      ((iUnion_subset hCU').trans hV), (isCompact_iUnion hC).union (isCompact_iUnion hC'),
      Z a ∩ ((⋂ b, X b) ∩ ⋂ b, X' b),
      (hZ a).inter ((IsDiagonalNhd.iInter hX).inter (IsDiagonalNhd.iInter hX')), ?_⟩
    rintro _ ⟨O, hO, O', hO', rfl⟩ Φ hΦ
    rw [hmul a O hO O' hO' Φ fun x hx => (hΦ hx).1]
    exact distSupport_seriesObservableMul_subset
      (fun j l => ((hB hO).isClassicalObservable Φ j).coeff l)
      (fun j l => ((hB' hO').isClassicalObservable Φ j).coeff l)
      ((isCompact_iUnion hC).union (isCompact_iUnion hC'))
      (fun j hj l hl => (hCs ⟨(j, l), hsw _ (by simp only; omega)⟩ O hO Φ
        fun x hx => mem_iInter.1 (hΦ hx.1).2.1 _).trans
          (pi_mono fun _ _ => (subset_iUnion C _).trans subset_union_left))
      fun j hj l hl => (hCs' ⟨(j, l), hsw _ (by simp only; omega)⟩ O' hO' Φ
        fun x hx => mem_iInter.1 (hΦ hx.1).2.2 _).trans
          (pi_mono fun _ _ => (subset_iUnion C' _).trans subset_union_right)
  refine (I.isScalarlyBounded_iff_observables hex hwithin W.isOpen hR).2
    ⟨hsR, fun a Φ w hw => ?_⟩
  -- the bounds at one small scale are carried by the flow
  obtain ⟨s, hsw⟩ := exists_finset_weight_le (2 * a.1 + a.2)
  obtain ⟨Ψ, hΨ⟩ := hwithin (⋂ b : s, Z b.1) (IsDiagonalNhd.iInter fun b : s => hZ b.1)
  obtain ⟨P, hPd⟩ := hex Ψ Φ
  refine I.exists_bound_of_scale hPd (hPc _ _ _ hPd) hR a
    (fun b _ => I.exists_common_compact hP hwithin hR hsR b Ψ) (fun b hbw v hv => ?_) hw
  obtain ⟨c, hc⟩ := I.exists_bound_seriesObservableMul hex hwithin hB hB' ⟨hb, hs⟩ ⟨hb', hs'⟩ Ψ b.1
    b.2 hv.1
  refine ⟨c, ?_⟩
  rintro _ ⟨O, hO, O', hO', rfl⟩
  rw [hmul b O hO O' hO' Ψ (hΨ.trans (iInter_subset (fun c : s => Z c.1) ⟨b, hsw b hbw⟩))]
  exact hc O hO O' hO'

end BVTheory

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M]
variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G)

/-- **Products of series of bounded sets of observables are bounded** at every parametrix. -/
theorem exists_bound_seriesObservableMul
    (hex : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
    (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W) {U V : Set M} {p q : ℤ}
    {B B' : Set (QuantumSeries G)} (hB : B ⊆ {O | I.IsObservable U p O.family})
    (hB' : B' ⊆ {O | I.IsObservable V q O.family}) (hb : IsBoundedObservables U B)
    (hb' : IsBoundedObservables V B') (Ψ : Parametrix G) (i m : ℕ) {v : Kernel T.bundle m}
    (hv : IsSmoothKernel v) : ∃ c : ℝ, ∀ O ∈ B, ∀ O' ∈ B',
      |seriesObservableMul (O.family Ψ) (O'.family Ψ) i m v| ≤ c := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.exists_bound_seriesObservableMul hex hwithin hB hB' hb hb' Ψ i m hv

end BVTheory.Quantisation
