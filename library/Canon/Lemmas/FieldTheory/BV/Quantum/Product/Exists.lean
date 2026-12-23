/-
The product of quantum observables on disjoint open sets exists.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.ContractionKernel
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Difference
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Stable
import Mathlib.Topology.Sets.Opens

/-!
# Existence of products of observables

In each order and degree the product of two observables on disjoint open sets is stable under the
flow between small scales.  Carried by the flow from small scales to every scale it is an
observable on every set that holds both open sets.

## Main results

* `BVTheory.IsObservableFlow.apply_eq`: a flow sees only the start up to its rank.
* `BVTheory.QuantisationOf.exists_isSmallScaleProduct`: existence of the product.
* `BVTheory.QuantisationOf.exists_product_observables`: the same for open sets.
-/

open scoped Manifold ContDiff
open Set Finset TopologicalSpace

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

section

variable {E : FieldBundle n M} {P : Kernel E 2}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- Of the start of a flow only the values on test kernels matter. -/
theorem IsObservableFlow.congr_start {A X X' R : Series E} (h : IsObservableFlow P A X R)
    (hX : ∀ i m, ∀ w : Kernel E m, IsTestKernel w → X i m w = X' i m w) :
    IsObservableFlow P A X' R := by
  obtain ⟨γ, η, hγ0, hγ, hη0, rest⟩ := h
  exact ⟨γ, η, hγ0, hγ, fun i m w hw => (hη0 i m w hw).trans (hX i m w hw), rest⟩

/-- **A flow sees only the start up to its rank.** -/
theorem IsObservableFlow.apply_eq {A X X' R R' : Series E} (h : IsObservableFlow P A X R)
    (h' : IsObservableFlow P A X' R') {a : ℕ × ℕ}
    (hX : ∀ b : ℕ × ℕ, seriesRank b ≤ seriesRank a → ∀ w : Kernel E b.2, IsTestKernel w →
      X b.1 b.2 w = X' b.1 b.2 w) : R a.1 a.2 = R' a.1 a.2 := by
  obtain ⟨γ, η, hγ0, hγ, hη0, hη1, hη, hdγ, hdη⟩ := h
  obtain ⟨γ', η', hγ0', hγ', hη0', hη1', hη', hdγ', hdη'⟩ := h'
  have hγγ : ∀ t, γ' t = γ t := interactionPath_unique hγ' hγ hdγ' hdγ (hγ0'.trans hγ0.symm)
  rw [← hη1, ← hη1']
  exact observablePath_unique (N := seriesRank a + 1) hγ
    (fun t i k => ⟨(hη t i k).1, (hη t i k).2.2⟩) (fun t i k => ⟨(hη' t i k).1, (hη' t i k).2.2⟩)
    hdη (fun i m w hw t => by simpa only [hγγ] using hdη' i m w hw t)
    (fun i m him w hw => by
      rw [hη0 i m w hw, hη0' i m w hw]
      exact hX (i, m) (Nat.lt_succ_iff.1 him) w hw)
    (Nat.lt_succ_self _) 1

end

namespace QuantisationOf

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)
  (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
  (hcomp : ∀ {Φ Ψ Θ : Parametrix G} {P Q R : Kernel T.bundle 2}, IsPropagatorDifference Φ Ψ P →
    IsPropagatorDifference Ψ Θ Q → IsPropagatorDifference Φ Θ R →
    ∀ {d : ℤ} {O O₁ O₂ : Series T.bundle},
      (∀ i m, O i m ∈ observableTerms T.bundle m Set.univ d) →
      IsObservableFlow P (I.interaction Φ) O O₁ → IsObservableFlow Q (I.interaction Ψ) O₁ O₂ →
      IsObservableFlow R (I.interaction Φ) O O₂)
include hwithin hcomp

/-- **The product of observables on disjoint open sets exists**: an observable on every open set
that holds both, the product at small scales carried by the flow. -/
theorem exists_isSmallScaleProduct {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) {p q : ℤ} {A B : QuantumSeries G} (hA : I.IsObservable U p A.family)
    (hB : I.IsObservable V q B.family) :
    ∃ R : QuantumSeries G,
      (∀ W, IsOpen W → U ⊆ W → V ⊆ W → I.IsObservable W (p + q) R.family) ∧
      I.IsSmallScaleProduct A.family B.family R.family ∧
      I.IsObservableProduct A.family B.family R.family := by
  classical
  have hPc : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
      IsPropagatorDifference Φ Ψ P → IsContractionKernel P := fun _ _ _ h => h.isContractionKernel
  set X : Parametrix G → Series T.bundle := fun Ψ =>
    seriesObservableMul (A.family Ψ) (B.family Ψ) with hX
  have hXmem : ∀ Ψ i m, X Ψ i m ∈ observableTerms T.bundle m Set.univ (p + q) := fun Ψ i m =>
    (seriesObservableMul_mem (hA.isClassicalObservable Ψ) (hB.isClassicalObservable Ψ) i).coeff m
  choose W₀ hW₀ hstable using fun a => I.exists_product_stable hPc hU hV hdisj hA hB a
  choose s hs using fun a : ℕ × ℕ => exists_finset_weight_le (seriesRank a)
  have hs' : ∀ a b : ℕ × ℕ, seriesRank b ≤ seriesRank a → b ∈ s a := fun a b h =>
    hs a b ((weight_le_seriesRank b).trans h)
  set W₁ : ℕ × ℕ → Set (Fin 2 → M) := fun a => ⋂ b : s a, W₀ b with hW₁def
  have hW₁ : ∀ a, IsDiagonalNhd (W₁ a) := fun a => IsDiagonalNhd.iInter fun b : s a => hW₀ b
  -- flows
  choose Ψ₀ hΨ₀ using fun a => hwithin _ (hW₁ a)
  choose K hK using fun Φ Ψ : Parametrix G => exists_isPropagatorDifference Φ Ψ
  choose S hS hSmem using fun (Φ Ψ : Parametrix G) (Y : Series T.bundle)
    (hY : ∀ i m, Y i m ∈ observableTerms T.bundle m Set.univ (p + q)) =>
    exists_isObservableFlow (hPc Φ Ψ _ (hK Φ Ψ)) (I.isRGFlow Φ Ψ _ (hK Φ Ψ)) hY
  let R : QuantumSeries G := fun a Φ => S (Ψ₀ a) Φ (X (Ψ₀ a)) (hXmem _) a.1 a.2
  -- at small scales the flow keeps the product
  have hkeep : ∀ (a b : ℕ × ℕ), seriesRank b ≤ seriesRank a → ∀ Ψ Ψ' : Parametrix G,
      Ψ.IsWithin (W₁ a) → Ψ'.IsWithin (W₁ a) →
        S Ψ Ψ' (X Ψ) (hXmem _) b.1 b.2 = X Ψ' b.1 b.2 := fun a b hb Ψ Ψ' hΨ hΨ' =>
    hstable b Ψ Ψ' (fun x hx => Set.mem_iInter.1 (hΨ hx) ⟨b, hs' a b hb⟩)
      (fun x hx => Set.mem_iInter.1 (hΨ' hx) ⟨b, hs' a b hb⟩) _ (hK Ψ Ψ') _
      ((hS _ _ _ _).congr_start fun i m w hw => seriesObservableMul_apply _ _ _ _ hw.1)
  -- independence of the small scale
  have hkey : ∀ a (Φ Ψ : Parametrix G), Ψ.IsWithin (W₁ a) → ∀ P, IsPropagatorDifference Ψ Φ P →
      ∀ S', IsObservableFlow P (I.interaction Ψ) (X Ψ) S' → S' a.1 a.2 = R a Φ := by
    intro a Φ Ψ hΨ P hP S' hS'
    obtain ⟨S₂, hS₂, -⟩ := exists_isObservableFlow (hPc _ _ _ hP) (I.isRGFlow Ψ Φ P hP)
      (hSmem (Ψ₀ a) Ψ (X (Ψ₀ a)) (hXmem _))
    have h₂ := hcomp (hK _ _) hP (hK _ _) (hXmem _) (hS (Ψ₀ a) Ψ _ (hXmem _)) hS₂
    show S' a.1 a.2 = S (Ψ₀ a) Φ _ _ a.1 a.2
    rw [(hS (Ψ₀ a) Φ _ (hXmem _)).apply_eq h₂ fun _ _ _ _ => rfl,
      hS'.apply_eq hS₂ fun b hb w _ => by rw [hkeep a b hb _ _ (hΨ₀ a) hΨ]]
  have hvalue : ∀ a (Ψ : Parametrix G), Ψ.IsWithin (W₁ a) → R a Ψ = X Ψ a.1 a.2 := fun a Ψ hΨ =>
    (hkey a Ψ Ψ hΨ _ (hK Ψ Ψ) _ (hS Ψ Ψ _ (hXmem _))).symm.trans (hkeep a a le_rfl Ψ Ψ hΨ hΨ)
  have hRmem : ∀ a Φ, R a Φ ∈ observableTerms T.bundle a.2 Set.univ (p + q) := fun a Φ =>
    hSmem _ _ _ _ a.1 a.2
  refine ⟨R, fun W hW hUW hVW => ⟨hW, fun Φ i k => (hRmem (i, k) Φ).1,
    fun Φ i k => (hRmem (i, k) Φ).2.2.1, fun Φ i k => (hRmem (i, k) Φ).2.2.2,
    fun Φ i k => (hRmem (i, k) Φ).2.1,
    fun Φ Φ' P hP => ?_, fun i k => ?_⟩, fun i m => ?_, fun Φ i m => ?_⟩
  · -- the flow
    obtain ⟨F, hF, -⟩ := exists_isObservableFlow (hPc Φ Φ' P hP) (I.isRGFlow Φ Φ' P hP)
      (O := R.family Φ) fun i m => hRmem (i, m) Φ
    convert hF using 1
    refine funext fun i => funext fun m => ?_
    obtain ⟨Ψ, hΨ⟩ := hwithin _ (IsDiagonalNhd.iInter fun b : s (i, m) => hW₁ b)
    have hΨb : ∀ b : ℕ × ℕ, seriesRank b ≤ seriesRank (i, m) → Ψ.IsWithin (W₁ b) :=
      fun b hb x hx => Set.mem_iInter.1 (hΨ hx) ⟨b, hs' _ b hb⟩
    obtain ⟨S₂, hS₂, -⟩ := exists_isObservableFlow (hPc Φ Φ' P hP) (I.isRGFlow Φ Φ' P hP)
      (hSmem Ψ Φ (X Ψ) (hXmem _))
    rw [hF.apply_eq hS₂ (a := (i, m)) fun b hb w _ => by
      rw [hkey b Φ Ψ (hΨb b hb) _ (hK Ψ Φ) _ (hS Ψ Φ _ (hXmem _))]; rfl]
    exact (hkey (i, m) Φ' Ψ (hΨb _ le_rfl) _ (hK Ψ Φ') S₂
      (hcomp (hK Ψ Φ) hP (hK Ψ Φ') (hXmem _) (hS Ψ Φ _ (hXmem _)) hS₂)).symm
  · -- the supports
    choose C hCU hC Z hZ hsupp using fun b : ℕ × ℕ => hA.support b.1 b.2
    choose C' hCV hC' Z' hZ' hsupp' using fun b : ℕ × ℕ => hB.support b.1 b.2
    let t := range (i + 1) ×ˢ range (k + 1)
    let D := ⋃ b ∈ t, (C b ∪ C' b)
    refine ⟨D, Set.iUnion₂_subset fun b _ => Set.union_subset ((hCU b).trans hUW)
      ((hCV b).trans hVW), t.isCompact_biUnion fun b _ => (hC b).union (hC' b),
      W₁ (i, k) ∩ ⋂ b : t, (Z b ∩ Z' b),
      (hW₁ _).inter (IsDiagonalNhd.iInter fun b : t => (hZ b).inter (hZ' b)), fun Φ hΦ => ?_⟩
    have hD : IsCompact D := t.isCompact_biUnion fun b _ => (hC b).union (hC' b)
    have hmem : ∀ (b : ℕ × ℕ), b ∈ t → A.family Φ b.1 b.2 ∈ observableTerms T.bundle b.2 D p ∧
        B.family Φ b.1 b.2 ∈ observableTerms T.bundle b.2 D q := fun b hb => by
      have hsub : C b ∪ C' b ⊆ D := Set.subset_biUnion_of_mem (u := fun b => C b ∪ C' b) hb
      refine ⟨⟨hA.isDistribution Φ b.1 b.2, ⟨D, subset_rfl, hD,
          (hsupp b Φ fun x hx => (Set.mem_iInter.1 (hΦ hx).2 ⟨b, hb⟩).1).trans
            (Set.pi_mono fun _ _ => subset_union_left.trans hsub)⟩,
          hA.isSymmetric Φ b.1 b.2, hA.isOfDegree Φ b.1 b.2⟩,
        ⟨hB.isDistribution Φ b.1 b.2, ⟨D, subset_rfl, hD,
          (hsupp' b Φ fun x hx => (Set.mem_iInter.1 (hΦ hx).2 ⟨b, hb⟩).2).trans
            (Set.pi_mono fun _ _ => subset_union_right.trans hsub)⟩,
          hB.isSymmetric Φ b.1 b.2, hB.isOfDegree Φ b.1 b.2⟩⟩
    have hXD : X Φ i k ∈ observableTerms T.bundle k D (p + q) := by
      simp only [hX, seriesObservableMul, Finset.sum_apply, observableMul_eq_sum]
      refine Submodule.sum_mem _ fun r hr => Submodule.sum_mem _ fun l hl => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hr hl
      have hmemt : ∀ j l, j ≤ i → l ≤ k → (j, l) ∈ t := fun j l hj hl =>
        Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
      exact mulTerm_mem (hmem (r.1, l.1) (hmemt _ _ (by omega) (by omega))).1
        (hmem (r.2, l.2) (hmemt _ _ (by omega) (by omega))).2
    obtain ⟨D', hD'D, -, hD'⟩ := hXD.2.1
    show distSupport (R (i, k) Φ) ⊆ _
    rw [hvalue (i, k) Φ fun x hx => (hΦ hx).1]
    exact hD'.trans (Set.pi_mono fun _ _ => hD'D)
  · -- small scales
    exact ⟨W₁ (i, m), hW₁ _, fun Ψ hΨ w hw => by
      show R (i, m) Ψ w = _
      rw [hvalue (i, m) Ψ hΨ]
      exact seriesObservableMul_apply _ _ _ _ hw.1⟩
  · -- the product
    refine ⟨W₁ (i, m), hW₁ _, hwithin _ (hW₁ _), fun Ψ hΨ => ⟨⟨_, _, hK Ψ Φ,
      (hS Ψ Φ _ (hXmem _)).congr_start fun j l v hv => seriesObservableMul_apply _ _ _ _ hv.1⟩,
      fun P hP S' hS' w hw => ?_⟩⟩
    rw [hkey (i, m) Φ Ψ hΨ P hP S'
      (hS'.congr_start fun j l v hv => (seriesObservableMul_apply _ _ _ _ hv.1).symm)]
    rfl

/-- **The products for open sets.** -/
theorem exists_product_observables {U V W : Opens M} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V)
    (p q : ℤ) : ∀ A : QuantumSeries G, I.IsObservable U p A.family →
      ∀ B : QuantumSeries G, I.IsObservable V q B.family →
      ∃ R : QuantumSeries G, I.IsObservable W (p + q) R.family ∧
        I.IsSmallScaleProduct A.family B.family R.family ∧
        I.IsObservableProduct A.family B.family R.family := fun A hA B hB => by
  obtain ⟨R, hR, h₁, h₂⟩ := I.exists_isSmallScaleProduct hwithin hcomp U.isOpen V.isOpen
    (Opens.coe_disjoint.2 h) hA hB
  exact ⟨R, hR W W.isOpen hU hV, h₁, h₂⟩

end QuantisationOf

end BVTheory

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G)
  (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
  (hcomp : ∀ {Φ Ψ Θ : Parametrix G} {P Q R : Kernel T.bundle 2}, IsPropagatorDifference Φ Ψ P →
    IsPropagatorDifference Ψ Θ Q → IsPropagatorDifference Φ Θ R →
    ∀ {d : ℤ} {O O₁ O₂ : Series T.bundle},
      (∀ i m, O i m ∈ observableTerms T.bundle m Set.univ d) →
      IsObservableFlow P (I.interaction Φ) O O₁ → IsObservableFlow Q (I.interaction Ψ) O₁ O₂ →
      IsObservableFlow R (I.interaction Φ) O O₂)
include hwithin hcomp

/-- **The product of observables on disjoint open sets exists**: an observable on every open set
that holds both, the product at small scales carried by the flow. -/
theorem exists_isSmallScaleProduct {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) {p q : ℤ} {A B : QuantumSeries G} (hA : I.IsObservable U p A.family)
    (hB : I.IsObservable V q B.family) :
    ∃ R : QuantumSeries G,
      (∀ W, IsOpen W → U ⊆ W → V ⊆ W → I.IsObservable W (p + q) R.family) ∧
      I.IsSmallScaleProduct A.family B.family R.family ∧
      I.IsObservableProduct A.family B.family R.family := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.exists_isSmallScaleProduct hwithin hcomp hU hV hdisj hA hB

end BVTheory.Quantisation
