/-
The product of quantum observables on disjoint open sets is stable at small scales.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Exists
import Canon.Lemmas.FieldTheory.BV.Quantum.FlowUnique
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.KernelProperties
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Leibniz
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Unique
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Observables

/-!
# Stability of products at small scales

For observables on disjoint open sets and each order and degree there is a neighbourhood of the
diagonal such that between parametrices inside it the linearised flow takes the product at the
first to the product at the second: along the path the two factors keep supports in disjoint
compact sets, which a small kernel does not link, so the flow obeys the Leibniz rule.

## Main results

* `BVTheory.IsObservableFlow.exists_path`: the path behind a flow.
* `BVTheory.observableCross_apply_eq_zero`: cross terms of supports that the kernel does not link.
* `BVTheory.QuantisationOf.exists_product_stable`: stability.
* `BVTheory.QuantisationOf.exists_common_eq_mul`: products at scales uniform in the factors.
-/

open scoped Manifold ContDiff
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

section

variable {E : FieldBundle n M} {P : Kernel E 2} {p q d : ℤ}

/-- **The path behind a flow**: a flow of coefficients of observables along a given path of
interactions has a path of coefficients of observables. -/
theorem IsObservableFlow.exists_path {A O R : Series E} (h : IsObservableFlow P A O R)
    (hP : IsContractionKernel P) {γ : ℝ → Series E} (hγ0 : γ 0 = A)
    (hγ : ∀ t, IsInteraction (γ t))
    (hdγ : ∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t)
    (hO : ∀ i m, O i m ∈ observableTerms E m Set.univ d) :
    ∃ η : ℝ → Series E, η 0 = O ∧ η 1 = R ∧
      (∀ t i m, η t i m ∈ observableTerms E m Set.univ d) ∧
      ∀ i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ, HasDerivAt (fun t => η t i m w)
        (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t := by
  obtain ⟨γ', η', hγ0', hγ', hη0', hη1', hη', hdγ', hdη'⟩ := h
  obtain ⟨η, hη0, hη, hdη⟩ := exists_observablePath hP hγ hdγ hO
  refine ⟨η, hη0, funext fun i => funext fun m => ?_, hη, hdη⟩
  have hγγ : ∀ t, γ' t = γ t := interactionPath_unique hγ' hγ hdγ' hdγ (hγ0'.trans hγ0.symm)
  rw [← hη1']
  exact observablePath_unique (N := seriesRank (i, m) + 1) hγ
    (fun t i k => ⟨(hη t i k).1, (hη t i k).2.1⟩)
    (fun t i k => ⟨(hη' t i k).1, (hη' t i k).2.2⟩) hdη
    (fun j l w hw t => by simpa only [hγγ] using hdη' j l w hw t)
    (fun j l _ w hw => by rw [hη0, hη0' j l w hw]) (Nat.lt_succ_self _) 1

/-- **Cross terms of two coefficient sequences vanish** when the kernel links no point of the
supports of the one with a point of those of the other. -/
theorem observableCross_apply_eq_zero (hP : IsContractionKernel P) {X Y : Jet E}
    (hX : X ∈ observableJets E p) (hY : Y ∈ observableJets E q) {S S' : Set M} {m : ℕ}
    (hXS : ∀ l ≤ m + 1, distSupport (X l) ⊆ Set.univ.pi fun _ => S)
    (hYS : ∀ l ≤ m + 1, distSupport (Y l) ⊆ Set.univ.pi fun _ => S')
    (h : ∀ a ∈ S, ∀ b ∈ S', (a, b) ∉ kernelRelation P) : observableCross P X Y m = 0 := by
  rw [observableCross_apply]
  refine Finset.sum_eq_zero fun r _ => funext fun w => ?_
  have hr := Finset.mem_antidiagonal.mp r.2
  obtain ⟨hX₁, hX₂, -, -⟩ := mem_observableJets.1 hX (1 + r.1.1)
  obtain ⟨hY₁, hY₂, -, -⟩ := mem_observableJets.1 hY (1 + r.1.2)
  obtain ⟨hd, hsupp⟩ := crossContract_spec hX₁ hX₂.isCompact_distSupport hY₁
    hY₂.isCompact_distSupport hP.isSmoothKernel
  refine hd.apply_eq_zero_of_disjoint (Set.disjoint_left.2 fun y _ hy => ?_)
  obtain ⟨π, hπ, x, hx, z, hz, hxz, -⟩ := hsupp hy
  obtain ⟨a, b, hab⟩ := exists_related_crossArray P hπ
  exact h _ (hXS _ (by omega) hx a trivial) _ (hYS _ (by omega) hz b trivial) (hab x z hxz)

end

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle} {I : QuantisationOf G S₀}
  {U U' : Set M} {p q : ℤ} {O O' : I.Family}

/-- **Stability, uniformly.**  For sets of observables on disjoint open sets with common supports
at small scales there is for each order and degree a neighbourhood of the diagonal such that
the linearised flow takes products to products from parametrices inside it to those that are small
over a compact set. -/
theorem QuantisationOf.exists_product_stable_of_common
    (hPc : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
      IsPropagatorDifference Φ Ψ P → IsContractionKernel P)
    (hU : IsOpen U) (hU' : IsOpen U') (hdisj : Disjoint U U') {B B' : Set I.Family}
    (hB : ∀ O ∈ B, I.IsObservable U p O) (hB' : ∀ O ∈ B', I.IsObservable U' q O)
    (hC : ∀ b : ℕ × ℕ, ∃ C ⊆ U, IsCompact C ∧ ∃ W, IsDiagonalNhd W ∧
      ∀ O ∈ B, ∀ Φ : Parametrix G, Φ.IsWithin W →
        distSupport (O Φ b.1 b.2) ⊆ Set.univ.pi fun _ => C)
    (hC' : ∀ b : ℕ × ℕ, ∃ C ⊆ U', IsCompact C ∧ ∃ W, IsDiagonalNhd W ∧
      ∀ O ∈ B', ∀ Φ : Parametrix G, Φ.IsWithin W →
        distSupport (O Φ b.1 b.2) ⊆ Set.univ.pi fun _ => C) (a : ℕ × ℕ) :
    ∃ W, IsDiagonalNhd W ∧ ∃ L, IsCompact L ∧ ∀ O ∈ B, ∀ O' ∈ B', ∀ Ψ Ψ' : Parametrix G,
      Ψ.IsWithin W → IsSmallOver (distSupport Ψ'.1) L W →
        ∀ P, IsPropagatorDifference Ψ Ψ' P → ∀ R,
          IsObservableFlow P (I.interaction Ψ) (seriesMul (O Ψ) (O' Ψ)) R →
            R a.1 a.2 = seriesObservableMul (O Ψ') (O' Ψ') a.1 a.2 := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  set N := 2 * a.1 + a.2
  obtain ⟨s₀, hs₀⟩ := exists_finset_weight_le N
  obtain ⟨s₁, hs₁⟩ := exists_finset_weight_le (N + 1)
  set s := s₀.filter fun b : ℕ × ℕ => 2 * b.1 + b.2 ≤ N
  have hs : ∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ N → b ∈ s := fun b hb =>
    Finset.mem_filter.2 ⟨hs₀ b hb, hb⟩
  have hsN : ∀ b : s, 2 * b.1.1 + b.1.2 ≤ N := fun b => (Finset.mem_filter.1 b.2).2
  choose Cb hCbU hCb Wb hWb hsuppb using fun b : s => hC b.1
  choose Cb' hCbU' hCb' Wb' hWb' hsuppb' using fun b : s => hC' b.1
  choose D hD _ hDU V hV K hKc hK using fun b : s =>
    BVTheory.exists_scale_support (E := T.bundle) b.1 hU (isCompact_iUnion hCb)
      (Set.iUnion_subset hCbU)
  choose D' hD' _ hDU' V' hV' K' hKc' hK' using fun b : s =>
    BVTheory.exists_scale_support (E := T.bundle) b.1 hU' (isCompact_iUnion hCb')
      (Set.iUnion_subset hCbU')
  set V₀ := (⋂ b, V b) ∩ ⋂ b, V' b with hV₀def
  have hV₀ : IsDiagonalNhd V₀ := (IsDiagonalNhd.iInter hV).inter (IsDiagonalNhd.iInter hV')
  choose Wl hWl hloc using fun b : s₁ =>
    I.locality b.1.1 b.1.2 _ (isDiagonalNhd_setOf_linked hV₀)
  -- the points linked by a small kernel are not one in each support
  set Z : Set (Fin 2 → M) :=
    ((fun x => x 0) ⁻¹' (⋃ b, D b) ∩ (fun x => x 1) ⁻¹' (⋃ b, D' b)) ∪
      ((fun x => x 1) ⁻¹' (⋃ b, D b) ∩ (fun x => x 0) ⁻¹' (⋃ b, D' b))
  have hDc : IsClosed (⋃ b, D b) := (isCompact_iUnion hD).isClosed
  have hDc' : IsClosed (⋃ b, D' b) := (isCompact_iUnion hD').isClosed
  have hZ : IsDiagonalNhd Zᶜ := by
    refine ⟨(((hDc.preimage (continuous_apply 0)).inter
      (hDc'.preimage (continuous_apply 1))).union ((hDc.preimage (continuous_apply 1)).inter
      (hDc'.preimage (continuous_apply 0)))).isOpen_compl, fun x hx => ?_⟩
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 (hx.elim (fun h => h.1) fun h => h.1 : x ∈ ⋃ b, D b)
    obtain ⟨b', hb'⟩ := Set.mem_iUnion.1 (hx.elim (fun h => h.2) fun h => h.2 : x ∈ ⋃ b, D' b)
    exact Set.disjoint_left.1 hdisj (hDU b hb) (hDU' b' hb')
  set W := ((⋂ b, Wb b) ∩ ⋂ b, Wb' b) ∩ ((V₀ ∩ ⋂ b, Wl b) ∩ Zᶜ)
  have hW : IsDiagonalNhd W :=
    ((IsDiagonalNhd.iInter hWb).inter (IsDiagonalNhd.iInter hWb')).inter
      ((hV₀.inter (IsDiagonalNhd.iInter hWl)).inter hZ)
  set L := (⋃ b, D b) ∪ ((⋃ b, K b) ∪ ⋃ b, K' b)
  refine ⟨W, hW, L, (isCompact_iUnion hD).union ((isCompact_iUnion hKc).union
    (isCompact_iUnion hKc')), fun O hO O' hO' Ψ Ψ' hΨ hΨ' P hPd R hR => ?_⟩
  have hP := hPc Ψ Ψ' P hPd
  have hPW : IsSmallOver (tsupport P) L W :=
    isSmallOver_of_subset_union hPd.tsupport_subset (IsSmallOver.of_subset hΨ _) hΨ'
  -- the paths
  obtain ⟨γ, hγ0, -, hγ, hdγ⟩ := I.isRGFlow Ψ Ψ' P hPd
  have hmem : ∀ {X : I.Family} {V : Set M} {d : ℤ}, I.IsObservable V d X → ∀ j l,
      X Ψ j l ∈ observableTerms T.bundle l Set.univ d := fun h j l =>
    (h.isClassicalObservable Ψ j).coeff l
  obtain ⟨η, hη0, hη1, hη, hdη⟩ :=
    ((hB O hO).isObservableFlow Ψ Ψ' P hPd).exists_path hP hγ0 hγ hdγ (hmem (hB O hO))
  obtain ⟨η', hη0', hη1', hη', hdη'⟩ :=
    ((hB' O' hO').isObservableFlow Ψ Ψ' P hPd).exists_path hP hγ0 hγ hdγ (hmem (hB' O' hO'))
  -- their supports
  have hclu : ∀ c : ℕ × ℕ, 2 * c.1 + c.2 ≤ N + 1 → ∀ K,
      IsClusteredOver (distSupport (γ 0 c.1 c.2)) K V₀ := fun c hc K x hx _ _ => by
    rw [hγ0] at hx
    exact hloc ⟨c, hs₁ c hc⟩ Ψ (fun y hy => Set.mem_iInter.1 (hΨ hy).2.1.2 _) hx
  have hsmall : IsSmallOver (tsupport P) L V₀ := hPW.mono subset_rfl fun x hx => hx.2.1.1
  have hsupp : ∀ (b : s) (t : ℝ), distSupport (η t b.1.1 b.1.2) ⊆ Set.univ.pi fun _ => D b :=
    fun b => hK b P γ η hγ hdγ (fun t i k => (hη t i k).1) hdη
      (hsmall.mono ((Set.subset_iUnion K b).trans
        (Set.subset_union_left.trans Set.subset_union_right)) fun x hx => Set.mem_iInter.1 hx.1 b)
      (fun c hc => (hclu c (hc.trans (Nat.add_le_add_right (hsN b) 1)) _).mono subset_rfl
        fun x hx => Set.mem_iInter.1 hx.1 b)
      fun c hc => by
        rw [hη0]
        exact (hsuppb ⟨c, hs c (hc.trans (hsN b))⟩ O hO Ψ fun y hy =>
          Set.mem_iInter.1 (hΨ hy).1.1 _).trans
            (Set.pi_mono fun _ _ => Set.subset_iUnion Cb _)
  have hsupp' : ∀ (b : s) (t : ℝ), distSupport (η' t b.1.1 b.1.2) ⊆ Set.univ.pi fun _ => D' b :=
    fun b => hK' b P γ η' hγ hdγ (fun t i k => (hη' t i k).1) hdη'
      (hsmall.mono ((Set.subset_iUnion K' b).trans
        (Set.subset_union_right.trans Set.subset_union_right)) fun x hx => Set.mem_iInter.1 hx.2 b)
      (fun c hc => (hclu c (hc.trans (Nat.add_le_add_right (hsN b) 1)) _).mono subset_rfl
        fun x hx => Set.mem_iInter.1 hx.2 b)
      fun c hc => by
        rw [hη0']
        exact (hsuppb' ⟨c, hs c (hc.trans (hsN b))⟩ O' hO' Ψ fun y hy =>
          Set.mem_iInter.1 (hΨ hy).1.2 _).trans
            (Set.pi_mono fun _ _ => Set.subset_iUnion Cb' _)
  have hlink : ∀ x ∈ ⋃ b, D b, ∀ y ∈ ⋃ b, D' b, (x, y) ∉ kernelRelation P := fun x hx y hy hxy =>
    (hPW x y hxy (Or.inl hx)).elim (fun h => h.2.2 (Or.inl ⟨hx, hy⟩))
      fun h => h.2.2 (Or.inr ⟨hx, hy⟩)
  have hjets : ∀ {ζ : ℝ → Series T.bundle} {d : ℤ},
      (∀ t i m, ζ t i m ∈ observableTerms T.bundle m Set.univ d) →
        ∀ t j, ζ t j ∈ observableJets T.bundle d :=
    fun h t j => mem_observableJets.2 (h t j)
  have hprod : ∀ t j l, seriesObservableMul (η t) (η' t) j l ∈
      observableTerms T.bundle l Set.univ (p + q) := fun t j l =>
    (seriesObservableMul_mem (fun j => isClassicalObservable_of_mem (hjets hη t j))
      (fun j => isClassicalObservable_of_mem (hjets hη' t j)) j).coeff l
  -- the product of the paths solves the equation up to the rank of the index
  obtain ⟨γR, ηR, hγR0, hγR, hηR0, hηR1, hηR, hdγR, hdηR⟩ := hR
  have hγγ : ∀ t, γR t = γ t := interactionPath_unique hγR hγ hdγR hdγ (hγR0.trans hγ0.symm)
  rw [← hηR1, ← hη1, ← hη1']
  refine observablePath_unique_of_rank (η' := fun t => seriesObservableMul (η t) (η' t))
    (N := seriesRank a + 1) hγ (fun t i k => ⟨(hηR t i k).1, (hηR t i k).2.2⟩)
    (fun t i k => ⟨(hprod t i k).1, (hprod t i k).2.1⟩)
    (fun i m _ w hw t => by simpa only [hγγ] using hdηR i m w hw t)
    (fun i m hrank w hw t => ?_) (fun i m _ w hw => ?_) (Nat.lt_succ_self _) 1
  · have hwt : 2 * i + m ≤ N := by
      by_contra hlt
      have := seriesRank_lt_of_weight_lt (a := a) (b := (i, m)) (by simp only; omega)
      omega
    have hcross : ∀ r r', r + r' < i → observableCross P (η t r) (η' t r') m = 0 :=
      fun r r' hr => observableCross_apply_eq_zero hP (hjets hη t r) (hjets hη' t r')
        (fun l hl => (hsupp ⟨(r, l), hs (r, l) (by simp only; omega)⟩ t).trans
          (Set.pi_mono fun _ _ => Set.subset_iUnion D _))
        (fun l hl => (hsupp' ⟨(r', l), hs (r', l) (by simp only; omega)⟩ t).trans
          (Set.pi_mono fun _ _ => Set.subset_iUnion D' _)) hlink
    refine (hasDerivAt_seriesObservableMul hP hγ hdγ hη hdη hη' hdη' i m w t).congr_deriv ?_
    rw [← Pi.add_apply (seriesObservableMul (flowOperator P (γ t) (η t)) (η' t) i m),
      ← flowOperator_seriesObservableMul hP (hγ t) (hjets hη t) (hjets hη' t) hcross,
      flowOperator, onSmooth_apply _ hw.1, Pi.add_apply]
  · rw [hηR0 i m w hw, hη0, hη0', seriesObservableMul_apply _ _ _ _ hw.1]

/-- **Stability.**  Between parametrices inside a neighbourhood of the diagonal that depends on
the order and degree, the linearised flow takes the product of observables on disjoint open sets
to their product. -/
theorem QuantisationOf.exists_product_stable
    (hPc : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
      IsPropagatorDifference Φ Ψ P → IsContractionKernel P)
    (hU : IsOpen U) (hU' : IsOpen U') (hdisj : Disjoint U U')
    (hO : I.IsObservable U p O) (hO' : I.IsObservable U' q O') (a : ℕ × ℕ) :
    ∃ W, IsDiagonalNhd W ∧ ∀ Ψ Ψ' : Parametrix G, Ψ.IsWithin W → Ψ'.IsWithin W →
      ∀ P, IsPropagatorDifference Ψ Ψ' P → ∀ R,
        IsObservableFlow P (I.interaction Ψ) (seriesMul (O Ψ) (O' Ψ)) R →
          R a.1 a.2 = seriesObservableMul (O Ψ') (O' Ψ') a.1 a.2 := by
  obtain ⟨W, hW, L, -, h⟩ := I.exists_product_stable_of_common hPc hU hU' hdisj (B := {O})
    (B' := {O'})
    (fun _ h => h ▸ hO) (fun _ h => h ▸ hO')
    (fun b =>
      let ⟨C, hCU, hC, W, hW, h⟩ := hO.support b.1 b.2
      ⟨C, hCU, hC, W, hW, fun _ e => e ▸ h⟩)
    (fun b =>
      let ⟨C, hCU, hC, W, hW, h⟩ := hO'.support b.1 b.2
      ⟨C, hCU, hC, W, hW, fun _ e => e ▸ h⟩) a
  exact ⟨W, hW, fun Ψ Ψ' hΨ hΨ' => h O rfl O' rfl Ψ Ψ' hΨ (IsSmallOver.of_subset hΨ' L)⟩

/-- **A product at small scales is the product of series at scales uniform in the factors**; small
means over one compact set. -/
theorem QuantisationOf.exists_common_eq_mul
    (hPc : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
      IsPropagatorDifference Φ Ψ P → IsContractionKernel P)
    (hex : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
    (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    (hU : IsOpen U) (hU' : IsOpen U') (hdisj : Disjoint U U') {B B' : Set I.Family}
    (hB : ∀ O ∈ B, I.IsObservable U p O) (hB' : ∀ O ∈ B', I.IsObservable U' q O)
    (hC : ∀ b : ℕ × ℕ, ∃ C ⊆ U, IsCompact C ∧ ∃ W, IsDiagonalNhd W ∧
      ∀ O ∈ B, ∀ Φ : Parametrix G, Φ.IsWithin W →
        distSupport (O Φ b.1 b.2) ⊆ Set.univ.pi fun _ => C)
    (hC' : ∀ b : ℕ × ℕ, ∃ C ⊆ U', IsCompact C ∧ ∃ W, IsDiagonalNhd W ∧
      ∀ O ∈ B', ∀ Φ : Parametrix G, Φ.IsWithin W →
        distSupport (O Φ b.1 b.2) ⊆ Set.univ.pi fun _ => C) (a : ℕ × ℕ) :
    ∃ W, IsDiagonalNhd W ∧ ∃ L, IsCompact L ∧ ∀ O ∈ B, ∀ O' ∈ B', ∀ (V : Set M) (r : ℤ)
      (R : I.Family), I.IsObservable V r R → I.IsSmallScaleProduct O O' R →
        ∀ Ψ : Parametrix G, IsSmallOver (distSupport Ψ.1) L W →
          R Ψ a.1 a.2 = seriesObservableMul (O Ψ) (O' Ψ) a.1 a.2 := by
  obtain ⟨W, hW, L, hL, h⟩ := I.exists_product_stable_of_common hPc hU hU' hdisj hB hB' hC hC' a
  refine ⟨W, hW, L, hL, fun O hO O' hO' V r R hR hprod Ψ hΨ => ?_⟩
  obtain ⟨s, hs⟩ := exists_finset_weight_le (seriesRank a)
  obtain ⟨Z, hZ, hZe⟩ := hprod.exists_eq_mul (hB O hO) (hB' O' hO') hR s
  obtain ⟨Ψ₀, hΨ₀⟩ := hwithin _ (hW.inter hZ)
  obtain ⟨P, hPd⟩ := hex Ψ₀ Ψ
  have hP := hPc Ψ₀ Ψ P hPd
  obtain ⟨S, ⟨γ, η, hγ0, hγ, hη0, hη1, hη, hdγ, hdη⟩, -⟩ :=
    exists_isObservableFlow hP (I.isRGFlow Ψ₀ Ψ P hPd) fun j l =>
      (seriesObservableMul_mem ((hB O hO).isClassicalObservable Ψ₀)
        ((hB' O' hO').isClassicalObservable Ψ₀) j).coeff l
  have hS := h O hO O' hO' Ψ₀ Ψ (fun x hx => (hΨ₀ hx).1) hΨ P hPd S
    ⟨γ, η, hγ0, hγ, fun j l w hw => (hη0 j l w hw).trans (seriesObservableMul_apply _ _ _ _ hw.1),
      hη1, hη, hdγ, hdη⟩
  obtain ⟨γR, ηR, hγR0, hγR, hηR0, hηR1, hηR, hdγR, hdηR⟩ := hR.isObservableFlow Ψ₀ Ψ P hPd
  have hγγ : ∀ t, γR t = γ t := interactionPath_unique hγR hγ hdγR hdγ (hγR0.trans hγ0.symm)
  rw [← hS, ← hη1, ← hηR1]
  refine observablePath_unique (N := seriesRank a + 1) hγ
    (fun t i k => ⟨(hηR t i k).1, (hηR t i k).2.2⟩) (fun t i k => ⟨(hη t i k).1, (hη t i k).2.2⟩)
    (fun i m w hw t => by simpa only [hγγ] using hdηR i m w hw t) hdη (fun i m him w hw => ?_)
    (Nat.lt_succ_self _) 1
  rw [hηR0 i m w hw, hη0 i m w hw]
  exact congrFun (hZe Ψ₀ (fun x hx => (hΨ₀ hx).2) (i, m)
    (hs (i, m) ((weight_le_seriesRank (i, m)).trans (Nat.lt_succ_iff.1 him)))) w

end BVTheory

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {I : Quantisation G}
  {U U' : Set M} {p q : ℤ} {O O' : I.Family}

/-- **A product at small scales is the product of series at scales uniform in the factors**; small
means over one compact set. -/
theorem exists_common_eq_mul
    (hPc : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
      IsPropagatorDifference Φ Ψ P → IsContractionKernel P)
    (hex : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
    (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    (hU : IsOpen U) (hU' : IsOpen U') (hdisj : Disjoint U U') {B B' : Set I.Family}
    (hB : ∀ O ∈ B, I.IsObservable U p O) (hB' : ∀ O ∈ B', I.IsObservable U' q O)
    (hC : ∀ b : ℕ × ℕ, ∃ C ⊆ U, IsCompact C ∧ ∃ W, IsDiagonalNhd W ∧
      ∀ O ∈ B, ∀ Φ : Parametrix G, Φ.IsWithin W →
        distSupport (O Φ b.1 b.2) ⊆ Set.univ.pi fun _ => C)
    (hC' : ∀ b : ℕ × ℕ, ∃ C ⊆ U', IsCompact C ∧ ∃ W, IsDiagonalNhd W ∧
      ∀ O ∈ B', ∀ Φ : Parametrix G, Φ.IsWithin W →
        distSupport (O Φ b.1 b.2) ⊆ Set.univ.pi fun _ => C) (a : ℕ × ℕ) :
    ∃ W, IsDiagonalNhd W ∧ ∃ L, IsCompact L ∧ ∀ O ∈ B, ∀ O' ∈ B', ∀ (V : Set M) (r : ℤ)
      (R : I.Family), I.IsObservable V r R → I.IsSmallScaleProduct O O' R →
        ∀ Ψ : Parametrix G, IsSmallOver (distSupport Ψ.1) L W →
          R Ψ a.1 a.2 = seriesObservableMul (O Ψ) (O' Ψ) a.1 a.2 := by
  rw [I.isObservable_eq] at *
  exact QuantisationOf.exists_common_eq_mul hPc hex hwithin hU hU' hdisj hB hB' hC hC' a

end BVTheory.Quantisation
