/-
Quantum observables with a prescribed first coefficient.
-/
import Canon.FieldTheory.BV.QuantumObservables
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Compare
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Compose
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Exists
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.ContractionKernel
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Difference
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Observables

/-!
# Lifting coefficients to observables

Fix for each weight a parametrix so near the diagonal that the flow from it to nearer ones
enlarges the supports of the coefficients of that weight only a little.  The observable whose
coefficients at these parametrices are a given one and zero otherwise is supported in the open,
and it has no coefficients below the given one.

## Main results

* `BVTheory.QuantisationOf.exists_flow_prescribed`: coefficients prescribed one parametrix each.
* `BVTheory.QuantisationOf.exists_scales_support`: the parametrices of the weights.
* `BVTheory.QuantisationOf.exists_scales_leading`: lifts with the scales of a compact set.
* `BVTheory.QuantisationOf.exists_observable_leading`: the lift.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

universe u

namespace BVTheory.QuantisationOf

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] {T : ClassicalTheory n M}
  {G : GaugeFixing T} {S₀ : Jet T.bundle} (I : QuantisationOf G S₀) {p : ℤ}
  (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P ∧
    tsupport P ⊆ distSupport Φ.1 ∪ distSupport Ψ.1)
  (hker : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
    IsPropagatorDifference Φ Ψ P → IsContractionKernel P)
include hP hker

/-- **Flows with coefficients prescribed at one parametrix each**: from one parametrix there is a
series whose flow has at each index the given value at the parametrix of that index. -/
theorem exists_flow_prescribed (Φ₀ : Parametrix G) (Ψ : ℕ × ℕ → Parametrix G)
    (tgt : (a : ℕ × ℕ) → Functional T.bundle a.2)
    (htgt : ∀ a, tgt a ∈ observableTerms T.bundle a.2 univ p) :
    ∃ (X : Series T.bundle) (O : QuantumSeries G),
      (∀ i m, X i m ∈ observableTerms T.bundle m univ p) ∧
      (∀ a Φ, O a Φ ∈ observableTerms T.bundle a.2 univ p) ∧
      (∀ Φ, ∃ P, IsPropagatorDifference Φ₀ Φ P ∧
        IsObservableFlow P (I.interaction Φ₀) X (O.family Φ)) ∧
      ∀ a, O a (Ψ a) = tgt a := by
  classical
  choose D hD _ using fun Φ => hP Φ₀ Φ
  have hflow : ∀ X : {X : Series T.bundle // ∀ i m, X i m ∈ observableTerms T.bundle m univ p},
      ∀ Φ, ∃ R, IsObservableFlow (D Φ) (I.interaction Φ₀) X.1 R ∧
        ∀ i m, R i m ∈ observableTerms T.bundle m univ p := fun X Φ =>
    exists_isObservableFlow (hker _ _ _ (hD Φ)) (I.isRGFlow _ _ _ (hD Φ)) X.2
  choose Fl hFl hFlmem using hflow
  let Inv : ℕ → {X : Series T.bundle // ∀ i m, X i m ∈ observableTerms T.bundle m univ p} → Prop :=
    fun N X => ∀ i m, seriesRank (i, m) < N → Fl X (Ψ (i, m)) i m = tgt (i, m)
  have hstep : ∀ N X, Inv N X → ∃ X', Inv (N + 1) X' ∧
      ∀ i m, seriesRank (i, m) < N → X'.1 i m = X.1 i m := by
    intro N X hX
    by_cases hN : ∃ i m, seriesRank (i, m) = N
    swap
    · exact ⟨X, fun i m h => hX i m (lt_of_le_of_ne (Nat.lt_succ_iff.1 h)
        fun h' => hN ⟨i, m, h'⟩), fun _ _ _ => rfl⟩
    obtain ⟨i, m, rfl⟩ := hN
    let δ : Functional T.bundle m := tgt (i, m) - Fl X (Ψ (i, m)) i m
    let X'₀ : Series T.bundle :=
      Function.update X.1 i (Function.update (X.1 i) m (X.1 i m + δ))
    have hsame : X'₀ i m = X.1 i m + δ := by simp [X'₀]
    have hne : ∀ j l, (j, l) ≠ (i, m) → X'₀ j l = X.1 j l := fun j l h => by
      rcases eq_or_ne j i with rfl | hj
      · simp [X'₀, show l ≠ m from fun hl => h (by rw [hl])]
      · simp [X'₀, hj]
    have hmem : ∀ j l, X'₀ j l ∈ observableTerms T.bundle l univ p := fun j l => by
      by_cases h : (j, l) = (i, m)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
        rw [hsame]
        exact add_mem (X.2 j l) (sub_mem (htgt (j, l)) (hFlmem X _ j l))
      · rw [hne j l h]
        exact X.2 j l
    have hlow : ∀ j l, seriesRank (j, l) < seriesRank (i, m) → ∀ w : Kernel T.bundle l,
        IsTestKernel w → X'₀ j l w = X.1 j l w := fun j l h w _ =>
      congrFun (hne j l fun he => by rw [he] at h; omega) w
    refine ⟨⟨X'₀, hmem⟩, fun j l h => ?_, fun j l h => hne j l fun he => by rw [he] at h; omega⟩
    rcases (Nat.lt_succ_iff.1 h).lt_or_eq with h' | h'
    · rw [(hFl ⟨X'₀, hmem⟩ _).coeff_eq (hFl X _) hlow h']
      exact hX j l h'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ seriesRank_injective h'
      obtain ⟨h1, h2, -⟩ := hFlmem ⟨X'₀, hmem⟩ (Ψ (j, l)) j l
      obtain ⟨h3, h4, -⟩ := htgt (j, l)
      refine h1.ext_testKernel h3 h2.isCompact_distSupport h4.isCompact_distSupport fun w hw => ?_
      have e := (hFl ⟨X'₀, hmem⟩ (Ψ (j, l))).coeff_sub_eq (hFl X (Ψ (j, l))) hlow hw
      simp only [hsame, δ, Pi.add_apply, Pi.sub_apply] at e
      linarith
  choose next hnext hkeep using hstep
  let seq : (N : ℕ) → {X // Inv N X} := fun N =>
    Nat.rec ⟨⟨0, fun i m => zero_mem _⟩, fun i m h => absurd h (Nat.not_lt_zero _)⟩
      (fun N X => ⟨next N X.1 X.2, hnext N X.1 X.2⟩) N
  have hseq : ∀ i m N, seriesRank (i, m) < N →
      (seq (seriesRank (i, m) + 1)).1.1 i m = (seq N).1.1 i m := fun i m N h => by
    induction N with
    | zero => omega
    | succ N ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact (ih h).trans (hkeep N (seq N).1 (seq N).2 i m h).symm
      · rfl
  let X : {X : Series T.bundle // ∀ i m, X i m ∈ observableTerms T.bundle m univ p} :=
    ⟨fun i m => (seq (seriesRank (i, m) + 1)).1.1 i m, fun i m => (seq _).1.2 i m⟩
  refine ⟨X.1, fun a Φ => Fl X Φ a.1 a.2, X.2, fun a Φ => hFlmem X Φ a.1 a.2,
    fun Φ => ⟨D Φ, hD Φ, hFl X Φ⟩, fun a => ?_⟩
  exact ((hFl X _).coeff_eq (hFl (seq (seriesRank a + 1)).1 _)
      (fun i m h w _ => congrFun (hseq i m _ h) w) (Nat.lt_succ_self _)).trans
      ((seq (seriesRank a + 1)).2 a.1 a.2 (Nat.lt_succ_self _))

variable [LocallyCompactSpace M] [SecondCountableTopology M]
  (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
include hwithin

omit hker [IsManifold (𝓡 n) ∞ M] in
/-- **Parametrices for the weights**: for each weight a parametrix and a neighbourhood of the
diagonal such that an observable with its coefficients of that weight supported in a given compact
set at the parametrix has them supported in a compact subset of the open at all nearer ones. -/
theorem exists_scales_support {U C₀ : Set M} (hU : IsOpen U) (hC₀ : IsCompact C₀)
    (hC₀U : C₀ ⊆ U) :
    ∃ (Ψ : ℕ → Parametrix G) (C : ℕ → Set M) (W : ℕ → Set (Fin 2 → M)),
      (∀ w, IsCompact (C w) ∧ C w ⊆ U ∧ IsDiagonalNhd (W w)) ∧
      ∀ O : QuantumSeries G, (∀ a Φ, IsDistribution (O a Φ)) →
        (∀ Φ Φ' P, IsPropagatorDifference Φ Φ' P →
          IsObservableFlow P (I.interaction Φ) (O.family Φ) (O.family Φ')) →
        (∀ a, distSupport (O a (Ψ (2 * a.1 + a.2))) ⊆ univ.pi fun _ => C₀) →
        ∀ a Φ, Φ.IsWithin (W (2 * a.1 + a.2)) →
          distSupport (O a Φ) ⊆ univ.pi fun _ => C (2 * a.1 + a.2) := by
  classical
  -- one step: all indices of one weight
  have hone : ∀ (w : ℕ) (C : Set M), IsCompact C ∧ C ⊆ U →
      ∃ (C' : Set M) (V : Set (Fin 2 → M)) (K : Set M),
        (IsCompact C' ∧ C' ⊆ U) ∧ C ⊆ C' ∧ IsDiagonalNhd V ∧
        ∀ a : ℕ × ℕ, 2 * a.1 + a.2 = w →
        ∀ (P : Kernel T.bundle 2) (γ η : ℝ → Series T.bundle), (∀ t, IsInteraction (γ t)) →
          (∀ i m, 0 < m → ∀ v : Kernel T.bundle m, IsTestKernel v → ∀ t : ℝ,
            HasDerivAt (fun t => γ t i m v) (hbarShift (fun _ => contract P) (γ t) i m v +
              (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m v) t) →
          (∀ t i k, IsDistribution (η t i k)) →
          (∀ i m, ∀ v : Kernel T.bundle m, IsTestKernel v → ∀ t : ℝ,
            HasDerivAt (fun t => η t i m v)
              (hbarShift (fun _ => contract P) (η t) i m v + seriesCross P (γ t) (η t) i m v) t) →
          IsSmallOver (tsupport P) K V →
          (∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ w + 1 → IsClusteredOver (distSupport (γ 0 b.1 b.2)) K V) →
          (∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ w → distSupport (η 0 b.1 b.2) ⊆ univ.pi fun _ => C) →
          ∀ t, distSupport (η t a.1 a.2) ⊆ univ.pi fun _ => C' := by
    intro w C hC
    obtain ⟨s, hs⟩ := exists_finset_weight_le w
    choose C' hC' _ hC'U V hV K _ h using
      fun b : s => exists_scale_support (E := T.bundle) b.1 hU hC.1 hC.2
    refine ⟨C ∪ ⋃ b, C' b, ⋂ b, V b, ⋃ b, K b,
      ⟨hC.1.union (isCompact_iUnion hC'), union_subset hC.2 (iUnion_subset hC'U)⟩,
      subset_union_left, IsDiagonalNhd.iInter hV, fun a ha P γ η hγ hdγ hη hdη hP' hγ0 hη0 t => ?_⟩
    subst ha
    have hsub : K ⟨a, hs a le_rfl⟩ ⊆ ⋃ b, K b := subset_iUnion K _
    exact (h ⟨a, hs a le_rfl⟩ P γ η hγ hdγ hη hdη (hP'.mono hsub fun x hx => mem_iInter.1 hx _)
      (fun b hb => (hγ0 b hb).mono hsub fun x hx => mem_iInter.1 hx _) hη0 t).trans
      (pi_mono fun _ _ => (subset_iUnion C' _).trans subset_union_right)
  choose C' V K hC' hCC' hV hmain using hone
  let Cs : ℕ → {C : Set M // IsCompact C ∧ C ⊆ U} := fun w =>
    Nat.rec ⟨C₀, hC₀, hC₀U⟩ (fun w C => ⟨C' w C.1 C.2, hC' w C.1 C.2⟩) w
  have hmono : ∀ v w, v ≤ w → (Cs v).1 ⊆ (Cs w).1 := fun v w h => by
    induction w, h using Nat.le_induction with
    | base => exact Subset.rfl
    | succ w _ ih => exact ih.trans (hCC' w (Cs w).1 (Cs w).2)
  let W : ℕ → Set (Fin 2 → M) := fun w => V w (Cs w).1 (Cs w).2
  choose Ψ hΨW _ hclu using fun w => I.exists_isWithin_clustered hwithin (w + 1)
    (hV w (Cs w).1 (Cs w).2) (IsDiagonalNhd.iInter fun v : Fin (w + 1) => hV v (Cs v).1 (Cs v).2)
  refine ⟨Ψ, fun w => (Cs (w + 1)).1, W,
    fun w => ⟨(Cs (w + 1)).2.1, (Cs (w + 1)).2.2, hV w (Cs w).1 (Cs w).2⟩,
    fun O hd hflow hC₀' a => ?_⟩
  suffices ∀ w (a : ℕ × ℕ), 2 * a.1 + a.2 = w → ∀ Φ : Parametrix G, Φ.IsWithin (W w) →
      distSupport (O a Φ) ⊆ univ.pi fun _ => (Cs (w + 1)).1 from this _ a rfl
  clear a
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro a ha Φ hΦ
  obtain ⟨P, hPd, hPs⟩ := hP (Ψ w) Φ
  obtain ⟨γ, η, hγ0, hγ, hη0, hη1, hηd, hdγ, hdη⟩ := hflow _ _ P hPd
  have hΨV : (Ψ w).IsWithin (W w) :=
    (hΨW w).trans (iInter_subset (fun v : Fin (w + 1) => V v (Cs v).1 (Cs v).2) (Fin.last w))
  have := hmain w (Cs w).1 (Cs w).2 a ha P γ η hγ hdγ (fun t i k => (hηd t i k).1) hdη
    (isSmallOver_of_subset_union hPs (IsSmallOver.of_subset hΨV _) (IsSmallOver.of_subset hΦ _))
    (fun b hb => by rw [hγ0]; exact hclu w b hb _)
    (fun b hb => by
      rw [distSupport_congr (hη0 b.1 b.2)]
      rcases hb.lt_or_eq with hb | hb
      · exact (ih _ hb b rfl (Ψ w) ((hΨW w).trans (iInter_subset
          (fun v : Fin (w + 1) => V v (Cs v).1 (Cs v).2) ⟨_, hb.trans (Nat.lt_succ_self w)⟩))).trans
          (pi_mono fun _ _ => hmono _ _ hb)
      · exact hb ▸ (hC₀' b).trans (pi_mono fun _ _ => hmono 0 (2 * b.1 + b.2) (Nat.zero_le _))) 1
  rwa [hη1] at this

end BVTheory.QuantisationOf

namespace BVTheory.QuantisationOf

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)
  {p : ℤ} (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
include hwithin

/-- **Lifts with the scales of a compact set**: for one parametrix, compact set and neighbourhood
of the diagonal in each weight, every coefficient supported in `C₀` is the first coefficient, the
same at all scales, of an observable whose other coefficients are zero at the parametrix of their
weight and whose supports at small scales are in these compact sets. -/
theorem exists_scales_leading (a : ℕ × ℕ) {U C₀ : Set M} (hU : IsOpen U) (hC₀ : IsCompact C₀)
    (hC₀U : C₀ ⊆ U) :
    ∃ (Ψ : ℕ → Parametrix G) (C : ℕ → Set M) (W : ℕ → Set (Fin 2 → M)),
      (∀ w, IsCompact (C w) ∧ C w ⊆ U ∧ IsDiagonalNhd (W w)) ∧
      ∀ g ∈ observableTerms T.bundle a.2 univ p, distSupport g ⊆ (univ.pi fun _ => C₀) →
        ∃ O : QuantumSeries G, I.IsObservable U p O.family ∧
          (∀ b, seriesRank b < seriesRank a → O b = 0) ∧
          (∀ Φ, O a Φ = g) ∧ (∀ b, b ≠ a → O b (Ψ (2 * b.1 + b.2)) = 0) ∧
          ∀ (b : ℕ × ℕ) (Φ : Parametrix G), Φ.IsWithin (W (2 * b.1 + b.2)) →
            distSupport (O b Φ) ⊆ univ.pi fun _ => C (2 * b.1 + b.2) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P ∧
      tsupport P ⊆ distSupport Φ.1 ∪ distSupport Ψ.1 := fun Φ Ψ =>
    (exists_isPropagatorDifference Φ Ψ).imp fun _ h => ⟨h, h.tsupport_subset⟩
  have hker : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
      IsPropagatorDifference Φ Ψ P → IsContractionKernel P := fun _ _ _ h => h.isContractionKernel
  obtain ⟨Ψ, C, W, hCW, hsupp⟩ := I.exists_scales_support hP hwithin hU hC₀ hC₀U
  refine ⟨Ψ, C, W, hCW, fun g hg hgC => ?_⟩
  let tgt : (b : ℕ × ℕ) → Functional T.bundle b.2 := fun b => if h : b = a then h ▸ g else 0
  have htgt : ∀ b, tgt b ∈ observableTerms T.bundle b.2 univ p := fun b => by
    by_cases h : b = a
    · subst h
      simpa [tgt] using hg
    · simp [tgt, h]
  obtain ⟨Φ₀, -⟩ := hwithin univ ⟨isOpen_univ, fun _ => trivial⟩
  obtain ⟨X, O, hX, hO, hXO, hOt⟩ :=
    I.exists_flow_prescribed hP hker Φ₀ (fun b => Ψ (2 * b.1 + b.2)) tgt htgt
  -- the flow between any two parametrices
  have hflow : ∀ Φ Φ' P, IsPropagatorDifference Φ Φ' P →
      IsObservableFlow P (I.interaction Φ) (O.family Φ) (O.family Φ') := fun Φ Φ' Q hQd => by
    obtain ⟨P, hPd, hPflow⟩ := hXO Φ
    obtain ⟨R, hRd, hRflow⟩ := hXO Φ'
    obtain ⟨S, hS, -⟩ := exists_isObservableFlow (hker _ _ _ hQd) (I.isRGFlow _ _ _ hQd)
      (O := O.family Φ) fun i m => hO (i, m) Φ
    rw [hRflow.unique (I.isObservableFlow_comp hPd hQd hRd (hker _ _ _ hPd) (hker _ _ _ hQd) hX
      hPflow hS)]
    exact hS
  have hC₀' : ∀ b, distSupport (O b (Ψ (2 * b.1 + b.2))) ⊆ univ.pi fun _ => C₀ := fun b => by
    rw [hOt b]
    by_cases h : b = a
    · subst h
      simpa [tgt] using hgC
    · simp [tgt, h, distSupport_zero]
  have hC : ∀ (b : ℕ × ℕ) (Φ : Parametrix G), Φ.IsWithin (W (2 * b.1 + b.2)) →
      distSupport (O b Φ) ⊆ univ.pi fun _ => C (2 * b.1 + b.2) :=
    hsupp O (fun b Φ => (hO b Φ).1) hflow hC₀'
  have hobs : I.IsObservable U p O.family :=
    ⟨hU, fun Φ i k => (hO (i, k) Φ).1, fun Φ i k => (hO (i, k) Φ).2.2.1,
      fun Φ i k => (hO (i, k) Φ).2.2.2, fun Φ i k => (hO (i, k) Φ).2.1, hflow,
      fun i k => ⟨C (2 * i + k), (hCW _).2.1, (hCW _).1, W (2 * i + k), (hCW _).2.2, hC (i, k)⟩⟩
  have hzero : ∀ b, seriesRank b < seriesRank a → O b = 0 := by
    suffices ∀ r, ∀ b, seriesRank b = r → seriesRank b < seriesRank a → O b = 0 from
      fun b => this _ b rfl
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro b hb hba
    funext Φ
    obtain ⟨P, hPd, -⟩ := hP (Ψ (2 * b.1 + b.2)) Φ
    refine (hflow _ _ P hPd).coeff_eq_zero (N := seriesRank b + 1) (fun j l hjl w _ => ?_)
      (Nat.lt_succ_self _)
    show O (j, l) (Ψ (2 * b.1 + b.2)) w = 0
    rcases (Nat.lt_succ_iff.1 hjl).lt_or_eq with h | h
    · rw [ih _ (hb ▸ h) (j, l) rfl (h.trans hba)]
      rfl
    · obtain rfl : (j, l) = b := seriesRank_injective h
      rw [hOt, show tgt (j, l) = 0 from dif_neg fun he => by rw [he] at hba; omega]
      rfl
  refine ⟨O, hobs, hzero, fun Φ => ?_, fun b hb => (hOt b).trans (dif_neg hb), hC⟩
  obtain ⟨P, hPd, -⟩ := hP (Ψ (2 * a.1 + a.2)) Φ
  have e := fun (w : Kernel T.bundle a.2) (hw : IsTestKernel w) =>
    (hflow _ _ P hPd).coeff_sub_eq (i := a.1) (m := a.2) (hflow _ _ P hPd).zero
      (fun j l h v _ => congrFun (congrFun (hzero (j, l) h) _) v) hw
  refine (hO a Φ).1.ext_testKernel hg.1 (hO a Φ).2.1.isCompact_distSupport
    hg.2.1.isCompact_distSupport fun w hw => ?_
  have e' : O a Φ w - 0 = O a (Ψ (2 * a.1 + a.2)) w - 0 := e w hw
  rw [hOt a, show tgt a = g from dif_pos rfl, sub_zero, sub_zero] at e'
  exact e'

/-- **Lifts**: every coefficient of observables on an open is the first coefficient, the same at
all scales, of an observable on it. -/
theorem exists_observable_leading (a : ℕ × ℕ) {U : Set M} (hU : IsOpen U)
    {g : Functional T.bundle a.2} (hg : g ∈ observableTerms T.bundle a.2 U p) :
    ∃ O : QuantumSeries G, I.IsObservable U p O.family ∧
      (∀ b, seriesRank b < seriesRank a → O b = 0) ∧ ∀ Φ, O a Φ = g := by
  obtain ⟨C₀, hC₀U, hC₀, hgC⟩ := hg.2.1
  obtain ⟨Ψ, C, W, -, h⟩ := I.exists_scales_leading hwithin a hU hC₀ hC₀U
  obtain ⟨O, hO, h₀, ha, -, -⟩ := h g (observableTerms_mono (subset_univ U) hg) hgC
  exact ⟨O, hO, h₀, ha⟩

end BVTheory.QuantisationOf
