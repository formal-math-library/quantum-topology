/-
Classical observables lift to quantum observables linearly.
-/
import Canon.Lemmas.FieldTheory.BV.Convenient.Complete
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.DescentLifts
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Bounded
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.FlowBound
import Canon.Lemmas.FieldTheory.BV.Quantum.Lift

/-!
# Linear lifts of classical observables

The classical observables whose supports lie in given compact sets, one for each degree, are the
classical limits of quantum observables that depend on them linearly.  For the coefficients of a
quantum observable can be prescribed at one scale each, and then they are determined; the flow
carries bounds from there to every other scale.

## Main results

* `BVTheory.QuantisationOf.eq_of_coeff_eq`: observables are determined by their coefficients at one
  scale each.
* `BVTheory.QuantisationOf.exists_leading_linear`: linear lifts of coefficients.
* `BVTheory.QuantisationOf.exists_linear_lift`: linear lifts of classical observables.
-/

open scoped Manifold ContDiff
open MeasureTheory Set
open TopologicalSpace (Opens)

noncomputable section

universe u

namespace BVTheory.QuantisationOf

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)
  {p : ℤ}

/-- **Observables are determined by their coefficients at one scale each.** -/
theorem eq_of_coeff_eq {U : Set M} {O O' : QuantumSeries G} (hO : I.IsObservable U p O.family)
    (hO' : I.IsObservable U p O'.family) (Ψ : ℕ × ℕ → Parametrix G)
    (h : ∀ a, O a (Ψ a) = O' a (Ψ a)) : O = O' := by
  suffices ∀ r a, seriesRank a = r → O a = O' a from funext fun a => this _ a rfl
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro a ha
  funext Φ
  obtain ⟨P, hP⟩ := exists_isPropagatorDifference (Ψ a) Φ
  refine (hO.isObservableFlow _ _ P hP).coeff_eq (hO'.isObservableFlow _ _ P hP)
    (N := seriesRank a + 1) (fun i m him w _ => ?_) (Nat.lt_succ_self _)
  rcases (Nat.lt_succ_iff.1 him).lt_or_eq with h' | h'
  · exact congrFun (congrFun (ih _ (ha ▸ h') (i, m) rfl) (Ψ a)) w
  · obtain rfl := seriesRank_injective h'
    exact congrFun (h (i, m)) w

variable (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
include hwithin

/-- **Linear lifts of coefficients**: coefficients supported in one compact set lift by one linear
map, which takes sets bounded on each test kernel to bounded sets of observables. -/
theorem exists_leading_linear (a : ℕ × ℕ) {U C₀ : Set M} (hU : IsOpen U) (hC₀ : IsCompact C₀)
    (hC₀U : C₀ ⊆ U) :
    ∃ L : Functional T.bundle a.2 →ₗ[ℝ] QuantumSeries G,
      (∀ g ∈ observableTerms T.bundle a.2 C₀ p, I.IsObservable U p (L g).family ∧
        (∀ b, seriesRank b < seriesRank a → L g b = 0) ∧ ∀ Φ, L g a Φ = g) ∧
      HasSupportsOverCompacts U (L '' observableTerms T.bundle a.2 C₀ p) ∧
      ∀ S ⊆ (observableTerms T.bundle a.2 C₀ p : Set (Functional T.bundle a.2)),
        (∀ w : Kernel T.bundle a.2, IsTestKernel w → ∃ c : ℝ, ∀ g ∈ S, |g w| ≤ c) →
        IsScalarlyBounded (ObservableProbe.eval (G := G) (U := U)) (L '' S) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hex : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P :=
    exists_isPropagatorDifference
  have hconv := I.isConvenientOn_eval (p := p) hex hwithin hU
  obtain ⟨Ψ, C, W, hCW, h⟩ := I.exists_scales_leading (p := p) hwithin a hU hC₀ hC₀U
  choose O hO hlow ha hzero hsupp using fun g : observableTerms T.bundle a.2 C₀ p =>
    h g.1 (observableTerms_mono (subset_univ _) g.2) g.2.2.1.distSupport_subset
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (
    { toFun := O
      map_add' := fun g g' => I.eq_of_coeff_eq (hO _) (hconv.add_mem _ (hO g) _ (hO g'))
        (fun b => Ψ (2 * b.1 + b.2)) fun b => by
          show _ = O g b _ + O g' b _
          by_cases hb : b = a
          · subst hb
            rw [ha, ha, ha]
            rfl
          · rw [hzero _ b hb, hzero _ b hb, hzero _ b hb, add_zero]
      map_smul' := fun c g => I.eq_of_coeff_eq (hO _) (hconv.smul_mem c _ (hO g))
        (fun b => Ψ (2 * b.1 + b.2)) fun b => by
          show _ = c • O g b _
          by_cases hb : b = a
          · subst hb
            rw [ha, ha]
            rfl
          · rw [hzero _ b hb, hzero _ b hb, smul_zero] } :
      observableTerms T.bundle a.2 C₀ p →ₗ[ℝ] QuantumSeries G)
  have hLO (g) (hg : g ∈ observableTerms T.bundle a.2 C₀ p) : L g = O ⟨g, hg⟩ :=
    LinearMap.congr_fun hL ⟨g, hg⟩
  have hB : L '' observableTerms T.bundle a.2 C₀ p ⊆ {O | I.IsObservable U p O.family} := by
    rintro _ ⟨g, hg, rfl⟩
    rw [hLO g hg]
    exact hO _
  have hs : HasSupportsOverCompacts U (L '' observableTerms T.bundle a.2 C₀ p) :=
    I.hasSupportsOverCompacts_of_common (exists_difference_supported hex) hwithin hU hB fun b =>
      ⟨C (2 * b.1 + b.2), (hCW _).2.1, (hCW _).1, W (2 * b.1 + b.2), (hCW _).2.2, by
        rintro _ ⟨g, hg, rfl⟩ Φ hΦ
        rw [hLO g hg]
        exact hsupp _ b Φ hΦ⟩
  refine ⟨L, fun g hg => ?_, hs, fun S hS hbd => ?_⟩
  · rw [hLO g hg]
    exact ⟨hO _, hlow _, ha _⟩
  have hSB := (image_mono hS).trans hB
  have hsS : HasSupportsOverCompacts U (L '' S) := fun b => by
    obtain ⟨C, hCU, hC, W, K, hW, hK, h⟩ := hs b
    exact ⟨C, hCU, hC, W, K, hW, hK, fun O hO => h O (image_mono hS hO)⟩
  refine (I.isScalarlyBounded_iff_observables hex hwithin hU hSB).2 ⟨hsS, ?_⟩
  suffices ∀ v, ∀ b : ℕ × ℕ, 2 * b.1 + b.2 = v → ∀ (Φ : Parametrix G) (w : Kernel T.bundle b.2),
      IsTestKernel w → ∃ c : ℝ, ∀ O ∈ L '' S, |O b Φ w| ≤ c from fun b => this _ b rfl
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro b hb Φ w hw
  obtain ⟨P, hP⟩ := hex (Ψ v) Φ
  refine I.exists_bound_of_scale hP hP.isContractionKernel hSB b
    (fun b' _ => I.exists_common_compact (exists_difference_supported hex) hwithin hSB hsS b' _)
    (fun b' hb' u hu => ?_) hw
  rcases (hb'.trans_eq hb).lt_or_eq with hlt | heq
  · exact ih _ hlt b' rfl (Ψ v) u hu
  -- at the scale of the weight the coefficients of the weight are prescribed
  by_cases hba : b' = a
  · subst hba
    obtain ⟨c, hc⟩ := hbd u hu
    refine ⟨c, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    rw [hLO g (hS hg), ha]
    exact hc g hg
  · refine ⟨0, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    rw [hLO g (hS hg), ← heq, hzero _ b' hba, Pi.zero_apply, abs_zero]

/-- The classical limit is linear: it extends from the observables of one degree on an open set to a
linear map. -/
theorem exists_linear_limit (U : Opens M) (p : ℤ) : ∃ lim : QuantumSeries G →ₗ[ℝ] Jet T.bundle,
    ∀ O, I.IsObservable U p O.family → lim O = I.limitOf O := by
  have hconv := I.isConvenientOn_eval (p := p) exists_isPropagatorDifference hwithin U.isOpen
  have hlim : ∀ (U : Opens M) p (O : QuantumSeries G), I.IsObservable U p O.family →
      ∃ o, IsClassicalObservable (U : Set M) p o ∧ I.IsClassicalLimit O.family o :=
    fun U p O hO => I.exists_isClassicalLimit hwithin U.isOpen hO
  let S : Submodule ℝ (QuantumSeries G) :=
    { carrier := {O | I.IsObservable U p O.family}
      add_mem' := fun hO hO' => hconv.add_mem _ hO _ hO'
      zero_mem' := hconv.zero_mem
      smul_mem' := fun c _ hO => hconv.smul_mem c _ hO }
  obtain ⟨lim, h⟩ := LinearMap.exists_extend (
    { toFun := fun O => I.limitOf O.1
      map_add' := fun O O' => I.limitOf_add hlim O.2 O'.2
      map_smul' := fun c O => I.limitOf_eq ((classicalSubmodule T.bundle (U : Set M) p).smul_mem c
        (I.limitOf_spec hlim O.2).1) fun Φ hΦ hΦp k w hw =>
          ((I.limitOf_spec hlim O.2).2 Φ hΦ hΦp k w hw).const_mul c } : S →ₗ[ℝ] Jet T.bundle)
  exact ⟨lim, fun O hO => LinearMap.congr_fun h ⟨O, hO⟩⟩

/-- **Linear lifts**: the classical observables with supports in given compact sets, one for each
degree, are the classical limits of quantum observables that depend on them linearly.  The lift
takes bounded sets to bounded sets, and its coefficients vanish when those of the observable do in
the degrees up to their weight. -/
theorem exists_linear_lift (U : Opens M) (p : ℤ) {C : ℕ → Set M} (hC : ∀ k, IsCompact (C k))
    (hCU : ∀ k, C k ⊆ U) :
    ∃ L : Jet T.bundle →ₗ[ℝ] QuantumSeries G,
      (∀ o, IsClassicalObservable (U : Set M) p o →
        (∀ k, distSupport (o k) ⊆ univ.pi fun _ => C k) →
          I.IsObservable U p (L o).family ∧ I.limitOf (L o) = o ∧
            ∀ a : ℕ × ℕ, (∀ k ≤ 2 * a.1 + a.2, o k = 0) → L o a = 0) ∧
      IsScalarlyBoundedMap (observableValue (U : Set M))
        (ObservableProbe.eval (G := G) (U := (U : Set M)))
        {o | IsClassicalObservable (U : Set M) p o ∧
          ∀ k, distSupport (o k) ⊆ univ.pi fun _ => C k} L := by
  have hconv := I.isConvenientOn_eval (p := p) exists_isPropagatorDifference hwithin U.isOpen
  have hlim : ∀ (U : Opens M) p (O : QuantumSeries G), I.IsObservable U p O.family →
      ∃ o, IsClassicalObservable (U : Set M) p o ∧ I.IsClassicalLimit O.family o :=
    fun U p O hO => I.exists_isClassicalLimit hwithin U.isOpen hO
  obtain ⟨lim, hl⟩ := I.exists_linear_limit hwithin U p
  obtain ⟨Φ₀, -⟩ := hwithin univ ⟨isOpen_univ, fun _ => trivial⟩
  let S : Set (Jet T.bundle) := {o | IsClassicalObservable (U : Set M) p o ∧
    ∀ k, distSupport (o k) ⊆ univ.pi fun _ => C k}
  -- the lifts of the degrees below `N`
  let Good : ℕ → (Jet T.bundle →ₗ[ℝ] QuantumSeries G) → Prop := fun N z =>
    (∀ o ∈ S, I.IsObservable U p (z o).family ∧ (∀ j < N, lim (z o) j = o j) ∧
      ∀ a : ℕ × ℕ, (∀ k ≤ 2 * a.1 + a.2, o k = 0) → z o a = 0) ∧
    (∀ k, ∃ D ⊆ (U : Set M), IsCompact D ∧ ∀ o ∈ S, lim (z o) k ∈ observableTerms T.bundle k D p) ∧
    IsScalarlyBoundedMap (observableValue (U : Set M))
      (ObservableProbe.eval (G := G) (U := (U : Set M))) S z
  have hstep : ∀ N z, Good N z → ∃ z', Good (N + 1) z' ∧
      ∀ o ∈ S, ∀ a, seriesRank a < N → z' o a = z o a := by
    rintro N z ⟨hz, hzD, hzb⟩
    obtain ⟨D, hDU, hD, hDs⟩ := hzD N
    let r : Jet T.bundle →ₗ[ℝ] Functional T.bundle N :=
      LinearMap.proj N - LinearMap.proj N ∘ₗ lim ∘ₗ z
    have hr (o) (ho : o ∈ S) : r o ∈ observableTerms T.bundle N (C N ∪ D) p :=
      sub_mem (observableTerms_mono subset_union_left (ho.1.coeff_of_subset (hC N) (ho.2 N)))
        (observableTerms_mono subset_union_right (hDs o ho))
    obtain ⟨L, hL, hLs, hLb⟩ := I.exists_leading_linear hwithin (p := p) (0, N) U.isOpen
      ((hC N).union hD) (union_subset (hCU N) hDU)
    have hLobs (o) (ho : o ∈ S) : I.IsObservable U p (L (r o)).family := (hL _ (hr o ho)).1
    have hlow (o) (ho : o ∈ S) (a : ℕ × ℕ) (ha : seriesRank a < seriesRank (0, N)) :
        L (r o) a = 0 := (hL _ (hr o ho)).2.1 a ha
    have hLlim (o) (ho : o ∈ S) : lim (L (r o)) N = r o := by
      rw [hl _ (hLobs o ho), ← I.coeff_eq_limitOf hlim (hLobs o ho) (k := N) (fun Φ Ψ =>
        ((hL _ (hr o ho)).2.2 Φ).trans ((hL _ (hr o ho)).2.2 Ψ).symm) Φ₀]
      exact (hL _ (hr o ho)).2.2 Φ₀
    refine ⟨z + L ∘ₗ r, ⟨fun o ho => ⟨hconv.add_mem _ (hz o ho).1 _ (hLobs o ho), fun j hj => ?_,
      fun a ha => ?_⟩, fun k => ?_, fun B hB hb q => ?_⟩, fun o ho a ha => ?_⟩
    · rw [LinearMap.add_apply, LinearMap.comp_apply, map_add, Pi.add_apply]
      rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with h | rfl
      · rw [hl _ (hLobs o ho), I.limitOf_apply_eq_zero hlim (hLobs o ho) (hlow o ho (0, j)
          (seriesRank_lt_of_weight_lt (by simpa using h))), add_zero, (hz o ho).2.1 j h]
      · rw [hLlim o ho]
        exact add_sub_cancel _ _
    · have h0 : z o a + L (r o) a = 0 := by
        rw [(hz o ho).2.2 a ha, zero_add]
        rcases lt_or_ge (2 * a.1 + a.2) N with h | h
        · exact hlow o ho a (seriesRank_lt_of_weight_lt (by simpa using h))
        · have h1 : r o = 0 := by
            show o N - lim (z o) N = 0
            rw [ha N h, hl _ (hz o ho).1, I.limitOf_apply_eq_zero hlim (hz o ho).1
              ((hz o ho).2.2 (0, N) fun k hk => ha k (hk.trans (by simpa using h))), sub_zero]
          rw [h1, map_zero]
          rfl
      exact h0
    · obtain ⟨D₁, hD₁U, hD₁, h₁⟩ := hzD k
      have hLB : L '' observableTerms T.bundle N (C N ∪ D) p ⊆
          {O | I.IsObservable U p O.family} := by
        rintro _ ⟨g, hg, rfl⟩
        exact (hL g hg).1
      obtain ⟨D₂, hD₂U, hD₂, h₂⟩ := I.exists_compact_classicalLimit hLs
        (fun O hO => I.limitOf_spec hlim (hLB hO)) hLB k
      refine ⟨D₁ ∪ D₂, union_subset hD₁U hD₂U, hD₁.union hD₂, fun o ho => ?_⟩
      rw [LinearMap.add_apply, LinearMap.comp_apply, map_add, Pi.add_apply, hl _ (hLobs o ho)]
      exact add_mem (observableTerms_mono subset_union_left (h₁ o ho))
        (observableTerms_mono subset_union_right
          ((I.limitOf_spec hlim (hLobs o ho)).1.coeff_of_subset hD₂ (h₂ _ ⟨_, hr o ho, rfl⟩)))
    · have hBz : z '' B ⊆ {O | I.IsObservable U p O.family} := by
        rintro _ ⟨o, ho, rfl⟩
        exact (hz o (hB ho)).1
      have hBl : I.limitOf '' (z '' B) ⊆ {o | IsClassicalObservable (U : Set M) p o} := by
        rintro _ ⟨O, hO, rfl⟩
        exact (I.limitOf_spec hlim (hBz hO)).1
      obtain ⟨c₁, h₁⟩ := hzb B hB hb q
      obtain ⟨c₂, h₂⟩ := hLb (r '' B) (image_subset_iff.2 fun o ho => hr o (hB ho)) (fun w hw => by
        obtain ⟨c, hc⟩ := exists_bound_of_isScalarlyBounded U.isOpen (fun o ho => (hB ho).1) hb hw.1
        obtain ⟨c', hc'⟩ := exists_bound_of_isScalarlyBounded U.isOpen hBl
          (I.isScalarlyBoundedMap_limitOf hwithin U p _ hBz (hzb B hB hb)) hw.1
        refine ⟨c + c', ?_⟩
        rintro _ ⟨o, ho, rfl⟩
        refine (abs_sub _ _).trans (add_le_add (hc o ho) ?_)
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hl _ (hz o (hB ho)).1]
        exact hc' _ ⟨_, ⟨o, ho, rfl⟩, rfl⟩) q
      refine ⟨c₁ + c₂, ?_⟩
      rintro _ ⟨o, ho, rfl⟩
      rw [LinearMap.add_apply, LinearMap.comp_apply,
        hconv.map_add q _ (hz o (hB ho)).1 _ (hLobs o (hB ho))]
      exact (abs_add_le _ _).trans (add_le_add (h₁ _ ⟨o, ho, rfl⟩) (h₂ _ ⟨_, ⟨o, ho, rfl⟩, rfl⟩))
    · exact (congrArg (z o a + ·) (hlow o ho a (ha.trans_le
        (le_trans (by simp) (weight_le_seriesRank (0, N)))))).trans (add_zero _)
  choose! next hnext hkeep using hstep
  let seq : (N : ℕ) → {z // Good N z} := fun N =>
    Nat.rec ⟨0, fun o _ => ⟨hconv.zero_mem, fun j hj => absurd hj (Nat.not_lt_zero j),
      fun _ _ => rfl⟩, fun k => ⟨∅, empty_subset _, isCompact_empty, fun o _ => by
        rw [LinearMap.zero_apply, map_zero]
        exact zero_mem _⟩, fun B _ _ q => ⟨0, by
        rintro _ ⟨o, -, rfl⟩
        have h := hconv.map_smul q 0 0 hconv.zero_mem
        rw [zero_smul, zero_mul] at h
        exact (abs_eq_zero.2 h).le⟩⟩ (fun N z => ⟨next N z.1, hnext N z.1 z.2⟩) N
  have hseq (o) (ho : o ∈ S) (a N) (h : seriesRank a < N) :
      (seq (seriesRank a + 1)).1 o a = (seq N).1 o a := by
    induction N, h using Nat.le_induction with
    | base => rfl
    | succ N hN ih => exact ih.trans (hkeep N (seq N).1 (seq N).2 o ho a hN).symm
  let L : Jet T.bundle →ₗ[ℝ] QuantumSeries G :=
    { toFun := fun o a => (seq (seriesRank a + 1)).1 o a
      map_add' := fun o o' => funext fun a => congrFun (map_add _ o o') a
      map_smul' := fun c o => funext fun a => congrFun (map_smul (seq _).1 c o) a }
  have hL (o) (ho : o ∈ S) : I.IsObservable U p (L o).family :=
    I.isObservable_of_stabilises (fun N => ((seq N).2.1 o ho).1) (hseq o ho)
  refine ⟨L, fun o ho hs => ⟨hL o ⟨ho, hs⟩, funext fun j => ?_,
    fun a ha => ((seq _).2.1 o ⟨ho, hs⟩).2.2 a ha⟩, fun B hB hb q => ?_⟩
  · let z := (seq (seriesRank (0, j) + 1)).1 o
    obtain ⟨hz, hzj, -⟩ := (seq (seriesRank (0, j) + 1)).2.1 o ⟨ho, hs⟩
    have hd := hconv.add_mem _ (hL o ⟨ho, hs⟩) _ (hconv.smul_mem (-1) _ hz)
    rw [neg_one_smul, ← sub_eq_add_neg] at hd
    have h := I.limitOf_apply_eq_zero hlim hd (k := j) (sub_self (z (0, j)))
    rw [← hl _ hd, map_sub, Pi.sub_apply, sub_eq_zero, hl _ (hL o ⟨ho, hs⟩)] at h
    exact h.trans (hzj j (Nat.lt_succ_of_le (le_trans (by simp) (weight_le_seriesRank (0, j)))))
  · obtain ⟨c, hc⟩ := (seq (seriesRank q.index + 1)).2.2.2 B hB hb q
    refine ⟨c, ?_⟩
    rintro _ ⟨o, ho, rfl⟩
    exact (hc _ (mem_image_of_mem _ ho) : |q.eval ((seq (seriesRank q.index + 1)).1 o)| ≤ c)

end BVTheory.QuantisationOf

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G) {p : ℤ}
variable (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
include hwithin

/-- **Linear lifts**: the classical observables with supports in given compact sets, one for each
degree, are the classical limits of quantum observables that depend on them linearly.  The lift
takes bounded sets to bounded sets, and its coefficients vanish when those of the observable do in
the degrees up to their weight. -/
theorem exists_linear_lift (U : Opens M) (p : ℤ) {C : ℕ → Set M} (hC : ∀ k, IsCompact (C k))
    (hCU : ∀ k, C k ⊆ U) :
    ∃ L : Jet T.bundle →ₗ[ℝ] QuantumSeries G,
      (∀ o, IsClassicalObservable (U : Set M) p o →
        (∀ k, distSupport (o k) ⊆ univ.pi fun _ => C k) →
          I.IsObservable U p (L o).family ∧ I.limitOf (L o) = o ∧
            ∀ a : ℕ × ℕ, (∀ k ≤ 2 * a.1 + a.2, o k = 0) → L o a = 0) ∧
      IsScalarlyBoundedMap (observableValue (U : Set M))
        (ObservableProbe.eval (G := G) (U := (U : Set M)))
        {o | IsClassicalObservable (U : Set M) p o ∧
          ∀ k, distSupport (o k) ⊆ univ.pi fun _ => C k} L := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.exists_linear_lift hwithin U p hC hCU

end BVTheory.Quantisation
