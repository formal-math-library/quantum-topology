/-
Combinations of quantum observables are quantum observables.
-/
import Canon.FieldTheory.BV.QuantumObservables
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Flow
import Canon.Lemmas.FieldTheory.BV.Quantum.FlowUnique

/-!
# Closure of the quantum observables

The linearised flow is linear and its right hand side commutes with formal series in `ħ`, and the
path of interactions between two scales is unique, so finite combinations and multiples by series
in `ħ` of observables on an open are observables on it.

## Main results

* `BVTheory.hbarShift_add_seriesCross_eq_sum`: the right hand side is linear in the observable.
* `BVTheory.isObservableFlow_sum`, `BVTheory.IsObservableFlow.seriesSMul`: the flows combine.
* `BVTheory.QuantisationOf.isObservable_zero`, `BVTheory.QuantisationOf.isObservable_add`,
  `BVTheory.QuantisationOf.isObservable_smul`,
  `BVTheory.QuantisationOf.isObservable_powerSeries_smul`.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Filter Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {P : Kernel E 2} {A : Series E}

/-! ### Coefficients -/

/-- A multiple of a functional with compact support is one. -/
theorem IsDistribution.smul_spec {k : ℕ} {F : Functional E k} (hF : IsDistribution F)
    (hc : HasCompactSupportIn F Set.univ) (c : ℝ) :
    IsDistribution (c • F) ∧ HasCompactSupportIn (c • F) Set.univ := by
  obtain ⟨h, hs⟩ := hF.mulFunctional_spec hc.isCompact_distSupport
    (φ := fun _ => c) contMDiff_const
  have e : mulFunctional (fun _ => c) F = c • F := funext fun s => by
    by_cases hsm : IsSmoothKernel s
    · rw [mulFunctional_apply hsm]
      exact hF.map_smul c s ((isAdmissible_iff hc.isCompact_distSupport).2 hsm)
    · rw [Pi.smul_apply, hF.apply_of_not_isAdmissible s fun ha => hsm ha.1, smul_zero,
        h.apply_of_not_isAdmissible s fun ha => hsm ha.1]
  obtain ⟨C, hCU, hC, hFC⟩ := hc
  exact e ▸ ⟨h, C, hCU, hC, (hs.trans Set.inter_subset_left).trans hFC⟩

/-- A combination of functionals with compact support is one. -/
theorem isDistribution_sum_smul {k : ℕ} {κ : Type*} (u : Finset κ) (e : κ → ℝ)
    {F : κ → Functional E k} (h : ∀ b ∈ u, IsDistribution (F b) ∧
      HasCompactSupportIn (F b) Set.univ) :
    IsDistribution (∑ b ∈ u, e b • F b) ∧
      HasCompactSupportIn (∑ b ∈ u, e b • F b) Set.univ := by
  refine Finset.sum_induction _
    (fun G => IsDistribution G ∧ HasCompactSupportIn G Set.univ) (fun G H hG hH => ?_) ?_
    fun b hb => (h b hb).1.smul_spec (h b hb).2 (e b)
  · obtain ⟨hd, hs⟩ := hG.1.add_spec hH.1 hG.2.isCompact_distSupport hH.2.isCompact_distSupport
    obtain ⟨C, hCU, hC, hGC⟩ := hG.2
    obtain ⟨D, hDU, hD, hHD⟩ := hH.2
    exact ⟨hd, C ∪ D, Set.union_subset hCU hDU, hC.union hD, hs.trans (Set.union_subset
      (hGC.trans (Set.pi_mono fun _ _ => Set.subset_union_left))
      (hHD.trans (Set.pi_mono fun _ _ => Set.subset_union_right)))⟩
  · exact ⟨(observableTerms E k (Set.univ : Set M) 0).zero_mem.1,
      (observableTerms E k (Set.univ : Set M) 0).zero_mem.2.1⟩

/-! ### Linearity of the right hand side -/

/-- A sum over the triples with a given total can be split at either end. -/
theorem sum_antidiagonal_antidiagonal {β : Type*} [AddCommMonoid β] (i : ℕ)
    (F : ℕ → ℕ → ℕ → β) :
    ∑ q ∈ antidiagonal i, ∑ r ∈ antidiagonal q.2, F q.1 r.1 r.2 =
      ∑ p ∈ antidiagonal i, ∑ q ∈ antidiagonal p.2, F q.1 p.1 q.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩)
    (fun x => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩) ?_ ?_ ?_ ?_ fun x _ => rfl
  all_goals
    rintro ⟨⟨a, b⟩, ⟨c, e⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
  · exact ⟨by omega, trivial⟩
  · exact ⟨by omega, trivial⟩
  all_goals rfl

/-- **The right hand side of the linearised flow is linear in the observable.** -/
theorem hbarShift_add_seriesCross_eq_sum (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    (hA : IsInteraction A)
    {κ : Type*} {u : Finset κ} {e : κ → ℝ} {O : Series E} {Os : κ → Series E}
    (hO : ∀ j l, IsDistribution (O j l) ∧ HasCompactSupportIn (O j l) Set.univ)
    (hOs : ∀ b ∈ u, ∀ j l, IsDistribution (Os b j l) ∧ HasCompactSupportIn (Os b j l) Set.univ)
    {i m : ℕ} (hOt : ∀ j ≤ i, ∀ l ≤ m + 2, ∀ s, IsTestKernel s →
      O j l s = ∑ b ∈ u, e b * Os b j l s) {w : Kernel E m} (hw : IsSmoothKernel w) :
    hbarShift (fun _ => contract P) O i m w + seriesCross P A O i m w =
      ∑ b ∈ u, e b * (hbarShift (fun _ => contract P) (Os b) i m w +
        seriesCross P A (Os b) i m w) := by
  have hp : ∀ j l, IsDistribution (O j l) ∧ HasProperSupport (O j l) := fun j l =>
    ⟨(hO j l).1, hasProperSupport_of_isCompact (hO j l).2.isCompact_distSupport⟩
  have hps : ∀ b ∈ u, ∀ j l, IsDistribution (Os b j l) ∧ HasProperSupport (Os b j l) :=
    fun b hb j l =>
      ⟨(hOs b hb j l).1, hasProperSupport_of_isCompact (hOs b hb j l).2.isCompact_distSupport⟩
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · exact hbarShift_contract_eq_sum hP hw (fun j => hp j _)
      (fun b hb j => hps b hb j _) (fun j hj => hOt j (by omega) (2 + m) (by omega))
      (.inl ⟨fun j => (hO j _).2.isCompact_distSupport,
        fun b hb j => (hOs b hb j _).2.isCompact_distSupport⟩)
  · rw [seriesCross_eq_sum_of_terms (P := P) (t := {()}) (c := fun _ : Unit => (1 : ℝ)) (A := A)
      (As := fun _ : Unit => A) (u := u) (e := e) (Bs := Os) fun q hq p₁ p₂ hpp => ?_]
    · simp
    rw [Finset.mem_antidiagonal] at hq
    exact crossContract_eq_sum hP hPp
      ⟨hA.isDistribution _ _, hA.hasProperSupport _ _⟩
      (fun _ _ => ⟨hA.isDistribution _ _, hA.hasProperSupport _ _⟩) (hp _ _)
      (fun b hb => hps b hb _ _) (fun _ _ => by simp) (hOt q.2 (by omega) _ (by omega))
      (hw.castKernel _)
      (.inl ⟨(hO _ _).2.isCompact_distSupport, fun b hb => (hOs b hb _ _).2.isCompact_distSupport⟩)

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A coefficient of a multiple by a series in `ħ` at an array. -/
theorem seriesSMul_apply (c : PowerSeries ℝ) (O : Series E) (i k : ℕ) (s : Kernel E k) :
    seriesSMul c O i k s = ∑ p ∈ antidiagonal i, PowerSeries.coeff p.1 c * O p.2 k s := by
  simp [seriesSMul, Finset.sum_apply]

/-- The right hand side of the linearised flow commutes with series in `ħ`. -/
theorem hbarShift_add_seriesCross_seriesSMul (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    (hA : IsInteraction A) (c : PowerSeries ℝ) {O : Series E}
    (hO : ∀ j l, IsDistribution (O j l) ∧ HasCompactSupportIn (O j l) Set.univ) (i m : ℕ)
    {w : Kernel E m} (hw : IsSmoothKernel w) :
    hbarShift (fun _ => contract P) (seriesSMul c O) i m w +
        seriesCross P A (seriesSMul c O) i m w =
      ∑ p ∈ antidiagonal i, PowerSeries.coeff p.1 c *
        (hbarShift (fun _ => contract P) O p.2 m w + seriesCross P A O p.2 m w) := by
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · rcases i with _ | i
    · simp [hbarShift]
    · rw [Finset.Nat.sum_antidiagonal_succ']
      show (1 / 2 : ℝ) * seriesSMul c O i (2 + m) (insertKernel P w) = _
      rw [seriesSMul_apply, Finset.mul_sum]
      simp only [hbarShift, Pi.zero_apply, mul_zero, zero_add, contract]
      exact Finset.sum_congr rfl fun p _ => by ring
  · simp only [seriesCross_apply, Finset.mul_sum]
    have hterm : ∀ q₁ q₂ : ℕ, ∀ p : antidiagonal m,
        crossContract P (A q₁ (1 + p.1.1)) (seriesSMul c O q₂ (1 + p.1.2))
            (castKernel (Finset.mem_antidiagonal.mp p.2).symm w) =
          ∑ r ∈ antidiagonal q₂, PowerSeries.coeff r.1 c *
            crossContract P (A q₁ (1 + p.1.1)) (O r.2 (1 + p.1.2))
              (castKernel (Finset.mem_antidiagonal.mp p.2).symm w) := fun q₁ q₂ p => by
      have e : seriesSMul c O q₂ (1 + p.1.2) =
          ∑ r ∈ antidiagonal q₂, PowerSeries.coeff r.1 c • O r.2 (1 + p.1.2) :=
        funext fun s => by simp [seriesSMul_apply, Finset.sum_apply]
      have hsum : IsDistribution (seriesSMul c O q₂ (1 + p.1.2)) ∧
          HasCompactSupportIn (seriesSMul c O q₂ (1 + p.1.2)) Set.univ := by
        rw [e]
        exact isDistribution_sum_smul _ _ fun r _ => hO r.2 _
      have hc := crossContract_eq_sum hP hPp (t := {()})
        (c := fun _ : Unit => (1 : ℝ)) (F := A q₁ (1 + p.1.1))
        (Fa := fun _ : Unit => A q₁ (1 + p.1.1))
        (u := antidiagonal q₂) (d := fun r => PowerSeries.coeff r.1 c)
        (Gb := fun r => O r.2 (1 + p.1.2)) ⟨hA.isDistribution _ _, hA.hasProperSupport _ _⟩
        (fun _ _ => ⟨hA.isDistribution _ _, hA.hasProperSupport _ _⟩)
        ⟨hsum.1, hasProperSupport_of_isCompact hsum.2.isCompact_distSupport⟩
        (fun r _ => ⟨(hO r.2 _).1,
          hasProperSupport_of_isCompact (hO r.2 _).2.isCompact_distSupport⟩)
        (fun _ _ => by simp) (fun s _ => seriesSMul_apply c O _ _ s)
        (hw.castKernel (Finset.mem_antidiagonal.mp p.2).symm)
        (.inl ⟨hsum.2.isCompact_distSupport, fun r _ => (hO r.2 _).2.isCompact_distSupport⟩)
      simpa using hc
    simp only [hterm]
    rw [Finset.sum_congr rfl fun q _ => Finset.sum_comm]
    exact sum_antidiagonal_antidiagonal i fun q₁ r₁ r₂ => ∑ p : antidiagonal m,
      PowerSeries.coeff r₁ c * crossContract P (A q₁ (1 + p.1.1)) (O r₂ (1 + p.1.2))
        (castKernel (Finset.mem_antidiagonal.mp p.2).symm w)

/-! ### The flows -/

/-- **Combinations of flows along one interaction are flows.** -/
theorem isObservableFlow_sum (hP : IsContractionKernel P) {A' : Series E}
    (hflow : IsRGFlow P A A') {κ : Type*} (u : Finset κ) (e : κ → ℝ) {Os Rs : κ → Series E}
    (h : ∀ b ∈ u, IsObservableFlow P A (Os b) (Rs b)) :
    IsObservableFlow P A (∑ b ∈ u, e b • Os b) (∑ b ∈ u, e b • Rs b) := by
  obtain ⟨γ, hγ0, -, hγ, hdγ⟩ := hflow
  choose! γs ηs hγs0 hγs hη0 hη1 hη hdγs hdη using h
  have happ : ∀ (S : κ → Series E) (i k : ℕ),
      (∑ b ∈ u, e b • S b) i k = ∑ b ∈ u, e b • S b i k := fun S i k => by
    simp [Finset.sum_apply]
  refine ⟨γ, fun t => ∑ b ∈ u, e b • ηs b t, hγ0, hγ, fun i m w hw => ?_, ?_, fun t i k => ?_,
    hdγ, fun i m w hw t => ?_⟩
  · simp only [happ, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun b hb => by rw [hη0 b hb i m w hw]
  · exact Finset.sum_congr rfl fun b hb => by rw [hη1 b hb]
  · simp only [happ]
    have hs := isDistribution_sum_smul u e fun b hb => ⟨(hη b hb t i k).1, (hη b hb t i k).2.2⟩
    refine ⟨hs.1, fun π s hs' => ?_, hs.2⟩
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun b hb => by rw [(hη b hb t i k).2.1 π s hs']
  · have he : ∀ b ∈ u, γs b t = γ t := fun b hb =>
      interactionPath_unique (hγs b hb) hγ (hdγs b hb) hdγ ((hγs0 b hb).trans hγ0.symm) t
    have hd := HasDerivAt.fun_sum fun b hb => (hdη b hb i m w hw t).const_mul (e b)
    rw [hbarShift_add_seriesCross_eq_sum hP.isSmoothKernel hP.isProper (hγ t) (e := e)
      (Os := fun b => ηs b t)
      (fun j l => by
        simp only [happ]
        exact isDistribution_sum_smul u e fun b hb => ⟨(hη b hb t j l).1, (hη b hb t j l).2.2⟩)
      (fun b hb j l => ⟨(hη b hb t j l).1, (hη b hb t j l).2.2⟩)
      (fun j _ l _ s _ => by simp [happ, Finset.sum_apply]) hw.1]
    simp only [happ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact hd.congr_deriv (Finset.sum_congr rfl fun b hb => by rw [he b hb])

/-- **A flow multiplied by a series in `ħ` is a flow.** -/
theorem IsObservableFlow.seriesSMul (hP : IsContractionKernel P) {O R : Series E}
    (h : IsObservableFlow P A O R) (c : PowerSeries ℝ) :
    IsObservableFlow P A (seriesSMul c O) (seriesSMul c R) := by
  obtain ⟨γ, η, hγ0, hγ, hη0, hη1, hη, hdγ, hdη⟩ := h
  refine ⟨γ, fun t => BVTheory.seriesSMul c (η t), hγ0, hγ, fun i m w hw => ?_, by simp only [hη1],
    fun t i k => ?_, hdγ, fun i m w hw t => ?_⟩
  · simp only [seriesSMul_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [hη0 _ _ w hw]
  · beta_reduce
    rw [show BVTheory.seriesSMul c (η t) i k =
      ∑ p ∈ antidiagonal i, PowerSeries.coeff p.1 c • η t p.2 k from
        funext fun s => by simp [seriesSMul_apply, Finset.sum_apply]]
    have hs := isDistribution_sum_smul (antidiagonal i) (fun p => PowerSeries.coeff p.1 c)
      fun p _ => ⟨(hη t p.2 k).1, (hη t p.2 k).2.2⟩
    refine ⟨hs.1, fun π s hs' => ?_, hs.2⟩
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [(hη t p.2 k).2.1 π s hs']
  · simp only [seriesSMul_apply]
    rw [hbarShift_add_seriesCross_seriesSMul hP.isSmoothKernel hP.isProper (hγ t) c
      (fun j l => ⟨(hη t j l).1, (hη t j l).2.2⟩) i m hw.1]
    exact HasDerivAt.fun_sum fun p _ => (hdη p.2 m w hw t).const_mul _

/-! ### Observables -/

variable [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle}
  (I : QuantisationOf G S₀) {U : Set M} {p : ℤ} {O O' : QuantumSeries G}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Series whose coefficients are at each parametrix finite combinations of those of observables
are observables once they flow. -/
theorem QuantisationOf.isObservable_of_eq_sum [T2Space M] [IsManifold (𝓡 n) ∞ M] (hU : IsOpen U)
    {κ : Type*} {u : ℕ → Finset κ} {e : κ → ℝ} {idx : κ → ℕ} {Os : κ → QuantumSeries G}
    (hOs : ∀ i, ∀ b ∈ u i, I.IsObservable U p (Os b).family)
    (heq : ∀ Φ i k, O (i, k) Φ = ∑ b ∈ u i, e b • Os b (idx b, k) Φ)
    (hflow : ∀ Φ Ψ P, IsPropagatorDifference Φ Ψ P →
      IsObservableFlow P (I.interaction Φ) (O.family Φ) (O.family Ψ)) :
    I.IsObservable U p O.family := by
  have hmem : ∀ Φ i k, ∀ b ∈ u i, Os b (idx b, k) Φ ∈ observableTerms T.bundle k Set.univ p :=
    fun Φ i k b hb => ⟨(hOs i b hb).isDistribution Φ _ k, (hOs i b hb).hasCompactSupportIn Φ _ k,
      (hOs i b hb).isSymmetric Φ _ k, (hOs i b hb).isOfDegree Φ _ k⟩
  have hO : ∀ Φ i k, O (i, k) Φ ∈ observableTerms T.bundle k Set.univ p := fun Φ i k => by
    rw [heq]
    exact Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (hmem Φ i k b hb)
  refine ⟨hU, fun Φ i k => (hO Φ i k).1, fun Φ i k => (hO Φ i k).2.2.1,
    fun Φ i k => (hO Φ i k).2.2.2, fun Φ i k => (hO Φ i k).2.1, hflow, fun i k => ?_⟩
  choose! C hCU hC W hW hs using fun b (hb : b ∈ u i) => (hOs i b hb).support (idx b) k
  refine ⟨⋃ b ∈ u i, C b, Set.iUnion₂_subset hCU, (u i).isCompact_biUnion hC,
    ⋂ b ∈ u i, W b, ⟨isOpen_biInter_finset fun b hb => (hW b hb).1,
      fun x => Set.mem_iInter₂.2 fun b hb => (hW b hb).2 x⟩, fun Φ hΦ => ?_⟩
  have : O (i, k) Φ ∈ observableTerms T.bundle k (⋃ b ∈ u i, C b) p := by
    rw [heq]
    exact Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _
      ⟨(hmem Φ i k b hb).1, ⟨C b, Set.subset_biUnion_of_mem (u := C) hb, hC b hb,
        hs b hb Φ fun x hx => Set.mem_iInter₂.1 (hΦ hx) b hb⟩, (hmem Φ i k b hb).2.2⟩
  obtain ⟨D, hD, -, hsub⟩ := this.2.1
  exact hsub.trans (Set.pi_mono fun _ _ => hD)

variable (hP : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
  IsPropagatorDifference Φ Ψ P → IsContractionKernel P)
include hP

/-- The zero series is an observable. -/
theorem QuantisationOf.isObservable_zero (hU : IsOpen U) :
    I.IsObservable U p (0 : QuantumSeries G).family :=
  I.isObservable_of_eq_sum hU (κ := ℕ) (u := fun _ => ∅) (e := fun _ => 0) (idx := id)
    (Os := fun _ => 0) (fun _ b hb => absurd hb (Finset.notMem_empty b)) (fun _ _ _ => rfl)
    fun Φ Ψ P hPd => by
      have h := isObservableFlow_sum (κ := ℕ) (hP Φ Ψ P hPd) (I.isRGFlow Φ Ψ P hPd) ∅ (fun _ => 0)
        (Os := fun _ => 0) (Rs := fun _ => 0) (fun b hb => absurd hb (Finset.notMem_empty b))
      simp only [Finset.sum_empty] at h
      exact h

/-- **Sums of observables are observables.** -/
theorem QuantisationOf.isObservable_add (hO : I.IsObservable U p O.family)
    (hO' : I.IsObservable U p O'.family) : I.IsObservable U p (O + O').family := by
  refine I.isObservable_of_eq_sum hO.isOpen (κ := Bool × ℕ)
    (u := fun i => ({(true, i), (false, i)} : Finset (Bool × ℕ))) (e := fun _ => 1)
    (idx := Prod.snd)
    (Os := fun b => bif b.1 then O else O') (fun i b _ => ?_) (fun Φ i k => ?_)
    fun Φ Ψ P hPd => ?_
  · rcases b with ⟨_ | _, j⟩
    exacts [hO', hO]
  · rw [Finset.sum_pair (by simp)]
    simp only [cond_true, cond_false, one_smul]
    rfl
  · have h := isObservableFlow_sum (hP Φ Ψ P hPd) (I.isRGFlow Φ Ψ P hPd)
      (Finset.univ : Finset Bool) (fun _ => 1)
      (Os := fun b => bif b then O.family Φ else O'.family Φ)
      (Rs := fun b => bif b then O.family Ψ else O'.family Ψ) fun b _ => by
        cases b
        exacts [hO'.isObservableFlow Φ Ψ P hPd, hO.isObservableFlow Φ Ψ P hPd]
    simp only [Fintype.sum_bool, one_smul, cond_true, cond_false] at h
    exact h

/-- **Multiples of observables by series in `ħ` are observables.** -/
theorem QuantisationOf.isObservable_powerSeries_smul (c : PowerSeries ℝ)
    (hO : I.IsObservable U p O.family) : I.IsObservable U p (c • O).family := by
  refine I.isObservable_of_eq_sum hO.isOpen (κ := ℕ × ℕ) (u := fun i => antidiagonal i)
    (e := fun b => PowerSeries.coeff b.1 c) (idx := Prod.snd) (Os := fun _ => O) (fun _ _ _ => hO)
    (fun Φ i k => funext fun s => ?_)
    fun Φ Ψ P hPd => (hO.isObservableFlow Φ Ψ P hPd).seriesSMul (hP Φ Ψ P hPd) c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact seriesSMul_apply c (O.family Φ) i k s

/-- **Real multiples of observables are observables.** -/
theorem QuantisationOf.isObservable_smul (r : ℝ) (hO : I.IsObservable U p O.family) :
    I.IsObservable U p (r • O).family := by
  have e : r • O = PowerSeries.C r • O := funext fun a => funext fun Φ => funext fun s => by
    rw [QuantumSeries.smul_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    rfl
  rw [e]
  exact I.isObservable_powerSeries_smul hP _ hO

end BVTheory

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {P : Kernel E 2} {A : Series E}
variable [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G)
  {U : Set M} {p : ℤ} {O O' : QuantumSeries G}
variable (hP : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
  IsPropagatorDifference Φ Ψ P → IsContractionKernel P)
include hP

/-- The zero series is an observable. -/
theorem isObservable_zero (hU : IsOpen U) :
    I.IsObservable U p (0 : QuantumSeries G).family := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.isObservable_zero hP hU

/-- **Multiples of observables by series in `ħ` are observables.** -/
theorem isObservable_powerSeries_smul (c : PowerSeries ℝ)
    (hO : I.IsObservable U p O.family) : I.IsObservable U p (c • O).family := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.isObservable_powerSeries_smul hP c hO

end BVTheory.Quantisation
