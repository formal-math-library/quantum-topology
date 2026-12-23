/-
Existence of the linearised flow.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Interpolation

/-!
# Existence of the linearised flow

Along a path of interactions the linearised flow of a series of coefficients of observables is
found one rank after another: the right hand side at a coefficient is a polynomial in the time
with values in the coefficients of observables, by interpolation of the interactions, and it has a
primitive of the same kind.

## Main results

* `BVTheory.exists_pow_sum`: combinations with polynomial weights in powers of the time.
* `BVTheory.exists_observablePath`: the path of the linearised flow from any starting value.
* `BVTheory.exists_isObservableFlow`: its end point.
-/

open scoped Manifold ContDiff
open Set Finset Polynomial

noncomputable section

universe u

namespace BVTheory

/-- A combination with polynomial weights, ordered by the powers of the variable. -/
theorem exists_pow_sum {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Submodule ℝ V) {ι : Type*}
    (s : Finset ι) (Q : ι → ℝ[X]) {G : ι → V} (hG : ∀ k ∈ s, G k ∈ S) :
    ∃ (D : ℕ) (R : ℕ → V), (∀ j, R j ∈ S) ∧
      ∀ t : ℝ, ∑ k ∈ s, (Q k).eval t • G k = ∑ j ∈ range D, t ^ j • R j := by
  refine ⟨(s.sup fun k => (Q k).natDegree) + 1, fun j => ∑ k ∈ s, (Q k).coeff j • G k,
    fun j => S.sum_mem fun k hk => S.smul_mem _ (hG k hk), fun t => ?_⟩
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_smul, eval_eq_sum_range'
    (Nat.lt_succ_of_le (Finset.le_sup (f := fun k => (Q k).natDegree) hk))]
  exact congrArg (· • G k) (Finset.sum_congr rfl fun j _ => mul_comm _ _)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {P : Kernel E 2} {d : ℤ}

/-- The shifted contraction of coefficients of observables is a coefficient of observables. -/
theorem onSmooth_hbarShift_contract_mem (hP : IsContractionKernel P) {O : Series E}
    (hO : ∀ j l, O j l ∈ observableTerms E l univ d) (i m : ℕ) :
    onSmooth (hbarShift (fun _ => contract P) O i m) ∈ observableTerms E m univ d := by
  rcases i with _ | i
  · convert zero_mem (observableTerms E m univ d) using 1
    funext w
    by_cases hw : IsSmoothKernel w
    · rw [onSmooth_apply _ hw]; rfl
    · exact onSmooth_of_not _ hw
  · exact contract_mem (hO i (2 + m)) hP.isSmoothKernel hP.apply_eq_zero

/-- The right hand side of the linearised flow on a series that is polynomial in the time in the
coefficients of lower rank. -/
theorem exists_flowOperator_pow_sum (hP : IsContractionKernel P) {γ : ℝ → Series E}
    (hγ : ∀ t, IsInteraction (γ t))
    (hdγ : ∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t)
    {η : ℝ → Series E} {i m : ℕ}
    (hη : ∀ j l, seriesRank (j, l) < seriesRank (i, m) → ∃ (D : ℕ) (R : ℕ → Functional E l),
      (∀ k, R k ∈ observableTerms E l univ d) ∧ ∀ t, η t j l = ∑ k ∈ range D, t ^ k • R k) :
    ∃ (D : ℕ) (R : ℕ → Functional E m), (∀ k, R k ∈ observableTerms E m univ d) ∧
      ∀ t w, IsSmoothKernel w →
        flowOperator P (γ t) (η t) i m w = (∑ k ∈ range D, t ^ k • R k) w := by
  classical
  choose! D R hR hηR using hη
  choose Ng hNg using exists_natDegree_interactionPath (E := E)
  set D₀ := (weightIndices (2 * i + m)).sup fun b => D b.1 b.2
  set N₀ := (weightIndices (2 * i + m + 1)).sup Ng
  let Os : ℕ → Series E := fun k j l =>
    if seriesRank (j, l) < seriesRank (i, m) ∧ k < D j l then R j l k else 0
  have hOs : ∀ k j l, Os k j l ∈ observableTerms E l univ d := fun k j l => by
    by_cases h : seriesRank (j, l) < seriesRank (i, m) ∧ k < D j l
    · simp only [Os, if_pos h]
      exact hR j l h.1 k
    · simp only [Os, if_neg h]
      exact zero_mem _
  let η' : ℝ → Series E := fun t j l =>
    if seriesRank (j, l) < seriesRank (i, m) then η t j l else 0
  have hη' : ∀ t j l, η' t j l = ∑ k ∈ range D₀, t ^ k • Os k j l := fun t j l => by
    by_cases h : seriesRank (j, l) < seriesRank (i, m)
    · have hle : D j l ≤ D₀ := Finset.le_sup (f := fun b : ℕ × ℕ => D b.1 b.2)
        (mem_weightIndices (b := (j, l)) (by
          rcases seriesRank_lt_iff.1 h with h | h <;> simp only at h ⊢ <;> omega))
      simp only [η', Os, if_pos h, hηR j l h]
      rw [← Finset.sum_subset (Finset.range_subset_range.2 hle) fun k _ hk => by
        simp [Finset.mem_range.not.1 hk]]
      exact Finset.sum_congr rfl fun k hk => by simp [h, Finset.mem_range.1 hk]
    · simp [η', Os, h]
  have hη'mem : ∀ t j l, η' t j l ∈ observableTerms E l univ d := fun t j l => by
    rw [hη']
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hOs k j l)
  let L : ℕ → ℝ[X] := Lagrange.basis (range (N₀ + 1)) fun r : ℕ => (r : ℝ)
  let H : ℕ → Functional E m := fun k => onSmooth (hbarShift (fun _ => contract P) (Os k) i m)
  let Q : ℕ ⊕ ℕ × ℕ → ℝ[X] := Sum.elim (fun k => X ^ k) fun p => L p.1 * X ^ p.2
  let G : ℕ ⊕ ℕ × ℕ → Functional E m :=
    Sum.elim H fun p => flowOperator P (γ p.1) (Os p.2) i m - H p.2
  obtain ⟨D', R', hR', hsum⟩ := exists_pow_sum (observableTerms E m univ d)
    ((range D₀).disjSum (range (N₀ + 1) ×ˢ range D₀)) Q (G := G) (by
      rintro (k | p) -
      exacts [onSmooth_hbarShift_contract_mem hP (hOs k) i m,
        sub_mem (flowOperator_mem hP (hγ _) (hOs _) i m)
          (onSmooth_hbarShift_contract_mem hP (hOs _) i m)])
  refine ⟨D', R', hR', fun t w hw => ?_⟩
  rw [← hsum t, flowOperator_congr (O' := η' t) (hγ t) fun j l h => (if_pos h).symm,
    flowOperator_eq_sum hP.isSmoothKernel hP.isProper (t := range (N₀ + 1))
      (c := fun r => (L r).eval t)
      (As := fun r : ℕ => γ r) (u := range D₀) (e := fun k => t ^ k) (hγ t) (fun r _ => hγ r)
      (hη'mem t) (fun k _ => hOs k) (fun q hq p hp s hs => ?_)
      (fun j _ l _ s _ => by rw [hη']; simp [Finset.sum_apply]) hw, Finset.sum_disjSum]
  · simp only [Q, G, H, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.sub_apply, eval_mul, eval_pow, eval_X, flowOperator, onSmooth_apply _ hw,
      Finset.sum_product, add_sub_cancel_left]
  · obtain ⟨Q', hQ, hQe⟩ := hNg (q, 1 + p) P γ hP hγ hdγ s hs
    simp only [show ∀ t, γ t q (1 + p) s = Q'.eval t from hQe]
    exact eval_eq_sum_basis (hQ.trans (Finset.le_sup
      (mem_weightIndices (b := (q, 1 + p)) (by simp only; omega)))) t

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A polynomial path with values in a space of functionals, integrated from a starting value. -/
theorem exists_pow_sum_primitive {k : ℕ} (S : Submodule ℝ (Functional E k)) {F₀ : Functional E k}
    (hF₀ : F₀ ∈ S) (D : ℕ) {R : ℕ → Functional E k} (hR : ∀ j, R j ∈ S) :
    ∃ F : ℝ → Functional E k, F 0 = F₀ ∧ (∀ t, F t ∈ S) ∧
      (∃ (D' : ℕ) (R' : ℕ → Functional E k), (∀ j, R' j ∈ S) ∧
        ∀ t, F t = ∑ j ∈ range D', t ^ j • R' j) ∧
      ∀ (w : Kernel E k) (t : ℝ),
        HasDerivAt (fun t => F t w) ((∑ j ∈ range D, t ^ j • R j) w) t := by
  let R' : ℕ → Functional E k := fun j =>
    if j = 0 then F₀ else (j : ℝ)⁻¹ • R (j - 1)
  have hR' : ∀ j, R' j ∈ S := fun j => by
    by_cases h : j = 0 <;> simp only [R', h, if_true, if_false]
    exacts [hF₀, S.smul_mem _ (hR _)]
  refine ⟨fun t => ∑ j ∈ range (D + 1), t ^ j • R' j, ?_,
    fun t => S.sum_mem fun j _ => S.smul_mem _ (hR' j), ⟨_, R', hR', fun _ => rfl⟩, fun w t => ?_⟩
  · simp [Finset.sum_range_succ', R']
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h := HasDerivAt.fun_sum (u := range (D + 1)) fun j _ =>
      (hasDerivAt_pow j t).mul_const (R' j w)
    refine h.congr_deriv ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [R', Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul]
    field_simp

/-- **The linearised flow exists**: along a path of interactions and from every series of
coefficients of observables. -/
theorem exists_observablePath (hP : IsContractionKernel P) {γ : ℝ → Series E}
    (hγ : ∀ t, IsInteraction (γ t))
    (hdγ : ∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t)
    {O : Series E} (hO : ∀ i m, O i m ∈ observableTerms E m univ d) :
    ∃ η : ℝ → Series E, η 0 = O ∧ (∀ t i m, η t i m ∈ observableTerms E m univ d) ∧
      ∀ i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
        HasDerivAt (fun t => η t i m w)
          (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t := by
  classical
  let Good : (ℝ → Series E) → ℕ → ℕ → Prop := fun η i m =>
    (∃ (D : ℕ) (R : ℕ → Functional E m), (∀ k, R k ∈ observableTerms E m univ d) ∧
      ∀ t, η t i m = ∑ k ∈ range D, t ^ k • R k) ∧
    ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => η t i m w) (flowOperator P (γ t) (η t) i m w) t
  let Inv : ℕ → (ℝ → Series E) → Prop := fun N η =>
    η 0 = O ∧ (∀ t i m, η t i m ∈ observableTerms E m univ d) ∧
      ∀ i m, seriesRank (i, m) < N → Good η i m
  have hstep : ∀ N η, Inv N η → ∃ η', Inv (N + 1) η' ∧
      ∀ i m, seriesRank (i, m) < N → ∀ t, η' t i m = η t i m := by
    rintro N η ⟨h0, hmem, hgood⟩
    by_cases hN : ∃ i m, seriesRank (i, m) = N
    swap
    · exact ⟨η, ⟨h0, hmem, fun i m h => hgood i m (lt_of_le_of_ne (Nat.lt_succ_iff.1 h)
        fun h' => hN ⟨i, m, h'⟩)⟩, fun _ _ _ _ => rfl⟩
    obtain ⟨i, m, rfl⟩ := hN
    obtain ⟨D, R, hR, hrhs⟩ :=
      exists_flowOperator_pow_sum hP hγ hdγ fun j l h => (hgood j l h).1
    obtain ⟨F, hF0, hFmem, hFpol, hFd⟩ :=
      exists_pow_sum_primitive (observableTerms E m univ d) (hO i m) D hR
    let η' : ℝ → Series E := fun t =>
      Function.update (η t) i (Function.update (η t i) m (F t))
    have hsame : ∀ t, η' t i m = F t := fun t => by simp [η']
    have hne : ∀ j l, (j, l) ≠ (i, m) → ∀ t, η' t j l = η t j l := fun j l h t => by
      rcases eq_or_ne j i with rfl | hj
      · have hl : l ≠ m := fun hl => h (hl ▸ rfl)
        simp [η', hl]
      · simp [η', hj]
    have hop : ∀ j l, seriesRank (j, l) ≤ seriesRank (i, m) → ∀ t,
        flowOperator P (γ t) (η' t) j l = flowOperator P (γ t) (η t) j l := fun j l hjl t =>
      flowOperator_congr (hγ t) fun j' l' h => hne j' l' (fun he => by
        rw [he] at h
        omega) t
    refine ⟨η', ⟨?_, fun t j l => ?_, fun j l h => ?_⟩, fun j l h t =>
      hne j l (fun he => by rw [he] at h; omega) t⟩
    · funext j l
      by_cases h : (j, l) = (i, m)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
        rw [hsame, hF0]
      · rw [hne j l h, h0]
    · by_cases h : (j, l) = (i, m)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
        rw [hsame]
        exact hFmem t
      · rw [hne j l h]
        exact hmem t j l
    · rcases (Nat.lt_succ_iff.1 h).lt_or_eq with h' | h'
      · obtain ⟨⟨D₁, R₁, hR₁, he⟩, hd⟩ := hgood j l h'
        have hne' : (j, l) ≠ (i, m) := fun he => by rw [he] at h'; omega
        refine ⟨⟨D₁, R₁, hR₁, fun t => (hne j l hne' t).trans (he t)⟩, fun w hw t => ?_⟩
        simp only [hne j l hne', hop j l h'.le]
        exact hd w hw t
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ seriesRank_injective h'
        obtain ⟨D₁, R₁, hR₁, he⟩ := hFpol
        refine ⟨⟨D₁, R₁, hR₁, fun t => (hsame t).trans (he t)⟩, fun w hw t => ?_⟩
        simp only [hsame, hop j l le_rfl, hrhs t w hw.1]
        exact hFd w t
  choose next hnext hkeep using hstep
  let seq : (N : ℕ) → {η : ℝ → Series E // Inv N η} := fun N =>
    Nat.rec ⟨fun _ => O, rfl, fun _ => hO, fun i m h => absurd h (Nat.not_lt_zero _)⟩
      (fun N η => ⟨next N η.1 η.2, hnext N η.1 η.2⟩) N
  have hseq : ∀ i m N, seriesRank (i, m) < N → ∀ t,
      (seq (seriesRank (i, m) + 1)).1 t i m = (seq N).1 t i m := fun i m N h t => by
    induction N with
    | zero => omega
    | succ N ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact (ih h).trans (hkeep N (seq N).1 (seq N).2 i m h t).symm
      · rfl
  refine ⟨fun t i m => (seq (seriesRank (i, m) + 1)).1 t i m, funext fun i => funext fun m =>
    congrFun (congrFun (seq _).2.1 i) m, fun t i m => (seq _).2.2.1 t i m,
    fun i m w hw t => ?_⟩
  have hd := ((seq (seriesRank (i, m) + 1)).2.2.2 i m (Nat.lt_succ_self _)).2 w hw t
  rw [flowOperator_congr (O' := fun j l => (seq (seriesRank (j, l) + 1)).1 t j l) (hγ t)
      fun j l h => (hseq j l _ (Nat.lt_succ_of_lt h) t).symm,
    flowOperator, onSmooth_apply _ hw.1, Pi.add_apply] at hd
  exact hd

/-- **The linearised flow of a series along a flow of interactions** exists. -/
theorem exists_isObservableFlow (hP : IsContractionKernel P) {A B : Series E}
    (h : IsRGFlow P A B) {O : Series E} (hO : ∀ i m, O i m ∈ observableTerms E m univ d) :
    ∃ R : Series E, IsObservableFlow P A O R ∧ ∀ i m, R i m ∈ observableTerms E m univ d := by
  obtain ⟨γ, hγ0, -, hγ, hdγ⟩ := h
  obtain ⟨η, hη0, hηmem, hdη⟩ := exists_observablePath hP hγ hdγ hO
  exact ⟨η 1, ⟨γ, η, hγ0, hγ, fun i m w _ => by rw [hη0], rfl,
    fun t i k => ⟨(hηmem t i k).1, (hηmem t i k).2.2.1, (hηmem t i k).2.1⟩, hdγ, hdη⟩, hηmem 1⟩

end BVTheory
