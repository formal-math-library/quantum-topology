/-
The linearised flow on a square of interactions.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Linear
import Canon.Lemmas.FieldTheory.BV.Quantum.Interpolation
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder

/-!
# The linearised flow on a square of interactions

Let interactions depend on two times `r`, `t`, flowing in `t` by the kernel `P + r Q` and in `r` by
`t Q`.  Observables that start at `t = 0` from one series and flow in `t` then flow in `r` by `t Q`:
the coefficients are polynomials in both times and the mixed derivatives agree.

## Main results

* `BVTheory.hasDerivAt_flowOperator`: the right hand side along polynomial paths.
* `BVTheory.hasDerivAt_observableSquare`: the flow in the transverse time.
-/

open scoped Manifold ContDiff
open Set Finset Polynomial

noncomputable section

universe u

namespace BVTheory

/-- A function of two times that is polynomial in each is interpolated in both. -/
theorem eq_sum_basis_square {N : ℕ} {f : ℝ → ℝ → ℝ}
    (ht : ∀ r, ∃ p : ℝ[X], p.natDegree ≤ N ∧ ∀ t, f r t = p.eval t)
    (hr : ∀ t, ∃ p : ℝ[X], p.natDegree ≤ N ∧ ∀ r, f r t = p.eval r) (r t : ℝ) :
    f r t = ∑ k ∈ range (N + 1) ×ˢ range (N + 1),
      (Lagrange.basis (range (N + 1)) (fun a : ℕ => (a : ℝ)) k.1).eval r *
        (Lagrange.basis (range (N + 1)) (fun a : ℕ => (a : ℝ)) k.2).eval t * f k.1 k.2 := by
  obtain ⟨p, hp, hpe⟩ := ht r
  rw [hpe t, eval_eq_sum_basis hp t, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨q, hq, hqe⟩ := hr b
  rw [← hpe, hqe r, eval_eq_sum_basis hq r, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [← hqe]; ring

/-- A function whose derivative in `t` is polynomial in two times is so itself, and has a
derivative in `r` with the derived coefficients. -/
theorem exists_hasDerivAt_square {ι : Type*} (s : Finset ι) {A B : ι → ℝ[X]} {f : ℝ → ℝ → ℝ}
    {c : ℝ} {N : ℕ} (hA : ∀ k ∈ s, (A k).natDegree ≤ N) (h0 : ∀ r, f r 0 = c)
    (hf : ∀ r t, HasDerivAt (f r) (∑ k ∈ s, (A k).eval r * (B k).eval t) t) :
    (∀ t, ∃ p : ℝ[X], p.natDegree ≤ N ∧ ∀ r, f r t = p.eval r) ∧
      ∃ D : ℝ → ℝ → ℝ, (∀ r t, HasDerivAt (fun r => f r t) (D r t) r) ∧ (∀ r, D r 0 = 0) ∧
        ∀ r t, HasDerivAt (D r) (∑ k ∈ s, (derivative (A k)).eval r * (B k).eval t) t := by
  choose B' hB' _ using fun k => exists_primitive (B k)
  have hd : ∀ k t, HasDerivAt (fun t => (B' k).eval t - (B' k).eval 0) ((B k).eval t) t :=
    fun k t => by simpa only [hB'] using ((B' k).hasDerivAt t).sub_const _
  have hf' : ∀ r t, f r t = c + ∑ k ∈ s, (A k).eval r * ((B' k).eval t - (B' k).eval 0) :=
    fun r t => eq_of_hasDerivAt_eq
      (g := fun t => c + ∑ k ∈ s, (A k).eval r * ((B' k).eval t - (B' k).eval 0)) (hf r)
      (fun t => (HasDerivAt.fun_sum fun k _ => (hd k t).const_mul _).const_add c)
      (by simp [h0]) t
  refine ⟨fun t => ⟨C c + ∑ k ∈ s, A k * C ((B' k).eval t - (B' k).eval 0), ?_, fun r => ?_⟩,
    fun r t => ∑ k ∈ s, (derivative (A k)).eval r * ((B' k).eval t - (B' k).eval 0),
    fun r t => ?_, fun r => by simp,
    fun r t => HasDerivAt.fun_sum fun k _ => (hd k t).const_mul _⟩
  · exact (natDegree_add_le _ _).trans
      (max_le (by simp) (natDegree_sum_mul_C_le _ hA _))
  · rw [hf']
    simp [eval_finsetSum]
  · simp only [hf']
    exact (HasDerivAt.fun_sum fun k _ => ((A k).hasDerivAt r).mul_const _).const_add c

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {P Q : Kernel E 2} {d : ℤ}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- **The linearised flow is homogeneous in the kernel.** -/
theorem flowOperator_smul_kernel (c : ℝ) (P : Kernel E 2) {A O : Series E} (hA : IsInteraction A)
    (hO : ∀ j l, IsDistribution (O j l)) (i m : ℕ) :
    flowOperator (c • P) A O i m = c • flowOperator P A O i m := funext fun w => by
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hw : IsSmoothKernel w
  · simp only [flowOperator, onSmooth_apply _ hw, Pi.add_apply]
    rw [mul_add, seriesCross_smul_kernel c P hA.isDistribution hO]
    congr 1
    rcases i with _ | i
    · simp [hbarShift]
    · exact contract_smul_kernel c P (hO i (2 + m)) w
  · simp [flowOperator, onSmooth_of_not _ hw]

/-- **The derivative of the right hand side** along paths that are combinations with differentiable
weights: the interaction varies through the cross terms, the observable linearly. -/
theorem hasDerivAt_flowOperator (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    {ι κ : Type*} {t : Finset ι}
    {u : Finset κ} {c : ι → ℝ → ℝ} {c' : ι → ℝ} {e : κ → ℝ → ℝ} {e' : κ → ℝ}
    {As : ι → Series E} {Os : κ → Series E} {γ η : ℝ → Series E} {η' : Series E} {i m : ℕ} {s₀ : ℝ}
    (hγ : ∀ s, IsInteraction (γ s)) (hAs : ∀ a ∈ t, IsInteraction (As a))
    (hOs : ∀ b ∈ u, ∀ j l, Os b j l ∈ observableTerms E l univ d)
    (hAt : ∀ s, ∀ q ≤ i, ∀ p ≤ m, ∀ v, IsTestKernel v →
      γ s q (1 + p) v = ∑ a ∈ t, c a s * As a q (1 + p) v)
    (hη : ∀ s j l, η s j l = ∑ b ∈ u, e b s • Os b j l)
    (hη' : ∀ j l, η' j l = ∑ b ∈ u, e' b • Os b j l)
    (hc : ∀ a ∈ t, HasDerivAt (c a) (c' a) s₀) (he : ∀ b ∈ u, HasDerivAt (e b) (e' b) s₀)
    {w : Kernel E m} (hw : IsSmoothKernel w) :
    HasDerivAt (fun s => flowOperator P (γ s) (η s) i m w)
      ((∑ a ∈ t, c' a * seriesCross P (As a) (η s₀) i m w) +
        flowOperator P (γ s₀) η' i m w) s₀ := by
  have hmem : ∀ (x : κ → ℝ) {O : Series E}, (∀ j l, O j l = ∑ b ∈ u, x b • Os b j l) →
      ∀ j l, O j l ∈ observableTerms E l univ d := fun x O h j l => by
    rw [h]
    exact Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (hOs b hb j l)
  have heq : ∀ (x : κ → ℝ) {O : Series E}, (∀ j l, O j l = ∑ b ∈ u, x b • Os b j l) →
      ∀ j l (v : Kernel E l), O j l v = ∑ b ∈ u, x b * Os b j l v := fun x O h j l v => by
    rw [h]; simp [Finset.sum_apply]
  have hval : ∀ (x : κ → ℝ) (O : Series E), (∀ j l, O j l = ∑ b ∈ u, x b • Os b j l) → ∀ s,
      flowOperator P (γ s) O i m w = (∑ b ∈ u, x b * hbarShift (fun _ => contract P) (Os b) i m w) +
        ∑ a ∈ t, ∑ b ∈ u, c a s * x b * seriesCross P (As a) (Os b) i m w := fun x O h s =>
    flowOperator_eq_sum hP hPp (hγ s) hAs (hmem x h) hOs (hAt s)
      (fun j _ l _ v _ => heq x h j l v) hw
  have hcross : ∀ a ∈ t, seriesCross P (As a) (η s₀) i m w =
      ∑ b ∈ u, e b s₀ * seriesCross P (As a) (Os b) i m w := fun a ha => by
    rw [seriesCross_eq_sum hP hPp (t := {()}) (c := fun _ => 1) (As := fun _ => As a) (hAs a ha)
      (fun _ _ => hAs a ha) (hmem (fun b => e b s₀) (hη s₀)) hOs (fun _ _ _ _ _ _ => by simp)
      (fun j _ l _ v _ => heq (fun b => e b s₀) (hη s₀) j l v) hw]
    simp
  simp only [fun s => hval (fun b => e b s) (η s) (hη s) s]
  rw [hval e' η' hη' s₀]
  have h1 := HasDerivAt.fun_sum (u := u) fun b hb =>
    (he b hb).mul_const (hbarShift (fun _ => contract P) (Os b) i m w)
  have h2 := HasDerivAt.fun_sum (u := t) fun a ha => HasDerivAt.fun_sum (u := u) fun b hb =>
    ((hc a ha).mul (he b hb)).mul_const (seriesCross P (As a) (Os b) i m w)
  refine (h1.add h2).congr_deriv ?_
  rw [Finset.sum_congr (s₁ := t) rfl fun a ha => congrArg (c' a * ·) (hcross a ha)]
  simp only [add_mul, Finset.mul_sum, Finset.sum_add_distrib]
  ring_nf

/-- **The transverse flow on a square**: observables that flow in `t` by `P + r Q` from one series
at `t = 0` flow in `r` by `t Q`. -/
theorem hasDerivAt_observableSquare (hP : IsContractionKernel P) (hQ : IsContractionKernel Q)
    {γ η : ℝ → ℝ → Series E} {O : Series E} (hγ : ∀ r t, IsInteraction (γ r t))
    (hdt : ∀ r i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ r t i m w) (hbarShift (fun _ => contract (P + r • Q)) (γ r t) i m w +
        (1 / 2 : ℝ) * seriesCross (P + r • Q) (γ r t) (γ r t) i m w) t)
    (hdr : ∀ t i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ r : ℝ,
      HasDerivAt (fun r => γ r t i m w) (hbarShift (fun _ => contract (t • Q)) (γ r t) i m w +
        (1 / 2 : ℝ) * seriesCross (t • Q) (γ r t) (γ r t) i m w) r)
    (hη : ∀ r t i m, η r t i m ∈ observableTerms E m univ d) (hη0 : ∀ r, η r 0 = O)
    (hdη : ∀ r i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => η r t i m w) (hbarShift (fun _ => contract (P + r • Q)) (η r t) i m w +
        seriesCross (P + r • Q) (γ r t) (η r t) i m w) t)
    (t : ℝ) (i m : ℕ) {w : Kernel E m} (hw : IsTestKernel w) (r : ℝ) :
    HasDerivAt (fun r => η r t i m w) (hbarShift (fun _ => contract (t • Q)) (η r t) i m w +
      seriesCross (t • Q) (γ r t) (η r t) i m w) r := by
  classical
  have hR : ∀ r : ℝ, IsContractionKernel (P + r • Q) := fun r => hP.add (hQ.const_smul r)
  let Good : ℕ → ℕ → ℕ → Prop := fun i m N => ∀ w : Kernel E m, IsTestKernel w →
    (∀ r, ∃ p : ℝ[X], p.natDegree ≤ N ∧ ∀ t, η r t i m w = p.eval t) ∧
    (∀ t, ∃ p : ℝ[X], p.natDegree ≤ N ∧ ∀ r, η r t i m w = p.eval r) ∧
    ∀ r t, HasDerivAt (fun r => η r t i m w)
      (flowOperator (t • Q) (γ r t) (η r t) i m w) r
  suffices ∀ k, ∀ i m, seriesRank (i, m) = k → ∃ N, Good i m N by
    obtain ⟨N, hN⟩ := this _ i m rfl
    simpa only [flowOperator, onSmooth_apply _ hw.1, Pi.add_apply] using (hN w hw).2.2 r t
  clear hw w i m t r
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i m hk
  choose! Nl hNl using fun j l (h : seriesRank (j, l) < seriesRank (i, m)) =>
    ih (seriesRank (j, l)) (hk ▸ h) j l rfl
  choose Ng hNg using exists_natDegree_interactionPath (E := E)
  obtain ⟨Nt, hNt⟩ := exists_natDegree_observablePath (E := E) (i, m)
  set N₀ := (weightIndices (2 * i + m + 1)).sup fun b => max (Nl b.1 b.2) (Ng b)
  have hN₀ : ∀ j l, 2 * j + l ≤ 2 * i + m + 1 → max (Nl j l) (Ng (j, l)) ≤ N₀ := fun j l h =>
    Finset.le_sup (f := fun b : ℕ × ℕ => max (Nl b.1 b.2) (Ng b))
      (mem_weightIndices (b := (j, l)) h)
  have hweight : ∀ j l, seriesRank (j, l) < seriesRank (i, m) → 2 * j + l ≤ 2 * i + m + 1 :=
    fun j l h => by rcases seriesRank_lt_iff.1 h with h | h <;> simp only at h <;> omega
  let L : ℕ → ℝ[X] := Lagrange.basis (range (N₀ + 1)) fun a : ℕ => (a : ℝ)
  let K : Finset (ℕ × ℕ) := range (N₀ + 1) ×ˢ range (N₀ + 1)
  let ℓ : ℕ × ℕ → ℝ → ℝ → ℝ := fun k r t => (L k.1).eval r * (L k.2).eval t
  let ℓr : ℕ × ℕ → ℝ → ℝ → ℝ := fun k r t => (derivative (L k.1)).eval r * (L k.2).eval t
  let ℓt : ℕ × ℕ → ℝ → ℝ → ℝ := fun k r t => (L k.1).eval r * (derivative (L k.2)).eval t
  have hℓr : ∀ k r t, HasDerivAt (fun r => ℓ k r t) (ℓr k r t) r := fun k r t =>
    ((L k.1).hasDerivAt r).mul_const _
  have hℓt : ∀ k r t, HasDerivAt (ℓ k r) (ℓt k r t) t := fun k r t =>
    ((L k.2).hasDerivAt t).const_mul _
  -- the interactions
  have hγrep : ∀ r t, ∀ q ≤ i, ∀ p ≤ m, ∀ v, IsTestKernel v →
      γ r t q (1 + p) v = ∑ k ∈ K, ℓ k r t * γ k.1 k.2 q (1 + p) v := fun r t q hq p hp v hv =>
    have hle : Ng (q, 1 + p) ≤ N₀ := (le_max_right _ _).trans (hN₀ q (1 + p) (by omega))
    eq_sum_basis_square (f := fun r t => γ r t q (1 + p) v)
      (fun r => let ⟨f, hf, he⟩ := hNg (q, 1 + p) _ (γ r) (hR r) (hγ r) (hdt r) v hv;
        ⟨f, hf.trans hle, he⟩)
      (fun t =>
        have h := hNg (q, 1 + p) _ (fun r => γ r t) (hQ.const_smul t) (fun r => hγ r t) (hdr t) v hv
        ⟨h.choose, h.choose_spec.1.trans hle, h.choose_spec.2⟩) r t
  -- the observables below the rank
  let Os : ℕ × ℕ → Series E := fun k j l =>
    if seriesRank (j, l) < seriesRank (i, m) then η k.1 k.2 j l else 0
  have hOs : ∀ k j l, Os k j l ∈ observableTerms E l univ d := fun k j l => by
    by_cases h : seriesRank (j, l) < seriesRank (i, m) <;> simp [Os, h, hη]
  let cut : Series E → Series E := fun S j l =>
    if seriesRank (j, l) < seriesRank (i, m) then S j l else 0
  have hcut : ∀ {S : Series E}, (∀ j l, S j l ∈ observableTerms E l univ d) →
      ∀ j l, cut S j l ∈ observableTerms E l univ d := fun hS j l => by
    by_cases h : seriesRank (j, l) < seriesRank (i, m) <;> simp [cut, h, hS]
  have hop : ∀ (R : Kernel E 2) r t (S : Series E),
      flowOperator R (γ r t) (cut S) i m = flowOperator R (γ r t) S i m := fun R r t S =>
    flowOperator_congr (hγ r t) fun j l h => if_pos h
  have hext : ∀ {l : ℕ} {F G : Functional E l}, F ∈ observableTerms E l univ d →
      G ∈ observableTerms E l univ d → (∀ v, IsTestKernel v → F v = G v) → F = G :=
    fun hF hG h => hF.1.ext_testKernel hG.1 hF.2.1.isCompact_distSupport
      hG.2.1.isCompact_distSupport h
  have hcomb : ∀ (x : ℕ × ℕ → ℝ) j l,
      ∑ k ∈ K, x k • Os k j l ∈ observableTerms E l univ d := fun x j l =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hOs k j l)
  have hzero : ∀ (x : ℕ × ℕ → ℝ) j l, ¬seriesRank (j, l) < seriesRank (i, m) →
      ∑ k ∈ K, x k • Os k j l = 0 := fun x j l h => by simp [Os, h]
  have hηrep : ∀ r t j l, cut (η r t) j l = ∑ k ∈ K, ℓ k r t • Os k j l := fun r t j l => by
    by_cases h : seriesRank (j, l) < seriesRank (i, m)
    · refine hext (hcut (hη r t) j l) (hcomb _ j l) fun v hv => ?_
      have hle : Nl j l ≤ N₀ := (le_max_left _ _).trans (hN₀ j l (hweight j l h))
      simp only [cut, Os, if_pos h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact eq_sum_basis_square (f := fun r t => η r t j l v)
        (fun r => let ⟨f, hf, he⟩ := (hNl j l h v hv).1 r
          ⟨f, hf.trans hle, he⟩)
        (fun t => let ⟨f, hf, he⟩ := (hNl j l h v hv).2.1 t
          ⟨f, hf.trans hle, he⟩) r t
    · rw [hzero _ j l h]
      exact if_neg h
  have hηt : ∀ r t j l, cut (flowOperator (P + r • Q) (γ r t) (η r t)) j l =
      ∑ k ∈ K, ℓt k r t • Os k j l := fun r t j l => by
    by_cases h : seriesRank (j, l) < seriesRank (i, m)
    · refine hext (hcut (flowOperator_mem (hR r) (hγ r t) (hη r t)) j l) (hcomb _ j l)
        fun v hv => ?_
      have h1 : HasDerivAt (fun t => cut (η r t) j l v)
          (flowOperator (P + r • Q) (γ r t) (η r t) j l v) t := by
        simp only [cut, if_pos h, flowOperator, onSmooth_apply _ hv.1, Pi.add_apply]
        exact hdη r j l v hv t
      simp only [hηrep, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [show cut (flowOperator (P + r • Q) (γ r t) (η r t)) j l =
        flowOperator (P + r • Q) (γ r t) (η r t) j l from if_pos h]
      exact h1.unique (HasDerivAt.fun_sum fun k _ => (hℓt k r t).mul_const _)
    · rw [hzero _ j l h]
      exact if_neg h
  have hηr : ∀ r t j l, cut (flowOperator (t • Q) (γ r t) (η r t)) j l =
      ∑ k ∈ K, ℓr k r t • Os k j l := fun r t j l => by
    by_cases h : seriesRank (j, l) < seriesRank (i, m)
    · refine hext (hcut (flowOperator_mem (hQ.const_smul t) (hγ r t) (hη r t)) j l) (hcomb _ j l)
        fun v hv => ?_
      have h1 : HasDerivAt (fun r => cut (η r t) j l v)
          (flowOperator (t • Q) (γ r t) (η r t) j l v) r := by
        simp only [cut, if_pos h]
        exact (hNl j l h v hv).2.2 r t
      simp only [hηrep, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [show cut (flowOperator (t • Q) (γ r t) (η r t)) j l =
        flowOperator (t • Q) (γ r t) (η r t) j l from if_pos h]
      exact h1.unique (HasDerivAt.fun_sum fun k _ => (hℓr k r t).mul_const _)
    · rw [hzero _ j l h]
      exact if_neg h
  -- the right hand side, and its derivatives
  have hexp : ∀ {R : Kernel E 2}, IsContractionKernel R → ∀ r t (v : Kernel E m), IsSmoothKernel v →
      flowOperator R (γ r t) (η r t) i m v =
        (∑ k ∈ K, ℓ k r t * hbarShift (fun _ => contract R) (Os k) i m v) +
          ∑ a ∈ K, ∑ b ∈ K, ℓ a r t * ℓ b r t *
            seriesCross R (γ a.1 a.2) (Os b) i m v := fun hS r t v hv => by
    rw [← hop _ r t (η r t), flowOperator_eq_sum hS.isSmoothKernel hS.isProper (t := K)
      (c := fun k => ℓ k r t)
      (As := fun k => γ k.1 k.2) (u := K) (e := fun k => ℓ k r t) (Os := Os) (hγ r t)
      (fun k _ => hγ k.1 k.2)
      (hcut (hη r t)) (fun k _ => hOs k) (hγrep r t)
      (fun j _ l _ s _ => by rw [hηrep]; simp [Finset.sum_apply]) hv]
  refine ⟨max Nt (2 * N₀ + 1), fun w hw => ?_⟩
  have hkernel : ∀ r t, flowOperator (P + r • Q) (γ r t) (η r t) i m w =
      flowOperator P (γ r t) (η r t) i m w + r * flowOperator Q (γ r t) (η r t) i m w :=
    fun r t => by
      rw [flowOperator_add_kernel hP.isSmoothKernel hP.isProper
        (hQ.const_smul r).isSmoothKernel (hQ.const_smul r).isProper (hγ r t) (hη r t), Pi.add_apply,
        flowOperator_smul_kernel r Q (hγ r t) (fun j l => (hη r t j l).1), Pi.smul_apply,
        smul_eq_mul]
  let hb : Kernel E 2 → ℕ × ℕ → ℝ := fun R k => hbarShift (fun _ => contract R) (Os k) i m w
  let cr : Kernel E 2 → (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun R k =>
    seriesCross R (γ k.1.1 k.1.2) (Os k.2) i m w
  let A : (ℕ × ℕ) ⊕ (ℕ × ℕ) × (ℕ × ℕ) → ℝ[X] := Sum.elim
    (fun k => L k.1 * (C (hb P k) + X * C (hb Q k)))
    fun k => L k.1.1 * L k.2.1 * (C (cr P k) + X * C (cr Q k))
  let B : (ℕ × ℕ) ⊕ (ℕ × ℕ) × (ℕ × ℕ) → ℝ[X] :=
    Sum.elim (fun k => L k.2) fun k => L k.1.2 * L k.2.2
  let S : Finset ((ℕ × ℕ) ⊕ (ℕ × ℕ) × (ℕ × ℕ)) := K.disjSum (K ×ˢ K)
  have hrhs : ∀ r t, flowOperator (P + r • Q) (γ r t) (η r t) i m w =
      ∑ k ∈ S, (A k).eval r * (B k).eval t := fun r t => by
    rw [hkernel, hexp hP r t w hw.1, hexp hQ r t w hw.1, Finset.sum_disjSum,
      Finset.sum_product (s := K) (t := K), mul_add, Finset.mul_sum, Finset.mul_sum,
      add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_)
      (Finset.sum_congr rfl fun k _ => ?_)
    · simp only [A, B, ℓ, hb, Sum.elim_inl, eval_mul, eval_add, eval_C, eval_X]
      ring
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k' _ => ?_
      simp only [A, B, ℓ, cr, Sum.elim_inr, eval_mul, eval_add, eval_C, eval_X]
      ring
  have hdegA : ∀ k ∈ S, (A k).natDegree ≤ 2 * N₀ + 1 := fun k hk => by
    have hlin : ∀ x y : ℝ, (C x + X * C y).natDegree ≤ 1 := fun x y =>
      (natDegree_add_le _ _).trans (max_le (by simp)
        ((natDegree_mul_C_le _ _).trans natDegree_X_le))
    simp only [S, Finset.mem_disjSum, Finset.mem_product, K] at hk
    rcases hk with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · refine natDegree_mul_le.trans ?_
      have := natDegree_basis_range_le hk.1
      have := hlin (hb P k) (hb Q k)
      simp only [L]
      omega
    · refine natDegree_mul_le.trans ?_
      have := hlin (cr P k) (cr Q k)
      have h1 := natDegree_basis_range_le hk.1.1
      have h2 := natDegree_basis_range_le hk.2.1
      have h12 := natDegree_mul_le (p := L k.1.1) (q := L k.2.1)
      simp only [L] at h12 ⊢
      omega
  have hdw : ∀ r t, HasDerivAt (fun t => η r t i m w)
      (∑ k ∈ S, (A k).eval r * (B k).eval t) t := fun r t => by
    rw [← hrhs]
    simpa only [flowOperator, onSmooth_apply _ hw.1, Pi.add_apply] using hdη r i m w hw t
  obtain ⟨hpr, D, hD, hD0, hdD⟩ := exists_hasDerivAt_square S hdegA
    (f := fun r t => η r t i m w) (c := O i m w) (fun r => by rw [hη0]) hdw
  have hpt : ∀ r, ∃ p : ℝ[X], p.natDegree ≤ max Nt (2 * N₀ + 1) ∧
      ∀ t, η r t i m w = p.eval t := fun r =>
    have h := hNt _ (γ r) (η r) (hR r) (hγ r) (hdt r)
      (fun t j l => ⟨(hη r t j l).1, (hη r t j l).2.1⟩) (hdη r) w hw
    ⟨h.choose, h.choose_spec.1.trans (le_max_left _ _), h.choose_spec.2⟩
  refine ⟨hpt,
    fun t => let ⟨f, hf, he⟩ := hpr t
    ⟨f, hf.trans (le_max_right _ _), he⟩, fun r t => (hD r t).congr_deriv ?_⟩
  -- the two derivatives in the time agree
  have key : ∀ s, HasDerivAt (fun t => t * flowOperator Q (γ r t) (η r t) i m w)
      (∑ k ∈ S, (derivative (A k)).eval r * (B k).eval s) s := fun s => by
    have hT := hasDerivAt_flowOperator hQ.isSmoothKernel hQ.isProper (s₀ := s) (γ := γ r)
      (η := fun t => cut (η r t))
      (η' := cut (flowOperator (P + r • Q) (γ r s) (η r s))) (c := fun k t => ℓ k r t)
      (e := fun k t => ℓ k r t) (hγ r) (fun k _ => hγ k.1 k.2) (fun k _ => hOs k)
      (fun t => hγrep r t) (fun t => hηrep r t) (hηt r s) (fun k _ => hℓt k r s)
      (fun k _ => hℓt k r s) hw.1
    have hRd := hasDerivAt_flowOperator (hR r).isSmoothKernel (hR r).isProper
      (s₀ := r) (γ := fun r => γ r s)
      (η := fun r => cut (η r s)) (η' := cut (flowOperator (s • Q) (γ r s) (η r s)))
      (c := fun k r => ℓ k r s) (e := fun k r => ℓ k r s) (fun r => hγ r s)
      (fun k _ => hγ k.1 k.2) (fun k _ => hOs k) (fun r' => hγrep r' s) (fun r' => hηrep r' s)
      (hηr r s) (fun k _ => hℓr k r s) (fun k _ => hℓr k r s) hw.1
    have hQd := hasDerivAt_flowOperator hQ.isSmoothKernel hQ.isProper (s₀ := r)
      (γ := fun r => γ r s)
      (η := fun r => cut (η r s)) (η' := cut (flowOperator (s • Q) (γ r s) (η r s)))
      (c := fun k r => ℓ k r s) (e := fun k r => ℓ k r s) (fun r => hγ r s)
      (fun k _ => hγ k.1 k.2) (fun k _ => hOs k) (fun r' => hγrep r' s) (fun r' => hηrep r' s)
      (hηr r s) (fun k _ => hℓr k r s) (fun k _ => hℓr k r s) hw.1
    simp only [hop] at hT hRd hQd
    have hsum : HasDerivAt (fun r' => ∑ k ∈ S, (A k).eval r' * (B k).eval s)
        (∑ k ∈ S, (derivative (A k)).eval r * (B k).eval s) r :=
      HasDerivAt.fun_sum fun k _ => ((A k).hasDerivAt r).mul_const _
    have hlin := hRd.add (((hasDerivAt_id r).sub_const r).mul hQd)
    have hsplit : ∀ r', (∑ k ∈ S, (A k).eval r' * (B k).eval s) =
        flowOperator (P + r • Q) (γ r' s) (η r' s) i m w +
          (r' - r) * flowOperator Q (γ r' s) (η r' s) i m w := fun r' => by
      rw [← hrhs, hkernel, flowOperator_add_kernel hP.isSmoothKernel hP.isProper
        (hQ.const_smul r).isSmoothKernel (hQ.const_smul r).isProper (hγ r' s) (hη r' s),
        Pi.add_apply, flowOperator_smul_kernel r Q (hγ r' s) (fun j l => (hη r' s j l).1),
        Pi.smul_apply, smul_eq_mul]
      ring
    simp only [hsplit] at hsum
    have e := hsum.unique hlin
    refine ((hasDerivAt_id s).mul hT).congr_deriv ?_
    rw [e]
    simp only [id, sub_self, zero_mul, add_zero, one_mul]
    -- the mixed derivatives
    have hX : ∀ {R : Kernel E 2} {c' : ℕ × ℕ → ℝ} {x : ℝ → Series E} {x₀ : ℝ}
        (_ : ∀ j l, 0 < l → ∀ v : Kernel E l, IsTestKernel v →
          HasDerivAt (fun y => x y j l v) (flowField R (x x₀) j l v) x₀)
        {c : ℕ × ℕ → ℝ → ℝ} (_ : ∀ k, HasDerivAt (c k) (c' k) x₀)
        (_ : ∀ y, ∀ q ≤ i, ∀ p ≤ m, ∀ v, IsTestKernel v →
          x y q (1 + p) v = ∑ k ∈ K, c k y * γ k.1 k.2 q (1 + p) v),
        ∀ j ≤ i, ∀ l, 0 < l → l ≤ m + 1 → ∀ v, IsTestKernel v →
          flowField R (x x₀) j l v = ∑ k ∈ K, c' k * γ k.1 k.2 j l v := by
      intro R c' x x₀ hx c hc hrep j hj l hl hlm v hv
      obtain ⟨p, rfl⟩ : ∃ p, l = 1 + p := ⟨l - 1, by omega⟩
      have h1 := hx j (1 + p) hl v hv
      simp only [fun y => hrep y j hj p (by omega) v hv] at h1
      exact h1.unique (HasDerivAt.fun_sum fun k _ => (hc k).mul_const _)
    have hmix := mixed_derivative_flowOperator (hQ.const_smul s) (hR r) (hγ r s)
      (hcut (hη r s)) (t := K) (u := K) (B := fun k => γ k.1 k.2) (B' := fun k => γ k.1 k.2)
      (i := i) (m := m)
      (hX (x := fun y => γ y s) (fun j l hl v hv => by
        simpa only [flowField, onSmooth_apply _ hv.1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          using hdr s j l hl v hv r) (c := fun k y => ℓ k y s) (fun k => hℓr k r s)
        (fun y => hγrep y s))
      (hX (x := fun y => γ r y) (fun j l hl v hv => by
        simpa only [flowField, onSmooth_apply _ hv.1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          using hdt r j l hl v hv s) (c := fun k y => ℓ k r y) (fun k => hℓt k r s)
        (fun y => hγrep r y)) hw
    have hcutop : ∀ (R₁ R₂ : Kernel E 2),
        flowOperator R₁ (γ r s) (flowOperator R₂ (γ r s) (cut (η r s))) i m =
          flowOperator R₁ (γ r s) (flowOperator R₂ (γ r s) (η r s)) i m := fun R₁ R₂ =>
      flowOperator_congr (hγ r s) fun j l h =>
        flowOperator_congr (hγ r s) fun j' l' h' => if_pos (h'.trans h)
    rw [hcutop, hcutop] at hmix
    have hs : ∀ k : ℕ × ℕ, seriesCross (s • Q) (γ k.1 k.2) (cut (η r s)) i m w =
        s * seriesCross Q (γ k.1 k.2) (cut (η r s)) i m w := fun k =>
      seriesCross_smul_kernel s Q (hγ _ _).isDistribution (fun j l => (hcut (hη r s) j l).1) i m w
    rw [flowOperator_smul_kernel s Q (hγ r s) fun j l =>
      (flowOperator_mem (hR r) (hγ r s) (hη r s) j l).1, Pi.smul_apply, smul_eq_mul] at hmix
    simp only [hs, mul_left_comm _ s, ← Finset.mul_sum] at hmix
    linear_combination -hmix
  rw [flowOperator_smul_kernel t Q (hγ r t) fun j l => (hη r t j l).1, Pi.smul_apply, smul_eq_mul]
  exact eq_of_hasDerivAt_eq (g := fun t => t * flowOperator Q (γ r t) (η r t) i m w) (hdD r) key
    (by simp [hD0]) t

end BVTheory
