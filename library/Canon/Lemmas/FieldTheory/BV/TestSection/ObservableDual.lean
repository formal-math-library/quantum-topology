/-
Classical observables are the elements of the completed symmetric algebra on the dual of the fields.
-/
import Canon.FieldTheory.BV.ClassicalTheory
import Canon.Lemmas.FieldTheory.BV.Product
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Vanishing
import Canon.Lemmas.FieldTheory.BV.TestSection.CompactDual

/-!
# Classical observables and the dual of the fields

The classical observables of degree `d` on an open set `U` are the sequences of continuous linear
forms on the smooth sections of `E^{⊠ k}` over `U^k`, one for every `k`, that are graded symmetric
and of degree `d`.  These sequences are the elements of degree `d` in the completed symmetric
algebra on the continuous dual of the fields over `U`.

## Main results

* `BVTheory.exists_equiv_isClassicalObservable`
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

open OpenSection

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {k : ℕ} {U : Set M}

/-- A continuous linear form on the smooth sections of `E^{⊠ k}` over `U^k` is **graded symmetric**
if it takes the same value on a section and on its permutations with their Koszul signs. -/
def IsSymmetricForm (T : OpenSection E k (univ.pi fun _ => U) →L[ℝ] ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin k)) s s', toKernel s' = reindex π (toKernel s) → T s' = T s

/-- A continuous linear form on the smooth sections of `E^{⊠ k}` over `U^k` has **degree** `d` if it
vanishes on the sections without components in total degree `-d`. -/
def IsFormOfDegree (T : OpenSection E k (univ.pi fun _ => U) →L[ℝ] ℝ) (d : ℤ) : Prop :=
  ∀ s, (∀ x α, E.wordDegree α + d = 0 → toKernel s x α = 0) → T s = 0

section Transfer

variable {F : Functional E k} {T : OpenSection E k (univ.pi fun _ => U) →L[ℝ] ℝ}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The value of the linear form of a functional at the restriction of a test kernel. -/
theorem IsDistribution.apply_restrict (hU : IsOpen U) (hF : IsDistribution F)
    (hFU : HasCompactSupportIn F U) (hT : ∀ s t, IsSmoothKernel t →
      t =ᶠ[𝓝ˢ (distSupport F)] toKernel s → T s = F t) {t : Kernel E k} (ht : IsTestKernel t) :
    T (restrict _ ht.toTestSection) = F t :=
  (hT _ _ ht.projectKernel.1 (eventuallyEq_restrict (isOpen_set_pi finite_univ fun _ _ => hU)
    (hasCompactSupportIn_iff.1 hFU).2 ht.toTestSection)).trans
      (hF.isTestFunctional.apply_projectKernel t ht)

/-- Every section is a test section near the `k`-th power of a compact set. -/
theorem OpenSection.exists_testSection (hU : IsOpen U) {C : Set M} (hC : IsCompact C) (hCU : C ⊆ U)
    (s : OpenSection E k (univ.pi fun _ => U)) : ∃ t : TestSection E k,
      TestSection.toKernel t =ᶠ[𝓝ˢ (univ.pi fun _ => C)] toKernel s ∧
        ∀ x α, toKernel s x α = 0 → TestSection.toKernel t x α = 0 := by
  have hV : IsOpen (univ.pi fun _ : Fin k => U) := isOpen_set_pi finite_univ fun _ _ => hU
  obtain ⟨χ, hχ, hχc, hχV, h1⟩ := exists_pow_cutoff (n := n)
    (isCompact_univ_pi fun _ : Fin k => hC) hV (pi_mono fun _ _ => hCU)
  refine ⟨cutoff hV hχ hχc hχV s, eventuallyEq_cutoff hV hχ hχc hχV h1 s, fun x α h => ?_⟩
  rw [toKernel_cutoff]
  exact mul_eq_zero_of_right _ h

theorem isSymmetric_iff_isSymmetricForm (hU : IsOpen U) (hF : IsDistribution F)
    (hFU : HasCompactSupportIn F U) (hT : ∀ s t, IsSmoothKernel t →
      t =ᶠ[𝓝ˢ (distSupport F)] toKernel s → T s = F t) : IsSymmetric F ↔ IsSymmetricForm T := by
  constructor
  · intro h π s s' hs
    obtain ⟨C, hCU, hC, hFC⟩ := hFU
    obtain ⟨t, ht, -⟩ := s.exists_testSection hU hC hCU
    have hπ : Tendsto (fun x : Fin k → M => x ∘ π) (𝓝ˢ (univ.pi fun _ => C))
        (𝓝ˢ (univ.pi fun _ => C)) :=
      (continuous_pi fun i => continuous_apply (π i)).tendsto_nhdsSet fun x hx i _ => hx (π i) trivial
    rw [hT s _ t.isTestKernel.1 (ht.filter_mono (nhdsSet_mono hFC)), ← h π _ t.isTestKernel]
    refine hT s' _ (t.isTestKernel.1.reindex π) (Eventually.filter_mono (nhdsSet_mono hFC) ?_)
    filter_upwards [hπ.eventually ht] with x hx
    rw [hs]
    funext α
    exact congrArg (koszulSign π α * ·) (congrFun hx (α ∘ π))
  · intro h π t ht
    have ht' : IsTestKernel (reindex π t) :=
      ⟨ht.1.reindex π, (ht.2.image (f := fun y : Fin k → M => y ∘ (π⁻¹ : Equiv.Perm _))
        (continuous_pi fun i => continuous_apply _)).of_isClosed_subset (isClosed_tsupport _)
          fun x hx => ⟨x ∘ π, tsupport_reindex_subset π t hx, funext fun i => by simp⟩⟩
    rw [← hF.apply_restrict hU hFU hT ht, ← hF.apply_restrict hU hFU hT ht']
    refine h π _ _ ?_
    funext x α
    by_cases hx : x ∈ univ.pi fun _ : Fin k => U
    · have hx' : x ∘ π ∈ univ.pi fun _ : Fin k => U := fun i _ => hx (π i) trivial
      rw [reindex, toKernel_restrict _ hx, toKernel_restrict _ hx']
      exact congrFun (congrFun (projectKernel_reindex π t) x) α
    · have hx' : x ∘ π ∉ univ.pi fun _ : Fin k => U := fun h => hx fun i _ => by
        simpa using h (π⁻¹ i) trivial
      rw [reindex, toKernel_eq_zero _ hx, toKernel_eq_zero _ hx']
      simp

theorem isOfDegree_iff_isFormOfDegree (hU : IsOpen U) (hF : IsDistribution F)
    (hFU : HasCompactSupportIn F U) (hT : ∀ s t, IsSmoothKernel t →
      t =ᶠ[𝓝ˢ (distSupport F)] toKernel s → T s = F t) (d : ℤ) :
    IsOfDegree F d ↔ IsFormOfDegree T d := by
  constructor
  · intro h s hs
    obtain ⟨C, hCU, hC, hFC⟩ := hFU
    obtain ⟨t, ht, ht0⟩ := s.exists_testSection hU hC hCU
    rw [hT s _ t.isTestKernel.1 (ht.filter_mono (nhdsSet_mono hFC))]
    exact h _ t.isTestKernel fun x α hα => ht0 x α (hs x α hα)
  · intro h t ht h0
    rw [← hF.apply_restrict hU hFU hT ht]
    refine h _ fun x α hα => ?_
    by_cases hx : x ∈ univ.pi fun _ : Fin k => U
    · rw [toKernel_restrict _ hx]
      refine Finset.sum_eq_zero fun β _ => ?_
      by_cases hp : ∀ i, E.degree (α i) = E.degree (β i)
      · rw [h0 x β, mul_zero]
        rw [← hα]
        exact congrArg (· + d) (Finset.sum_congr rfl fun i _ => (hp i).symm)
      · obtain ⟨i, hi⟩ := not_forall.1 hp
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (E.proj_eq_zero _ _ _ hi), zero_mul]
    · rw [toKernel_eq_zero _ hx, Pi.zero_apply]

end Transfer

/-- **Classical observables** of degree `d` on `U` are the sequences of continuous linear forms on
the smooth sections of `E^{⊠ k}` over `U^k` that are graded symmetric and of degree `d`. -/
theorem exists_equiv_isClassicalObservable (E : FieldBundle n M) (hU : IsOpen U) (d : ℤ) :
    ∃ e : {O : Jet E // IsClassicalObservable U d O} ≃
        {T : ∀ k, OpenSection E k (univ.pi fun _ => U) →L[ℝ] ℝ //
          ∀ k, IsSymmetricForm (T k) ∧ IsFormOfDegree (T k) d},
      ∀ O k s t, IsSmoothKernel t → t =ᶠ[𝓝ˢ (distSupport (O.1 k))] toKernel s →
        (e O).1 k s = O.1 k t := by
  choose e he using fun k => exists_equiv_openSection_dual E k hU
  have hs (k F) := isSymmetric_iff_isSymmetricForm hU F.2.1 F.2.2 (he k F)
  have hd (k F) := isOfDegree_iff_isFormOfDegree hU F.2.1 F.2.2 (he k F) d
  let f : {O : Jet E // IsClassicalObservable U d O} →
      {T : ∀ k, OpenSection E k (univ.pi fun _ => U) →L[ℝ] ℝ //
        ∀ k, IsSymmetricForm (T k) ∧ IsFormOfDegree (T k) d} := fun O =>
    ⟨fun k => e k ⟨O.1 k, O.2.isDistribution k, O.2.hasCompactSupportIn k⟩,
      fun k => ⟨(hs k _).1 (O.2.isSymmetric k), (hd k _).1 (O.2.isOfDegree k)⟩⟩
  refine ⟨Equiv.ofBijective f ⟨fun O O' h => ?_, fun T => ?_⟩,
    fun O k => he k ⟨O.1 k, O.2.isDistribution k, O.2.hasCompactSupportIn k⟩⟩
  · refine Subtype.ext (funext fun k => ?_)
    exact congrArg Subtype.val ((e k).injective (congrFun (congrArg Subtype.val h) k))
  · have h (k) : e k ((e k).symm (T.1 k)) = T.1 k := (e k).apply_symm_apply _
    refine ⟨⟨fun k => ((e k).symm (T.1 k)).1, fun k => ((e k).symm (T.1 k)).2.1,
      fun k => (hs k _).2 ?_, fun k => (hd k _).2 ?_, fun k => ((e k).symm (T.1 k)).2.2⟩, ?_⟩
    · rw [h]
      exact (T.2 k).1
    · rw [h]
      exact (T.2 k).2
    · exact Subtype.ext (funext h)

end BVTheory
