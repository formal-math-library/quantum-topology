/-
Test kernels on which contractions and cross terms vanish.
-/
import Canon.FieldTheory.BV.Functional
import Canon.Lemmas.FieldTheory.BV.Localisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Insert

/-!
# Vanishing of contractions

A functional vanishes on every array whose support avoids its own, whether it is admissible or
not.  So a contraction or a cross term vanishes on an array that avoids the points which the
supports of the functionals and of the kernel allow; neither smoothness of the kernel nor
properness of a support enters.

## Main results

* `BVTheory.contract_eq_zero`: contractions.
* `BVTheory.crossContract_eq_zero`: cross terms, the first functional inside an open set.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m : ℕ}

/-- A functional vanishes on every array whose support avoids its own. -/
theorem IsDistribution.apply_eq_zero_of_disjoint {F : Functional E k} (hF : IsDistribution F)
    {s : Kernel E k} (h : Disjoint (tsupport s) (distSupport F)) : F s = 0 := by
  by_cases hs : IsAdmissible F s
  · exact hF.apply_of_disjoint s hs h
  · exact hF.apply_of_not_isAdmissible s hs

/-- The support of an array whose length is changed by an equality. -/
theorem tsupport_castKernel_subset (h : k = l) (s : Kernel E k) :
    tsupport (castKernel h s) ⊆ {x | x ∘ Fin.cast h ∈ tsupport s} := by
  refine closure_minimal (fun x hx => subset_closure fun h0 => hx ?_)
    ((isClosed_tsupport s).preimage (continuous_pi fun j => continuous_apply (Fin.cast h j)))
  funext α
  simp [castKernel, h0]

/-- The support of an array with permuted factors. -/
theorem tsupport_reindex_subset (π : Equiv.Perm (Fin k)) (s : Kernel E k) :
    tsupport (reindex π s) ⊆ {x | x ∘ π ∈ tsupport s} := by
  refine closure_minimal (fun x hx => subset_closure fun h0 => hx ?_)
    ((isClosed_tsupport s).preimage (continuous_pi fun j => continuous_apply (π j)))
  funext α
  simp [reindex, h0]

/-- A contraction vanishes on arrays that avoid the rests of the points of the support whose first
two places lie in the support of the kernel. -/
theorem contract_eq_zero {F : Functional E (2 + m)} (hF : IsDistribution F) (P : Kernel E 2)
    {w : Kernel E m}
    (h : ∀ x ∈ distSupport F, x ∘ Fin.castAdd m ∈ tsupport P → x ∘ Fin.natAdd 2 ∉ tsupport w) :
    contract P F w = 0 := by
  rw [contract, hF.apply_eq_zero_of_disjoint (Set.disjoint_left.2 fun x hx hxF =>
    h x hxF (tsupport_insertKernel_subset P w hx).1 (tsupport_insertKernel_subset P w hx).2),
    mul_zero]

/-- A tensor product vanishes on arrays that avoid the products of an open set around the first
support with the second support. -/
theorem tensor_eq_zero {F : Functional E k} {G : Functional E l} (hF : IsDistribution F)
    (hG : IsDistribution G) {O : Set (Fin k → M)} (hO : IsOpen O) (hFO : distSupport F ⊆ O)
    {s : Kernel E (k + l)}
    (h : ∀ x ∈ O, ∀ y ∈ distSupport G, Fin.append x y ∉ tsupport s) : tensor F G s = 0 := by
  refine hF.apply_eq_zero_of_disjoint (Set.disjoint_left.2 fun x hx hxF => ?_)
  refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
  filter_upwards [hO.mem_nhds (hFO hxF)] with x' hx'
  funext α
  refine hG.apply_eq_zero_of_disjoint (Set.disjoint_left.2 fun y hy hyG => h x' hx' y hyG ?_)
  have hc : IsClosed {y : Fin l → M | Fin.append x' y ∈ tsupport s} :=
    (isClosed_tsupport s).preimage (continuous_pi fun j => Fin.addCases
      (fun i => by simpa using continuous_const) (fun i => by simpa using continuous_apply i) j)
  refine closure_minimal (fun z hz => ?_) hc hy
  show Fin.append x' z ∈ tsupport s
  refine subset_closure fun h0 => hz ?_
  funext β
  simp [h0]

/-- A cross term vanishes on arrays none of whose support points has all coordinates among those
of two points linked by the kernel, one in an open set around the first support and one in the
second support. -/
theorem crossContract_eq_zero {F : Functional E (1 + k)} {G : Functional E (1 + l)}
    (hF : IsDistribution F) (hG : IsDistribution G) (K : Kernel E 2)
    {O : Set (Fin (1 + k) → M)} (hO : IsOpen O) (hFO : distSupport F ⊆ O)
    {w : Kernel E (k + l)}
    (h : ∀ x ∈ O, ∀ y ∈ distSupport G, ∀ i j,
      (![x i, y j] ∈ tsupport K ∨ ![y j, x i] ∈ tsupport K) →
        ∀ z ∈ tsupport w, ¬∀ p, z p ∈ Set.range x ∪ Set.range y) :
    crossContract K F G w = 0 := by
  rw [crossContract, Finset.sum_eq_zero fun π hπ => ?_, mul_zero]
  simp only [Finset.mem_filter] at hπ
  refine tensor_eq_zero hF hG hO hFO fun x hx y hy hxy => ?_
  have hc := tsupport_castKernel_subset _ _ (tsupport_reindex_subset π _ hxy)
  obtain ⟨hK, hw⟩ := tsupport_insertKernel_subset K w hc
  have hmem : ∀ q : Fin (1 + k + (1 + l)),
      ((q : ℕ) < 1 + k → ∃ i, Fin.append x y q = x i) ∧
      (¬(q : ℕ) < 1 + k → ∃ j, Fin.append x y q = y j) := by
    intro q
    refine Fin.addCases (fun i => ?_) (fun j => ?_) q
    · exact ⟨fun _ => ⟨i, Fin.append_left x y i⟩, fun hn => absurd (by simp) hn⟩
    · exact ⟨fun hn => absurd hn (by simp), fun _ => ⟨j, Fin.append_right x y j⟩⟩
  have hlink : ![Fin.append x y (π ⟨0, by omega⟩), Fin.append x y (π ⟨1, by omega⟩)] ∈
      tsupport K := by
    convert hK using 1
    funext a
    fin_cases a <;> rfl
  have hz : ∀ q : Fin (k + l), (((Fin.append x y ∘ π) ∘ Fin.cast (by omega)) ∘ Fin.natAdd 2) q ∈
      Set.range x ∪ Set.range y := by
    intro q
    simp only [Function.comp_apply]
    by_cases hq : (π (Fin.cast (by omega) (Fin.natAdd 2 q)) : ℕ) < 1 + k
    · obtain ⟨i, hi⟩ := (hmem _).1 hq
      exact Or.inl ⟨i, hi.symm⟩
    · obtain ⟨j, hj⟩ := (hmem _).2 hq
      exact Or.inr ⟨j, hj.symm⟩
  by_cases h0 : (π ⟨0, by omega⟩ : ℕ) < 1 + k
  · have h1 : ¬(π ⟨1, by omega⟩ : ℕ) < 1 + k := fun h1 => hπ.2 ⟨fun _ => h1, fun _ => h0⟩
    obtain ⟨i, hi⟩ := (hmem _).1 h0
    obtain ⟨j, hj⟩ := (hmem _).2 h1
    exact h x hx y hy i j (Or.inl (hi ▸ hj ▸ hlink)) _ hw hz
  · have h1 : (π ⟨1, by omega⟩ : ℕ) < 1 + k := by
      by_contra h1
      exact hπ.2 ⟨fun c => absurd c h0, fun c => absurd c h1⟩
    obtain ⟨j, hj⟩ := (hmem _).2 h0
    obtain ⟨i, hi⟩ := (hmem _).1 h1
    exact h x hx y hy i j (Or.inr (hi ▸ hj ▸ hlink)) _ hw hz

end BVTheory
