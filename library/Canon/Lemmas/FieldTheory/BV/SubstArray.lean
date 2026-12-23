/-
Substituting points and letters in arrays.
-/
import Canon.Lemmas.FieldTheory.BV.Translation.LocalMap

/-!
# Substitution of points and letters in arrays

A map of manifolds and a partial map of the components of two bundles take arrays of fields to
arrays of fields: the points are moved by the first, and a component that has no image is zero.

## Main definitions

* `BVTheory.substArray κ p`: the array with points moved by `κ` and letters by `p`.

## Main results

* `BVTheory.isLocalArrayMap_substArray`: the substitution is a local map of arrays.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u v

namespace BVTheory

variable {n n' : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n')) M']
  {E : FieldBundle n M} {E' : FieldBundle n' M'} {k l : ℕ}

open scoped Classical in
/-- The array with points moved by `κ` and letters by the partial map `p`. -/
def substArray (κ : M' → M) (p : Fin E'.size → Option (Fin E.size)) (k : ℕ) (s : Kernel E k) :
    Kernel E' k :=
  fun y β => if h : ∀ i, (p (β i)).isSome then s (κ ∘ y) fun i => (p (β i)).get (h i) else 0

/-- When the projector is constant one the projection of arrays changes nothing. -/
theorem FieldBundle.projectKernel_eq_self (hE : ∀ x, E.proj x = 1) (s : Kernel E k) :
    E.projectKernel s = s := by
  funext x β
  rw [FieldBundle.projectKernel, Finset.sum_eq_single β]
  · simp [hE]
  · intro γ _ hγ
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hγ
    rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
    rw [hE, Matrix.one_apply_ne hi.symm]
  · simp

variable {κ : M' → M} {p : Fin E'.size → Option (Fin E.size)}

/-- A word of letters has an image, or one of them has none. -/
theorem exists_word_or (p : Fin E'.size → Option (Fin E.size)) (β : Fin k → Fin E'.size) :
    (∃ α : Fin k → Fin E.size, ∀ i, p (β i) = some (α i)) ∨ ∃ i, p (β i) = none := by
  by_cases h : ∀ i, p (β i) ≠ none
  · exact .inl (Classical.skolem.1 fun i => Option.ne_none_iff_exists'.1 (h i))
  · push Not at h
    exact .inr h

theorem substArray_eq (s : Kernel E k) (y : Fin k → M') {β : Fin k → Fin E'.size}
    {α : Fin k → Fin E.size} (h : ∀ i, p (β i) = some (α i)) :
    substArray κ p k s y β = s (κ ∘ y) α := by
  rw [substArray, dif_pos fun i => by rw [h]; rfl]
  exact congrArg _ (funext fun i => Option.get_of_eq_some _ (h i))

theorem substArray_eq_zero (s : Kernel E k) (y : Fin k → M') {β : Fin k → Fin E'.size} {i : Fin k}
    (h : p (β i) = none) : substArray κ p k s y β = 0 :=
  dif_neg fun h' => by simpa [h] using h' i

/-- One substitution after another. -/
theorem substArray_substArray {n'' : ℕ} {M'' : Type*} [TopologicalSpace M'']
    [ChartedSpace (EuclideanSpace ℝ (Fin n'')) M''] {E'' : FieldBundle n'' M''} (κ' : M'' → M')
    (p' : Fin E''.size → Option (Fin E'.size)) (s : Kernel E k) :
    substArray κ' p' k (substArray κ p k s) =
      substArray (κ ∘ κ') (fun b => (p' b).bind p) k s := by
  funext y γ
  obtain ⟨β, h⟩ | ⟨i, h⟩ := exists_word_or p' γ
  · obtain ⟨α, h'⟩ | ⟨i, h'⟩ := exists_word_or p β
    · rw [substArray_eq _ _ h, substArray_eq _ _ h', substArray_eq (α := α) _ _ (by simp [h, h'])]
      rfl
    · rw [substArray_eq _ _ h, substArray_eq_zero _ _ h', substArray_eq_zero (i := i) _ _
        (by simp [h, h'])]
  · rw [substArray_eq_zero _ _ h, substArray_eq_zero (i := i) _ _ (by simp [h])]

/-- **The substitution is a local map of arrays.** -/
theorem isLocalArrayMap_substArray (hE : ∀ x, E.proj x = 1) (hE' : ∀ x, E'.proj x = 1)
    (hκ : ContMDiff (𝓡 n') (𝓡 n) ∞ κ) (p : Fin E'.size → Option (Fin E.size)) (k : ℕ) :
    IsLocalArrayMap (E := E) (E' := E') (substArray κ p k) fun y => κ ∘ y where
  continuous := continuous_pi fun i => hκ.continuous.comp (continuous_apply i)
  map_add s t _ _ := by
    funext y β
    obtain ⟨α, h⟩ | ⟨i, h⟩ := exists_word_or p β
    · simp [substArray_eq _ _ h]
    · simp [substArray_eq_zero _ _ h]
  map_smul c s _ := by
    funext y β
    obtain ⟨α, h⟩ | ⟨i, h⟩ := exists_word_or p β
    · simp [substArray_eq _ _ h]
    · simp [substArray_eq_zero _ _ h]
  congr s t _ _ y h := by
    filter_upwards [(continuous_pi fun i => hκ.continuous.comp (continuous_apply i)).continuousAt
      (x := y) |>.eventually h] with z hz
    funext β
    obtain ⟨α, h⟩ | ⟨i, h⟩ := exists_word_or p β
    · rw [substArray_eq _ _ h, substArray_eq _ _ h]
      exact congrFun hz α
    · rw [substArray_eq_zero _ _ h, substArray_eq_zero _ _ h]
  projectKernel s _ := by
    rw [FieldBundle.projectKernel_eq_self hE, FieldBundle.projectKernel_eq_self hE']
  family m σ hσ := contMDiff_pi_space.2 fun β => by
    obtain ⟨α, h⟩ | ⟨i, h⟩ := exists_word_or p β
    · simp only [substArray_eq _ _ h]
      exact (contMDiff_pi_space.1 hσ α).comp (contMDiff_fst.prodMk (contMDiff_pow_iff.2 fun i =>
        hκ.comp ((contMDiff_pow_apply i).comp contMDiff_snd)))
    · simp only [substArray_eq_zero _ _ h]
      exact contMDiff_const

/-- The degrees of the letters are kept. -/
theorem koszulSign_eq_of_degree_eq (π : Equiv.Perm (Fin k)) {β : Fin k → Fin E'.size}
    {α : Fin k → Fin E.size} (h : ∀ i, E'.degree (β i) = E.degree (α i)) :
    koszulSign π β = koszulSign π α := by
  simp [koszulSign, h]

/-- The substitution commutes with permutations. -/
theorem substArray_reindex (hp : ∀ b a, p b = some a → E'.degree b = E.degree a)
    (π : Equiv.Perm (Fin k)) (s : Kernel E k) :
    substArray κ p k (reindex π s) = reindex π (substArray κ p k s) := by
  funext y β
  obtain ⟨α, h⟩ | ⟨i, h⟩ := exists_word_or p β
  · rw [substArray_eq _ _ h, reindex, reindex,
      substArray_eq (β := β ∘ π) (α := α ∘ π) _ _ fun i => h (π i),
      koszulSign_eq_of_degree_eq π fun i => hp _ _ (h i)]
    rfl
  · rw [substArray_eq_zero _ _ h, reindex,
      substArray_eq_zero (i := π.symm i) _ _ (by simpa using h), mul_zero]

/-- The substitution commutes with the signs of the degrees. -/
theorem substArray_parity (hp : ∀ b a, p b = some a → E'.degree b = E.degree a) (s : Kernel E k) :
    substArray κ p k (parity s) = parity (substArray κ p k s) := by
  funext y β
  obtain ⟨α, h⟩ | ⟨i, h⟩ := exists_word_or p β
  · rw [substArray_eq _ _ h, parity, parity, substArray_eq _ _ h, FieldBundle.wordDegree,
      FieldBundle.wordDegree, Finset.sum_congr rfl fun i _ => hp _ _ (h i)]
  · rw [substArray_eq_zero _ _ h, parity, substArray_eq_zero _ _ h, mul_zero]

theorem substArray_castKernel (h : k = l) (s : Kernel E k) :
    substArray κ p l (castKernel h s) = castKernel h (substArray κ p k s) := by
  subst h
  rfl

end BVTheory
