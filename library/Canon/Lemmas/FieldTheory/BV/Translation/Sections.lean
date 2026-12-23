/-
Products of translated observables on sections over an open set.
-/
import Canon.Lemmas.FieldTheory.BV.Convenient.Complete
import Canon.Lemmas.FieldTheory.BV.Translation.Product

/-!
# Products of translates on sections over an open set

On a section over an open set the products of translates, by vectors from a compact set that keep
the supports inside the open set, have the same values as on one smooth array.  So these values are
smooth functions of the vectors.

## Main results

* `BVTheory.exists_representative_translates`: the common array.
* `BVTheory.hasFDerivAt_observableValue_translates`: smoothness and partial derivatives.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}
  {W : Set (EuclideanSpace ℝ (Fin n))}

/-- A coefficient of a product depends on those of the factors up to its degree. -/
theorem observableMul_congr_le {A A' B B' : Jet E} {m : ℕ} (hA : ∀ j ≤ m, A j = A' j)
    (hB : ∀ j ≤ m, B j = B' j) : observableMul A B m = observableMul A' B' m := by
  rw [observableMul_eq_sum, observableMul_eq_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.mem_antidiagonal.1 hp
  rw [hA _ (by omega), hB _ (by omega)]

theorem prodTranslates_congr_le {A A' : Fin k → Jet E} {m : ℕ} (hA : ∀ l, ∀ j ≤ m, A l j = A' l j)
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    ∀ j ≤ m, prodTranslates A x j = prodTranslates A' x j := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    refine fun j hj => observableMul_congr_le (fun i hi => ?_) fun i hi =>
      ih (fun l => hA l.succ) _ i (hi.trans hj)
    exact onSmooth_congr fun s _ => by rw [hA 0 i (hi.trans hj)]

/-- **One array for the products of many translates** on a section over an open set. -/
theorem exists_representative_translates (hE : ∀ x y, E.proj x = E.proj y) (hW : IsOpen W)
    {C : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hC : ∀ j, IsCompact (C j))
    {N : Set (Fin k → EuclideanSpace ℝ (Fin n))} (hN : IsCompact N)
    (hNW : ∀ x ∈ N, ∀ j, ∀ y ∈ C j, y + x j ∈ W) (a : SectionOver E W) :
    ∃ t : Kernel E a.degree, IsSmoothKernel t ∧ ∀ x ∈ N, ∀ (B : Fin k → Jet E) (p : Fin k → ℤ),
      (∀ j, IsClassicalObservable univ (p j) (B j)) →
      (∀ j, ∀ i ≤ a.degree, distSupport (B j i) ⊆ univ.pi fun _ => C j) →
        observableValue W a (prodTranslates B x) = prodTranslates B x a.degree t := by
  let D : Set (EuclideanSpace ℝ (Fin n)) := ⋃ j, (fun q : (Fin k → EuclideanSpace ℝ (Fin n)) ×
    EuclideanSpace ℝ (Fin n) => q.2 + q.1 j) '' (N ×ˢ C j)
  have hD : IsCompact D := isCompact_iUnion fun j => (hN.prod (hC j)).image (by fun_prop)
  have hDW : D ⊆ W := iUnion_subset fun j => by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact hNW x hx j y hy
  obtain ⟨t, ht, hrep⟩ := exists_representative hW a (isCompact_univ_pi fun _ => hD)
    (pi_mono fun _ _ => hDW)
  refine ⟨t, ht, fun x hx B p hB hs => ?_⟩
  let B' : Fin k → Jet E := fun j i => if i ≤ a.degree then B j i else 0
  have hB' : ∀ j, IsClassicalObservable (C j) (p j) (B' j) := fun j =>
    isClassicalObservable_of_coeff fun i => by
      by_cases hi : i ≤ a.degree
      · simp only [B', if_pos hi]
        exact (hB j).coeff_of_subset (hC j) (hs j i hi)
      · simp only [B', if_neg hi]
        exact zero_mem _
  have he : prodTranslates B x a.degree = prodTranslates B' x a.degree :=
    prodTranslates_congr_le (fun l j hj => by simp [B', hj]) x _ le_rfl
  have hmem : ∀ j, IsClassicalObservable D (p j) (translateJet (x j) (B' j)) := fun j =>
    (translateJet_mem hE (x j) (hB' j)).of_subset fun y hy =>
      mem_iUnion.2 ⟨j, (x, y - x j), ⟨hx, hy⟩, sub_add_cancel y (x j)⟩
  have h := prodTranslates_mem_of hmem
  exact hrep _ (he ▸ h.isDistribution _) (he ▸ (h.hasCompactSupportIn _).distSupport_subset)

/-- The derivative of an observable has no larger support. -/
theorem distSupport_derivJet (hE : ∀ x y, E.proj x = E.proj y) {U : Set (EuclideanSpace ℝ (Fin n))}
    {d : ℤ} {O : Jet E} (hO : IsClassicalObservable U d O) (i : Fin n) (m : ℕ) :
    distSupport (derivJet i O m) ⊆ distSupport (O m) := by
  have h := ((isLocalArrayMap_diagonalDeriv hE i).comp_spec (hO.isDistribution m)
    (hO.hasCompactSupportIn m).isCompact_distSupport).2
  rwa [image_id] at h

/-- **The values of products of translates on a section** over an open set are smooth functions of
the vectors, with the partial derivatives of the infinitesimal translations. -/
theorem hasFDerivAt_observableValue_translates (hE : ∀ x y, E.proj x = E.proj y) (hW : IsOpen W)
    {U : Fin k → Set (EuclideanSpace ℝ (Fin n))} {A : Fin k → Jet E} {p : Fin k → ℤ}
    (hA : ∀ j, IsClassicalObservable (U j) (p j) (A j)) (a : SectionOver E W)
    {S : Set (Fin k → EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    (hSW : ∀ x ∈ S, ∀ j, ∀ y ∈ U j, y + x j ∈ W) {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ S) :
    ContDiffAt ℝ ∞ (fun x => observableValue W a (prodTranslates A x)) x ∧ ∀ j i,
      fderiv ℝ (fun x => observableValue W a (prodTranslates A x)) x
        (Pi.single j (EuclideanSpace.single i 1)) =
          observableValue W a (prodTranslates (Function.update A j (derivJet i (A j))) x) := by
  choose C hCU hC hs using fun j i => (hA j).hasCompactSupportIn i
  obtain ⟨N, hN, hxN, hNS⟩ := exists_compact_subset hS hx
  obtain ⟨t, ht, hrep⟩ := exists_representative_translates hE hW
    (C := fun j => ⋃ i ∈ Finset.range (a.degree + 1), C j i)
    (fun j => Finset.isCompact_biUnion _ fun i _ => hC j i) hN
    (fun x hx j y hy => by
      obtain ⟨i, -, hy⟩ := mem_iUnion₂.1 hy
      exact hSW x (hNS hx) j y (hCU j i hy)) a
  have hA' : ∀ j, IsClassicalObservable univ (p j) (A j) := fun j =>
    (hA j).of_subset (subset_univ _)
  have hs' : ∀ j, ∀ i ≤ a.degree, distSupport (A j i) ⊆
      univ.pi fun _ => ⋃ i ∈ Finset.range (a.degree + 1), C j i := fun j i hi =>
    (hs j i).trans (pi_mono fun _ _ =>
      subset_biUnion_of_mem (u := C j) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  have he : (fun x => observableValue W a (prodTranslates A x)) =ᶠ[𝓝 x]
      fun x => prodTranslates A x a.degree t :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hxN) fun x hx => hrep x hx A p hA' hs'
  have hG : ContDiff ℝ ∞ fun x => prodTranslates A x a.degree t :=
    (isSmoothJetFamily_prodTranslates hA').contDiff ht
  refine ⟨hG.contDiffAt.congr_of_eventuallyEq he, fun j i => ?_⟩
  rw [he.fderiv_eq, hrep x (interior_subset hxN) _ p (mem_update_derivJet hE hA' j i)
    fun l i' hi' => ?_]
  · let w : Fin k → EuclideanSpace ℝ (Fin n) := Pi.single j (EuclideanSpace.single i 1)
    have h1 : HasDerivAt (fun r : ℝ => x + r • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    have h0 : HasFDerivAt (fun x => prodTranslates A x a.degree t)
        (fderiv ℝ (fun x => prodTranslates A x a.degree t) x) (x + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]
      exact (hG.differentiable (by simp) x).hasFDerivAt
    have h2 := h0.comp_hasDerivAt (0 : ℝ) h1
    exact h2.unique (hasJetDeriv_prodTranslates hE hA' x j i _ t ht)
  · rcases eq_or_ne l j with rfl | hl
    · rw [Function.update_self]
      exact (distSupport_derivJet hE (hA l) i i').trans (hs' l i' hi')
    · rw [Function.update_of_ne hl]
      exact hs' l i' hi'

end BVTheory
