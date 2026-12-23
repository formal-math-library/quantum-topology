/-
A bijection of crossing points that keeps the circles gives one of generators.
-/
import Canon.Lemmas.FloerAnalysis.HS.TranslateTriangles

/-!
# Generators of a small translate

A generator of two families is a tuple of crossing points, one on each circle of the first family
and one on each of the second.  So a bijection of the crossing points of `(A, B)` with those of
`(A, C)` that keeps the member of `A` and carries that of `B` to the one of `C` with the same
index gives a bijection of generators.

## Main result

* `FloerAnalysis.HS.exists_generatorEquiv`: the bijection of generators.
-/

open Set Function HeegaardFloer

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {A B C : Fin d → Set S}

/-- A point of a torus has one tuple subordinate to disjoint sets. -/
theorem eq_of_mk_eq_of_subordinate (hA : Pairwise (Disjoint on A)) {p q : Fin d → S}
    (hp : ∀ k, p k ∈ A k) (hq : ∀ k, q k ∈ A k)
    (h : SymmetricProductSpace.mk p = SymmetricProductSpace.mk q) : p = q := by
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 h
  funext k
  have hk : σ k = k := by
    by_contra hne
    exact disjoint_left.1 (hA hne) (hp (σ k)) (hq k)
  rw [Function.comp_apply, hk]

/-- The tuple of a generator, subordinate to the first family, lies on the second. -/
theorem mem_iUnion_of_mk_mem {p : Fin d → S} (h : SymmetricProductSpace.mk p ∈ torus B)
    (k : Fin d) : p k ∈ ⋃ j, B j := by
  obtain ⟨p', hp', he⟩ := h
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' p).1 he
  exact mem_iUnion.2 ⟨σ k, hp' (σ k)⟩

/-- **Generators correspond.**  The tuple of the image is the image of the tuple. -/
theorem exists_generatorEquiv (hA : Pairwise (Disjoint on A)) (hC : Pairwise (Disjoint on C))
    {T : S → S} (hT : BijOn T ((⋃ k, A k) ∩ ⋃ k, B k) ((⋃ k, A k) ∩ ⋃ k, C k))
    (hidx : ∀ p ∈ (⋃ k, A k) ∩ ⋃ k, B k, ∀ k,
      (p ∈ A k → T p ∈ A k) ∧ (p ∈ B k → T p ∈ C k)) :
    ∃ e : ↥(torus A ∩ torus B) ≃ ↥(torus A ∩ torus C), ∀ x, ∀ p : Fin d → S,
      (∀ k, p k ∈ A k) → SymmetricProductSpace.mk p = x.1 →
        (e x).1 = SymmetricProductSpace.mk (T ∘ p) := by
  have tuple : ∀ x : ↥(torus A ∩ torus B), ∃ p : Fin d → S, (∀ k, p k ∈ A k) ∧
      SymmetricProductSpace.mk p = x.1 := by
    rintro ⟨x, ⟨p, hp, rfl⟩, -⟩
    exact ⟨p, hp, rfl⟩
  choose P hP hPx using tuple
  have hmem : ∀ x k, P x k ∈ (⋃ k, A k) ∩ ⋃ k, B k := fun x k =>
    ⟨mem_iUnion.2 ⟨k, hP x k⟩, mem_iUnion_of_mk_mem ((hPx x).symm ▸ x.2.2) k⟩
  have himage : ∀ x, SymmetricProductSpace.mk (T ∘ P x) ∈ torus A ∩ torus C := by
    intro x
    refine ⟨⟨T ∘ P x, fun k => (hidx _ (hmem x k) k).1 (hP x k), rfl⟩, ?_⟩
    obtain ⟨p', hp', he⟩ := x.2.2
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff (P x) p').1 ((hPx x).trans he.symm)
    refine ⟨T ∘ p', fun j => ?_, ?_⟩
    · have hj : p' j ∈ B j := hp' j
      rw [hσ] at hj ⊢
      exact (hidx _ (hmem x (σ j)) j).2 hj
    · exact ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, by rw [hσ]; rfl⟩).symm
  refine ⟨Equiv.ofBijective (fun x => ⟨_, himage x⟩) ⟨fun x x' h => ?_, fun v => ?_⟩,
    fun x p hp hpx => ?_⟩
  · have he := eq_of_mk_eq_of_subordinate hA (fun k => (hidx _ (hmem x k) k).1 (hP x k))
      (fun k => (hidx _ (hmem x' k) k).1 (hP x' k)) (congrArg Subtype.val h)
    have : P x = P x' := funext fun k => hT.injOn (hmem x k) (hmem x' k) (congrFun he k)
    exact Subtype.ext ((hPx x).symm.trans ((congrArg _ this).trans (hPx x')))
  · obtain ⟨v, ⟨q, hq, rfl⟩, hvC⟩ := v
    have pre : ∀ k, ∃ p ∈ (⋃ k, A k) ∩ ⋃ k, B k, T p = q k := fun k =>
      hT.surjOn ⟨mem_iUnion.2 ⟨k, hq k⟩, mem_iUnion_of_mk_mem hvC k⟩
    choose p hp hpq using pre
    have hpA : ∀ k, p k ∈ A k := by
      intro k
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hp k).1
      obtain rfl : j = k := by
        by_contra hne
        exact disjoint_left.1 (hA hne) (hpq k ▸ (hidx _ (hp k) j).1 hj) (hq k)
      exact hj
    obtain ⟨q', hq', he⟩ := hvC
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q q').1 he.symm
    have hpB : ∀ j, p (σ j) ∈ B j := by
      intro j
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hp (σ j)).2
      obtain rfl : i = j := by
        by_contra hne
        have h1 : T (p (σ j)) ∈ C i := (hidx _ (hp (σ j)) i).2 hi
        have h2 : q (σ j) ∈ C j := by
          have := hq' j
          rwa [hσ] at this
        exact disjoint_left.1 (hC hne) (hpq (σ j) ▸ h1) h2
      exact hi
    let x : ↥(torus A ∩ torus B) := ⟨SymmetricProductSpace.mk p, ⟨p, hpA, rfl⟩,
      p ∘ σ, hpB, ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, rfl⟩).symm⟩
    refine ⟨x, Subtype.ext ?_⟩
    have hPp : P x = p := eq_of_mk_eq_of_subordinate hA (hP x) hpA (hPx x)
    show SymmetricProductSpace.mk (T ∘ P x) = SymmetricProductSpace.mk q
    rw [hPp, show T ∘ p = q from funext hpq]
  · show SymmetricProductSpace.mk (T ∘ P x) = _
    rw [eq_of_mk_eq_of_subordinate hA (hP x) hp ((hPx x).trans hpx.symm)]

end FloerAnalysis.HS
