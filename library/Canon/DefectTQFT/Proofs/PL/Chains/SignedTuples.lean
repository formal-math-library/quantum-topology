import Canon.Bridge.Proofs.Stellar.TopChain
import Canon.Lemmas.Triangulation.SignedChain

/-!
# Signs on the orderings of the top simplices

Signs on the increasingly ordered top simplices of a triangulation give one alternating chain on
all orderings: the value at an ordering is the sign of the simplex times that of the ordering.
Nothing is asked of the signs, so the manifold may have a boundary.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

## Main definitions

* `DefectTQFT.signedTuples`: the chain.
-/

open Finset Function

noncomputable section

namespace DefectTQFT

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {n : ℕ}

/-- The alternating chain of signs on the top simplices, on all their orderings. -/
def signedTuples (T : TriangulationB X) (ε : T.Simplex n → ℤˣ) :
    (Fin (n + 1) → Fin T.numVertices) →₀ ℤ :=
  ∑ t : T.Simplex n, ∑ π : Equiv.Perm (Fin (n + 1)),
    Finsupp.single (t.vertex ∘ π) ((Equiv.Perm.sign π : ℤ) * (ε t : ℤ))

/-- The value at an ordering of a top simplex. -/
theorem signedTuples_vertex_comp (ε : T.Simplex n → ℤˣ) (t : T.Simplex n)
    (π : Equiv.Perm (Fin (n + 1))) :
    signedTuples T ε (t.vertex ∘ π) = (Equiv.Perm.sign π : ℤ) * (ε t : ℤ) := by
  simp only [signedTuples, Finsupp.finsetSum_apply]
  rw [sum_eq_single t (fun t' _ h => sum_eq_zero fun π' _ => Finsupp.single_eq_of_ne fun e =>
      h (Canon.Stellar.vertex_comp_inj e).1.symm) fun h => absurd (mem_univ t) h,
    sum_eq_single π (fun π' _ h => Finsupp.single_eq_of_ne fun e =>
      h (Canon.Stellar.vertex_comp_inj e).2.symm) fun h => absurd (mem_univ π) h,
    Finsupp.single_eq_same]

/-- The value at the increasing ordering of a top simplex. -/
theorem signedTuples_vertex (ε : T.Simplex n → ℤˣ) (t : T.Simplex n) :
    signedTuples T ε t.vertex = (ε t : ℤ) := by
  simpa using signedTuples_vertex_comp ε t 1

/-- Only orderings of top simplices carry a value. -/
theorem mem_of_signedTuples_ne_zero {ε : T.Simplex n → ℤˣ} {g : Fin (n + 1) → Fin T.numVertices}
    (h : signedTuples T ε g ≠ 0) : Injective g ∧ univ.image g ∈ T.faces := by
  simp only [signedTuples, Finsupp.finsetSum_apply] at h
  obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨π, -, hπ⟩ := exists_ne_zero_of_sum_ne_zero ht
  obtain rfl : t.vertex ∘ π = g := by_contra fun e => hπ (Finsupp.single_eq_of_ne (Ne.symm e))
  exact ⟨t.vertex.injective.comp π.injective,
    (Canon.Stellar.image_vertex_comp t π).symm ▸ t.2.1⟩

/-- Each ordering of a top simplex has the value `1` or `-1`. -/
theorem natAbs_signedTuples (ε : T.Simplex n → ℤˣ) {g : Fin (n + 1) → Fin T.numVertices}
    (hg : Injective g) (hm : univ.image g ∈ T.faces) : (signedTuples T ε g).natAbs = 1 := by
  obtain ⟨t, π, rfl⟩ := Canon.Stellar.exists_vertex_comp_eq (T := T) hg hm
  rw [signedTuples_vertex_comp, Int.natAbs_mul, Int.units_natAbs, Int.units_natAbs]

/-- Exchanging two vertices changes the sign. -/
theorem mapDomain_swap_signedTuples (ε : T.Simplex n → ℤˣ) {i j : Fin (n + 1)} (hij : i ≠ j) :
    (signedTuples T ε).mapDomain (· ∘ Equiv.swap i j) = -signedTuples T ε := by
  refine Finsupp.ext fun g => ?_
  obtain ⟨g, rfl⟩ : ∃ g', g' ∘ Equiv.swap i j = g :=
    ⟨g ∘ Equiv.swap i j, funext fun x => by simp⟩
  rw [Finsupp.mapDomain_apply (Equiv.swap i j).surjective.injective_comp_right, Finsupp.neg_apply]
  by_cases h : Injective g ∧ univ.image g ∈ T.faces
  · obtain ⟨t, π, rfl⟩ := Canon.Stellar.exists_vertex_comp_eq (T := T) h.1 h.2
    rw [signedTuples_vertex_comp, comp_assoc, ← Equiv.Perm.coe_mul, signedTuples_vertex_comp,
      map_mul, Equiv.Perm.sign_swap hij]
    simp
  · rw [by_contra fun e => h (mem_of_signedTuples_ne_zero (g := g) (ε := ε) e)]
    by_contra e
    obtain ⟨hi, hf⟩ := mem_of_signedTuples_ne_zero (g := g ∘ Equiv.swap i j) (ε := ε) fun e' => by
      simp [e'] at e
    exact h ⟨(EquivLike.injective_comp _ _).1 hi, by rwa [← image_image, image_univ_equiv] at hf⟩

/-- Reordering multiplies by the sign. -/
theorem signedTuples_comp (ε : T.Simplex n → ℤˣ) (g : Fin (n + 1) → Fin T.numVertices)
    (σ : Equiv.Perm (Fin (n + 1))) :
    signedTuples T ε (g ∘ σ) = (Equiv.Perm.sign σ : ℤ) * signedTuples T ε g :=
  Canon.Stellar.apply_perm_of_swap (fun _ _ => mapDomain_swap_signedTuples ε) σ g

end DefectTQFT
