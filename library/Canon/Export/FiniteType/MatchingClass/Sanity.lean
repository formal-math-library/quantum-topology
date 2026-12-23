/-
Tests for the class of a matching.
-/
import Canon.Export.FiniteType.MatchingClass
import Canon.Lemmas.FurtherNotions.MatchingClass

/-!
# Tests for the class of a matching

The edges of the graph, the theta graph with a class that is not zero, the sign under a reversed
vertex, graphs with a loop, and the connected graphs with two and with four vertices: multiples of
the theta graph and of the tetrahedron, the graph with two double edges being twice the latter.
-/

namespace Export.MatchingClassSanity

open Jacobi

variable {v : ℕ}

/-- Every graph without legs is glued from the matching that its edges give. -/
theorem eq_of_pair (τ : Equiv.Perm (Fin v × Fin 3)) (hτ : Function.Involutive τ)
    (hne : ∀ s, τ s ≠ s) (D : Diagram (Fin v) Empty)
    (hD : ∀ s, D.pair (Sum.inl s) = Sum.inl (τ s)) :
    matchingClass ℚ τ hτ hne = Space.of ℚ v D := by
  unfold matchingClass
  congr 1
  refine Diagram.ext fun x => ?_
  rcases x with s | e
  · rw [hD]
    rfl
  · exact e.elim

/-- The matching of the theta graph. -/
theorem exists_theta :
    ∃ (τ : Equiv.Perm (Fin 2 × Fin 3)) (hτ : Function.Involutive τ) (hne : ∀ s, τ s ≠ s),
      (∀ i, τ (0, i) = (1, -i)) ∧ matchingClass ℚ τ hτ hne = Space.of ℚ 2 Diagram.theta ∧
        matchingClass ℚ τ hτ hne ≠ 0 := by
  have h : Function.Involutive fun s : Fin 2 × Fin 3 => (s.1 + 1, -s.2) :=
    fun s => by revert s; decide
  have hne : ∀ s, h.toPerm _ s ≠ s := fun s => by
    simp only [Function.Involutive.coe_toPerm]
    clear h
    revert s
    decide
  refine ⟨h.toPerm _, h, hne, fun i => rfl, ?_⟩
  have e := eq_of_pair (h.toPerm _) h hne Diagram.theta fun s => rfl
  exact ⟨e, by rw [e, ← Diagram.cls_fin]; exact cls_theta_ne_zero ℚ⟩

/-- Exchanging two legs of a vertex reverses the sign. -/
theorem neg_of_swap (τ τ' : Equiv.Perm (Fin v × Fin 3)) (hτ : Function.Involutive τ)
    (hne : ∀ s, τ s ≠ s) (hτ' : Function.Involutive τ') (hne' : ∀ s, τ' s ≠ s) (i : Fin v)
    {j k : Fin 3} (hjk : j ≠ k)
    (h : ∀ s, τ' (Equiv.swap (i, j) (i, k) s) = Equiv.swap (i, j) (i, k) (τ s)) :
    matchingClass ℚ τ' hτ' hne' = -matchingClass ℚ τ hτ hne := by
  unfold matchingClass
  rw [← Space.of_swap_slots v _ i hjk]
  congr 1
  refine Diagram.ext fun x => ?_
  rcases x with s | e
  · have hs : ∀ a : Fin v × Fin 3, Equiv.swap (Sum.inl (i, j) : HalfEdge (Fin v) Empty)
        (Sum.inl (i, k)) (Sum.inl a) = Sum.inl (Equiv.swap (i, j) (i, k) a) := fun a => by
      simp only [Equiv.swap_apply_def, Sum.inl.injEq]
      split_ifs <;> rfl
    have h' := h (Equiv.swap (i, j) (i, k) s)
    rw [Equiv.swap_apply_self] at h'
    show Sum.inl (τ' s) = _
    rw [h', Diagram.map_pair, Equiv.symm_swap, hs]
    exact (hs _).symm
  · exact e.elim

/-- A matching that joins two legs of one tripod has class zero over every ring. -/
theorem eq_zero_of_loop (R : Type) [CommRing R] {τ : Equiv.Perm (Fin v × Fin 3)}
    (hτ : Function.Involutive τ) (hne : ∀ s, τ s ≠ s) {i : Fin v} {a b : Fin 3}
    (h : τ (i, a) = (i, b)) : matchingClass R τ hτ hne = 0 :=
  FurtherNotions.SmallGraphs.matchingClass_eq_zero_of_loop R hτ hne h

/-- The matchings of two tripods give integral multiples of the theta graph. -/
theorem exists_eq_zsmul_theta (R : Type) [CommRing R] {τ : Equiv.Perm (Fin 2 × Fin 3)}
    (hτ : Function.Involutive τ) (hne : ∀ s, τ s ≠ s) :
    ∃ c : ℤ, matchingClass R τ hτ hne = c • Diagram.theta.cls R :=
  FurtherNotions.SmallGraphs.exists_matchingClass_eq_theta R hτ hne

/-- With each of four tripods joined to the three others one gets the tetrahedron.  Its class is not
zero, the graph with two double edges is twice it, and every matching of four tripods with a
connected graph gives an integral multiple of it. -/
theorem exists_tetrahedron :
    ∃ (τ : Equiv.Perm (Fin 4 × Fin 3)) (hτ : Function.Involutive τ) (hne : ∀ s, τ s ≠ s),
      (∀ i k, τ (i, k) = (i.succAbove k, k.predAbove i)) ∧ matchingClass ℚ τ hτ hne ≠ 0 ∧
      (∃ (ρ : Equiv.Perm (Fin 4 × Fin 3)) (hρ : Function.Involutive ρ) (hne' : ∀ s, ρ s ≠ s),
        (∀ k, ρ (0, k) = ![(3, 0), (1, 2), (1, 1)] k ∧ ρ (2, k) = ![(1, 0), (3, 2), (3, 1)] k) ∧
          matchingClass ℚ ρ hρ hne' = 2 • matchingClass ℚ τ hτ hne) ∧
      ∀ (ρ : Equiv.Perm (Fin 4 × Fin 3)) (hρ : Function.Involutive ρ) (hne' : ∀ s, ρ s ≠ s),
        (∀ S : Set (Fin 4), S.Nonempty → (∀ s, s.1 ∈ S → (ρ s).1 ∈ S) → S = Set.univ) →
          ∃ c : ℤ, matchingClass ℚ ρ hρ hne' = c • matchingClass ℚ τ hτ hne := by
  have hτ : Function.Involutive fun s : Fin 4 × Fin 3 =>
      (s.1.succAbove s.2, s.2.predAbove s.1) := by
    unfold Function.Involutive
    decide
  have hρ : Function.Involutive fun s : Fin 4 × Fin 3 => (if s.2 = 0 then 3 - s.1 else
      if s.1 = 0 then 1 else if s.1 = 1 then 0 else if s.1 = 2 then 3 else 2, -s.2) := by
    unfold Function.Involutive
    decide
  have hne : ∀ s, hτ.toPerm _ s ≠ s := by
    simp only [Function.Involutive.coe_toPerm]
    clear hτ
    decide
  have hne' : ∀ s, hρ.toPerm _ s ≠ s := by
    simp only [Function.Involutive.coe_toPerm]
    clear hρ hne
    decide
  have e := FurtherNotions.SmallGraphs.matchingClass_eq_cls ℚ hτ hne
    (D := FurtherNotions.SmallGraphs.tetrahedron) fun s => rfl
  have e' := FurtherNotions.SmallGraphs.matchingClass_eq_cls ℚ hρ hne' (D := Diagram.necklace)
    fun s => rfl
  refine ⟨hτ.toPerm _, hτ, hne, fun i k => rfl,
    e ▸ FurtherNotions.SmallGraphs.cls_tetrahedron_ne_zero ℚ, ⟨hρ.toPerm _, hρ, hne', fun k => ?_, ?_⟩,
    fun ρ hρ hne' h => ?_⟩
  · simp only [Function.Involutive.coe_toPerm]
    clear * - k
    revert k
    decide
  · rw [e, e', FurtherNotions.SmallGraphs.cls_necklace]
  · rw [e]
    exact FurtherNotions.SmallGraphs.exists_matchingClass_eq_tetrahedron ℚ hρ hne' h

end Export.MatchingClassSanity
