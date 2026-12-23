import Canon.AffineVariety.AlgebraicSet
import Canon.CharacterVariety.InvariantRing
import Canon.CharacterVariety.TraceCoordinates
import Canon.Lemmas.CharacterVariety.Helling
import Canon.Lemmas.CharacterVariety.OmegaProcess
import Canon.Lemmas.CharacterVariety.TracePolynomial

/-!
# Trace coordinates, points of the character variety and the character

Let `a 0, …, a (n-1)` generate the group `G`.  The value of the character of a representation
of `G` in `SL₂(ℂ)` at any element of `G` is a polynomial in its trace coordinates, so the trace
coordinates and the character determine each other.  With Helling's theorem, which recognises
characters by the trace identity, the set of all trace coordinates is cut out by polynomial
equations.

The last section is about any group `G`: two representations are separated by no
conjugation-invariant regular function exactly when they have the same character.  One
direction holds because the values of the character are invariant regular functions; the
other because, by the first fundamental theorem of invariant theory, every invariant regular
function is a polynomial in them.
-/

namespace CharacterVariety

variable {G : Type*} [Group G] {n : ℕ} (a : Fin n → G)

/-- If `a` generates `G`, the value at `g` of the character of a representation is a
polynomial, depending on `g` only, in the trace coordinates of the representation. -/
theorem exists_mvPolynomial_character_eq (ha : Subgroup.closure (Set.range a) = ⊤) (g : G) :
    ∃ P : MvPolynomial {I : Finset (Fin n) // I.Nonempty} ℂ,
      ∀ ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ,
        character ρ g = MvPolynomial.eval (traceCoordinates a ρ) P :=
  exists_mvPolynomial_trace_eq a (ha ▸ Subgroup.mem_top g)

/-- Representations with the same character have the same trace coordinates. -/
theorem traceCoordinates_eq_of_character_eq {ρ η : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (h : character ρ = character η) : traceCoordinates a ρ = traceCoordinates a η :=
  funext fun I => congrFun h (orderedProd a I.1)

/-- If `a` generates `G`, representations with the same trace coordinates have the same
character. -/
theorem character_eq_of_traceCoordinates_eq (ha : Subgroup.closure (Set.range a) = ⊤)
    {ρ η : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (h : traceCoordinates a ρ = traceCoordinates a η) : character ρ = character η := by
  funext g
  obtain ⟨P, hP⟩ := exists_mvPolynomial_character_eq a ha g
  rw [hP ρ, hP η, h]

/-- If `a` generates `G`, two representations have the same trace coordinates exactly when
they have the same character. -/
theorem traceCoordinates_eq_iff_character_eq (ha : Subgroup.closure (Set.range a) = ⊤)
    (ρ η : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    traceCoordinates a ρ = traceCoordinates a η ↔ character ρ = character η :=
  ⟨character_eq_of_traceCoordinates_eq a ha, traceCoordinates_eq_of_character_eq a⟩

/-- If `a` generates `G`, the set of trace coordinates of the representations of `G` in
`SL₂(ℂ)` is an algebraic set: with `P g` a polynomial computing the character at `g` from the
trace coordinates, it is cut out by the equations `P 1 = 2`,
`P (g * h) + P (g * h⁻¹) = P g * P h` and `P (a i₁ * ⋯ * a iₖ) = X {i₁, …, iₖ}`. -/
theorem isAlgebraicSet_range_traceCoordinates (ha : Subgroup.closure (Set.range a) = ⊤) :
    AffineVariety.IsAlgebraicSet (Set.range (traceCoordinates a)) := by
  choose P hP using exists_mvPolynomial_character_eq a ha
  have hone : ∀ ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ, character ρ 1 = 2 := fun ρ => by
    simp [character]
  have hmul : ∀ (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (g h : G),
      character ρ (g * h) + character ρ (g * h⁻¹) = character ρ g * character ρ h := by
    intro ρ g h
    simp only [character, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv]
    exact Matrix.trace_mul_add_trace_mul_adjugate _ _
  refine ⟨{p | p = P 1 - MvPolynomial.C 2} ∪
    {p | ∃ g h, p = P (g * h) + P (g * h⁻¹) - P g * P h} ∪
    {p | ∃ I, p = P (orderedProd a I.1) - MvPolynomial.X I}, ?_⟩
  ext t
  constructor
  · rintro ⟨ρ, rfl⟩ p hp
    rcases hp with (rfl | ⟨g, h, rfl⟩) | ⟨I, rfl⟩
    · rw [map_sub, MvPolynomial.eval_C, ← hP, hone, sub_self]
    · rw [map_sub, map_add, map_mul, ← hP, ← hP, ← hP, ← hP, hmul, sub_self]
    · rw [map_sub, MvPolynomial.eval_X, ← hP]
      exact sub_self _
  · intro ht
    have h1 : MvPolynomial.eval t (P 1) = 2 := by
      have h := ht _ (Or.inl (Or.inl rfl))
      rwa [map_sub, MvPolynomial.eval_C, sub_eq_zero] at h
    have h2 : ∀ g h : G, MvPolynomial.eval t (P (g * h)) + MvPolynomial.eval t (P (g * h⁻¹)) =
        MvPolynomial.eval t (P g) * MvPolynomial.eval t (P h) := by
      intro g h
      have h' := ht _ (Or.inl (Or.inr ⟨g, h, rfl⟩))
      rwa [map_sub, map_add, map_mul, sub_eq_zero] at h'
    obtain ⟨ρ, hρ⟩ := exists_rep_of_traceIdentity (fun g => MvPolynomial.eval t (P g)) h1 h2
    refine ⟨ρ, funext fun I => ?_⟩
    have h3 := ht _ (Or.inr ⟨I, rfl⟩)
    rw [map_sub, MvPolynomial.eval_X, sub_eq_zero] at h3
    rw [← h3]
    exact hρ (orderedProd a I.1)

/-! ### Points of the character variety and characters -/

/-- The value of the character at a fixed element of the group is a conjugation-invariant
regular function of the representation. -/
theorem character_apply_mem_invariantRing (g : G) :
    (fun ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ => character ρ g) ∈ invariantRing G := by
  refine ⟨?_, fun A ρ => ?_⟩
  · have h : (fun ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ => character ρ g) =
        (fun ρ => (ρ g).1 0 0) + fun ρ => (ρ g).1 1 1 := by
      funext ρ
      simp [character, Matrix.trace_fin_two]
    rw [h]
    exact add_mem (Algebra.subset_adjoin ⟨(g, 0, 0), rfl⟩) (Algebra.subset_adjoin ⟨(g, 1, 1), rfl⟩)
  · show Matrix.trace (A * ρ g * A⁻¹).1 = Matrix.trace (ρ g).1
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]

/-- **First fundamental theorem**, for the ring of invariant regular functions: it is
generated by the values of the character at the elements of the group. -/
theorem invariantRing_eq_adjoin_character :
    invariantRing G = Algebra.adjoin ℂ (Set.range fun (g : G)
      (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) => character ρ g) :=
  le_antisymm (fun f hf => mem_adjoin_trace_of_conj_invariant f hf.1 hf.2)
    (Algebra.adjoin_le fun _ ⟨g, hg⟩ => hg ▸ character_apply_mem_invariantRing g)

/-- Invariant regular functions take the same value on representations with the same
character. -/
theorem apply_eq_of_character_eq {f : (G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ}
    (hf : f ∈ invariantRing G) {ρ η : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (h : character ρ = character η) : f ρ = f η := by
  rw [invariantRing_eq_adjoin_character] at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨g, rfl⟩ := hf
    exact congrFun h g
  | algebraMap c => rfl
  | add f g _ _ hf hg => rw [Pi.add_apply, Pi.add_apply, hf, hg]
  | mul f g _ _ hf hg => rw [Pi.mul_apply, Pi.mul_apply, hf, hg]

/-- Two representations give the same point of the character variety exactly when they have
the same character. -/
theorem Point.ofRep_eq_ofRep_iff_character_eq (ρ η : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Point.ofRep ρ = Point.ofRep η ↔ character ρ = character η := by
  constructor
  · intro h
    funext g
    exact Quotient.exact h _ (character_apply_mem_invariantRing g)
  · intro h
    exact Quotient.sound fun f hf => apply_eq_of_character_eq hf h

end CharacterVariety
