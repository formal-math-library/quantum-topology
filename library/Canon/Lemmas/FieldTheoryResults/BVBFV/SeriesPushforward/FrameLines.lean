/-
The lines of Lagrangian frames.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Frame
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Frames

/-!
# The lines of Lagrangian frames

The lines of a frame are independent, and two frames for one subspace have equally many even lines.
A symplectic embedding is injective, and it is symplectic if its composite with another one is.

## Main results

* `FieldTheoryResults.BVBFV.IsSymplecticEmbedding.of_comp`: the second of two embeddings.
* `FieldTheoryResults.BVBFV.IsLagrangianFrame.card_even_eq`: the number of even lines.
-/

open BVBFV QuantisationTheory.BVBFV

noncomputable section

namespace FieldTheoryResults.BVBFV

/-- A homogeneous basis of a subspace has at most as many members of each kind of degree as a
homogeneous family that spans a larger subspace. -/
theorem card_le_of_span_le {X X' Y : Type} [Fintype X] [Fintype X'] {d : X → ℤ} {d' : X' → ℤ}
    {dY : Y → ℤ} {e : X → Y → ℝ} {e' : X' → Y → ℝ} (he : LinearIndependent ℝ e)
    (hd : ∀ x y, dY y ≠ d x → e x y = 0) (hd' : ∀ x y, dY y ≠ d' x → e' x y = 0)
    (h : Submodule.span ℝ (Set.range e) ≤ Submodule.span ℝ (Set.range e')) (P : ℤ → Prop)
    [DecidablePred P] : Fintype.card {x // P (d x)} ≤ Fintype.card {x // P (d' x)} := by
  let p : (Y → ℝ) →ₗ[ℝ] Y → ℝ := LinearMap.pi fun y => if P (dY y) then LinearMap.proj y else 0
  have hp : ∀ v y, p v y = if P (dY y) then v y else 0 := fun v y => by
    by_cases hy : P (dY y) <;> simp [p, hy]
  have hp' : ∀ (v : Y → ℝ) (k : ℤ), (∀ y, dY y ≠ k → v y = 0) → p v = if P k then v else 0 := by
    intro v k hv
    funext y
    rw [hp]
    by_cases hy : dY y = k
    · subst hy
      split_ifs <;> rfl
    · rw [hv y hy]
      split_ifs <;> simp [hv y hy]
  have h1 : Submodule.span ℝ (Set.range fun x : {x // P (d x)} => e x.1) ≤
      Submodule.span ℝ (Set.range fun x : {x // P (d' x)} => e' x.1) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    have h2 := Submodule.mem_map_of_mem (f := p) (h (Submodule.subset_span ⟨x.1, rfl⟩))
    rw [hp' _ _ (hd x.1), if_pos x.2, Submodule.map_span] at h2
    refine Submodule.span_le.2 ?_ h2
    rintro _ ⟨_, ⟨x', rfl⟩, rfl⟩
    rw [hp' _ _ (hd' x')]
    split_ifs with hx'
    · exact Submodule.subset_span ⟨⟨x', hx'⟩, rfl⟩
    · exact Submodule.zero_mem _
  have := FiniteDimensional.span_of_finite ℝ
    (Set.finite_range fun x : {x // P (d' x)} => e' x.1)
  rw [← finrank_span_eq_card (he.comp _ Subtype.val_injective)]
  exact (Submodule.finrank_mono h1).trans (finrank_range_le_card _)

variable {n : ℕ} {ι ρ ρ' ρ'' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ'] [Fintype ρ'']
  {deg : ρ → ℕ} {deg' : ρ' → ℕ} {deg'' : ρ'' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
  {M' : Bool × ι × ρ'' → Bool × ι × ρ' → ℝ} {L : Submodule ℝ (Bool × ι × ρ → ℝ)}
  {L' : Submodule ℝ (Bool × ι × ρ' → ℝ)}

omit [Fintype ρ''] in
/-- A symplectic embedding is injective. -/
theorem IsSymplecticEmbedding.linearIndependent (hM : IsSymplecticEmbedding n deg deg' M) :
    LinearIndependent ℝ M :=
  Fintype.linearIndependent_iff.2 fun g hg => congrFun (eq_zero_of_coordinatePairing_eq_zero
    (deg := deg') (n := n) fun w => by
      rw [← hM.2, hg]
      exact (pairingForm deg n).map_zero₂ _)

/-- The second of two embeddings is symplectic if the first and the composite are. -/
theorem IsSymplecticEmbedding.of_comp (hM : IsSymplecticEmbedding n deg deg' M)
    (h : IsSymplecticEmbedding n deg deg'' fun x => Fintype.linearCombination ℝ M (M' x)) :
    IsSymplecticEmbedding n deg' deg'' M' := by
  classical
  refine ⟨fun x y hy => ?_, fun v w => ?_⟩
  · have h1 : coordinatePairing n deg' (M' x) (Pi.single (!y.1, y.2) 1) = 0 := by
      rw [← hM.pairing, Fintype.linearCombination_apply_single, one_smul]
      refine coordinatePairing_eq_zero_of_degrees (h.1 x) (hM.1 _) fun h => hy ?_
      obtain ⟨_ | _, i, r⟩ := y <;> simp [coordinateDegree] at h ⊢ <;> omega
    rw [← pairingMatrix_apply_pairing, Finset.sum_eq_single y] at h1
    · have h2 := QuantisationTheory.BVBFV.pairingSign_mul_self n (deg' y.2.2)
      refine (show _ ∨ _ by simpa [pairingMatrix] using h1).resolve_right fun h3 => ?_
      simp [h3] at h2
    · intro z _ hz
      have h2 : (!z.1, z.2) ≠ (!y.1, y.2) := fun h => hz (Prod.ext
        (Bool.not_inj (congrArg Prod.fst h)) (congrArg (fun p => p.2) h))
      simp [pairingMatrix, h2]
    · simp
  · rw [← hM.pairing, ← h.2]
    simp only [map_sum, map_smul]

variable {m m' m₂ : ℕ} {de : Fin m → ℤ} {e f : Fin m → Bool × ι × ρ → ℝ} {de' : Fin m' → ℤ}
  {e' f' : Fin m' → Bool × ι × ρ' → ℝ} {de₂ : Fin m₂ → ℤ} {e₂ f₂ : Fin m₂ → Bool × ι × ρ → ℝ}

/-- The lines of a frame are independent. -/
theorem IsLagrangianFrame.linearIndependent (hM : IsSymplecticEmbedding n deg deg' M)
    (h : IsLagrangianFrame n deg M L de e f) : LinearIndependent ℝ e :=
  (GluedState.linearIndependent_frame hM.linearIndependent h.2.2.1 h.2.2.2.1).comp _
    (Sum.inr_injective.comp Sum.inl_injective)

/-- **Two frames for one subspace** have equally many even lines. -/
theorem IsLagrangianFrame.card_even_eq (hM : IsSymplecticEmbedding n deg deg' M)
    (h : IsLagrangianFrame n deg M L de e f) (h₂ : IsLagrangianFrame n deg M L de₂ e₂ f₂) :
    Fintype.card {r // Even (de r)} = Fintype.card {r // Even (de₂ r)} :=
  le_antisymm
    (card_le_of_span_le (h.linearIndependent hM) (fun r y => (h.2.1 r y).1)
      (fun r y => (h₂.2.1 r y).1) (h.1.trans h₂.1.symm).le Even)
    (card_le_of_span_le (h₂.linearIndependent hM) (fun r y => (h₂.2.1 r y).1)
      (fun r y => (h.2.1 r y).1) (h₂.1.trans h.1.symm).le Even)

end FieldTheoryResults.BVBFV
