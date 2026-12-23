/-
Lemmas only: new labels for a family of perturbations, with repeated templates.
-/
import Canon.Lemmas.BareCurves.Exact.Basic
import Canon.Lemmas.BareCurves.Exact.MovedFields
import Canon.Lemmas.BareCurves.Exact.NewLabels

/-!
# Repeated templates

The labels of a family of perturbations may be sums: then each template is repeated, and the parts
of its labels are labels of their own.  Such labels near the old ones give a family of perturbations
near the old one.

## Main result

* `BareCurves.Family.IsGivenBy.exists_isChange_comp`
-/

open AlgebraicTopology Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Combinations of repeated vectors. -/
theorem sum_smul_comp {N N' : ℕ} {G : Type*} [AddCommGroup G] [Module ℝ G] (π : Fin N' → Fin N)
    (c : Fin N' → ℝ) (f : Fin N → G) :
    ∑ l, c l • f (π l) = ∑ j, (∑ l with π l = j, c l) • f j := by
  rw [← Finset.sum_fiberwise Finset.univ π]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun l hl => by rw [(Finset.mem_filter.1 hl).2]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X} {O : Set X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V} {A : Set T} {N : ℕ}
  {R : Fin N → EndoField E X} {W : Fin N → Set X}

omit [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Repeated templates move structures by the sums of their coefficients. -/
theorem movedField_comp {N' : ℕ} (π : Fin N' → Fin N) (J' : EndoField E X) (c : Fin N' → ℝ) :
    movedField (R ∘ π) J' c = movedField R J' fun j => ∑ l with π l = j, c l :=
  funext fun x => congrArg (conjugateStructure (E := E) _)
    (sum_smul_comp π c fun j => structureAt (R j) x)

/-- **New labels for repeated templates**, near the old ones, give a family of perturbations near
the old one. -/
theorem Family.IsGivenBy.exists_isChange_comp (h : IsTamedFamily w σ J J₀ i) (hA : IsCompact A)
    {Λ : Family σ J J₀ (range i)} {ρ : T → BareMap (range i) → ℝ}
    (hρ : IsMapContinuous σ J (range i) ρ) {D : Labels σ J (range i) Λ.number (Fin N → ℝ)}
    (hg : Λ.IsGivenBy O ρ R W D) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (N' : ℕ) (π : Fin N' → Fin N) (W' : Fin N' → Set X)
      (D' : Labels σ J (range i) Λ.number (Fin N' → ℝ)), IsWindowed (range i) O (R ∘ π) W' →
      (∃ C, ∀ t u k p, ‖D'.label t u k p‖ ≤ C) →
      (∀ t u k p j, |∑ l with π l = j, D'.label t u k p l - D.label t u k p j| ≤ δ) →
      (∀ t u, ρ t u ≤ 1 → ∀ k p j, ∑ l with π l = j, D'.label t u k p l = D.label t u k p j) →
      ∃ (Λ' : Family σ J J₀ (range i)) (D₁ : Labels σ J (range i) Λ'.number (Fin N' → ℝ))
        (e : Fin Λ'.number ≃ Fin Λ.number),
        (∀ t u k p, D₁.label t u k p = D'.label t u (e k) p) ∧ Λ'.IsGivenBy O ρ (R ∘ π) W' D₁ ∧
          Λ.IsChange Λ' A O ρ ε R D (R ∘ π) D₁ := by
  obtain ⟨r, hr, hu⟩ := hg.exists_isUnit
  obtain ⟨η, hη, h1⟩ := h.exists_forall_isWithin_movedField hA hg.isWindowed.isTemplate
    (S := {c | ∃ t u k p, D.label t u k p = c}) hr (by
      rintro _ ⟨t, u, k, p, rfl⟩ c hc
      exact hu t u k p c hc) hε
  refine ⟨min (r / 2) η, by positivity, fun N' π W' D' hW' ⟨C, hC⟩ hD hDρ => ?_⟩
  let f (c : Fin N' → ℝ) (j : Fin N) : ℝ := ∑ l with π l = j, c l
  have hf (c c' : Fin N' → ℝ) : ‖f c - f c'‖ ≤ N' * ‖c - c'‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
      rw [Pi.sub_apply, ← Finset.sum_sub_distrib]
      refine (norm_sum_le_of_le _ fun l _ => norm_le_pi_norm (c - c') l).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N')
  have h2 (t u k p) : ‖f (D'.label t u k p) - D.label t u k p‖ ≤ min (r / 2) η :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => hD t u k p j
  -- the structures
  have h3 (c : Fin N' → ℝ) (x : X) : ∑ l, c l • structureAt ((R ∘ π) l) x =
      ∑ j, f c j • structureAt (R j) x := sum_smul_comp π c fun j => structureAt (R j) x
  have h4 (J' : EndoField E X) (c : Fin N' → ℝ) :
      movedField (R ∘ π) J' c = movedField R J' (f c) := movedField_comp π J' c
  have h5 (t u) (hρ : ρ t u ≤ 1) (k p) : f (D'.label t u k p) = D.label t u k p :=
    funext fun j => hDρ t u hρ k p j
  have h6 (t u k p x) (hρ : ρ t u ≤ 1 ∨ x ∉ O) :
      movedField (R ∘ π) (J₀ t) (D'.label t u k p) x = movedField R (J₀ t) (D.label t u k p) x := by
    obtain h | h := hρ
    · rw [h4, h5 t u h]
    · have h5 (j) : R j x = 0 := by
        obtain ⟨C, -, hC, hRC⟩ := hg.isWindowed.exists_support j
        exact hRC x fun hx => h (hC hx).2
      rw [h4, movedField_eq fun j => .inr (h5 j), movedField_eq fun j => .inr (h5 j)]
  obtain ⟨r', hr', hrr, hrC⟩ : ∃ r' > 0, N' * r' ≤ r / 2 ∧ |C| + r' ≤ r'⁻¹ := by
    refine ⟨min (r / 2 / (N' + 1)) (|C| + 1)⁻¹, by positivity, ?_, ?_⟩
    · calc _ ≤ (N' + 1) * (r / 2 / (N' + 1)) := by
            gcongr
            · linarith
            · exact min_le_left _ _
        _ = _ := mul_div_cancel₀ _ (by positivity)
    · have h7 : (|C| + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg C])
      refine le_trans (?_ : _ ≤ |C| + 1) ?_
      · gcongr
        exact (min_le_right _ _).trans h7
      · rw [le_inv_comm₀ (by positivity) (by positivity)]
        exact min_le_right _ _
  have h7 (t u k p) (c : Fin N' → ℝ) (hc : ‖c - D'.label t u k p‖ ≤ r') : ‖c‖ ≤ r'⁻¹ ∧
      ∀ x, IsUnit (1 + ∑ l, c l • structureAt ((R ∘ π) l) x : E →L[ℝ] E) := by
    refine ⟨?_, fun x => ?_⟩
    · linarith [norm_le_norm_add_norm_sub' c (D'.label t u k p), hC t u k p, le_abs_self C]
    · rw [h3]
      refine (hu t u k p _ ?_).2 x
      have h8 := norm_sub_le_norm_sub_add_norm_sub (f c) (f (D'.label t u k p)) (D.label t u k p)
      have h9 := (hf c (D'.label t u k p)).trans
        (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg N'))
      linarith [(h2 t u k p).trans (min_le_left _ _)]
  refine ⟨Λ.withLabels D' hW'.isTemplate h.isTamed
    (fun t => (h.isSmoothFamily t).isAlmostComplexStructure)
    (fun t => (h.isSmoothFamily' t).isAlmostComplexStructure)
    (fun t K hK ε hε => (h.isSmoothFamily' t).eventually_forall_isWithin
      (h.isSmoothFamily t).isAlmostComplexStructure (h.isTamed t) hK hε)
    (fun t u k p => (h7 t u k p _ (by rw [sub_self, norm_zero]; exact hr'.le)).2) hρ
    (fun t u h0 h1 k p => by rw [h4, h5 t u h1.le, hg.branch_eq t u h0]), D', .refl _,
    fun _ _ _ _ => rfl, ⟨hW', ⟨r', hr', h7⟩, fun t u h0 k p => if_pos h0⟩,
    1, (Equiv.prodUnique _ _).symm, fun t u (k : Fin Λ.number) p x => ?_⟩
  have h8 (B : EndoField E X) (hB : B = if 0 < ρ t u then movedField (R ∘ π) (J₀ t)
      (D'.label t u k p) else Λ.branch t u k p) : (ρ t u ≤ 1 ∨ x ∉ O → B x = Λ.branch t u k p x) ∧
      (t ∈ A → IsWithin (σ t) (J t) ε x (B x) (Λ.branch t u k p x) ∧ IsWithin (σ t) (J t) ε x
        (∑ l, D'.label t u k p l • (R ∘ π) l x) (∑ j, D.label t u k p j • R j x)) := by
    have h9 (ht : t ∈ A) := h1 t ht _ ⟨t, u, k, p, rfl⟩ _ ((h2 t u k p).trans (min_le_right _ _)) x
    have h10 : ∑ l, D'.label t u k p l • (R ∘ π) l x = ∑ j, f (D'.label t u k p) j • R j x :=
      h3 (D'.label t u k p) x
    rw [h10]
    split_ifs at hB with h0
    · rw [hB, hg.branch_eq t u h0]
      exact ⟨h6 t u k p x, fun ht => by rw [h4]; exact h9 ht⟩
    · rw [hB]
      exact ⟨fun _ => rfl, fun ht => ⟨isWithin_self (h.isTamed t) _ _ _, (h9 ht).2⟩⟩
  exact h8 _ rfl

end BareCurves
