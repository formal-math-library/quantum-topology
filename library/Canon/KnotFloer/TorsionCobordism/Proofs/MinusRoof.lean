/-
Minus knot Floer homology from the comparison of the filtered complex with a grid complex.
-/
import Canon.Grid.MarkedMinusHomology
import Canon.KnotFloer.TorsionCobordism.Proofs.MinusEntries
import Canon.Lemmas.Grid.EulerCharacteristicKnot
import Canon.Lemmas.MixedLemmas.KnotFloer.FilteredRoof
import Canon.Lemmas.MixedLemmas.KnotFloer.GridPart

/-!
# Minus knot Floer homology under a roof

Let the complex `CF⁻` over `F₂[v]` that counts disks with the power `v^{n_z}`, filtered by `w`, be
quasi-isomorphic to the filtered grid complex of a diagram with one component.  Then the homologies
of the associated graded complexes are isomorphic: the homology of `CFK⁻` is minus grid homology.

## Main results

* `MixedLemmas.KnotFloer.nonempty_linearEquiv_of_filteredQuasiIsomorphic`.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.Link

open scoped Manifold ContDiff

noncomputable section

namespace MixedLemmas.KnotFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  [Finite ↥(torus a ∩ torus b)]
  {M : ↥(torus a ∩ torus b) → ℤ} {A : ↥(torus a ∩ torus b) → Fin 1 → ℚ}

/-- The level of a monomial in one variable. -/
theorem monomialLevel_id {Γ : Type*} (A : Γ → Fin 1 → ℚ) (x : Γ) (m : Fin 1 →₀ ℕ) :
    monomialLevel id A x m 0 = A x 0 - m 0 := by
  simp [monomialLevel, Finset.filter_true_of_mem, Fin.eq_zero]

/-- The levels of the complex consist of the monomials within them. -/
theorem mem_alexanderLevel_iff {Γ : Type*} {A : Γ → Fin 1 → ℚ} (s : ℚ)
    (v : Γ →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    v ∈ alexanderLevel id A (fun _ => s) ↔
      v ∈ monomialSpan fun x m => monomialLevel id A x m 0 ≤ s := by
  rw [MinusLaws.mem_alexanderLevel_iff]
  refine ⟨fun h x m hm => h x m (MvPolynomial.mem_support_iff.2 hm) 0, fun h x m hm j => ?_⟩
  rw [Subsingleton.elim j 0]
  exact h x m (MvPolynomial.mem_support_iff.1 hm)

/-- **The associated graded object of the filtered complex** is the complex `CFK⁻`. -/
theorem isGradedPart_minusDifferential
    (h : IsGrading a b (fun _ : Fin 1 => z) (fun _ : Fin 1 => w) J id M A)
    (hw : w ∈ offCurves a b)
    (hle : ∀ s, ∀ c ∈ alexanderLevel id A s,
      minusDifferential a b (fun _ : Fin 1 => z) J c ∈ alexanderLevel id A s) :
    IsGradedPart (fun s => monomialSpan fun x m => monomialLevel id A x m 0 ≤ s)
      (fun s => monomialSpan fun x m => monomialLevel id A x m 0 < s)
      (minusDifferential a b (fun _ : Fin 1 => z) J).toAddMonoidHom
      (IsMinusHomology.differential a b w z J).toAddMonoidHom
      (levelPart fun x m => monomialLevel id A x m 0) := by
  refine isGradedPart_of_single (fun x y m hm => ?_) fun x y m hm => ?_
  · rw [MvPolynomial.mem_support_iff, coeff_differential h hw] at hm
    rw [monomialLevel_id]
    by_contra h0
    exact hm (if_neg h0)
  · rw [LinearMap.sub_apply, Finsupp.sub_apply, MvPolynomial.mem_support_iff,
      MvPolynomial.coeff_sub, coeff_differential h hw] at hm
    rw [monomialLevel_id]
    split_ifs at hm with h0
    · exact absurd (sub_self _) hm
    · refine lt_of_le_of_ne ?_ h0
      rw [sub_zero] at hm
      have hx : (Finsupp.single x 1 : _ →₀ MvPolynomial (Fin 1) (ZMod 2)) ∈
          alexanderLevel id A fun _ => A x 0 :=
        Submodule.subset_span ⟨x, 0, fun j => by simp [Subsingleton.elim j 0], by simp⟩
      rw [← monomialLevel_id]
      exact (mem_alexanderLevel_iff _ _).1 (hle _ _ hx) y m hm

/-- An additive map that commutes with the variable is linear over the polynomials in it. -/
theorem map_rename_smul {n : ℕ} {i : Fin n} {H H' : Type*} [AddCommGroup H] [AddCommGroup H']
    [Module (MvPolynomial (Fin n) (ZMod 2)) H] [Module (MvPolynomial (Fin 1) (ZMod 2)) H']
    {Φ : H →+ H'} (h : ∀ x, Φ ((MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • x) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • Φ x)
    (p : MvPolynomial (Fin 1) (ZMod 2)) (x : H) :
    Φ (MvPolynomial.rename ![i] p • x) = p • Φ x := by
  induction p using MvPolynomial.induction_on generalizing x with
  | C a =>
    obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
    · simp
    · simp
  | add p q hp hq => rw [map_add, add_smul, map_add, hp, hq, add_smul]
  | mul_X p j hp =>
    rw [Subsingleton.elim j 0, map_mul, MvPolynomial.rename_X, mul_smul, hp, mul_smul]
    exact congrArg _ (h x)

/-- **Minus knot Floer homology is minus grid homology** when the filtered complex is
quasi-isomorphic to the grid complex. -/
theorem nonempty_linearEquiv_of_filteredQuasiIsomorphic {n : ℕ} {G : _root_.Grid.Diagram n}
    (hG : ∀ i j, G.comp i = G.comp j) (i : Fin n)
    (h : IsGrading a b (fun _ : Fin 1 => z) (fun _ : Fin 1 => w) J id M A)
    (hw : w ∈ offCurves a b)
    (hle : ∀ s, ∀ c ∈ alexanderLevel id A s,
      minusDifferential a b (fun _ : Fin 1 => z) J c ∈ alexanderLevel id A s)
    (hdd : minusDifferential a b (fun _ : Fin 1 => z) J ∘ₗ
      minusDifferential a b (fun _ : Fin 1 => z) J = 0)
    (hroof : letI := (MvPolynomial.rename fun _ : Fin 1 => i :
        MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
      _root_.Grid.FilteredQuasiIsomorphic (fun _ : Fin 1 => Pi.single (G.comp i) (1 : ℚ))
        (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
        (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
          (MvPolynomial (Fin 1) (ZMod 2)))
        ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
          (MvPolynomial (Fin 1) (ZMod 2)))
        (maslovPiece M) (fun s => alexanderLevel id A fun _ => s (G.comp i))
        (minusDifferential a b (fun _ : Fin 1 => z) J)) :
    Nonempty (G.markedMinusHomology (ZMod 2) (fun _ => 1) ![i] ≃ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      _root_.Grid.endHomology (IsMinusHomology.differential a b w z J)) := by
  have := G.subsingleton_component_of_forall_comp_eq hG
  have hdG : ∀ v, G.gridDifferential (ZMod 2) (fun _ => 1)
      (G.gridDifferential (ZMod 2) (fun _ => 1) v) = 0 := by
    rw [G.gridDifferential_of_two_eq_zero _ _ (by decide)]
    exact LinearMap.congr_fun
      (G.differential_comp_differential_of_two_eq_zero (ZMod 2) (by decide) fun _ => 1)
  let _ := (MvPolynomial.rename fun _ : Fin 1 => i : MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2]
    MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
  have hmono : ∀ {Γ : Type} {k : ℕ} (deg : Γ → (Fin k →₀ ℕ) → ℚ),
      Monotone fun s => monomialSpan fun x m => deg x m ≤ s :=
    fun deg s t hst c hc x m hm => (hc x m hm).trans hst
  have hX : ∀ v : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2),
      (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • v =
        (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • v := fun v => Finsupp.ext fun x =>
    (congrArg (· * v x) (MvPolynomial.rename_X (fun _ : Fin 1 => i) 0).symm).trans
      (Algebra.smul_def _ _).symm
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_of_filteredQuasiIsomorphic
    (r := (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)))
    (r' := (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)))
    (fun j => by rw [Subsingleton.elim j (G.comp i), Pi.single_eq_same]) hroof
    hdG (fun v => LinearMap.congr_fun hdd v) (isGradedPart_gridDifferential G (G.comp i))
    (isGradedPart_minusDifferential h hw hle)
    (fun s => AddSubgroup.ext fun v => (mem_alexanderFiltration_iff G (G.comp i) s v).symm)
    (fun s => AddSubgroup.ext fun v => (mem_alexanderLevel_iff s v).symm) (hmono _) (hmono _)
    (fun s v => mem_monomialSpan_lt_iff) (fun s v => mem_monomialSpan_lt_iff) hX (fun v => rfl)
    (levelPart_X_smul i fun x m => by
      rw [monomialLevel_single_add, if_pos rfl])
    (levelPart_X_smul 0 fun x m => by
      rw [monomialLevel_single_add]
      exact congrArg _ (if_pos rfl))
  exact ⟨{ Φ with map_smul' := map_rename_smul (Φ := Φ.toAddMonoidHom) hΦ }⟩

end MixedLemmas.KnotFloer
