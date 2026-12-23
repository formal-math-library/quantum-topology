import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.InfinityCat.CoCartesianThree

/-!
# Factorisations through a coCartesian edge

## Main results

* `ComplementaryLemmas.InducedTuple.exists_factorisation`: the composite of an edge of a fibre and an edge
  with the image of a coCartesian edge factors through this coCartesian edge.
* `ComplementaryLemmas.InducedTuple.exists_homotopy_of_factorisation`: the factorisation is unique up to
  homotopy.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace ComplementaryLemmas.InducedTuple

open InfinityCat (IsCoCartesianEdge exists_simplex_of_innerFibration)

variable {M N : SSet.{u}} {p : M ⟶ N} [InnerFibration p] {u m f : M _⦋1⦌}

/-- The composite of an edge of a fibre with an edge `m` factors through a coCartesian edge with the
image of `m`. -/
theorem exists_factorisation (hf : IsCoCartesianEdge p f) (hum : M.δ 0 u = M.δ 1 m)
    (hfu : M.δ 1 f = M.δ 1 u) (hm : p.app _ m = p.app _ f)
    (hu : p.app _ u = N.σ 0 (N.δ 1 (p.app _ f))) :
    ∃ σ τ : M _⦋2⦌, M.δ 2 σ = u ∧ M.δ 0 σ = m ∧ M.δ 2 τ = f ∧ M.δ 1 τ = M.δ 1 σ ∧
      p.app _ σ = N.σ 0 (p.app _ f) ∧ p.app _ τ = N.σ 1 (p.app _ f) := by
  obtain ⟨σ, hσ, hσp⟩ := exists_simplex_of_innerFibration (m := 0) p 1 (by decide) (by decide)
    ![m, m, u] (fun a b hab ha hb => by
      fin_cases a <;> fin_cases b <;> simp_all) (N.σ 0 (p.app _ f)) (fun j hj => by
      fin_cases j
      · exact (δ_comp_σ_self_apply 0 _).trans hm.symm
      · exact absurd rfl hj
      · exact (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans hu.symm)
  have h₂ : M.δ 2 σ = u := hσ 2 (by decide)
  have h₁ : p.app _ (M.δ 1 σ) = p.app _ f := by
    rw [δ_naturality_apply, hσp]
    exact δ_comp_σ_succ_apply 0 _
  obtain ⟨τ, hτ₂, hτ₁, hτp⟩ := hf.exists_two_simplex (M.δ 1 σ)
    (by rw [hfu, ← h₂]; exact δ_comp_δ_self_apply (i := (1 : Fin 2)) σ) (N.σ 1 (p.app _ f))
    (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans h₁.symm)
  exact ⟨σ, τ, h₂, hσ 0 (by decide), hτ₂, hτ₁, hσp, hτp⟩

/-- Factorisations of homotopic edges are homotopic in the fibre. -/
theorem exists_homotopy_of_factorisation (hf : IsCoCartesianEdge p f) (hm : p.app _ m = p.app _ f)
    {H σ σ' τ τ' : M _⦋2⦌} (hH₀ : M.δ 0 H = M.σ 0 (M.δ 1 m)) (hH₁ : M.δ 1 H = M.δ 2 σ')
    (hH₂ : M.δ 2 H = M.δ 2 σ) (hσ₀ : M.δ 0 σ = m) (hσ₀' : M.δ 0 σ' = m) (hτ₂ : M.δ 2 τ = f)
    (hτ₂' : M.δ 2 τ' = f) (hτ₁ : M.δ 1 τ = M.δ 1 σ) (hτ₁' : M.δ 1 τ' = M.δ 1 σ')
    (hH : p.app _ H = N.σ 0 (N.σ 0 (N.δ 1 (p.app _ f)))) (hσ : p.app _ σ = N.σ 0 (p.app _ f))
    (hσ' : p.app _ σ' = N.σ 0 (p.app _ f)) (hτ : p.app _ τ = N.σ 1 (p.app _ f))
    (hτ' : p.app _ τ' = N.σ 1 (p.app _ f)) :
    ∃ K : M _⦋2⦌, M.δ 2 K = M.δ 0 τ ∧ M.δ 1 K = M.δ 0 τ' ∧ M.δ 0 K = M.σ 0 (M.δ 0 m) ∧
      p.app _ K = N.σ 0 (N.σ 0 (N.δ 0 (p.app _ f))) := by
  have d : ∀ (x : M _⦋3⦌) (i j : Fin 3), i ≤ j → M.δ i (M.δ j.succ x) = M.δ j (M.δ i.castSucc x) :=
    fun x i j h => δ_comp_δ_apply h x
  -- the horn on `H`, `σ'` and a degenerate triangle
  obtain ⟨α, hα, hαp⟩ := exists_simplex_of_innerFibration (m := 1) p 2 (by decide) (by decide)
    ![M.σ 0 m, σ', σ', H] (fun a b hab ha hb => by
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl ha
        | exact absurd rfl hb
        | exact absurd hab (by decide)
        | exact hσ₀'.trans (δ_comp_σ_self_apply 0 m).symm
        | exact hH₀.trans (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) m).symm
        | exact hH₁) (N.σ 0 (N.σ 0 (p.app _ f))) (fun j hj => by
      fin_cases j
      · exact (δ_comp_σ_self_apply 0 _).trans
          ((congrArg (N.σ 0) hm).symm.trans (σ_naturality_apply p 0 m).symm)
      · exact (δ_comp_σ_succ_apply 0 _).trans hσ'.symm
      · exact absurd rfl hj
      · exact (δ_comp_σ_of_gt_apply (i := 2) (j := 0) (by decide) _).trans
          ((congrArg (N.σ 0) (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _)).trans hH.symm))
  have hα₀ : M.δ 0 α = M.σ 0 m := hα 0 (by decide)
  have hα₁ : M.δ 1 α = σ' := hα 1 (by decide)
  have hα₃ : M.δ 3 α = H := hα 3 (by decide)
  have e₀ : M.δ 0 (M.δ 2 α) = m := (d α 0 1 (by decide)).trans
    ((congrArg (M.δ 1) hα₀).trans (δ_comp_σ_succ_apply 0 m))
  have e₁ : M.δ 1 (M.δ 2 α) = M.δ 1 σ' := (d α 1 1 le_rfl).trans (congrArg (M.δ 1) hα₁)
  have e₂ : M.δ 2 (M.δ 2 α) = M.δ 2 σ := (d α 2 2 le_rfl).symm.trans
    ((congrArg (M.δ 2) hα₃).trans hH₂)
  have e : p.app _ (M.δ 2 α) = N.σ 0 (p.app _ f) := by
    rw [δ_naturality_apply, hαp]
    exact (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans
      (congrArg (N.σ 0) (δ_comp_σ_succ_apply 0 _))
  -- the horn on `σ`, the new face of `α` and a degenerate triangle
  obtain ⟨β, hβ, hβp⟩ := exists_simplex_of_innerFibration (m := 1) p 1 (by decide) (by decide)
    ![M.σ 1 m, σ, M.δ 2 α, σ] (fun a b hab ha hb => by
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl ha
        | exact absurd rfl hb
        | exact absurd hab (by decide)
        | exact e₀.trans (δ_comp_σ_self_apply 1 m).symm
        | exact hσ₀.trans (δ_comp_σ_succ_apply 1 m).symm
        | exact e₂.symm) (N.σ 2 (N.σ 0 (p.app _ f))) (fun j hj => by
      fin_cases j
      · exact (δ_comp_σ_of_le_apply (i := 0) (j := 1) (by decide) _).trans
          ((congrArg (N.σ 1) ((δ_comp_σ_self_apply 0 _).trans hm.symm)).trans
            (σ_naturality_apply p 1 m).symm)
      · exact absurd rfl hj
      · exact (δ_comp_σ_self_apply 2 _).trans e.symm
      · exact (δ_comp_σ_succ_apply 2 _).trans hσ.symm)
  have hβ₀ : M.δ 0 β = M.σ 1 m := hβ 0 (by decide)
  have hβ₂ : M.δ 2 β = M.δ 2 α := hβ 2 (by decide)
  have hβ₃ : M.δ 3 β = σ := hβ 3 (by decide)
  have f₀ : M.δ 0 (M.δ 1 β) = M.σ 0 (M.δ 0 m) := (d β 0 0 le_rfl).trans
    ((congrArg (M.δ 0) hβ₀).trans (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) m))
  have f₁ : M.δ 1 (M.δ 1 β) = M.δ 1 σ' := (d β 1 1 le_rfl).symm.trans
    ((congrArg (M.δ 1) hβ₂).trans e₁)
  have f₂ : M.δ 2 (M.δ 1 β) = M.δ 1 σ := (d β 1 2 (by decide)).symm.trans (congrArg (M.δ 1) hβ₃)
  have f' : p.app _ (M.δ 1 β) = N.σ 1 (p.app _ f) := by
    rw [δ_naturality_apply, hβp]
    exact (δ_comp_σ_of_le_apply (i := 1) (j := 1) (by decide) _).trans
      (congrArg (N.σ 1) (δ_comp_σ_succ_apply 0 _))
  obtain ⟨γ, hγ₁, hγ₂, hγ₃, hγp⟩ := hf.exists_three_simplex (M.δ 1 β) τ' τ hτ₂
    (hτ₂'.trans hτ₂.symm) (f₂.trans hτ₁.symm) (f₁.trans hτ₁'.symm) (N.σ 1 (N.σ 1 (p.app _ f)))
    ((δ_comp_σ_self_apply 1 _).trans f'.symm) ((δ_comp_σ_succ_apply 1 _).trans hτ'.symm)
    ((δ_comp_σ_of_gt_apply (i := 2) (j := 1) (by decide) _).trans
      ((congrArg (N.σ 1) (δ_comp_σ_succ_apply 1 _)).trans hτ.symm))
  refine ⟨M.δ 0 γ, ?_, ?_, ?_, ?_⟩
  · exact (d γ 0 2 (by decide)).symm.trans (congrArg (M.δ 0) hγ₃)
  · exact (d γ 0 1 (by decide)).symm.trans (congrArg (M.δ 0) hγ₂)
  · exact (d γ 0 0 le_rfl).symm.trans ((congrArg (M.δ 0) hγ₁).trans f₀)
  · rw [δ_naturality_apply, hγp]
    exact (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) _).trans
      (congrArg (N.σ 0) (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) _))

end ComplementaryLemmas.InducedTuple
