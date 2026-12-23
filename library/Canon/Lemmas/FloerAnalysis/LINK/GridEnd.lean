/-
From a model of the complex of one grid presentation to the grid complex of another.
-/
import Canon.Grid.Complex
import Canon.Grid.Link
import Canon.Lemmas.FloerAnalysis.LINK.ModelChain
import Canon.Lemmas.Grid.FilteredMoves
import Canon.Lemmas.Grid.LabelledCromwell
import Canon.Lemmas.Grid.MoveInvariantGlue

/-!
# The grid end of a chain of models

Let the complex with one variable on every component be a model of a complex that is, up to
shifts, quasi-isomorphic to the grid complex of some presentation of the link.  As the grid
complexes of presentations are quasi-isomorphic, it is, with shifted gradings, quasi-isomorphic
to the grid complex of every presentation (Manolescu, Ozsváth, Szabó and Thurston, Theorem 1.2).

## Main results

* `FloerAnalysis.Link.IsModel.exists_filteredQuasiIsomorphic_of_presentsAt`.
-/

noncomputable section

open scoped Manifold

namespace FloerAnalysis.Link

open HeegaardFloer MvPolynomial
open _root_.Grid (Diagram)

variable {Γ H : Type} {r k : ℕ}

/-- **A model of the complex of one presentation is one of every presentation**, up to shifts. -/
theorem IsModel.exists_filteredQuasiIsomorphic_of_presentsAt {M₀ : Γ → ℤ} {A₀ : Γ → Fin r → ℚ}
    {δ₀ : (Γ →₀ MvPolynomial (Fin r) (ZMod 2)) →ₗ[MvPolynomial (Fin r) (ZMod 2)]
      (Γ →₀ MvPolynomial (Fin r) (ZMod 2))}
    {comp' : Fin k → Fin r} {u' : Fin r → Fin k} {M' : H → ℤ} {A' : H → Fin r → ℚ}
    {δ' : (H →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
      (H →₀ MvPolynomial (Fin k) (ZMod 2))}
    [Finite H] (hm : IsModel M₀ A₀ δ₀ comp' u' M' A' δ')
    {n n' : ℕ} {G : Diagram n} {G' : Diagram n'} {start : Fin r → Fin n}
    {start' : Fin r → Fin n'}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) r}
    (hG : G.PresentsAt start K) (hG' : G'.PresentsAt start' K)
    (e' : G'.Component ≃ Fin r) (he' : ∀ i, e' (G'.comp (start' i)) = i) {a' : ℤ}
    {b' : Fin r → ℚ}
    (h : Grid.FilteredQuasiIsomorphicAlong (fun i : Fin r => Pi.single i (1 : ℚ)) start' u'
      (fun d => (G'.maslovPiece (ZMod 2) d).toAddSubgroup)
      (fun s : Fin r → ℚ => G'.alexanderFiltration (ZMod 2) fun c => s (e' c))
      (G'.gridDifferential (ZMod 2) fun _ => 1) (maslovPiece fun x => M' x - a')
      (alexanderLevel comp' fun x => A' x - b') δ') :
    ∃ (a : ℤ) (b : Fin r → ℚ),
      letI := (MvPolynomial.rename start : MvPolynomial (Fin r) (ZMod 2) →ₐ[ZMod 2]
        MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
      Grid.FilteredQuasiIsomorphic (fun i : Fin r => Pi.single (G.comp (start i)) (1 : ℚ))
        (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
        (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
          (MvPolynomial (Fin r) (ZMod 2)))
        ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
          (MvPolynomial (Fin r) (ZMod 2)))
        (maslovPiece fun x => M₀ x - a)
        (fun s => alexanderLevel id (fun x => A₀ x - b) fun i => s (G.comp (start i))) δ₀ := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  obtain ⟨hu, hC, a, b, h₁⟩ := hm
  set c : Fin r ≃ G.Component := Equiv.ofBijective _ hG.bijective with hcdef
  have hc : ∀ i, G.comp (start i) = c i := fun i => rfl
  have he : ∀ i, c.symm (G.comp (start i)) = i := fun i => by rw [hc, Equiv.symm_apply_apply]
  have hlab : ∀ {m : ℕ} (D : Diagram m),
      D.gridDifferential (ZMod 2) (fun _ => 1) = D.differential (ZMod 2) fun _ => 1 :=
    fun D => D.gridDifferential_of_two_eq_zero (ZMod 2) _ h2
  -- the model, shifted so that it meets the roof of `G'`
  have h₃ := filteredQuasiIsomorphicAlong_shift h₁ (a' - a) (b' - b)
  rw [show (fun x => M' x - a - (a' - a)) = fun x => M' x - a' from funext fun x => by ring,
    show (fun x => A' x - b - (b' - b)) = fun x => A' x - b' from funext fun x => by abel] at h₃
  have h₄ := Grid.FilteredQuasiIsomorphicAlong.trans (g' := fun i => Pi.single (comp' i) (1 : ℚ))
    (fun i => by rw [hu i]) (isFilteredComplex_shift hC a' b') h h₃.symm
  -- invariance of the grid complex
  have h₅ := (Diagram.isMoveInvariant_filteredEquiv (ZMod 2)).of_lMoveEquiv
    (Diagram.lMoveEquiv_of_presentsAt K G G' start start' hG hG'
      (fun i => c.symm (G.comp i)) (fun i => e' (G'.comp i))
      (fun i => by rw [G.comp_next]) he (fun i => by rw [G'.comp_next]) he')
    c.symm (fun _ => rfl) e' (fun _ => rfl) start he start' he'
    (Grid.isSignFunction_of_two_eq_zero h2 fun _ => 1)
    (Grid.isSignFunction_of_two_eq_zero h2 fun _ => 1)
  rw [hlab] at h₄
  have h₆ := Grid.FilteredQuasiIsomorphicAlong.trans
    (g' := fun i => Pi.single (e' (G'.comp i)) (1 : ℚ)) (fun i => by rw [he' i])
    (G'.isFilteredComplex_labelled e' (Grid.isSignFunction_of_two_eq_zero h2 fun _ => 1)) h₅ h₄
  have h₇ := h₆.reindex c (g' := fun i : Fin r => Pi.single (G.comp (start i)) (1 : ℚ))
    fun i j => by simp [hc, Pi.single_apply]
  simp only [Equiv.apply_symm_apply] at h₇
  rw [← hlab] at h₇
  refine ⟨a' - a, b' - b, ?_⟩
  let _ := (MvPolynomial.rename start : MvPolynomial (Fin r) (ZMod 2) →ₐ[ZMod 2]
    MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
  have h₈ := h₇.restrictScalars (hu := rfl) (hu' := by
    rw [MvPolynomial.rename_id]
    rfl)
  simp only [hc]
  exact h₈

end FloerAnalysis.Link
