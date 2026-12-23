import Canon.Lemmas.Checks.SimplicialTorsion.Proofs.Comparison
import Canon.Lemmas.SpineCalculus.Torsion.Homology
import Canon.Lemmas.Triangulation.TorsionMoves

/-!
# The torsion of a closed 3-manifold does not depend on the triangulation

The twisted torsion of a closed 3-manifold, computed from a finite triangulation with lifts of its
simplices and an order of the basis, is determined by the representation `ρ` up to the scalars
`± det (ρ g)`, and each of them occurs.

## Main results

* `Checks.SimplicialTorsion.exists_eq_det_mul_or`: two torsions differ by such a scalar.
* `Checks.SimplicialTorsion.isSimplicialTorsion_iff`: the torsions are the multiples of one of them
  by these scalars.

## See more

* S. Friedl, S. Vidussi, *A survey of twisted Alexander polynomials*, 2.1
-/

noncomputable section

open Matrix

namespace Checks.SimplicialTorsion

open SpineCalculus SpineCalculus.Torsion SpineCalculus.Singular
open SpineCalculus.Singular.LocalSystem TriangulationB

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type} [Field F] {r : ℕ}
  (γ γ' : ∀ x, Path.Homotopic.Quotient x₀ x)
  (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F)

/-- Acyclicity of the twisted complex does not depend on the triangulation. -/
theorem acyclic_of_acyclic (T T' : TriangulationB X) (h : (T.twistedChainComplex ρ γ).Acyclic) :
    (T'.twistedChainComplex ρ γ).Acyclic := by
  set ℒ := ofRepresentation γ ρ
  have hb : ∀ U : TriangulationB X, ℒ.boundaryMatrix U = U.twistedBoundary ρ γ :=
    fun U => funext (boundaryMatrix_ofRepresentation U γ ρ)
  obtain ⟨N, hN⟩ := (ℒ.eventually_isFineFor T T').exists
  obtain ⟨hs0, hs⟩ := ℒ.comparisonMatrix_surjective hN
  have hf := ℒ.boundaryMatrix_mul_comparisonMatrix hN
  rw [hb] at hs0
  rw [hb, hb] at hs
  rw [hb, hb] at hf
  have hT := (_root_.Torsion.acyclic_matrixComplex_iff_forall_exists (T.twistedBoundary ρ γ)
    (T.twistedBoundary_mul_twistedBoundary ρ γ)).1 h
  refine (_root_.Torsion.acyclic_matrixComplex_iff_forall_exists (T'.twistedBoundary ρ γ)
    (T'.twistedBoundary_mul_twistedBoundary ρ γ)).2 ⟨fun x => ?_, fun i x hx => ?_⟩
  · obtain ⟨y, w, rfl⟩ := hs0 x
    obtain ⟨v, rfl⟩ := hT.1 y
    exact ⟨ℒ.comparisonMatrix T T' N 1 *ᵥ v + w, by
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, hf]⟩
  · obtain ⟨y, w, hy, rfl⟩ := hs i x hx
    obtain ⟨v, rfl⟩ := hT.2 i y hy
    exact ⟨ℒ.comparisonMatrix T T' N (i + 1 + 1) *ᵥ v + w, by
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, hf]⟩

/-- Other lifts change the torsion by the ambiguity. -/
theorem exists_twistedTorsion_lifts (T : TriangulationB X) {N : ℕ → ℕ}
    (e : ∀ n, T.Simplex n × Fin r ≃ Fin (N n)) :
    ∃ u ∈ ambiguity ρ, T.twistedTorsion ρ γ' e = (u : F) * T.twistedTorsion ρ γ e := by
  obtain ⟨g, hg⟩ := T.exists_det_eq_prod_det_liftChangeMatrix ρ γ γ' T.numVertices
  refine ⟨_, detRange_le ρ ⟨g, rfl⟩, Eq.trans ?_ (congrArg (· * _) hg.symm)⟩
  exact _root_.Torsion.acyclicTorsion_matrixComplex_conj (fun n => T.twistedBoundary ρ γ n)
    (T.twistedBoundary_mul_twistedBoundary ρ γ) (fun n => T.twistedBoundary ρ γ' n)
    (T.twistedBoundary_mul_twistedBoundary ρ γ') (fun n => T.liftChangeMatrix ρ γ γ' n)
    (fun n => T.isUnit_det_liftChangeMatrix ρ γ γ' n)
    (fun n => T.liftChangeMatrix_mul_twistedBoundary ρ γ γ' n) e T.numVertices
    (T.eq_zero_of_numVertices_lt e)

variable [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- Two triangulations of a closed 3-manifold have the same torsion up to the ambiguity. -/
theorem exists_twistedTorsion_eq (T T' : TriangulationB X) {N N' : ℕ → ℕ}
    (e : ∀ n, T.Simplex n × Fin r ≃ Fin (N n)) (e' : ∀ n, T'.Simplex n × Fin r ≃ Fin (N' n)) :
    ∃ u ∈ ambiguity ρ, T'.twistedTorsion ρ γ e' = (u : F) * T.twistedTorsion ρ γ e := by
  by_cases h : (T.twistedChainComplex ρ γ).Acyclic
  · have h' := acyclic_of_acyclic γ ρ T T' h
    set ℒ := ofRepresentation γ ρ
    have hb : ∀ U : TriangulationB X, ℒ.boundaryMatrix U = U.twistedBoundary ρ γ :=
      fun U => funext (boundaryMatrix_ofRepresentation U γ ρ)
    obtain ⟨M, hM⟩ := (ℒ.eventually_isFineFor T T').exists
    have hf := ℒ.boundaryMatrix_mul_comparisonMatrix hM
    have hc := ℒ.coneTorsion_eq T T' hM
    rw [hb, hb] at hf hc
    obtain ⟨-, s, hs⟩ := exists_torsion_eq_matTorsion_coneMat_mul
      (hM := T.twistedBoundary_mul_twistedBoundary ρ γ)
      (hM' := T'.twistedBoundary_mul_twistedBoundary ρ γ) e e' (k := fun _ => 0)
      (_root_.Torsion.emptyHomologyBasis _ h) (_root_.Torsion.emptyHomologyBasis _ h') _ hf
      (fun i j => j.elim0) (m := T.numVertices + T'.numVertices)
      (fun i hi => isEmpty_simplex_prod T r (by omega))
      (fun i hi => isEmpty_simplex_prod T' r (by omega))
    refine ⟨Units.map (Int.castRingHom F : ℤ →* F) s * comparison ℒ T T',
      mul_mem (sign_mem ρ s) (comparison_mem γ ρ T T'), ?_⟩
    rw [hc] at hs
    refine (_root_.Torsion.acyclicTorsion_eq_torsion _ _).trans (hs.trans ?_)
    rw [← mul_assoc]
    exact congrArg _ (_root_.Torsion.acyclicTorsion_eq_torsion _ _).symm
  · have h' := mt (acyclic_of_acyclic γ ρ T' T) h
    refine ⟨1, one_mem _, ?_⟩
    rw [show T.twistedTorsion ρ γ e = 0 from (_root_.Torsion.acyclicTorsion_eq_zero_iff _
        T.numVertices (T.eq_zero_of_numVertices_lt e)).2 h,
      show T'.twistedTorsion ρ γ e' = 0 from (_root_.Torsion.acyclicTorsion_eq_zero_iff _
        T'.numVertices (T'.eq_zero_of_numVertices_lt e')).2 h', mul_zero]

/-- **The torsion of a closed 3-manifold is well defined.** Two torsions for the same
representation, with any triangulations, lifts and orders of the bases, differ by `± det (ρ g)` for
a class `g` of the fundamental group. -/
theorem exists_eq_det_mul_or {τ τ' : F} (h : IsSimplicialTorsion x₀ ρ τ)
    (h' : IsSimplicialTorsion x₀ ρ τ') : ∃ g : FundamentalGroup X x₀,
      τ' = (ρ g : Matrix (Fin r) (Fin r) F).det * τ ∨
        τ' = -((ρ g : Matrix (Fin r) (Fin r) F).det * τ) := by
  obtain ⟨T, γ, N, e, rfl⟩ := h
  obtain ⟨T', γ', N', e', rfl⟩ := h'
  obtain ⟨u, hu, hue⟩ := exists_twistedTorsion_eq γ ρ T T' e e'
  obtain ⟨v, hv, hve⟩ := exists_twistedTorsion_lifts γ γ' ρ T' e'
  obtain ⟨g, hg⟩ := mem_ambiguity.1 (mul_mem hv hu)
  refine ⟨g, ?_⟩
  rw [hve, hue, ← mul_assoc, ← Units.val_mul, ← neg_mul]
  exact hg.imp (fun e => by rw [e]) fun e => by rw [e]

/-- **The torsions of a closed 3-manifold.** For a representation `ρ` of positive rank, the torsions
are the products of any one of them with the scalars `± det (ρ g)`. -/
theorem isSimplicialTorsion_iff
    {ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin (r + 1)) F} {τ τ' : F}
    (h : IsSimplicialTorsion x₀ ρ τ) : IsSimplicialTorsion x₀ ρ τ' ↔
      ∃ g : FundamentalGroup X x₀, τ' = (ρ g : Matrix (Fin (r + 1)) (Fin (r + 1)) F).det * τ ∨
        τ' = -((ρ g : Matrix (Fin (r + 1)) (Fin (r + 1)) F).det * τ) := by
  have : Nonempty X := ⟨x₀⟩
  refine ⟨exists_eq_det_mul_or ρ h, ?_⟩
  rintro ⟨g, rfl | rfl⟩
  exacts [h.det_mul g, (h.det_mul g).neg]

end Checks.SimplicialTorsion

end
