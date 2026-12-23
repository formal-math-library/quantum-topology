/-
Every trivalent graph has a realisation in every three-manifold.
-/
import Canon.Clasper.GraphRealisation
import Canon.Lemmas.FiniteTypeFoundations.Realisation.Family
import Canon.Lemmas.Manifold.StandardFraming.EndChart

/-!
# Existence of realisations of trivalent graphs

* `Clasper.exists_isGraphRealisation`: every trivalent graph with cyclic orders at its vertices has
  a realisation by disjoint Y-graphs in every nonempty oriented three-manifold.
-/

open FiniteTypeFoundations FiniteTypeFoundations.Unfolding Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- **Every trivalent graph has a realisation** in every nonempty oriented three-manifold. -/
theorem exists_isGraphRealisation {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Nonempty M]
    (o : Manifold.Orientation (𝓡 3) M) {m : ℕ} (D : Jacobi.Diagram (Fin m) Empty) :
    ∃ S : Fin m → GraphClasper o (∅ : Set M), IsGraphRealisation D S := by
  -- an oriented ball
  obtain ⟨e, he, hei, -, -, heo⟩ :=
    Manifold.exists_endChart_subset (-o) isOpen_univ (mem_univ (Classical.arbitrary M))
  rw [Manifold.Orientation.neg_neg] at heo
  let D' : Jacobi.Diagram (Fin m) (Fin 0) :=
    D.map (Equiv.sumCongr (Equiv.refl _) (Equiv.equivOfIsEmpty Empty (Fin 0)))
  have hD : ∀ a, D'.pair (Sum.inl a) = Sum.inl (D.slotPair a) := fun a => by
    have h : D.pair (Sum.inl a) = Sum.inl (D.slotPair a) :=
      ((Equiv.sumEmpty (Fin m × Fin 3) Empty).symm_apply_apply _).symm
    exact (D.map_pair_apply _ (Sum.inl a)).trans (by rw [h]; rfl)
  obtain ⟨S, ends, χ, leafAt, φ, hY, hdis, hatlas, hbij, hslot, -, hballs, hball⟩ :=
    exists_placedFamily (g := 0) (f := 0) (oW := o) (J := e ∘ modelToEuclidean) D' Fin.elim0
      (he.contMDiff.comp modelToEuclidean.contDiff.contMDiff).contMDiffOn
      (hei.comp modelToEuclidean.injective).injOn fun p _ => (heo _).comp
        (preserves_modelToEuclidean p) (he.contMDiff.mdifferentiable (by simp) _)
        (modelToEuclidean.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) p)
  refine ⟨S, hY, hdis, ends, χ, leafAt, φ, hatlas, hbij, hslot, fun a _ b _ hab => hballs hab,
    fun a ha => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    hball a (D.slotPair a) (Finset.mem_filter.1 ha).2 (hD a)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun t => ?_⟩
  obtain ⟨e1, e2⟩ := h8 t 1 (by norm_num)
  obtain ⟨e3, e4⟩ := h8 t (3 / 2) (by norm_num)
  rw [show (4 / 5 + 1 / 5 : ℝ) = 1 by norm_num, Complex.ofReal_one, one_mul] at e1 e2
  rw [show (4 / 5 + 3 / 2 / 5 : ℝ) = 11 / 10 by norm_num] at e3 e4
  exact ⟨e1, e3, e2, e4⟩

end Clasper

end
