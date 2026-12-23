/-
The leading term of the Århus integral on realisations of trivalent graphs.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs
import Canon.Lemmas.Links2.Proofs.Jacobi.Union
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.Proofs.PuncturedRealisation
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.LinkedValue

/-!
# The Århus integral on realised graphs

Y-graphs in an integral homology sphere which realise a trivalent graph with `2 m` vertices have an
alternating sum of surgeries.  Off a ball the surgeries are cobordisms between discs, whose values
of the LMO functor are the values of the Århus integral.  So the integral of the alternating sum has
no term of degree less than `m`, and the term of degree `m` is the graph.

## Main results

* `Aarhus.Universality.isYBracket_of_isGraphRealisation`
-/

open FiniteTypeFoundations Jacobi Manifold3
open FurtherTheorems.FiniteTypeHomologySphere (noLegs exists_isLeafBracket_of_isGraphRealisation)
open scoped Manifold

noncomputable section

namespace Aarhus.Universality

/-- The part of internal degree `2 d` of a series of trivalent graphs is its term of degree `d`. -/
theorem component_iDegreePart_ofClosed (d : ℕ) (y : Space.Completed ℚ) :
    GradedCompletion.component (DiagramSpace.degreePart ℚ (Fin 0 ⊕ Fin 0)) d
      (JacobiSeries.iDegreePart ℚ _ (2 * d) (JacobiSeries.yPart ℚ _ (JacobiSeries.ofClosed _ y))) =
        DiagramSpace.ofSpace ℚ Empty.elim (GradedCompletion.component (Space.degreePart ℚ) d y) := by
  simp only [JacobiSeries.iDegreePart, JacobiSeries.yPart, JacobiSeries.ofClosed,
    GradedCompletion.component_mapL]
  have hy : GradedCompletion.component (Space.degreePart ℚ) d y ∈ Space.degreePart ℚ d :=
    GradedCompletion.component_mem d y
  generalize GradedCompletion.component (Space.degreePart ℚ) d y = a at hy ⊢
  induction hy using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨G, rfl⟩ := ha
    have hG : DiagramSpace.IsSubstantial Set.univ G (Empty.elim : Empty → Fin 0 ⊕ Fin 0) :=
      fun l => l.elim
    rw [DiagramSpace.ofSpace_of, DiagramSpace.keep_of, if_pos hG, DiagramSpace.keep_of,
      if_pos (Nat.card_fin _)]
  | zero => simp only [map_zero]
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul r a _ ha => simp only [map_smul, ha]

/-- A graph without legs gives the same coloured diagram whatever names its legs. -/
theorem of_noLegs {n : ℕ} (D : Diagram (Fin n) Empty) :
    DiagramSpace.of ℚ (noLegs D) (Fin.elim0 : Fin 0 → Fin 0 ⊕ Fin 0) =
      DiagramSpace.ofSpace ℚ Empty.elim (Space.of ℚ n D) := by
  rw [DiagramSpace.ofSpace_of]
  exact DiagramSpace.of_map D (Equiv.refl _) _ _ _ fun l => l.elim

/-- **The Århus integral on realised graphs.**  Y-graphs in an integral homology sphere which realise
a trivalent graph with `2 m` vertices have an alternating sum of surgeries, and the integral of every
such sum is the graph in degree `m` and zero in the degrees below `m`. -/
theorem isYBracket_of_isGraphRealisation
    {Z : (HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ}
    (hZ : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (hM : IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ),
      IsValue M z → Space.Completed.baseChange (algebraMap ℚ ℂ)
        (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = z)
    {m : ℕ} {M : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier) {D : Diagram (Fin (2 * m)) Empty}
    {S : Fin (2 * m) → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    (hS : Clasper.IsGraphRealisation D S) :
    (∃ κ x, IsYBracket ℚ S κ x) ∧ ∀ κ x, IsYBracket ℚ S κ x →
      Z x ∈ GradedCompletion.degreeGE (Space.degreePart ℚ) m ∧
        GradedCompletion.component (Space.degreePart ℚ) m (Z x) = Space.of ℚ (2 * m) D := by
  refine ⟨exists_isYBracket ℚ hM hS.1 hS.2.1, ?_⟩
  rintro κ _ ⟨U, W, hW, hκ, hU, hs, rfl⟩
  have : ConnectedSpace M.carrier := by
    obtain ⟨-, -, -, -, h, -⟩ := hM
    exact h
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
  obtain ⟨M₀, N, P, C, c, hN, hC, hfil, hbr⟩ :=
    exists_isLeafBracket_of_isGraphRealisation hS hM (fun a => (hκ a).2) hU hW hs
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_lmoFunctor_proved.1
  obtain ⟨-, huniq, -, hgraded⟩ := isDegreeLE_iff_exists_linearMap_lmo_graded Φ hΦ hΦ' 1 1
    (g := 0) (f := 0) rfl rfl M₀
  obtain ⟨F, hF, hT, -, -, hclosed⟩ := exists_lmoFunctor_proved.2 Φ hΦ hΦ'
  choose z hz hzu using huniq
  -- the values are those of the closed manifolds
  have hy : ∀ s, (z (c s)).1 = JacobiSeries.ofClosed _
      (Z (Finsupp.single (HomologySphereClass.mk (W s) (hW s)) 1)) := fun s => by
    obtain ⟨-, z', y, hz', hzy, hval⟩ := (hclosed (c s).1 (C s) (hC s).1).2 (W s) (hC s).2
    rw [← hzu (c s) z' hz', hzy]
    refine congrArg _ (GradedCompletion.ext fun d =>
      Space.baseChange_rat_complex_injective (L := Empty) ?_)
    rw [← Space.Completed.component_baseChange, ← Space.Completed.component_baseChange]
    exact congrArg _ (hZ (W s) (hW s) _ ((hval _).2 rfl)).symm
  -- each term of the integral is a part of the combination of the values
  set x : yGraphClass M₀ →₀ ℚ := ∑ s : Finset (Fin (2 * m)),
    (-1 : ℚ) ^ s.card • Finsupp.single (c s) 1 with hx
  have hterm : ∀ d, DiagramSpace.ofSpace ℚ (Empty.elim : Empty → Fin 0 ⊕ Fin 0)
      (GradedCompletion.component (Space.degreePart ℚ) d (Z (∑ s : Finset (Fin (2 * m)),
        (-1 : ℚ) ^ s.card • Finsupp.single (HomologySphereClass.mk (W s) (hW s)) 1))) =
      GradedCompletion.component _ d (Finsupp.linearCombination ℚ (fun c =>
        JacobiSeries.iDegreePart ℚ _ (2 * d) (JacobiSeries.yPart ℚ _ (z c).1)) x) := fun d => by
    simp only [hx, map_sum, map_smul, Finsupp.linearCombination_single, one_smul, hy,
      component_iDegreePart_ofClosed]
  have hinj := Function.LeftInverse.injective
    (Published2.Links.DiagramUnion.uncolour_ofSpace (R := ℚ) (Empty.elim : Empty → Fin 0 ⊕ Fin 0)
      fun l => l.elim)
  refine ⟨GradedCompletion.mem_degreeGE.2 fun d hd => hinj ?_, hinj ?_⟩
  · rw [hterm, ((hgraded z hz (2 * d)).2.1 x (yFiltration_antitone M₀ (by omega) hfil)).2
      (yFiltration_antitone M₀ (by omega) hfil), map_zero, map_zero]
  · obtain ⟨σ, hval⟩ := FurtherTheorems.LMOFunctor.exists_value_of_isLeafBracket
    rw [hterm, hval hΦ hΦ' (g := 0) (f := 0) (w := 1) (v := 1) rfl rfl hz (fun l => l.elim0)
      (fun l => l.elim0) hN hbr, ← of_noLegs, neg_neg, one_pow, mul_one, pow_mul, Int.units_sq,
      one_pow, Units.val_one, one_smul, JacobiSeries.ofDiagram,
      GradedCompletion.component_ofHomogeneous]
    exact if_pos (by simp)

end Aarhus.Universality
