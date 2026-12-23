import Canon.FiniteTypeFoundations.LMOFunctor.Gaussian
import Canon.FiniteTypeFoundations.LMOFunctor.OpenDiagrams
import Canon.Lemmas.Aarhus.GaussianPerturbation
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianIteration
import Canon.Lemmas.Jacobi.TreeValues

/-!
# Gaussian series of coloured open diagrams read among all diagrams

The map from coloured open diagrams to diagrams with coloured legs respects the disjoint union
and the struts, so it carries a series that is Gaussian in all its colours to one that is
Gaussian along all of them.

## Main definitions and results

* `FiniteTypeFoundations.ofOpenHom`, `FiniteTypeFoundations.ofOpenSeriesHom`.
* `FiniteTypeFoundations.isGaussianAlong_of_isGaussian`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

variable (p : ℕ)

/-- The map from coloured open diagrams to diagrams with coloured legs, as a linear map. -/
def ofOpenLinear : TangleSpace ℚ (colourKinds p) →ₗ[ℚ] DiagramSpace ℚ (Colour p) :=
  ofOpenSpace (Colour p)

/-- Its value on a diagram. -/
theorem ofOpenLinear_of (D : TangleDiagram (Colour p)) :
    ofOpenLinear p (TangleSpace.of ℚ (colourKinds p) D) = DiagramSpace.of ℚ D.graph D.site :=
  ofOpenSpace_of D

/-- The map from coloured open diagrams to diagrams with coloured legs, as a map of algebras. -/
def ofOpenHom : TangleSpace ℚ (colourKinds p) →ₐ[ℚ] DiagramSpace ℚ (Colour p) :=
  AlgHom.ofLinearMap (ofOpenLinear p)
    (by
      change ofOpenLinear p (TangleSpace.of ℚ _ (TangleDiagram.empty (Colour p))) = 1
      rw [ofOpenLinear_of, DiagramSpace.one_def, ← DiagramSpace.of_map
        (TangleDiagram.empty (Colour p)).graph (Equiv.equivOfIsEmpty Empty (Fin 0))
        (Equiv.equivOfIsEmpty Empty (Fin 0)) _ Fin.elim0 (fun l => l.elim)]
      exact congrArg (fun G => DiagramSpace.of ℚ G Fin.elim0)
        (Jacobi.Diagram.ext fun x => by rcases x with ⟨v, -⟩ | l; exacts [v.elim0, l.elim0]))
    (fun x y => by
      induction x using TangleSpace.induction_on with
      | h0 => simp
      | hadd a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul]
      | hsmul r a ha => rw [smul_mul_assoc, map_smul, map_smul, ha, smul_mul_assoc]
      | hof D =>
        induction y using TangleSpace.induction_on with
        | h0 => simp
        | hadd a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
        | hsmul r a ha => rw [mul_smul_comm, map_smul, map_smul, ha, mul_smul_comm]
        | hof E =>
          rw [colouredOpenAlgebra.of_mul_of, ofOpenLinear_of, ofOpenLinear_of, ofOpenLinear_of,
            DiagramSpace.of_mul_of]
          refine congrArg (DiagramSpace.of ℚ (D.graph.sum E.graph)) (funext fun l => ?_)
          rcases l with l | l
          · exact (D.stack E).site_eq_of_mem
              (List.mem_append_left _ (List.mem_map.2 ⟨l, D.mem_legs_site l, rfl⟩))
          · exact (D.stack E).site_eq_of_mem
              (List.mem_append_right _ (List.mem_map.2 ⟨l, E.mem_legs_site l, rfl⟩)))

/-- A strut goes to the strut of the same colours. -/
theorem ofOpenHom_colouredStrut (x y : Colour p) :
    ofOpenHom p (colouredStrut ℚ x y) = DiagramSpace.strut ℚ x y := by
  change ofOpenSpace (Colour p) (TangleSpace.of ℚ _ (SmallDiagram.strandChord x y)) = _
  rw [ofOpenSpace_of]
  refine congrArg (DiagramSpace.of ℚ SmallDiagram.strut.graph) (funext fun l => ?_)
  change Fin 2 at l
  fin_cases l
  · exact SmallDiagram.strandChord_site_zero x y
  · exact SmallDiagram.strandChord_site_one x y

/-- The map keeps the degree. -/
theorem ofOpenHom_mem_degreePart {d : ℕ} {x : TangleSpace ℚ (colourKinds p)}
    (hx : x ∈ TangleSpace.degreePart ℚ (colourKinds p) d) :
    ofOpenHom p x ∈ DiagramSpace.degreePart ℚ (Colour p) d :=
  ofOpenSpace_mem_degreePart hx

/-- The map of series. -/
def ofOpenSeriesHom :
    GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p)) →ₐ[ℚ]
      JacobiSeries ℚ (Colour p) :=
  GradedCompletion.map (ofOpenHom p) fun _ _ ha => ofOpenHom_mem_degreePart p ha

/-- It is the map of series of open diagrams. -/
theorem ofOpenSeries_eq_hom
    (G : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p)))
    (H : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Colour p => SiteKind.asterisk)))
    (h : ∀ d, H.1 d = GradedCompletion.component _ d G) :
    ofOpenSeries (Colour p) H = ofOpenSeriesHom p G := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_ofOpenSeries, ofOpenSeriesHom, GradedCompletion.component_map, h]
  rfl

/-- The exponential of a quadratic goes to the exponential of its struts. -/
theorem ofOpenSeriesHom_quadraticExp (A : Matrix (Colour p) (Colour p) ℚ) :
    ofOpenSeriesHom p (quadraticExp A) = JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • A) := by
  rw [ofOpenSeriesHom, quadraticExp, GradedCompletion.map_exp, JacobiSeries.expStruts]
  refine congrArg _ (GradedCompletion.ext fun d => ?_)
  rw [GradedCompletion.component_map, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous]
  split_ifs
  · change ofOpenHom p ((2 : ℚ)⁻¹ • ∑ x, ∑ y, A x y • colouredStrut ℚ x y) = _
    simp only [map_smul, map_sum, ofOpenHom_colouredStrut, DiagramSpace.strutsOfMatrix,
      Matrix.smul_apply, Finset.smul_sum, smul_smul, smul_eq_mul, one_div]
  · exact map_zero _

variable {p}

/-- **A series Gaussian in all its colours is Gaussian along all of them.** -/
theorem isGaussianAlong_of_isGaussian {C : Type} {Λ : Matrix (Colour p) (Colour p) ℚ}
    {G : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p))} (h : IsGaussian Λ G) :
    IsGaussianAlong Λ
      (JacobiSeries.recolour ℚ (Sum.inr : Colour p → C ⊕ Colour p) (ofOpenSeriesHom p G)) := by
  have hsub : ofOpenSeriesHom p (gaussianPerturbation Λ G) ∈
      JacobiSeries.substantial ℚ Set.univ := by
    refine JacobiSeries.mem_substantial.mpr fun d => ?_
    rw [ofOpenSeriesHom, GradedCompletion.component_map]
    refine (Submodule.span_le
      (p := (DiagramSpace.substantialPart ℚ Set.univ).comap (ofOpenHom p).toLinearMap)).mpr
        ?_ (h.2 d)
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply]
    change ofOpenLinear p (TangleSpace.of ℚ (colourKinds p) D) ∈
      DiagramSpace.substantialPart ℚ Set.univ
    rw [ofOpenLinear_of]
    refine DiagramSpace.of_mem_substantialPart fun l l' hl _ => ?_
    obtain ⟨q, hq⟩ := hD l
    rw [hq] at hl
    exact Sum.inl_ne_inr hl
  refine ⟨h.1, ?_⟩
  rw [gaussianRemainder, ← map_mul]
  rw [gaussianPerturbation, map_mul, ofOpenSeriesHom_quadraticExp] at hsub
  have hneg : (1 / 2 : ℚ) • -Λ = (-1 / 2 : ℚ) • Λ := by
    rw [smul_neg, neg_div, neg_smul]
  rw [hneg] at hsub
  exact JacobiSeries.recolour_mem_substantial (T := Set.univ) _ (fun _ _ => Set.mem_univ _) hsub

end FiniteTypeFoundations

end
