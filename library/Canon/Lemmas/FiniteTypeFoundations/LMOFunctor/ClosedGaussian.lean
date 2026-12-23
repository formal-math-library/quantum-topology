import Canon.FiniteTypeFoundations.LMOFunctor.Closed
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianIteration
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedRelabel
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.OpenGaussian
import Canon.Lemmas.Jacobi.GaussianParts.Matchings

/-!
# Integration along all the colours

When no colour is kept, a series of diagrams with coloured legs that comes from coloured open
diagrams is Gaussian along the colours exactly when it is Gaussian, and the two formal Gaussian
integrals are one.

## Main definitions and results

* `FiniteTypeFoundations.openPart`: back to coloured open diagrams.
* `FiniteTypeFoundations.isGaussian_of_isGaussianAlong`.
* `FiniteTypeFoundations.gaussianIntegralAlong_ofOpen`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.GaussianParts

variable {C : Type} [IsEmpty C] {p : ℕ}

/-- The colour of a leg when no colour is kept. -/
def onlyColour : C ⊕ Colour p → Colour p :=
  Sum.elim isEmptyElim id

omit [IsEmpty C] in
/-- The value of the map from coloured open diagrams. -/
theorem ofOpenHom_of (D : TangleDiagram (Colour p)) :
    ofOpenHom p (TangleSpace.of ℚ (colourKinds p) D) = DiagramSpace.of ℚ D.graph D.site :=
  ofOpenLinear_of p D

variable (C p) in
/-- Diagrams with coloured legs back among coloured open diagrams; those with a component without
legs go to zero. -/
def openPart : DiagramSpace ℚ (C ⊕ Colour p) →ₗ[ℚ] TangleSpace ℚ (colourKinds p) :=
  DiagramSpace.lift (fun _ _ _ col => openClass ℚ fun l => onlyColour (col l))
    fun _ _ _ _ _ _ e _ x => openClass_relabelLegs e _ _ (fun _ => rfl) x

/-- The map back undoes the map from coloured open diagrams. -/
theorem openPart_recolour_ofOpenHom (x : TangleSpace ℚ (colourKinds p)) :
    openPart C p (DiagramSpace.recolour ℚ Sum.inr (ofOpenHom p x)) = x := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    rw [ofOpenHom_of, DiagramSpace.recolour_of, openPart, DiagramSpace.lift_of]
    exact (of_eq_openClass D).symm

/-- Diagrams without struts go back to diagrams without struts. -/
theorem openPart_mem_strutFreePart {x : DiagramSpace ℚ (C ⊕ Colour p)}
    (hx : x ∈ DiagramSpace.substantialPart ℚ (Set.range Sum.inr)) :
    openPart C p x ∈ strutFreePart ℚ p := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, m, G, col, hG, rfl⟩ := hx
    have hv : G.LegsOnVertices := fun l => by
      rcases h : G.pair (Sum.inr l) with q | l'
      · exact ⟨q, rfl⟩
      · refine absurd ⟨?_, ?_⟩ (hG l l' h)
        · rcases col l with c | s
          exacts [isEmptyElim c, ⟨s, rfl⟩]
        · rcases col l' with c | s
          exacts [isEmptyElim c, ⟨s, rfl⟩]
    rw [openPart, DiagramSpace.lift_of, openClass_cls]
    by_cases h : AllLinked G
    · rw [openValue_of_linked _ h]
      exact Submodule.subset_span ⟨colouredTangle G _ h, hv, rfl⟩
    · rw [openValue_of_not_linked _ h]
      exact zero_mem _
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

variable (Λ : Matrix (Colour p) (Colour p) ℚ)
  (G : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p)))

omit [IsEmpty C] in
/-- The remainder of the series among all diagrams comes from the perturbation. -/
theorem gaussianRemainder_recolour_ofOpen :
    gaussianRemainder Λ
        (JacobiSeries.recolour ℚ (Sum.inr : Colour p → C ⊕ Colour p) (ofOpenSeriesHom p G)) =
      JacobiSeries.recolour ℚ Sum.inr (ofOpenSeriesHom p (gaussianPerturbation Λ G)) := by
  rw [gaussianRemainder, gaussianPerturbation, map_mul, map_mul, ofOpenSeriesHom_quadraticExp,
    smul_neg, neg_div, neg_smul]

omit [IsEmpty C] in
/-- Its terms. -/
theorem component_recolour_ofOpen (d : ℕ) :
    GradedCompletion.component _ d
        (JacobiSeries.recolour ℚ (Sum.inr : Colour p → C ⊕ Colour p) (ofOpenSeriesHom p G)) =
      DiagramSpace.recolour ℚ Sum.inr (ofOpenHom p (GradedCompletion.component _ d G)) := by
  rw [JacobiSeries.recolour, GradedCompletion.component_map, ofOpenSeriesHom,
    GradedCompletion.component_map]

variable {Λ G}

/-- **A series Gaussian along all its colours is Gaussian.** -/
theorem isGaussian_of_isGaussianAlong
    (h : IsGaussianAlong Λ
      (JacobiSeries.recolour ℚ (Sum.inr : Colour p → C ⊕ Colour p) (ofOpenSeriesHom p G))) :
    IsGaussian Λ G := by
  refine ⟨h.1, fun d => ?_⟩
  have h2 := JacobiSeries.mem_substantial.mp h.2 d
  rw [gaussianRemainder_recolour_ofOpen, component_recolour_ofOpen] at h2
  simpa only [openPart_recolour_ofOpenHom] using openPart_mem_strutFreePart h2

omit [IsEmpty C] in
/-- Gluing all legs is the pairing with the dual struts. -/
theorem wick_recolour_ofOpenHom (hΛ : Λ.IsSymm) (x : TangleSpace ℚ (colourKinds p)) :
    DiagramSpace.wick 0 (gaussianWeight Λ)
        (DiagramSpace.recolour ℚ (Sum.inr : Colour p → C ⊕ Colour p) (ofOpenHom p x)) =
      DiagramSpace.ofSpace ℚ (Empty.elim : Empty → C) (strutPairing Λ⁻¹ x) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    rw [ofOpenHom_of, DiagramSpace.recolour_of, DiagramSpace.wick_apply,
      DiagramSpace.glueExp_of, DiagramSpace.glueExpAt_apply,
      show strutPairing Λ⁻¹ (TangleSpace.of ℚ (colourKinds p) D) =
        glueThroughStruts Λ⁻¹ D.site (D.graph.cls ℚ) from TangleSpace.lift_of ..,
      glueThroughStruts_eq_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsymm : (-Λ⁻¹).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_nonsing_inv, hΛ.eq]
    rw [map_smul, map_smul]
    refine congrArg₂ (· • ·) (congrArg (fun w => pairWeight w m.1) (funext fun z => ?_)) ?_
    · induction z using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, symEntry_mk hsymm]
        change gaussianWeight Λ s(D.site a, D.site b) = _
        rw [gaussianWeight_mk hΛ]
        rfl
    · by_cases hm : ∃ l, m.1 l = l
      · obtain ⟨l, hl⟩ := hm
        rw [closeUp_of_fixed m hl, LinearMap.zero_apply, map_zero]
        refine LinearMap.congr_fun (g := (0 : Space ℚ {l : D.L // m.1 l = l} →ₗ[ℚ] _))
          (f := (DiagramSpace.keepLeft ℚ).toLinearMap.comp (DiagramSpace.ofSpace ℚ _))
          (Space.hom_ext fun n H => ?_) _
        rw [LinearMap.comp_apply, DiagramSpace.ofSpace_of, AlgHom.toLinearMap_apply,
          DiagramSpace.keepLeft_of_inr H _ (l := ⟨l, hl⟩) (s := D.site l) rfl]
        rfl
      · have : IsEmpty {l : D.L // m.1 l = l} := ⟨fun l => hm ⟨l.1, l.2⟩⟩
        rw [closeUp_of_ne, DiagramSpace.ofSpace_relabelLegs]
        generalize Space.contract ℚ 0 m.1 m.2 (D.graph.cls ℚ) = y
        refine LinearMap.congr_fun
          (f := (DiagramSpace.keepLeft ℚ).toLinearMap.comp (DiagramSpace.ofSpace ℚ _))
          (Space.hom_ext fun n H => ?_) y
        rw [LinearMap.comp_apply, DiagramSpace.ofSpace_of, DiagramSpace.ofSpace_of,
          AlgHom.toLinearMap_apply,
          show (fun l : {l : D.L // m.1 l = l} => ((Sum.inr : _ → C ⊕ Colour p) ∘ D.site) l.1) =
            fun l => Sum.inl (isEmptyElim l : C) from funext fun l => isEmptyElim l]
        exact (DiagramSpace.keepLeft_of H _).trans
          (congrArg (DiagramSpace.of ℚ H) (funext fun l => isEmptyElim l))

omit [IsEmpty C] in
/-- The part of degree `n` of trivalent graphs read with coloured legs. -/
theorem degreeProj_ofSpace (n : ℕ) (y : Space ℚ Empty) :
    DiagramSpace.degreeProj n (DiagramSpace.ofSpace ℚ (Empty.elim : Empty → C) y) =
      DiagramSpace.ofSpace ℚ (Empty.elim : Empty → C) (Space.vertexProj ℚ Empty (2 * n) y) := by
  refine LinearMap.congr_fun
    (f := (DiagramSpace.degreeProj n).comp (DiagramSpace.ofSpace ℚ (Empty.elim : Empty → C)))
    (g := (DiagramSpace.ofSpace ℚ (Empty.elim : Empty → C)).comp (Space.vertexProj ℚ Empty (2 * n)))
    (Space.hom_ext fun m H => ?_) y
  simp only [LinearMap.comp_apply, DiagramSpace.ofSpace_of, DiagramSpace.degreeProj_of,
    Space.vertexProj_of, Fintype.card_fin, Fintype.card_empty, add_zero]
  split_ifs <;> simp

omit [IsEmpty C] in
/-- **Integration along all colours is the formal Gaussian integral.** -/
theorem gaussianIntegralAlong_ofOpen (h : IsGaussian Λ G) :
    gaussianIntegralAlong Λ
        (JacobiSeries.recolour ℚ (Sum.inr : Colour p → C ⊕ Colour p) (ofOpenSeriesHom p G)) =
      JacobiSeries.ofClosed C (gaussianIntegral Λ G) := by
  rw [gaussianIntegralAlong_eq_wick h.1]
  refine GradedCompletion.ext fun n => ?_
  rw [JacobiSeries.component_wick _ (isGaussianAlong_of_isGaussian h).2
    (show 4 * n < 4 * n + 1 by omega), gaussianRemainder_recolour_ofOpen]
  simp only [JacobiSeries.truncation, component_recolour_ofOpen, ← map_sum,
    wick_recolour_ofOpenHom h.1, degreeProj_ofSpace]
  rw [JacobiSeries.ofClosed]
  refine Eq.trans ?_ (GradedCompletion.component_mapL _ _ n _).symm
  refine congrArg (DiagramSpace.ofSpace ℚ (Empty.elim : Empty → C)) (Eq.symm ?_)
  rw [map_sum (strutPairing Λ⁻¹)]
  rw [GradedCompletion.component_apply]
  unfold gaussianIntegral
  rw [PowerSeries.coeff_mk]

variable {X : Type} (e : X ≃ Colour p)

omit [IsEmpty C] in
/-- A series on components read with numbered colours. -/
theorem ofOpenSpace_eq_recolour (x : TangleSpace ℚ (fun _ : X => SiteKind.asterisk)) :
    ofOpenSpace X x = DiagramSpace.recolour ℚ e.symm
      (ofOpenHom p (recolour (κ := fun _ : X => SiteKind.asterisk) (fun _ => rfl) e x)) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    rw [ofOpenSpace_of, recolour_numbering_of]
    rw [ofOpenHom_of, DiagramSpace.recolour_of]
    refine congrArg (DiagramSpace.of ℚ D.graph) (funext fun l => ?_)
    change D.site l = e.symm ((D.join _ _).site l)
    rw [TangleDiagram.site_eq_of_mem (D.join _ _) (s := e (D.site l))
      (List.mem_flatMap.mpr ⟨D.site l, by simp, D.mem_legs_site l⟩), e.symm_apply_apply]

end FiniteTypeFoundations

end
