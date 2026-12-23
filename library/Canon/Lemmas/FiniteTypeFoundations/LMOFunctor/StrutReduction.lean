import Canon.FiniteTypeFoundations.BottomTopTangle.Basic
import Canon.FiniteTypeFoundations.JacobiCategory.TopSubstantial
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianIteration
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.TsAComp
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.InternalDegree
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.StrutPart

/-!
# The struts of a series that is Gaussian in all its colours

A diagram without vertices and without struts is empty. So the struts of a series that begins
with the empty diagram and is Gaussian in all its colours are the exponential of the struts of
its matrix; for the matrix of the identity they are the identity of top-substantial series.

## Main results

* `FiniteTypeFoundations.sPart_eq_of_isGaussianAlong`.
* `FiniteTypeFoundations.sPart_eq_id`.
* `FiniteTypeFoundations.sub_mem_iFilter_one` and its converse
  `FiniteTypeFoundations.sPart_eq_of_sub_mem_iFilter_one`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Matrix

variable {S : Type}

/-- Without struts, only the empty diagram has no vertex. -/
theorem keep_noVertices_eq_degreeProj_zero {x : DiagramSpace ℚ S}
    (hx : x ∈ DiagramSpace.substantialPart ℚ Set.univ) :
    DiagramSpace.keep ℚ DiagramSpace.noVertices_stable x = DiagramSpace.degreeProj 0 x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, m, G, col, hG, rfl⟩ := hx
    classical
    rw [DiagramSpace.keep_of, DiagramSpace.degreeProj_of]
    refine if_congr ⟨fun hV => ?_, fun h => ?_⟩ rfl rfl
    · have hm : m = 0 := by
        by_contra hm
        rcases hp : G.pair (Sum.inr ⟨0, Nat.pos_of_ne_zero hm⟩) with ⟨v, i⟩ | l
        · exact hV.false v
        · exact hG _ _ hp ⟨trivial, trivial⟩
      simp [hm]
    · exact Fintype.card_eq_zero_iff.mp (by omega)
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
  | smul r u _ hu => rw [map_smul, map_smul, hu]

/-- The unit has no vertex. -/
theorem keep_noVertices_one :
    DiagramSpace.keep ℚ DiagramSpace.noVertices_stable (1 : DiagramSpace ℚ S) = 1 := by
  rw [DiagramSpace.one_def, DiagramSpace.keep_of, if_pos]
  exact inferInstanceAs (IsEmpty (Fin 0))

/-- The struts of a series without struts are its term of degree zero. -/
theorem sPart_eq_one_of_substantial {P : JacobiSeries ℚ S}
    (hP : P ∈ JacobiSeries.substantial ℚ Set.univ)
    (h0 : GradedCompletion.component _ 0 P = 1) : JacobiSeries.sPart ℚ S P = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [JacobiSeries.sPart, GradedCompletion.component_mapL,
    keep_noVertices_eq_degreeProj_zero (JacobiSeries.mem_substantial.mp hP d),
    GradedCompletion.component_one]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [DiagramSpace.degreeProj_eq_self (GradedCompletion.component_mem 0 P), h0, if_pos rfl]
  · rw [if_neg hd.ne',
      DiagramSpace.degreeProj_eq_zero hd.ne' (GradedCompletion.component_mem d P)]

/-- An exponential of struts has no vertices. -/
theorem sPart_expStruts [Fintype S] (A : Matrix S S ℚ) :
    JacobiSeries.sPart ℚ S (JacobiSeries.expStruts ℚ A) = JacobiSeries.expStruts ℚ A := by
  have hs : DiagramSpace.keep ℚ DiagramSpace.noVertices_stable (DiagramSpace.strutsOfMatrix ℚ A) =
      DiagramSpace.strutsOfMatrix ℚ A := by
    simp only [DiagramSpace.strutsOfMatrix, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
    rw [DiagramSpace.strut]
    erw [DiagramSpace.keep_of]
    rw [if_pos]
    exact inferInstanceAs (IsEmpty Empty)
  refine GradedCompletion.ext fun d => ?_
  rw [JacobiSeries.sPart, GradedCompletion.component_mapL, JacobiSeries.expStruts,
    GradedCompletion.component_exp_ofHomogeneous_one, map_smul]
  refine congrArg _ ?_
  induction d with
  | zero => rw [pow_zero, keep_noVertices_one]
  | succ d ih => rw [pow_succ, LMOExamples.keep_mul, ih, hs]

variable [Fintype S]

/-- **The struts of a Gaussian** in all colours are the struts of its matrix. -/
theorem sPart_eq_of_isGaussianAlong {L : Matrix S S ℚ} {z : JacobiSeries ℚ S}
    (h : IsGaussianAlong L (JacobiSeries.recolour ℚ (Sum.inr : S → Empty ⊕ S) z))
    (h0 : GradedCompletion.component _ 0 z = 1) :
    JacobiSeries.sPart ℚ S z = JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L) := by
  set P := gaussianRemainder L (JacobiSeries.recolour ℚ (Sum.inr : S → Empty ⊕ S) z) with hP
  have hP0 : GradedCompletion.component _ 0 P = 1 := by
    rw [hP, gaussianRemainder, GradedCompletion.component_zero_mul, JacobiSeries.recolour,
      GradedCompletion.component_map, GradedCompletion.component_map, JacobiSeries.expStruts,
      GradedCompletion.component_zero_exp, h0, map_one, one_mul]
  have huniv : Set.range (Sum.inr : S → Empty ⊕ S) = Set.univ :=
    Set.eq_univ_of_forall fun x => by
      rcases x with x | x
      exacts [x.elim, ⟨x, rfl⟩]
  have hsP := sPart_eq_one_of_substantial (P := P) (huniv ▸ h.2) hP0
  have hback : JacobiSeries.recolour ℚ (Sum.elim Empty.elim id : Empty ⊕ S → S)
      (JacobiSeries.recolour ℚ Sum.inr z) = z := by
    rw [JacobiSeries.recolour_recolour_apply]
    exact JacobiSeries.recolour_id_apply z
  rw [← hback, ← expStruts_mul_gaussianRemainder L (JacobiSeries.recolour ℚ Sum.inr z), ← hP,
    LMOExamples.sPart_recolour, LMOExamples.sPart_mul, hsP, mul_one, LMOExamples.sPart_recolour,
    sPart_expStruts, JacobiSeries.recolour_recolour_apply]
  exact JacobiSeries.recolour_id_apply _

/-- The matrix of the identity: each colour is joined to the one of the same number. -/
abbrev swapMatrix (g : ℕ) : Matrix (ArcIndex g g) (ArcIndex g g) ℚ :=
  fromBlocks 0 1 1 0

/-- The exponential of the struts of that matrix is the identity. -/
theorem expStruts_swapMatrix (g : ℕ) :
    JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • swapMatrix g) = (TsA.id ℚ g).1 := by
  rw [JacobiSeries.expStruts, TsA.id]
  refine congrArg (fun a => GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 a))
    (Subtype.ext ?_)
  simp only [DiagramSpace.strutsOfMatrix, Fintype.sum_sum_type, Matrix.smul_apply, smul_eq_mul,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, zero_smul, Finset.sum_const_zero, Matrix.one_apply, mul_ite,
    mul_one, ite_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, zero_add, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DiagramSpace.strut_comm (Sum.inr i) (Sum.inl i), ← add_smul,
    show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, one_smul]

/-- **The struts of a Gaussian with the matrix of the identity** are the identity. -/
theorem sPart_eq_id {g : ℕ} {z : JacobiSeries ℚ (ArcIndex g g)}
    (h : IsGaussianAlong (swapMatrix g)
      (JacobiSeries.recolour ℚ (Sum.inr : ArcIndex g g → Empty ⊕ ArcIndex g g) z))
    (h0 : GradedCompletion.component _ 0 z = 1) :
    JacobiSeries.sPart ℚ _ z = (TsA.id ℚ g).1 := by
  rw [sPart_eq_of_isGaussianAlong h h0, expStruts_swapMatrix]

omit [Fintype S] in
/-- The diagrams without vertices are the struts. -/
theorem iDegreePart_zero_eq_sPart :
    JacobiSeries.iDegreePart ℚ (C := S) 0 = JacobiSeries.sPart ℚ S := by
  refine LinearMap.ext fun z => GradedCompletion.ext fun d => ?_
  rw [JacobiSeries.iDegreePart, JacobiSeries.sPart, GradedCompletion.component_mapL,
    GradedCompletion.component_mapL]
  refine LinearMap.congr_fun (DiagramSpace.hom_ext fun p L _ _ G col => ?_) _
  classical
  rw [DiagramSpace.keep_of, DiagramSpace.keep_of]
  by_cases hp : IsEmpty (Fin p)
  · rw [if_pos hp, if_pos]
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  · rw [if_neg hp, if_neg]
    rwa [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]

omit [Fintype S] in
/-- Series with the same struts differ by diagrams with vertices. -/
theorem sub_mem_iFilter_one {x y : JacobiSeries ℚ S}
    (h : JacobiSeries.sPart ℚ S x = JacobiSeries.sPart ℚ S y) :
    x - y ∈ JacobiSeries.iFilter ℚ S 1 := by
  simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker]
  intro m hm
  obtain rfl : m = 0 := by simpa using hm
  rw [iDegreePart_zero_eq_sPart, map_sub, h, sub_self]

omit [Fintype S] in
/-- Series that differ by diagrams with vertices have the same struts. -/
theorem sPart_eq_of_sub_mem_iFilter_one {x y : JacobiSeries ℚ S}
    (h : x - y ∈ JacobiSeries.iFilter ℚ S 1) :
    JacobiSeries.sPart ℚ S x = JacobiSeries.sPart ℚ S y := by
  simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker] at h
  have h0 := h 0 (by simp)
  rwa [iDegreePart_zero_eq_sPart, map_sub, sub_eq_zero] at h0

end FiniteTypeFoundations

end
