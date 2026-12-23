import Canon.Jacobi.GaussianIntegral
import Canon.Lemmas.Aarhus.GaussianPerturbation
import Canon.Lemmas.Jacobi.DegreeOnePart
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.GlueLegCount
import Canon.Lemmas.Jacobi.GlueFuse
import Canon.Lemmas.Jacobi.GaussianParts.Matchings
import Canon.Lemmas.Jacobi.GaussianParts.OpenClass
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedGaussian
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Jacobi.WheelDiagram
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Tests for formal Gaussian integration

* The strut has degree one and is symmetric in its colours, and two struts are equal only when
  their colours agree.
* No diagram with a strut component lies in the strut-free part; the empty diagram and a tripod
  lie in it.
* The Gaussian factor is taken out uniquely, and a nonzero Gaussian determines its matrix and its
  perturbation. To be Gaussian along all the colours as variables is to be Gaussian.
* The pairing with the dual struts: the empty diagram gives `1`, the wheel with two spokes gives
  minus the symmetrised entry times the theta graph, and on a diagram with four legs of two
  colours the determinant appears.
* The formal integral of the Gaussian alone is `1`; with a wheel of two spokes added, the term of
  degree one is minus the inverse of the matrix times the theta graph.
* In degree one the terms of degree four count: two tripods give a theta graph.
* The pairing is the sum over the perfect matchings of the legs with the symmetrised entries as
  weights, so at the inverse of a covariance matrix it determines that inverse, it is the integral
  of a homogeneous perturbation, and it is the integral along all the colours.
* Every non-degenerate Gaussian has a convergent integral; a series of chains of ever more struts
  between two spokes has none, and neither has a degenerate Gaussian or a series with a matrix
  other than its covariance matrix.
-/

noncomputable section

namespace Jacobi

namespace GaussianIntegralSanity

open TangleSpace TangleDiagram SmallDiagram GradedCompletion

/-! ### Small diagrams -/

/-- Two trivalent vertices joined by one edge, with two legs at each. -/
def twoVertexGraph : Diagram (Fin 2) (Fin 2 × Fin 2) where
  pair := ({
        toFun := fun x => match x with
          | Sum.inl (v, i) => if i = 0 then Sum.inl (v + 1, 0) else
              Sum.inr (v, if i = 1 then 0 else 1)
          | Sum.inr (v, j) => Sum.inl (v, if j = 0 then 1 else 2)
        invFun := fun x => match x with
          | Sum.inl (v, i) => if i = 0 then Sum.inl (v + 1, 0) else
              Sum.inr (v, if i = 1 then 0 else 1)
          | Sum.inr (v, j) => Sum.inl (v, if j = 0 then 1 else 2)
        left_inv := fun x => by revert x; decide
        right_inv := fun x => by revert x; decide } :
          Equiv.Perm (HalfEdge (Fin 2) (Fin 2 × Fin 2)))
  pair_pair := fun x => by revert x; decide
  pair_ne := fun x => by revert x; decide

/-- Two trivalent vertices joined by one edge, with legs of the colours `0`, `1` at each. -/
def twoVertexTree : TangleDiagram (Colour 2) where
  V := Fin 2
  L := Fin 2 × Fin 2
  graph := twoVertexGraph
  legs s := [(0, s), (1, s)]
  legs_nodup := by decide
  legs_disjoint := fun s t h a ha hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with hb | hb <;>
      exact h (congrArg Prod.snd hb)
  legs_cover := fun l => ⟨l.2, by revert l; decide⟩
  linked_leg v := ⟨(v, 0), Relation.ReflTransGen.single
    ⟨Sum.inl (v, 1), rfl, by revert v; decide⟩⟩

/-- The pairing of the chain of `m` struts between the spokes of a wheel with two spokes: the
legs `0` and `2 m + 1` lie on the wheel, the leg `2 i + 1` is joined to the leg `2 i + 2`. -/
def chainFun (m : ℕ) : HalfEdge (Fin 2) (Fin (2 * m + 2)) → HalfEdge (Fin 2) (Fin (2 * m + 2))
  | Sum.inl (v, i) =>
    if i = 0 then Sum.inr (if v = 0 then 0 else Fin.last _)
    else if i = 1 then Sum.inl (v + 1, 2) else Sum.inl (v + 1, 1)
  | Sum.inr l =>
    if h0 : l.1 = 0 then Sum.inl (0, 0)
    else if h1 : l.1 = 2 * m + 1 then Sum.inl (1, 0)
    else if h2 : l.1 % 2 = 1 then Sum.inr ⟨l.1 + 1, by omega⟩
    else Sum.inr ⟨l.1 - 1, by omega⟩

theorem chainFun_involutive (m : ℕ) : Function.Involutive (chainFun m) := by
  rintro (⟨v, i⟩ | l)
  · fin_cases v <;> fin_cases i <;> simp [chainFun]
  · unfold chainFun
    by_cases h0 : l.1 = 0
    · simp [h0, Fin.ext_iff]
    · by_cases h1 : l.1 = 2 * m + 1
      · simp [h1, Fin.ext_iff]
      · by_cases h2 : l.1 % 2 = 1
        · simp only [h0, h1, h2, dite_false, dite_true]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          simp
        · simp only [h0, h1, h2, dite_false]
          rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          simp only [Sum.inr.injEq, Fin.ext_iff]
          omega

theorem chainFun_ne (m : ℕ) (x : HalfEdge (Fin 2) (Fin (2 * m + 2))) : chainFun m x ≠ x := by
  rcases x with ⟨v, i⟩ | l
  · fin_cases v <;> fin_cases i <;> simp [chainFun]
  · unfold chainFun
    simp only
    split_ifs <;> simp [Fin.ext_iff] <;> omega

/-- The graph of the chain of `m` struts between the two spokes of a wheel. -/
def chainGraph (m : ℕ) : Diagram (Fin 2) (Fin (2 * m + 2)) :=
  ⟨(chainFun_involutive m).toPerm, chainFun_involutive m, chainFun_ne m⟩

/-- The wheel with two spokes and a chain of `m` struts beside it, all legs of one colour. -/
def chain (m : ℕ) : TangleDiagram (Colour 1) where
  V := Fin 2
  L := Fin (2 * m + 2)
  graph := chainGraph m
  legs _ := List.finRange (2 * m + 2)
  legs_nodup _ := List.nodup_finRange _
  legs_disjoint s t h := absurd (Subsingleton.elim s t) h
  legs_cover l := ⟨0, List.mem_finRange l⟩
  linked_leg v := ⟨if v = 0 then 0 else Fin.last _, Relation.ReflTransGen.single
    ⟨Sum.inl (v, 0), rfl, by
      change Diagram.vertexOf (chainFun m (Sum.inl (v, 0))) = _
      simp [chainFun, Diagram.vertexOf]⟩⟩

theorem chain_degree (m : ℕ) : (chain m).degree = m + 2 := by
  change (Fintype.card (Fin 2) + Fintype.card (Fin (2 * m + 2))) / 2 = m + 2
  simp only [Fintype.card_fin]
  omega

/-- The series with the chain of `d - 2` struts in each degree `d ≥ 2`. -/
def chains : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds 1)) :=
  GradedCompletion.mk _ fun d =>
    if h : 2 ≤ d then
      ⟨TangleSpace.of ℚ (colourKinds 1) (chain (d - 2)), by
        have := of_mem_degreePart ℚ (colourKinds 1) (chain (d - 2))
        rwa [chain_degree, Nat.sub_add_cancel h] at this⟩
    else 0

/-! ### A functional that sees strut components -/

variable {p : ℕ}

/-- An exchange of half-edges at vertices does not move the edges that join two legs. -/
theorem legsOnVertices_conj {V L : Type*} (D : Diagram V L)
    (σ : Equiv.Perm (HalfEdge V L)) (h : ∀ l, σ (Sum.inr l) = Sum.inr l) :
    (D.conj σ).LegsOnVertices ↔ D.LegsOnVertices := by
  have hs : ∀ l, σ.symm (Sum.inr l) = Sum.inr l := fun l => σ.symm_apply_eq.mpr (h l).symm
  have hv : ∀ q : V × Fin 3, ∃ q', σ (Sum.inl q) = Sum.inl q' := fun q => by
    rcases hq : σ (Sum.inl q) with q' | l
    · exact ⟨q', rfl⟩
    · exact absurd (σ.injective (hq.trans (h l).symm)) Sum.inl_ne_inr
  refine forall_congr' fun l => ?_
  change (∃ q, σ (D.pair (σ.symm (Sum.inr l))) = Sum.inl q) ↔ _
  rw [hs]
  rcases D.pair (Sum.inr l) with q | l'
  · simp [hv]
  · simp [h]

open scoped Classical in
/-- The state sum of the cross product, on the diagrams in which some edge joins two legs. -/
def strutWeight (c : Colour p → Fin 3) : TangleSpace ℚ (colourKinds p) →ₗ[ℚ] ℚ :=
  TangleSpace.lift
    (fun D => if D.graph.LegsOnVertices then 0
      else Space.epsilonWeight ℚ (fun l => c (D.site l)) (D.graph.cls ℚ))
    (fun D E h => by
      obtain ⟨f, g, hG, hl⟩ := h
      have hgraph : E.graph = (D.graph.relabelLegs g).relabel f := by
        rw [hG]
        unfold Diagram.relabelLegs Diagram.relabel
        rw [Diagram.map_map]
        congr 1
        ext x
        rcases x with ⟨v, i⟩ | l <;> rfl
      have hp : ∀ x, E.graph.pair (halfEdgeEquiv f g x) = halfEdgeEquiv f g (D.graph.pair x) :=
        fun x => by rw [hG]; exact Diagram.map_pair_apply _ _ _
      have hiff : E.graph.LegsOnVertices ↔ D.graph.LegsOnVertices := by
        constructor
        · intro hE l
          obtain ⟨q, hq⟩ := hE (g l)
          rcases hD : D.graph.pair (Sum.inr l) with q' | l'
          · exact ⟨q', rfl⟩
          · have := hp (Sum.inr l)
            rw [hD] at this
            exact absurd (hq.symm.trans this) Sum.inl_ne_inr
        · intro hD l
          obtain ⟨q, hq⟩ := hD (g.symm l)
          refine ⟨(f q.1, q.2), ?_⟩
          have := hp (Sum.inr (g.symm l))
          rw [hq] at this
          simpa [halfEdgeEquiv, Prod.map] using this
      simp only [hiff]
      split_ifs with hD
      · rfl
      · rw [hgraph, Diagram.cls_relabel, Space.epsilonWeight_cls, Space.epsilonWeight_cls,
          Diagram.stateSum_relabelLegs]
        congr 2
        funext l
        exact congrArg c (site_of_iso g hl l))
    (fun D v i j hij => by
      have hiff : (D.swapSlots v i j).graph.LegsOnVertices ↔ D.graph.LegsOnVertices :=
        legsOnVertices_conj D.graph _ (fun l => Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))
      simp only [hiff]
      split_ifs
      · rw [neg_zero]
      · rw [← map_neg, ← Diagram.cls_swap_slots D.graph v hij]
        rfl)
    (fun D v w hD hvw => by
      have h1 : ∀ j hj, (D.ihxSwap v w j hD hj).graph.LegsOnVertices ↔ D.graph.LegsOnVertices :=
        fun j hj => legsOnVertices_conj D.graph _
          (fun l => Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))
      simp only [h1]
      split_ifs
      · rw [add_zero]
      · rw [Diagram.cls_ihx D.graph hvw hD, map_add]
        rfl)
    (fun _ s _ _ _ _ _ hs _ => by
      rcases hs with hs | hs <;> exact absurd hs (by simp [colourKinds]))
    (fun _ s _ hs _ => absurd hs (by simp [colourKinds]))

theorem strutWeight_of_of_legsOnVertices (c : Colour p → Fin 3) (D : TangleDiagram (Colour p))
    (h : D.graph.LegsOnVertices) : strutWeight c (TangleSpace.of ℚ (colourKinds p) D) = 0 := by
  rw [strutWeight, TangleSpace.lift_of, if_pos h]

theorem strutWeight_of_of_not_legsOnVertices (c : Colour p → Fin 3) (D : TangleDiagram (Colour p))
    (h : ¬ D.graph.LegsOnVertices) :
    strutWeight c (TangleSpace.of ℚ (colourKinds p) D) =
      (D.graph.stateSum epsilonInt (fun l => c (D.site l)) : ℤ) := by
  rw [strutWeight, TangleSpace.lift_of, if_neg h, Space.epsilonWeight_cls]

/-- Struts with as many legs of each colour have the same class. -/
theorem eq_of_numLegs {x y a b : Colour p}
    (h : (strandChord x y).numLegs = (strandChord a b).numLegs) :
    TangleSpace.of ℚ (colourKinds p) (strandChord x y) =
      TangleSpace.of ℚ (colourKinds p) (strandChord a b) := by
  refine (colouredOpenAlgebra.of_strandChord_eq_iff ℚ x y a b).mpr ?_
  have key : ∀ s : Colour p, (if s = x then 1 else 0) + (if s = y then 1 else 0) =
      (if s = a then 1 else 0) + (if s = b then 1 else 0) := fun s => by
    have := congrFun h s
    rwa [colouredOpenAlgebra.numLegs_strandChord, colouredOpenAlgebra.numLegs_strandChord] at this
  have hx := key x
  have hy := key y
  have ha := key a
  have hb := key b
  grind

/-- The functional vanishes on the strut-free part. -/
theorem strutWeight_of_mem (c : Colour p → Fin 3) {z : TangleSpace ℚ (colourKinds p)}
    (hz : z ∈ strutFreePart ℚ p) : strutWeight c z = 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    exact strutWeight_of_of_legsOnVertices c D hD
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

theorem site_strandChord (a b : Colour p) :
    (strandChord a b).site (0 : Fin 2) = a ∧ (strandChord a b).site (1 : Fin 2) = b := by
  constructor <;> refine (strandChord a b).site_eq_of_mem ?_
  · change (0 : Fin 2) ∈ (if a = a then [(0 : Fin 2)] else []) ++ if a = b then [1] else []
    rw [if_pos rfl]
    exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
  · change (1 : Fin 2) ∈ (if b = a then [(0 : Fin 2)] else []) ++ if b = b then [1] else []
    rw [if_pos rfl]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- The functional on a strut is `1` when the two colours agree and `0` otherwise. -/
theorem strutWeight_colouredStrut (c : Colour p → Fin 3) (x y : Colour p) :
    strutWeight c (colouredStrut ℚ x y) = if c x = c y then 1 else 0 := by
  have hn : ¬ (strandChord x y).graph.LegsOnVertices := fun h => by
    obtain ⟨⟨v, _⟩, -⟩ := h (0 : Fin 2)
    exact v.elim
  have hs : ∀ c' : Fin 2 → Fin 3, chordGraph.stateSum epsilonInt c' =
      if c' 0 = c' 1 then 1 else 0 := by decide
  rw [colouredStrut, strutWeight_of_of_not_legsOnVertices c _ hn]
  have := hs fun l => c ((strandChord x y).site l)
  change ((chordGraph.stateSum epsilonInt (fun l => c ((strandChord x y).site l)) : ℤ) : ℚ) = _
  rw [this, (site_strandChord x y).1, (site_strandChord x y).2]
  split_ifs <;> simp

/-! ### The strut -/

/-- A strut has degree one. -/
theorem colouredStrut_degree (x y : Colour p) :
    colouredStrut ℚ x y ∈ TangleSpace.degreePart ℚ (colourKinds p) 1 :=
  colouredStrut_mem_degreePart ℚ x y

/-- The strut is symmetric in its colours. -/
theorem colouredStrut_comm (x y : Colour p) : colouredStrut ℚ x y = colouredStrut ℚ y x :=
  ((colouredOpenAlgebra.of_strandChord_eq_iff ℚ x y y x).mpr (Or.inr ⟨rfl, rfl⟩))

/-- Struts with other colours are other elements. -/
theorem colouredStrut_injective {x y z w : Colour p} (h : colouredStrut ℚ x y = colouredStrut ℚ z w) :
    x = z ∧ y = w ∨ x = w ∧ y = z :=
  (colouredOpenAlgebra.of_strandChord_eq_iff ℚ x y z w).mp h

/-- The strut is the class of a diagram with two legs and no trivalent vertex. -/
theorem colouredStrut_eq_of_shape (x y : Colour p) : ∃ D : TangleDiagram (Colour p),
    IsEmpty D.V ∧ Fintype.card D.L = 2 ∧ colouredStrut ℚ x y = TangleSpace.of ℚ (colourKinds p) D :=
  ⟨strandChord x y, (inferInstance : IsEmpty Empty), Fintype.card_fin 2, rfl⟩

/-! ### The strut-free part -/

/-- A strut is not free of struts. -/
theorem colouredStrut_notMem (x y : Colour p) : colouredStrut ℚ x y ∉ strutFreePart ℚ p :=
  fun h => one_ne_zero (α := ℚ) <| by
    rw [← strutWeight_of_mem (fun _ => 0) h, strutWeight_colouredStrut, if_pos rfl]

/-- The empty diagram is free of struts. -/
theorem one_mem_strutFreePart : (1 : TangleSpace ℚ (colourKinds p)) ∈ strutFreePart ℚ p :=
  Submodule.subset_span ⟨empty (Colour p), fun l => (l : Empty).elim, rfl⟩

/-- A tripod is free of struts. -/
theorem tripod_mem_strutFreePart (a b c : Colour p) :
    TangleSpace.of ℚ (colourKinds p) (strandTripod a b c) ∈ strutFreePart ℚ p :=
  Submodule.subset_span ⟨strandTripod a b c, fun l => ⟨((), l), rfl⟩, rfl⟩

/-- A tripod with a strut beside it is not free of struts, although most of its edges meet
vertices. -/
theorem strut_stack_tripod_notMem :
    TangleSpace.of ℚ (colourKinds 3) ((strandChord (0 : Colour 3) 0).stack (strandTripod 0 1 2)) ∉
      strutFreePart ℚ 3 := by
  intro h
  have h0 := strutWeight_of_mem id h
  set D := (strandChord (0 : Colour 3) 0).stack (strandTripod 0 1 2) with hD
  have hn : ¬ D.graph.LegsOnVertices := fun hl => by
    have := hl (Sum.inl (0 : Fin 2))
    revert this
    decide
  rw [strutWeight_of_of_not_legsOnVertices _ _ hn] at h0
  have hsite : (fun l => id (D.site l)) =
      Sum.elim (fun _ : Fin 2 => (0 : Fin 3)) (fun l : Fin 3 => l) := by
    funext l
    refine D.site_eq_of_mem ?_
    revert l
    decide
  rw [hsite] at h0
  have hv : (chordGraph.sum (strandTripod (0 : Colour 3) 1 2).graph).stateSum epsilonInt
      (Sum.elim (fun _ : Fin 2 => (0 : Fin 3)) (fun l : Fin 3 => l)) = 1 := by
    refine (Diagram.stateSum_sum _ _ _ _ _).trans ?_
    have h1 : chordGraph.stateSum epsilonInt (fun _ => (0 : Fin 3)) = 1 := by decide
    have h2 : (strandTripod (0 : Colour 3) 1 2).graph.stateSum epsilonInt (fun l : Fin 3 => l) =
        1 := by decide +kernel
    exact (congrArg₂ (· * ·) h1 h2).trans (one_mul 1)
  exact one_ne_zero (α := ℚ) ((congrArg (Int.cast : ℤ → ℚ) hv).symm.trans h0)

/-- Two tripods side by side are free of struts: the part need not be connected. -/
theorem tripod_stack_tripod_mem_strutFreePart :
    TangleSpace.of ℚ (colourKinds 3) ((strandTripod (0 : Colour 3) 1 2).stack (strandTripod 0 1 2)) ∈
      strutFreePart ℚ 3 :=
  Submodule.subset_span ⟨(strandTripod (0 : Colour 3) 1 2).stack (strandTripod 0 1 2),
    fun (l : Fin 3 ⊕ Fin 3) => l.rec (fun i => ⟨(Sum.inl (), i), rfl⟩)
      (fun i => ⟨(Sum.inr (), i), rfl⟩), rfl⟩

/-! ### Taking out the Gaussian factor -/

theorem component_zero_exponent (A : Matrix (Colour p) (Colour p) ℚ)
    (h : (2 : ℚ)⁻¹ • ∑ x, ∑ y, A x y • colouredStrut ℚ x y ∈
      TangleSpace.degreePart ℚ (colourKinds p) 1) :
    component _ 0 (ofHomogeneous (TangleSpace.degreePart ℚ (colourKinds p)) 1 ⟨_, h⟩) = 0 := by
  rw [component_ofHomogeneous, if_neg one_ne_zero.symm]

theorem quadraticExp_mul_neg (A : Matrix (Colour p) (Colour p) ℚ) :
    quadraticExp A * quadraticExp (-A) = 1 := by
  unfold quadraticExp
  rw [show (⟨(2 : ℚ)⁻¹ • ∑ x, ∑ y, (-A) x y • colouredStrut ℚ x y, _⟩ :
      TangleSpace.degreePart ℚ (colourKinds p) 1) =
    -⟨(2 : ℚ)⁻¹ • ∑ x, ∑ y, A x y • colouredStrut ℚ x y,
      Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ =>
        Submodule.smul_mem _ _ (colouredStrut_mem_degreePart ℚ x y))⟩ from
    Subtype.ext (by simp [Finset.sum_neg_distrib]), map_neg]
  exact exp_mul_exp_neg (component_zero_exponent A _)

/-- The Gaussian factor times the perturbation is the series. -/
theorem quadraticExp_mul_gaussianPerturbation (Λ : Matrix (Colour p) (Colour p) ℚ)
    (G : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p))) :
    quadraticExp Λ * gaussianPerturbation Λ G = G := by
  rw [gaussianPerturbation, ← mul_assoc, quadraticExp_mul_neg, one_mul]

/-- The perturbation of the Gaussian factor times `P` is `P`: the decomposition is unique. -/
theorem gaussianPerturbation_quadraticExp_mul (Λ : Matrix (Colour p) (Colour p) ℚ)
    (P : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p))) :
    gaussianPerturbation Λ (quadraticExp Λ * P) = P := by
  rw [gaussianPerturbation, ← mul_assoc]
  have h := quadraticExp_mul_neg (-Λ)
  rw [neg_neg] at h
  rw [h, one_mul]

theorem component_quadraticExp_one (A : Matrix (Colour p) (Colour p) ℚ) :
    component _ 1 (quadraticExp A) = (2 : ℚ)⁻¹ • ∑ x, ∑ y, A x y • colouredStrut ℚ x y := by
  unfold quadraticExp
  rw [component_one_exp, component_ofHomogeneous_self]

theorem component_quadraticExp_zero (A : Matrix (Colour p) (Colour p) ℚ) :
    component _ 0 (quadraticExp A) = 1 :=
  component_zero_exp _

/-- Without perturbation nothing is left. -/
theorem gaussianPerturbation_quadraticExp (Λ : Matrix (Colour p) (Colour p) ℚ) :
    gaussianPerturbation Λ (quadraticExp Λ) = 1 := by
  conv_lhs => rw [← mul_one (quadraticExp Λ)]
  exact gaussianPerturbation_quadraticExp_mul Λ 1

/-- The term of degree one of what is left of the series `1`: minus half the quadratic. -/
theorem component_gaussianPerturbation_one (Λ : Matrix (Colour p) (Colour p) ℚ) :
    component _ 1 (gaussianPerturbation Λ 1) =
      -((2 : ℚ)⁻¹ • ∑ x, ∑ y, Λ x y • colouredStrut ℚ x y) := by
  rw [gaussianPerturbation, mul_one, component_quadraticExp_one]
  simp [Finset.sum_neg_distrib]

/-! ### Gaussians -/

/-- The Gaussian alone is Gaussian. -/
theorem isGaussian_quadraticExp {Λ : Matrix (Colour p) (Colour p) ℚ} (hs : Λ.IsSymm) :
    IsGaussian Λ (quadraticExp Λ) := by
  refine ⟨hs, fun d => ?_⟩
  rw [gaussianPerturbation_quadraticExp, component_one]
  split_ifs
  · exact one_mem_strutFreePart
  · exact Submodule.zero_mem _

/-- A Gaussian times a series free of struts is Gaussian. -/
theorem isGaussian_quadraticExp_mul {Λ : Matrix (Colour p) (Colour p) ℚ} (hs : Λ.IsSymm)
    {P : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p))}
    (hP : ∀ d, component _ d P ∈ strutFreePart ℚ p) : IsGaussian Λ (quadraticExp Λ * P) :=
  ⟨hs, fun d => by rw [gaussianPerturbation_quadraticExp_mul]; exact hP d⟩

/-- The matrix of a Gaussian with constant term one is unique. -/
theorem isGaussian_unique {Λ Λ' : Matrix (Colour p) (Colour p) ℚ}
    {G : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p))}
    (hG : component _ 0 G = 1) (h : IsGaussian Λ G) (h' : IsGaussian Λ' G) : Λ = Λ' := by
  have key : ∀ {M : Matrix (Colour p) (Colour p) ℚ}, IsGaussian M G →
      component _ 1 G - (2 : ℚ)⁻¹ • ∑ x, ∑ y, M x y • colouredStrut ℚ x y ∈
        strutFreePart ℚ p := by
    intro M hM
    have h1 := hM.2 1
    rw [gaussianPerturbation, component_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h1
    simp only [zero_add] at h1
    rw [component_quadraticExp_zero, component_quadraticExp_one, one_mul] at h1
    convert h1 using 1
    simp [hG, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hd := Submodule.sub_mem _ (key h') (key h)
  ext a b
  classical
  set g : (Colour p → ℕ) → ℚ := fun m => if m = (strandChord a b).numLegs then 1 else 0 with hg
  have hzero : ∀ z ∈ strutFreePart ℚ p, legCount ℚ (colourKinds p) g z = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨D, hD, rfl⟩ := hz
      rw [legCount_of]
      split_ifs with hV
      · have hL : IsEmpty D.L := ⟨fun l =>
          (Fintype.card_eq_zero_iff.mp hV).false (hD l).choose.1⟩
        refine if_neg fun hn => ?_
        have ha := congrFun hn a
        have h0 : D.numLegs a = 0 := List.length_eq_zero_iff.mpr
          (List.eq_nil_iff_forall_not_mem.mpr fun l _ => hL.false l)
        rw [h0, colouredOpenAlgebra.numLegs_strandChord, if_pos rfl] at ha
        omega
      · rfl
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, hx, smul_zero]
  have hval : ∀ x y, legCount ℚ (colourKinds p) g (colouredStrut ℚ x y) =
      if x = a ∧ y = b ∨ x = b ∧ y = a then 1 else 0 := by
    intro x y
    rw [colouredStrut, legCount_of, if_pos (show Fintype.card (strandChord x y).V = 0 from rfl)]
    refine if_congr ⟨fun hn => ?_, fun hxy => ?_⟩ rfl rfl
    · by_contra hne
      exact hne ((colouredOpenAlgebra.of_strandChord_eq_iff ℚ x y a b).mp (eq_of_numLegs hn))
    · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · funext s
        rw [colouredOpenAlgebra.numLegs_strandChord, colouredOpenAlgebra.numLegs_strandChord,
          Nat.add_comm]
  have := hzero _ hd
  simp only [map_sub, map_smul, map_sum, hval, smul_eq_mul] at this
  have hsum : ∀ M : Matrix (Colour p) (Colour p) ℚ, M.IsSymm →
      ∑ x, ∑ y, M x y * (if x = a ∧ y = b ∨ x = b ∧ y = a then (1 : ℚ) else 0) =
        if a = b then M a b else 2 * M a b := by
    intro M hM
    rw [← Fintype.sum_prod_type']
    have hb : ∀ q : Colour p × Colour p, (M q.1 q.2 *
        if q.1 = a ∧ q.2 = b ∨ q.1 = b ∧ q.2 = a then (1 : ℚ) else 0) =
          if q ∈ ({(a, b), (b, a)} : Finset _) then M q.1 q.2 else 0 := by
      intro q
      rw [mul_ite, mul_one, mul_zero]
      refine if_congr ?_ rfl rfl
      simp [Prod.ext_iff]
    rw [Finset.sum_congr rfl fun q _ => hb q, Finset.sum_ite_mem, Finset.univ_inter]
    split_ifs with hab
    · subst hab; simp
    · rw [Finset.sum_pair (by simp [hab]), hM.apply a b]
      ring
  rw [hsum Λ h.1, hsum Λ' h'.1] at this
  split_ifs at this <;> linarith

/-- Removing a strut kills the strut-free part. -/
theorem removeChord_of_mem (a b : Colour p) {z : TangleSpace ℚ (colourKinds p)}
    (hz : z ∈ strutFreePart ℚ p) :
    removeChord (colouredOpenAlgebra.colourKinds_ne_circledAsterisk p) a b z = 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    rw [removeChord_of, splitSum]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h : D.IsNodeColoring c
    · rw [dif_pos h, LinearMap.comp_apply, LinearMap.lsmul_apply, chordCount_of, if_neg, zero_smul]
      rintro ⟨hV, hn⟩
      obtain ⟨l⟩ : Nonempty (D.part c h 0).L := by
        refine Fintype.card_pos_iff.mp ?_
        rw [← sum_numLegs_eq_card, hn, sum_chordFeet]
        exact two_pos
      rcases hp : (D.part c h 0).graph.pair (Sum.inr l) with ⟨v, i⟩ | l'
      · exact (Fintype.card_eq_zero_iff.mp hV).elim v
      · obtain ⟨q, hq⟩ := hD l.1
        exact Sum.inl_ne_inr (hq.symm.trans (pair_val_of_part_pair D h 0 hp))
    · rw [dif_neg h]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- Removing a strut lowers the degree of a Gaussian by one and multiplies it by the entry of its
matrix, halved on the diagonal. -/
theorem removeChord_component_isGaussian {Λ : Matrix (Colour p) (Colour p) ℚ}
    {G : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p))} (h : IsGaussian Λ G)
    (a b : Colour p) (d : ℕ) :
    removeChord (colouredOpenAlgebra.colourKinds_ne_circledAsterisk p) a b
        (component _ (d + 1) G) = Aarhus.strutScalar Λ a b • component _ d G := by
  conv_lhs => rw [← quadraticExp_mul_gaussianPerturbation Λ G]
  conv_rhs => rw [← quadraticExp_mul_gaussianPerturbation Λ G]
  have h0 := Aarhus.removeChord_of_degree_zero a b (component_mem 0 (quadraticExp Λ))
  rw [component_mul, component_mul, map_sum, Finset.Nat.sum_antidiagonal_succ]
  simp only [Aarhus.removeChord_mul, removeChord_of_mem a b (h.2 _), mul_zero, add_zero, h0,
    zero_mul, zero_add,
    Aarhus.removeChord_component_quadraticExp h.1, smul_mul_assoc, ← Finset.smul_sum]

/-- The matrix of a nonzero Gaussian is unique, whatever its term of degree zero. -/
theorem isGaussian_unique_of_ne_zero {Λ Λ' : Matrix (Colour p) (Colour p) ℚ}
    {G : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p))} (hG : G ≠ 0)
    (h : IsGaussian Λ G) (h' : IsGaussian Λ' G) : Λ = Λ' := by
  obtain ⟨d, hd⟩ : ∃ d, component _ d G ≠ 0 := by
    by_contra! hc
    exact hG (GradedCompletion.ext fun m => by rw [hc m, map_zero])
  ext a b
  have := (removeChord_component_isGaussian h a b d).symm.trans
    (removeChord_component_isGaussian h' a b d)
  have hs : Aarhus.strutScalar Λ a b = Aarhus.strutScalar Λ' a b := by
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at this
    exact sub_eq_zero.mp (this.resolve_right hd)
  unfold Aarhus.strutScalar at hs
  split_ifs at hs with hab
  · subst hab; simpa using hs
  · exact hs

/-- A nonzero Gaussian is `exp (Q / 2) ⊔ P` for one quadratic `Q` and one series `P` without strut
components only, namely its matrix and its perturbation. -/
theorem gaussian_presentation_unique {Λ Λ' : Matrix (Colour p) (Colour p) ℚ}
    {G P : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p))} (hG : G ≠ 0)
    (h : IsGaussian Λ G) (hs : Λ'.IsSymm)
    (hP : ∀ d, component _ d P ∈ strutFreePart ℚ p) (he : G = quadraticExp Λ' * P) :
    Λ' = Λ ∧ P = gaussianPerturbation Λ G := by
  have hΛ : Λ' = Λ :=
    isGaussian_unique_of_ne_zero hG (he ▸ isGaussian_quadraticExp_mul hs hP) h
  refine ⟨hΛ, ?_⟩
  rw [he, hΛ, gaussianPerturbation_quadraticExp_mul]

/-- The perturbation of a Gaussian has no strut components and gives the Gaussian back. -/
theorem gaussianPerturbation_spec {Λ : Matrix (Colour p) (Colour p) ℚ}
    {G : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p))} (h : IsGaussian Λ G) :
    (∀ d, component _ d (gaussianPerturbation Λ G) ∈ strutFreePart ℚ p) ∧
      quadraticExp Λ * gaussianPerturbation Λ G = G :=
  ⟨h.2, quadraticExp_mul_gaussianPerturbation Λ G⟩

/-- The source's form: `G` is Gaussian with the symmetric matrix `Λ` exactly when it is the
exponential of half the quadratic times some series without strut components. -/
theorem isGaussian_iff_exists {Λ : Matrix (Colour p) (Colour p) ℚ}
    {G : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p))} :
    IsGaussian Λ G ↔ Λ.IsSymm ∧ ∃ P : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p)),
      (∀ d, component _ d P ∈ strutFreePart ℚ p) ∧ G = quadraticExp Λ * P :=
  ⟨fun h => ⟨h.1, _, h.2, (quadraticExp_mul_gaussianPerturbation Λ G).symm⟩,
    fun ⟨hs, _, hP, he⟩ => he ▸ isGaussian_quadraticExp_mul hs hP⟩

/-- A series free of struts is Gaussian with the zero matrix, a degenerate quadratic. -/
theorem isGaussian_zero_iff {G : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p))} :
    IsGaussian (0 : Matrix (Colour p) (Colour p) ℚ) G ↔
      ∀ d, component _ d G ∈ strutFreePart ℚ p := by
  have h : gaussianPerturbation (0 : Matrix (Colour p) (Colour p) ℚ) G = G := by
    have e : quadraticExp (0 : Matrix (Colour p) (Colour p) ℚ) = 1 := by
      unfold quadraticExp
      refine Eq.trans (congrArg GradedCompletion.exp (GradedCompletion.ext fun m => ?_)) exp_zero
      simp [ofHomogeneous]
    rw [gaussianPerturbation, neg_zero, e, one_mul]
  exact ⟨fun hG d => h ▸ hG.2 d, fun hG => ⟨Matrix.isSymm_zero, fun d => h.symm ▸ hG d⟩⟩

/-- A non-symmetric matrix is the matrix of no Gaussian. -/

theorem not_isGaussian_of_not_isSymm {Λ : Matrix (Colour p) (Colour p) ℚ} (h : ¬ Λ.IsSymm)
    (G : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p))) : ¬ IsGaussian Λ G :=
  fun hG => h hG.1

/-- With the wrong matrix the Gaussian alone is not Gaussian. -/
theorem not_isGaussian_quadraticExp :
    ¬ IsGaussian (Matrix.of fun _ _ : Colour 1 => (2 : ℚ))
      (quadraticExp (Matrix.of fun _ _ : Colour 1 => (1 : ℚ))) := by
  intro h
  have h' := isGaussian_quadraticExp (Λ := Matrix.of fun _ _ : Colour 1 => (1 : ℚ))
    (Matrix.IsSymm.ext fun _ _ => rfl)
  have := congrFun (congrFun (isGaussian_unique (component_quadraticExp_zero _) h h') 0) 0
  norm_num at this

/-- A strut among the perturbation is refused. -/
theorem not_isGaussian_strut (x y : Colour p) :
    ¬ IsGaussian (1 : Matrix (Colour p) (Colour p) ℚ) (quadraticExp 1 *
      (1 + ofHomogeneous _ 1 ⟨colouredStrut ℚ x y, colouredStrut_mem_degreePart ℚ x y⟩)) := by
  intro h
  have h1 := h.2 1
  rw [gaussianPerturbation_quadraticExp_mul, map_add, component_one, if_neg one_ne_zero,
    zero_add, component_ofHomogeneous_self] at h1
  exact colouredStrut_notMem x y h1

/-! ### The pairing with the dual struts -/

theorem strutPairing_of (A : Matrix (Colour p) (Colour p) ℚ) (D : TangleDiagram (Colour p)) :
    strutPairing A (TangleSpace.of ℚ (colourKinds p) D) =
      glueThroughStruts A D.site (D.graph.cls ℚ) := by
  rw [strutPairing, TangleSpace.lift_of]

/-- The glued graph of one bijection. -/
theorem joinEnds_cls {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] {K : ℕ}
    (D : Diagram V L) (e : Fin K × Bool ≃ L) :
    joinEnds K (Space.relabelLegs ℚ e.symm (D.cls ℚ)) =
      (0 : ℚ) ^ (D.relabelLegs e.symm).glueLoops flipEnds •
        (((D.relabelLegs e.symm).glue flipEnds
          (Diagram.glueValid_of_involutive _ flipEnds_flipEnds)).relabelLegs
            (Equiv.equivOfIsEmpty {l : Fin K × Bool // flipEnds l = l} Empty)).cls ℚ := by
  rw [Space.relabelLegs_cls, joinEnds, LinearMap.comp_apply, Space.contract_cls, map_smul,
    Space.relabelLegs_cls]

/-- The empty diagram pairs to the empty graph. -/
theorem strutPairing_one (A : Matrix (Colour p) (Colour p) ℚ) : strutPairing A 1 = 1 := by
  have h1 : (1 : TangleSpace ℚ (colourKinds p)) =
      TangleSpace.of ℚ (colourKinds p) (empty (Colour p)) := rfl
  rw [h1, strutPairing_of]
  unfold glueThroughStruts
  have : IsEmpty (empty (Colour p)).L := (inferInstance : IsEmpty Empty)
  have hc : Fintype.card (empty (Colour p)).L / 2 = 0 := by simp [Fintype.card_eq_zero]
  have : Subsingleton (Fin (Fintype.card (empty (Colour p)).L / 2) × Bool ≃ (empty (Colour p)).L) :=
    ⟨fun e e' => Equiv.ext fun x => (e x : Empty).elim⟩
  let e0 : Fin (Fintype.card (empty (Colour p)).L / 2) × Bool ≃ (empty (Colour p)).L :=
    ⟨fun x => (Fin.cast hc x.1).elim0, fun l => (l : Empty).elim,
      fun x => (Fin.cast hc x.1).elim0, fun l => (l : Empty).elim⟩
  rw [LinearMap.smul_apply, LinearMap.sum_apply, Fintype.sum_subsingleton _ e0,
    LinearMap.smul_apply, LinearMap.comp_apply, joinEnds_cls]
  have hK : IsEmpty (Fin (Fintype.card (empty (Colour p)).L / 2)) := by rw [hc]; infer_instance
  have hl : ((empty (Colour p)).graph.relabelLegs e0.symm).glueLoops flipEnds = 0 :=
    Diagram.glueLoops_eq_zero_of_glueProper fun l => isEmptyElim l
  have hs : ((-2 : ℚ)⁻¹ ^ (Fintype.card (empty (Colour p)).L / 2) /
      (Fintype.card (empty (Colour p)).L / 2).factorial) = 1 := by simp
  rw [hl, pow_zero, one_smul, hs, one_smul, Finset.prod_of_isEmpty, one_smul]
  have hV : IsEmpty (empty (Colour p)).V := (inferInstance : IsEmpty Empty)
  rw [Space.one_def, Diagram.cls_eq_of _ (Equiv.equivOfIsEmpty _ (Fin 0)), Diagram.cls_fin]
  exact congrArg _ (Diagram.eq_of_isEmpty _ _)

/-- A diagram with an odd number of legs pairs to zero. -/
theorem strutPairing_tripod (A : Matrix (Colour p) (Colour p) ℚ) (a b c : Colour p) :
    strutPairing A (TangleSpace.of ℚ (colourKinds p) (strandTripod a b c)) = 0 := by
  rw [strutPairing_of]
  unfold glueThroughStruts
  have : IsEmpty (Fin (Fintype.card (strandTripod a b c).L / 2) × Bool ≃ (strandTripod a b c).L) :=
    ⟨fun e => by
      have := Fintype.card_congr e
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
      have h3 : Fintype.card (strandTripod a b c).L = 3 := Fintype.card_fin 3
      omega⟩
  simp [Finset.sum_of_isEmpty]


/-! ### The wheel with two spokes and chains of struts -/

/-- Gluing all legs of a chain, so that no circle closes or not, leaves the theta graph. -/
theorem glue_chain {K m : ℕ} (e : Fin K × Bool ≃ Fin (2 * m + 2)) :
    (((chainGraph m).relabelLegs e.symm).glue flipEnds
      (Diagram.glueValid_of_involutive _ flipEnds_flipEnds)).relabelLegs
        (Equiv.equivOfIsEmpty {l : Fin K × Bool // flipEnds l = l} Empty) = Diagram.theta := by
  set G := (((chainGraph m).relabelLegs e.symm).glue flipEnds
    (Diagram.glueValid_of_involutive _ flipEnds_flipEnds)).relabelLegs
      (Equiv.equivOfIsEmpty {l : Fin K × Bool // flipEnds l = l} Empty) with hG
  have inner : ∀ (v : Fin 2) (i : Fin 3), i ≠ 0 →
      G.pair (Sum.inl (v, i)) = Sum.inl (v + 1, -i) := by
    intro v i hi
    have h0 : ((chainGraph m).relabelLegs e.symm).pair (Sum.inl (v, i)) =
        Sum.inl (v + 1, -i) := by
      have hv : (chainGraph m).pair (Sum.inl (v, i)) = Sum.inl (v + 1, -i) := by
        change chainFun m (Sum.inl (v, i)) = _
        fin_cases i
        · exact absurd rfl hi
        · rfl
        · rfl
      have := Diagram.map_pair_apply (Diagram.legEquiv (Fin 2) e.symm) (chainGraph m) (Sum.inl (v, i))
      rw [hv] at this
      exact this
    have h1 := Diagram.glue_pair_inl _ (Diagram.glueValid_of_involutive
      ((chainGraph m).relabelLegs e.symm) flipEnds_flipEnds) h0
    exact (Diagram.map_pair_apply (Diagram.legEquiv (Fin 2) _) _ (Sum.inl (v, i))).trans
      (congrArg (Diagram.legEquiv _ _) h1)
  refine Diagram.ext fun x => ?_
  rcases x with ⟨v, i⟩ | l
  · by_cases hi : i = 0
    · subst hi
      change G.pair (Sum.inl (v, 0)) = Sum.inl (v + 1, 0)
      rcases hy : G.pair (Sum.inl (v, 0)) with ⟨w, j⟩ | l
      · by_cases hj : j = 0
        · subst hj
          by_cases hw : w = v
          · exact absurd (by rw [hy, hw]) (G.pair_ne (Sum.inl (v, 0)))
          · have h01 : ∀ a b : Fin 2, b ≠ a → b = a + 1 := by decide
            rw [h01 v w hw]
        · have h2 := congrArg G.pair hy
          rw [G.pair_pair, inner w j hj] at h2
          have h3 : (0 : Fin 3) = -j := congrArg Prod.snd (Sum.inl_injective h2)
          exact absurd (neg_eq_zero.mp h3.symm) hj
      · exact l.elim
    · exact inner v i hi
  · exact l.elim

/-- The ends of `m + 1` struts on the legs of the chain of `m` struts, the ends `2 j` and
`2 j + 1` at one strut. -/
def chainEnds (m : ℕ) : Fin ((2 * m + 2) / 2) × Bool ≃ Fin (2 * m + 2) where
  toFun x := ⟨2 * x.1.1 + (if x.2 then 1 else 0), by
    have := x.1.2
    split_ifs <;> omega⟩
  invFun l := (⟨l.1 / 2, by omega⟩, decide (l.1 % 2 = 1))
  left_inv x := by
    obtain ⟨⟨j, hj⟩, b⟩ := x
    cases b <;> simp <;> omega
  right_inv l := Fin.ext (by
    rcases Nat.mod_two_eq_zero_or_one l.1 with h | h <;> simp [h] <;> omega)

theorem glueLoops_chainEnds (m : ℕ) :
    ((chainGraph m).relabelLegs (chainEnds m).symm).glueLoops flipEnds = 0 := by
  set G := (chainGraph m).relabelLegs (chainEnds m).symm with hG
  have hflip : Function.Injective (flipEnds (K := (2 * m + 2) / 2)) :=
    Function.Involutive.injective flipEnds_flipEnds
  have hne : ∀ x, Diagram.legMap (V := Fin 2) flipEnds (Sum.inr x) ≠
      (Sum.inr x : HalfEdge (Fin 2) (Fin ((2 * m + 2) / 2) × Bool)) := fun x h => by
    have h' : flipEnds x = x := Sum.inr_injective h
    exact (isEmpty_fixed_flipEnds _).false ⟨x, h'⟩
  have hpair : ∀ x, G.pair (Sum.inr x) =
      Diagram.legEquiv _ (chainEnds m).symm (chainFun m (Sum.inr (chainEnds m x))) := by
    intro x
    have := Diagram.map_pair_apply (Diagram.legEquiv (Fin 2) (chainEnds m).symm) (chainGraph m)
      (Sum.inr (chainEnds m x))
    have hx : Diagram.legEquiv (Fin 2) (chainEnds m).symm (Sum.inr (chainEnds m x)) =
        Sum.inr x := congrArg Sum.inr ((chainEnds m).symm_apply_apply x)
    rw [hx] at this
    exact this
  have step : ∀ (x : Fin ((2 * m + 2) / 2) × Bool),
      ∃ n, Diagram.legMap flipEnds (G.chase flipEnds n (Sum.inr x)) = G.chase flipEnds n (Sum.inr x) := by
    rintro ⟨⟨j, hj⟩, b⟩
    cases b
    · induction hd : m - j generalizing j with
      | zero =>
        refine ⟨1, ?_⟩
        have he : chainEnds m (flipEnds (⟨j, hj⟩, false)) = Fin.last _ :=
          Fin.ext (by simp [chainEnds, flipEnds]; omega)
        have h1 : G.pair (Diagram.legMap flipEnds (Sum.inr (⟨j, hj⟩, false))) = Sum.inl (1, 0) := by
          rw [Diagram.legMap, Sum.map_inr, hpair, he]
          simp [chainFun, Diagram.legEquiv]
        unfold Diagram.chase
        rw [if_neg (hne _), h1]
        rfl
      | succ d ih =>
        obtain ⟨n, hn⟩ := ih (j + 1) (by omega) (by omega)
        refine ⟨n + 1, ?_⟩
        have he : chainFun m (Sum.inr (chainEnds m (flipEnds (⟨j, hj⟩, false)))) =
            Sum.inr (chainEnds m (⟨j + 1, by omega⟩, false)) := by
          simp only [chainFun, chainEnds, flipEnds, Equiv.coe_fn_mk, Bool.not_false, if_true]
          rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          exact congrArg Sum.inr (Fin.ext (by simp; omega))
        have h1 : G.pair (Diagram.legMap flipEnds (Sum.inr (⟨j, hj⟩, false))) =
            Sum.inr (⟨j + 1, by omega⟩, false) := by
          rw [Diagram.legMap, Sum.map_inr, hpair, he]
          exact congrArg Sum.inr ((chainEnds m).symm_apply_apply _)
        rw [Diagram.chase, if_neg (hne _), h1]
        exact hn
    · induction j with
      | zero =>
        refine ⟨1, ?_⟩
        have he : chainEnds m (flipEnds (⟨0, hj⟩, true)) = 0 :=
          Fin.ext (by simp [chainEnds, flipEnds])
        have h1 : G.pair (Diagram.legMap flipEnds (Sum.inr (⟨0, hj⟩, true))) = Sum.inl (0, 0) := by
          rw [Diagram.legMap, Sum.map_inr, hpair, he]
          simp [chainFun, Diagram.legEquiv]
        unfold Diagram.chase
        rw [if_neg (hne _), h1]
        rfl
      | succ j ih =>
        obtain ⟨n, hn⟩ := ih (by omega)
        refine ⟨n + 1, ?_⟩
        have he : chainFun m (Sum.inr (chainEnds m (flipEnds (⟨j + 1, hj⟩, true)))) =
            Sum.inr (chainEnds m (⟨j, by omega⟩, true)) := by
          simp only [chainFun, chainEnds, flipEnds, Equiv.coe_fn_mk, Bool.not_true,
            Bool.false_eq_true, if_false, if_true]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          exact congrArg Sum.inr (Fin.ext (by simp; omega))
        have h1 : G.pair (Diagram.legMap flipEnds (Sum.inr (⟨j + 1, hj⟩, true))) =
            Sum.inr (⟨j, by omega⟩, true) := by
          rw [Diagram.legMap, Sum.map_inr, hpair, he]
          exact congrArg Sum.inr ((chainEnds m).symm_apply_apply _)
        rw [Diagram.chase, if_neg (hne _), h1]
        exact hn
  exact Diagram.glueLoops_eq_zero_of_glueProper
    (Diagram.glueProper_of_forall_exists G hflip step)

theorem site_chain (m : ℕ) (l : (chain m).L) : (chain m).site l = 0 := Subsingleton.elim _ _

/-- The pairing of a chain is a multiple of the theta graph: the number of gluings that close no
circle, times the factor of the struts. -/
theorem strutPairing_chain (A : Matrix (Colour 1) (Colour 1) ℚ) (m : ℕ) :
    strutPairing A (TangleSpace.of ℚ (colourKinds 1) (chain m)) =
      ((-2 : ℚ)⁻¹ ^ (Fintype.card (chain m).L / 2) / (Fintype.card (chain m).L / 2).factorial *
        A 0 0 ^ (Fintype.card (chain m).L / 2) *
        (Finset.univ.filter fun e : Fin (Fintype.card (chain m).L / 2) × Bool ≃ (chain m).L =>
          ((chain m).graph.relabelLegs e.symm).glueLoops flipEnds = 0).card) •
        Diagram.theta.cls ℚ := by
  rw [strutPairing_of]
  unfold glueThroughStruts
  rw [LinearMap.smul_apply, LinearMap.sum_apply, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul ℚ,
    ← Finset.sum_const, Finset.sum_filter]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, joinEnds_cls]
  erw [glue_chain (m := m) e]
  simp only [site_chain, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  split_ifs with h
  · rw [h, pow_zero, one_smul]
    rfl
  · rw [zero_pow h, zero_smul, smul_zero, smul_zero]

theorem card_chain (m : ℕ) : Fintype.card (chain m).L = 2 * m + 2 := Fintype.card_fin _

/-- Some gluing of a chain closes no circle. -/
theorem exists_glueLoops_chain (m : ℕ) :
    ∃ e : Fin (Fintype.card (chain m).L / 2) × Bool ≃ (chain m).L,
      ((chain m).graph.relabelLegs e.symm).glueLoops flipEnds = 0 := by
  rw [card_chain]
  exact ⟨chainEnds m, glueLoops_chainEnds m⟩

/-- The wheel with two spokes of one colour pairs to minus the entry times the theta graph. -/
theorem strutPairing_wheel (A : Matrix (Colour 1) (Colour 1) ℚ) :
    strutPairing A (TangleSpace.of ℚ (colourKinds 1) (chain 0)) =
      (-A 0 0) • Diagram.theta.cls ℚ := by
  have key : strutPairing A (TangleSpace.of ℚ (colourKinds 1) (chain 0)) =
      ((-2 : ℚ)⁻¹ ^ 1 / (Nat.factorial 1) * A 0 0 ^ 1 *
        (Finset.univ.filter fun e : Fin 1 × Bool ≃ Fin 2 =>
          ((chain 0).graph.relabelLegs e.symm).glueLoops flipEnds = 0).card) •
        Diagram.theta.cls ℚ := strutPairing_chain A 0
  have h2 : (Finset.univ.filter fun e : Fin 1 × Bool ≃ Fin 2 =>
      ((chain 0).graph.relabelLegs e.symm).glueLoops flipEnds = 0).card = 2 := by decide +kernel
  rw [key, h2]
  congr 1
  norm_num
  ring

/-- Chains of every length pair to multiples of the theta graph other than zero. -/
theorem strutPairing_chain_ne_zero (m : ℕ) :
    ∃ c : ℚ, c ≠ 0 ∧ strutPairing (1 : Matrix (Colour 1) (Colour 1) ℚ)
      (TangleSpace.of ℚ (colourKinds 1) (chain m)) = c • Diagram.theta.cls ℚ := by
  refine ⟨_, ?_, strutPairing_chain 1 m⟩
  obtain ⟨e, he⟩ := exists_glueLoops_chain m
  refine mul_ne_zero (mul_ne_zero (div_ne_zero (by simp) ?_) (by simp)) ?_
  · exact_mod_cast Nat.factorial_ne_zero _
  · exact_mod_cast (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩).ne'

/-! ### Four legs of two colours -/

theorem site_twoVertexTree (l : twoVertexTree.L) : twoVertexTree.site l = l.2 := by
  refine twoVertexTree.site_eq_of_mem ?_
  revert l
  decide

/-- The sign of the glued graph of one bijection: the integral state sum, `0` with a circle. -/
def treeTerm (e : Fin 2 × Bool ≃ Fin 2 × Fin 2) : ℤ :=
  if (twoVertexGraph.relabelLegs e.symm).glueLoops flipEnds = 0 then
    (((twoVertexGraph.relabelLegs e.symm).glue flipEnds
      (Diagram.glueValid_of_involutive _ flipEnds_flipEnds)).relabelLegs
        (Equiv.equivOfIsEmpty {l : Fin 2 × Bool // flipEnds l = l} Empty)).stateSum epsilonInt
      (fun l : Empty => l.elim)
  else 0

/-- On four legs of two colours the determinant of the matrix appears: for `[[2, 1], [1, 3]]`,
with determinant `5`, the weight of the cross product is `±30`, six times it. -/
theorem strutPairing_twoVertexTree :
    (Space.epsilonWeight ℚ (fun l : Empty => l.elim)
      (strutPairing !![(2 : ℚ), 1; 1, 3] (TangleSpace.of ℚ (colourKinds 2) twoVertexTree))) ^ 2 =
      900 := by
  have hsum : (∑ e : Fin 2 × Bool ≃ Fin 2 × Fin 2,
      (∏ j, (!![(2 : ℤ), 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℤ) (e (j, false)).2 (e (j, true)).2) *
        treeTerm e) ^ 2 = 57600 := by decide +kernel
  have key : strutPairing !![(2 : ℚ), 1; 1, 3] (TangleSpace.of ℚ (colourKinds 2) twoVertexTree) =
      ((-2 : ℚ)⁻¹ ^ 2 / (Nat.factorial 2)) • ∑ e : Fin 2 × Bool ≃ Fin 2 × Fin 2,
        (∏ j, (!![(2 : ℚ), 1; 1, 3] : Matrix (Colour 2) (Colour 2) ℚ) (twoVertexTree.site (e (j, false)))
          (twoVertexTree.site (e (j, true)))) •
          joinEnds 2 (Space.relabelLegs ℚ e.symm (twoVertexGraph.cls ℚ)) := by
    rw [strutPairing_of]
    unfold glueThroughStruts
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    rfl
  have hterm : ∀ e : Fin 2 × Bool ≃ Fin 2 × Fin 2,
      Space.epsilonWeight ℚ (fun l : Empty => l.elim)
        (joinEnds 2 (Space.relabelLegs ℚ e.symm (twoVertexGraph.cls ℚ))) =
          (treeTerm e : ℚ) := by
    intro e
    rw [joinEnds_cls, map_smul, Space.epsilonWeight_cls, treeTerm]
    split_ifs with h
    · rw [h, pow_zero, one_smul]
    · rw [zero_pow h, zero_smul, Int.cast_zero]
  have hA : ∀ a b : Fin 2, (!![(2 : ℚ), 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℚ) a b =
      (((!![(2 : ℤ), 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℤ) a b : ℤ) : ℚ) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp
  rw [key, map_smul, map_sum]
  have hsum' := congrArg (fun z : ℤ => (z : ℚ)) hsum
  simp only [Int.cast_pow, Int.cast_sum, Int.cast_mul, Int.cast_prod, ← hA] at hsum'
  norm_num at hsum'
  have hsite : ∀ l : Fin 2 × Fin 2, twoVertexTree.site l = l.2 := site_twoVertexTree
  simp only [map_smul, smul_eq_mul, hsite]
  rw [Finset.sum_congr rfl fun e _ => by rw [hterm e]]
  rw [mul_pow]
  norm_num [Nat.factorial] at hsum' ⊢
  linarith

/-! ### The formal integral -/

/-- A strut-free term of degree above `4 n` gives no graph with at most `2 n` vertices. -/
theorem strutPairing_mem_vertexGT (A : Matrix (Colour p) (Colour p) ℚ) {d n : ℕ} (hd : 4 * n < d)
    {D : TangleDiagram (Colour p)} (hD : D.graph.LegsOnVertices) (hdeg : D.degree = d) :
    strutPairing A (TangleSpace.of ℚ (colourKinds p) D) ∈
      Space.trivalentPart ℚ Empty (Fintype.card D.V) ∧ 2 * n < Fintype.card D.V := by
  constructor
  · rw [strutPairing_of]
    unfold glueThroughStruts
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ => ?_)
    rw [LinearMap.smul_apply, LinearMap.comp_apply, joinEnds_cls]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Space.cls_mem_trivalentPart ℚ _))
  · have hL : Fintype.card D.L ≤ Fintype.card (D.V × Fin 3) := by
      refine Fintype.card_le_of_injective (fun l => (hD l).choose) fun a b h => ?_
      have ha := (hD a).choose_spec
      rw [show (hD a).choose = (hD b).choose from h, ← (hD b).choose_spec] at ha
      exact Sum.inr_injective (D.graph.pair_injective ha)
    rw [Fintype.card_prod, Fintype.card_fin] at hL
    have : (Fintype.card D.V + Fintype.card D.L) / 2 = d := hdeg
    omega

/-- The term of degree `n` of the integral. -/
theorem component_gaussianIntegral (Λ : Matrix (Colour p) (Colour p) ℚ)
    (G : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p))) (n : ℕ) :
    component (Space.degreePart ℚ) n (gaussianIntegral Λ G) =
      Space.vertexProj ℚ Empty (2 * n) (∑ d ∈ Finset.range (4 * n + 1),
        strutPairing Λ⁻¹ (component _ d (gaussianPerturbation Λ G))) :=
  by
  rw [component_apply]
  unfold gaussianIntegral
  rw [PowerSeries.coeff_mk]

/-- The integral of the Gaussian alone is the empty graph. -/
theorem gaussianIntegral_quadraticExp {Λ : Matrix (Colour p) (Colour p) ℚ} :
    gaussianIntegral Λ (quadraticExp Λ) = 1 := by
  refine GradedCompletion.ext fun n => ?_
  rw [component_gaussianIntegral, component_one, gaussianPerturbation_quadraticExp]
  have h1 : ∑ d ∈ Finset.range (4 * n + 1), strutPairing Λ⁻¹
      (component (TangleSpace.degreePart ℚ (colourKinds p)) d 1) = 1 := by
    rw [Finset.sum_eq_single 0, component_zero_one, strutPairing_one]
    · intro d _ hd
      rw [component_one, if_neg hd, map_zero]
    · simp
  rw [h1]
  split_ifs with hn
  · subst hn
    exact Space.vertexProj_of_mem ℚ 0 (Space.one_mem_trivalentPart ℚ)
  · exact Space.vertexProj_of_mem_ne ℚ (by omega) (Space.one_mem_trivalentPart ℚ)

/-- The wheel with two spokes as a homogeneous term of degree two. -/
def wheelTerm : TangleSpace.degreePart ℚ (colourKinds 1) 2 :=
  ⟨TangleSpace.of ℚ (colourKinds 1) (chain 0), by
    have := of_mem_degreePart ℚ (colourKinds 1) (chain 0)
    rwa [chain_degree] at this⟩

/-- The matrix with the one entry `2`. -/
def twoMatrix : Matrix (Colour 1) (Colour 1) ℚ := Matrix.of fun _ _ => 2

theorem twoMatrix_inv : twoMatrix⁻¹ = Matrix.of fun _ _ => (2 : ℚ)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  ext a b
  fin_cases a
  fin_cases b
  simp [twoMatrix, Matrix.mul_apply]

/-- The exponential of the strut `s_{00}` with a wheel of two spokes beside it is Gaussian, with the
matrix `(2)` and with no other matrix. -/
theorem isGaussian_wheel (Λ : Matrix (Colour 1) (Colour 1) ℚ) :
    IsGaussian Λ (quadraticExp twoMatrix * (1 + ofHomogeneous _ 2 wheelTerm)) ↔ Λ = twoMatrix := by
  have h : IsGaussian twoMatrix (quadraticExp twoMatrix * (1 + ofHomogeneous _ 2 wheelTerm)) := by
    refine isGaussian_quadraticExp_mul (Matrix.IsSymm.ext fun _ _ => rfl) fun d => ?_
    rw [map_add, component_one, component_ofHomogeneous]
    refine Submodule.add_mem _ ?_ ?_
    · split_ifs
      · exact one_mem_strutFreePart
      · exact Submodule.zero_mem _
    · split_ifs with hd
      · subst hd
        exact Submodule.subset_span ⟨chain 0, by
          change ∀ l : Fin (2 * 0 + 2), ∃ q, chainFun 0 (Sum.inr l) = Sum.inl q
          decide, rfl⟩
      · exact Submodule.zero_mem _
  refine ⟨fun hΛ => isGaussian_unique ?_ hΛ h, fun hΛ => hΛ ▸ h⟩
  rw [component_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    component_quadraticExp_zero, one_mul, map_add, component_one, if_pos rfl,
    component_ofHomogeneous, if_neg (by norm_num), add_zero]

/-- With the wheel of two spokes added to the Gaussian of the matrix `(2)`, the integral has in
degree one minus a half of the theta graph. -/
theorem gaussianIntegral_wheel :
    component _ 1 (gaussianIntegral twoMatrix
      (quadraticExp twoMatrix * (1 + ofHomogeneous _ 2 wheelTerm))) =
      (-(2 : ℚ)⁻¹) • Diagram.theta.cls ℚ := by
  rw [component_gaussianIntegral, gaussianPerturbation_quadraticExp_mul, twoMatrix_inv]
  have hsum : ∑ d ∈ Finset.range (4 * 1 + 1), strutPairing (Matrix.of fun _ _ : Colour 1 => (2 : ℚ)⁻¹)
      (component (TangleSpace.degreePart ℚ (colourKinds 1)) d (1 + ofHomogeneous _ 2 wheelTerm)) =
      1 + (-(2 : ℚ)⁻¹) • Diagram.theta.cls ℚ := by
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, map_add,
      component_one, component_ofHomogeneous]
    norm_num
    simp [wheelTerm, strutPairing_one, strutPairing_wheel]
  rw [hsum, map_add, Space.vertexProj_of_mem_ne ℚ (by omega) (Space.one_mem_trivalentPart ℚ),
    zero_add, Space.vertexProj_of_mem ℚ 2]
  exact Submodule.smul_mem _ _ (Space.cls_mem_trivalentPart ℚ Diagram.theta)

/-- The projection onto the diagrams of one degree. -/
def degreeProj (d : ℕ) : TangleSpace ℚ (colourKinds p) →ₗ[ℚ] TangleSpace ℚ (colourKinds p) :=
  TangleSpace.lift (fun D => if D.degree = d then TangleSpace.of ℚ (colourKinds p) D else 0)
    (fun D E h => by
      have hdeg : E.degree = D.degree := by
        obtain ⟨f, g, -, -⟩ := h
        unfold TangleDiagram.degree
        rw [Fintype.card_congr f, Fintype.card_congr g]
      simp only [hdeg]
      split_ifs
      · exact of_iso h
      · rfl)
    (fun D v i j hij => by
      have hdeg : (D.swapSlots v i j).degree = D.degree := rfl
      simp only [hdeg]
      split_ifs
      · exact of_swapSlots D v hij
      · rw [neg_zero])
    (fun D v w hD hvw => by
      have hdeg : ∀ j hj, (D.ihxSwap v w j hD hj).degree = D.degree := fun _ _ => rfl
      simp only [hdeg]
      split_ifs
      · exact of_ihx D hD hvw
      · rw [add_zero])
    (fun _ s _ _ _ _ _ hs _ => by
      rcases hs with hs | hs <;> exact absurd hs (by simp [colourKinds]))
    (fun _ s _ hs _ => absurd hs (by simp [colourKinds]))

theorem degreeProj_of (d : ℕ) (D : TangleDiagram (Colour p)) :
    degreeProj d (TangleSpace.of ℚ (colourKinds p) D) =
      if D.degree = d then TangleSpace.of ℚ (colourKinds p) D else 0 := by
  rw [degreeProj, TangleSpace.lift_of]

theorem degreeProj_of_mem {d : ℕ} {x : TangleSpace ℚ (colourKinds p)}
    (hx : x ∈ TangleSpace.degreePart ℚ (colourKinds p) d) : degreeProj d x = x := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    rw [degreeProj_of, if_pos hD]
  | zero => rw [map_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | smul r a _ ha => rw [map_smul, ha]

/-- The source's case: every non-degenerate Gaussian has a convergent integral. -/
theorem gaussianIntegralConverges_of_isGaussian {Λ : Matrix (Colour p) (Colour p) ℚ}
    {G : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p))} (h : IsGaussian Λ G)
    (hΛ : IsUnit Λ.det) : GaussianIntegralConverges Λ G := by
  refine ⟨h, hΛ, fun n => ?_⟩
  refine ⟨4 * n + 1, fun d hd => ?_⟩
  obtain ⟨x, hxd⟩ : ∃ x, x = component _ d (gaussianPerturbation Λ G) := ⟨_, rfl⟩
  rw [← hxd]
  have hmem : x ∈ Submodule.span ℚ {z | ∃ D : TangleDiagram (Colour p),
      D.graph.LegsOnVertices ∧ D.degree = d ∧ z = TangleSpace.of ℚ (colourKinds p) D} := by
    have hproj : degreeProj d x = x := degreeProj_of_mem (hxd ▸ component_mem _ _)
    rw [← hproj]
    have hx : x ∈ strutFreePart ℚ p := hxd ▸ h.2 d
    clear hproj hxd
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨D, hD, rfl⟩ := hz
      rw [degreeProj_of]
      split_ifs with hdeg
      · exact Submodule.subset_span ⟨D, hD, hdeg, rfl⟩
      · exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  clear hxd
  induction hmem using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨D, hD, hdeg, rfl⟩ := hz
    obtain ⟨h1, h2⟩ := strutPairing_mem_vertexGT Λ⁻¹ (n := n) (by omega) hD hdeg
    rcases Nat.even_or_odd (Fintype.card D.V) with ⟨j, hj⟩ | hodd
    · refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (by omega) ?_)
      rw [Space.degreePart, two_mul, ← hj]
      exact h1
    · have h0 : strutPairing Λ⁻¹ (TangleSpace.of ℚ (colourKinds p) D) = 0 := by
        rw [strutPairing_of]
        unfold glueThroughStruts
        have : IsEmpty (Fin (Fintype.card D.L / 2) × Bool ≃ D.L) := ⟨fun e => by
          have hc := Fintype.card_congr e
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
          obtain ⟨r, hr⟩ := D.even_card_halfEdge
          obtain ⟨t, ht⟩ := hodd
          omega⟩
        simp [Finset.sum_of_isEmpty]
      rw [h0]
      exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

/-- The source's notion back: the integral converges exactly for the non-degenerate Gaussians. -/
theorem gaussianIntegralConverges_iff {Λ : Matrix (Colour p) (Colour p) ℚ}
    {G : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p))} :
    GaussianIntegralConverges Λ G ↔ IsGaussian Λ G ∧ IsUnit Λ.det :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => gaussianIntegralConverges_of_isGaussian h.1 h.2⟩

/-- The matrix is the covariance matrix of the series: `1` is Gaussian with the matrix zero, so
with the matrix `1` it has no convergent integral, although only finitely many of its terms
contribute to each degree. -/
theorem not_gaussianIntegralConverges_one_colour :
    ¬ GaussianIntegralConverges (1 : Matrix (Colour 1) (Colour 1) ℚ) 1 := by
  intro h
  have h0 : IsGaussian (0 : Matrix (Colour 1) (Colour 1) ℚ) 1 := isGaussian_zero_iff.2 fun d => by
    rw [component_one]
    split_ifs
    · exact one_mem_strutFreePart
    · exact Submodule.zero_mem _
  exact one_ne_zero (isGaussian_unique (by rw [component_one, if_pos rfl]) h.1 h0)

/-- A Gaussian factor times a series with a strut has no convergent integral, although two terms
only are left when the factor is taken out: the series is not Gaussian with that matrix. -/
theorem not_gaussianIntegralConverges_strut :
    ¬ GaussianIntegralConverges (1 : Matrix (Colour 1) (Colour 1) ℚ) (quadraticExp 1 *
      (1 + ofHomogeneous _ 1 ⟨colouredStrut ℚ 0 0, colouredStrut_mem_degreePart ℚ 0 0⟩)) :=
  fun h => not_isGaussian_strut 0 0 h.1

/-- The chains of struts between two spokes give an integral that does not converge: each of
them pairs to a graph of degree one. -/
theorem not_gaussianIntegralConverges :
    ¬ GaussianIntegralConverges (1 : Matrix (Colour 1) (Colour 1) ℚ) (quadraticExp 1 * chains) := by
  intro h
  obtain ⟨N, hN⟩ := h.2.2 1
  have h1 := hN (N + 2) (by omega)
  rw [inv_one, gaussianPerturbation_quadraticExp_mul] at h1
  unfold chains at h1
  rw [component_mk, dif_pos (by omega : 2 ≤ N + 2)] at h1
  obtain ⟨c, hc, hval⟩ := strutPairing_chain_ne_zero (N + 2 - 2)
  rw [hval] at h1
  have h2 : Space.vertexProj ℚ Empty 2 (c • Diagram.theta.cls ℚ) = 0 := by
    have hle : (⨆ j, ⨆ _ : 1 < j, Space.degreePart ℚ j) ≤
        LinearMap.ker (Space.vertexProj ℚ Empty 2) :=
      iSup_le fun j => iSup_le fun hj x hx =>
        Space.vertexProj_of_mem_ne ℚ (by omega) hx
    exact hle h1
  rw [Space.vertexProj_of_mem ℚ 2
    (Submodule.smul_mem _ _ (Space.cls_mem_trivalentPart ℚ Diagram.theta))] at h2
  exact (smul_ne_zero hc (cls_theta_ne_zero ℚ)) h2

/-- The series `1` is a degenerate Gaussian of the zero matrix, and has no convergent integral. -/
theorem isGaussian_zero_not_gaussianIntegralConverges :
    IsGaussian (0 : Matrix (Colour 1) (Colour 1) ℚ) 1 ∧
      ¬ GaussianIntegralConverges (0 : Matrix (Colour 1) (Colour 1) ℚ) 1 := by
  refine ⟨isGaussian_zero_iff.2 fun d => ?_, fun h => not_isUnit_zero (M₀ := ℚ) ?_⟩
  · rw [component_one]
    split_ifs
    · exact one_mem_strutFreePart
    · exact Submodule.zero_mem _
  · simpa using h.2.1

theorem quadraticExp_fin_zero (A : Matrix (Colour 0) (Colour 0) ℚ) : quadraticExp A = 1 := by
  have h0 : (2 : ℚ)⁻¹ • ∑ x, ∑ y, A x y • colouredStrut ℚ x y = 0 := by simp
  unfold quadraticExp
  rw [show (⟨(2 : ℚ)⁻¹ • ∑ x, ∑ y, A x y • colouredStrut ℚ x y, _⟩ :
      TangleSpace.degreePart ℚ (colourKinds 0) 1) = 0 from Subtype.ext h0, map_zero, exp_zero]

/-- Without variables the integral of `1` is `1`. -/
theorem gaussianIntegral_one :
    gaussianIntegral (1 : Matrix (Colour 0) (Colour 0) ℚ) 1 = 1 := by
  have h : quadraticExp (1 : Matrix (Colour 0) (Colour 0) ℚ) = 1 := quadraticExp_fin_zero _
  conv_lhs => rw [← h]
  exact gaussianIntegral_quadraticExp

/-- The series `1` converges: only its term of degree zero is there. -/
theorem gaussianIntegralConverges_one :
    GaussianIntegralConverges (1 : Matrix (Colour 0) (Colour 0) ℚ) 1 := by
  refine ⟨⟨Matrix.isSymm_one, fun d => ?_⟩, by simp, fun n => ?_⟩
  · rw [gaussianPerturbation, quadraticExp_fin_zero, one_mul, component_one]
    split_ifs
    · exact one_mem_strutFreePart
    · exact Submodule.zero_mem _
  refine ⟨1, fun d hd => ?_⟩
  have h : gaussianPerturbation (1 : Matrix (Colour 0) (Colour 0) ℚ) 1 = 1 := by
    rw [gaussianPerturbation, quadraticExp_fin_zero, one_mul]
  rw [h, component_one, if_neg (by omega), map_zero]
  exact Submodule.zero_mem _

/-- Two spokes of one colour are glued by one strut in two ways, each giving the theta graph: the
pairing is minus the entry times the theta graph. -/
theorem glueThroughStruts_wheelGraph (A : Matrix (Colour 1) (Colour 1) ℚ) :
    glueThroughStruts A (fun _ : Fin 2 => (0 : Colour 1)) ((wheelGraph 2).cls ℚ) =
      (-A 0 0) • Diagram.theta.cls ℚ := by
  have hterm : ∀ e : Fin 1 × Bool ≃ Fin 2,
      joinEnds 1 (Space.relabelLegs ℚ e.symm ((wheelGraph 2).cls ℚ)) = Diagram.theta.cls ℚ := by
    intro e
    have hl : ∀ e : Fin 1 × Bool ≃ Fin 2,
        ((wheelGraph 2).relabelLegs e.symm).glueLoops flipEnds = 0 := by decide +kernel
    have hg : ∀ e : Fin 1 × Bool ≃ Fin 2,
        (((wheelGraph 2).relabelLegs e.symm).glue flipEnds
          (Diagram.glueValid_of_involutive _ flipEnds_flipEnds)).relabelLegs
            (Equiv.equivOfIsEmpty {l : Fin 1 × Bool // flipEnds l = l} Empty) = Diagram.theta := by
      intro e
      apply Diagram.ext
      revert e
      decide +kernel
    rw [joinEnds_cls, hl, hg, pow_zero, one_smul]
  have hc : Fintype.card (Fin 1 × Bool ≃ Fin 2) = 2 := by decide +kernel
  have key : glueThroughStruts A (fun _ : Fin 2 => (0 : Colour 1)) =
      ((-2 : ℚ)⁻¹ ^ 1 / (Nat.factorial 1)) • ∑ e : Fin 1 × Bool ≃ Fin 2,
        (∏ _j : Fin 1, A 0 0) • (joinEnds 1).comp (Space.relabelLegs ℚ e.symm) := rfl
  rw [key, LinearMap.smul_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, hterm, Finset.sum_const,
    Finset.card_univ, hc, Finset.prod_const, Fintype.card_fin, pow_one]
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul]
  congr 1
  norm_num

/-! ### The last term of the sum -/

/-- The graph of two separate vertices, the slot `i` of the vertex `v` carrying the leg
`3 v + i`. -/
def separateVertices : Diagram (Fin 2) (Fin 6) where
  pair := (Equiv.sumCongr (finProdFinEquiv (m := 2) (n := 3))
    (finProdFinEquiv (m := 2) (n := 3)).symm).trans (Equiv.sumComm _ _)
  pair_pair := fun x => by revert x; decide
  pair_ne := fun x => by revert x; decide

/-- Two tripods whose six legs all have different colours. -/
def sixColourTripods : TangleDiagram (Colour 6) where
  V := Fin 2
  L := Fin 6
  graph := separateVertices
  legs s := [s]
  legs_nodup _ := List.nodup_singleton _
  legs_disjoint := fun s t h a ha hb => h ((List.mem_singleton.1 ha).symm.trans (List.mem_singleton.1 hb))
  legs_cover := fun l => ⟨l, List.mem_singleton.2 rfl⟩
  linked_leg v := ⟨(finProdFinEquiv (m := 2) (n := 3) (v, 0) : Fin 6), Relation.ReflTransGen.single
    ⟨Sum.inl (v, 0), rfl, by revert v; decide⟩⟩

/-- The matrix that pairs the colour `x` with the colour `x + 3`. -/
def oppositeColours : Matrix (Colour 6) (Colour 6) ℚ :=
  Matrix.of fun x y => if y = x + 3 then 1 else 0

/-- Two tripods in six colours as a term of degree four. -/
def sixColourTerm : TangleSpace.degreePart ℚ (colourKinds 6) 4 :=
  ⟨TangleSpace.of ℚ (colourKinds 6) sixColourTripods,
    of_mem_degreePart ℚ (colourKinds 6) sixColourTripods⟩

/-- The weight of the graph of one bijection onto the six legs, counted when opposite colours are
joined. -/
def oppositeTerm (e : Fin 3 × Bool ≃ Fin 6) : ℤ :=
  if (∀ j, e (j, true) = e (j, false) + 3) ∧
      (separateVertices.relabelLegs e.symm).glueLoops flipEnds = 0 then
    (((separateVertices.relabelLegs e.symm).glue flipEnds
      (Diagram.glueValid_of_involutive _ flipEnds_flipEnds)).relabelLegs
        (Equiv.equivOfIsEmpty {l : Fin 3 × Bool // flipEnds l = l} Empty)).stateSum epsilonInt
      (fun l : Empty => l.elim)
  else 0

theorem oppositeColours_inv : oppositeColours⁻¹ = oppositeColours := by
  refine Matrix.inv_eq_left_inv ?_
  ext x y
  fin_cases x <;> fin_cases y <;> simp [oppositeColours, Matrix.mul_apply, Fin.sum_univ_six]

theorem strutPairing_sixColourTripods :
    strutPairing oppositeColours (TangleSpace.of ℚ (colourKinds 6) sixColourTripods) ∈
        Space.trivalentPart ℚ Empty 2 ∧
      Space.epsilonWeight ℚ (fun l : Empty => l.elim)
        (strutPairing oppositeColours (TangleSpace.of ℚ (colourKinds 6) sixColourTripods)) = -6 := by
  have hsite : ∀ l : Fin 6, sixColourTripods.site l = l := fun l =>
    sixColourTripods.site_eq_of_mem (List.mem_singleton.2 rfl)
  have key : strutPairing oppositeColours (TangleSpace.of ℚ (colourKinds 6) sixColourTripods) =
      ((-2 : ℚ)⁻¹ ^ 3 / (Nat.factorial 3)) • ∑ e : Fin 3 × Bool ≃ Fin 6,
        (∏ j, oppositeColours (sixColourTripods.site (e (j, false)))
          (sixColourTripods.site (e (j, true)))) •
          joinEnds 3 (Space.relabelLegs ℚ e.symm (separateVertices.cls ℚ)) := by
    rw [strutPairing_of]
    unfold glueThroughStruts
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    rfl
  rw [key]
  refine ⟨Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_), ?_⟩
  · rw [joinEnds_cls]
    refine Submodule.smul_mem _ _ ?_
    have hG := fun D : Diagram (Fin 2) Empty => Space.cls_mem_trivalentPart ℚ D
    simp only [Fintype.card_fin] at hG
    exact hG _
  have hterm : ∀ e : Fin 3 × Bool ≃ Fin 6,
      (∏ j, oppositeColours (sixColourTripods.site (e (j, false)))
        (sixColourTripods.site (e (j, true)))) *
          Space.epsilonWeight ℚ (fun l : Empty => l.elim)
            (joinEnds 3 (Space.relabelLegs ℚ e.symm (separateVertices.cls ℚ))) =
        (oppositeTerm e : ℚ) := by
    intro e
    rw [joinEnds_cls, map_smul, Space.epsilonWeight_cls, smul_eq_mul]
    have hp : (∏ j, oppositeColours (sixColourTripods.site (e (j, false)))
        (sixColourTripods.site (e (j, true)))) =
          if ∀ j, e (j, true) = e (j, false) + 3 then 1 else 0 := by
      by_cases hc : ∀ j, e (j, true) = e (j, false) + 3
      · rw [if_pos hc]
        refine Finset.prod_eq_one fun j _ => ?_
        show oppositeColours (sixColourTripods.site (e (j, false))) _ = 1
        rw [hsite, hsite]
        exact if_pos (hc j)
      · rw [if_neg hc]
        obtain ⟨j, hj⟩ := not_forall.1 hc
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [hsite, hsite]
        exact if_neg hj
    rw [hp, oppositeTerm]
    generalize (separateVertices.relabelLegs e.symm).glueLoops flipEnds = n
    by_cases hn : n = 0 <;> by_cases hc : ∀ j, e (j, true) = e (j, false) + 3 <;>
      simp [hn, hc]
  have hsum : ∑ e : Fin 3 × Bool ≃ Fin 6, oppositeTerm e = 288 := by decide +kernel
  rw [map_smul, map_sum, smul_eq_mul]
  simp only [map_smul, smul_eq_mul, hterm]
  rw [← Int.cast_sum, hsum]
  norm_num [Nat.factorial]

/-- A term of degree `4 n` still contributes in degree `n`: two tripods paired colour by colour
give in degree one a trivalent graph of weight `-6` for the alternating tensor. -/
theorem gaussianIntegral_sixColourTerm :
    Space.epsilonWeight ℚ (fun l : Empty => l.elim)
      (component _ 1 (gaussianIntegral oppositeColours
        (quadraticExp oppositeColours * (1 + ofHomogeneous _ 4 sixColourTerm)))) = -6 := by
  rw [component_gaussianIntegral, gaussianPerturbation_quadraticExp_mul, oppositeColours_inv]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, component_one,
    component_ofHomogeneous, zero_add]
  norm_num
  rw [strutPairing_one, Space.vertexProj_of_mem_ne ℚ (by omega) (Space.one_mem_trivalentPart ℚ),
    map_zero, zero_add]
  show Space.epsilonWeight ℚ _ (Space.vertexProj ℚ Empty 2
    (strutPairing oppositeColours (TangleSpace.of ℚ (colourKinds 6) sixColourTripods))) = _
  rw [Space.vertexProj_of_mem ℚ 2 strutPairing_sixColourTripods.1]
  exact strutPairing_sixColourTripods.2

/-! ### The inverse quadratic -/

/-- Wick's rule: the pairing is the sum over all ways of joining the legs in pairs, each pair
weighted by minus the symmetrised entry at its two colours, of the glued graphs. -/
theorem strutPairing_of_eq_sum_gluings (A : Matrix (Colour p) (Colour p) ℚ)
    (D : TangleDiagram (Colour p)) :
    strutPairing A (TangleSpace.of ℚ (colourKinds p) D) =
      ∑ m : GaussianParts.LegPairs D.L,
        GaussianParts.pairWeight (GaussianParts.symEntry (-A) D.site) m.1 •
          GaussianParts.closeUp m (D.graph.cls ℚ) := by
  rw [strutPairing_of, GaussianParts.glueThroughStruts_eq_sum]

/-- Only the quadratic matters: a matrix and its transpose give the same pairing. -/
theorem strutPairing_transpose (A : Matrix (Colour p) (Colour p) ℚ) :
    strutPairing A.transpose = strutPairing A := by
  refine LinearMap.ext fun z => ?_
  induction z using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    rw [strutPairing_of_eq_sum_gluings, strutPairing_of_eq_sum_gluings]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 2
    funext z
    induction z using Sym2.ind with
    | _ a b =>
      simp only [GaussianParts.symEntry, Sym2.lift_mk, Matrix.neg_apply, Matrix.transpose_apply]
      rw [add_comm]

theorem wheelGraph_two_allLinked : GaussianParts.AllLinked (wheelGraph 2) :=
  fun v => ⟨v, Relation.ReflTransGen.single ⟨Sum.inl (v, 0), rfl, by revert v; decide⟩⟩

/-- The wheel with two spokes of the colours `x` and `y`. -/
def spokes (x y : Colour p) : TangleDiagram (Colour p) where
  V := Fin 2
  L := Fin 2
  graph := wheelGraph 2
  legs s := (Finset.univ.filter fun l => ![x, y] l = s).toList
  legs_nodup _ := Finset.nodup_toList _
  legs_disjoint s t hst l hs ht := by
    simp only [Finset.mem_toList, Finset.mem_filter] at hs ht
    exact hst (hs.2.symm.trans ht.2)
  legs_cover l := ⟨![x, y] l, by simp⟩
  linked_leg := wheelGraph_two_allLinked

/-- Two spokes of the colours `x` and `y` read off minus the symmetrised entry at `(x, y)`. -/
theorem strutPairing_spokes (A : Matrix (Colour p) (Colour p) ℚ) (x y : Colour p) :
    strutPairing A (TangleSpace.of ℚ (colourKinds p) (spokes x y)) =
      (-((A x y + A y x) / 2)) • Diagram.theta.cls ℚ := by
  have hterm : ∀ e : Fin 1 × Bool ≃ Fin 2,
      joinEnds 1 (Space.relabelLegs ℚ e.symm ((wheelGraph 2).cls ℚ)) = Diagram.theta.cls ℚ := by
    intro e
    have hl : ∀ e : Fin 1 × Bool ≃ Fin 2,
        ((wheelGraph 2).relabelLegs e.symm).glueLoops flipEnds = 0 := by decide +kernel
    have hg : ∀ e : Fin 1 × Bool ≃ Fin 2,
        (((wheelGraph 2).relabelLegs e.symm).glue flipEnds
          (Diagram.glueValid_of_involutive _ flipEnds_flipEnds)).relabelLegs
            (Equiv.equivOfIsEmpty {l : Fin 1 × Bool // flipEnds l = l} Empty) = Diagram.theta := by
      intro e
      apply Diagram.ext
      revert e
      decide +kernel
    rw [joinEnds_cls, hl, hg, pow_zero, one_smul]
  have hclass : TangleSpace.of ℚ (colourKinds p) (spokes x y) =
      GaussianParts.openClass ℚ ![x, y] ((wheelGraph 2).cls ℚ) := by
    rw [GaussianParts.openClass_cls,
      GaussianParts.openValue_of_linked _ wheelGraph_two_allLinked]
    rfl
  have key : glueThroughStruts A ![x, y] =
      ((-2 : ℚ)⁻¹ ^ 1 / (Nat.factorial 1)) • ∑ e : Fin 1 × Bool ≃ Fin 2,
        (∏ j : Fin 1, A (![x, y] (e (j, false))) (![x, y] (e (j, true)))) •
          (joinEnds 1).comp (Space.relabelLegs ℚ e.symm) := rfl
  rw [hclass, GaussianParts.strutPairing_openClass_cls, if_pos wheelGraph_two_allLinked, key,
    LinearMap.smul_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, hterm]
  let t : Fin 1 × Bool ≃ Fin 2 := (Equiv.uniqueProd Bool (Fin 1)).trans finTwoEquiv.symm
  have huniv : (Finset.univ : Finset (Fin 1 × Bool ≃ Fin 2)) =
      {t, t.trans (Equiv.swap 0 1)} := by decide +kernel
  have hne : t ≠ t.trans (Equiv.swap 0 1) := by decide +kernel
  rw [huniv, Finset.sum_pair hne]
  simp only [← add_smul, smul_smul]
  congr 1
  simp [t, finTwoEquiv]
  ring

/-- The source's example of two variables: the covariance matrix `[[2, 1], [1, 3]]` has the
inverse `(1 / 5) [[3, -1], [-1, 2]]`, read off by two spokes. -/
theorem strutPairing_inverse_spokes :
    strutPairing (!![(2 : ℚ), 1; 1, 3])⁻¹ (TangleSpace.of ℚ (colourKinds 2) (spokes 0 1)) =
        (5 : ℚ)⁻¹ • Diagram.theta.cls ℚ ∧
      strutPairing (!![(2 : ℚ), 1; 1, 3])⁻¹ (TangleSpace.of ℚ (colourKinds 2) (spokes 0 0)) =
        (-(3 / 5) : ℚ) • Diagram.theta.cls ℚ := by
  have hinv : (!![(2 : ℚ), 1; 1, 3])⁻¹ = !![(3 / 5 : ℚ), -(1 / 5); -(1 / 5), 2 / 5] := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv, strutPairing_spokes, strutPairing_spokes]
  constructor <;> congr 1 <;> norm_num

/-- The pairing of the inverse quadratic determines it: a symmetric matrix with the same pairing
as the inverse of an invertible covariance matrix is inverse to that matrix. -/
theorem mul_eq_one_of_strutPairing_eq {A Λ : Matrix (Colour p) (Colour p) ℚ} (hA : A.IsSymm)
    (hΛ : Λ.IsSymm) (hu : IsUnit Λ.det) (h : strutPairing A = strutPairing Λ⁻¹) :
    A * Λ = 1 := by
  have hi : Λ⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hΛ.eq]
  have heq : A = Λ⁻¹ := by
    ext x y
    have hxy := LinearMap.congr_fun h (TangleSpace.of ℚ (colourKinds p) (spokes x y))
    rw [strutPairing_spokes, strutPairing_spokes, hA.apply x y, hi.apply x y] at hxy
    have := smul_left_injective ℚ (cls_theta_ne_zero ℚ) hxy
    linarith
  rw [heq, Matrix.nonsing_inv_mul Λ hu]

/-- The source's integral back: the integral of a homogeneous term times the Gaussian factor is
the pairing of the inverse quadratic with that term, in each degree that it reaches. -/
theorem component_gaussianIntegral_homogeneous (Λ : Matrix (Colour p) (Colour p) ℚ) {d n : ℕ}
    (hd : d ≤ 4 * n) (z : TangleSpace.degreePart ℚ (colourKinds p) d) :
    component (Space.degreePart ℚ) n (gaussianIntegral Λ (quadraticExp Λ * ofHomogeneous _ d z)) =
      Space.vertexProj ℚ Empty (2 * n) (strutPairing Λ⁻¹ z) := by
  rw [component_gaussianIntegral, gaussianPerturbation_quadraticExp_mul]
  congr 1
  rw [Finset.sum_eq_single d]
  · rw [component_ofHomogeneous_self]
  · intro m _ hm
    rw [component_ofHomogeneous, if_neg hm, map_zero]
  · intro hm
    exact absurd (Finset.mem_range.mpr (by omega)) hm

/-- With all colours as the variables the general gluing of the legs along a set of variables is
this pairing. -/
theorem strutPairing_inv_eq_wick {Λ : Matrix (Colour p) (Colour p) ℚ} (hΛ : Λ.IsSymm)
    (z : TangleSpace ℚ (colourKinds p)) :
    FiniteTypeFoundations.DiagramSpace.wick 0 (FiniteTypeFoundations.gaussianWeight Λ)
        (FiniteTypeFoundations.DiagramSpace.recolour ℚ (Sum.inr : Colour p → Empty ⊕ Colour p)
          (FiniteTypeFoundations.ofOpenHom p z)) =
      FiniteTypeFoundations.DiagramSpace.ofSpace ℚ (Empty.elim : Empty → Empty)
        (strutPairing Λ⁻¹ z) :=
  FiniteTypeFoundations.wick_recolour_ofOpenHom hΛ z

/-- To be Gaussian along a set of variables that is all the colours is to be Gaussian. -/
theorem isGaussianAlong_allColours_iff {Λ : Matrix (Colour p) (Colour p) ℚ}
    {G : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p))} :
    FiniteTypeFoundations.IsGaussianAlong Λ
        (FiniteTypeFoundations.JacobiSeries.recolour ℚ
          (Sum.inr : Colour p → Empty ⊕ Colour p) (FiniteTypeFoundations.ofOpenSeriesHom p G)) ↔
      IsGaussian Λ G :=
  ⟨FiniteTypeFoundations.isGaussian_of_isGaussianAlong,
    FiniteTypeFoundations.isGaussianAlong_of_isGaussian⟩

/-- Integration along a set of variables that is all the colours is this integral. -/
theorem gaussianIntegralAlong_allColours {Λ : Matrix (Colour p) (Colour p) ℚ}
    {G : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds p))} (h : IsGaussian Λ G) :
    FiniteTypeFoundations.gaussianIntegralAlong Λ
        (FiniteTypeFoundations.JacobiSeries.recolour ℚ
          (Sum.inr : Colour p → Empty ⊕ Colour p) (FiniteTypeFoundations.ofOpenSeriesHom p G)) =
      FiniteTypeFoundations.JacobiSeries.ofClosed Empty (gaussianIntegral Λ G) :=
  FiniteTypeFoundations.gaussianIntegralAlong_ofOpen h

end GaussianIntegralSanity

end Jacobi

end
