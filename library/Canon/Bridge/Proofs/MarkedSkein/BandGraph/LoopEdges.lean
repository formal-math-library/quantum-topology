/-
Loops that can be moved off edges of a triangulation can be moved off them simultaneously.
-/
import Canon.Bridge.Proofs.MarkedSkein.Irreducible
import Canon.Bridge.Proofs.MarkedSkein.Isotopy
import Canon.Bridge.Proofs.MarkedSkein.LoopIsotopy
import Canon.Bridge.Proofs.MarkedSkein.MullerClassical
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.ColourClass
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Surjectivity.Realisation
import Canon.Other.Proofs.Lemmas.Skein.LaminationNumbering
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.EdgeVectors
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Naturality

/-!
# Loops off edges of a triangulation

Let the marked points be on the boundary. The colouring of a loop gives its numbers of crossings
with the edges of a triangulation. A loop without common point with a curve parallel to an edge
commutes with it in the Muller algebra, and the two leads then show that the loop crosses this
edge zero times. So disjoint loops, each of which can be moved off certain edges, miss all these
edges in a normal position.

## Main results

* `Canon.MarkedSurface.exists_disjointUnion`: a diagram of disjoint curves.
* `Canon.MarkedSurface.ShiftBoxes.HasNormalColour.edgeSum_eq_zero`: no crossing with an edge.
* `Canon.MarkedSurface.exists_ambientIsotopic_disjoint_edges`: simultaneous position off edges.
-/

noncomputable section

open Set MulOpposite
open scoped LaurentPolynomial Manifold ContDiff

namespace Canon

namespace TriangleGluing

variable {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F] (G : TriangleGluing E F)

open scoped Classical Matrix in
/-- The pairing of balanced exponents that vanish on the boundary with a shifted edge is twice
their value at that edge. -/
theorem dotProduct_skewAdjacency_edgeVector
    (hc : ∀ c, ¬ Relation.TransGen G.NextCorner c c) {x : E → ℤ}
    (hx : ∀ i, G.IsBoundaryEdge i → x i = 0) (e : E) :
    x ⬝ᵥ G.skewAdjacency *ᵥ G.edgeVector e = 2 * x e := by
  have key : ∀ i, x i * (G.skewAdjacency *ᵥ G.edgeVector e) i =
      x i * (2 * if e = i then 1 else 0) := fun i => by
    by_cases hi : G.IsBoundaryEdge i
    · rw [hx i hi, zero_mul, zero_mul]
    · have h := G.two_mul_edgeCoordinate (G.isBalanced_edgeVector hc e) i
      rw [G.edgeCoordinate_edgeVector hc, if_neg hi, add_zero] at h
      rw [← h]
      split_ifs <;> rfl
  simp only [dotProduct, key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, mul_comm (x e)]

end TriangleGluing

namespace MarkedSurface

open Skein TriangleGluing BasedQuantumTorus

variable {S : MarkedSurface}

/-- Powers of `q^(1/2)` with different exponents differ. -/
theorem halfVariable_zpow_injective :
    Function.Injective fun z : ℤ => (halfVariable ^ z : ℤ[T;T⁻¹]ˣ) := by
  have key : ∀ z : ℤ, ((halfVariable ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T z :=
    fun z => by
    induction z using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, LaurentPolynomial.T_zero]
    | succ i ih => rw [zpow_add_one, Units.val_mul, ih, LaurentPolynomial.T_add]; rfl
    | pred i ih => rw [zpow_sub_one, Units.val_mul, ih, LaurentPolynomial.T_sub]; rfl
  intro a b h
  have h' := congrArg Units.val h
  rw [key, key] at h'
  by_contra hne
  have := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff a) h'
  simp [Ne.symm hne] at this

/-- Curves without common point off the marked points, at most one of them an arc, form a diagram
without crossing. -/
theorem exists_disjointUnion {n : ℕ} (D : Fin n → CurveDiagram S) (hn : ∀ i, (D i).numCurves = 1)
    (hD : ∀ i, (D i).IsCrossingless)
    (hdisj : Pairwise fun i j => (D i).image ∩ (D j).image ⊆ (S.marked : Set S.carrier))
    (harc : ∀ i j k l, (D i).isArc k = true → (D j).isArc l = true → i = j) :
    ∃ G : CurveDiagram S, ∃ e : Fin n ≃ Fin G.numCurves, G.IsCrossingless ∧
      ∀ i, G.single (e i) = (D i).single ⟨0, by rw [hn i]; exact one_pos⟩ := by
  let a : ∀ i, Fin (D i).numCurves := fun i => ⟨0, by rw [hn i]; exact one_pos⟩
  have hmeet : ∀ i j, ∀ s ∈ innerDomain ((D i).isArc (a i)),
      ∀ t ∈ innerDomain ((D j).isArc (a j)),
      (D i).curve (a i) s = (D j).curve (a j) t → i = j ∧ ∃ k : ℤ, t = s + k := by
    intro i j s hs t ht h
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, (hD i _ _ s hs t ht h).2⟩
    · exact absurd (hdisj hij
        ⟨mem_iUnion.2 ⟨a i, s, innerDomain_subset _ hs, rfl⟩,
          mem_iUnion.2 ⟨a j, t, innerDomain_subset _ ht, h.symm⟩⟩)
        ((D i).isTransverse.2.2.2.2.1 (a i) s hs).2
  refine ⟨⟨n, fun i => (D i).isArc (a i), fun i => (D i).curve (a i), ?_⟩, Equiv.refl _, hmeet,
    fun i => CurveDiagram.single_congr rfl rfl⟩
  refine ⟨fun i => (D i).isTransverse.1 _, fun i => (D i).isTransverse.2.1 _,
    fun i => (D i).isTransverse.2.2.1 _, fun i => (D i).isTransverse.2.2.2.1 _,
    fun i => (D i).isTransverse.2.2.2.2.1 _,
    fun i j s hs t ht h hne => absurd (hmeet i j s hs t ht h) hne,
    fun i j k r hr s hs t ht hrs hst => Or.inl (hmeet i j r hr s hs hrs),
    fun i j hi hj a' b' h hne => ?_⟩
  obtain rfl := harc i j _ _ hi hj
  exact (D i).isTransverse.2.2.2.2.2.2.2 _ _ hi hj a' b' h fun e => hne ⟨rfl, e.2⟩

namespace ShiftBoxes.HasNormalColour

variable {B : ShiftBoxes S} {T : IdealTriangulation S} {D D' : CurveDiagram S}
  {c c' : Fin T.numFaces × Fin 3 → ℕ}

/-- Diagrams of one classical class have one colouring. -/
theorem eq_of_classical_mk_eq (hS : S.BoundaryMarked) (hS₁ : ¬ S.HasOncePuncturedSphereComponent)
    (h : B.HasNormalColour T D c) (h' : B.HasNormalColour T D' c')
    (he : ClassicalSkeinAlgebra.mk D = ClassicalSkeinAlgebra.mk D') : c = c' := by
  obtain ⟨μ, -, -, hlead, -⟩ := exists_colourTrace B T (1 : ℤˣ)
  obtain ⟨ψ, hψ⟩ := exists_ringEquiv_classical hS hS₁
  have hD := h.1
  have hD' := h'.1
  have e : MullerAlgebra.mk ℤ 1 hD.flatLink = MullerAlgebra.mk ℤ 1 hD'.flatLink :=
    ψ.injective (by rw [hψ, hψ]; exact he)
  have hl := hlead D hD c h
  rw [e] at hl
  have := hl.eq (hlead D' hD' c' h')
  funext a
  have h₁ := corner_edgeSum h.isCornerData a
  rw [this, corner_edgeSum h'.isCornerData a] at h₁
  exact_mod_cast h₁.symm

/-- A diagram of loops crosses no boundary edge. -/
theorem edgeSum_eq_zero_of_isBoundary (hS : S.BoundaryMarked) (h : B.HasNormalColour T D c)
    (hloop : ∀ i, D.isArc i = false) {e : Fin T.numEdges} (he : (T.edge e).IsBoundary) :
    T.gluing.edgeSum (fun a => (c a : ℤ)) e = 0 := by
  obtain ⟨Φ, ⟨hΦ, h0, hland⟩, hN⟩ := B.exists_isNormalShadow_slideMotion
    T.isIdealTriangle_faceGluing T.isCompatible_faceGluing (h.isIrreducible hS)
  obtain ⟨G, hG, hiso, himg, -⟩ := B.exists_diagram_of_slide_motion Φ hΦ h.1 h0 hland
  obtain ⟨c₁, hc₁, hp⟩ := exists_hasNormalColour_edgePoints hG (himg ▸ hN)
  obtain ⟨l, rfl⟩ := T.gluing.exists_side_eq e
  have hzero : ShiftBoxes.edgePoints T (B.slidImage G) (T.gluing.side l.1 l.2) = 0 := by
    rw [ShiftBoxes.edgePoints, himg]
    convert Set.ncard_empty S.carrier
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨_, ⟨y, hy, rfl⟩, rfl⟩, hye⟩
    obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hy
    have hint : t ∈ innerDomain (D.isArc i) := by rw [hloop i]; trivial
    have h1 : (𝓡∂ 2).IsBoundaryPoint (Φ 1 (B.slidePunctured D i t)) :=
      (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (he hye)
    have h2 := (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
      ((Skein.isBoundaryPoint_diffeomorph (Φ 1) _).1 h1)
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (B.slideCurve_interior D hint) h2
  have := hp l
  rw [hzero] at this
  rw [edgeSum_side h.isCornerData l, h.eq_of_isIsotopic hc₁ hiso]
  simpa [TriangleGluing.sideTotal] using this.symm

/-- **A loop beside a curve parallel to an edge crosses this edge zero times.** -/
theorem edgeSum_eq_zero (hS : S.BoundaryMarked) (hD : B.HasNormalColour T D c)
    (hn : D.numCurves = 1) (hloop : ∀ i, D.isArc i = false) {A : CurveDiagram S}
    (hA : A.IsCrossingless) {e : Fin T.numEdges} (hAe : T.IsEdgeLink e hA.flatLink)
    (hdisj : D.image ∩ A.image ⊆ (S.marked : Set S.carrier)) :
    T.gluing.edgeSum (fun a => (c a : ℤ)) e = 0 := by
  classical
  have hAn : A.numCurves = 1 := hAe.1.1
  have hAarc : ∀ j, A.isArc j = true := fun j => (hAe.1.2.2 j).1
  let F : Fin 2 → CurveDiagram S := ![D, A]
  obtain ⟨G, q, hG, hq⟩ := exists_disjointUnion F
    (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> [exact hD.1; exact hA])
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | exact hdisj | exact inter_comm A.image D.image ▸ hdisj)
    (fun i j k l hi hj => by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd ((hloop k).symm.trans hi) Bool.false_ne_true |
          exact absurd ((hloop l).symm.trans hj) Bool.false_ne_true)
  have hD0 : D.single ⟨0, by omega⟩ = G.single (q 0) := (hq 0).symm
  have hA0 : A.single ⟨0, by omega⟩ = G.single (q 1) := (hq 1).symm
  have hq2 : ∀ i, i = q 0 ∨ i = q 1 := fun i => by
    obtain ⟨j, rfl⟩ := q.surjective i
    fin_cases j <;> simp
  have hkind : G.isArc (q 0) = false ∧ G.isArc (q 1) = true := by
    have h0 := congrArg (fun X : CurveDiagram S => ∀ j, X.isArc j = false) hD0
    have h1 := congrArg (fun X : CurveDiagram S => ∀ j, X.isArc j = true) hA0
    exact ⟨(h0.mp fun _ => hloop _) (0 : Fin 1), (h1.mp fun _ => hAarc _) (0 : Fin 1)⟩
  -- the pair is a lamination
  have hirr : G.IsIrreducible := by
    refine ⟨hG, fun i => ?_⟩
    rcases hq2 i with rfl | rfl
    · have := (hD.isIrreducible hS).2 ⟨0, by omega⟩
      have hc : D.component ⟨0, by omega⟩ = G.component (q 0) := by
        rw [← CurveDiagram.single_image, hD0, CurveDiagram.single_image]
      rwa [hc, hloop, ← hkind.1] at this
    · have := hAe.1.2.1.2 ⟨0, show 0 < A.numCurves by omega⟩
      have hc : A.component ⟨0, by omega⟩ = G.component (q 1) := by
        rw [← CurveDiagram.single_image, hA0, CurveDiagram.single_image]
      simp only [CurveDiagram.IsCrossingless.flatLink, Link.ofHeights] at this
      rwa [hc, hAarc, ← hkind.2] at this
  let L : IntegerLamination S :=
    { toCurveDiagram := G
      isIrreducible := hirr
      weight := fun _ => 1
      weight_pos := fun _ => one_pos
      not_isotopic := fun i j hij hiso => by
        have hm : ∀ {X Y : CurveDiagram S}, X.IsIsotopic Y →
            (X.image ∩ S.marked = ∅ ↔ Y.image ∩ S.marked = ∅) := fun h => by
          rw [_root_.MarkedSurface.AmbientIsotopic.inter_marked_eq h.ambientIsotopic]
        have h0 : (G.single (q 0)).image ∩ S.marked = ∅ := by
          rw [CurveDiagram.single_image]
          exact (CurveDiagram.component_inter_marked_eq_empty_iff _).2 hkind.1
        have h1 : (G.single (q 1)).image ∩ S.marked ≠ ∅ := fun h => by
          rw [CurveDiagram.single_image, CurveDiagram.component_inter_marked_eq_empty_iff] at h
          exact Bool.false_ne_true (h.symm.trans hkind.2)
        rcases hq2 i with rfl | rfl <;> rcases hq2 j with rfl | rfl
        exacts [hij rfl, h1 ((hm hiso).1 h0), h1 ((hm hiso).2 h0), hij rfl] }
  have htwist : L.pairTwist (q 0) (q 1) = 0 := by
    refine if_neg fun h => ?_
    exact Bool.false_ne_true (hkind.1.symm.trans h.1)
  have hcomm := L.mk_mul_mk_comm (R := ℤ[T;T⁻¹]) (v := halfVariable) hS
    (q.injective.ne (show (0 : Fin 2) ≠ 1 by decide))
  rw [htwist, mul_zero, zpow_zero, Units.val_one, one_smul] at hcomm
  obtain ⟨μ, -, -, hlead, -, -, hedge, -⟩ := exists_colourTrace B T halfVariable
  obtain ⟨z, hz⟩ := hedge e
  have hclass : ∀ (k : Fin G.numCurves) (X : CurveDiagram S) (hX : X.IsCrossingless),
      X.image = G.component k → MullerAlgebra.mk ℤ[T;T⁻¹] halfVariable (L.componentLink k) =
        MullerAlgebra.mk ℤ[T;T⁻¹] halfVariable hX.flatLink := fun k X hX hi => by
    refine (MullerAlgebra.mk_eq_of_isHomotopic (L := L.componentLink k)
      (L' := (hG.single k).flatLink) (.of_eq rfl ?_)).trans
      (MullerAlgebra.mk_eq_of_isHomotopic ((hG.single k).flatLink_isHomotopic_of_image_eq hX
        ((CurveDiagram.single_image k).trans hi.symm)))
    exact (funext fun _ => funext₂ fun _ _ =>
      eq_false (Link.not_isOver_of_const (r := 0) fun _ _ => rfl)).trans
      (hG.single k).flatLink_isOver.symm
  have hone : ∀ (X : CurveDiagram S) (hX : X.numCurves = 1),
      X.image = (X.single ⟨0, by omega⟩).image := fun X hX => by
    rw [CurveDiagram.single_image]
    exact Subset.antisymm (iUnion_subset fun j => by
      rw [show j = ⟨0, by omega⟩ from Fin.ext (show (j : ℕ) = 0 by have := j.2; omega)])
      (subset_iUnion X.component _)
  rw [hclass (q 0) D hD.1 (by rw [hone D hn, hD0, CurveDiagram.single_image]),
    hclass (q 1) A hA (by rw [hone A hAn, hA0, CurveDiagram.single_image])] at hcomm
  have h := congrArg (fun w => unop (μ w)) hcomm
  simp only [map_mul, unop_mul, hz _ hAe, unop_op, smul_mul_assoc, mul_smul_comm] at h
  set x := unop (μ (MullerAlgebra.mk ℤ[T;T⁻¹] halfVariable hD.1.flatLink)) with hx
  set b := T.gluing.edgeVector e
  set a := T.gluing.edgeSum fun l => (c l : ℤ)
  have h' := congrArg (fun w => (basis halfVariable⁻¹ T.gluing.skewAdjacency).repr w (a + b)) h
  -- coefficients of products with a monomial
  have hprod : ∀ y : T.gluing.ChekhovFockAlgebra halfVariable⁻¹,
      (basis halfVariable⁻¹ T.gluing.skewAdjacency).repr
          (monomial halfVariable⁻¹ T.gluing.skewAdjacency b * y) (a + b) =
        (basis halfVariable⁻¹ T.gluing.skewAdjacency).repr y a *
          ((halfVariable⁻¹ ^ (b ⬝ᵥ T.gluing.skewAdjacency.mulVec a) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ∧
      (basis halfVariable⁻¹ T.gluing.skewAdjacency).repr
          (y * monomial halfVariable⁻¹ T.gluing.skewAdjacency b) (a + b) =
        (basis halfVariable⁻¹ T.gluing.skewAdjacency).repr y a *
          ((halfVariable⁻¹ ^ (a ⬝ᵥ T.gluing.skewAdjacency.mulVec b) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) :=
    fun y => by
    set bs := basis halfVariable⁻¹ T.gluing.skewAdjacency
    constructor <;>
    · conv_lhs => rw [← bs.linearCombination_repr y]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum,
        mul_smul_comm, smul_mul_assoc, bs, basis_apply, monomial_mul_monomial, smul_smul, map_sum,
        map_smul, basis_repr_monomial, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · simp [add_comm b a]
      · intro p _ hp
        rw [Finsupp.single_eq_of_ne]
        · simp
        · first
            | exact fun h => hp (add_right_cancel h).symm
            | exact fun h => hp (add_right_cancel (h.trans (add_comm b p))).symm
      · intro ha
        simp [Finsupp.notMem_support_iff.1 ha]
  simp only [map_smul, Finsupp.smul_apply, (hprod x).1, (hprod x).2, smul_eq_mul] at h'
  have hunit : IsUnit ((basis halfVariable⁻¹ T.gluing.skewAdjacency).repr x a) :=
    (hlead D hD.1 c hD).1
  have hexp := (Units.ext (hunit.mul_left_cancel
    ((Units.isUnit (halfVariable ^ z)).mul_left_cancel h')) :
      halfVariable⁻¹ ^ (b ⬝ᵥ T.gluing.skewAdjacency.mulVec a) =
        halfVariable⁻¹ ^ (a ⬝ᵥ T.gluing.skewAdjacency.mulVec b))
  simp only [inv_zpow'] at hexp
  have hexp' := neg_inj.1 (halfVariable_zpow_injective hexp)
  have hskew : b ⬝ᵥ T.gluing.skewAdjacency.mulVec a = -(a ⬝ᵥ T.gluing.skewAdjacency.mulVec b) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, T.gluing.skewAdjacency_transpose,
      Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  have hpair := T.gluing.dotProduct_skewAdjacency_edgeVector (T.not_transGen_nextCorner hS)
    (x := a) (fun i hi => hD.edgeSum_eq_zero_of_isBoundary hS hloop
      ((T.gluing_isBoundaryEdge_iff i).1 hi)) e
  change a e = 0
  rw [hskew] at hexp'
  linarith

end ShiftBoxes.HasNormalColour

/-- There are boxes at the marked points, all on the boundary, which miss a closed set of points
that are not marked. -/
theorem exists_shiftBoxes_disjoint (hS : S.BoundaryMarked) {K : Set S.carrier} (hK : IsClosed K)
    (hKm : Disjoint K S.marked) : ∃ B : ShiftBoxes S, ∀ p, Disjoint (B.box p).nbhd K := by
  obtain ⟨U, hU, hd⟩ := S.marked.finite_toSet.t2_separation
  choose box hbox using fun p : S.marked => exists_boundaryBox (hS p.2)
    ((hU p.1).2.inter hK.isOpen_compl) ⟨(hU p.1).1, fun h => disjoint_left.1 hKm h p.2⟩
  have hdisj : Pairwise fun p q => Disjoint (box p).nbhd (box q).nbhd := fun p q hne =>
    (hd p.2 q.2 fun e => hne (Subtype.ext e)).mono (fun x hx => (hbox p hx).1)
      fun x hx => (hbox q hx).1
  refine ⟨⟨box, hdisj, fun p q hq hqp => ?_⟩, fun p =>
    disjoint_left.2 fun x hx => (hbox p hx).2⟩
  by_contra hne
  exact Set.disjoint_left.1 (hdisj (i := ⟨q, hq⟩) (j := p) fun e => hne (congrArg Subtype.val e))
    (box ⟨q, hq⟩).mem_nbhd hqp

/-- **Disjoint loops leave the edges that each of them can leave.** Let each of finitely many
disjoint loops have, for each edge of a set `J`, a loop of the same class which has no common
point with a curve parallel to that edge. Then one isotopy moves all loops off all edges in
`J`. -/
theorem exists_ambientIsotopic_disjoint_edges (hS : S.BoundaryMarked)
    (hS₁ : ¬ S.HasOncePuncturedSphereComponent) (T : IdealTriangulation S) {n : ℕ}
    (D : Fin n → CurveDiagram S) (hn : ∀ i, (D i).numCurves = 1)
    (hirr : ∀ i, (D i).IsIrreducible) (hloop : ∀ i j, (D i).isArc j = false)
    (hdisj : Pairwise fun i j => Disjoint (D i).image (D j).image) (J : Set (Fin T.numEdges))
    (hJ : ∀ i, ∀ e ∈ J, ∃ D' : CurveDiagram S, D'.numCurves = 1 ∧ D'.IsIrreducible ∧
      (∀ j, D'.isArc j = false) ∧
      ClassicalSkeinAlgebra.mk D' = ClassicalSkeinAlgebra.mk (D i) ∧
      ∃ (A : CurveDiagram S) (hA : A.IsCrossingless), T.IsEdgeLink e hA.flatLink ∧
        D'.image ∩ A.image ⊆ (S.marked : Set S.carrier)) :
    ∃ Y : Set S.carrier,
      _root_.MarkedSurface.AmbientIsotopic (S.marked : Set S.carrier) (⋃ i, (D i).image) Y ∧
      ∀ e ∈ J, Disjoint Y (T.edge e).inner := by
  obtain ⟨G, q, hG, hq⟩ := exists_disjointUnion D hn (fun i => (hirr i).1)
    (fun i j hij => by
      show (D i).image ∩ (D j).image ⊆ _
      rw [(hdisj hij).inter_eq]
      exact empty_subset _)
    fun i j k l hi _ => absurd ((hloop i k).symm.trans hi) Bool.false_ne_true
  have hcomp : ∀ i, G.component (q i) = (D i).image := fun i => by
    rw [← CurveDiagram.single_image, hq, CurveDiagram.single_image]
    exact Subset.antisymm (subset_iUnion (D i).component _) (iUnion_subset fun j => by
      rw [show j = ⟨0, by rw [hn i]; exact one_pos⟩ from
        Fin.ext (show (j : ℕ) = 0 by have := j.2; have := hn i; omega)])
  have himage : G.image = ⋃ i, (D i).image := by
    rw [CurveDiagram.image, ← q.surjective.iUnion_comp]
    exact iUnion_congr hcomp
  have harc : ∀ k, G.isArc k = false := fun k => by
    obtain ⟨i, rfl⟩ := q.surjective k
    have h := congrArg (fun X : CurveDiagram S => ∀ j, X.isArc j = false) (hq i)
    exact (h.mpr fun _ => hloop i _) (0 : Fin 1)
  have hGirr : G.IsIrreducible := by
    refine ⟨hG, fun k => ?_⟩
    obtain ⟨i, rfl⟩ := q.surjective k
    have := (hirr i).2 ⟨0, by rw [hn i]; exact one_pos⟩
    have hc : (D i).component ⟨0, by rw [hn i]; exact one_pos⟩ = G.component (q i) := by
      rw [← CurveDiagram.single_image, ← hq, CurveDiagram.single_image]
    rwa [hc, hloop, ← harc (q i)] at this
  -- a point of a loop is its slide when the boxes miss it
  have hslide : ∀ (B : ShiftBoxes S) {K : Set S.carrier}, (∀ p, Disjoint (B.box p).nbhd K) →
      ∀ x ∈ K, B.slide x = x := fun B K hB x hx =>
    B.slide_eq_self fun p hp _ => absurd hx (disjoint_left.1 (hB p) hp)
  have hGc : IsClosed G.image := G.isCompact_image'.isClosed
  have hGm : Disjoint G.image (S.marked : Set S.carrier) := by
    refine disjoint_iUnion_left.2 fun k => ?_
    rw [disjoint_iff_inter_eq_empty]
    exact (CurveDiagram.component_inter_marked_eq_empty_iff k).2 (harc k)
  obtain ⟨B, hB⟩ := exists_shiftBoxes_disjoint hS hGc hGm
  have hinner : ∀ k t, t ∈ innerDomain (G.isArc k) := fun k t => by rw [harc k]; trivial
  have hslid : ∀ (B : ShiftBoxes S), (∀ p, Disjoint (B.box p).nbhd G.image) →
      ((↑) : S.punctured → S.carrier) '' B.slidImage G = G.image := fun B hB => by
    simp only [ShiftBoxes.slidImage, image_iUnion, image_image, CurveDiagram.image,
      CurveDiagram.component]
    refine iUnion_congr fun k => image_congr fun t ht => ?_
    show B.slideCurve G k t = _
    rw [B.slideCurve_inner G (hinner k t)]
    exact hslide B hB _ (mem_iUnion.2 ⟨k, t, ht, rfl⟩)
  obtain ⟨Φ, ⟨hΦ, h0, hland⟩, hN⟩ := B.exists_isNormalShadow_slideMotion
    T.isIdealTriangle_faceGluing T.isCompatible_faceGluing hGirr
  obtain ⟨G₁, hG₁, hiso, himg, -⟩ := B.exists_diagram_of_slide_motion Φ hΦ hG h0 hland
  obtain ⟨c₁, hc₁, hp⟩ := ShiftBoxes.exists_hasNormalColour_edgePoints hG₁ (himg ▸ hN)
  obtain ⟨c, hc⟩ := ShiftBoxes.exists_hasNormalColour (B := B) (T := T) hGirr
  have hsingle : ∀ k, ∃ ck, B.HasNormalColour T (G.single k) ck := fun k =>
    ShiftBoxes.exists_hasNormalColour ⟨hG.single k, fun _ => hGirr.2 k⟩
  choose cs hcs using hsingle
  -- no loop crosses an edge of `J`
  have hzero : ∀ e ∈ J, T.gluing.edgeSum (fun a => (c a : ℤ)) e = 0 := by
    intro e he
    obtain ⟨l, rfl⟩ := T.gluing.exists_side_eq e
    have hk : ∀ k, (cs k l : ℤ) + cs k (prevSide l) = 0 := fun k => by
      obtain ⟨i, rfl⟩ := q.surjective k
      obtain ⟨D', hn', hirr', hloop', hmk, A, hA, hAe, hdA⟩ := hJ i _ he
      obtain ⟨c', hc'⟩ := ShiftBoxes.exists_hasNormalColour (B := B) (T := T) hirr'
      have h0 := hc'.edgeSum_eq_zero hS hn' hloop' hA hAe hdA
      have heq : c' = cs (q i) := hc'.eq_of_classical_mk_eq hS hS₁ (hcs _) (by
        rw [hmk, hq i]
        exact ClassicalSkeinAlgebra.mk_eq_of_image_eq (by
          rw [CurveDiagram.single_image, ← hcomp i, ← CurveDiagram.single_image, hq i,
            CurveDiagram.single_image]))
      rwa [edgeSum_side hc'.isCornerData l, heq] at h0
    rw [edgeSum_side hc.isCornerData l, hc.eq_sum hS hcs]
    simp only [Finset.sum_apply, Nat.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ => hk k
  have hX : ∀ e ∈ J, Disjoint (Subtype.val '' (Φ 1 '' B.slidImage G)) (T.edge e).inner := by
    intro e he
    rw [disjoint_iff_inter_eq_empty]
    obtain ⟨l, rfl⟩ := T.gluing.exists_side_eq e
    have h := hp l
    rw [show (TriangleGluing.sideTotal c₁ l : ℤ) = (c l : ℤ) + c (prevSide l) by
        rw [← hc.eq_of_isIsotopic hc₁ hiso]; simp [TriangleGluing.sideTotal],
      ← edgeSum_side hc.isCornerData l, hzero _ he, ShiftBoxes.edgePoints, himg] at h
    obtain ⟨K, hK⟩ := exists_shiftField B hG₁.flatLink
    obtain ⟨α, β, -, -, hn', himg'⟩ := hN _ (B.isPlus_shiftTangle hK.isShiftHeight.toIsLinkHeight)
      (B.isEmbeddedDiagram_shiftTangle (L := hG₁.flatLink) hG₁ hK.isShiftHeight.toIsLinkHeight)
      ((B.fst_image_shiftTangle hK.isShiftHeight.toIsLinkHeight).trans himg)
    have hfin := ((himg' ▸ hn'.isNormalSystem T.isIdealTriangle_faceGluing
      T.isCompatible_faceGluing : T.IsNormalSystem _)).finite_inter (T.gluing.side l.1 l.2)
    exact (Set.ncard_eq_zero hfin).1 (by exact_mod_cast h)
  -- boxes which miss the loops before and after the motion
  set X : Set S.carrier := Subtype.val '' (Φ 1 '' B.slidImage G) with hXdef
  have hXc : IsClosed X := by
    refine (IsCompact.image ?_ continuous_subtype_val).isClosed
    refine IsCompact.image ?_ (Φ 1).continuous
    rw [Subtype.isCompact_iff, hslid B hB]
    exact G.isCompact_image'
  have hXm : Disjoint X (S.marked : Set S.carrier) := by
    rintro A hA hA' x hx
    obtain ⟨y, -, rfl⟩ := hA hx
    exact y.2 (hA' hx)
  obtain ⟨B', hB'⟩ := exists_shiftBoxes_disjoint hS (hGc.union hXc) (hGm.union_left hXm)
  have hB'G : ∀ p, Disjoint (B'.box p).nbhd G.image := fun p =>
    (hB' p).mono_right subset_union_left
  obtain ⟨G₂, hG₂, hiso₂, himg₂, hn₂, -⟩ := B'.exists_diagram_of_slide_motion Φ hΦ hG h0
    fun i hi => absurd ((harc i).symm.trans hi) Bool.false_ne_true
  have himg₂' : Subtype.val '' B'.slidImage G₂ = X := by
    rw [himg₂, hXdef]
    congr 2
    exact Subtype.val_injective.image_injective ((hslid B' hB'G).trans (hslid B hB).symm)
  have hin₂ : ∀ k, G₂.isArc k = false := fun k => by
    refine (CurveDiagram.component_inter_marked_eq_empty_iff k).1 ?_
    refine eq_empty_of_subset_empty (subset_trans (inter_subset_inter_left _
      (subset_iUnion G₂.component k)) ?_)
    show G₂.image ∩ _ ⊆ _
    rw [← _root_.MarkedSurface.AmbientIsotopic.inter_marked_eq hiso₂.ambientIsotopic,
      hGm.inter_eq]
  have hfix₂ : G₂.image ⊆ X := by
    intro y hy
    obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hy
    have hyi : t ∈ innerDomain (G₂.isArc k) := by rw [hin₂ k]; trivial
    have hsl : B'.slide (G₂.curve k t) ∈ X := by
      rw [← himg₂', ← B'.slideCurve_inner G₂ hyi]
      exact ⟨B'.slidePunctured G₂ k t, mem_iUnion.2 ⟨k, t, ht, rfl⟩, rfl⟩
    have hb : G₂.curve k t ∉ S.boundary := ShiftBoxes.notMem_boundary_inner G₂ hyi
    rwa [B'.injOn_slide (B'.slide_notMem_boundary hb) hb
      (hslide B' (fun p => (hB' p).mono_right subset_union_right) _ hsl)] at hsl
  refine ⟨G₂.image, himage ▸ hiso₂.ambientIsotopic, fun e he => (hX e he).mono_left hfix₂⟩

end MarkedSurface

end Canon

end
