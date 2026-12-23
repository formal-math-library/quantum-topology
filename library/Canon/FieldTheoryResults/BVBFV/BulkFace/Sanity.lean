/-
Tests of the short loops and the faces in the bulk.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossForm
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.DisconnectedFace
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.GraphFaces
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.PairFaces
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace.AffinePair
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace.PairFace
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace.Relabel
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace.ShortLoop
import Canon.FieldTheoryResults.BVBFV.BulkFace

/-!
# Tests of short loops and faces in the bulk
-/

namespace FieldTheoryResults.BVBFV

noncomputable section

open scoped Manifold ContDiff Topology
open Filter _root_.BVBFV QuantisationTheory.BVBFV BulkFaceExample Manifold Manifold.LocalCohomology
open Supplements

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)

section ShortLoop

/-- **A short loop closes an edge**: the differential of the propagator extends to a smooth form on
all pairs of points, and its restriction to the diagonal is the differential of a short loop. -/
theorem exists_pullback_diagonal_eq_shortLoopDifferential :
    ∃ θ : P.PairForm (n + 1), IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) θ ∧
      (∀ z : P.M × P.M, z.1 ≠ z.2 →
        θ z = extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) W.propagator z) ∧
      pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun x => (x, x)) θ =
        W.shortLoopDifferential := by
  let c : W.Res → ℝ := fun r => (-1) ^ (n + (n + 1) * W.deg r)
  let f : W.Res → P.PairForm (n + 1) := fun r => c r • castForm (Nat.add_sub_cancel' (W.deg_le r))
    (externalWedge (W.chi r).1 (W.chiDual r).1)
  have hf : ∀ z (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
      (∑ r, f r) z w = ∑ r, c r * crossValue ((W.chi r).1 z.1) ((W.chiDual r).1 z.2) w := fun z w =>
    (congrArg (fun g : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
      [⋀^Fin (n + 1)]→L[ℝ] ℝ => g w) (Finset.sum_apply z _ _)).trans
        ((ContinuousAlternatingMap.sum_apply _ w).trans (Finset.sum_congr rfl fun r _ =>
          congrArg (c r * ·) (crossValue_eq_externalWedge _ _ _ z w).symm))
  refine ⟨∑ r, f r, ?_, fun z hz => ContinuousAlternatingMap.ext fun w =>
    (hf z w).trans (W.extDeriv_propagator z hz w).symm, funext fun x =>
      ContinuousAlternatingMap.ext fun u => ?_⟩
  · have hc : ∀ {p q : ℕ} (h : p = q) {θ : P.PairForm p},
        IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) θ →
          castForm h θ ∈ smoothForms ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.M × P.M) q := by
      rintro p _ rfl θ h
      exact h
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _
      (hc _ (isSmoothForm_externalWedge (W.chi r).2.1 (W.chiDual r).2.1))
  · have hd := ((hasMFDerivAt_id (I := 𝓡∂ (n + 1)) x).prodMk (hasMFDerivAt_id x)).mfderiv
    refine (pullback_apply _ _ x u).trans (Eq.trans ?_ (W.shortLoopDifferential_apply x u).symm)
    refine (hf (x, x) _).trans (Finset.sum_congr rfl fun r _ => congrArg (c r * ·) ?_)
    refine congrArg (crossValue _ _) (funext fun i => ?_)
    exact congrArg (· (u i)) hd

/-- **The differential of a short loop has integral** `(-1) ^ (d - 1) χ(M, ∂₁M)`: it is exact on a
closed manifold only if the Euler characteristic vanishes. -/
theorem integral_shortLoopDifferential :
    integral (𝓡∂ (n + 1)) P.orientation W.shortLoopDifferential =
      (-1) ^ n * ∑ r, (-1) ^ W.deg r := by
  refine (W.integral_sum_wedge _).trans ((Finset.sum_congr rfl fun r _ => ?_).trans
    (Finset.mul_sum ..).symm)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (W.deg_le r)
  rw [hm, Nat.add_sub_cancel_left, ← pow_add, ← pow_add]
  exact neg_one_pow_congr (by simp only [Nat.even_add, Nat.even_mul]; tauto)

/-- The differential of a short loop is that of the gauge fixing given by the residual fields. -/
theorem shortLoopDifferential_gaugeData (x : P.M)
    (u : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    _root_.BVBFV.shortLoopDifferential W.gaugeData x u = W.shortLoopDifferential x u :=
  (W.shortLoopDifferential_apply x u).symm

end ShortLoop

section Face

variable {j : ℕ} {ι : Type} {V : BFLikeTheory n P.M (1 : ι → ℤ)}

/-- The propagator between the vertices `a` and `b` with the relative positions `u` at the scale
`t`. -/
def scaledPropagator (x : P.M) (a b : Fin (j + 2)) (u : RelativePositions n j) (t : ℝ) :
    (EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j) [⋀^Fin n]→L[ℝ] ℝ :=
  pullback 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j)
    ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    (fun z => (collapsingPoints x t z a, collapsingPoints x t z b)) W.propagator (0, u)

/-- The coefficients and limiting propagators of a graph, multiplied on the plane of relative
positions with the first coordinate `ε`. -/
def planeProduct (Γ : BulkGraph V (j + 2)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin (j * (n + 1) + n))) : ℝ :=
  wedgeValue (W.bulkFactors Γ x (WithLp.toLp 2 (Fin.cons ε y)))
    (Fin.append (fun i => (v i, 0)) fun i => (0, EuclideanSpace.single i.succ 1))

variable (V) in
open Classical in
/-- A sum over the graphs with the edges `E` and with the fields `w` at the vertices `place` as
leaves, with their Koszul signs. -/
def sumOverGraphs (E : Fin (j + 2) → Fin (j + 2) → ℕ) (w : List (ι ⊕ ι))
    (place : Fin w.length → Fin (j + 2)) (I : BulkGraph V (j + 2) → ℝ) : ℝ :=
  ∑ Γ : BulkGraph V (j + 2), ∑ σ : Fin w.length ≃ {h // Γ.partner h = none},
    if (∀ a b, Γ.edges.countP (fun e => Γ.vertex e.1 = a ∧ Γ.vertex e.2 = b) = E a b) ∧
        ∀ p, (σ p).1.field = w.get p ∧ Γ.vertex (σ p).1 = place p then (Γ.sign σ : ℤ) * I Γ
    else 0

/-- **The face is well defined**: the limits of the propagators exist where the vertices are apart,
and the integrals over the fibre converge.  The scale may as well be fixed by the first coordinate
of the second vertex, which is then `1` or `-1`. -/
theorem bulkFace_eq_sumOverGraphs {x : P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (E : Fin (j + 2) → Fin (j + 2) → ℕ)
    (w : List (ι ⊕ ι)) (place : Fin w.length → Fin (j + 2)) :
    (∀ a b (u : RelativePositions n j), relativePoints u a ≠ relativePoints u b →
      Tendsto (scaledPropagator W x a b u) (𝓝[>] 0) (𝓝 (W.bulkPropagator x a b u))) ∧
    (∀ (Γ : BulkGraph V (j + 2)) (ε : ℝ), ε ≠ 0 →
      MeasureTheory.Integrable (planeProduct W Γ x v ε)) ∧
    W.bulkFace V E w place x v = chartSign P x ^ (j + 1) * sumOverGraphs V E w place fun Γ =>
      (∫ y, planeProduct W Γ x v 1 y) - ∫ y, planeProduct W Γ x v (-1) y := by
  classical
  obtain ⟨α, -, hα⟩ := exists_clusterEdgeLimit W.smooth_propagator hx
  have hL : ∀ Γ : BulkGraph V (j + 2), ∀ e ∈ Γ.edges.map fun e => (Γ.vertex e.1, Γ.vertex e.2),
      e.1 ≠ e.2 := fun Γ e he => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact BulkGraph.vertex_ne he'
  have hB := fun (Γ : BulkGraph V (j + 2)) u (_ : Function.Injective (relativePoints u)) =>
    congrFun (W.bulkFactors_eq_collapseForms x Γ) u
  exact ⟨fun a b u hab => tendsto_nhds_limUnder ⟨_, tendsto_pullback_collapsingPoints hx hα hab⟩,
    fun Γ ε => integrable_planeValue hx W.smooth_propagator (hL Γ) (hB Γ) v,
    congrArg (_ * ·) (Finset.sum_congr rfl fun Γ _ => Finset.sum_congr rfl fun σ _ =>
      if_congr (and_iff_right hx) (congrArg (_ * ·)
        (sphereIntegral_eq_sub hx W.smooth_propagator (hL Γ) (hB Γ) v)) rfl)⟩

/-- **The numbering of the vertices does not matter**: their order, or which of them is at the
origin. -/
theorem bulkFace_perm (p : Equiv.Perm (Fin (j + 2))) (E : Fin (j + 2) → Fin (j + 2) → ℕ)
    (w : List (ι ⊕ ι)) (place : Fin w.length → Fin (j + 2)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    W.bulkFace V (fun a b => E (p a) (p b)) w (fun i => p.symm (place i)) x v =
      W.bulkFace V E w place x v :=
  bulkFace_relabel V W p E w place x v

/-- **Two vertices joined by one edge**, in the theory with the action `c A⁰ A¹ B₀`, BF theory of
the Lie algebra with `[e₀, e₁] = c e₀`.  Their face is the coefficient of the graph after the
collapse, since the limit of the propagator has integral one over the directions.  With the same
leaves there is no other graph, so the face is zero for other numbers of edges. -/
theorem bulkFace_affine (c : ℝ) {x : P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    (E : Fin 2 → Fin 2 → ℕ) :
    W.bulkFace ⟨Unit, fun _ => 3, fun _ => ![Sum.inl 0, Sum.inl 1, Sum.inr 0], fun _ => 0,
        fun _ => constantForm c, (affine n P.M c).degree_eq, fun _ => isSmoothForm_constantForm c,
        fun _ => extDeriv_constantForm c, masterCoefficient_affine c⟩
      E [Sum.inr 0, Sum.inl 1, Sum.inl 0, Sum.inl 1] ![0, 0, 1, 1] x ![] =
      if E = ![![0, 1], ![0, 0]] then c ^ 2 else 0 := by
  refine (congrArg (_ * ·) ((sum_graphs hx (fun Γ => ∀ a b, Γ.edges.countP
    (fun e => vertexOf e.1 = a ∧ vertexOf e.2 = b) = E a b) fun Γ σ =>
      ((BulkGraph.sign Γ σ : ℤ) : ℝ) * W.bulkPiece Γ x ![]).trans
        (if_congr (countP_edges_graph E) rfl rfl))).trans ?_
  split_ifs
  · have hs : BulkGraph.sign (graph n P.M c) (leaf n P.M c) = (-1) ^ (n + 1) := by
      refine Eq.trans (congrArg (reorderingSign _ _) ?_) reorderingSign_graph
      rw [edges_graph]
      rfl
    have hone : _ * W.bulkPiece (graph n P.M c) x ![] = _ :=
      chartSign_mul_sphereIntegral W.smooth_propagator hx (W.propagator_sphere x hx)
        (m := 2) (c := c) (B := W.bulkFactors (graph n P.M c) x) fun u => by
          rw [ResidualSpace.bulkFactors, edges_graph]
          rfl
    rw [hs, zero_add, pow_one]
    push_cast
    have h1 : (-1 : ℝ) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination (-1) ^ (n + 1) * hone + c ^ 2 * h1
  · exact mul_zero _

section Vanishing

variable [Fintype ι] [DecidableEq ι] (V)

/-- The faces in the bulk are those of the gauge fixing given by the residual fields, with the
orientation of `M`. -/
theorem collapsedGraphTotal_gaugeData {x : P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    (E : Fin (j + 2) → Fin (j + 2) → ℕ) (w : List (ι ⊕ ι)) (place : Fin w.length → Fin (j + 2))
    {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    chartSign P x ^ (j + 1) * collapsedGraphTotal V.toInteraction W.gaugeData j E w place x v =
      W.bulkFace V E w place x v :=
  (W.bulkFace_eq_collapsedGraphTotal V E w place hx v).symm

/-- **The faces of two vertices cancel** by the classical master equation, `e` edges between them in
all directions and the leaves at either vertex; for odd `d` above one the theory is unimodular. -/
theorem sum_bulkFace_eq_zero (hn : 1 ≤ n) (hV : Even n → V.IsUnimodular) (e : ℕ)
    (w : List (ι ⊕ ι)) (x : P.M) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ p ∈ Finset.antidiagonal e, ∑ place : Fin w.length → Fin 2,
      W.bulkFace V ![![0, p.1], ![p.2, 0]] w place x v = 0 := by
  have hcme := V.satisfiesCME_toInteraction
  exact (W.twoVertexFacesVanish_iff_bulkFace V).1 ((twoVertexFacesVanish_iff W.smooth_propagator
    hcme).2 fun w _ hx _ v => hiddenFaceTotal_zero_eq_zero hn rfl W.smooth_propagator
      (fun he => ⟨hcme, V.isUnimodular_toInteraction.2 (hV he)⟩) hx w v) e w x _ v

/-- **Only connected graphs have a face** of more than two vertices: it is zero if there is no edge
between the vertices in `s` and the others. -/
theorem bulkFace_eq_zero_of_cut (E : Fin (j + 3) → Fin (j + 3) → ℕ) {s : Set (Fin (j + 3))}
    (hs : ∀ a b, E a b ≠ 0 → (a ∈ s ↔ b ∈ s)) {a b : Fin (j + 3)} (ha : a ∈ s) (hb : b ∉ s)
    (w : List (ι ⊕ ι)) (place : Fin w.length → Fin (j + 3)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    W.bulkFace V (j := j + 1) E w place x v = 0 := by
  classical
  by_cases hx : (𝓡∂ (n + 1)).IsInteriorPoint x
  · exact (W.bulkFace_eq_collapsedGraphTotal V (j := j + 1) E w place hx v).trans
      (mul_eq_zero_of_right _ (collapsedGraphTotal_eq_zero_of_cut W.smooth_propagator E
        (fun c => decide (c ∈ s)) (fun c d hcd => decide_eq_decide.2 (hs c d hcd))
        ⟨a, b, by simp [ha, hb]⟩ w place hx v))
  · exact W.bulkFace_of_not_isInteriorPoint V E w place hx v

/-- **BF theory has no hidden faces**: its faces of more than two vertices vanish. -/
theorem bulkFace_bf_eq_zero {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis ι ℝ 𝔤)
    (E : Fin (j + 3) → Fin (j + 3) → ℕ) (w : List (ι ⊕ ι))
    (place : Fin w.length → Fin (j + 3)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    W.bulkFace (BFLikeTheory.bf n P.M b) (j := j + 1) E w place x v = 0 := by
  refine (W.hiddenFacesVanishBeyondTwo_iff_bulkFace (BFLikeTheory.bf n P.M b)).1
    (hiddenFacesVanishBeyondTwo_of_integral fun j x hx τ Q hQ q v => ?_) j E w place x q v
  obtain ⟨α, hα, hlim⟩ := exists_interiorEdgeLimit P W.smooth_propagator hx
  refine (hiddenFaceIntegral_bf (b := b) (hlim (j + 1)) hQ v).trans ?_
  rw [integral_interiorFaceValue_eq_zero hα (Nat.le_add_left 1 j) one_ne_zero
      (collapseEdges_loopless hQ) (collapseEdges_nodup_snd hQ),
    integral_interiorFaceValue_eq_zero hα (Nat.le_add_left 1 j) (neg_ne_zero.2 one_ne_zero)
      (collapseEdges_loopless hQ) (collapseEdges_nodup_snd hQ), sub_zero, mul_zero]

end Vanishing

end Face

end

end FieldTheoryResults.BVBFV
