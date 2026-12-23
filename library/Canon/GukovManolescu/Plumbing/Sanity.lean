import Canon.GukovManolescu.Plumbing
import Canon.Lemmas.Checks.Plumbing.AttachedChain
import Canon.Lemmas.Checks.Plumbing.BlowUpMove
import Canon.Lemmas.Checks.Plumbing.SpinCLabels
import Canon.Lemmas.Checks.Plumbing.StarShaped
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Presentation
import Canon.Lemmas.GukovManolescu.SeifertFraming
import Canon.Lemmas.GukovManolescu.TorusPlumbing.Legs
import Canon.Lemmas.GukovManolescu.TorusPlumbing.Main
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Presentation
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Tactic

/-!
# Tests of plumbing graphs

The one-vertex graphs, whose labels are counted and whose surgery coefficients are those of the
source's two pictures of the unknot; the graph `-1; -2, -3` of the trefoil, whose chain `p` has the
coefficient `p + 6`; a graph that is weakly negative definite and not negative definite; and the
legs of the torus knots, which are computed for `T(2, 2 l + 1)` and `T(3, 4)` and exist and are
unique for all coprime `s, t ≥ 2`; the torus knot is the circle fibre over the centre between them.
A graph with invertible linking matrix `M` has `|det M|` spinᶜ structures, and the blow-up of an
edge keeps them. The framing matrix of a torus knot has one eigenvalue `0`, and the others are
negative. The linking matrix of a weighted tree is that of the framed link which the tree describes.
The weighted trees are the graphs that describe a plumbed 3-manifold, and its first homology is the
cokernel of the linking matrix. A plumbing graph has no other data than its linking matrix. Negative
definite graphs are weakly so, and the blow-up of an edge changes neither property. A vertex of
weight `0` ends the first and can leave the second.
-/

namespace Plumbing.PlumbingTests

open Matrix

/-- The graph with one vertex of weight `w`. -/
def point (w : ℤ) : Graph 1 := ⟨⊥, fun _ => w⟩

theorem linkingMatrix_point (w : ℤ) : (point w).linkingMatrix = Matrix.of fun _ _ => w := by
  ext i j
  fin_cases i; fin_cases j
  simp [Graph.linkingMatrix, point]

theorem degree_point (w : ℤ) : (point w).degree 0 = 0 := by
  simp [Graph.degree, point, SimpleGraph.neighborSet]

theorem isNegativeDefinite_point : (point (-1)).IsNegativeDefinite := by
  rw [Graph.IsNegativeDefinite, linkingMatrix_point]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j; fin_cases i; fin_cases j; simp
  · intro x hx
    have h0 : x 0 ≠ 0 := fun h => hx (funext fun i => by fin_cases i; exact h)
    simp [dotProduct, Matrix.mulVec]
    exact h0

theorem not_isNegativeDefinite_point_pos : ¬ (point 1).IsNegativeDefinite := by
  rw [Graph.IsNegativeDefinite, linkingMatrix_point]
  intro h
  have := h.diag_pos (i := (0 : Fin 1))
  simp at this
  linarith

/-- A vertex of weight `0` is not negative definite: semidefiniteness is not enough. -/
theorem not_isNegativeDefinite_point_zero : ¬ (point 0).IsNegativeDefinite := fun h => by
  have := h.diag_pos (i := 0)
  simp [linkingMatrix_point] at this

/-- A single vertex of positive weight is weakly negative definite without being negative
definite: it has no vertex of degree at least `3`. -/
theorem isWeaklyNegativeDefinite_point_pos : (point 1).IsWeaklyNegativeDefinite := by
  refine ⟨?_, fun x hx hx0 => ?_⟩
  · simp [linkingMatrix_point, Matrix.det_unique]
  · exact absurd (funext fun v => hx v (by fin_cases v; simp [degree_point])) hx0

/-- A graph with a singular linking matrix is not weakly negative definite. -/
theorem not_isWeaklyNegativeDefinite_point_zero : ¬ (point 0).IsWeaklyNegativeDefinite := by
  rintro ⟨h, -⟩
  exact h (by simp [linkingMatrix_point, Matrix.det_unique])

/-- The star with three legs of weight `-1` at a centre of weight `w`. -/
def star (w : ℤ) : Graph 4 := ⟨SimpleGraph.fromRel fun i _ => i = 0, ![w, -1, -1, -1]⟩

theorem linkingMatrix_star (w : ℤ) :
    (star w).linkingMatrix = !![w, 1, 1, 1; 1, -1, 0, 0; 1, 0, -1, 0; 1, 0, 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Graph.linkingMatrix, star]

theorem degree_star (w : ℤ) :
    (star w).degree 0 = 3 ∧ ∀ v : Fin 4, v ≠ 0 → (star w).degree v = 1 := by
  refine ⟨?_, fun v hv => ?_⟩
  · have h : (star w).graph.neighborSet 0 = {1, 2, 3} := by
      ext j; fin_cases j <;> simp [star]
    rw [Graph.degree, h]; simp [Set.ncard_eq_toFinset_card']
  · have h : (star w).graph.neighborSet v = {0} := by
      ext j; fin_cases j <;> fin_cases v <;> simp_all [star]
    rw [Graph.degree, h]; simp

theorem inv_star :
    ((star (-4)).linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ =
        !![-1, -1, -1, -1; -1, -2, -1, -1; -1, -1, -2, -1; -1, -1, -1, -2] ∧
      ((star (-1)).linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ =
        !![1/2, 1/2, 1/2, 1/2; 1/2, -1/2, 1/2, 1/2; 1/2, 1/2, -1/2, 1/2;
          1/2, 1/2, 1/2, -1/2] := by
  constructor <;>
  · refine Matrix.inv_eq_right_inv ?_
    rw [linkingMatrix_star]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- The star with centre `-4` is weakly negative definite: it is the inverse at the centre that
counts, here `-1`. -/
theorem isWeaklyNegativeDefinite_star : (star (-4)).IsWeaklyNegativeDefinite := by
  refine ⟨?_, fun x hx hx0 => ?_⟩
  · rw [linkingMatrix_star]; decide
  · have h : ∀ v : Fin 4, v ≠ 0 → x v = 0 :=
      fun v hv => hx v (by rw [(degree_star _).2 v hv]; norm_num)
    have h0 : x 0 ≠ 0 := fun h0 => hx0 (funext fun v => by
      by_cases hv : v = 0
      · simpa [hv] using h0
      · exact h v hv)
    rw [inv_star.1]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, h 1, h 2, h 3]
    exact h0

/-- The star with centre `-1` is not, although its centre is negative: the inverse is `1/2`
there. -/
theorem not_isWeaklyNegativeDefinite_star : ¬ (star (-1)).IsWeaklyNegativeDefinite := by
  rintro ⟨-, h⟩
  have := h ![1, 0, 0, 0] (fun v hv => by
    fin_cases v
    · simp [(degree_star (-1)).1] at hv
    all_goals simp) (fun h0 => by simpa using congrFun h0 0)
  rw [inv_star.2] at this
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four] at this
  linarith

/-- The star with legs `0, -1, -1` is not, whatever its centre: the inverse is `0` there, and
semidefiniteness is not enough. -/
theorem not_isWeaklyNegativeDefinite_semidefinite (w : ℤ) :
    ¬ (⟨(star w).graph, ![w, 0, -1, -1]⟩ : Graph 4).IsWeaklyNegativeDefinite := by
  rintro ⟨-, h⟩
  have := h ![1, 0, 0, 0] (fun v hv => by
    fin_cases v
    · exact absurd hv (by simpa [Graph.degree] using (degree_star w).1.ge)
    all_goals simp) (fun h0 => by simpa using congrFun h0 0)
  have hM : ((⟨(star w).graph, ![w, 0, -1, -1]⟩ : Graph 4).linkingMatrix.map
      (Int.cast : ℤ → ℚ))⁻¹ = !![0, 1, 0, 0; 1, -(w : ℚ) - 2, 1, 1; 0, 1, -1, 0; 0, 1, 0, -1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Graph.linkingMatrix, star, Matrix.mul_apply, Fin.sum_univ_four]
    ring
  rw [hM] at this
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four] at this

/-- Negative weights do not suffice: the star `-1; -1, -1, -1` is not negative definite. -/
theorem not_isNegativeDefinite_star : ¬ (star (-1)).IsNegativeDefinite := fun h => by
  have := h.dotProduct_mulVec_pos (x := fun _ => (1 : ℚ)) (fun e => by simpa using congrFun e 0)
  simp [linkingMatrix_star, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at this
  linarith

/-- The source's large class of examples, the star-shaped plumbing of the Seifert fibration over the
sphere with the invariants `(b_i, a_i)`: its centre has the weight `b = e - ∑ a_i / b_i`, and the
arms `L` are the expansions `b_i / a_i = k₁ - 1 / (k₂ - ⋯)` with `k_j ≥ 2`.  It is negative definite
exactly when the orbifold Euler number `e` is negative, and the order of its first homology is
`|b₁ ⋯ b_n e|`. -/
theorem isNegativeDefinite_isStar_iff {s : ℕ} {Γ : Graph s} {v : Fin s} {b : ℤ}
    {L : List (List ℤ)} (h : Checks.StarShaped.IsStar b Γ v L) (hL : ∀ l ∈ L, ∀ k ∈ l, 2 ≤ k) :
    (Γ.IsNegativeDefinite ↔ Checks.StarShaped.euler b L < 0) ∧
      (Γ.linkingMatrix.det.natAbs : ℚ) =
        |(L.map fun l => ((chainPair l).1 : ℚ)).prod * Checks.StarShaped.euler b L| :=
  ⟨Checks.StarShaped.isNegativeDefinite_iff h hL,
    Checks.StarShaped.natAbs_det_linkingMatrix h hL⟩

/-- Any graph with any weights is a plumbing graph; that it is a tree is asked where it is
used. -/
theorem exists_graph {s : ℕ} (G : SimpleGraph (Fin s)) (w : Fin s → ℤ) :
    ∃ Γ : Graph s, Γ.graph = G ∧ Γ.weight = w :=
  ⟨⟨G, w⟩, rfl, rfl⟩

/-- **No other data.**  Every symmetric integer matrix with entries `0` and `1` off the diagonal is
the linking matrix of exactly one plumbing graph. -/
theorem existsUnique_linkingMatrix_eq {s : ℕ} {A : Matrix (Fin s) (Fin s) ℤ} (hA : A.IsSymm)
    (h : ∀ i j, i ≠ j → A i j = 0 ∨ A i j = 1) : ∃! Γ : Graph s, Γ.linkingMatrix = A := by
  refine ⟨⟨SimpleGraph.fromRel fun i j => A i j = 1, fun i => A i i⟩, ?_,
    fun Γ hΓ => Checks.BlowUpMove.eq_of_linkingMatrix (hΓ.trans ?_)⟩
  all_goals
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [Graph.linkingMatrix]
    · rcases h i j hij with h0 | h1
      · simp [Graph.linkingMatrix, hij, h0, hA.apply i j]
      · simp [Graph.linkingMatrix, hij, h1]

/-- Deleting the middle of the chain `-2, v₀, -3` leaves two points without an edge, the plumbing
of a connected sum of lens spaces, whose first homology has order `6`. -/
theorem exists_graph_connectedSum :
    ∃ Γ : Graph 2, Γ.graph = ⊥ ∧ Γ.weight = ![-2, -3] ∧ Γ.linkingMatrix.det = 6 := by
  refine ⟨⟨⊥, ![-2, -3]⟩, rfl, rfl, ?_⟩
  simp [Graph.linkingMatrix, Matrix.det_fin_two]

/-- The star is a tree. -/
theorem isTree_star (w : ℤ) : (star w).graph.IsTree := by
  have h : ∀ i j : Fin 4, (star w).graph.Adj i j ↔ i ≠ j ∧ (i = 0 ∨ j = 0) := fun i j => by
    simp [star]
  have hr : ∀ v, (star w).graph.Reachable 0 v := fun v => by
    by_cases hv : v = 0
    · rw [hv]
    · exact SimpleGraph.Adj.reachable ((h 0 v).2 ⟨Ne.symm hv, Or.inl rfl⟩)
  have he : Set.ncard (star w).graph.edgeSet = 3 := by
    have e : (star w).graph.edgeSet = {s(0, 1), s(0, 2), s(0, 3)} := by
      ext e
      induction e using Sym2.ind with
      | _ i j =>
        rw [SimpleGraph.mem_edgeSet, h]
        fin_cases i <;> fin_cases j <;> simp
    rw [e, Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_singleton]
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun i j => (hr i).symm.trans (hr j)⟩, ?_⟩
  rw [Nat.card_coe_set_eq, he]
  simp

/-- A cycle with weights is a graph of this kind that is no tree. -/
theorem not_isTree_triangle (w : Fin 3 → ℤ) : ¬ (⟨⊤, w⟩ : Graph 3).graph.IsTree := by
  intro h
  have := h.card_edgeFinset
  simp at this
  revert this
  decide

section FramedLinks

open Metric
open scoped Manifold ContDiff

/-- **The linking matrix of a weighted tree is that of a framed link**: unknots in the 3-sphere,
clasped along the edges of the tree, which the weights frame. -/
theorem exists_linkingMatrix_eq {s : ℕ} {Γ : Graph s} (hΓ : Γ.graph.IsTree) :
    ∃ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s,
      IsChainedLink Γ.graph L ∧ L.linkingMatrix Γ.weight = Γ.linkingMatrix := by
  classical
  obtain ⟨L, hL, h⟩ := FurtherTheory.exists_isChainedLink hΓ
  refine ⟨L, hL, Matrix.ext fun i j => ?_⟩
  simp only [Knot.Link.linkingMatrix, Graph.linkingMatrix, Matrix.of_apply]
  exact ite_congr rfl (fun _ => rfl) (h i j)

/-- Every plumbing link of the tree has this linking matrix, up to the signs that the orientations
of its components give to the rows and columns. -/
theorem linkingMatrix_of_isPlumbingLink {s : ℕ} {Γ : Graph s}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s} {T : Knot.Tube L}
    (h : IsPlumbingLink Γ T) : ∃ ε : Fin s → ℤ, (∀ i, ε i * ε i = 1) ∧ ∀ i k,
      L.linkingMatrix Γ.weight i k = ε i * ε k * Γ.linkingMatrix i k := by
  obtain ⟨ε, hε, hL⟩ := FurtherTheory.exists_signs_of_isPlumbingLink h
  exact ⟨ε, hε, (funext h.2 : _ = Γ.weight) ▸ hL⟩

/-- **The plumbed manifold.**  A graph describes a closed oriented 3-manifold, by surgery on unknots
clasped along its edges and framed by its weights, exactly when it is a tree, as in the source. -/
theorem exists_isPlumbingPresentation_iff {s : ℕ} (Γ : Graph s) :
    (∃ (Y : BordismB.ClosedOrientedManifold 3)
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s) (T : Knot.Tube L)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Y.carrier),
      Γ.IsPlumbingPresentation T Y.orientation φ) ↔ Γ.graph.IsTree :=
  ⟨fun ⟨_, _, _, _, h⟩ => h.1.1.1, FurtherNotions.PlumbingWRT.exists_isPlumbingPresentation⟩

/-- The first homology of the plumbed manifold is `ℤˢ / M ℤˢ`, with `M` the linking matrix of the
tree, and so it is a rational homology sphere when `M` is not degenerate. -/
theorem homology_plumbedManifold {s : ℕ} {Γ : Graph s}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s} {T : Knot.Tube L}
    {Y : BordismB.ClosedOrientedManifold 3}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Y.carrier}
    (h : Γ.IsPlumbingPresentation T Y.orientation φ) :
    Nonempty (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y.carrier) ≃ₗ[ℤ]
        (Fin s → ℤ) ⧸ LinearMap.range Γ.linkingMatrix.mulVecLin) ∧
      (Γ.linkingMatrix.det ≠ 0 → Manifold3.IsRationalHomologySphere (𝓡 3) Y.carrier) :=
  ⟨FurtherNotions.PlumbingWRT.nonempty_homology_linearEquiv h,
    FurtherNotions.PlumbingWRT.isRationalHomologySphere h⟩

end FramedLinks

/-- The star `-1; -2, -3, -7` of the Brieskorn sphere `Σ(2, 3, 7)` has determinant `1`. -/
theorem det_sigma237 :
    (⟨(star (-1)).graph, ![-1, -2, -3, -7]⟩ : Graph 4).linkingMatrix.det = 1 := by
  have h : (⟨(star (-1)).graph, ![-1, -2, -3, -7]⟩ : Graph 4).linkingMatrix =
      !![-1, 1, 1, 1; 1, -2, 0, 0; 1, 0, -3, 0; 1, 0, 0, -7] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Graph.linkingMatrix, star]
  rw [h]; decide

/-- On the star, whose degrees are `3, 1, 1, 1`, the labels are the vectors with odd entries,
whatever the weights. -/
theorem isSpinCLabel_star (w : ℤ) (a : Fin 4 → ℤ) :
    (star w).IsSpinCLabel a ↔ ∀ v, Odd (a v) := by
  refine forall_congr' fun v => ?_
  by_cases hv : v = 0
  · rw [hv, (degree_star w).1, Int.ModEq, Int.odd_iff]; omega
  · rw [(degree_star w).2 v hv, Int.ModEq, Int.odd_iff]; omega

/-- The degrees are a label and the negative of a label is one. -/
theorem isSpinCLabel_degree_neg {s : ℕ} (Γ : Graph s) :
    Γ.IsSpinCLabel (fun v => Γ.degree v) ∧ ∀ a, Γ.IsSpinCLabel a → Γ.IsSpinCLabel (-a) :=
  ⟨fun _ => Int.ModEq.refl _, fun a h v => by
    have := h v
    simp only [Pi.neg_apply, Int.ModEq] at this ⊢
    omega⟩

theorem isSpinCLabel_point (w : ℤ) (a : Fin 1 → ℤ) : (point w).IsSpinCLabel a ↔ Even (a 0) := by
  constructor
  · intro h
    have := h 0
    rw [degree_point] at this
    exact even_iff_two_dvd.2 (Int.modEq_zero_iff_dvd.1 this)
  · intro h v
    fin_cases v
    simp only [Fin.zero_eta, degree_point]
    exact Int.modEq_zero_iff_dvd.2 (even_iff_two_dvd.1 h)

/-- The manifold of one vertex of weight `w` has the labels `2 i`, `i` modulo `w`. -/
theorem sameSpinCLabel_point (w i j : ℤ) :
    (point w).SameSpinCLabel (fun _ => 2 * i) (fun _ => 2 * j) ↔ w ∣ j - i := by
  rw [Graph.SameSpinCLabel, linkingMatrix_point]
  constructor
  · rintro ⟨n, hn⟩
    have := congrFun hn 0
    simp [Matrix.mulVec, dotProduct] at this
    exact ⟨n 0, by linarith⟩
  · rintro ⟨n, hn⟩
    refine ⟨fun _ => n, funext fun v => ?_⟩
    simp [Matrix.mulVec, dotProduct]
    linarith

/-- The edge with the weights `-3, -3`, whose manifold has first homology of order `8`. -/
def edge33 : Graph 2 := ⟨⊤, ![-3, -3]⟩

/-- On the edge `-3, -3` the labels are identified along `(-6, 2)` and `(2, -6)`: the edge counts,
so `(-6, 0)` is another label than `0`. -/
theorem sameSpinCLabel_edge33 :
    edge33.SameSpinCLabel 0 ![-6, 2] ∧ edge33.SameSpinCLabel 0 ![2, -6] ∧
      ¬ edge33.SameSpinCLabel 0 ![-6, 0] := by
  have h : edge33.linkingMatrix = !![-3, 1; 1, -3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Graph.linkingMatrix, edge33]
  simp only [Graph.SameSpinCLabel, h]
  refine ⟨⟨![1, 0], ?_⟩, ⟨![0, 1], ?_⟩, ?_⟩
  · funext i; fin_cases i <;> simp
  · funext i; fin_cases i <;> simp
  · rintro ⟨n, hn⟩
    have h0 := congrFun hn 0
    have h1 := congrFun hn 1
    simp [dotProduct, Fin.sum_univ_two] at h0 h1
    omega

/-- Standing for the same spinᶜ structure is an equivalence of labels. -/
theorem sameSpinCLabel_equivalence {s : ℕ} (Γ : Graph s) : Equivalence Γ.SameSpinCLabel where
  refl a := ⟨0, by simp⟩
  symm := by
    rintro a b ⟨n, hn⟩
    exact ⟨-n, by rw [Matrix.mulVec_neg, smul_neg, ← hn, neg_sub]⟩
  trans := by
    rintro a b c ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨n + m, by rw [Matrix.mulVec_add, smul_add, ← hn, ← hm]; abel⟩

theorem not_isSpinCLabel_point_one : ¬ (point (-3)).IsSpinCLabel (fun _ => 1) := by
  rw [isSpinCLabel_point]; decide

/-- The left picture of the unknot: a single chain vertex `p` on the blackboard framing. -/
theorem chainFraction_singleton (p : ℤ) : chainFraction [p] = p := by
  simp [chainFraction, chainPair]

/-- `-5/2 = -3 - 1/(-2)`, read from the first entry. -/
theorem chainFraction_pair : chainFraction [-3, -2] = -5 / 2 ∧ chainFraction [-2, -3] = -5 / 3 := by
  norm_num [chainFraction, chainPair]

/-- A last entry `0` cancels the one before it: `a - 1 / (b - 1 / 0) = a`. -/
theorem chainFraction_zero_end (a b : ℤ) : chainFraction [a, b, 0] = a := by
  simp [chainFraction, chainPair]

/-- The right picture of the unknot: the chain `p - 1` at a vertex `-1` is `p` surgery. -/
theorem seifertCoefficient_point (p : ℤ) :
    (point (-1)).seifertCoefficient 0 ![p - 1] = ((p : ℚ) : WithTop ℚ) := by
  have hinv : (((point (-1)).linkingMatrix.map (Int.cast : ℤ → ℚ)))⁻¹ =
      Matrix.of fun _ _ => -1 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp [linkingMatrix_point, Matrix.mul_apply]
  rw [Graph.seifertCoefficient_eq_of_det_ne_zero _
    (by simp [linkingMatrix_point, Matrix.det_unique]), hinv]
  simp [chainFraction, chainPair]

/-- The graph `-1; -2, -3` of the trefoil. -/
def trefoilGraph : Graph 3 :=
  ((⟨⊥, fun _ => -1⟩ : Graph 1).attachChain 0 ![-2]).attachChain 0 ![-3]

theorem adj_trefoil (i j : Fin 3) :
    trefoilGraph.graph.Adj i j ↔ (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) := by
  simp only [trefoilGraph, Graph.attachChain, SimpleGraph.sup_adj,
    SimpleGraph.map_adj, SimpleGraph.edge_adj, SimpleGraph.bot_adj, SimpleGraph.pathGraph_adj,
    false_and, false_or, exists_false]
  fin_cases i <;> fin_cases j <;> decide

theorem linkingMatrix_trefoil :
    trefoilGraph.linkingMatrix = !![-1, 1, 1; 1, -2, 0; 1, 0, -3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Graph.linkingMatrix, adj_trefoil] <;>
    simp [trefoilGraph, Graph.attachChain, Fin.append, Fin.addCases]

theorem degree_trefoil : trefoilGraph.degree 0 = 2 ∧ trefoilGraph.degree 1 = 1 := by
  constructor
  · have h : trefoilGraph.graph.neighborSet 0 = {1, 2} := by
      ext j; fin_cases j <;> simp [adj_trefoil]
    rw [Graph.degree, h]; simp
  · have h : trefoilGraph.graph.neighborSet 1 = {0} := by
      ext j; fin_cases j <;> simp [adj_trefoil]
    rw [Graph.degree, h]; simp

/-- The graph of the trefoil is negative definite. -/
theorem isNegativeDefinite_trefoil : trefoilGraph.IsNegativeDefinite := by
  rw [Graph.IsNegativeDefinite, linkingMatrix_trefoil]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro x hx
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    by_contra hle
    push Not at hle
    have h1 := sq_nonneg (x 0 - x 1 - x 2)
    have h2 := sq_nonneg (x 1 - x 2)
    have h3 := sq_nonneg (x 2)
    have e2 : x 2 = 0 := by nlinarith
    have e1 : x 1 = 0 := by nlinarith
    have e0 : x 0 = 0 := by nlinarith
    exact hx (funext fun i => by fin_cases i <;> simp [e0, e1, e2])

/-- The inverse of that matrix: the framing shift at the centre is `-6`. -/
theorem inv_trefoil : (trefoilGraph.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ =
    !![-6, -3, -2; -3, -2, -1; -2, -1, -1] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [linkingMatrix_trefoil]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- The source's example: the chain `p` at the centre is `p + 6` surgery on the trefoil. -/
theorem seifertCoefficient_trefoil (p : ℤ) :
    trefoilGraph.seifertCoefficient 0 ![p] = ((p + 6 : ℚ) : WithTop ℚ) := by
  rw [Graph.seifertCoefficient_eq_of_det_ne_zero _
    (by rw [linkingMatrix_trefoil, Matrix.det_fin_three]; simp), inv_trefoil]
  simp [chainFraction, chainPair]

/-- A chain whose continued fraction is `∞`, here `5 - 1/0`, is the meridional surgery, whatever
the Seifert framing. -/
theorem seifertCoefficient_infty : trefoilGraph.seifertCoefficient 0 ![5, 0] = ⊤ := by
  rw [Graph.seifertCoefficient, dif_neg (fun h => h.1 (by simp [chainPair]))]

/-- The source's diagram of the trefoil: the centre `-1`, the legs `-2` and `-3` and the
distinguished leaf `-6`, at which the graph framing is the Seifert framing. -/
theorem twoLegGraph_trefoil (h : IsTorusKnotLegs 2 3 ![-2] ![-3]) :
    twoLegGraph h = trefoilGraph.attachChain 0 ![-6] ∧
      (twoLegGraph h).weight = ![-1, -2, -3, -6] ∧
      (twoLegGraph h).graph.Adj 0 3 ∧
      ¬ (twoLegGraph h).graph.Adj 1 3 ∧
      trefoilGraph.seifertCoefficient 0 ![-6] = ((0 : ℚ) : WithTop ℚ) := by
  refine ⟨rfl, ?_, ?_, ?_, by rw [seifertCoefficient_trefoil]; norm_num⟩
  · funext i
    fin_cases i <;> simp [twoLegGraph, Graph.attachChain, Fin.append, Fin.addCases]
  all_goals
    simp only [twoLegGraph, Graph.attachChain, SimpleGraph.sup_adj, SimpleGraph.map_adj,
      SimpleGraph.edge_adj, SimpleGraph.bot_adj, SimpleGraph.pathGraph_adj, false_and, false_or,
      exists_false]
    decide

/-- Attaching the chain `-7, -2` at the vertex `0` of a point gives a path with these weights. -/
theorem attachChain_values :
    ((point (-1)).attachChain 0 ![-7, -2]).weight = ![-1, -7, -2] ∧
      ((point (-1)).attachChain 0 ![-7, -2]).graph.Adj 0 1 ∧
      ((point (-1)).attachChain 0 ![-7, -2]).graph.Adj 1 2 ∧
      ¬ ((point (-1)).attachChain 0 ![-7, -2]).graph.Adj 0 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> simp [Graph.attachChain, point, Fin.append, Fin.addCases]
  all_goals
    simp only [Graph.attachChain, point, SimpleGraph.sup_adj, SimpleGraph.map_adj,
      SimpleGraph.edge_adj, SimpleGraph.bot_adj, SimpleGraph.pathGraph_adj, false_and, false_or,
      exists_false]
    decide

/-- A tree with a chain attached is a tree. -/
theorem isTree_attachChain {s n : ℕ} {Γ : Graph s} (h : Γ.graph.IsTree) (v : Fin s)
    (k : Fin (n + 1) → ℤ) : (Γ.attachChain v k).graph.IsTree :=
  Checks.AttachedChain.isTree_attachChain Γ v k h

/-- On a fibre of an integral homology sphere, the surgery with coefficient `p / r` in lowest terms
has first homology of order `|p|`, and the surgery with coefficient `∞` is a homology sphere. -/
theorem natAbs_det_attachChain {s n : ℕ} (Γ : Graph s) (v : Fin s) (k : Fin (n + 1) → ℤ)
    (hM : IsUnit Γ.linkingMatrix.det) :
    (∀ c : ℚ, Γ.seifertCoefficient v k = c →
      (Γ.attachChain v k).linkingMatrix.det.natAbs = c.num.natAbs) ∧
    (Γ.seifertCoefficient v k = ⊤ → (Γ.attachChain v k).linkingMatrix.det.natAbs = 1) :=
  ⟨fun _ => Checks.AttachedChain.natAbs_det_attachChain Γ v k hM,
    Checks.AttachedChain.natAbs_det_attachChain_top Γ v k hM⟩

/-- The source's diagram of `T(2, 5)`, legs `-2` and `-3, -2` read from the centre and `m = -10`:
its linking matrix annihilates `(10, 5, 4, 2, 1)`, so the graph framing is the Seifert framing.
With the long leg reversed it would not. -/
theorem twoLegGraph_torusKnot_two_five (hl : IsTorusKnotLegs 2 5 ![-2] ![-3, -2]) :
    (twoLegGraph hl).linkingMatrix.mulVec ![10, 5, 4, 2, 1] = 0 := by
  have h : (twoLegGraph hl).linkingMatrix =
      !![-1, 1, 1, 0, 1; 1, -2, 0, 0, 0; 1, 0, -3, 1, 0; 0, 0, 1, -2, 0; 1, 0, 0, 0, -10] := by
    ext i j
    simp only [Graph.linkingMatrix, Matrix.of_apply, twoLegGraph, Graph.attachChain,
      SimpleGraph.sup_adj, SimpleGraph.map_adj, SimpleGraph.edge_adj, SimpleGraph.bot_adj,
      SimpleGraph.pathGraph_adj, false_and, false_or, exists_false]
    fin_cases i <;> fin_cases j <;>
      decide
  rw [h]; decide

/-- The source's picture of `T(3, 4)`: the centre `-1`, the legs `-2, -2` and `-4` and the
distinguished leaf `-12`.  The matrix annihilates `(12, 8, 4, 3, 1)`. -/
theorem twoLegGraph_torusKnot_three_four (hl : IsTorusKnotLegs 3 4 ![-2, -2] ![-4]) :
    (twoLegGraph hl).linkingMatrix =
        !![-1, 1, 0, 1, 1; 1, -2, 1, 0, 0; 0, 1, -2, 0, 0; 1, 0, 0, -4, 0; 1, 0, 0, 0, -12] ∧
      (twoLegGraph hl).linkingMatrix.mulVec ![12, 8, 4, 3, 1] = 0 := by
  have h : (twoLegGraph hl).linkingMatrix =
      !![-1, 1, 0, 1, 1; 1, -2, 1, 0, 0; 0, 1, -2, 0, 0; 1, 0, 0, -4, 0; 1, 0, 0, 0, -12] := by
    ext i j
    simp only [Graph.linkingMatrix, Matrix.of_apply, twoLegGraph, Graph.attachChain,
      SimpleGraph.sup_adj, SimpleGraph.map_adj, SimpleGraph.edge_adj, SimpleGraph.bot_adj,
      SimpleGraph.pathGraph_adj, false_and, false_or, exists_false]
    fin_cases i <;> fin_cases j <;>
      decide
  rw [h]; decide

/-- The legs of `T(2, 3)` are `-2` and `-3`; those of `T(2, 5)` are `-2` and `-3, -2`. -/
theorem isTorusKnotLegs_examples :
    IsTorusKnotLegs 2 3 ![-2] ![-3] ∧ IsTorusKnotLegs 2 5 ![-2] ![-3, -2] := by
  refine ⟨⟨by decide, by decide, 1, 1, by norm_num, ?_, ?_⟩,
    ⟨by decide, by decide, 1, 2, by norm_num, ?_, ?_⟩⟩ <;> norm_num [chainFraction, chainPair]

/-- `n + 1` copies of `-2` have the value `-(n + 2) / (n + 1)`. -/
theorem chainFraction_replicate_neg_two (n : ℕ) :
    chainFraction (List.replicate (n + 1) (-2)) = -((n + 2 : ℚ) / (n + 1)) := by
  induction n with
  | zero => norm_num [chainFraction, chainPair]
  | succ n ih =>
    have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℚ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
    have h : chainFraction (List.replicate (n + 1) (-2)) ≠ 0 := by
      rw [ih]; exact neg_ne_zero.2 (div_ne_zero h2 h1)
    rw [List.replicate_succ, chainFraction_cons _ h, ih]
    push_cast
    field_simp
    ring

/-- The source's family `T(2, 2 l + 1)`, here with `l = n + 1`: one leg is `-2`, the other has one
`-3` and then `l - 1` copies of `-2`. -/
theorem isTorusKnotLegs_two_odd (n : ℕ) :
    IsTorusKnotLegs 2 (2 * (n + 1) + 1) ![-2] (Fin.cons (-3) fun _ : Fin n => -2) := by
  refine ⟨by decide, Fin.cases (by simp) (by simp), 1, n + 1, by ring, ?_, ?_⟩
  · norm_num [chainFraction, chainPair]
  · rw [List.ofFn_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, List.ofFn_const]
    cases n with
    | zero => norm_num [chainFraction, chainPair]
    | succ n =>
      have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℚ) + 2 ≠ 0 := by positivity
      have h3 : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
      have ih := chainFraction_replicate_neg_two n
      have h : chainFraction (List.replicate (n + 1) (-2)) ≠ 0 := by
        rw [ih]; exact neg_ne_zero.2 (div_ne_zero h2 h1)
      rw [chainFraction_cons _ h, ih]
      push_cast
      field_simp
      ring

/-- The source's `T(3, 4)`: the legs are two copies of `-2`, for `-3/2`, and `-4`; the numerators
of the two fractions are not exchanged. -/
theorem isTorusKnotLegs_three_four :
    IsTorusKnotLegs 3 4 ![-2, -2] ![-4] ∧ ¬ IsTorusKnotLegs 3 4 ![-3] ![-2, -2, -2] := by
  refine ⟨⟨by decide, by decide, 2, 1, by norm_num, ?_, ?_⟩, ?_⟩
  · norm_num [chainFraction, chainPair]
  · norm_num [chainFraction, chainPair]
  · rintro ⟨-, -, α, β, h, h1, -⟩
    norm_num [chainFraction, chainPair] at h1
    have h5 : α ≤ 3 := by omega
    interval_cases α <;> first | omega | norm_num at h1

/-- Every quotient above `1` is, with its sign changed, the value of a chain of weights at most
`-2`. -/
theorem exists_chainFraction_eq (α : ℕ) : ∀ a : ℕ, 0 < α → α < a →
    ∃ (l : ℕ) (k : Fin (l + 1) → ℤ), (∀ i, k i ≤ -2) ∧
      chainFraction (List.ofFn k) = -((a : ℚ) / α) := by
  induction α using Nat.strong_induction_on with
  | _ α ih =>
    intro a hα ha
    have hα' : (α : ℚ) ≠ 0 := by positivity
    -- `a = q α - r` with `0 ≤ r < α`
    obtain ⟨q, r, hr, hq⟩ : ∃ q r : ℕ, r < α ∧ a + r = q * α := by
      refine ⟨(a + α - 1) / α, α - 1 - (a + α - 1) % α, by omega, ?_⟩
      have h1 := Nat.div_add_mod (a + α - 1) α
      have h2 := Nat.mod_lt (a + α - 1) hα
      rw [mul_comm] at h1
      omega
    have hq2 : 2 ≤ q := by
      by_contra h
      have : q * α ≤ 1 * α := Nat.mul_le_mul_right α (by omega)
      omega
    have hqc : (a : ℚ) + r = q * α := by exact_mod_cast hq
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · refine ⟨0, fun _ => -q, fun _ => by simp only; omega, ?_⟩
      simp only [List.ofFn_succ, List.ofFn_zero, chainFraction, chainPair, mul_one, sub_zero,
        Int.cast_one, div_one]
      push_cast at hqc ⊢
      field_simp
      linarith
    · obtain ⟨l, k, hk, hc⟩ := ih r hr α hr0 hr
      have hr' : (r : ℚ) ≠ 0 := by positivity
      refine ⟨l + 1, Fin.cons (-q) k,
        Fin.cases (by rw [Fin.cons_zero]; omega) (by simpa using hk), ?_⟩
      rw [List.ofFn_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [chainFraction_cons _ (by rw [hc]; exact neg_ne_zero.2 (div_ne_zero hα' hr')), hc]
      push_cast
      field_simp
      linarith

/-- Such a chain is determined by its value. -/
theorem chainFraction_injOn : ∀ l l' : List ℤ, l ≠ [] → l' ≠ [] → (∀ x ∈ l, x ≤ -2) →
    (∀ x ∈ l', x ≤ -2) → chainFraction l = chainFraction l' → l = l' := by
  have hlt : ∀ l : List ℤ, l ≠ [] → (∀ x ∈ l, x ≤ -2) → chainFraction l < -1 := by
    intro l hl h
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (mt List.length_eq_zero_iff.1 hl)
    have := chainFraction_lt_neg_one (n := n) (fun i => l.get (i.cast hn.symm))
      fun i => h _ (List.get_mem _ _)
    rwa [← List.ofFn_congr hn l.get, List.ofFn_get] at this
  -- the first weight is the integral part of the value
  have hfl : ∀ (x : ℤ) (l : List ℤ), (∀ y ∈ l, y ≤ -2) → ⌊chainFraction (x :: l)⌋ = x := by
    intro x l h
    rw [Int.floor_eq_iff]
    by_cases hl : l = []
    · subst hl; simp [chainFraction, chainPair]
    · have h1 := hlt l hl h
      have h2 : -1 < (chainFraction l)⁻¹ := by
        rw [← one_div, lt_div_iff_of_neg (by linarith)]; linarith
      have h3 : (chainFraction l)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
      rw [chainFraction_cons x (by linarith)]
      constructor <;> linarith
  intro l
  induction l with
  | nil => intro l' h; exact absurd rfl h
  | cons x l ih =>
    rintro (_ | ⟨x', l'⟩) - h' hk hk' he
    · exact absurd rfl h'
    · have h1 : ∀ y ∈ l, y ≤ -2 := fun y hy => hk y (List.mem_cons_of_mem _ hy)
      have h1' : ∀ y ∈ l', y ≤ -2 := fun y hy => hk' y (List.mem_cons_of_mem _ hy)
      have hx : x = x' := by rw [← hfl x l h1, he, hfl x' l' h1']
      subst hx
      have hv : ∀ l : List ℤ, (∀ y ∈ l, y ≤ -2) → l ≠ [] →
          chainFraction (x :: l) - x = -(chainFraction l)⁻¹ ∧ chainFraction l < -1 :=
            fun l h hl => by
        have := hlt l hl h
        rw [chainFraction_cons x (by linarith)]
        exact ⟨by ring, this⟩
      have h0 : chainFraction [x] = x := by simp [chainFraction, chainPair]
      congr 1
      rcases eq_or_ne l [] with rfl | hl <;> rcases eq_or_ne l' [] with rfl | hl'
      · rfl
      · obtain ⟨e, h2⟩ := hv l' h1' hl'
        rw [← he, h0, sub_self, eq_comm, neg_eq_zero, inv_eq_zero] at e
        linarith
      · obtain ⟨e, h2⟩ := hv l h1 hl
        rw [he, h0, sub_self, eq_comm, neg_eq_zero, inv_eq_zero] at e
        linarith
      · refine ih l' hl hl' h1 h1' ?_
        have e := (hv l h1 hl).1
        rw [he, (hv l' h1' hl').1, neg_inj, _root_.inv_inj] at e
        exact e.symm

/-- For coprime `s, t ≥ 2` there is exactly one pair of legs: the diagram of every torus knot
exists, and it is the only one with all weights of the legs at most `-2`. -/
theorem existsUnique_isTorusKnotLegs {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (h : Nat.Coprime s t) :
    ∃! p : List ℤ × List ℤ, ∃ (l₁ l₂ : ℕ) (k₁ : Fin (l₁ + 1) → ℤ) (k₂ : Fin (l₂ + 1) → ℤ),
      IsTorusKnotLegs s t k₁ k₂ ∧ p = (List.ofFn k₁, List.ofFn k₂) := by
  obtain ⟨α, β, hα, hαs, -, hβ, hβt, -, he⟩ := exists_leg_numerators hs ht h
  obtain ⟨l₁, k₁, hk₁, hc₁⟩ := exists_chainFraction_eq α s hα hαs
  obtain ⟨l₂, k₂, hk₂, hc₂⟩ := exists_chainFraction_eq β t hβ hβt
  refine ⟨_, ⟨l₁, l₂, k₁, k₂, ⟨hk₁, hk₂, α, β, he, hc₁, hc₂⟩, rfl⟩, ?_⟩
  rintro _ ⟨m₁, m₂, j₁, j₂, ⟨hj₁, hj₂, α', β', he', hd₁, hd₂⟩, rfl⟩
  -- the numerators are determined
  have hs0 : 0 < s := by omega
  have ht0 : 0 < t := by omega
  have hα' : α' < s := by nlinarith
  have e1 : α' = α := by
    have h1 : α' * t ≡ α * t [MOD s] := by
      refine (Nat.ModEq.add_right_cancel' 1 ?_)
      have h2 : α' * t + 1 + β' * s = α * t + 1 + β * s := by omega
      have h3 := congrArg (· % s) h2
      simpa [Nat.ModEq] using h3
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime h h1) hα' hαs
  have e2 : β' = β := by
    subst e1
    exact Nat.eq_of_mul_eq_mul_right hs0 (by omega)
  subst e1 e2
  have hl : ∀ {n : ℕ} (k : Fin (n + 1) → ℤ), (∀ i, k i ≤ -2) → List.ofFn k ≠ [] ∧
      ∀ x ∈ List.ofFn k, x ≤ -2 := fun k hk =>
    ⟨by simp, List.forall_mem_ofFn_iff.2 hk⟩
  exact Prod.ext
    (chainFraction_injOn _ _ (hl _ hj₁).1 (hl _ hk₁).1 (hl _ hj₁).2 (hl _ hk₁).2
      (hd₁.trans hc₁.symm))
    (chainFraction_injOn _ _ (hl _ hj₂).1 (hl _ hk₂).1 (hl _ hj₂).2 (hl _ hk₂).2
      (hd₂.trans hc₂.symm))

/-- The reversed leg `-2, -3` is not that of `T(2, 5)`, nor are the legs of `T(2, 3)` swapped. -/
theorem not_isTorusKnotLegs_examples :
    ¬ IsTorusKnotLegs 2 5 ![-2] ![-2, -3] ∧ ¬ IsTorusKnotLegs 2 3 ![-3] ![-2] := by
  constructor
  · rintro ⟨-, -, α, β, h, -, h2⟩
    norm_num [chainFraction, chainPair] at h2
    have h5 : β ≤ 5 := by omega
    interval_cases β <;> first | omega | norm_num at h2
  · rintro ⟨-, -, α, β, h, h1, -⟩
    norm_num [chainFraction, chainPair] at h1
    have h5 : α ≤ 2 := by omega
    interval_cases α <;> first | omega | norm_num at h1

/-- Legs exist only for the source's knots: `s, t ≥ 2` are coprime, and the numerators `α`, `β`
are the source's `s'`, `t'`, strictly between `0` and `s`, `t`. -/
theorem isTorusKnotLegs_domain {s t l₁ l₂ : ℕ} {k₁ : Fin (l₁ + 1) → ℤ} {k₂ : Fin (l₂ + 1) → ℤ}
    (h : IsTorusKnotLegs s t k₁ k₂) :
    2 ≤ s ∧ 2 ≤ t ∧ Nat.Coprime s t ∧
      ∃ α β : ℕ, 0 < α ∧ α < s ∧ 0 < β ∧ β < t ∧ α * t + β * s + 1 = s * t := by
  obtain ⟨hk₁, hk₂, α, β, he, hc₁, hc₂⟩ := h
  have key : ∀ {m n : ℕ} (k : Fin (n + 1) → ℤ) (γ : ℕ), (∀ i, k i ≤ -2) →
      chainFraction (List.ofFn k) = -((m : ℚ) / γ) → 0 < γ ∧ γ < m := by
    intro m n k γ hk hc
    have h1 := chainFraction_lt_neg_one k hk
    rw [hc, neg_lt_neg_iff] at h1
    rcases Nat.eq_zero_or_pos γ with rfl | hγ
    · norm_num at h1
    · rw [lt_div_iff₀ (by exact_mod_cast hγ), one_mul] at h1
      exact ⟨hγ, by exact_mod_cast h1⟩
  obtain ⟨hα, hαs⟩ := key k₁ α hk₁ hc₁
  obtain ⟨hβ, hβt⟩ := key k₂ β hk₂ hc₂
  refine ⟨by omega, by omega, ?_, α, β, hα, hαs, hβ, hβt, he⟩
  have d₁ : Nat.gcd s t ∣ α * t + β * s :=
    dvd_add ((Nat.gcd_dvd_right s t).mul_left α) ((Nat.gcd_dvd_left s t).mul_left β)
  exact Nat.dvd_one.1 ((Nat.dvd_add_right d₁).1 (he ▸ (Nat.gcd_dvd_left s t).mul_right t))

/-- **The diagrams are those of the torus knots.**  For all legs of `T(a, b)` the surgery on the
star with these legs is the 3-sphere, and the torus knot is the circle fibre over its centre: the
component of a leaf that is joined to the centre. -/
theorem isPlumbedKnot_torusKnot {a b l₁ l₂ : ℕ} {k₁ : Fin (l₁ + 1) → ℤ} {k₂ : Fin (l₂ + 1) → ℤ}
    (h : IsTorusKnotLegs a b k₁ k₂) (hab : Int.gcd (a : ℤ) (b : ℤ) = 1) :
    IsPlumbedKnot ((twoLegStar k₁ k₂).attachChain (starCentre l₁ l₂) ![0]) (Fin.last _)
      (Knot.torusKnot a b hab) := by
  obtain ⟨ha, hb, hc, -⟩ := isTorusKnotLegs_domain h
  obtain ⟨m₁, m₂, j₁, j₂, hj, -, hK⟩ := exists_isTorusKnotLegs_isPlumbedKnot ha hb hab
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj <| (existsUnique_isTorusKnotLegs ha hb hc).unique
    ⟨m₁, m₂, j₁, j₂, hj, rfl⟩ ⟨l₁, l₂, k₁, k₂, h, rfl⟩
  obtain rfl : m₁ = l₁ := by simpa using congrArg List.length e₁
  obtain rfl : m₂ = l₂ := by simpa using congrArg List.length e₂
  rwa [List.ofFn_injective e₁, List.ofFn_injective e₂] at hK

/-- Every weight of a leg is at most `-2`: `-2 = -1 - 1/1` does not make `-1, 1` a leg. -/
theorem not_isTorusKnotLegs_weights : ¬ IsTorusKnotLegs 2 3 ![-1, 1] ![-3] := by
  rintro ⟨h, -⟩
  have := h 0
  simp at this

/-- The path with weights `1, 3, 1`, whose middle vertex has degree `2`. -/
def path131 : Graph 3 := ⟨SimpleGraph.pathGraph 3, ![1, 3, 1]⟩

/-- Only vertices of degree at least `3` count: the path `1, 3, 1` is weakly negative definite,
although the inverse of its linking matrix is `1` at the middle vertex. -/
theorem isWeaklyNegativeDefinite_path131 : path131.IsWeaklyNegativeDefinite := by
  refine ⟨?_, fun x hx hx0 => ?_⟩
  · have h : path131.linkingMatrix = !![1, 1, 0; 1, 3, 1; 0, 1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Graph.linkingMatrix, path131, SimpleGraph.pathGraph_adj]
    rw [h]; decide
  · refine absurd (funext fun v => hx v ?_) hx0
    refine lt_of_le_of_lt (le_trans (Set.ncard_le_ncard (t := {v}ᶜ) (fun j hj => ?_)) ?_)
      (Nat.lt_succ_self 2)
    · exact ((path131.graph.mem_neighborSet _ _).1 hj).ne'
    · rw [Set.ncard_compl]; simp

/-- A weight `-1` is not allowed in a leg, also among negative weights:
`-1, -1, -1, -2` has the value `-2` and is the leg of no torus knot. -/
theorem not_isTorusKnotLegs_neg_one :
    chainFraction [-1, -1, -1, -2] = -2 ∧
      ¬ IsTorusKnotLegs 2 3 ![-1, -1, -1, -2] ![-3] ∧
      ¬ IsTorusKnotLegs 3 2 ![-3] ![-1, -1, -1, -2] := by
  refine ⟨by norm_num [chainFraction, chainPair], ?_, ?_⟩
  · rintro ⟨h, -⟩
    have := h 0
    simp at this
  · rintro ⟨-, h, -⟩
    have := h 0
    simp at this

/-- The shift does not depend on the solution of `M x = e_v` that is used, also for singular `M`. -/
theorem seifertCoefficient_eq_of_mulVec {s : ℕ} (Γ : Graph s) (v : Fin s) {n : ℕ}
    (k : Fin (n + 1) → ℤ) (hk : (chainPair (List.ofFn k)).2 ≠ 0) (x : Fin s → ℚ)
    (hx : (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)).mulVec x = Pi.single v 1) :
    Γ.seifertCoefficient v k = ((chainFraction (List.ofFn k) - x v : ℚ) : WithTop ℚ) :=
  Γ.seifertCoefficient_eq_of_mulVec_eq_single hk hx

/-- The source's pictures: the blackboard and Seifert framings of the fibre differ by `-1`
meridian at the point `-1` and by `-6` at the centre of the trefoil's graph. -/
theorem isSeifertFraming_examples (m : ℚ) :
    ((point (-1)).IsSeifertFraming 0 m ↔ m = -1) ∧
      (trefoilGraph.IsSeifertFraming 0 m ↔ m = -6) := by
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · refine h.unique _ ((Graph.isSeifertFraming_iff _).2 ⟨fun _ => -1, ?_, rfl⟩)
    funext i; fin_cases i; simp [linkingMatrix_point, Matrix.mulVec, dotProduct]
  · rintro rfl
    refine (Graph.isSeifertFraming_iff _).2 ⟨fun _ => -1, ?_, rfl⟩
    funext i; fin_cases i; simp [linkingMatrix_point, Matrix.mulVec, dotProduct]
  · refine h.unique _ ((Graph.isSeifertFraming_iff _).2 ⟨![-6, -3, -2], ?_, rfl⟩)
    rw [linkingMatrix_trefoil]; funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · rintro rfl
    refine (Graph.isSeifertFraming_iff _).2 ⟨![-6, -3, -2], ?_, rfl⟩
    rw [linkingMatrix_trefoil]; funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- Over a point of weight `0`, whose surgery is `S² × S¹`, the fibre is not null-homologous and
has no rational Seifert framing. -/
theorem not_isSeifertFraming_point_zero (m : ℚ) : ¬ (point 0).IsSeifertFraming 0 m := fun h => by
  obtain ⟨x, hx, -⟩ := (Graph.isSeifertFraming_iff _).1 h
  have := congrFun hx 0
  simp [linkingMatrix_point, Matrix.mulVec, dotProduct] at this

/-- The two points `0` and `-1` without an edge. -/
def pointsZeroNegOne : Graph 2 := ⟨⊥, ![0, -1]⟩

/-- The Seifert longitude of a fibre is unique, for any graph, so the shift read from it is
determined. -/
theorem subsingleton_setOf_isSeifertFraming {s : ℕ} (Γ : Graph s) (v : Fin s) :
    {m : ℚ | Γ.IsSeifertFraming v m}.Subsingleton :=
  fun _ hm _ hm' => Graph.IsSeifertFraming.unique Γ hm hm'

/-- With singular linking matrix the fibre over the point `-1` still has a Seifert framing, and
the chain `p - 1` is `p` surgery; the fibre over the point `0` has none. -/
theorem seifertCoefficient_singular (p : ℤ) :
    pointsZeroNegOne.linkingMatrix.det = 0 ∧
      pointsZeroNegOne.seifertCoefficient 1 ![p - 1] = ((p : ℚ) : WithTop ℚ) ∧
      pointsZeroNegOne.seifertCoefficient 0 ![p] = ⊤ := by
  have h : pointsZeroNegOne.linkingMatrix = !![0, 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Graph.linkingMatrix, pointsZeroNegOne]
  refine ⟨by rw [h]; simp [Matrix.det_fin_two], ?_, ?_⟩
  · rw [seifertCoefficient_eq_of_mulVec _ _ _ (by simp [chainPair]) ![0, -1] (by
      rw [h]; funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])]
    simp [chainFraction, chainPair]
  · rw [Graph.seifertCoefficient, dif_neg]
    rintro ⟨-, m, hm, -⟩
    obtain ⟨x, hx, -⟩ := (Graph.isSeifertFraming_iff _).1 hm
    have := congrFun hx 0
    simp [h, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this

/-- A longer chain: `-7, -2` at the point `-1` is `-13/2 + 1 = -11/2` surgery on the unknot. -/
theorem seifertCoefficient_point_chain :
    (point (-1)).seifertCoefficient 0 ![-7, -2] = ((-11 / 2 : ℚ) : WithTop ℚ) := by
  rw [seifertCoefficient_eq_of_mulVec _ _ _ (by simp [chainPair]) (fun _ => -1) (by
    funext i; fin_cases i; simp [linkingMatrix_point, Matrix.mulVec, dotProduct])]
  norm_num [chainFraction, chainPair]

/-- A fibre has at most one Seifert framing coefficient, and it has one whenever the linking
matrix is invertible. -/
theorem existsUnique_isSeifertFraming {s : ℕ} (Γ : Graph s) (v : Fin s)
    (hM : Γ.linkingMatrix.det ≠ 0) : ∃! m : ℚ, Γ.IsSeifertFraming v m := by
  set M : Matrix (Fin s) (Fin s) ℚ := Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)
  have hu : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, show M.det = ((Γ.linkingMatrix.det : ℤ) : ℚ) from
      ((Int.castRingHom ℚ).map_det Γ.linkingMatrix).symm]
    exact Int.cast_ne_zero.2 hM
  refine ⟨M⁻¹.mulVec (Pi.single v 1) v, (Graph.isSeifertFraming_iff _).2 ⟨_, ?_, rfl⟩,
    fun m' h' => h'.unique _ ((Graph.isSeifertFraming_iff _).2 ⟨_, ?_, rfl⟩)⟩ <;>
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

/-- The graph longitude of a leaf of weight `m₀` differs from the Seifert longitude by
`m₀ - m_SF` meridians: gluing the chain `k` to it is the surgery `p / r + m₀ - m_SF`. -/
theorem seifertCoefficient_graphLongitude {s : ℕ} (Γ : Graph s) (v : Fin s) {n : ℕ}
    (k : Fin (n + 1) → ℤ) (hk : (chainPair (List.ofFn k)).2 ≠ 0) (m₀ : ℤ) (m : ℚ)
    (hm : Γ.IsSeifertFraming v m) :
    Γ.seifertCoefficient v (Function.update k 0 (k 0 + m₀)) =
      ((chainFraction (List.ofFn k) + m₀ - m : ℚ) : WithTop ℚ) := by
  obtain ⟨x, hx, rfl⟩ := (Graph.isSeifertFraming_iff _).1 hm
  have hl : List.ofFn (Function.update k 0 (k 0 + m₀)) =
      (k 0 + m₀) :: List.ofFn fun i : Fin n => k i.succ := by
    simp [List.ofFn_succ, Fin.succ_ne_zero]
  have hl₀ : List.ofFn k = k 0 :: List.ofFn fun i : Fin n => k i.succ := List.ofFn_succ
  have hk' : (chainPair (List.ofFn fun i : Fin n => k i.succ)).1 ≠ 0 := by
    simpa [hl₀, chainPair] using hk
  rw [seifertCoefficient_eq_of_mulVec _ _ _ (by simpa [hl, chainPair] using hk') x hx, hl, hl₀]
  congr 1
  simp only [chainFraction, chainPair]
  push_cast
  have h0 : ((chainPair (List.ofFn fun i : Fin n => k i.succ)).1 : ℚ) ≠ 0 :=
    Int.cast_ne_zero.2 hk'
  field_simp
  ring

/-- A chain has values, the denominator on its first vertex, that are carried to the numerator on
the first row and to zero on the others. -/
theorem exists_chainRow_eq_single {n : ℕ} (k : Fin (n + 1) → ℤ) :
    ∃ y : Fin (n + 1) → ℚ, y 0 = (chainPair (List.ofFn k)).2 ∧
      ∀ x : ℚ, chainRow k x y 0 = (chainPair (List.ofFn k)).1 + x ∧
        ∀ j, j ≠ 0 → chainRow k x y j = 0 := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, by simp [chainPair], fun x => ⟨?_, fun j hj =>
      absurd (Fin.fin_one_eq_zero j) hj⟩⟩
    rw [chainRow, show (0 : Fin 1).succ = Fin.last 1 from rfl, Fin.snoc_last,
      Fin.castSucc_zero, Fin.cons_zero]
    simp [chainPair]
  | succ n ih =>
    obtain ⟨z, hz0, hz⟩ := ih (Fin.tail k)
    set P : ℚ := ((chainPair (List.ofFn (Fin.tail k))).1 : ℚ)
    have hl : List.ofFn k = k 0 :: List.ofFn (Fin.tail k) := List.ofFn_succ
    refine ⟨Fin.cons P (-z), by rw [Fin.cons_zero, hl]; rfl, fun x => ⟨?_, fun j hj => ?_⟩⟩
    · rw [chainRow_zero_succ, show (Fin.cons P (-z) : Fin (n + 2) → ℚ) 1 = -z 0 from rfl,
        Fin.cons_zero, hz0, hl]
      simp [chainPair, P]
      ring
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
      rw [chainRow_succ, Fin.tail_cons, Fin.cons_zero, ← neg_neg P, chainRow_neg]
      by_cases hi : i = 0
      · rw [hi, (hz (-P)).1, add_neg_cancel, neg_zero]
      · rw [(hz (-P)).2 i hi, neg_zero]

/-- The chain is glued to `Γ`: where the coefficient is `0`, the surgery along the Seifert
longitude, the surgered manifold is no rational homology sphere, so the tree with the chain has a
singular linking matrix. -/
theorem det_attachChain_eq_zero_of_seifertCoefficient_eq_zero {s : ℕ} (Γ : Graph s) (v : Fin s)
    {n : ℕ} (k : Fin (n + 1) → ℤ) (hM : Γ.linkingMatrix.det ≠ 0)
    (h : Γ.seifertCoefficient v k = ((0 : ℚ) : WithTop ℚ)) :
    (Γ.attachChain v k).linkingMatrix.det = 0 := by
  classical
  obtain ⟨m, hm, -⟩ := existsUnique_isSeifertFraming Γ v hM
  obtain ⟨x, hx, rfl⟩ := (Graph.isSeifertFraming_iff _).1 hm
  have hr : (chainPair (List.ofFn k)).2 ≠ 0 := fun h0 => by
    rw [Graph.seifertCoefficient, dif_neg (fun hh => hh.1 h0)] at h
    exact WithTop.top_ne_coe h
  rw [seifertCoefficient_eq_of_mulVec _ _ _ hr x hx, WithTop.coe_eq_coe, chainFraction,
    sub_eq_zero, div_eq_iff (Int.cast_ne_zero.2 hr)] at h
  obtain ⟨y, hy0, hy⟩ := exists_chainRow_eq_single k
  set c : ℚ := ((chainPair (List.ofFn k)).2 : ℚ)
  set w : Fin (s + (n + 1)) → ℚ := Fin.append ((-c) • x) y
  have hw : ((Γ.attachChain v k).linkingMatrix.map (Int.cast : ℤ → ℚ)).mulVec w = 0 := by
    funext i
    induction i using Fin.addCases with
    | left i =>
      rw [Graph.linkingMatrix_attachChain_mulVec_castAdd, Matrix.mulVec_smul, hx, hy0]
      by_cases hi : i = v
      · simp [hi, c]
      · simp [hi]
    | right j =>
      rw [Graph.linkingMatrix_attachChain_mulVec_natAdd]
      by_cases hj : j = 0
      · rw [hj, (hy _).1, h]
        simp [c]
        ring
      · rw [(hy _).2 j hj]
        rfl
  have hw0 : w ≠ 0 := fun h0 => by
    have h1 := congrFun h0 (Fin.natAdd s 0)
    rw [show w (Fin.natAdd s 0) = y 0 from Fin.append_right _ _ 0, hy0] at h1
    exact hr (Int.cast_eq_zero.1 h1)
  have h1 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hw0, hw⟩
  rw [show ((Γ.attachChain v k).linkingMatrix.map (Int.cast : ℤ → ℚ)).det =
    (((Γ.attachChain v k).linkingMatrix.det : ℤ) : ℚ) from
      ((Int.castRingHom ℚ).map_det _).symm] at h1
  exact Int.cast_eq_zero.1 h1

/-- For the legs of `T(a, b)` the source's diagram is the star with centre `-1` with the leaf
`-a b` at the centre, the star is negative definite, and the graph framing of that leaf is the
Seifert framing: the leaf is surgery with coefficient `0`. -/
theorem twoLegGraph_torusKnot {a b l₁ l₂ : ℕ} (ha : 0 < a) (hb : 0 < b)
    {k₁ : Fin (l₁ + 1) → ℤ} {k₂ : Fin (l₂ + 1) → ℤ} (h : IsTorusKnotLegs a b k₁ k₂) :
    twoLegGraph h =
        (twoLegStar k₁ k₂).attachChain (starCentre l₁ l₂) ![-((a : ℤ) * b)] ∧
      (twoLegStar k₁ k₂).IsNegativeDefinite ∧
      (twoLegStar k₁ k₂).seifertCoefficient (starCentre l₁ l₂) ![-((a : ℤ) * b)] =
        ((0 : ℚ) : WithTop ℚ) := by
  obtain ⟨hk₁, hk₂, α, β, he, hc₁, hc₂⟩ := h
  refine ⟨rfl, isNegativeDefinite_twoLegStar k₁ k₂ ha hb he hk₁ hk₂ hc₁ hc₂, ?_⟩
  have hx : (0 : ℚ) < a * b := by positivity
  obtain ⟨y₁, -, hr₁, hf₁⟩ := exists_chainRow_eq_zero k₁ hk₁ _ hx
  obtain ⟨y₂, -, hr₂, hf₂⟩ := exists_chainRow_eq_zero k₂ hk₂ _ hx
  set z : Fin (1 + (l₁ + 1) + (l₂ + 1)) → ℚ :=
    Fin.append (Fin.append (fun _ => (a : ℚ) * b) y₁) y₂
  have hM : ∀ i, ((twoLegStar k₁ k₂).linkingMatrix.map (Int.cast : ℤ → ℚ)).mulVec z i =
      if i = starCentre l₁ l₂ then -1 else 0 := by
    intro i
    induction i using Fin.addCases with
    | left i =>
      simp only [z, twoLegStar, Graph.linkingMatrix_attachChain_mulVec_castAdd, starCentre,
        Fin.castAdd_inj]
      induction i using Fin.addCases with
      | left i =>
        obtain rfl := Fin.fin_one_eq_zero i
        have h1 : ((((⟨⊥, fun _ => -1⟩ : Graph 1).linkingMatrix.map
            (Int.cast : ℤ → ℚ))).mulVec fun _ => (a : ℚ) * b) 0 = -((a : ℚ) * b) := by
          simp [Graph.linkingMatrix, Matrix.mulVec, dotProduct]
        rw [Graph.linkingMatrix_attachChain_mulVec_castAdd, h1, hf₁, hf₂, hc₁, hc₂, if_pos rfl,
          if_pos rfl, if_pos rfl, neg_div_neg_eq, neg_div_neg_eq, div_div_eq_mul_div,
          div_div_eq_mul_div]
        have he' : (α : ℚ) * b + β * a + 1 = a * b := by exact_mod_cast he
        field_simp
        linarith
      | right i =>
        rw [Graph.linkingMatrix_attachChain_mulVec_natAdd, hr₁,
          if_neg (Graph.castAdd_ne_natAdd _ _).symm,
          if_neg (Graph.castAdd_ne_natAdd _ _).symm, add_zero]
    | right i =>
      simp only [z, twoLegStar, Graph.linkingMatrix_attachChain_mulVec_natAdd, Fin.append_left,
        starCentre]
      rw [hr₂, if_neg (Graph.castAdd_ne_natAdd _ _).symm]
  rw [seifertCoefficient_eq_of_mulVec _ _ _ (by simp [chainPair]) (-z) (funext fun i => by
    rw [Matrix.mulVec_neg, Pi.neg_apply, hM, Pi.single_apply]
    split_ifs <;> simp)]
  simp [z, starCentre, chainFraction, chainPair]

/-- The source's remark on the framing matrix of a torus knot: it has one eigenvalue `0` and the
others are negative.  The quadratic form vanishes on a line, spanned by a vector that the matrix
annihilates, and is negative outside it. -/
theorem twoLegGraph_semidefinite {a b l₁ l₂ : ℕ} (ha : 0 < a) (hb : 0 < b)
    {k₁ : Fin (l₁ + 1) → ℤ} {k₂ : Fin (l₂ + 1) → ℤ} (h : IsTorusKnotLegs a b k₁ k₂) :
    ∃ z, z ≠ 0 ∧ ((twoLegGraph h).linkingMatrix.map (Int.cast : ℤ → ℚ)).mulVec z = 0 ∧
      ∀ x, (∀ c : ℚ, x ≠ c • z) →
        x ⬝ᵥ ((twoLegGraph h).linkingMatrix.map (Int.cast : ℤ → ℚ)).mulVec x < 0 := by
  obtain ⟨he, hneg, hcoeff⟩ := twoLegGraph_torusKnot ha hb h
  rw [he]
  clear he
  generalize twoLegStar k₁ k₂ = Γ at hneg hcoeff ⊢
  generalize starCentre l₁ l₂ = v at hcoeff ⊢
  generalize -((a : ℤ) * b) = m at hcoeff ⊢
  set A : Matrix _ _ ℚ := Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) with hA
  have hpos : (-A).PosDef := hneg
  have hdet : Γ.linkingMatrix.det ≠ 0 := fun h0 => by
    have h1 : A.det = 0 := by
      rw [hA, show A.det = ((Γ.linkingMatrix.det : ℤ) : ℚ) from
        ((Int.castRingHom ℚ).map_det Γ.linkingMatrix).symm, h0, Int.cast_zero]
    obtain ⟨x, hx, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
    have h2 := hpos.dotProduct_mulVec_pos hx
    rw [Matrix.neg_mulVec, hx0, neg_zero, dotProduct_zero] at h2
    exact h2.false
  obtain ⟨_, hm, -⟩ := existsUnique_isSeifertFraming Γ v hdet
  obtain ⟨x₀, hx₀, rfl⟩ := (Graph.isSeifertFraming_iff _).1 hm
  have hxm : x₀ v = m := by
    rw [seifertCoefficient_eq_of_mulVec _ _ _ (by simp [chainPair]) x₀ hx₀,
      WithTop.coe_eq_coe] at hcoeff
    simp [chainFraction, chainPair] at hcoeff
    linarith
  have hsymm : ∀ x y, x ⬝ᵥ A.mulVec y = y ⬝ᵥ A.mulVec x := fun x y => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, ← Matrix.transpose_map,
      Γ.linkingMatrix_transpose, dotProduct_comm]
  have hrow : ∀ x c : ℚ, chainRow ![m] x (fun _ => c) 0 = m * c + x := fun x c => by
    rw [chainRow, show (0 : Fin 1).succ = Fin.last 1 from rfl, Fin.snoc_last, Fin.castSucc_zero,
      Fin.cons_zero]
    simp
  refine ⟨Fin.append x₀ fun _ => -1, fun h0 => ?_, ?_, fun x hx => ?_⟩
  · have := congrFun h0 (Fin.natAdd _ 0)
    rw [Fin.append_right] at this
    norm_num at this
  · funext i
    induction i using Fin.addCases with
    | left i =>
      rw [Graph.linkingMatrix_attachChain_mulVec_castAdd, hx₀, Pi.single_apply]
      split_ifs <;> simp
    | right j =>
      obtain rfl := Fin.fin_one_eq_zero j
      rw [Graph.linkingMatrix_attachChain_mulVec_natAdd, hrow, hxm]
      simp
  · obtain ⟨y, c, rfl⟩ : ∃ (y : Fin _ → ℚ) (c : ℚ), x = Fin.append y fun _ : Fin 1 => c :=
      ⟨fun i => x (Fin.castAdd 1 i), x (Fin.natAdd _ 0), by
        conv_lhs => rw [← Fin.append_castAdd_natAdd (f := x)]
        congr 1
        funext j
        rw [Fin.fin_one_eq_zero j]⟩
    have hne : y + c • x₀ ≠ 0 := fun h0 => hx (-c) (by
      funext i
      induction i using Fin.addCases with
      | left i =>
        have := congrFun h0 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul]
        linarith
      | right j => simp)
    have h1 := hpos.dotProduct_mulVec_pos hne
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_add, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, hsymm x₀ y, hA, hx₀, dotProduct_single, dotProduct_single,
      hxm] at h1
    have h2 : (Fin.append y fun _ : Fin 1 => c) ⬝ᵥ
        ((Γ.attachChain v ![m]).linkingMatrix.map (Int.cast : ℤ → ℚ)).mulVec
          (Fin.append y fun _ => c) = y ⬝ᵥ A.mulVec y + 2 * c * y v + m * c ^ 2 := by
      rw [dotProduct, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Graph.linkingMatrix_attachChain_mulVec_castAdd,
        Graph.linkingMatrix_attachChain_mulVec_natAdd, Fin.sum_univ_one, mul_add,
        Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [show (0 : Fin (0 + 1)) = (0 : Fin 1) from rfl, hrow]
      simp only [dotProduct, hA]
      ring
    rw [h2]
    simp only [smul_eq_mul, mul_one] at h1
    rw [hA]
    linarith

/-- The relation `m + δ = M u` of the source, for `u = (1, …, 1)`: each row of the linking matrix
sums to the weight plus the degree of its vertex. -/
theorem weight_add_degree {s : ℕ} (Γ : Graph s) (v : Fin s) :
    Γ.weight v + Γ.degree v = (Γ.linkingMatrix.mulVec 1) v := by
  classical
  have h : ∀ j, Γ.linkingMatrix v j =
      (if v = j then Γ.weight v else 0) + if Γ.graph.Adj v j then 1 else 0 := fun j => by
    by_cases hvj : v = j
    · subst hvj; simp [Graph.linkingMatrix]
    · simp [Graph.linkingMatrix, hvj]
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, h, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_boole]
  rw [Graph.degree, Set.ncard_eq_toFinset_card']
  congr 2
  exact congrArg Finset.card (by ext j; simp)

/-- The source's identification of spinᶜ structures with the first homology `ℤˢ / M ℤˢ`, after the
choice of a label `a₀`: the class of `a` goes to that of `(a - a₀) / 2`. -/
theorem exists_equiv_coker {s : ℕ} (Γ : Graph s) {a₀ : Fin s → ℤ} (h₀ : Γ.IsSpinCLabel a₀) :
    ∃ e : ((Fin s → ℤ) ⧸ LinearMap.range Γ.linkingMatrix.mulVecLin) ≃
        Quot fun a b : {a // Γ.IsSpinCLabel a} => Γ.SameSpinCLabel a b,
      ∀ a x, a.1 = a₀ + 2 • x → e (Submodule.Quotient.mk x) = Quot.mk _ a := by
  -- the labels are the vectors `a₀ + 2 x`
  let e : (Fin s → ℤ) ≃ {a // Γ.IsSpinCLabel a} :=
    { toFun x := ⟨fun v => a₀ v + 2 * x v, fun v => by
        have : a₀ v % 2 = _ := h₀ v
        show (a₀ v + 2 * x v) % 2 = _
        omega⟩
      invFun a v := (a.1 v - a₀ v) / 2
      left_inv x := funext fun v => by simp
      right_inv a := Subtype.ext (funext fun v => by
        have h1 := a.2 v
        have h2 := h₀ v
        rw [Int.ModEq] at h1 h2
        simp only
        omega) }
  have hr : ∀ x y, (LinearMap.range Γ.linkingMatrix.mulVecLin).quotientRel x y ↔
      Γ.SameSpinCLabel (e x) (e y) := by
    intro x y
    rw [Submodule.quotientRel_def, ← neg_mem_iff, neg_sub, LinearMap.mem_range]
    refine exists_congr fun n => ?_
    rw [show (e y : Fin s → ℤ) - e x = 2 • (y - x) by ext; simp [e]; ring,
      (smul_right_injective (Fin s → ℤ) two_ne_zero).eq_iff, eq_comm, Matrix.mulVecLin_apply]
  exact ⟨Quot.congr e hr, fun a x h => congrArg (Quot.mk _) (Subtype.ext (h.trans (by
    ext; simp [e])).symm)⟩

/-- For an invertible linking matrix there are `|det M|` spinᶜ structures, as many as elements
of the first homology. -/
theorem card_spinCLabels {s : ℕ} (Γ : Graph s) (h : Γ.linkingMatrix.det ≠ 0) :
    Nat.card (Quot fun a b : {a // Γ.IsSpinCLabel a} => Γ.SameSpinCLabel a b) =
      Γ.linkingMatrix.det.natAbs := by
  obtain ⟨e, -⟩ := exists_equiv_coker Γ (isSpinCLabel_degree_neg Γ).1
  rw [← Nat.card_congr e, ← LinearMap.det_toLin', Matrix.toLin'_apply']
  exact (Submodule.natAbs_det_equiv _
    (LinearEquiv.ofInjective _ (Matrix.mulVec_injective_of_det_ne_zero h))).symm

/-- The source's map `φ`: subtracting the row sums `M u` takes the characteristic vectors, which
have the parity of the weights, to the labels, which have the parity of the degrees. -/
theorem isSpinCLabel_sub_rowSum_iff {s : ℕ} (Γ : Graph s) (l : Fin s → ℤ) :
    Γ.IsSpinCLabel (l - Γ.linkingMatrix.mulVec 1) ↔ ∀ v, l v ≡ Γ.weight v [ZMOD 2] := by
  refine forall_congr' fun v => ?_
  rw [Pi.sub_apply, ← weight_add_degree, Int.ModEq, Int.ModEq]
  omega

/-- The source's `φ` identifies the spinᶜ structures of the boundary, which are the characteristic
vectors `K` of the plumbed 4-manifold up to `2 M ℤˢ`, with the classes of labels, by
`K ↦ K - M u`.  Conjugation, `K ↦ -K`, becomes the sign change of labels. -/
theorem exists_equiv_characteristic {s : ℕ} (Γ : Graph s) :
    ∃ φ : Quotient (Checks.SpinCLabels.structureSetoid Γ) ≃
        Quotient (Checks.SpinCLabels.labelSetoid Γ),
      (∀ K a, φ (Quotient.mk _ K) = Quotient.mk _ a ↔
        Γ.SameSpinCLabel (K.1 - Γ.linkingMatrix.mulVec 1) a.1) ∧
      ∀ x a b, φ x = Quotient.mk _ a → φ (Checks.SpinCLabels.conj Γ x) = Quotient.mk _ b →
        Γ.SameSpinCLabel (-a.1) b.1 :=
  ⟨Checks.SpinCLabels.structureEquiv Γ, fun _ _ => Quotient.eq,
    fun x _ _ => Checks.SpinCLabels.structureEquiv_conj Γ x⟩

/-- The blow-up of the edge between `v` and `w`, a Neumann move: a new vertex of weight `-1` between
them, whose weights drop by one. -/
def blowUp {s : ℕ} (Γ : Graph s) (v w : Fin s) : Graph (s + 1) where
  graph := (Γ.graph.deleteEdges {s(v, w)}).map Fin.castSuccEmb ⊔
    SimpleGraph.edge v.castSucc (Fin.last s) ⊔ SimpleGraph.edge w.castSucc (Fin.last s)
  weight := Fin.snoc (fun i => Γ.weight i - if i = v ∨ i = w then 1 else 0) (-1)

/-- The edges of the blow-up. -/
theorem adj_blowUp {s : ℕ} (Γ : Graph s) (v w i j : Fin s) :
    ((blowUp Γ v w).graph.Adj i.castSucc j.castSucc ↔ Γ.graph.Adj i j ∧ s(i, j) ≠ s(v, w)) ∧
      ((blowUp Γ v w).graph.Adj i.castSucc (Fin.last s) ↔ i = v ∨ i = w) := by
  have hl : ∀ i : Fin s, i.castSucc ≠ Fin.last s := Fin.castSucc_ne_last
  have hm : ∀ x y : Fin (s + 1), ((Γ.graph.deleteEdges {s(v, w)}).map Fin.castSuccEmb).Adj x y ↔
      ∃ i j : Fin s, (Γ.graph.Adj i j ∧ s(i, j) ≠ s(v, w)) ∧ i.castSucc = x ∧ j.castSucc = y := by
    intro x y
    rw [SimpleGraph.map_adj]
    simp [SimpleGraph.deleteEdges_adj]
  rw [blowUp, SimpleGraph.sup_adj, SimpleGraph.sup_adj, SimpleGraph.sup_adj, SimpleGraph.sup_adj,
    hm, hm]
  simp only [SimpleGraph.edge_adj, hl, (hl _).symm, and_false, false_and, or_false,
    Fin.castSucc_inj, exists_eq_right_right, exists_false]
  simp [hl]

/-- The linking matrix of the blow-up: with the new vertex last it is
`M - (e_v + e_w) (e_v + e_w)ᵀ`, bordered by `e_v + e_w` and `-1`. -/
theorem linkingMatrix_blowUp_mulVec {s : ℕ} (Γ : Graph s) {v w : Fin s} (h : Γ.graph.Adj v w)
    (n : Fin s → ℤ) (c : ℤ) :
    (blowUp Γ v w).linkingMatrix.mulVec (Fin.snoc n c) =
      Fin.snoc (fun i => Γ.linkingMatrix.mulVec n i +
        if i = v ∨ i = w then c - n v - n w else 0) (n v + n w - c) := by
  classical
  have hvw : v ≠ w := h.ne
  have hor : ∀ i : Fin s, (if i = v ∨ i = w then 1 else 0 : ℤ) =
      (if i = v then 1 else 0) + if i = w then 1 else 0 := fun i => by
    by_cases h1 : i = v
    · subst h1; simp [hvw]
    · simp [h1]
  have hcc : ∀ i j : Fin s, (blowUp Γ v w).linkingMatrix i.castSucc j.castSucc =
      Γ.linkingMatrix i j - if i = v ∨ i = w then (if j = v then 1 else 0) + if j = w then 1 else 0
        else 0 := by
    intro i j
    have hw : (blowUp Γ v w).weight i.castSucc = Γ.weight i - if i = v ∨ i = w then 1 else 0 := by
      simp [blowUp]
    simp only [Graph.linkingMatrix, Matrix.of_apply, (adj_blowUp Γ v w i j).1, Fin.castSucc_inj, hw]
    by_cases hij : i = j
    · subst hij
      by_cases h1 : i = v
      · subst h1; simp [hvw]
      · by_cases h2 : i = w <;> simp [h1, h2, hvw.symm]
    · by_cases h1 : i = v
      · subst h1
        by_cases h2 : j = w
        · subst h2; simp [hij, h, Ne.symm hij]
        · simp [hij, h2, Ne.symm hij]
      · by_cases h2 : i = w
        · subst h2
          by_cases h3 : j = v
          · subst h3; simp [hij, h.symm, Sym2.eq_swap, Ne.symm hij]
          · simp [hij, h1, h3, Ne.symm hij]
        · simp [hij, h1, h2]
  have hcl : ∀ i : Fin s, (blowUp Γ v w).linkingMatrix i.castSucc (Fin.last s) =
      if i = v ∨ i = w then 1 else 0 := by
    intro i
    simp [Graph.linkingMatrix, (adj_blowUp Γ v w i i).2]
  have hlc : ∀ i : Fin s, (blowUp Γ v w).linkingMatrix (Fin.last s) i.castSucc =
      if i = v ∨ i = w then 1 else 0 := by
    intro i
    simp [Graph.linkingMatrix, SimpleGraph.adj_comm _ (Fin.last s), (adj_blowUp Γ v w i i).2,
      (Fin.castSucc_ne_last i).symm]
  have hll : (blowUp Γ v w).linkingMatrix (Fin.last s) (Fin.last s) = -1 := by
    simp [Graph.linkingMatrix, blowUp]
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp only [hlc, hll, Fin.snoc_castSucc, Fin.snoc_last, hor, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  | cast i =>
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp only [hcc, hcl, Fin.snoc_castSucc, Fin.snoc_last, Matrix.mulVec, dotProduct, sub_mul,
      Finset.sum_sub_distrib]
    split_ifs
    · simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      ring
    · simp

/-- The degrees of the blow-up: they do not change at the old vertices. -/
theorem degree_blowUp {s : ℕ} (Γ : Graph s) {v w : Fin s} (h : Γ.graph.Adj v w) :
    (∀ i : Fin s, (blowUp Γ v w).degree i.castSucc = Γ.degree i) ∧
      (blowUp Γ v w).degree (Fin.last s) = 2 := by
  have h1 : (1 : Fin (s + 1) → ℤ) = Fin.snoc (1 : Fin s → ℤ) 1 := by
    funext i
    induction i using Fin.lastCases <;> simp
  constructor
  · intro i
    have h2 := weight_add_degree (blowUp Γ v w) i.castSucc
    rw [h1, linkingMatrix_blowUp_mulVec Γ h, Fin.snoc_castSucc, ← weight_add_degree] at h2
    have h3 : (blowUp Γ v w).weight i.castSucc = Γ.weight i - if i = v ∨ i = w then 1 else 0 := by
      simp [blowUp]
    rw [h3] at h2
    split_ifs at h2 <;> simp at h2 <;> omega
  · have h2 := weight_add_degree (blowUp Γ v w) (Fin.last s)
    rw [h1, linkingMatrix_blowUp_mulVec Γ h, Fin.snoc_last] at h2
    have h3 : (blowUp Γ v w).weight (Fin.last s) = -1 := by simp [blowUp]
    rw [h3] at h2
    simp at h2
    omega

/-- The source's invariance of the labels under this Neumann move: giving the new vertex the entry
`0` is a bijection from the spinᶜ structures before the move to those after it. -/
theorem spinCLabels_blowUp {s : ℕ} (Γ : Graph s) {v w : Fin s} (h : Γ.graph.Adj v w) :
    (∀ a : Fin s → ℤ, (blowUp Γ v w).IsSpinCLabel (Fin.snoc a 0) ↔ Γ.IsSpinCLabel a) ∧
      (∀ a a' : Fin s → ℤ, (blowUp Γ v w).SameSpinCLabel (Fin.snoc a 0) (Fin.snoc a' 0) ↔
        Γ.SameSpinCLabel a a') ∧
      ∀ b, (blowUp Γ v w).IsSpinCLabel b →
        ∃ a : Fin s → ℤ, (blowUp Γ v w).SameSpinCLabel (Fin.snoc a 0) b := by
  refine ⟨fun a => ?_, fun a a' => ?_, fun b hb => ?_⟩
  · rw [Graph.IsSpinCLabel, Fin.forall_fin_succ', Graph.IsSpinCLabel]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, (degree_blowUp Γ h).1, (degree_blowUp Γ h).2]
    exact and_iff_left (by decide)
  · constructor
    · rintro ⟨n, hn⟩
      refine ⟨Fin.init n, funext fun i => ?_⟩
      rw [← Fin.snoc_init_self n, linkingMatrix_blowUp_mulVec Γ h] at hn
      have h1 := congrFun hn i.castSucc
      have h2 := congrFun hn (Fin.last s)
      simp only [Pi.sub_apply, Pi.smul_apply, Fin.snoc_castSucc, Fin.snoc_last, sub_zero,
        nsmul_eq_mul] at h1 h2 ⊢
      push_cast at h1 h2 ⊢
      have h3 : n (Fin.last s) = Fin.init n v + Fin.init n w := by linarith
      rw [h1, h3]
      split_ifs <;> ring
    · rintro ⟨n, hn⟩
      refine ⟨Fin.snoc n (n v + n w), funext fun i => ?_⟩
      rw [linkingMatrix_blowUp_mulVec Γ h]
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simpa using congrFun hn i
  · obtain ⟨m, hm⟩ := (hb (Fin.last s)).symm.dvd
    rw [(degree_blowUp Γ h).2] at hm
    refine ⟨fun i => b i.castSucc + if i = v ∨ i = w then 2 * (m + 1) else 0,
      Fin.snoc 0 (-(m + 1)), funext fun i => ?_⟩
    rw [linkingMatrix_blowUp_mulVec Γ h]
    induction i using Fin.lastCases with
    | last =>
      push_cast at hm
      simp
      linarith
    | cast i =>
      simp
      split_ifs <;> ring

/-- The identification `K ↦ K - M u` of characteristic vectors with labels is natural: for the
blow-up of an edge, where `K` becomes `(K, 0) + M' e` with the new vertex `e`, it fits together with
the map `a ↦ (a, 0)` of the labels. -/
theorem sameSpinCLabel_characteristic_blowUp {s : ℕ} (Γ : Graph s) {v w : Fin s}
    (h : Γ.graph.Adj v w) (K : Fin s → ℤ) :
    (blowUp Γ v w).SameSpinCLabel (Fin.snoc (K - Γ.linkingMatrix.mulVec 1) 0)
      (Fin.snoc K 0 + (blowUp Γ v w).linkingMatrix.mulVec (Fin.snoc 0 1) -
        (blowUp Γ v w).linkingMatrix.mulVec 1) := by
  have h1 : (1 : Fin (s + 1) → ℤ) = Fin.snoc (1 : Fin s → ℤ) 1 := by
    funext i
    induction i using Fin.lastCases <;> simp
  refine ⟨Fin.snoc 0 1, funext fun i => ?_⟩
  rw [h1, linkingMatrix_blowUp_mulVec Γ h, linkingMatrix_blowUp_mulVec Γ h]
  induction i using Fin.lastCases with
  | last => simp
  | cast i =>
    simp
    split_ifs <;> ring

/-- A rational vector has a multiple with integer entries. -/
theorem exists_int_smul {s : ℕ} (y : Fin s → ℚ) :
    ∃ N : ℤ, 0 < (N * N : ℚ) ∧ ∃ n : Fin s → ℤ, (fun i => (n i : ℚ)) = (N : ℚ) • y := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) y
  choose n hn using hb
  exact ⟨b, mul_self_pos.2 (by exact_mod_cast nonZeroDivisors.coe_ne_zero b), n,
    funext fun i => by simpa using hn i⟩

/-- The rational linking matrix at an integer vector. -/
theorem cast_mulVec {s : ℕ} (Γ : Graph s) (n : Fin s → ℤ) :
    (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)).mulVec (fun i => (n i : ℚ)) =
      fun i => ((Γ.linkingMatrix.mulVec n i : ℤ) : ℚ) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

/-- A plumbing graph is negative definite exactly when the intersection form of the plumbed
4-manifold, whose second homology is `ℤˢ`, is negative on all classes but `0`. -/
theorem isNegativeDefinite_iff {s : ℕ} (Γ : Graph s) :
    Γ.IsNegativeDefinite ↔ ∀ n : Fin s → ℤ, n ≠ 0 → n ⬝ᵥ Γ.linkingMatrix.mulVec n < 0 := by
  have hc : ∀ n : Fin s → ℤ, (fun i => (n i : ℚ)) ⬝ᵥ
      (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)).mulVec (fun i => (n i : ℚ)) =
        ((n ⬝ᵥ Γ.linkingMatrix.mulVec n : ℤ) : ℚ) := fun n => by
    rw [cast_mulVec]; simp [dotProduct]
  constructor
  · intro h n hn
    have := h.dotProduct_mulVec_pos (x := fun i => (n i : ℚ))
      fun h0 => hn (funext fun i => by simpa using congrFun h0 i)
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, hc] at this
    exact_mod_cast neg_pos.1 this
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Γ.linkingMatrix_isSymm.map _).neg fun x hx => ?_
    obtain ⟨N, hN, n, hn⟩ := exists_int_smul x
    have h1 := h n fun h0 => hx (by
      have : (N : ℚ) • x = 0 := by rw [← hn, h0]; ext; simp
      exact (smul_eq_zero.1 this).resolve_left (left_ne_zero_of_mul hN.ne'))
    rw [← @Int.cast_lt ℚ, ← hc, hn, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul,
      smul_eq_mul, Int.cast_zero] at h1
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_pos]
    exact (pos_iff_neg_of_mul_neg h1).1 hN

/-- Weak negative definiteness without an inverse: the vectors `M⁻¹ x`, for `x` in the span of the
vertices of degree at least `3`, are those whose image under `M` is in this span. -/
theorem isWeaklyNegativeDefinite_iff {s : ℕ} (Γ : Graph s) :
    Γ.IsWeaklyNegativeDefinite ↔ (∀ n : Fin s → ℤ, Γ.linkingMatrix.mulVec n = 0 → n = 0) ∧
      ∀ n : Fin s → ℤ, (∀ v, Γ.degree v < 3 → Γ.linkingMatrix.mulVec n v = 0) → n ≠ 0 →
        n ⬝ᵥ Γ.linkingMatrix.mulVec n < 0 := by
  have hd : Γ.linkingMatrix.det ≠ 0 ↔ ∀ n : Fin s → ℤ, Γ.linkingMatrix.mulVec n = 0 → n = 0 := by
    rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
    push Not
    exact forall_congr' fun n => not_imp_not
  rw [Graph.IsWeaklyNegativeDefinite, hd]
  refine and_congr_right fun hi => ?_
  have hU : IsUnit (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)).det := by
    rw [← Int.cast_det, isUnit_iff_ne_zero]
    exact_mod_cast hd.2 hi
  have hn : ∀ n : Fin s → ℤ, (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹.mulVec
      (fun i => ((Γ.linkingMatrix.mulVec n i : ℤ) : ℚ)) = fun i => (n i : ℚ) := fun n => by
    rw [← cast_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]
  constructor
  · intro h n h1 h2
    have := h (fun i => ((Γ.linkingMatrix.mulVec n i : ℤ) : ℚ)) (fun v hv => by simp [h1 v hv])
      fun h0 => h2 (hi n (funext fun i => by simpa using congrFun h0 i))
    rw [hn, dotProduct_comm] at this
    simp only [dotProduct] at this ⊢
    exact_mod_cast this
  · intro h x h1 h2
    obtain ⟨N, hN, n, hx⟩ := exists_int_smul ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹.mulVec x)
    have h3 : (fun i => ((Γ.linkingMatrix.mulVec n i : ℤ) : ℚ)) = (N : ℚ) • x := by
      rw [← cast_mulVec, hx, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU,
        Matrix.one_mulVec]
    have h4 := h n (fun v hv => by simpa [h1 v hv] using congrFun h3 v) fun h0 => h2 (by
      have : (N : ℚ) • x = 0 := by rw [← h3, h0]; ext; simp
      exact (smul_eq_zero.1 this).resolve_left (left_ne_zero_of_mul hN.ne'))
    have h5 : ((n ⬝ᵥ Γ.linkingMatrix.mulVec n : ℤ) : ℚ) =
        N * N * (x ⬝ᵥ (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹.mulVec x) := by
      have : ((n ⬝ᵥ Γ.linkingMatrix.mulVec n : ℤ) : ℚ) = (fun i => (n i : ℚ)) ⬝ᵥ
          fun i => ((Γ.linkingMatrix.mulVec n i : ℤ) : ℚ) := by simp [dotProduct]
      rw [this, h3, hx, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, dotProduct_comm]
    rw [← @Int.cast_lt ℚ, h5, Int.cast_zero] at h4
    exact (pos_iff_neg_of_mul_neg h4).1 hN

/-- A negative definite graph is weakly negative definite. -/
theorem isWeaklyNegativeDefinite_of_isNegativeDefinite {s : ℕ} {Γ : Graph s}
    (h : Γ.IsNegativeDefinite) : Γ.IsWeaklyNegativeDefinite := by
  rw [isNegativeDefinite_iff] at h
  refine (isWeaklyNegativeDefinite_iff Γ).2 ⟨fun n hn => ?_, fun n _ hn => h n hn⟩
  by_contra h0
  simpa [hn] using h n h0

/-- The blow-up of an edge adds a class of square `-1` to the intersection form. -/
theorem form_blowUp {s : ℕ} (Γ : Graph s) {v w : Fin s} (h : Γ.graph.Adj v w) (n : Fin s → ℤ)
    (c : ℤ) : (Fin.snoc n c : Fin (s + 1) → ℤ) ⬝ᵥ
      (blowUp Γ v w).linkingMatrix.mulVec (Fin.snoc n c) =
        n ⬝ᵥ Γ.linkingMatrix.mulVec n - (c - n v - n w) ^ 2 := by
  classical
  have hor : ∀ i : Fin s, (if i = v ∨ i = w then c - n v - n w else 0 : ℤ) =
      (if i = v then c - n v - n w else 0) + if i = w then c - n v - n w else 0 := fun i => by
    by_cases h1 : i = v
    · subst h1; simp [h.ne]
    · simp [h1]
  rw [linkingMatrix_blowUp_mulVec Γ h, dotProduct, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_add, hor, Finset.sum_add_distrib, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, dotProduct]
  ring

/-- The blow-up of an edge, a Neumann move, neither makes nor ends negative definiteness, nor weak
negative definiteness. -/
theorem isNegativeDefinite_blowUp_iff {s : ℕ} {Γ : Graph s} {v w : Fin s} (h : Γ.graph.Adj v w) :
    ((blowUp Γ v w).IsNegativeDefinite ↔ Γ.IsNegativeDefinite) ∧
      ((blowUp Γ v w).IsWeaklyNegativeDefinite ↔ Γ.IsWeaklyNegativeDefinite) := by
  have h0 : ∀ (n : Fin s → ℤ) (c : ℤ), (Fin.snoc n c : Fin (s + 1) → ℤ) = 0 ↔ n = 0 ∧ c = 0 := by
    intro n c
    rw [funext_iff, Fin.forall_fin_succ', funext_iff]
    simp
  have hM : ∀ n : Fin s → ℤ, (blowUp Γ v w).linkingMatrix.mulVec (Fin.snoc n (n v + n w)) =
      Fin.snoc (Γ.linkingMatrix.mulVec n) 0 := fun n => by
    rw [linkingMatrix_blowUp_mulVec Γ h]
    simp
  constructor
  · rw [isNegativeDefinite_iff, isNegativeDefinite_iff]
    refine ⟨fun H n hn => ?_, fun H n hn => ?_⟩
    · have := H (Fin.snoc n (n v + n w)) fun h1 => hn ((h0 _ _).1 h1).1
      rw [form_blowUp Γ h] at this
      simpa using this
    · rw [← Fin.snoc_init_self n] at hn ⊢
      rw [form_blowUp Γ h]
      rw [ne_eq, h0] at hn
      by_cases h1 : Fin.init n = 0
      · have h2 : n (Fin.last s) ≠ 0 := fun h2 => hn ⟨h1, h2⟩
        have := sq_pos_of_ne_zero h2
        simpa [h1] using this
      · have := H _ h1
        nlinarith [sq_nonneg (n (Fin.last s) - Fin.init n v - Fin.init n w)]
  · have hl : ∀ n : Fin (s + 1) → ℤ, (blowUp Γ v w).linkingMatrix.mulVec n (Fin.last s) = 0 →
        n = Fin.snoc (Fin.init n) (Fin.init n v + Fin.init n w) := fun n hn => by
      rw [← Fin.snoc_init_self n, linkingMatrix_blowUp_mulVec Γ h, Fin.snoc_last] at hn
      rw [sub_eq_zero.1 hn, Fin.snoc_init_self]
    obtain ⟨hd, hd2⟩ := degree_blowUp Γ h
    rw [isWeaklyNegativeDefinite_iff, isWeaklyNegativeDefinite_iff]
    refine and_congr ⟨fun H n hn => ?_, fun H n hn => ?_⟩ ⟨fun H n hn h1 => ?_, fun H n hn h1 => ?_⟩
    · exact ((h0 _ _).1 (H (Fin.snoc n (n v + n w)) (by
        rw [hM, hn]; exact (h0 _ _).2 ⟨rfl, rfl⟩))).1
    · have h2 := hl n (congrFun hn _)
      rw [h2, hM, h0] at hn
      rw [h2, H _ hn.1]
      exact (h0 _ _).2 ⟨rfl, rfl⟩
    · have := H (Fin.snoc n (n v + n w)) (by
        rw [hM, Fin.forall_fin_succ']
        simpa [hd] using hn) fun h2 => h1 ((h0 _ _).1 h2).1
      rw [form_blowUp Γ h] at this
      simpa using this
    · have h2 := hl n (hn _ (by rw [hd2]; norm_num))
      rw [h2, hM, Fin.forall_fin_succ'] at hn
      rw [h2, form_blowUp Γ h]
      have := H (Fin.init n) (by simpa [hd] using hn.1) fun h3 => h1 (by
        rw [h2, h3]; exact (h0 _ _).2 ⟨rfl, rfl⟩)
      simpa using this

/-- The star `-4; -1, -1, -1` with its centre pulled apart, a Neumann move: the vertices `0` and `5`
of the weights `-3` and `-1` have the legs `1, 2` and `3`, and between them stands a vertex of
weight `0`. -/
def pulledStar : Graph 6 :=
  ⟨SimpleGraph.fromRel fun i j => j = ![4, 0, 0, 5, 5, 5] i, ![-3, -1, -1, -1, 0, -1]⟩

theorem linkingMatrix_pulledStar : pulledStar.linkingMatrix = !![-3, 1, 1, 0, 1, 0;
    1, -1, 0, 0, 0, 0; 1, 0, -1, 0, 0, 0; 0, 0, 0, -1, 0, 1; 1, 0, 0, 0, 0, 1;
    0, 0, 0, 1, 1, -1] := by
  ext i j
  simp only [Graph.linkingMatrix, Matrix.of_apply, pulledStar, SimpleGraph.fromRel_adj]
  fin_cases i <;> fin_cases j <;> decide

/-- The weights of a negative definite graph are negative. -/
theorem weight_neg {s : ℕ} {Γ : Graph s} (h : Γ.IsNegativeDefinite) (v : Fin s) :
    Γ.weight v < 0 := by
  simpa [Graph.linkingMatrix] using (isNegativeDefinite_iff Γ).1 h (Pi.single v 1) (by simp)

/-- The source's example of a weakly negative definite graph that is not negative definite: a
Neumann move has brought in a vertex of weight `0`. -/
theorem isWeaklyNegativeDefinite_pulledStar :
    pulledStar.IsWeaklyNegativeDefinite ∧ ¬ pulledStar.IsNegativeDefinite := by
  have hM : ∀ n : Fin 6 → ℤ, pulledStar.linkingMatrix.mulVec n =
      ![-3 * n 0 + n 1 + n 2 + n 4, n 0 - n 1, n 0 - n 2, n 5 - n 3, n 0 + n 5,
        n 3 + n 4 - n 5] := fun n => by
    rw [linkingMatrix_pulledStar]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> ring
  have hd : ∀ v, v ≠ 0 → pulledStar.degree v < 3 := fun v hv => by
    have := weight_add_degree pulledStar v
    rw [hM] at this
    fin_cases v <;> simp [pulledStar] at this hv ⊢ <;> omega
  refine ⟨(isWeaklyNegativeDefinite_iff _).2 ⟨fun n hn => ?_, fun n hn h0 => ?_⟩,
    fun h => by simpa [pulledStar] using weight_neg h 4⟩
  · rw [hM] at hn
    have h1 := fun v => congrFun hn v
    simp [Fin.forall_fin_succ] at h1
    funext i
    fin_cases i <;> simp <;> omega
  · have h1 : ∀ v, v ≠ 0 → pulledStar.linkingMatrix.mulVec n v = 0 := fun v hv => hn v (hd v hv)
    rw [hM] at h1 ⊢
    simp [Fin.forall_fin_succ] at h1
    have h2 : n 0 ≠ 0 := fun h2 => h0 (by
      funext i
      fin_cases i <;> simp <;> omega)
    obtain ⟨e1, e2, e3, e4, e5⟩ := h1
    have e0 : -(3 * n 0) + n 1 + n 2 + n 4 = -n 0 := by linarith
    simp [dotProduct, Fin.sum_univ_six, e1, e2, e3, e4, e5]
    simpa [e0] using mul_self_pos.2 h2

/-- The tree with two vertices `0` and `1` of weight `-1`, joined by an edge, and with the legs
`-1, -2` at each of them. -/
def twoCentres : Graph 6 :=
  ⟨SimpleGraph.fromRel fun i j => j = ![1, 1, 0, 0, 1, 1] i, ![-1, -1, -1, -2, -1, -2]⟩

theorem linkingMatrix_twoCentres : twoCentres.linkingMatrix = !![-1, 1, 1, 1, 0, 0;
    1, -1, 0, 0, 1, 1; 1, 0, -1, 0, 0, 0; 1, 0, 0, -2, 0, 0; 0, 1, 0, 0, -1, 0;
    0, 1, 0, 0, 0, -2] := by
  ext i j
  simp only [Graph.linkingMatrix, Matrix.of_apply, twoCentres, SimpleGraph.fromRel_adj]
  fin_cases i <;> fin_cases j <;> decide

/-- The inverse of the linking matrix has the entry `-2/3` at both vertices of degree `3`, and yet
it is not negative definite on their span: its value at their sum is `4/3`. -/
theorem not_isWeaklyNegativeDefinite_twoCentres : ¬ twoCentres.IsWeaklyNegativeDefinite := by
  intro h
  have hM : twoCentres.linkingMatrix.mulVec ![2, 2, 2, 1, 2, 1] = ![3, 3, 0, 0, 0, 0] := by
    rw [linkingMatrix_twoCentres]
    decide
  have := ((isWeaklyNegativeDefinite_iff _).1 h).2 ![2, 2, 2, 1, 2, 1] (fun v hv => by
    have h1 := weight_add_degree twoCentres v
    rw [linkingMatrix_twoCentres] at h1
    rw [hM]
    fin_cases v <;> simp [twoCentres, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h1 hv ⊢ <;>
      omega) (by decide)
  rw [hM] at this
  revert this
  decide

/-- The tree `E₈` with all weights `-2`: at the centre `7` the legs `3, 2, 1, 0` and `5, 4` and
`6`. -/
def negEEight : Graph 8 :=
  ⟨SimpleGraph.fromRel fun i j => j = ![1, 2, 3, 7, 5, 7, 7, 7] i, fun _ => -2⟩

/-- The linking matrix of the `-E₈` plumbing. -/
theorem linkingMatrix_negEEight :
    negEEight.linkingMatrix = !![-2, 1, 0, 0, 0, 0, 0, 0; 1, -2, 1, 0, 0, 0, 0, 0;
      0, 1, -2, 1, 0, 0, 0, 0; 0, 0, 1, -2, 0, 0, 0, 1; 0, 0, 0, 0, -2, 1, 0, 0;
      0, 0, 0, 0, 1, -2, 0, 1; 0, 0, 0, 0, 0, 0, -2, 1; 0, 0, 0, 1, 0, 1, 1, -2] := by
  ext i j
  simp only [Graph.linkingMatrix, Matrix.of_apply, negEEight, SimpleGraph.fromRel_adj]
  fin_cases i <;> fin_cases j <;> decide

/-- The `-E₈` plumbing is negative definite. -/
theorem isNegativeDefinite_negEEight : negEEight.IsNegativeDefinite := by
  rw [Graph.IsNegativeDefinite, linkingMatrix_negEEight]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have h : dotProduct (Star.star x) ((-(Matrix.map !![(-2 : ℤ), 1, 0, 0, 0, 0, 0, 0;
        1, -2, 1, 0, 0, 0, 0, 0; 0, 1, -2, 1, 0, 0, 0, 0; 0, 0, 1, -2, 0, 0, 0, 1;
        0, 0, 0, 0, -2, 1, 0, 0; 0, 0, 0, 0, 1, -2, 0, 1; 0, 0, 0, 0, 0, 0, -2, 1;
        0, 0, 0, 1, 0, 1, 1, -2] (Int.cast : ℤ → ℚ))).mulVec x) =
        2 * (x 0 - x 1 / 2) ^ 2 + 3 / 2 * (x 1 - 2 * x 2 / 3) ^ 2 +
        4 / 3 * (x 2 - 3 * x 3 / 4) ^ 2 + 5 / 4 * (x 3 - 4 * x 7 / 5) ^ 2 +
        2 * (x 4 - x 5 / 2) ^ 2 + 3 / 2 * (x 5 - 2 * x 7 / 3) ^ 2 +
        2 * (x 6 - x 7 / 2) ^ 2 + x 7 ^ 2 / 30 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
      ring
    rw [h]
    refine lt_of_le_of_ne (by positivity) fun h0 => hx ?_
    have q0 := sq_nonneg (x 0 - x 1 / 2)
    have q1 := sq_nonneg (x 1 - 2 * x 2 / 3)
    have q2 := sq_nonneg (x 2 - 3 * x 3 / 4)
    have q3 := sq_nonneg (x 3 - 4 * x 7 / 5)
    have q4 := sq_nonneg (x 4 - x 5 / 2)
    have q5 := sq_nonneg (x 5 - 2 * x 7 / 3)
    have q6 := sq_nonneg (x 6 - x 7 / 2)
    have q7 := sq_nonneg (x 7)
    have z : ∀ t : ℚ, t ^ 2 ≤ 0 → t = 0 := fun t ht => by
      rwa [sq_nonpos_iff] at ht
    have e7 : x 7 = 0 := z _ (by linarith)
    have e6 : x 6 = 0 := by have := z (x 6 - x 7 / 2) (by linarith); linarith
    have e5 : x 5 = 0 := by have := z (x 5 - 2 * x 7 / 3) (by linarith); linarith
    have e4 : x 4 = 0 := by have := z (x 4 - x 5 / 2) (by linarith); linarith
    have e3 : x 3 = 0 := by have := z (x 3 - 4 * x 7 / 5) (by linarith); linarith
    have e2 : x 2 = 0 := by have := z (x 2 - 3 * x 3 / 4) (by linarith); linarith
    have e1 : x 1 = 0 := by have := z (x 1 - 2 * x 2 / 3) (by linarith); linarith
    have e0 : x 0 = 0 := by have := z (x 0 - x 1 / 2) (by linarith); linarith
    funext i
    fin_cases i <;> assumption

/-- Its determinant is `1`, so it bounds a homology sphere. -/
theorem det_linkingMatrix_negEEight : negEEight.linkingMatrix.det = 1 := by
  -- the columns of `T` clear the entries above the diagonal of `M T`
  let T : Matrix (Fin 8) (Fin 8) ℤ := !![1, 1, 1, 1, 0, 0, 0, 6; 0, 2, 2, 2, 0, 0, 0, 12;
    0, 0, 3, 3, 0, 0, 0, 18; 0, 0, 0, 4, 0, 0, 0, 24; 0, 0, 0, 0, 1, 1, 0, 10;
    0, 0, 0, 0, 0, 2, 0, 20; 0, 0, 0, 0, 0, 0, 1, 15; 0, 0, 0, 0, 0, 0, 0, 30]
  have hT : T.det = 1440 := by
    have h : ∀ p : Fin 8 × Fin 8, p.2 < p.1 → T p.1 p.2 = 0 := by decide +kernel
    have hp : ∏ i : Fin 8, T i i = 1440 := by decide +kernel
    rw [Matrix.det_of_isUpperTriangular (fun i j hij => h (i, j) hij), hp]
  have hMT : (negEEight.linkingMatrix * T).det = 1440 := by
    rw [linkingMatrix_negEEight]
    rw [← Matrix.det_transpose]
    generalize hA : (_ * T).transpose = A
    have h : ∀ p : Fin 8 × Fin 8, p.2 < p.1 → A p.1 p.2 = 0 := by subst hA; decide +kernel
    have hp : ∏ i : Fin 8, A i i = 1440 := by subst hA; decide +kernel
    rw [Matrix.det_of_isUpperTriangular (fun i j hij => h (i, j) hij), hp]
  rw [Matrix.det_mul, hT] at hMT
  omega

end Plumbing.PlumbingTests
