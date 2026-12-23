/-
The cube model of the designed grid of a braid word.
-/
import Canon.Lemmas.Dowlin.DesignedArcs
import Canon.Lemmas.Dowlin.DesignedWeights
import Canon.Lemmas.Dowlin.Family.Crossing
import Canon.Lemmas.Dowlin.Family.Triangular
import Canon.Lemmas.Dowlin.GradingUnique
import Canon.Lemmas.Dowlin.InvertibleTwo
import Canon.Lemmas.Dowlin.ModelBound

/-!
# The cube model of a designed grid

For a braid word `w`, the family of the designed grid resolved at every block lies over the cube
of resolutions of the closure diagram of `w` with all signs changed.  With gradings of the
states, a generator of the homology over every vertex and nonzero edges it is a `Dowlin.CubeModel`
whose homology is that of the weighted complex of the designed grid, so it bounds the tilde
homology of the knot of that grid by reduced Khovanov homology.

## Main declarations

* `Dowlin.CubeModel.exists_tilde_bound`: from a model to the bound on tilde homology.
* `Grid.BraidGrid.flipWord`, `Grid.BraidGrid.designedMatrix`, `Grid.BraidGrid.designedVertex`,
  `Grid.BraidGrid.IsDesignedCube`.
* `Grid.BraidGrid.IsDesignedCube.exists_tilde_bound`: the bound for a designed grid.
-/

open scoped Manifold DirectSum

attribute [local instance] MvPolynomial.invertibleTwo
open MvPolynomial MonomialGenerators Dowlin Function

namespace Dowlin.CubeModel

variable {D : Diagram.PD} {σ : Type} [Fintype σ] {n : ℕ} {G : Grid.Diagram n}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **From a cube model to tilde homology.**  If the homology of a model modulo one variable is
that of the weighted complex of a grid diagram of a knot, up to a translation of the gradings,
then tilde homology is bounded by reduced Khovanov homology in every `δ`-grading, up to one
shift. -/
theorem exists_tilde_bound (M : CubeModel D (Fin n) σ) (o : D.Orientation) (p : D.Edge)
    (c : Fin n) (hp : ∃ u : ℚ, u ≠ 0 ∧ M.arcs (X c) = MvPolynomial.C u * X p)
    (hG : G.Presents K) (S : Grid.SignAssignment n) (C : ℤ)
    (he : ∀ a, Module.finrank ℚ (pieceHomology
        (polyOp ((Grid.weightedMatrix S (G.markWeight ℚ)).map (killHom {c})))
        (fun q => G.maslov q.1 - G.totalAlexander q.1 - ∑ i, (q.2 i : ℤ)) (-1) {c} a) =
      Module.finrank ℚ (pieceHomology (polyOp (M.matrix.map (killHom {c}))) M.pieceDegree (-1)
        {c} (a + C))) :
    ∃ s : ℤ, ∀ δ : ℤ,
      Module.finrank ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ + s},
          G.gridHomology ℚ S.sign Finset.univ MA.1.1 fun _ => (MA.1.2 : ℚ)) ≤
        2 ^ (n - 1) * Module.finrank ℚ (⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
          KhovanovB.reducedHomology ℚ D o p hq.1.1 hq.1.2) := by
  refine ⟨-(2 * C + ((Finset.univ.filter fun e : Fin D.numCrossings => D.sign o e = 1).card - 1 -
    M.shift)), fun δ => ?_⟩
  rcases Int.even_or_odd (δ + -(2 * C + ((Finset.univ.filter fun e : Fin D.numCrossings =>
    D.sign o e = 1).card - 1 - M.shift))) with ⟨a, ha⟩ | hodd
  · have hle := M.finrank_pieceHomology_le c o p hp (a + C)
    rw [← he] at hle
    rw [ha, ← two_mul, KnotFloer.finrank_tilde_eq_pieceHomology hG S c a]
    refine Nat.mul_le_mul_left _ (hle.trans (le_of_eq ?_))
    rw [show 2 * (a + C) + (((Finset.univ.filter fun e : Fin D.numCrossings =>
      D.sign o e = 1).card : ℤ) - 1 - M.shift) = δ by linarith]
  · rw [KnotFloer.finrank_tilde_of_odd S hodd]
    exact Nat.zero_le _

end Dowlin.CubeModel

namespace Grid.BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The word with all signs changed. -/
abbrev flipWord : List (Fin (m - 1) × Bool) := w.map fun a => (a.1, !a.2)

/-- The changed word has the length of the word. -/
theorem length_flipWord : (flipWord w).length = w.length := List.length_map _

/-- The changed word has the letters of the word. -/
theorem pos_flipWord (t : Fin w.length) :
    (((flipWord w).get (t.cast (length_flipWord w).symm)).1 : ℕ) = pos w t := by
  simp [pos]

/-- The matrix of the designed family resolved at every block, each showing its crossing. -/
noncomputable def designedMatrix (hm : 0 < m) (S : SignAssignment (size w)) :
    Matrix ((Fin w.length → Fin 3) × Equiv.Perm (Fin (size w)))
      ((Fin w.length → Fin 3) × Equiv.Perm (Fin (size w))) (MvPolynomial (Fin (size w)) ℚ) :=
  ((blockGrid w ℚ hm).family S).total ⅟2 (sgn w)

/-- The state of the closure diagram over which a generator of the resolution lies. -/
def designedVertex (x : (Fin w.length → Fin 3) × Equiv.Perm (Fin (size w))) :
    (Braid.closureDiagram (flipWord w)).State :=
  fun c => Family.cubeVertex (sgn w) w.length le_rfl x (c.cast (length_flipWord w))

variable {hm : 0 < m} {S : SignAssignment (size w)}

/-- The matrix squares to zero. -/
theorem designedMatrix_mul_self : designedMatrix w hm S * designedMatrix w hm S = 0 := by
  rw [designedMatrix, Family.total_mul_self, totalOmega_family_blockGrid, zero_smul]

/-- The matrix never lowers a state. -/
theorem designedVertex_le (x y) (h : designedMatrix w hm S x y ≠ 0)
    (c : (Braid.closureDiagram (flipWord w)).Crossing) (hc : designedVertex w x c = true) :
    designedVertex w y c = true := by
  by_contra hy
  refine h (Family.total_eq_zero_of_not_le _ _ _ x y fun hle => hy ?_)
  exact Bool.eq_true_of_true_le (hc ▸ hle (c.cast (length_flipWord w)))

/-- The data on the designed resolution that make it a cube model: gradings of the states and
generators of the homology over the vertices, of degree half the circles less the height, with
nonzero edges above prescribed values. -/
structure IsDesignedCube (w : List (Fin (m - 1) × Bool)) (hm : 0 < m)
    (S : SignAssignment (size w))
    (g : (Fin w.length → Bool) → Equiv.Perm (Fin (size w)) → ℤ) (shift : ℤ)
    (base : (Braid.closureDiagram (flipWord w)).State)
    (gen : ∀ s, {x // designedVertex w x = s} → MvPolynomial (Fin (size w)) ℚ) : Prop where
  /-- The family is graded. -/
  graded : ((blockGrid w ℚ hm).family S).IsGraded g
  /-- The homology over a state is the algebra of its circles. -/
  cyclic : ∀ s, LinearMap.IsCyclicHomology
    (Matrix.vecMulLinear ((designedMatrix w hm S).submatrix
      (Subtype.val : {x // designedVertex w x = s} → _) Subtype.val))
    ⊥ ((squareIdeal ℚ ((Braid.closureDiagram (flipWord w)).Circle s)).comap
      ((rename ((Braid.closureDiagram (flipWord w)).circleOf s)).comp
        (arcsMap w (flipWord w)))) (gen s)
  /-- The degree of the generators. -/
  gen_degree : ∀ (s : (Braid.closureDiagram (flipWord w)).State) (x : {x // designedVertex w x = s})
    (e : Fin (size w) →₀ ℕ), coeff e (gen s x) ≠ 0 →
    2 * (Family.totalGrading g (sgn w) x.1 - ∑ i, (e i : ℤ)) +
        (Finset.univ.filter fun c => s c = true).card =
      Fintype.card ((Braid.closureDiagram (flipWord w)).Circle s) + shift
  /-- Edges above the prescribed values are not zero on homology. -/
  edge_ne_zero : ∀ (s : (Braid.closureDiagram (flipWord w)).State)
    (c : (Braid.closureDiagram (flipWord w)).Crossing), s c = false →
    (∀ j, c < j → s j = base j) →
    Matrix.vecMul (gen s) ((designedMatrix w hm S).submatrix
        (Subtype.val : {x // designedVertex w x = s} → _)
        (Subtype.val : {x // designedVertex w x = update s c true} → _)) ∉
      LinearMap.range (Matrix.vecMulLinear ((designedMatrix w hm S).submatrix
        (Subtype.val : {x // designedVertex w x = update s c true} → _) Subtype.val))

/-- The constant one half has degree zero. -/
theorem isTotalDegree_invOf_two :
    IsTotalDegree 0 (MvPolynomial.C ⅟2 :
      MvPolynomial (Fin w.length) (MvPolynomial (Fin (size w)) ℚ)) :=
  (IsTotalDegree.C_of_isHomogeneous (d := 0)
    (by rw [invOf_two_eq_C]; exact isHomogeneous_C _ _)).of_eq Nat.cast_zero

variable {w} {g : (Fin w.length → Bool) → Equiv.Perm (Fin (size w)) → ℤ} {shift : ℤ}
  {base : (Braid.closureDiagram (flipWord w)).State}
  {gen : ∀ s, {x // designedVertex w x = s} → MvPolynomial (Fin (size w)) ℚ}

/-- The cube model of a designed grid. -/
noncomputable def IsDesignedCube.model (h : IsDesignedCube w hm S g shift base gen) :
    CubeModel (Braid.closureDiagram (flipWord w)) (Fin (size w))
      ((Fin w.length → Fin 3) × Equiv.Perm (Fin (size w))) where
  arcs := arcsMap w (flipWord w)
  arcs_X := exists_arcsMap_X w _
  arcs_surjective := arcsMap_surjective w _ (length_flipWord w)
  vertex := designedVertex w
  degree := Family.totalGrading g (sgn w)
  matrix := designedMatrix w hm S
  matrix_mul_self := designedMatrix_mul_self w
  isShift := h.graded.total _ (isTotalDegree_invOf_two w)
  vertex_le := designedVertex_le w
  gen := gen
  cyclic := h.cyclic
  shift := shift
  gen_degree := h.gen_degree
  base := base
  edge_ne_zero := h.edge_ne_zero

/-- **The bound for a designed grid.**  A designed grid presenting a knot has tilde homology
bounded by the reduced Khovanov homology of the closure diagram of the changed word, in every
`δ`-grading, up to one shift. -/
theorem IsDesignedCube.exists_tilde_bound (h : IsDesignedCube w hm S g shift base gen)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hG : (diagram w (crossings w)).Presents K)
    (hg : ∃ C : ℤ, ∀ x, g (sgn w) x = (diagram w (crossings w)).maslov x -
      (diagram w (crossings w)).totalAlexander x + C)
    (o : (Braid.closureDiagram (flipWord w)).Orientation) (c : Fin (size w)) :
    ∃ s : ℤ, ∀ δ : ℤ,
      Module.finrank ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ + s},
          (diagram w (crossings w)).gridHomology ℚ S.sign Finset.univ MA.1.1
            fun _ => (MA.1.2 : ℚ)) ≤
        2 ^ (size w - 1) * Module.finrank ℚ (⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
          KhovanovB.reducedHomology ℚ (Braid.closureDiagram (flipWord w)) o
            (colArc w (flipWord w) c) hq.1.1 hq.1.2) := by
  obtain ⟨C, hC⟩ := hg
  have hκ := isTotalDegree_invOf_two w
  have hω := totalOmega_family_blockGrid w ℚ hm S
  -- the value at the crossings is the weighted complex of the marks
  have hval : ((blockGrid w ℚ hm).family S).value ⅟2 (sgn w) =
      weightedMatrix S ((diagram w (crossings w)).markWeight ℚ) := by
    rw [← map_family_blockGrid w ℚ hm S (crossings w)]
    simp only [crossings, Bool.xor_false]
    rfl
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℚ, u ≠ 0 ∧
      h.model.arcs (X c) = MvPolynomial.C u * X (colArc w (flipWord w) c) :=
    ⟨colSign w c, pow_ne_zero _ (by norm_num), arcsMap_X w _ c⟩
  refine h.model.exists_tilde_bound o _ c ⟨u, hu, hu'⟩ hG S C fun a => ?_
  obtain ⟨e₁⟩ := h.graded.nonempty_pieceHomology_total_equiv hκ hω (sgn w) {c} (a + C)
  obtain ⟨e₂⟩ := nonempty_pieceHomology_add_const
    (polyOp ((((blockGrid w ℚ hm).family S).value ⅟2 (sgn w)).map (killHom {c})))
    (fun x => (diagram w (crossings w)).maslov x - (diagram w (crossings w)).totalAlexander x)
    (-1) C {c} a
  rw [← hval, ← e₂.finrank_eq, funext fun q : Equiv.Perm (Fin (size w)) × (Fin (size w) → ℕ) =>
    (by rw [hC q.1] : (diagram w (crossings w)).maslov q.1 -
      (diagram w (crossings w)).totalAlexander q.1 + C - ∑ i, (q.2 i : ℤ) =
        g (sgn w) q.1 - ∑ i, (q.2 i : ℤ))]
  exact e₁.finrank_eq.symm

end Grid.BraidGrid
