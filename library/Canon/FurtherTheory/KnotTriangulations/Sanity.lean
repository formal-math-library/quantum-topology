import Canon.FurtherTheory.KnotTriangulations
import Canon.Lemmas.FurtherTheory.FigureEightPartition.Triangulation
import Canon.Lemmas.FurtherTheory.KnotTriangulations.HTriangulation
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Models
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Partition
import Canon.QuantumTeichmuller.OrderedTriangulation.Sanity

/-!
# Tests of the triangulations of the knots `4₁` and `5₂`

The H-triangulation of the figure-eight knot triangulates the 3-sphere with this knot as an edge.
The variables of the sides, the weights of the edges, the balancing conditions and the partition
values are those that Andersen and Kashaev compute.  There is one vertex, whose link has the Euler
characteristic of a sphere for the H-triangulations and of a torus for the ideal one, and without
its central tetrahedron an H-triangulation is the ideal triangulation.
-/

noncomputable section

open Filter MeasureTheory QuantumTeichmuller QuantisationTheory.FiveTwo
open scoped Topology Real

namespace FurtherTheory.KnotTriangulations

/-- One gluing step on the vertices of the tetrahedra: the `j`-th vertex of a side goes to the
`j`-th vertex of the side glued to it. -/
def VertexStep (X : OrderedTriangulation) (x y : X.Tet × Fin 4) : Prop :=
  ∃ (i : Fin 4) (j : Fin 3), x.2 = i.succAbove j ∧
    y = ((X.partner (x.1, i)).1, (X.partner (x.1, i)).2.succAbove j)

/-- Points joined to a root by steps that lower a rank are all equivalent. -/
theorem eqvGen_of_rank {α : Type*} {r : α → α → Prop} (x₀ : α) (parent : α → α) (rank : α → ℕ)
    (h : ∀ x, x = x₀ ∨ rank (parent x) < rank x ∧ r (parent x) x) (x y : α) :
    Relation.EqvGen r x y := by
  have key : ∀ n x, rank x ≤ n → Relation.EqvGen r x₀ x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx
      rcases h x with rfl | ⟨hlt, hr⟩
      · exact .refl _
      · exact .trans _ _ _ (ih _ (hlt.trans_le hx) _ le_rfl) (.rel _ _ hr)
  exact .trans _ _ _ (.symm _ _ (key _ x le_rfl)) (key _ y le_rfl)

/-- The Euler characteristic of the link of the vertices: its vertices are the ends of the edges,
its edges the corners of the faces and its triangles the corners of the tetrahedra. -/
def linkCharacteristic (X : OrderedTriangulation) : ℤ :=
  2 * Nat.card X.Edge - 3 * Nat.card X.Face + 4 * Nat.card X.Tet

/-! ## The figure-eight knot -/

/-- The three tetrahedra triangulate the 3-sphere with one vertex, and the edge that joins the last
two vertices of the central one is the figure-eight knot. -/
theorem figureEightH_isOneVertexHTriangulation :
    figureEightHTriangulation.IsOneVertexHTriangulation (Manifold.sphereOrientation 3)
      Knot.figureEight.toSphere (figureEightHTriangulation.edge (0 : Fin 3) ⟨{2, 3}, rfl⟩) :=
  isOneVertexHTriangulation_figureEightHTriangulation (.refl _)

/-- The variables of the sides in the integral of Andersen and Kashaev for the H-triangulation of
the figure-eight knot: the central tetrahedron has the sides `(r, r, p, q)`, the left one
`(y, p, u, v)` and the right one `(u, v, y, q)`. -/
theorem figureEightH_faces :
    ∃ e : Fin 6 ≃ figureEightHTriangulation.Face, ∀ (k : Fin 3) i,
      figureEightHTriangulation.face k i =
        e ((![![0, 0, 1, 2], ![3, 1, 4, 5], ![4, 5, 3, 2]] : Fin 3 → Fin 4 → Fin 6) k i) :=
  exists_faceEquiv (X := figureEightHTriangulation) (Equiv.refl (Fin 3))
    (P := fun k i => figureEightHTriangulation.partner (k, i)) (fun _ _ => rfl) _
    (by unfold figureEightHTriangulation; decide) (by unfold figureEightHTriangulation; decide)
    (by decide)

/-- The table of gluings is that on which the partition function is computed. -/
theorem figureEightH_isHTriangulation :
    FigureEight.IsHTriangulation figureEightHTriangulation (Equiv.refl (Fin 3)) :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

/-- The classes of the edges `01`, `02`, `03`, `12`, `13`, `23` of the three tetrahedra. -/
def figureEightHEdges : Fin 3 → Fin 6 → Fin 4 :=
  ![![1, 2, 3, 2, 3, 0], ![2, 1, 3, 1, 1, 3], ![1, 2, 1, 2, 3, 1]]

/-- The H-triangulation of the figure-eight knot has four edges, one more than tetrahedra. -/
theorem figureEightH_edges :
    ∃ E : Fin 4 ≃ figureEightHTriangulation.Edge, ∀ (k : Fin 3) q,
      figureEightHTriangulation.edge k (tetEdge q) = E (figureEightHEdges k q) := by
  obtain ⟨E, hE⟩ := figureEightH_isHTriangulation.exists_edges
  exact ⟨(Equiv.swap 2 3).trans E, fun k q => (hE k q).trans (congrArg E
    ((by decide : ∀ k q, FigureEight.hEdges k q = Equiv.swap 2 3 (figureEightHEdges k q)) k q))⟩

/-- The edges of the tetrahedra that are identified: the edge of the knot with no other one. -/
theorem figureEightH_edge_eq_iff (k l : Fin 3) (q r : Fin 6) :
    figureEightHTriangulation.edge k (tetEdge q) = figureEightHTriangulation.edge l (tetEdge r) ↔
      figureEightHEdges k q = figureEightHEdges l r := by
  obtain ⟨E, hE⟩ := figureEightH_edges
  rw [hE, hE, E.apply_eq_iff_eq]

/-- The H-triangulation of the figure-eight knot has one vertex. -/
theorem figureEightH_vertex (x y : Fin 3 × Fin 4) :
    Relation.EqvGen (VertexStep figureEightHTriangulation) x y :=
  eqvGen_of_rank (α := Fin 3 × Fin 4) (0, 3)
    (fun x => (![![(0, 1), (1, 2), (2, 2), (0, 3)], ![(2, 1), (2, 0), (2, 3), (0, 3)],
      ![(0, 0), (1, 2), (1, 1), (1, 3)]] : Fin 3 → Fin 4 → Fin 3 × Fin 4) x.1 x.2)
    (fun x => (![![5, 4, 9, 0], ![5, 7, 3, 1], ![6, 4, 8, 2]] : Fin 3 → Fin 4 → ℕ) x.1 x.2)
    (by unfold VertexStep figureEightHTriangulation; decide) x y

/-- The link of the vertex of the H-triangulation of the figure-eight knot has the Euler
characteristic of a sphere. -/
theorem figureEightH_linkCharacteristic : linkCharacteristic figureEightHTriangulation = 2 := by
  obtain ⟨E, -⟩ := figureEightH_edges
  obtain ⟨F, -⟩ := figureEightH_faces
  have h : Nat.card figureEightHTriangulation.Tet = 3 := Nat.card_fin 3
  rw [linkCharacteristic, ← Nat.card_congr E, ← Nat.card_congr F, h, Nat.card_fin, Nat.card_fin]
  rfl

/-- The weights of the four edges: that of the knot is an angle of the central tetrahedron, and
the others are balanced when this angle is `0` and the two other tetrahedra have equal angles. -/
theorem figureEightH_weights :
    ∃ E : Fin 4 ≃ figureEightHTriangulation.Edge,
      E 0 = figureEightHTriangulation.edge (0 : Fin 3) ⟨{2, 3}, rfl⟩ ∧
      ∀ α : figureEightHTriangulation.Shape,
        let a : Fin 3 → ℝ := fun k => α.angle k 0
        let b : Fin 3 → ℝ := fun k => α.angle k 1
        α.weight (E 0) = a 0 ∧
        α.weight (E 1) = 2 * π + a 0 - (a 1 - a 2) + (b 1 - b 2) ∧
        α.weight (E 2) = 2 * π - a 0 + (a 1 - a 2) ∧
        α.weight (E 3) = 2 * π - a 0 - (b 1 - b 2) := by
  obtain ⟨E, hE⟩ := figureEightH_edges
  refine ⟨E, (hE 0 5).symm, fun α => ?_⟩
  let τ : Fin 3 ≃ figureEightHTriangulation.Tet := Equiv.refl (Fin 3)
  have hs : ∀ k : Fin 3, α.angle (τ k) 0 + α.angle (τ k) 1 + α.angle (τ k) 2 = π := fun k => by
    rw [← α.sum_angle (τ k), Fin.sum_univ_three]
  change α.weight (E 0) = α.angle (τ 0) 0 ∧
    α.weight (E 1) = 2 * π + α.angle (τ 0) 0 - (α.angle (τ 1) 0 - α.angle (τ 2) 0) +
      (α.angle (τ 1) 1 - α.angle (τ 2) 1) ∧
    α.weight (E 2) = 2 * π - α.angle (τ 0) 0 + (α.angle (τ 1) 0 - α.angle (τ 2) 0) ∧
    α.weight (E 3) = 2 * π - α.angle (τ 0) 0 - (α.angle (τ 1) 1 - α.angle (τ 2) 1)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [weight_eq_sum τ hE] <;>
    simp [Fin.sum_univ_succ, figureEightHEdges, pairNumber] <;>
    linarith [hs 0, hs 1, hs 2]

/-- Without the central tetrahedron, its last two sides joined to each other, the H-triangulation is
the ideal triangulation of the complement of the figure-eight knot. -/
theorem figureEightH_remove_central (k : Fin 2) (i : Fin 4) :
    let P : Fin 3 × Fin 4 → Fin 3 × Fin 4 := figureEightHTriangulation.partner
    let s := P (k.succ, i)
    let s' := OrderedTriangulation.figureEight.partner (k, i)
    (if s.1 = 0 then P (0, Equiv.swap 2 3 s.2) else s) = (Fin.succ s'.1, s'.2) ∧
      figureEightHTriangulation.sign k.succ = OrderedTriangulation.figureEight.sign k := by
  revert k i
  unfold figureEightHTriangulation
  decide

open Classical in
/-- Every shape of the H-triangulation of the figure-eight knot has a partition value.  Renormalised
by the dilogarithm of the weight of the knot and up to a quadratic phase it tends to
`exp (-iπ/12) χ(0)`, as Andersen and Kashaev find, when the weights tend to `0` on the knot and to
`2π` on the other edges. -/
theorem figureEightH_partitionValue :
    ∃ p : MvPolynomial (figureEightHTriangulation.Tet × Fin 3) ℝ, p.totalDegree ≤ 2 ∧
      ∀ b ε : ℝ, 0 < b → 0 < ε → ε < (b + b⁻¹) / 2 →
        let ħ : ℝ := ((b + b⁻¹) ^ 2)⁻¹
        let d : figureEightHTriangulation.Edge :=
          figureEightHTriangulation.edge (0 : Fin 3) ⟨{2, 3}, rfl⟩
        ∃ Z : figureEightHTriangulation.Shape → ℂ,
          (∀ α : figureEightHTriangulation.Shape, α.HasPartitionValue b (Z α)) ∧
          Tendsto (fun α : figureEightHTriangulation.Shape => Complex.faddeevPhiC b
                (((π - α.weight d : ℝ) : ℂ) / (2 * π * Complex.I * Real.sqrt ħ)) * Z α *
              Complex.exp (-(Complex.I *
                (MvPolynomial.eval (fun q => α.angle q.1 q.2) p : ℝ)) / ħ))
            (comap OrderedTriangulation.Shape.weight
              (𝓝 (Function.update (fun _ : figureEightHTriangulation.Edge => 2 * π) d 0)))
            (𝓝 (Complex.exp (-(π * Complex.I) / 12) * StateIntegral.dilogRatioIntegral b ε)) :=
  figureEightH_isHTriangulation.exists_partitionValue

/-! ## The knot `5₂` -/

/-- The table of gluings is that on which the partition functions are computed. -/
theorem fiveTwo_isIdealTriangulation :
    IsIdealTriangulation fiveTwoTriangulation (Equiv.refl (Fin 3)) 1 :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- The classes of the edges `01`, `02`, `03`, `12`, `13`, `23` of the three tetrahedra. -/
def fiveTwoEdges : Fin 3 → Fin 6 → Fin 3 :=
  ![![0, 1, 2, 1, 0, 2], ![0, 2, 2, 0, 1, 1], ![1, 0, 2, 2, 2, 1]]

/-- The edges of the tetrahedra that are identified: there are as many edges as tetrahedra. -/
theorem fiveTwo_edge_eq_iff (k l : Fin 3) (q r : Fin 6) :
    fiveTwoTriangulation.edge k (tetEdge q) = fiveTwoTriangulation.edge l (tetEdge r) ↔
      fiveTwoEdges k q = fiveTwoEdges l r := by
  obtain ⟨E, hE⟩ := fiveTwo_isIdealTriangulation.exists_edges
  exact ((hE k q).congr_left.trans (hE l r).congr_right).trans E.apply_eq_iff_eq

/-- The variables of the sides in the integral of Andersen and Kashaev for the complement of `5₂`:
the left tetrahedron has the sides `(z, u, w, x)`, the right one `(x, y, v, w)` and the top one
`(y, v, u, z)`. -/
theorem fiveTwo_faces :
    ∃ e : Fin 6 ≃ fiveTwoTriangulation.Face, ∀ (k : Fin 3) i, fiveTwoTriangulation.face k i =
      e ((![![0, 1, 2, 3], ![3, 4, 5, 2], ![4, 5, 1, 0]] : Fin 3 → Fin 4 → Fin 6) k i) :=
  exists_faceEquiv (X := fiveTwoTriangulation) (Equiv.refl (Fin 3))
    (P := fun k i => fiveTwoTriangulation.partner (k, i)) (fun _ _ => rfl) _
    (by unfold fiveTwoTriangulation; decide) (by unfold fiveTwoTriangulation; decide) (by decide)

/-- The ideal triangulation of the complement of `5₂` has one vertex. -/
theorem fiveTwo_vertex (x y : Fin 3 × Fin 4) :
    Relation.EqvGen (VertexStep fiveTwoTriangulation) x y :=
  eqvGen_of_rank (α := Fin 3 × Fin 4) (0, 0)
    (fun x => (![![(0, 0), (1, 1), (2, 1), (2, 2)], ![(0, 0), (0, 0), (0, 1), (0, 2)],
      ![(0, 0), (1, 0), (1, 1), (0, 3)]] : Fin 3 → Fin 4 → Fin 3 × Fin 4) x.1 x.2)
    (fun x => (![![0, 2, 3, 3], ![1, 1, 3, 4], ![1, 2, 2, 4]] : Fin 3 → Fin 4 → ℕ) x.1 x.2)
    (by unfold VertexStep fiveTwoTriangulation; decide) x y

/-- The link of the vertex of the ideal triangulation of the complement of `5₂` has the Euler
characteristic of a torus. -/
theorem fiveTwo_linkCharacteristic : linkCharacteristic fiveTwoTriangulation = 0 := by
  obtain ⟨E, -⟩ := fiveTwo_isIdealTriangulation.exists_edges
  obtain ⟨F, -⟩ := fiveTwo_faces
  have h : Nat.card fiveTwoTriangulation.Tet = 3 := Nat.card_fin 3
  rw [linkCharacteristic, ← Nat.card_congr E, ← Nat.card_congr F, h, Nat.card_fin, Nat.card_fin]
  rfl

/-- The balancing conditions of Andersen and Kashaev: with the angles `a`, `b`, `c` at the edges
`01`, `02`, `03` a shape is fully balanced exactly when `2a₃ = a₁ + c₂` and `b₃ = c₁ + b₂`. -/
theorem fiveTwo_isFullyBalanced_iff (α : fiveTwoTriangulation.Shape) :
    α.IsFullyBalanced ↔
      2 * α.angle (2 : Fin 3) 0 = α.angle (0 : Fin 3) 0 + α.angle (1 : Fin 3) 2 ∧
      α.angle (2 : Fin 3) 1 = α.angle (0 : Fin 3) 2 + α.angle (1 : Fin 3) 1 := by
  refine ⟨fiveTwo_isIdealTriangulation.angle_eq_of_isFullyBalanced, fun h => ?_⟩
  obtain ⟨E, hE⟩ := fiveTwo_isIdealTriangulation.exists_edges
  let τ : Fin 3 ≃ fiveTwoTriangulation.Tet := Equiv.refl (Fin 3)
  have hs : ∀ k : Fin 3, α.angle (τ k) 0 + α.angle (τ k) 1 + α.angle (τ k) 2 = π := fun k => by
    rw [← α.sum_angle (τ k), Fin.sum_univ_three]
  have h1 : 2 * α.angle (τ 2) 0 = α.angle (τ 0) 0 + α.angle (τ 1) 2 := h.1
  have h2 : α.angle (τ 2) 1 = α.angle (τ 0) 2 + α.angle (τ 1) 1 := h.2
  refine fun d => ⟨fun t i q hb => absurd hb
    ((by decide : ∀ (t : Fin 3) (i : Fin 4), idealPartner t i ≠ (t, i)) t i), ?_⟩
  obtain ⟨c, rfl⟩ := E.surjective d
  rw [weight_eq_sum τ hE]
  fin_cases c <;> simp [Fin.sum_univ_succ, idealEdges, pairNumber] <;>
    linarith [hs 0, hs 1, hs 2]

/-- Some shape is fully balanced, and the regular one is not. -/
theorem fiveTwo_isFullyBalanced_example :
    (∃ α : fiveTwoTriangulation.Shape, α.IsFullyBalanced) ∧
      ∃ α : fiveTwoTriangulation.Shape, ¬ α.IsFullyBalanced := by
  refine ⟨⟨⟨fun t => (![![π / 4, π / 2, π / 4], ![π / 2, π / 4, π / 4], ![π / 4, π / 2, π / 4]] :
      Fin 3 → Fin 3 → ℝ) t, fun (t : Fin 3) j => ?_, fun (t : Fin 3) => ?_⟩,
      (fiveTwo_isFullyBalanced_iff _).2 ?_⟩,
    ⟨⟨fun _ _ => π / 3, fun _ _ => by positivity, fun _ => by simp; ring⟩, fun h => ?_⟩⟩
  · fin_cases t <;> fin_cases j <;> simp <;> positivity
  · fin_cases t <;> simp [Fin.sum_univ_three] <;> ring
  · constructor <;> simp <;> ring
  · have := ((fiveTwo_isFullyBalanced_iff _).1 h).2
    simp only at this
    linarith [Real.pi_pos]

/-- The partition values of fully balanced shapes are the Fourier integrals of the function `χ` of
Andersen and Kashaev, `waveProfile`, at `λ = a₁ - c₁ + b₂ - a₃` and up to a quadratic phase. -/
theorem fiveTwo_partitionValue :
    ∃ p : MvPolynomial (fiveTwoTriangulation.Tet × Fin 3) ℝ, p.totalDegree ≤ 2 ∧
      ∀ (b : ℝ) (α : fiveTwoTriangulation.Shape), 0 < b → α.IsFullyBalanced →
        let ħ : ℝ := ((b + b⁻¹) ^ 2)⁻¹
        let l : ℝ := α.angle (0 : Fin 3) 0 - α.angle (0 : Fin 3) 2 + α.angle (1 : Fin 3) 1 -
          α.angle (2 : Fin 3) 0
        α.HasPartitionValue b (Complex.exp (Complex.I *
            (MvPolynomial.eval (fun q => α.angle q.1 q.2) p : ℝ) / ħ) *
          ∫ x : ℝ, waveProfile b x * Real.exp (-(x * l) / Real.sqrt ħ)) := by
  obtain ⟨p, hp, h⟩ := fiveTwo_isIdealTriangulation.exists_partitionValue
  refine ⟨p, hp, fun b α hb hα => ?_⟩
  have := (h b (isParameter_ofReal hb) α hα).2
  rw [← Complex.ofReal_inv, ← Complex.ofReal_add, Complex.ofReal_re] at this
  simp only [signedProfile, if_true] at this
  exact this

/-- The table of gluings is that on which the partition function is computed. -/
theorem fiveTwoH_isHTriangulation :
    IsHTriangulation fiveTwoHTriangulation (Equiv.refl (Fin 4)) 1 :=
  ⟨rfl, fun k => by fin_cases k <;> rfl, fun _ _ => rfl⟩

/-- The classes of the edges `01`, `02`, `03`, `12`, `13`, `23` of the four tetrahedra. -/
def fiveTwoHEdges : Fin 4 → Fin 6 → Fin 5 :=
  ![![1, 2, 3, 2, 3, 0], ![1, 2, 4, 2, 1, 4], ![1, 4, 4, 1, 3, 3], ![2, 1, 4, 4, 4, 3]]

/-- The edges of the tetrahedra that are identified: the edge of the knot with no other one. -/
theorem fiveTwoH_edge_eq_iff (k l : Fin 4) (q r : Fin 6) :
    fiveTwoHTriangulation.edge k (tetEdge q) = fiveTwoHTriangulation.edge l (tetEdge r) ↔
      fiveTwoHEdges k q = fiveTwoHEdges l r := by
  obtain ⟨E, hE⟩ := fiveTwoH_isHTriangulation.exists_edges
  exact ((hE k q).congr_left.trans (hE l r).congr_right).trans E.apply_eq_iff_eq

/-- Without the central tetrahedron, its last two sides joined to each other, the H-triangulation is
the ideal triangulation of the complement of `5₂`. -/
theorem fiveTwoH_remove_central (k : Fin 3) (i : Fin 4) :
    let P : Fin 4 × Fin 4 → Fin 4 × Fin 4 := fiveTwoHTriangulation.partner
    let s := P (k.succ, i)
    let s' : Fin 3 × Fin 4 := fiveTwoTriangulation.partner (k, i)
    (if s.1 = 0 then P (0, Equiv.swap 2 3 s.2) else s) = (Fin.succ s'.1, s'.2) ∧
      fiveTwoHTriangulation.sign k.succ = fiveTwoTriangulation.sign k := by
  revert k i
  unfold fiveTwoHTriangulation fiveTwoTriangulation
  decide

/-- The H-triangulation of `5₂` has one vertex. -/
theorem fiveTwoH_vertex (x y : Fin 4 × Fin 4) :
    Relation.EqvGen (VertexStep fiveTwoHTriangulation) x y :=
  eqvGen_of_rank (α := Fin 4 × Fin 4) (0, 3)
    (fun x => (![![(0, 1), (2, 2), (1, 2), (0, 3)], ![(0, 0), (0, 1), (3, 1), (3, 3)],
      ![(1, 0), (3, 2), (1, 3), (0, 3)], ![(1, 1), (2, 0), (1, 3), (2, 3)]] :
        Fin 4 → Fin 4 → Fin 4 × Fin 4) x.1 x.2)
    (fun x => (![![6, 5, 11, 0], ![7, 6, 10, 3], ![8, 5, 4, 1], ![7, 9, 4, 2]] :
      Fin 4 → Fin 4 → ℕ) x.1 x.2)
    (by unfold VertexStep fiveTwoHTriangulation; decide) x y

/-- The H-triangulation of `5₂` has eight faces, one of them glued from two sides of the central
tetrahedron. -/
theorem fiveTwoH_faces :
    ∃ e : Fin 8 ≃ fiveTwoHTriangulation.Face, ∀ (k : Fin 4) i, fiveTwoHTriangulation.face k i =
      e ((![![0, 0, 1, 2], ![3, 4, 5, 2], ![1, 6, 7, 5], ![6, 7, 4, 3]] :
        Fin 4 → Fin 4 → Fin 8) k i) :=
  exists_faceEquiv (X := fiveTwoHTriangulation) (Equiv.refl (Fin 4))
    (P := fun k i => fiveTwoHTriangulation.partner (k, i)) (fun _ _ => rfl) _
    (by unfold fiveTwoHTriangulation; decide) (by unfold fiveTwoHTriangulation; decide) (by decide)

/-- The link of the vertex of the H-triangulation of `5₂` has the Euler characteristic of a
sphere. -/
theorem fiveTwoH_linkCharacteristic : linkCharacteristic fiveTwoHTriangulation = 2 := by
  obtain ⟨E, -⟩ := fiveTwoH_isHTriangulation.exists_edges
  obtain ⟨F, -⟩ := fiveTwoH_faces
  have h : Nat.card fiveTwoHTriangulation.Tet = 4 := Nat.card_fin 4
  rw [linkCharacteristic, ← Nat.card_congr E, ← Nat.card_congr F, h, Nat.card_fin, Nat.card_fin]
  rfl

/-- The weights of the five edges: that of the knot is an angle `a₀` of the central tetrahedron, and
the others are balanced when this angle is `0` under the conditions `a₁ = c₂ = a₃` and
`b₃ = c₁ + b₂` of Andersen and Kashaev. -/
theorem fiveTwoH_weights :
    ∃ E : Fin 5 ≃ fiveTwoHTriangulation.Edge,
      E 0 = fiveTwoHTriangulation.edge (0 : Fin 4) ⟨{2, 3}, rfl⟩ ∧
      ∀ α : fiveTwoHTriangulation.Shape,
        let a : Fin 4 → ℝ := fun k => α.angle k 0
        let b : Fin 4 → ℝ := fun k => α.angle k 1
        let c : Fin 4 → ℝ := fun k => α.angle k 2
        α.weight (E 0) = a 0 ∧
        α.weight (E 1) = 2 * π + a 0 + (b 3 - c 1 - b 2) ∧
        α.weight (E 2) = 2 * π - a 0 - (a 1 - a 3) ∧
        α.weight (E 3) = 2 * π - a 0 - (c 2 - a 3) ∧
        α.weight (E 4) = 2 * π - (b 3 - c 1 - b 2) + (a 1 - a 3) + (c 2 - a 3) := by
  obtain ⟨E, hE⟩ := fiveTwoH_isHTriangulation.exists_edges
  refine ⟨E, (hE 0 5).symm, fun α => ?_⟩
  let τ : Fin 4 ≃ fiveTwoHTriangulation.Tet := Equiv.refl (Fin 4)
  have hs : ∀ k : Fin 4, α.angle (τ k) 0 + α.angle (τ k) 1 + α.angle (τ k) 2 = π := fun k => by
    rw [← α.sum_angle (τ k), Fin.sum_univ_three]
  change α.weight (E 0) = α.angle (τ 0) 0 ∧
    α.weight (E 1) = 2 * π + α.angle (τ 0) 0 +
      (α.angle (τ 3) 1 - α.angle (τ 1) 2 - α.angle (τ 2) 1) ∧
    α.weight (E 2) = 2 * π - α.angle (τ 0) 0 - (α.angle (τ 1) 0 - α.angle (τ 3) 0) ∧
    α.weight (E 3) = 2 * π - α.angle (τ 0) 0 - (α.angle (τ 2) 2 - α.angle (τ 3) 0) ∧
    α.weight (E 4) = 2 * π - (α.angle (τ 3) 1 - α.angle (τ 1) 2 - α.angle (τ 2) 1) +
      (α.angle (τ 1) 0 - α.angle (τ 3) 0) + (α.angle (τ 2) 2 - α.angle (τ 3) 0)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [weight_eq_sum τ hE] <;>
    simp [Fin.sum_univ_succ, hEdges, pairNumber] <;>
    linarith [hs 0, hs 1, hs 2, hs 3]

open Classical in
/-- Every shape of the H-triangulation of `5₂` has a partition value.  Renormalised by the
dilogarithm of the weight of the knot and up to a quadratic phase it tends to `exp (-iπ/12) χ(0)`, as
Andersen and Kashaev find, when the weights tend to `0` on the knot and to `2π` on the other
edges. -/
theorem fiveTwoH_partitionValue :
    ∃ p : MvPolynomial (fiveTwoHTriangulation.Tet × Fin 3) ℝ, p.totalDegree ≤ 2 ∧
      ∀ b : ℝ, 0 < b →
        let ħ : ℝ := ((b + b⁻¹) ^ 2)⁻¹
        let d : fiveTwoHTriangulation.Edge := fiveTwoHTriangulation.edge (0 : Fin 4) ⟨{2, 3}, rfl⟩
        ∃ Z : fiveTwoHTriangulation.Shape → ℂ,
          (∀ α : fiveTwoHTriangulation.Shape, α.HasPartitionValue b (Z α)) ∧
          Tendsto (fun α : fiveTwoHTriangulation.Shape => Complex.faddeevPhiC b
                (((π - α.weight d : ℝ) : ℂ) / (2 * π * Complex.I * Real.sqrt ħ)) * Z α *
              Complex.exp (-(Complex.I *
                (MvPolynomial.eval (fun q => α.angle q.1 q.2) p : ℝ)) / ħ))
            (comap OrderedTriangulation.Shape.weight
              (𝓝 (Function.update (fun _ : fiveTwoHTriangulation.Edge => 2 * π) d 0)))
            (𝓝 (Complex.exp (-(π * Complex.I) / 12) * waveProfile b 0)) := by
  obtain ⟨p, hp, h⟩ := fiveTwoH_isHTriangulation.exists_partitionValue
  refine ⟨p, hp, fun b hb => ?_⟩
  have := h b (isParameter_ofReal hb)
  rw [← Complex.ofReal_inv, ← Complex.ofReal_add, Complex.ofReal_re] at this
  simp only [signedProfile, if_true] at this
  exact this

end FurtherTheory.KnotTriangulations

end
