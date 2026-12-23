import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.FramedCircleClosed

/-!
# The half of the closed framed circle

The closed framed circle of `Canon.Lemmas.Bordism.Higher.FramedCircleClosed`, the unit circle of
the plane of the first two coordinates of `ℝ^∞` with no box direction, meets the hyperplane of
`ℝ^∞` where the first coordinate vanishes in the two points `(0, 1)` and `(0, -1)`, and there
its tangent line is the line of the first coordinate.  So its part in the closed half-space is a
bordism with coloured boundary and no direction: a compact framed manifold of dimension one
whose boundary, the two points, is all coloured.

## Main definitions

* `HigherBord.PBordStrBdryGamma.halfClosedCircle`: the half of the closed framed circle, an
  object of the bordisms with coloured boundary.

## Main results

* `HigherBord.StrSimplex.isTransverse_graphInf`: without box directions, transversality to the
  hyperplane is a condition on the vertical tangent spaces at the points of the hyperplane.
* `HigherBord.GraphInf.isTransverse_closedCircle`: the closed framed circle crosses the
  hyperplane transversally.
* `HigherBord.PBordStrBdryGamma.halfClosedCircle_nonempty`,
  `HigherBord.PBordStrBdryGamma.colouredBoundary_halfClosedCircle_nonempty`: the half circle
  and its coloured boundary are not empty.
* `HigherBord.PBordStrBdryGamma.support_halfClosedCircle`,
  `HigherBord.PBordStrBdryGamma.support_colouredBoundary_halfClosedCircle`: the manifold of the
  half circle and the two points of its coloured boundary.
-/

open CategoryTheory Opposite Bundle

namespace HigherBord

section General

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The first coordinate in `ℝ^∞` of a vector of `ℝ^r`, `r > 0`, extended by zero is its first
coordinate. -/
theorem extendZero_zero {r : ℕ} (hr : 0 < r) (v : Fin r → ℝ) :
    extendZero r v 0 = v ⟨0, hr⟩ := by
  simp [extendZero, hr]

/-- A structured simplex without box directions crosses the hyperplane of `ℝ^∞` transversally
as soon as, at each of its points on the hyperplane, some vertical tangent vector has a first
coordinate different from `0`: there are no cuts to look at. -/
theorem StrSimplex.isTransverse_graphInf {r n l : ℕ} {k : Fin 0 → ℕ} (hr : 0 < r)
    (σ : StrSimplex F E r n 0 k l) (I : ∀ i : Fin 0, IntSimplex (k i) l)
    (h : ∀ x ∈ σ.M, x.1 ⟨0, hr⟩ = 0 → ∃ u ∈ verticalSpace σ.M x, u.1 ⟨0, hr⟩ ≠ 0) :
    GraphInf.IsTransverse I σ.graphInf := by
  refine ⟨?_, fun i => i.elim0⟩
  rintro _ ⟨q, rfl⟩ h0
  have hx0 : q.1.1.1 ⟨0, hr⟩ = 0 := (extendZero_zero hr q.1.1.1).symm.trans h0
  obtain ⟨u, hu, hu0⟩ := h q.1.1 q.2.1 hx0
  refine ⟨_, ⟨⟨(q.1.1, u), q.2.1, hu⟩, rfl⟩, rfl, ?_⟩
  show extendZero r u.1 0 ≠ 0
  rw [extendZero_zero hr]
  exact hu0

end General

/-! ### The closed framed circle and the hyperplane -/

/-- The triples of the graph of the closed framed circle: a point `x` of the unit circle, a
vector `u` orthogonal to the radius through `x`, and the value of the framing form on `u`. -/
theorem StrSimplex.mem_graphInf_closedCircle
    (z : GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      0 0) :
    z ∈ StrSimplex.closedCircle.graphInf ↔
      ∃ (x : Total 2 0 0) (u : (Fin 2 → ℝ) × (Fin 0 → ℝ)), x ∈ closedCircleSet ∧
        x.1 0 * u.1 0 + x.1 1 * u.1 1 = 0 ∧
          z = ((x.toInf, (extendZero 2 u.1, u.2)), ⟨PUnit.unit, closedCircleFraming x u⟩) := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1.1, q.1.2, q.2.1, (mem_verticalSpace_closedCircleSet q.2.1 q.1.2).1 q.2.2, rfl⟩
  · rintro ⟨x, u, hx, hu, rfl⟩
    exact ⟨⟨(x, u), hx, (mem_verticalSpace_closedCircleSet hx u).2 hu⟩, rfl⟩

/-- The closed framed circle crosses the hyperplane of `ℝ^∞` transversally: at its two points
on the hyperplane the vector `(1, 0)` is tangent to it. -/
theorem GraphInf.isTransverse_closedCircle :
    GraphInf.IsTransverse (k := fun _ : Fin 0 => 0) (fun i : Fin 0 => i.elim0)
      (PBordFrGamma.closedCircle.1.2 0) := by
  refine StrSimplex.isTransverse_graphInf (Nat.succ_pos 1) StrSimplex.closedCircle _
    fun x hx hx0 => ⟨(![1, 0], 0), ?_, one_ne_zero⟩
  have hx0' : x.1 0 = 0 := hx0
  refine (mem_verticalSpace_closedCircleSet hx _).2 ?_
  show x.1 0 * 1 + x.1 1 * 0 = 0
  rw [hx0']
  ring

/-- The half of the closed framed circle in the closed half-space of `ℝ^∞`: an object of the
bordisms with coloured boundary and a framing, with no direction.  Its graph is the part of the
graph of the closed framed circle over the half-space. -/
noncomputable def PBordStrBdryGamma.halfClosedCircle :
    HigherCat.NUpleSimplicialSpace.Obj ((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0).obj (1 : ℕ)) :=
  ⟨(fun i => i.elim0, fun _ => PBordFrGamma.closedCircle.1.2 0 ∩
    GraphInf.halfSpace (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 0 0),
    PBordFrGamma.closedCircle, rfl, fun _ => GraphInf.isTransverse_closedCircle, fun _ => rfl⟩

/-- The graph of the half circle is the part of the graph of the closed framed circle over the
half-space. -/
theorem PBordStrBdryGamma.halfClosedCircle_graph :
    PBordStrBdryGamma.halfClosedCircle.1.2 0 = PBordFrGamma.closedCircle.1.2 0 ∩
      GraphInf.halfSpace (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 0 0 :=
  rfl

/-- The point `(a, b)` of the plane `ℝ^2` over the extended `0`-simplex, with no box
coordinate. -/
noncomputable def closedPlanePoint (a b : ℝ) : Total 2 0 0 := (![a, b], 0, ExtSimplex.vertex 0)

/-- The graph of the closed framed circle over the point `(a, b)` of the unit circle contains
the zero vector. -/
theorem StrSimplex.zero_mem_graphInf_closedCircle {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    (((closedPlanePoint a b).toInf, (extendZero 2 (0 : Fin 2 → ℝ), (0 : Fin 0 → ℝ))),
        (⟨PUnit.unit, closedCircleFraming (closedPlanePoint a b) (0, 0)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ∈
      StrSimplex.closedCircle.graphInf := by
  refine (StrSimplex.mem_graphInf_closedCircle _).2 ⟨closedPlanePoint a b, (0, 0), h, ?_, rfl⟩
  show (closedPlanePoint a b).1 0 * (0 : ℝ) + (closedPlanePoint a b).1 1 * (0 : ℝ) = 0
  ring

/-- The first coordinate in `ℝ^∞` of the point `(a, b)` of the plane is `a`. -/
theorem closedPlanePoint_toInf_zero (a b : ℝ) : (closedPlanePoint a b).toInf.1 0 = a := by
  show extendZero 2 ![a, b] 0 = a
  rw [extendZero_zero (Nat.succ_pos 1)]
  rfl

/-- Every point of the plane over the extended `0`-simplex, with no box coordinate, is a point
`(a, b)`. -/
theorem eq_closedPlanePoint (x : Total 2 0 0) : x = closedPlanePoint (x.1 0) (x.1 1) := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  fin_cases i <;> rfl

/-- The half of the closed framed circle is not empty: it contains the point `(1, 0)`. -/
theorem PBordStrBdryGamma.halfClosedCircle_nonempty :
    (PBordStrBdryGamma.halfClosedCircle.1.2 0).Nonempty := by
  refine ⟨_, StrSimplex.zero_mem_graphInf_closedCircle (a := 1) (b := 0) (by norm_num), ?_⟩
  show (0 : ℝ) ≤ (closedPlanePoint 1 0).toInf.1 0
  rw [closedPlanePoint_toInf_zero]
  exact zero_le_one

/-- The coloured boundary of the half of the closed framed circle is not empty: it contains
the point `(0, 1)` of the hyperplane. -/
theorem PBordStrBdryGamma.colouredBoundary_halfClosedCircle_nonempty :
    (StableBdryTuple.colouredBoundary PBordStrBdryGamma.halfClosedCircle 0).Nonempty := by
  refine ⟨_, ⟨StrSimplex.zero_mem_graphInf_closedCircle (a := 0) (b := 1) (by norm_num), ?_⟩,
    closedPlanePoint_toInf_zero 0 1⟩
  show (0 : ℝ) ≤ (closedPlanePoint 0 1).toInf.1 0
  rw [closedPlanePoint_toInf_zero]

/-- The manifold of the half of the closed framed circle is the part of the unit circle whose
first coordinate is not negative. -/
theorem PBordStrBdryGamma.support_halfClosedCircle :
    GraphInf.support (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
        (PBordStrBdryGamma.halfClosedCircle.1.2 0) =
      Total.toInf '' {x | x ∈ closedCircleSet ∧ 0 ≤ x.1 0} := by
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
    obtain ⟨x, u, hx, -, rfl⟩ := (StrSimplex.mem_graphInf_closedCircle z).1 hz
    exact ⟨x, ⟨hx, (extendZero_zero (Nat.succ_pos 1) x.1).symm.le.trans' hz0⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    rw [eq_closedPlanePoint x] at hx ⊢
    exact ⟨_, ⟨StrSimplex.zero_mem_graphInf_closedCircle hx,
      hx0.trans (closedPlanePoint_toInf_zero _ _).symm.le⟩, rfl⟩

/-- The manifold of the coloured boundary of the half of the closed framed circle consists of
the two points `(0, 1)` and `(0, -1)`. -/
theorem PBordStrBdryGamma.support_colouredBoundary_halfClosedCircle :
    GraphInf.support (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
        (StableBdryTuple.colouredBoundary PBordStrBdryGamma.halfClosedCircle 0) =
      {(closedPlanePoint 0 1).toInf, (closedPlanePoint 0 (-1)).toInf} := by
  ext y
  constructor
  · rintro ⟨z, ⟨⟨hz, -⟩, hz0⟩, rfl⟩
    obtain ⟨x, u, hx, -, rfl⟩ := (StrSimplex.mem_graphInf_closedCircle z).1 hz
    have h0 : x.1 0 = 0 := (extendZero_zero (Nat.succ_pos 1) x.1).symm.trans hz0
    have hx' : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := hx
    have h1 : x.1 1 ^ 2 = 1 := by rw [h0] at hx'; linarith
    show x.toInf ∈ _
    rw [eq_closedPlanePoint x, h0]
    rcases mul_self_eq_one_iff.mp ((sq (x.1 1)).symm.trans h1) with h | h
    · rw [h]
      exact Or.inl rfl
    · rw [h]
      exact Or.inr rfl
  · have key : ∀ b : ℝ, b ^ 2 = 1 → (closedPlanePoint 0 b).toInf ∈
        GraphInf.support (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
          (StableBdryTuple.colouredBoundary PBordStrBdryGamma.halfClosedCircle 0) := by
      intro b hb
      refine ⟨_, ⟨⟨StrSimplex.zero_mem_graphInf_closedCircle (a := 0) (b := b) (by linarith), ?_⟩,
        closedPlanePoint_toInf_zero 0 b⟩, rfl⟩
      show (0 : ℝ) ≤ (closedPlanePoint 0 b).toInf.1 0
      rw [closedPlanePoint_toInf_zero]
    rintro (rfl | rfl)
    · exact key 1 (by norm_num)
    · exact key (-1) (by norm_num)

end HigherBord
