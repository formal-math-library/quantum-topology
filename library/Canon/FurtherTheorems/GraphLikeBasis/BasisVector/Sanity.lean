/-
Tests of the vectors of the graph-like bases.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatUnique
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FreeGraphs
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.PlanarProduct
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ThreeLoops
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.TwoLoopsValue
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.VectorsExist
import Canon.FurtherTheorems.GraphLikeBasis.BasisVector
import Canon.FurtherTheorems.GraphLikeBasis.PlanarProduct.Sanity

/-!
# Tests for the vectors of the graph-like bases

For the small colourings of lollipop trees the vectors are those of
`FurtherTheorems.GraphLikeBasis.IsGraphLikeVector` in the presentations of
`FurtherTheorems.GraphLikeBasis.IsPlanarProduct`; without coloured points they are the vectors of the
graph-like elements of the skein module.  Each small colouring has at most one vector, with coloured
points too.  The ball has its own vector, when the vertex lies inside, and none when it is raised
above level zero.

For the solid torus at `p = 2`, where links that are not empty have no vector, the loop coloured `a`
has `(2 (1 - A²)⁻¹) ^ a` times the vector of the solid torus.  At `p = 3`, where all links in it
pair to `1` with the other solid torus, its vector pairs to `(3 (1 - A²)⁻¹) ^ a`.  At odd `p ≥ 5`
the loops coloured zero and one have independent vectors, that of the solid torus and
`(1 - A²)⁻¹ (2 + z)` times it.  For the ball with an arc coloured one it is a flat band, which is
not zero at `p = 3`.

In the handlebody round two loops and a stick each small colouring has a vector.  At `p = 3` that of
loops coloured one and a stick coloured two pairs to zero with the rest of the 3-sphere: the two
coefficients of the idempotent on the stick cancel.  At `p = 4` some functional is zero or one on
the links in this handlebody and `(1 - A²)⁻¹` on that vector, and so for three loops in genus three.

Each small colouring of a loop with a stick has a vector of the torus with a coloured point.  With
such a point on a surface of genus one or two the trunk lowers the power of `1 - A²`.
-/

namespace FurtherTheorems.GraphLikeBasis.BasisVectorSanity

open scoped Manifold ContDiff
open BordismB Set Skein WRT Ball FlatLinks GraphLikeBasis.Sanity PlanarProductSanity

section General

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ} {G : StripGraph F nV nE} {loop : Fin g → Fin nE}
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {S E : ExtendedSurface}
  [IsEmpty E.surface.carrier] {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}

/-- The vectors are the combinations of flat vectors in the presentations of the handlebody as a
product. -/
theorem isBasisVector_iff {P : BandedPoints S} {p : ℕ} {A : ℂˣ} {σ : Fin nE → ℕ}
    {v : PointStateSpace p A P} : IsBasisVector G loop o point H κ σ v ↔
      IsPlanarProduct g G o point P H κ ∧ IsFlatGraphVector G loop H κ σ v :=
  Iff.rfl

/-- Link with `FurtherTheorems.GraphLikeBasis.IsGraphLikeVector`: for the small colourings of a
lollipop tree and a handlebody which is a product round it, both say the same. -/
theorem isBasisVector_iff_isGraphLikeVector [T2Space F] {P : BandedPoints S} {p : ℕ} {A : ℂˣ}
    {σ : Fin nE → ℕ} {v : PointStateSpace p A P} (hG : IsLollipopTree G loop)
    (hκ : IsPlanarProduct g G o point P H κ) (hσ : σ ∈ lollipopColourings G loop p point) :
    IsBasisVector G loop o point H κ σ v ↔ IsGraphLikeVector G loop o point H κ σ v :=
  ⟨fun h => ⟨Or.inl hG, hκ.isPlanarHandlebody, hσ, h.2⟩, fun h => ⟨hκ, h.eq_sum⟩⟩

/-- **One vector for each colouring.**  Where `θ_p` has one value on every closed manifold, the
vector does not depend on the states, levels and tangles that it is built of, with coloured points
too. -/
theorem isBasisVector_unique [T2Space F] {P : BandedPoints S} {p : ℕ} {A : ℂˣ}
    (hu : HasUniqueValues p A) (hG : g = 0 ∨ IsLollipopTree G loop) {σ : Fin nE → ℕ}
    (hσ : σ ∈ lollipopColourings G loop p point) {v v' : PointStateSpace p A P}
    (h : IsBasisVector G loop o point H κ σ v) (h' : IsBasisVector G loop o point H κ σ v') :
    v = v' := by
  have hκ := h.1
  have hG : IsGraphLikeTree G loop := by
    refine hG.symm.imp_right ?_
    rintro rfl
    exact ⟨rfl, hκ.graph.1, hκ.graph.2.1, hκ.graph.2.2.imp_left And.right⟩
  exact IsFlatGraphVector.unique hu hG hκ.isPlanarHandlebody.isFlatPresentation hσ h.2 h'.2

/-- At `p = 3` and `A = exp (π i / 3)` each small colouring has at most one vector, with no
hypothesis on values. -/
theorem isBasisVector_unique_three [T2Space F] {P : BandedPoints S} {A : ℂˣ}
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) (hG : g = 0 ∨ IsLollipopTree G loop)
    {σ : Fin nE → ℕ} (hσ : σ ∈ lollipopColourings G loop 3 point) {v v' : PointStateSpace 3 A P}
    (h : IsBasisVector G loop o point H κ σ v) (h' : IsBasisVector G loop o point H κ σ v') :
    v = v' :=
  isBasisVector_unique (BandedPointsSanity.hasUniqueValues_three A hA) hG hσ h h'

/-- **Link with the skein module.**  Without coloured points the inside of the handlebody is the
thickened surface, and the vector is that of the graph-like element. -/
theorem exists_eq_of_isBasisVector [T2Space F]
    (hκ : IsPlanarProduct g G o point (BandedPoints.empty S) H κ) :
    ∃ ι : F × ℝ → H.toBordismB.carrier,
      (IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι ∧ Function.Injective ι ∧
        (thickenedOrientation o).Preserves H.toBordismB.orientation ι ∧
        range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ) ∧
      ∀ (p : ℕ) (A : ℂˣ) (Φ : SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
        PointStateSpace p A (BandedPoints.empty S)), PointStateSpace.IsSkeinVectorMap H Φ →
          ∀ σ x v, IsGraphLikeElement G loop o A σ x → IsBasisVector G loop o point H κ σ v →
            v = Φ (SkeinModule.map (thickenedOrientation o) H.toBordismB.orientation ℂ A ι x) := by
  obtain ⟨ι, hι, h⟩ := exists_eq_of_isFlatGraphVector (loop := loop) hκ.isPlanarHandlebody
  exact ⟨ι, hι, fun p A Φ hΦ σ x v hx hv => h p A Φ hΦ σ x v hx hv.2⟩

end General

/-- In genus zero without points the one vector is that of the ball, at every level `p`, when the
disc of the vertex lies inside the ball. -/
theorem isBasisVector_dot_iff (B : CGP.UnitBall.Model) {r : ℝ} (hr : 1 ≤ r)
    (c : EuclideanSpace ℝ (Fin 2)) (point : Fin 1 → ℕ) (p : ℕ) (A : ℂˣ) (σ : Fin 0 → ℕ)
    (v : PointStateSpace p A (BandedPoints.empty SpherePoints.sphereSurface)) :
    IsBasisVector (dot c) (Fin.elim0 : Fin 0 → Fin 0) (Manifold.Orientation.euclidean 2) point
      (ball B) (present B r) σ v ↔ ‖c‖ + 1 / 2 < r ∧ v = emptyVector p A (ball B) := by
  rw [isBasisVector_iff, isPlanarProduct_dot_iff B hr, RingVectors.isFlatGraphVector_iff_of_isEmpty
    (fun e => e.elim0) (by simp [relLollipopFactor]) (fun i => i.elim0)]
  simp

/-- The raised ball has no vector: its graph lies halfway up. -/
theorem isBasisVector_raise_iff (B : CGP.UnitBall.Model) (point : Fin 1 → ℕ) (a : ℝ) (p : ℕ)
    (A : ℂˣ) (σ : Fin 0 → ℕ)
    (v : PointStateSpace p A (BandedPoints.empty SpherePoints.sphereSurface)) :
    IsBasisVector (dot 0) (Fin.elim0 : Fin 0 → Fin 0) (Manifold.Orientation.euclidean 2) point
      (ball B) (fun w => ((present B 1 w).1, (present B 1 w).2 + a)) σ v ↔
        a = 0 ∧ v = emptyVector p A (ball B) := by
  rw [isBasisVector_iff, isPlanarProduct_raise_iff, RingVectors.isFlatGraphVector_iff_of_isEmpty
    (fun e => e.elim0) (by simp [relLollipopFactor]) (fun i => i.elim0)]

/-- **Values for the solid torus.**  At `p = 2` and `A⁴ = -1`, where links that are not empty have
no vector, the vector of the loop coloured `a` is `(2 (1 - A²)⁻¹) ^ a` times that of the solid
torus, which is not zero. -/
theorem isBasisVector_ring_two :
    ∃ (o : Manifold.Orientation (𝓡 2) RingGraph.region)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (κ : H.toBordismB.carrier → RingGraph.region × ℝ),
      ∀ A : ℂˣ, (A : ℂ) ^ 4 = -1 → emptyVector 2 A H ≠ 0 ∧
        ∀ (a : ℕ) (v : PointStateSpace 2 A (BandedPoints.empty flatTorusExtended)),
          IsBasisVector StripGraphExamples.ring id o 0 H κ (fun _ => a) v ↔
            v = (2 * (1 - (A : ℂ) ^ 2)⁻¹) ^ a • emptyVector 2 A H := by
  obtain ⟨o, H, κ, hκ, h⟩ := isFlatGraphVector_ring_two
  exact ⟨o, H, κ, fun A hA => ⟨(h A hA).1, fun a v => (and_iff_right (isPlanarProduct_iff.2
    ⟨isUniTrivalentGraph_ring_iff.2 rfl, hκ 0⟩)).trans ((h A hA).2 a v)⟩⟩

/-- **Values for the solid torus at `p = 3`.**  At `A = exp (π i / 3)` every link in the solid torus
pairs to `1` with the other solid torus of the 3-sphere, and the vector of the loop coloured `a` to
`(3 (1 - A²)⁻¹) ^ a`: each circle that is kept counts `1`, each one left out `2`. -/
theorem isBasisVector_ring_three :
    ∃ (o : Manifold.Orientation (𝓡 2) RingGraph.region)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (κ : H.toBordismB.carrier → RingGraph.region × ℝ),
      ∀ A : ℂˣ, (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3) →
        ∃ φ : PointStateSpace 3 A (BandedPoints.empty flatTorusExtended) →ₗ[ℂ] ℂ,
          (∀ T hT, φ (.mk 3 A ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩) = 1) ∧
          ∀ a : ℕ,
            (∃ v : PointStateSpace 3 A (BandedPoints.empty flatTorusExtended),
              IsBasisVector StripGraphExamples.ring id o 0 H κ (fun _ => a) v) ∧
            ∀ v, IsBasisVector StripGraphExamples.ring id o 0 H κ (fun _ => a) v →
              φ v = (3 * (1 - (A : ℂ) ^ 2)⁻¹) ^ a := by
  obtain ⟨o, H, κ, hκ, h⟩ := isFlatGraphVector_ring_three
  refine ⟨o, H, κ, fun A hA => ?_⟩
  obtain ⟨φ, hφ, h⟩ := h A hA
  exact ⟨φ, hφ, fun a => ⟨(h a).1.imp fun v hv => ⟨isPlanarProduct_iff.2
    ⟨isUniTrivalentGraph_ring_iff.2 rfl, hκ 0⟩, hv⟩, fun v hv => (h a).2 v hv.2⟩⟩

/-- **Values for the solid torus at odd levels.**  The vectors of the loop coloured zero and one are
independent.  They are the vector `v₀` of the solid torus and `(1 - A²)⁻¹ (2 v₀ + z)`, where `z` is
that of the solid torus with a circle, an unknot with framing zero in the 3-sphere. -/
theorem exists_isBasisVector_ring {p : ℕ} (hp : Odd p) (h5 : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ (o : Manifold.Orientation (𝓡 2) RingGraph.region)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (κ : H.toBordismB.carrier → RingGraph.region × ℝ)
      (N : ExtendedBordismB flatTorusExtended ExtendedSurface.empty) (T : Set H.toBordismB.carrier)
      (hT : (BandedPoints.empty flatTorusExtended).IsTangle H.toBordismB.outCollar T)
      (v : Fin 2 → PointStateSpace p A (BandedPoints.empty flatTorusExtended)),
      let F : PointFilling (BandedPoints.empty flatTorusExtended) :=
        ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩
      F.IsGluedValue p A N ∅ (eta p A * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ∧
      (∀ a : Fin 2, IsBasisVector StripGraphExamples.ring id o 0 H κ (fun _ => (a : ℕ)) (v a)) ∧
      v 0 = emptyVector p A H ∧
      v 1 = (1 - (A : ℂ) ^ 2)⁻¹ • ((2 : ℂ) • v 0 + PointStateSpace.mk p A F) ∧
      LinearIndependent ℂ v := by
  obtain ⟨o, H, κ, N, T, hT, v, hN, hv, h⟩ := exists_isGraphLikeVector_ring hp h5 A hA
  exact ⟨o, H, κ, N, T, hT, v, hN, fun a => ⟨isPlanarProduct_iff.2
    ⟨isUniTrivalentGraph_ring_iff.2 rfl, (hv a).handlebody⟩, (hv a).eq_sum⟩, h⟩

/-- **Values in genus two.**  In the handlebody round two loops and a stick each small colouring has
a vector.  At `p = 3` and `A = exp (π i / 3)` every link in the handlebody pairs to `1` with the
rest of the 3-sphere, and the vector of loops coloured one and a stick coloured two to zero: the two
coefficients of the Jones–Wenzl idempotent on the stick cancel. -/
theorem exists_isBasisVector_two_loops :
    ∃ (o : Manifold.Orientation (𝓡 2) TwicePuncturedPlane.region) (S : ExtendedSurface)
      (H : ExtendedBordismB ExtendedSurface.empty S)
      (κ : H.toBordismB.carrier → TwicePuncturedPlane.region × ℝ),
      (∀ (p : ℕ) (A : ℂˣ), ∀ σ ∈ lollipopColourings LollipopTwoGraph.graph ![0, 1] p,
        ∃ v : PointStateSpace p A (BandedPoints.empty S),
          IsBasisVector LollipopTwoGraph.graph ![0, 1] o 0 H κ σ v) ∧
      ∀ A : ℂˣ, (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3) →
        ∃ φ : PointStateSpace 3 A (BandedPoints.empty S) →ₗ[ℂ] ℂ,
          (∀ T hT, φ (.mk 3 A ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩) = 1) ∧
          (∃ v : PointStateSpace 3 A (BandedPoints.empty S),
            IsBasisVector LollipopTwoGraph.graph ![0, 1] o 0 H κ ![1, 1, 2] v) ∧
          ∀ v, IsBasisVector LollipopTwoGraph.graph ![0, 1] o 0 H κ ![1, 1, 2] v → φ v = 0 := by
  obtain ⟨o, S, H, N, j₁, j₂, κ, hG, hκ⟩ := exists_isPlanarProduct_two_loops
  have hκ' := (hκ 0).isPlanarHandlebody.isFlatPresentation
  refine ⟨o, S, H, κ, fun p A σ hσ => ?_, fun A hA => ?_⟩
  · obtain ⟨v, hv⟩ := exists_isFlatGraphVector
      (Or.inl LollipopTreeSanity.isLollipopTree_two) hκ' hσ A
    exact ⟨v, hκ 0, hv⟩
  obtain ⟨φ, hφ⟩ := exists_linearMap_eq_one hG A hA
  refine ⟨φ, hφ, ?_, ?_⟩
  · choose w hw using fun D s => exists_isFlatVector hκ' (loop := ![0, 1])
      (colour := halfStickColouring LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) ![1, 1, 2])
      (by simp only [LollipopTwoGraph.graph]; decide)
      (by rw [TwoLoops.halfStickColouring_graph]
          simp only [StripGraph.pointEnds, StripGraph.halfEdges, LollipopTwoGraph.graph]; decide)
      (by rw [TwoLoops.halfStickColouring_graph]
          simp only [StripGraph.halfEdges, LollipopTwoGraph.graph]; decide)
      (by rw [TwoLoops.halfStickColouring_graph]
          simp only [StripGraph.halfEdges, LollipopTwoGraph.graph]; decide) D
      (n := loopExponent LollipopTwoGraph.graph ![0, 1] ![1, 1, 2]) s 3 A
    exact ⟨_, hκ 0, w, hw, rfl⟩
  · rintro v ⟨-, w, hw, rfl⟩
    have hw1 : ∀ D s, φ (w D s) = 1 := fun D s => by
      obtain ⟨C, Z, l, T, K, hT, -, -, -, -, -, -, hmk⟩ := hw D s
      rw [← hmk]
      exact hφ T hT
    have h1 : (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) = 1 := by
      have hc := congrArg Complex.ofReal Real.cos_pi_div_three
      push_cast at hc
      rw [Units.val_inv_eq_inv_val, hA, ← Complex.exp_neg, mul_div_right_comm, ← neg_mul,
        ← Complex.two_cos, hc, mul_one_div_cancel two_ne_zero]
    have h2 : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1 := by
      linear_combination -((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) + 1) * h1 + 2 * A.mul_inv
    rw [TwoLoops.apply_sum_eq φ A _ _ w hw1, h2, inv_one, sub_self, mul_zero]

/-- **The power of `1 - A²` in genus two.**  At `p = 4` and `A = exp (π i / 3)` some functional is
zero or one on every link in the handlebody round two loops and a stick.  On a vector of loops
coloured one and a stick coloured two it is `(1 - A²)⁻¹`, which is not real: the power is
`-⌊(1 + 1) / 2⌋ = -1`. -/
theorem exists_isBasisVector_two_loops_four :
    ∃ (o : Manifold.Orientation (𝓡 2) TwicePuncturedPlane.region) (S : ExtendedSurface)
      (H : ExtendedBordismB ExtendedSurface.empty S)
      (κ : H.toBordismB.carrier → TwicePuncturedPlane.region × ℝ),
      ∀ A : ℂˣ, (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3) →
        ∃ φ : PointStateSpace 4 A (BandedPoints.empty S) →ₗ[ℂ] ℂ,
          (∀ T hT, φ (.mk 4 A ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩) = 0 ∨
            φ (.mk 4 A ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩) = 1) ∧
          ∃ v, IsBasisVector LollipopTwoGraph.graph ![0, 1] o 0 H κ ![1, 1, 2] v ∧
            φ v = (1 - (A : ℂ) ^ 2)⁻¹ := by
  obtain ⟨o, S, H, N, j₁, j₂, κ, hG, hκ⟩ := exists_isPlanarProduct_two_loops
  refine ⟨o, S, H, κ, fun A hA => ?_⟩
  have h : ∀ i, stickColour LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) ![1, 1, 2] i =
      2 * (![1, 1, 2] : Fin 3 → ℕ) ((![0, 1] : Fin 2 → Fin 3) i) := fun i => by
    rw [TwoLoops.stickColour_graph]; fin_cases i <;> rfl
  obtain ⟨φ, hφ, u, hu, hu1⟩ := exists_apply_eq_one hA (σ := ![1, 1, 2]) (by decide) hG
    (G := LollipopTwoGraph.graph) (κ := κ) (e := 0) one_pos fun D =>
      exists_isFlatVector (hκ 0).isPlanarHandlebody.isFlatPresentation (fun i => i.elim0)
        (by simp only [StripGraph.pointEnds, StripGraph.halfEdges, LollipopTwoGraph.graph]; decide)
        (by simp only [StripGraph.halfEdges, LollipopTwoGraph.graph]; decide)
        (by simp only [StripGraph.halfEdges, LollipopTwoGraph.graph]; decide) D ∅ 4 A
  refine ⟨φ, hφ, _, ⟨hκ 0, (isGraphLikeVector_iff_smul h _).2 ⟨u, hu, rfl⟩⟩, ?_⟩
  rw [map_smul, hu1, smul_eq_mul, mul_one, TwoLoops.relLollipopFactor_graph]

/-- **The power in genus three.**  For three loops coloured one with sticks coloured two, which meet
in a vertex, it is `-⌊(1 + 1 + 1) / 2⌋ = -1` as well. -/
theorem exists_isBasisVector_three_loops :
    ∃ (o : Manifold.Orientation (𝓡 2) LollipopThreeGraph.region) (S : ExtendedSurface)
      (H : ExtendedBordismB ExtendedSurface.empty S)
      (κ : H.toBordismB.carrier → LollipopThreeGraph.region × ℝ),
      ∀ A : ℂˣ, (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3) →
        ∃ φ : PointStateSpace 4 A (BandedPoints.empty S) →ₗ[ℂ] ℂ,
          (∀ T hT, φ (.mk 4 A ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩) = 0 ∨
            φ (.mk 4 A ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩) = 1) ∧
          ∃ v, IsBasisVector LollipopThreeGraph.graph ![0, 1, 2] o 0 H κ ![1, 1, 1, 2, 2, 2] v ∧
            φ v = (1 - (A : ℂ) ^ 2)⁻¹ := by
  obtain ⟨o, S, H, N, j₁, j₂, κ, hG, hκ⟩ := ThreeLoops.exists_isPlanarHandlebody
  refine ⟨o, S, H, κ, fun A hA => ?_⟩
  have h : ∀ i, stickColour LollipopThreeGraph.graph (![0, 1, 2] : Fin 3 → Fin 6)
      ![1, 1, 1, 2, 2, 2] i = 2 := by
    unfold stickColour StripGraph.halfEdges LollipopThreeGraph.graph; decide
  obtain ⟨φ, hφ, u, hu, hu1⟩ := exists_apply_eq_one hA (σ := ![1, 1, 1, 2, 2, 2]) (by decide) hG
    (G := LollipopThreeGraph.graph) (κ := κ) (e := 0) one_pos fun D =>
      exists_isFlatVector (hκ 0).isFlatPresentation (fun i => i.elim0)
        (by
          simp only [StripGraph.pointEnds, StripGraph.halfEdges, LollipopThreeGraph.graph]; decide)
        (by simp only [StripGraph.halfEdges, LollipopThreeGraph.graph]; decide)
        (by simp only [StripGraph.halfEdges, LollipopThreeGraph.graph]; decide) D ∅ 4 A
  refine ⟨φ, hφ, _, ⟨isPlanarProduct_iff.2 ⟨isUniTrivalentGraph_of_isLollipopTree
    LollipopTreeSanity.isLollipopTree_three, hκ 0⟩, (isGraphLikeVector_iff_smul (fun i => by
      rw [h]; fin_cases i <;> rfl) _).2 ⟨u, hu, rfl⟩⟩, ?_⟩
  rw [map_smul, hu1, smul_eq_mul, mul_one, relLollipopFactor, trunkHalf, if_neg (by
    simp only [StripGraph.halfEdges, LollipopThreeGraph.graph]; decide)]
  simp [h]

/-- The ball with an arc coloured one has a vector, a flat band over the arc, and it is not zero at
`p = 3`. -/
theorem exists_isBasisVector_arc :
    ∃ B : CGP.UnitBall.Model, ∀ (p : ℕ) (A : ℂˣ),
      ∃ v : PointStateSpace p A (BallArc.points 1),
        IsBasisVector BallArc.graph (Fin.elim0 : Fin 0 → Fin 1) (Manifold.Orientation.euclidean 2)
          (fun _ => 1) (ball B) (BallArc.presentation B) (fun _ => 1) v ∧
        (p = 3 → (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3) → v ≠ 0) := by
  obtain ⟨B, h⟩ := exists_isGraphLikeVector_arc
  exact ⟨B, fun p A => (h p A).imp fun v hv =>
    ⟨⟨(isPlanarProduct_arc_iff B 1 _).2 fun _ => rfl, hv.1.eq_sum⟩, hv.2⟩⟩

/-- **Vectors of the torus with a coloured point.**  The point has the colour `c`, and each small
colouring of the loop with a stick that ends in it has a vector. -/
theorem exists_isBasisVector_stick (c : ℕ) :
    ∃ (o : Manifold.Orientation (𝓡 2) RingGraph.region) (P : BandedPoints flatTorusExtended)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (κ : H.toBordismB.carrier → RingGraph.region × ℝ), P.count = 1 ∧ (∀ i, P.colour i = c) ∧
        ∀ (p : ℕ) (A : ℂˣ),
          ∀ σ ∈ lollipopColourings StickGraph.graph (![0] : Fin 1 → Fin 2) p ![0, c],
            ∃ v : PointStateSpace p A P,
              IsBasisVector StickGraph.graph (![0] : Fin 1 → Fin 2) o ![0, c] H κ σ v := by
  obtain ⟨o, P, H, κ, h1, h2, h⟩ := exists_isPlanarProduct_stick ![0, c]
  refine ⟨o, P, H, κ, h1, h2, fun p A σ hσ => ?_⟩
  obtain ⟨v, hv⟩ := exists_isFlatGraphVector (Or.inl LollipopTreeSanity.isLollipopTree_stick)
    h.isPlanarHandlebody.isFlatPresentation hσ A
  exact ⟨v, h, hv⟩

section Trunk

variable {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {P : BandedPoints S}
  {H : ExtendedBordismB E S} {p : ℕ} {A : ℂˣ} {v : PointStateSpace p A P}

/-- **The trunk lowers the power of `1 - A²`.**  For one loop coloured `c`, whose stick of colour
`2 c` ends in a point, the stick is the trunk, the power is `-⌊(-c + c) / 2⌋ = 0`, and the vector is
that of the coloured graph.  Without the trunk the power would be `-⌊c / 2⌋`. -/
theorem isBasisVector_stick_iff {o : Manifold.Orientation (𝓡 2) RingGraph.region}
    {point : Fin 2 → ℕ} {κ : H.toBordismB.carrier → RingGraph.region × ℝ} (c : ℕ) :
    IsBasisVector StickGraph.graph (![0] : Fin 1 → Fin 2) o point H κ ![c, 2 * c] v ↔
      IsPlanarProduct 1 StickGraph.graph o point P H κ ∧
        IsFlatGraphVector StickGraph.graph (Fin.elim0 : Fin 0 → Fin 2) H κ ![c, 2 * c] v :=
  and_congr_right fun _ => isFlatGraphVector_stick_iff c v

/-- For two loops coloured `a` and `b` on sticks `2 a` and `2 b`, with a trunk of colour `2 e` to a
point, the vector is that of the coloured graph times the power `-⌊(-e + a + b) / 2⌋`. -/
theorem isBasisVector_trunk_iff {o : Manifold.Orientation (𝓡 2) TwicePuncturedPlane.region}
    {point : Fin 4 → ℕ} {κ : H.toBordismB.carrier → TwicePuncturedPlane.region × ℝ} (a b e : ℕ) :
    IsBasisVector TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) o point H κ
        ![a, b, 2 * a, 2 * b, 2 * e] v ↔
      IsPlanarProduct 2 TrunkGraph.graph o point P H κ ∧
        ∃ u, IsFlatGraphVector TrunkGraph.graph (Fin.elim0 : Fin 0 → Fin 5) H κ
            ![a, b, 2 * a, 2 * b, 2 * e] u ∧
          v = (1 - (A : ℂ) ^ 2)⁻¹ ^ ((a + b - e) / 2) • u :=
  and_congr_right fun _ => isFlatGraphVector_trunk_iff a b e v

end Trunk

end FurtherTheorems.GraphLikeBasis.BasisVectorSanity
