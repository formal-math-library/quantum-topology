import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.LocalTriviality

noncomputable section

namespace LocalTrivialitySanity

open Bundle Topology

open scoped OrientedGrassmannian.Tautological

/-- Once `γⁿ` over `G_n(ℝ^∞)` has a fibre bundle structure, the oriented `γ̃ⁿ` over `G̃_n(ℝ^∞)`
has one by synthesis. -/
example (n : ℕ) [FiberBundle (EuclideanSpace ℝ (Fin n)) (BO.universalBundle n)] :
    Nonempty (FiberBundle (EuclideanSpace ℝ (Fin n))
      (OrientedGrassmannian.Tautological RealInfinity n)) :=
  ⟨inferInstance⟩

/-- The same over a finite-dimensional `V = ℝ³`, for oriented `2`-planes. -/
example [FiberBundle (EuclideanSpace ℝ (Fin 2))
      (Grassmannian.Tautological ℝ (EuclideanSpace ℝ (Fin 3)) 2)] :
    Nonempty (FiberBundle (EuclideanSpace ℝ (Fin 2))
      (OrientedGrassmannian.Tautological (EuclideanSpace ℝ (Fin 3)) 2)) :=
  ⟨inferInstance⟩

/-- The two orientations of one plane share a chart: the trivialization of `γ̃²(ℝ^∞)` at an
oriented plane is determined by the underlying plane. A bundle structure on `γ̃²` chosen
independently of `γ²` would fail this. -/
theorem trivializationAt_eq_of_proj_eq
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) (BO.universalBundle 2)]
    (P Q : OrientedGrassmannian RealInfinity 2)
    (h : OrientedGrassmannian.proj P = OrientedGrassmannian.proj Q) :
    trivializationAt (EuclideanSpace ℝ (Fin 2)) (OrientedGrassmannian.Tautological RealInfinity 2)
        P =
      trivializationAt (EuclideanSpace ℝ (Fin 2))
        (OrientedGrassmannian.Tautological RealInfinity 2) Q := by
  show (trivializationAt _ (BO.universalBundle 2) (OrientedGrassmannian.proj P)).pullback _ =
    (trivializationAt _ (BO.universalBundle 2) (OrientedGrassmannian.proj Q)).pullback _
  rw [h]

/-- The base set of the chart of `γ̃²(ℝ^∞)` at `P` is the preimage, under the cover
`G̃_2 → G_2`, of the base set of the chart of `γ²` at the underlying plane: it contains both
orientations of every plane that it meets. -/
theorem mem_baseSet_iff [FiberBundle (EuclideanSpace ℝ (Fin 2)) (BO.universalBundle 2)]
    (P Q : OrientedGrassmannian RealInfinity 2) :
    Q ∈ (trivializationAt (EuclideanSpace ℝ (Fin 2))
        (OrientedGrassmannian.Tautological RealInfinity 2) P).baseSet ↔
      OrientedGrassmannian.proj Q ∈ (trivializationAt (EuclideanSpace ℝ (Fin 2))
        (BO.universalBundle 2) (OrientedGrassmannian.proj P)).baseSet :=
  Iff.rfl

/-- With a vector bundle structure on `γ²(ℝ^∞)`, the chart of `γ̃²(ℝ^∞)` at `P` is additive on the
fibre over `P`: the pulled-back structure is a vector bundle structure, not merely a fibre bundle
structure. -/
theorem trivializationAt_add [FiberBundle (EuclideanSpace ℝ (Fin 2)) (BO.universalBundle 2)]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) (BO.universalBundle 2)]
    (P : OrientedGrassmannian RealInfinity 2)
    (v w : OrientedGrassmannian.Tautological RealInfinity 2 P) :
    (trivializationAt (EuclideanSpace ℝ (Fin 2))
        (OrientedGrassmannian.Tautological RealInfinity 2) P ⟨P, v + w⟩).2 =
      (trivializationAt (EuclideanSpace ℝ (Fin 2))
          (OrientedGrassmannian.Tautological RealInfinity 2) P ⟨P, v⟩).2 +
        (trivializationAt (EuclideanSpace ℝ (Fin 2))
          (OrientedGrassmannian.Tautological RealInfinity 2) P ⟨P, w⟩).2 :=
  ((trivializationAt (EuclideanSpace ℝ (Fin 2))
    (OrientedGrassmannian.Tautological RealInfinity 2) P).linear ℝ
      (FiberBundle.mem_baseSet_trivializationAt' P)).map_add v w

open scoped Grassmannian.Tautological

/-- The first coordinate axis `ℝe₀` of `ℝ²`, a point of `G_1(ℝ²)`. -/
def axisZero : Grassmannian ℝ (EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨ℝ ∙ EuclideanSpace.single 0 1, by
    rw [← Module.finrank_eq_rank, finrank_span_singleton (by simp)]⟩

/-- The second coordinate axis `ℝe₁` of `ℝ²`, a point of `G_1(ℝ²)`. -/
def axisOne : Grassmannian ℝ (EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨ℝ ∙ EuclideanSpace.single 1 1, by
    rw [← Module.finrank_eq_rank, finrank_span_singleton (by simp)]⟩

/-- `e₁ ⊥ ℝe₀`. -/
theorem single_one_mem_orthogonal :
    (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ∈ axisZero.1ᗮ := by
  refine (Submodule.mem_orthogonal_singleton_iff_inner_right).2 ?_
  simp [EuclideanSpace.inner_single_left]

/-- The coordinates on `ℝe₀` used by the chart preserve lengths (a mere linear identification
with `ℝ¹` would not). -/
theorem norm_chartEquiv (x : axisZero.1) :
    ‖Grassmannian.Tautological.chartEquiv axisZero x‖ = ‖(x : EuclideanSpace ℝ (Fin 2))‖ := by
  rw [LinearIsometryEquiv.norm_map, Submodule.coe_norm]

/-- Over the plane `X = ℝe₀` itself, the coordinate map `h` of the chart at `X` sends `x` to the
vector of `X` with coordinates `x`: the orthogonal projection is the identity on `X`. -/
theorem chartInvFun_self (x : EuclideanSpace ℝ (Fin 1)) :
    ((Grassmannian.Tautological.chartInvFun axisZero (axisZero, x)).2 :
        EuclideanSpace ℝ (Fin 2)) =
      ((Grassmannian.Tautological.chartEquiv axisZero).symm x : EuclideanSpace ℝ (Fin 2)) :=
  Grassmannian.Tautological.chartInvFun_eq_of_mem axisZero (axisZero, x)
    (Submodule.inf_orthogonal_eq_bot axisZero.1) _
    ((Grassmannian.Tautological.chartEquiv axisZero).symm x).2
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      ((Grassmannian.Tautological.chartEquiv axisZero).symm x))

/-- The frame `(e₁)`, orthogonal to `X = ℝe₀`, has zero projected matrix: the matrix records the
projections onto `X`, not the vectors themselves. -/
theorem frameMatrix_axisOne :
    Grassmannian.Tautological.frameMatrix axisZero
      (fun _ : Fin 1 => (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))) = 0 := by
  ext k i
  simp [Grassmannian.Tautological.frameMatrix,
    Submodule.orthogonalProjectionOnto_eq_zero_iff.2 single_one_mem_orthogonal]

/-- On the fibre over `X = ℝe₀`, the chart at `X` preserves lengths. -/
theorem norm_chart_self (y : axisZero.1) :
    ‖(Grassmannian.Tautological.chart axisZero ⟨axisZero, y⟩).2‖ =
      ‖(y : EuclideanSpace ℝ (Fin 2))‖ := by
  show ‖Grassmannian.Tautological.chartEquiv axisZero
    (axisZero.1.orthogonalProjectionOnto (y : EuclideanSpace ℝ (Fin 2)))‖ = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact norm_chartEquiv y

/-- The base set of the chart at `ℝe₀` is not all of `G_1(ℝ²)`: it omits the perpendicular line
`ℝe₁`, which the projection onto `ℝe₀` kills. -/
theorem axisOne_not_mem_baseSet :
    axisOne ∉ (trivializationAt (EuclideanSpace ℝ (Fin 1))
      (Grassmannian.Tautological ℝ (EuclideanSpace ℝ (Fin 2)) 1) axisZero).baseSet := by
  intro h
  have h' : axisOne.1 ⊓ axisZero.1ᗮ = ⊥ := h
  have hmem : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ∈ axisOne.1 ⊓ axisZero.1ᗮ :=
    Submodule.mem_inf.2 ⟨Submodule.mem_span_singleton_self _, single_one_mem_orthogonal⟩
  rw [h', Submodule.mem_bot] at hmem
  simp at hmem

/-- Lemma 5.2 in the print's own regime (pdf p. 64): `γⁿ(ℝ^{n+k})` over `G_n(ℝ^{n+k})` satisfies
the local triviality condition, with model fibre `ℝⁿ`, for all `n, k`. -/
example (n k : ℕ) : Nonempty (FiberBundle (EuclideanSpace ℝ (Fin n))
    (Grassmannian.UniversalBundle n k)) :=
  ⟨inferInstance⟩

/-- At a finite stage, unconditionally: `γ¹` over `G_1(ℝ²)` is a fibre bundle. -/
example : Nonempty (FiberBundle (EuclideanSpace ℝ (Fin 1))
    (Grassmannian.Tautological ℝ (EuclideanSpace ℝ (Fin 2)) 1)) :=
  ⟨inferInstance⟩

/-- At a finite stage, unconditionally: the base point of the Thom space of `γ¹` over
`G_1(ℝ²)` is not isolated. -/
theorem thomSpace_gamma_one_not_isOpen_none :
    ¬ IsOpen ({none} : Set (ThomSpace (EuclideanSpace ℝ (Fin 1))
      (Grassmannian.Tautological ℝ (EuclideanSpace ℝ (Fin 2)) 1))) :=
  LocalTriviality.thomSpace_not_isOpen_singleton_none _ _ axisZero

/-- The same for the oriented `γ̃¹_1` over `G̃_1(ℝ²)`, whose bundle structure is the pullback. -/
theorem thomSpace_oriented_not_isOpen_none :
    ¬ IsOpen ({none} : Set (ThomSpace (EuclideanSpace ℝ (Fin 1))
      (OrientedGrassmannian.UniversalBundle 1 1))) :=
  LocalTriviality.thomSpace_not_isOpen_singleton_none _ _
    (Quot.mk _ ⟨fun _ => EuclideanSpace.single 0 1, linearIndependent_unique_iff.2 (by simp)⟩)

/-- The vector bundle structure on `γ¹` over `G_1(ℝ²)`: the chart at `ℝe₀` is additive on the
fibre over `ℝe₀`. -/
theorem trivializationAt_axisZero_add (v w : axisZero.1) :
    (trivializationAt (EuclideanSpace ℝ (Fin 1))
        (Grassmannian.Tautological ℝ (EuclideanSpace ℝ (Fin 2)) 1) axisZero ⟨axisZero, v + w⟩).2 =
      (trivializationAt (EuclideanSpace ℝ (Fin 1))
          (Grassmannian.Tautological ℝ (EuclideanSpace ℝ (Fin 2)) 1) axisZero ⟨axisZero, v⟩).2 +
        (trivializationAt (EuclideanSpace ℝ (Fin 1))
          (Grassmannian.Tautological ℝ (EuclideanSpace ℝ (Fin 2)) 1) axisZero ⟨axisZero, w⟩).2 :=
  ((trivializationAt (EuclideanSpace ℝ (Fin 1))
    (Grassmannian.Tautological ℝ (EuclideanSpace ℝ (Fin 2)) 1) axisZero).linear ℝ
      (FiberBundle.mem_baseSet_trivializationAt' axisZero)).map_add v w

/-- The oriented `γ̃¹_1` over `G̃_1(ℝ²)` is a vector bundle, by pullback, unconditionally. -/
example : Nonempty (VectorBundle ℝ (EuclideanSpace ℝ (Fin 1))
    (OrientedGrassmannian.UniversalBundle 1 1)) :=
  ⟨inferInstance⟩

/-- The Thom space of `γ⁰` over `G_0(ℝ²)` is discrete (two points). -/
example : DiscreteTopology (ThomSpace (EuclideanSpace ℝ (Fin 0))
    (Grassmannian.Tautological ℝ (EuclideanSpace ℝ (Fin 2)) 0)) :=
  haveI := Grassmannian.subsingleton_totalSpace_zero (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 0))
  LocalTriviality.thomSpace_discreteTopology _ _

end LocalTrivialitySanity

