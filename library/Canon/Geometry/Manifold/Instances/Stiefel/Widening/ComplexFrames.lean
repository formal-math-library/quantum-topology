import Canon.Geometry.Manifold.Instances.Stiefel

open scoped InnerProductSpace

namespace OrthonormalStiefelWidening

/-- The usual standing assumption refuted at the witness: the inner product of `ℂ` over `ℂ` is
not symmetric, `⟪1, i⟫ ≠ ⟪i, 1⟫`; a real inner product (the usual `ℝᵏ`) always is.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Miller, Lectures on Algebraic Topology, Lecture 1, list of examples; Ranicki, Algebraic and
Geometric Surgery, Definition 5.24.
Catalogue: ht-def-stiefel-manifold-of-orthonormal-frames. -/
theorem inner_one_I_ne : inner ℂ (1 : ℂ) Complex.I ≠ inner ℂ Complex.I (1 : ℂ) := by
  intro h
  have := congrArg Complex.im h
  simp [RCLike.inner_apply] at this
  norm_num at this

/-- The orthonormal `1`-frame `(i)` of `ℂ` over `ℂ`: a point of `V_1(ℂ)`, whose vector is not real.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Miller, Lectures on Algebraic Topology, Lecture 1, list of examples; Ranicki, Algebraic and
Geometric Surgery, Definition 5.24.
Catalogue: ht-def-stiefel-manifold-of-orthonormal-frames. -/
def iFrame : OrthonormalStiefelManifold ℂ ℂ 1 :=
  ⟨fun _ => Complex.I, fun _ => by simp, fun i j hij => absurd (Subsingleton.elim i j) hij⟩

/-- `V_2(ℂ)` over `ℂ` is empty: an orthonormal frame goes by `toStiefelManifold` to a linearly
independent one, and `ℂ` has dimension `1` over itself.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Miller, Lectures on Algebraic Topology, Lecture 1, list of examples; Ranicki, Algebraic and
Geometric Surgery, Definition 5.24.
Catalogue: ht-def-stiefel-manifold-of-orthonormal-frames. -/
theorem isEmpty_complex_two : IsEmpty (OrthonormalStiefelManifold ℂ ℂ 2) :=
  ⟨fun v => by
    have := v.toStiefelManifold.2.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_self] at this
    omega⟩

/-- The pair `(1, i)` is an orthonormal `2`-frame of `ℂ` read as a real inner-product space.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Miller, Lectures on Algebraic Topology, Lecture 1, list of examples; Ranicki, Algebraic and
Geometric Surgery, Definition 5.24.
Catalogue: ht-def-stiefel-manifold-of-orthonormal-frames. -/
def realFrame : OrthonormalStiefelManifold ℝ ℂ 2 :=
  ⟨![1, Complex.I], by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Complex.inner]⟩

/-- The declaration at the witness `𝕜 = E = ℂ`, which the usual assumption excludes: the inner
product is not symmetric, which every real inner product is; `(i)` is a point of
`V_1(ℂ)`; and `V_2(ℂ)` over `ℂ` is empty, while `V_2` of `ℂ` over `ℝ` is not empty (`realFrame`, the
pair `(1, i)`).
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Miller, Lectures on Algebraic Topology, Lecture 1, list of examples; Ranicki, Algebraic and
Geometric Surgery, Definition 5.24.
Catalogue: ht-def-stiefel-manifold-of-orthonormal-frames. -/
theorem complex_wider :
    inner ℂ (1 : ℂ) Complex.I ≠ inner ℂ Complex.I (1 : ℂ) ∧
      iFrame.toStiefelManifold.1 0 = Complex.I ∧
      IsEmpty (OrthonormalStiefelManifold ℂ ℂ 2) ∧
      Nonempty (OrthonormalStiefelManifold ℝ ℂ 2) :=
  ⟨inner_one_I_ne, rfl, isEmpty_complex_two, ⟨realFrame⟩⟩

/-- The usual case back: the standard `2`-frame of `ℝ²` is a point of `V_2(ℝ²)`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Miller, Lectures on Algebraic Topology, Lecture 1, list of examples; Ranicki, Algebraic and
Geometric Surgery, Definition 5.24.
Catalogue: ht-def-stiefel-manifold-of-orthonormal-frames. -/
noncomputable def printedFrame : OrthonormalStiefelManifold ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  ⟨EuclideanSpace.basisFun (Fin 2) ℝ, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal⟩

end OrthonormalStiefelWidening
