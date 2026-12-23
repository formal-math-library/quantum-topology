/-
Tests for Spin^c structures on four-manifolds: the ball with the quaternion complex structures.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Manifold.HomologyIntersectionForm
import Canon.Models.FloerAnalysis.QuaternionBall
import Canon.Manifold.Models.ClosedBallFundamentalCycle
import Canon.Lemmas.RelativeCohomology.Homotopy
import Canon.Lemmas.RelativeCohomology.VectorSpace
import Canon.Manifold.Models.ClosedBallSignature
import Canon.Lemmas.FloerAnalysis.SpinCFour.QuadricForm
import Canon.Lemmas.FloerAnalysis.SpinCFour.RestrictionUnique
import Canon.Models.FloerAnalysis.QuadricQuaternion
import Canon.Models.FurtherNotions.SpinCStructure.Ball
import Canon.Lemmas.Checks.SpinCFour.HalfSpace
import Canon.Lemmas.RelativeCohomology.EuclideanGenerator
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.Brouwer.HopfMap
import Canon.Bordism.Cylinder
import Canon.Bordism.Ends
import Canon.Bordism.SingularBordismGroup
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Brouwer.Sphere
import Canon.Lemmas.FurtherTheory.DefiniteForm.HomologyForm
import Canon.Lemmas.FurtherTheory.DefiniteForm.InfiniteOrder
import Canon.Lemmas.FurtherTheory.DefiniteForm.RelativeClasses
import Canon.Lemmas.FloerAnalysis.SpinCFour.Algebra
import Canon.Lemmas.FloerAnalysis.SpinCFour.FlatHalfSpace
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.KroneckerTwo
import Canon.Lemmas.SingularCohomology.Relative
import Canon.Lemmas.Manifold3.Quadric.Retraction
import Canon.Lemmas.FloerAnalysis.SpinCFour.SphereValue
import Canon.Lemmas.NegativeDefiniteFilling.ChernClass.ChernSquare
import Canon.Lemmas.NegativeDefiniteFilling.CupSquare
import Canon.Lemmas.NegativeDefiniteFilling.Domain.Pullback
import Canon.Lemmas.NegativeDefiniteFilling.RelativeRestriction
import Canon.Lemmas.OpenCochains.ComplexOrientation
import Canon.Lemmas.RelativeCohomology.Forget
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Canon.Lemmas.FloerAnalysis.SpinCFour.EmbeddedArc

/-!
# Tests for `Spin^c` structures on four-manifolds

The tests live on the closed ball of `ℂ² = ℍ`, on the disc bundle of the tangent bundle of the
sphere and on a thickening of the sphere in the quadric.

* Pairs: left multiplication by `cos θ i + sin θ j` gives a pair without punctures
  (`exists_pair_standard`); with the opposite orientation of the ball it does not
  (`not_isAlmostComplexFamilyOn_neg`).
* Punctures lie in the interior (`norm_lt_one_of_mem_punctures`, `equator_notMem_punctures`).
* A pair is its punctures and its structure off them (`eq_of_eqOn_compl_punctures`).
* The one-manifold of the homology relation may end on the boundary, which it meets in finitely
  many points (`exists_isEmbeddedOneManifold_arc`, `finite_inter_boundary`), and it is smooth and
  does not cross itself (`not_isEmbeddedOneManifold_cusp`, `not_isEmbeddedOneManifold_closed_cusp`,
  `not_isEmbeddedOneManifold_cross`).  It is needed, as punctures are: around an interior point
  the field of the Hopf map is homologous to `i` and not isotopic to it off the point
  (`exists_homologous_not_isotopic`).
* Classes: the pairs of `i` and of `j` differ and give one structure (`spinC_turn_eq`); on the
  half-space without its axis `i` and the radial quaternion give two (`exists_spinC_ne`).
* The exceptional set has dimension one: pairs of one structure may be isotopic off no finite set
  (`exists_spinC_eq_not_isotopic`), and pairs of two structures may be isotopic off a surface
  (`exists_isotopic_spinC_ne`).
* Squares: zero has no other square, on the disc bundle some square is negative, and squares are
  quadratic and odd in the orientation (`eq_zero_of_isCupSquare_zero`, `exists_isCupSquare_neg`).
* The flat half-space has the same signs (`not_isAlmostComplexFamilyOn_neg_flat`,
  `isPositiveNormal_flat`, `not_isPositiveNormal_neg_flat`, `not_isPositiveNormal_tangency`), a
  hyperplane in its interior has no restriction (`not_restrictsTo_innerIncl`), nor has its boundary
  along a map that is not immersed (`not_restrictsTo_cubeIncl`) or without the origin, which is not
  closed (`not_restrictsTo_openPart`), and along the boundary of the half-space without its axis the
  restriction depends on the structure (`exists_not_restrictsTo_radial`).
* Restriction: on the sphere, as oriented boundary, the positive normal of the complex tangencies
  of `ℂ²` is `q ↦ i q` and not its negative (`isPositiveNormal_hopfField`,
  `not_isPositiveNormal_neg_hopfField`, `restrictsTo_sphere`); a constant map has no restriction
  (`not_restrictsTo_const`).  A structure has one restriction (`restriction_unique`).
* On the thickened sphere of the quadric the pair of the quaternion of the base point has a
  Chern class that is not zero, also in rational coefficients
  (`ne_zero_of_isRationalImage_quadricPair`).
* The Chern class of the standard pair is zero (`isChernClass_standard`); on the ball every square
  is zero and nothing else (`isCupSquare_ball_iff`, `isChernSquare_ball`).
* On a compact manifold the Chern class of a pair is unique and depends only on the structure, and
  squares depend on no choice (`existsUnique_isChernClass_and_eq`, `eq_of_isCupSquare`,
  `eq_of_isChernSquare`).
* The exact square: on the disc bundle a class with the value `t` on the zero section has the
  square `-t² / 2`, and so the Chern class of a structure (`isCupSquare_iff_of_discBundle`,
  `exists_isCupSquare_neg_half`, `exists_isChernSquare_eq`, `exists_isChernSquare_iff`).
* Squares exist: every class has exactly one when the boundary is a rational homology sphere,
  and so on the disc bundle (`existsUnique_isCupSquare_of_isRationalHomologySphere`,
  `exists_forall_existsUnique_isCupSquare`).
* On the disc bundle of the tangent bundle of the sphere one structure has a negative square of
  the Chern class and another has square zero (`exists_isChernSquare_neg`).
* Taking away a puncture does not change the class (`exists_spinC_eq_punctures_ne`).
* Only zero is the rational image of the integral class zero (`eq_zero_of_isRationalImage_zero`).
* The sign: on the half-space without its axis the structure turning with the direction has the
  Chern class two on the outward sphere (`exists_isChernClass_eq_two`).
* The ball is negative definite (`isNegativeDefinite_ball`).  So is the disc bundle in the complex
  orientation, with a form that is not zero, and with the opposite orientation it is not
  (`isNegativeDefinite_of_discBundle`, `exists_isNegativeDefinite_discBundle`).
* With boundary a rational homology sphere, the setting of the source, negative definite means that
  every class of `H²(X; ℚ)` other than zero has a negative square, and that the intersection form
  on `H₂(X; ℤ)` is negative on the classes of infinite order
  (`isNegativeDefinite_iff_forall_isCupSquare`, `isNegativeDefinite_iff_homology`).  For every
  boundary it means that the form on the image of `H²(X, ∂X; ℚ)` in `H²(X; ℚ)` is negative definite
  and nothing is lost in the image (`isNegativeDefinite_iff_hasNegativeDefiniteForm`).
* Definite, not only semi-definite: on the cylinder over the three-torus all squares are zero and
  it is not negative definite (`exists_forall_square_nonpos_not_isNegativeDefinite`).
* In a negative definite manifold the intersection form on `H₂(X; ℤ)` is not positive on the
  diagonal (`intersectionForm_nonpos`).
-/

noncomputable section

namespace FloerAnalysis.SpinCFourSanity

open scoped Manifold ContDiff Bundle Topology
open Set Module AlgebraicTopology Metric

open Manifold QuaternionModel

/-- The quaternion structures form a continuous family of almost complex structures of the ball
that induce its standard orientation. -/
theorem isAlmostComplexFamilyOn_turn (U : Set D4) (f : ℝ → ℝ) (hf : Continuous f) :
    IsAlmostComplexFamilyOn (ClosedBall.orientation 4) U
      (fun t => fieldOf (mulUnit (turn (f t)))) := by
  refine ⟨(continuous_fieldOf (A := fun t => mulUnit (turn (f t))) ?_).continuousOn,
    fun t _ x _ => ⟨fieldOf_sq (turn_norm _) x, orientation_fieldOf _ x⟩⟩
  simp only [mulUnit, turn, add_apply, smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  fun_prop

/-- The pair given by left multiplication by `cos θ i + sin θ j`, with no punctures. -/
def turnPair (θ : ℝ) : AlmostComplexPair (ClosedBall.orientation 4) where
  punctures := ∅
  isInterior := by simp
  J := fieldOf (mulUnit (turn θ))
  eq_zero := by simp
  isAlmostComplex := isAlmostComplexFamilyOn_turn _ (fun _ => θ) continuous_const

/-- **A real pair.**  The four-ball carries the complex structure of `ℂ²`, with no punctures. -/
theorem exists_pair_standard : ∃ S : AlmostComplexPair (ClosedBall.orientation 4),
    S.punctures = ∅ ∧ ∀ x, S.J x = fieldOf mulI x :=
  ⟨turnPair 0, rfl, fun x => by simp [turnPair, mulUnit_turn_zero]⟩

/-- **No other data.**  Two pairs with the same points and the same structure off them are equal. -/
theorem eq_of_eqOn_compl_punctures {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {oX : Manifold.Orientation (𝓡∂ 4) X} (S S' : AlmostComplexPair oX)
    (hP : S.punctures = S'.punctures) (hJ : ∀ x ∉ S.punctures, S.J x = S'.J x) : S = S' := by
  obtain ⟨P, _, J, h0, _⟩ := S
  obtain ⟨P', _, J', h0', _⟩ := S'
  obtain rfl : P = P' := hP
  obtain rfl : J = J' := funext fun x => by
    by_cases hx : x ∈ P
    · rw [h0 x hx, h0' x hx]
    · exact hJ x hx
  rfl

/-- **The orientation is part of the notion.**  The complex structure of `ℂ²` does not induce the
opposite orientation of the ball. -/
theorem not_isAlmostComplexFamilyOn_neg :
    ¬ IsAlmostComplexFamilyOn (-ClosedBall.orientation 4) univ (fun _ => fieldOf mulI) := by
  intro h
  let x : D4 := ClosedBall.mk 0 (by simp)
  let b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map (ClosedBall.derivEquiv x).symm.toLinearEquiv
  have hb : ∀ i, ClosedBall.derivEquiv x (b i) = EuclideanSpace.single i 1 := fun i => by
    change ClosedBall.derivEquiv x ((ClosedBall.derivEquiv x).symm _) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    simp
  have e1 : b 1 = fieldOf mulI x (b 0) := by
    apply (ClosedBall.derivEquiv x).injective
    rw [derivEquiv_fieldOf, hb, hb]
    ext i
    fin_cases i <;> simp [mulI_apply]
  have e3 : b 3 = fieldOf mulI x (b 2) := by
    apply (ClosedBall.derivEquiv x).injective
    rw [derivEquiv_fieldOf, hb, hb]
    ext i
    fin_cases i <;> simp [mulI_apply]
  have h0 := (h.2 0 ⟨le_rfl, zero_le_one⟩ x trivial).2 b e1 e3
  have hpos : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      (ClosedBall.orientation 4).toFun x := by
    have hJ := ((isAlmostComplexFamilyOn_turn univ (fun _ => 0) continuous_const).2 0
      ⟨le_rfl, zero_le_one⟩ x trivial).2 b
    rw [mulUnit_turn_zero] at hJ
    exact hJ e1 e3
  rw [hpos] at h0
  exact Module.Ray.ne_neg_self _ h0

/-- **Punctures are interior.**  No pair of the ball has a puncture on the sphere. -/
theorem norm_lt_one_of_mem_punctures :
    ∀ S : AlmostComplexPair (ClosedBall.orientation 4), ∀ p ∈ S.punctures, ‖p.val‖ < 1 :=
  fun S p hp => (ClosedBall.isInteriorPoint_iff p).1 (S.isInterior p hp)

/-- The empty set is a compact one-manifold of the ball. -/
theorem isEmbeddedOneManifold_empty : IsEmbeddedOneManifold (∅ : Set D4) := by
  refine ⟨0, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, ?_, ?_⟩
  · exact Topology.IsEmbedding.of_subsingleton _
  · ext x
    simp

/-- **Only ends lie on the boundary.**  A one-manifold of the homology relation meets the boundary
in finitely many points. -/
theorem finite_inter_boundary {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] {C : Set X}
    (h : IsEmbeddedOneManifold C) : (C ∩ (𝓡∂ 4).boundary X).Finite := by
  obtain ⟨m, n, a, c, -, -, ha, hc, -, rfl⟩ := h
  refine ((finite_range fun i => a i 0).union (finite_range fun i => a i 1)).subset ?_
  rintro _ ⟨⟨⟨i, s, hs⟩ | ⟨i, z⟩, rfl⟩, hb⟩
  · rcases hs.1.eq_or_lt with rfl | h0
    · exact Or.inl ⟨i, rfl⟩
    · rcases hs.2.eq_or_lt with rfl | h1
      · exact Or.inr ⟨i, rfl⟩
      · exact absurd (ha i s ⟨h0, h1⟩) (by rwa [← ModelWithCorners.compl_interior] at hb)
  · exact absurd (hc i z) (by rwa [← ModelWithCorners.compl_interior] at hb)

/-- A constant isotopy shows a pair homologous to itself. -/
theorem homologous_refl_turn (θ : ℝ) :
    AlmostComplexPair.Homologous (turnPair θ) (turnPair θ) :=
  ⟨∅, fun _ => fieldOf (mulUnit (turn θ)), isEmbeddedOneManifold_empty, by simp [turnPair],
    isAlmostComplexFamilyOn_turn _ (fun _ => θ) continuous_const, fun _ _ => ⟨rfl, rfl⟩⟩

/-- Two different isotopic pairs, `i` and `j` of the quaternions, give one `Spin^c` structure. -/
theorem spinC_turn_eq :
    (turnPair 0).J ≠ (turnPair (Real.pi / 2)).J ∧
      (turnPair 0).spinC = (turnPair (Real.pi / 2)).spinC := by
  refine ⟨fun h => ?_, Quot.sound ⟨∅, fun t => fieldOf (mulUnit (turn (t * (Real.pi / 2)))),
    isEmbeddedOneManifold_empty, by simp [turnPair],
    isAlmostComplexFamilyOn_turn _ (fun t => t * (Real.pi / 2)) (by fun_prop),
    fun x _ => ⟨by simp [turnPair], by simp [turnPair]⟩⟩⟩
  let x : D4 := ClosedBall.mk 0 (by simp)
  let v : TangentSpace (𝓡∂ 4) x := (ClosedBall.derivEquiv x).symm (EuclideanSpace.single 0 1)
  have h1 : ClosedBall.derivEquiv x (fieldOf (mulUnit (turn 0)) x v) =
      ClosedBall.derivEquiv x (fieldOf (mulUnit (turn (Real.pi / 2))) x v) :=
    congrArg (fun F : ∀ y : D4, TangentSpace (𝓡∂ 4) y →L[ℝ] TangentSpace (𝓡∂ 4) y =>
      ClosedBall.derivEquiv x (F x v)) h
  have hv : ClosedBall.derivEquiv x v = EuclideanSpace.single 0 1 :=
    (ClosedBall.derivEquiv x).apply_symm_apply _
  rw [derivEquiv_fieldOf, derivEquiv_fieldOf, hv] at h1
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h1
  simp [mulUnit_turn_zero, mulUnit_turn_half, mulI_apply, mulJ_apply] at h2

/-- **The four-ball has exactly one `Spin^c` structure.** -/
theorem card_spinCStructure_ball : Nat.card (SpinCStructure (ClosedBall.orientation 4)) = 1 := by
  have := Checks.SpinCFour.subsingleton_spinCStructure_ball
  have : Nonempty (SpinCStructure (ClosedBall.orientation 4)) := ⟨(turnPair 0).spinC⟩
  exact Nat.card_unique

/-- **The sign of the boundary class.**  On the unit sphere, oriented as the boundary of the ball,
`q ↦ i q` is a positive normal of the complex tangencies of `ℂ²`. -/
theorem isPositiveNormal_hopfField :
    IsPositiveNormal (Manifold.sphereOrientation 3) (ClosedBall.sphereInclusion 3)
      (fieldOf mulI) hopfField := by
  intro q
  refine ⟨fun w h => ?_, fun b h0 h2 => ?_⟩
  · have h1 := congrArg (ClosedBall.derivEquiv (ClosedBall.sphereInclusion 3 q)) h
    rw [derivEquiv_fieldOf, derivEquiv_incl, derivEquiv_incl, mvfderiv_hopfField, mulI_mulI] at h1
    have h3 := inner_mvfderiv q w
    rw [← h1, inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q] at h3
    norm_num at h3
  · refine orientation_of_frame q b (by rw [h0, mvfderiv_hopfField]) ?_
    have h1 := congrArg (ClosedBall.derivEquiv (ClosedBall.sphereInclusion 3 q)) h2
    rw [derivEquiv_fieldOf, derivEquiv_incl, derivEquiv_incl] at h1
    exact h1.symm

/-- The opposite field is no positive normal. -/
theorem not_isPositiveNormal_neg_hopfField :
    ¬ IsPositiveNormal (Manifold.sphereOrientation 3) (ClosedBall.sphereInclusion 3)
      (fieldOf mulI) (fun q => -hopfField q) := by
  intro h
  let q : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let a : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![-EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]
  have ha : IsUnit ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det a) := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [a, Basis.toMatrix_apply]
  obtain ⟨hli, hsp⟩ := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det).2 ha
  let b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) q) :=
    (Basis.mk hli hsp.ge).map (Manifold.quatFrame q)
  have hb : ∀ i, mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) q (b i) =
      quatMul (q : EuclideanSpace ℝ (Fin 4)) (a i) := fun i => by
    rw [← mvfderiv_coe_quatFrame]
    simp [b]
  have hb0 : b 0 = -hopfField q := by
    rw [hopfField, ← map_neg]
    simp only [b, Basis.map_apply, Basis.coe_mk]
    congr 1
    ext i
    fin_cases i <;> simp [a, hopfCoeff, q]
  have h2 : fieldOf mulI (ClosedBall.sphereInclusion 3 q)
      (mfderiv (𝓡 3) (𝓡∂ 4) (ClosedBall.sphereInclusion 3) q (b 1)) =
      mfderiv (𝓡 3) (𝓡∂ 4) (ClosedBall.sphereInclusion 3) q (b 2) := by
    apply (ClosedBall.derivEquiv (ClosedBall.sphereInclusion 3 q)).injective
    rw [derivEquiv_fieldOf, derivEquiv_incl, derivEquiv_incl, hb, hb]
    ext i
    fin_cases i <;>
      simp [a, q, mulI_apply, quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two,
        quatMul_apply_three]
  have hpos := (basis_orientation_eq_sphereOrientation_iff 3 q _).1 ((h q).2 b hb0 h2)
  simp only [Basis.reindex_apply, Equiv.symm_apply_apply, hb] at hpos
  have hvec : (Fin.cons (q : EuclideanSpace ℝ (Fin 4))
      fun j : Fin 3 => quatMul (q : EuclideanSpace ℝ (Fin 4)) (a j)) =
      ![(q : EuclideanSpace ℝ (Fin 4)), quatMul q.1 (a 0), quatMul q.1 (a 1),
        quatMul q.1 (a 2)] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec, Basis.det_apply] at hpos
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Basis.toMatrix_apply, a, q,
    quatMul_apply_one, quatMul_apply_two, quatMul_apply_three] at hpos
  exact absurd hpos (by norm_num)

/-- The map of an oriented boundary that is smooth, from a compact manifold into a Hausdorff
one, embeds a piece of the boundary. -/
theorem isBoundaryPiece_of_isBoundary {X Y : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] [TopologicalSpace Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {oX : Manifold.Orientation (𝓡∂ 4) X} {j : Y → X}
    (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (h : oY.IsBoundary j oX) : IsBoundaryPiece j :=
  ⟨hj, hj.continuous.isClosedEmbedding h.2.1.injective, h.2.2.2.1,
    fun y => h.2.2.1.subset (Set.mem_range_self y)⟩

/-- The sphere is a piece of the boundary of the ball. -/
theorem isBoundaryPiece_sphereInclusion : IsBoundaryPiece (ClosedBall.sphereInclusion 3) :=
  isBoundaryPiece_of_isBoundary (ClosedBall.contMDiff_sphereInclusion 3)
    (ClosedBall.isBoundary_sphereInclusion 3)

/-- **Restriction to the boundary.**  The standard structure of the ball restricts on the sphere
to the class of the Hopf field `q ↦ i q`. -/
theorem restrictsTo_sphere :
    RestrictsTo (Manifold.sphereOrientation 3) (ClosedBall.sphereInclusion 3)
      (turnPair 0).spinC (Manifold.VectorFieldClass.mk hopfField isRelativeVectorField_hopfField) :=
  ⟨isBoundaryPiece_sphereInclusion,
    turnPair 0, rfl, hopfField, isRelativeVectorField_hopfField, by
    simpa [turnPair, mulUnit_turn_zero] using isPositiveNormal_hopfField, rfl⟩

/-- A constant map has no restriction: no field is transverse to its tangencies. -/
theorem not_restrictsTo_const (s : SpinCStructure (ClosedBall.orientation 4))
    (t : Manifold.VectorFieldClass (𝓡 3) S3) :
    ¬ RestrictsTo (Manifold.sphereOrientation 3)
      (fun _ : S3 => ClosedBall.mk (0 : EuclideanSpace ℝ (Fin 4)) (by simp)) s t := by
  rintro ⟨-, S, -, v, -, hv, -⟩
  refine (hv ⟨EuclideanSpace.single 0 1, by simp⟩).1 0 ?_
  simp [mfderiv_const]

/-- The coordinates of `ℝ⁴ = ℂ²`, complex linear for left multiplication by `i`. -/
def coords : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (ℂ × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (⟨x 0, x 1⟩, ⟨x 2, x 3⟩)
      invFun := fun p => !₂[p.1.re, p.1.im, p.2.re, p.2.im]
      map_add' := fun x y => by ext <;> apply Complex.ext <;> simp
      map_smul' := fun r x => by ext <;> apply Complex.ext <;> simp
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext <;> simp }

/-- The coordinates carry left multiplication by `i` to the factor `i`. -/
theorem coords_mulI (x : EuclideanSpace ℝ (Fin 4)) : coords (mulI x) = Complex.I • coords x := by
  ext <;> apply Complex.ext <;> simp [coords, mulI_apply]

/-- The standard complex frame of the ball at a point. -/
def frameAt (x : D4) : TangentSpace (𝓡∂ 4) x ≃L[ℝ] (ℂ × ℂ) :=
  (ClosedBall.derivEquiv x).trans coords

/-- The standard frame is complex linear. -/
theorem frameAt_J (x : D4) (v : TangentSpace (𝓡∂ 4) x) :
    frameAt x ((turnPair 0).J x v) = Complex.I • frameAt x v := by
  change coords (ClosedBall.derivEquiv x (fieldOf (mulUnit (turn 0)) x v)) = _
  rw [derivEquiv_fieldOf, mulUnit_turn_zero, coords_mulI]
  rfl

/-- A complex number as a vector of `ℂ^1`. -/
def planeVec : C(ℂ, Fin 1 → ℂ) := ⟨fun z _ => z, by fun_prop⟩

/-- The complex determinant of two vectors. -/
def cdet (a b : ℂ × ℂ) : ℂ := a.1 * b.2 - a.2 * b.1

/-- The determinant of all pairs of tangent vectors in the standard frame. -/
def globalDet : C((turnPair 0).Pairs, Fin 1 → ℂ) :=
  ⟨fun p => planeVec (cdet (frameAt p.1.proj p.1.2.1) (frameAt p.1.proj p.1.2.2)), by
    have hsplit : Continuous fun p : (turnPair 0).Pairs =>
        ((⟨p.1.proj, p.1.2.1⟩ : TangentBundle (𝓡∂ 4) D4),
          (⟨p.1.proj, p.1.2.2⟩ : TangentBundle (𝓡∂ 4) D4)) :=
      (FiberBundle.Prod.isInducing_diag _ _ _ _).continuous.comp continuous_subtype_val
    have h1 : Continuous fun p : (turnPair 0).Pairs => frameAt p.1.proj p.1.2.1 :=
      coords.continuous.comp (continuous_snd.comp
        ((ClosedBall.tangentHomeomorph 4).continuous.comp (continuous_fst.comp hsplit)))
    have h2 : Continuous fun p : (turnPair 0).Pairs => frameAt p.1.proj p.1.2.2 :=
      coords.continuous.comp (continuous_snd.comp
        ((ClosedBall.tangentHomeomorph 4).continuous.comp (continuous_snd.comp hsplit)))
    exact planeVec.continuous.comp (by unfold cdet; fun_prop)⟩

/-- Independent pairs have determinant not zero. -/
theorem mapsTo_globalDet : MapsTo globalDet (turnPair 0).independentPairs {0}ᶜ := fun p hp =>
  (turnPair 0).mapsTo_determinant p.1.proj p.2 (frameAt p.1.proj) (frameAt_J _)
    (show p.1.2 ∈ _ from hp)

/-- A real linear map of `ℂ²` that commutes with `i` commutes with all complex factors. -/
theorem map_complex_smul (L : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ))
    (hL : ∀ v, L (Complex.I • v) = Complex.I • L v) (z : ℂ) (v : ℂ × ℂ) :
    L (z • v) = z • L v := by
  have e : ∀ w : ℂ × ℂ, z • w = z.re • w + z.im • (Complex.I • w) := fun w => by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  rw [e, e, map_add, map_smul, map_smul, hL]

/-- Two complex frames change the determinant by one factor, not zero. -/
theorem exists_factor (L : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ)) (hL : ∀ v, L (Complex.I • v) = Complex.I • L v) :
    ∃ k : ℂ, k ≠ 0 ∧ ∀ a b, cdet (L a) (L b) = k * cdet a b := by
  have key : ∀ a b, cdet (L a) (L b) = cdet (L (1, 0)) (L (0, 1)) * cdet a b := by
    have e : ∀ a : ℂ × ℂ, L a = a.1 • L (1, 0) + a.2 • L (0, 1) := fun a => by
      rw [← map_complex_smul L hL, ← map_complex_smul L hL, ← map_add]
      congr 1
      ext <;> simp
    intro a b
    rw [e a, e b]
    simp only [cdet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  refine ⟨_, fun h0 => ?_, key⟩
  have := key (L.symm (1, 0)) (L.symm (0, 1))
  rw [L.apply_symm_apply, L.apply_symm_apply, h0, zero_mul] at this
  simp [cdet] at this

/-- **A value of the Chern class.**  The trivial complex plane bundle of the ball has first Chern
class zero. -/
theorem isChernClass_standard : (turnPair 0).IsChernClass 0 := by
  refine ⟨relativeCohomology.map ℤ ℤ 2 globalDet mapsTo_globalDet
    (relativeCohomology.complexGenerator 1), fun x hx φ hφ => ?_, ?_⟩
  · let L : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) := (frameAt x).symm.trans φ
    have hL : ∀ v, L (Complex.I • v) = Complex.I • L v := fun v => by
      have e : (frameAt x).symm (Complex.I • v) = (turnPair 0).J x ((frameAt x).symm v) := by
        apply (frameAt x).injective
        rw [frameAt_J, (frameAt x).apply_symm_apply, (frameAt x).apply_symm_apply]
      change φ ((frameAt x).symm (Complex.I • v)) = _
      rw [e, hφ]
      rfl
    obtain ⟨k, hk, hdet⟩ := exists_factor L hL
    have hd : ∀ p : TangentSpace (𝓡∂ 4) x × TangentSpace (𝓡∂ 4) x,
        cdet (φ p.1) (φ p.2) = k * cdet (frameAt x p.1) (frameAt x p.2) := fun p => by
      rw [← hdet]
      simp [L]
    have hm : MapsTo (globalDet.comp ((turnPair 0).pairsAt x hx))
        ((turnPair 0).pairsAt x hx ⁻¹' (turnPair 0).independentPairs) {0}ᶜ :=
      mapsTo_globalDet.comp (mapsTo_preimage _ _)
    rw [← LinearMap.comp_apply, ← relativeCohomology.map_comp ℤ ℤ 2 globalDet
      ((turnPair 0).pairsAt x hx) mapsTo_globalDet (mapsTo_preimage _ _) hm]
    refine LinearMap.congr_fun ?_ _
    refine relativeCohomology.map_eq_of_homotopy ℤ ℤ 2 hm _
      ⟨fun q => planeVec (Complex.exp ((q.1 : ℝ) * Complex.log k) *
        cdet (frameAt x q.2.1) (frameAt x q.2.2)), by unfold cdet; fun_prop⟩
      (fun p => ?_) (fun p => ?_) fun t p hp => ?_
    · change planeVec _ = planeVec _
      simp
      rfl
    · change planeVec (Complex.exp (((1 : unitInterval) : ℝ) * Complex.log k) *
        cdet (frameAt x p.1) (frameAt x p.2)) = planeVec (cdet (φ p.1) (φ p.2))
      rw [hd p, Icc.coe_one, Complex.ofReal_one, one_mul, Complex.exp_log hk]
    · intro h0
      have h1 : planeVec (cdet (frameAt x p.1) (frameAt x p.2)) ≠ 0 := hm hp
      exact h1 (funext fun _ =>
        (mul_eq_zero.1 (congrFun h0 0)).resolve_left (Complex.exp_ne_zero _))
  · have hm : MapsTo (globalDet.comp (turnPair 0).zeroPair) ∅ {0}ᶜ := mapsTo_empty _ _
    rw [map_zero, ← LinearMap.comp_apply, ← relativeCohomology.map_comp ℤ ℤ 2 globalDet
      (turnPair 0).zeroPair mapsTo_globalDet (mapsTo_empty _ _) hm]
    have hfac : globalDet.comp (turnPair 0).zeroPair =
        (ContinuousMap.const PUnit.{1} (0 : Fin 1 → ℂ)).comp
          (ContinuousMap.const _ PUnit.unit) := by
      refine ContinuousMap.ext fun p => funext fun i => ?_
      have h0 : ∀ y : D4, frameAt y (0 : TangentSpace (𝓡∂ 4) y) = 0 := fun y => map_zero _
      change planeVec (cdet (frameAt p.1 0) (frameAt p.1 0)) i = (0 : Fin 1 → ℂ) i
      simp [planeVec, cdet, h0]
    have hm' : MapsTo ((ContinuousMap.const PUnit.{1} (0 : Fin 1 → ℂ)).comp
        (ContinuousMap.const ↥((turnPair 0).punctures : Set D4)ᶜ PUnit.unit)) ∅ {0}ᶜ :=
      mapsTo_empty _ _
    have e : relativeCohomology.map ℤ ℤ 2 (globalDet.comp (turnPair 0).zeroPair) hm =
        relativeCohomology.map ℤ ℤ 2 _ hm' := by simp only [hfac]
    rw [e, relativeCohomology.map_comp ℤ ℤ 2 (ContinuousMap.const PUnit.{1} (0 : Fin 1 → ℂ))
      (ContinuousMap.const _ PUnit.unit) (mapsTo_empty _ _) (mapsTo_empty _ _) hm']
    have := relativeCohomology.subsingleton_of_discreteTopology (R := ℤ) (A := ℤ)
      (X := PUnit.{1}) ∅ (two_ne_zero : (2 : ℕ) ≠ 0)
    rw [LinearMap.comp_apply]
    rw [Subsingleton.elim (relativeCohomology.map ℤ ℤ 2
      (ContinuousMap.const PUnit.{1} (0 : Fin 1 → ℂ)) (mapsTo_empty _ _) _) 0, map_zero]

section Flat

open FlatHalfSpace

/-- **The orientation is part of the notion, in coordinates.**  Multiplication by `i` does not
induce the reversed orientation of the half-space. -/
theorem not_isAlmostComplexFamilyOn_neg_flat :
    ¬ IsAlmostComplexFamilyOn (-FlatHalfSpace.orientation ⊤) univ
      (fun _ => field fun _ => turn 0) := by
  intro h
  let x : (⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)) := boundaryIncl 0
  let b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x) :=
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  have e1 : b 1 = field (fun _ => turn 0) x (b 0) := by
    change (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis 1 =
      mulUnit (turn 0) ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis 0)
    rw [mulUnit_turn_zero]
    ext i
    fin_cases i <;> simp [mulI_apply]
  have e3 : b 3 = field (fun _ => turn 0) x (b 2) := by
    change (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis 3 =
      mulUnit (turn 0) ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis 2)
    rw [mulUnit_turn_zero]
    ext i
    fin_cases i <;> simp [mulI_apply]
  have h0 := (h.2 0 ⟨le_rfl, zero_le_one⟩ x trivial).2 b e1 e3
  rw [orientation_field (fun _ => turn 0) x b e1 e3] at h0
  exact Module.Ray.ne_neg_self _ h0

/-- The differential of the boundary inclusion, applied. -/
theorem mfderiv_boundaryIncl_apply (y v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡∂ 4) boundaryIncl y v = embed v :=
  DFunLike.congr_fun (mfderiv_boundaryIncl y) v

/-- **A positive normal, in coordinates.**  Along `0 × ℝ³`, with the standard orientation, the
complex tangencies of `i` are the planes of the last two coordinates, and the first coordinate
vector is their positive normal. -/
theorem isPositiveNormal_flat :
    IsPositiveNormal (Manifold.Orientation.euclidean 3) boundaryIncl (field fun _ => turn 0)
      (fun _ => (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) := by
  intro y
  refine ⟨fun w h => ?_, fun b h0 h2 => ?_⟩
  · let w' : EuclideanSpace ℝ (Fin 3) := w
    have h1 : mulUnit (turn 0) (embed (EuclideanSpace.single 0 1)) = embed w' :=
      (congrArg (mulUnit (turn 0))
        (mfderiv_boundaryIncl_apply y (EuclideanSpace.single 0 1))).symm.trans
        (h.trans (mfderiv_boundaryIncl_apply y w'))
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h1
    simp [mulUnit_turn_zero, mulI_apply, embed_apply] at h'
  · let B : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := b
    have hB : mulUnit (turn 0) (embed (B 1)) = embed (B 2) :=
      (congrArg (mulUnit (turn 0)) (mfderiv_boundaryIncl_apply y (B 1))).symm.trans
        (h2.trans (mfderiv_boundaryIncl_apply y (B 2)))
    have c0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) hB
    have c2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) hB
    have c3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hB
    simp [mulUnit_turn_zero, mulI_apply, embed_apply] at c0 c2 c3
    have hd := isUnit_iff_ne_zero.1 (
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det).1
      ⟨B.linearIndependent, B.span_eq⟩)
    rw [Basis.orientation_reindex]
    change _ = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) _
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
    refine congrArg _ (?_ : B.orientation = _)
    refine ((Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
    have e0 : B 0 = EuclideanSpace.single 0 1 := h0
    have e : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det B = B 1 1 ^ 2 + B 1 2 ^ 2 := by
      rw [Basis.det_apply, Matrix.det_fin_three]
      simp [Basis.toMatrix_apply, e0, c0, ← c2, ← c3]
      ring
    rw [e] at hd ⊢
    exact lt_of_le_of_ne (by positivity) (Ne.symm hd)

/-- The opposite vector is no positive normal. -/
theorem not_isPositiveNormal_neg_flat :
    ¬ IsPositiveNormal (Manifold.Orientation.euclidean 3) boundaryIncl (field fun _ => turn 0)
      (fun _ => (-EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) := by
  intro h
  let a : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![-EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]
  have ha : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det a = -1 := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [a, Basis.toMatrix_apply]
  obtain ⟨hli, hsp⟩ := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det).2
    (isUnit_iff_ne_zero.2 (ha.trans_ne (by norm_num)))
  let B : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := Basis.mk hli hsp.ge
  let y : EuclideanSpace ℝ (Fin 3) := 0
  let b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y) := B
  have h2 : mulUnit (turn 0) (embed (B 1)) = embed (B 2) := by
    rw [mulUnit_turn_zero]
    ext i
    fin_cases i <;> simp [B, a, mulI_apply, embed_apply]
  have hp := (h y).2 b (show B 0 = _ by simp [B, a])
    ((congrArg (mulUnit (turn 0)) (mfderiv_boundaryIncl_apply y (B 1))).trans
      (h2.trans (mfderiv_boundaryIncl_apply y (B 2)).symm))
  rw [Basis.orientation_reindex] at hp
  have hp' : B.orientation = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation :=
    (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) _).injective hp
  have hd := (Basis.orientation_eq_iff_det_pos _ _).1 hp'.symm
  rw [show ⇑B = a from Basis.coe_mk _ _, ha] at hd
  linarith

/-- A complex tangency is no positive normal. -/
theorem not_isPositiveNormal_tangency :
    ¬ IsPositiveNormal (Manifold.Orientation.euclidean 3) boundaryIncl (field fun _ => turn 0)
      (fun _ => (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))) := fun h => by
  refine (h 0).1 (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ?_
  refine (congrArg (mulUnit (turn 0)) (mfderiv_boundaryIncl_apply 0 _)).trans
    (Eq.trans ?_ (mfderiv_boundaryIncl_apply 0 _).symm)
  rw [mulUnit_turn_zero]
  ext i
  fin_cases i <;> simp [mulI_apply, embed_apply]

/-- A hyperplane in the interior is no piece of the boundary and has no restriction, although
multiplication by `i` has a positive normal along it. -/
theorem not_restrictsTo_innerIncl :
    ∀ (s : SpinCStructure (FlatHalfSpace.orientation ⊤))
      (t : Manifold.VectorFieldClass (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      ¬ RestrictsTo (Manifold.Orientation.euclidean 3) innerIncl s t := fun _ _ h => by
  have h' := h.1.2.2.2 0
  rw [← ModelWithCorners.compl_interior] at h'
  exact h' (isInteriorPoint_innerIncl 0)

/-- **A piece of the boundary is immersed.**  Along a homeomorphism with the boundary of the
half-space that is not immersed there is no restriction. -/
theorem not_restrictsTo_cubeIncl :
    ∀ (s : SpinCStructure (FlatHalfSpace.orientation ⊤))
      (t : Manifold.VectorFieldClass (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      ¬ RestrictsTo (Manifold.Orientation.euclidean 3) cubeIncl s t := fun _ _ h => by
  have h1 := h.1.2.2.1 0 (a₁ := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    (a₂ := (0 : EuclideanSpace ℝ (Fin 3)))
    ((mfderiv_cubeIncl 0 _).trans (Eq.trans (congrArg embed (by ext i; fin_cases i <;> simp))
      (mfderiv_cubeIncl 0 _).symm))
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h1

/-- **A piece of the boundary is a union of components.**  The boundary of the half-space without
its origin is an open part of the boundary, not closed, and no structure restricts to it. -/
theorem not_restrictsTo_openPart :
    ∀ (oY : Manifold.Orientation (𝓡 3) boundarySpace)
      (s : SpinCStructure (FlatHalfSpace.orientation ⊤))
      (t : Manifold.VectorFieldClass (𝓡 3) boundarySpace),
      ¬ RestrictsTo oY (fun y : boundarySpace => boundaryIncl y.1) s t := fun _ _ _ h => by
  have h0 : boundaryIncl 0 ∈ closure (range fun y : boundarySpace => boundaryIncl y.1) := by
    have hc : Continuous boundaryIncl :=
      (embed.continuous.subtype_mk _).subtype_mk fun _ => trivial
    have h1 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ closure ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
      (dense_compl_singleton 0) 0
    refine closure_mono ?_ (image_closure_subset_closure_image hc ⟨0, h1, rfl⟩)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨y, hy⟩ := h.1.2.1.isClosed_range.closure_eq ▸ h0
  refine y.2 ?_
  have h2 := congrArg (fun x : (⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)) =>
    imagPart x.1.val) hy
  simpa [boundaryIncl, imagPart_embed] using h2

/-- The arc `(u², u, 0, 0)`, `0 ≤ u ≤ 1`, of the half-space is a one-manifold. -/
theorem exists_isEmbeddedOneManifold_parabola :
    ∃ C : Set ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)), IsEmbeddedOneManifold C ∧
      (∃ x ∈ C, (𝓡∂ 4).IsInteriorPoint x) ∧ (∃ x ∈ C, ¬ (𝓡∂ 4).IsInteriorPoint x) ∧
      ∀ x : ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)), ∀ u ∈ Icc (0 : ℝ) 1,
        x.1.val = !₂[u ^ 2, u, 0, 0] → x ∈ C := by
  let f : ℝ → EuclideanSpace ℝ (Fin 4) := fun s => !₂[(1 - s) ^ 2, 1 - s, 0, 0]
  let a : ℝ → ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)) := fun s =>
    ⟨⟨f s, by simp only [f]; simpa using sq_nonneg (1 - s)⟩, trivial⟩
  let b : Fin 1 → ℝ → ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)) := fun _ => a
  let c : Fin 0 → Circle → ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)) :=
    fun i => i.elim0
  have hf : ContDiff ℝ ∞ f := contDiff_euclidean.2 fun i => by fin_cases i <;> simp [f] <;> fun_prop
  have hchart : ∀ y, ⇑(extChartAt (𝓡∂ 4) (y : ↥(⊤ : TopologicalSpace.Opens
      (EuclideanHalfSpace 4)))) = fun q => q.1.val := fun y => by
    funext q
    rw [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      atlas_eq _ _ (chart_mem_atlas (EuclideanHalfSpace 4) y)]
    rfl
  have ha : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ a := by
    refine contMDiff_iff.2 ⟨(hf.continuous.subtype_mk _).subtype_mk _, fun x y => ?_⟩
    refine hf.contDiffOn.congr fun z _ => ?_
    simp only [Function.comp_apply, hchart]
    simp [a, chartAt_self_eq]
  have hint : ∀ s, s ≠ 1 → (𝓡∂ 4).IsInteriorPoint (a s) := fun s hs => by
    change extChartAt (𝓡∂ 4) (a s) (a s) ∈ interior (Set.range (𝓡∂ 4))
    rw [interior_range_modelWithCornersEuclideanHalfSpace, hchart]
    change (0 : ℝ) < f s 0
    simpa [f] using sq_pos_of_ne_zero (sub_ne_zero.2 hs.symm)
  have hinj : Function.Injective a := fun s t h => by
    have h' := congrArg (fun q : ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)) =>
      q.1.val 1) h
    simp only [a, f] at h'
    simpa using h'
  have : T2Space (EuclideanHalfSpace 4) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  have hemb : Topology.IsEmbedding (Sum.elim (fun p : Fin 1 × Icc (0 : ℝ) 1 => b p.1 p.2)
      fun p : Fin 0 × Circle => c p.1 p.2) := by
    refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact (ha.continuous.comp (continuous_subtype_val.comp continuous_snd)).sumElim
        (continuous_iff_continuousAt.2 fun p => p.1.elim0)
    · rintro (⟨i, u⟩ | ⟨i, _⟩) (⟨j, v⟩ | ⟨j, _⟩) h
      · exact congrArg Sum.inl (Prod.ext (Subsingleton.elim _ _) (Subtype.ext (hinj h)))
      all_goals first | exact i.elim0 | exact j.elim0
  have hvel : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) a s) := fun s => by
    have hd : HasFDerivAt f (fderiv ℝ f s) s := (hf.differentiable (by simp) s).hasFDerivAt
    have hm : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) a s = fderiv ℝ f s := by
      refine HasMFDerivAt.mfderiv ⟨ha.continuous.continuousAt, ?_⟩
      have e : writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡∂ 4) s a = f := by
        funext z
        simp only [writtenInExtChartAt, Function.comp_apply, hchart]
        simp [a, chartAt_self_eq]
      rw [e]
      exact hd.hasFDerivWithinAt
    rw [hm]
    intro (v : ℝ) (w : ℝ) hvw
    have h1 : HasFDerivAt (fun t => f t 1)
        ((EuclideanSpace.proj (1 : Fin 4)).comp (fderiv ℝ f s)) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp s hd
    have h2 : HasFDerivAt (fun t => f t 1) (-(ContinuousLinearMap.id ℝ ℝ)) s :=
      ((hasFDerivAt_id s).const_sub 1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp [f])
    have h3 := congrArg (fun u : EuclideanSpace ℝ (Fin 4) => u 1) hvw
    have h4 := DFunLike.congr_fun (h1.unique h2)
    have h5 := (h4 v).symm.trans (h3.trans (h4 w))
    simp only [neg_apply, ContinuousLinearMap.id_apply, neg_inj] at h5
    exact h5
  refine ⟨_, ⟨1, 0, b, c, fun _ => ⟨ha.contMDiffOn, fun s hs => ?_⟩, fun i => i.elim0,
    fun _ s hs => hint s hs.2.ne, fun i => i.elim0, hemb, rfl⟩,
    ⟨a 0, ⟨Sum.inl (0, ⟨0, by simp⟩), rfl⟩, hint 0 zero_ne_one⟩,
    ⟨a 1, ⟨Sum.inl (0, ⟨1, by simp⟩), rfl⟩, not_isInteriorPoint _ (by simp [a, f])⟩,
    fun x u hu hx => ⟨Sum.inl (0, ⟨1 - u, by linarith [hu.2], by linarith [hu.1]⟩),
      Subtype.ext (Subtype.ext (by simp [b, a, f, hx]))⟩⟩
  rw [mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (uniqueDiffOn_Icc zero_lt_one s hs)) (ha.mdifferentiableAt (by simp))]
  exact hvel s

/-- **The one-manifold may end on the boundary.**  In the half-space an arc from an interior point,
a possible puncture, to a boundary point is one of the sets off which homologous pairs are
isotopic. -/
theorem exists_isEmbeddedOneManifold_arc :
    ∃ C : Set ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)), IsEmbeddedOneManifold C ∧
      (∃ x ∈ C, (𝓡∂ 4).IsInteriorPoint x) ∧ ∃ x ∈ C, ¬ (𝓡∂ 4).IsInteriorPoint x := by
  let ⟨C, hC, h1, h2, _⟩ := exists_isEmbeddedOneManifold_parabola
  exact ⟨C, hC, h1, h2⟩

/-- The arc `(u², u³, 0, 0)`, `0 ≤ u ≤ 1`, of the half-space is no one-manifold: it is not smooth at
its end on the boundary. -/
theorem not_isEmbeddedOneManifold_cusp :
    ¬ IsEmbeddedOneManifold {x : ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)) |
      ∃ u ∈ Icc (0 : ℝ) 1, x.1.val = !₂[u ^ 2, u ^ 3, 0, 0]} := fun hC =>
  hC.not_cusp (p := ⟨⟨0, le_rfl⟩, trivial⟩) ⟨0, by simp, by ext i; fin_cases i <;> simp⟩
    (contDiff_const (c := 1)) one_ne_zero fun x ⟨u, _, hx⟩ => by simp [hx]; ring

/-- The closed curve `(2 + x, (1 + x) y, 0, 0)`, `x² + y² = 1`, has a cusp and is no
one-manifold. -/
theorem not_isEmbeddedOneManifold_closed_cusp :
    ¬ IsEmbeddedOneManifold {x : ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)) |
      ∃ z : Circle, x.1.val = !₂[2 + (z : ℂ).re, (1 + (z : ℂ).re) * (z : ℂ).im, 0, 0]} :=
  fun hC => hC.not_cusp (p := ⟨⟨EuclideanSpace.single 0 1, by simp⟩, trivial⟩)
    ⟨-1, by ext i; fin_cases i <;> simp; norm_num⟩ ((contDiff_const (c := 3)).sub contDiff_id)
    (by simp; norm_num) fun x ⟨z, hx⟩ => by
      have := z.normSq_coe
      rw [Complex.normSq_apply] at this
      simp [hx]
      linear_combination (1 + (z : ℂ).re) ^ 2 * this

/-- Two segments that cross are no one-manifold. -/
theorem not_isEmbeddedOneManifold_cross :
    ¬ IsEmbeddedOneManifold {x : ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)) |
      ∃ u ∈ Icc (-1 : ℝ) 1, x.1.val = !₂[1, u, 0, 0] ∨ x.1.val = !₂[1, 0, u, 0]} := by
  set C := {x : ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)) |
    ∃ u ∈ Icc (-1 : ℝ) 1, x.1.val = !₂[1, u, 0, 0] ∨ x.1.val = !₂[1, 0, u, 0]}
  intro hC
  let b (k : Fin 4) (u : ℝ) : EuclideanSpace ℝ (Fin 4) :=
    EuclideanSpace.single 0 1 + u • EuclideanSpace.single k 1
  let p : ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)) := ⟨⟨b 0 0, by simp [b]⟩, trivial⟩
  obtain ⟨a, s, hs, ha, ⟨j, hj⟩, hap, hmC, hm⟩ := hC.exists_curve (p := p)
    ⟨0, by simp, .inl (by ext i; fin_cases i <;> simp [b, p])⟩
  have key : ∀ k : Fin 4, k = 1 ∧ j = 2 ∨ k = 2 ∧ j = 1 → False := fun k hk => by
    have h1 := ((ha j).differentiableOn (by simp) s hs).hasDerivWithinAt.eventually_ne (c := 0) hj
    have h2 : ∀ᶠ t in 𝓝[Icc 0 1] s, (a t).1.val k = 0 := by
      rw [eventually_nhdsWithin_iff] at h1 ⊢
      filter_upwards [h1] with t ht hti
      by_cases hts : t = s
      · rw [(hap t hti).2 hts]
        rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [p, b]
      · have := ht ⟨hti, hts⟩
        obtain ⟨u, -, hu | hu⟩ := hmC hti <;> rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp_all
    have h3 : ∀ᶠ q in 𝓝[C] p, q.1.val k = 0 := hm ▸ Filter.eventually_map.2 h2
    have h0 : ∀ u, 0 ≤ b k u 0 := fun u => by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [b]
    have h4 : Filter.Tendsto (fun u => (⟨⟨b k u, h0 u⟩, trivial⟩ :
        ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)))) (𝓝 0) (𝓝[C] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨Continuous.tendsto' ?_ _ _ ?_, ?_⟩
      · refine (Continuous.subtype_mk ?_ _).subtype_mk _
        fun_prop
      · simp [b, p]
      · filter_upwards [Icc_mem_nhds (a := (-1 : ℝ)) (b := 1) (by simp) (by simp)] with u hu
        refine ⟨u, hu, ?_⟩
        rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact .inl (by ext i; fin_cases i <;> simp [b])
        · exact .inr (by ext i; fin_cases i <;> simp [b])
    obtain ⟨u, hu, hu0⟩ := ((h4.eventually h3).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    refine hu0 ?_
    rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simpa [b] using hu
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, (a t).1.val 0 = 1 ∧ (a t).1.val 3 = 0 := fun t ht => by
    obtain ⟨u, -, hu | hu⟩ := hmC ht <;> simp [hu]
  fin_cases j
  · exact hj ((derivWithin_congr (fun t ht => (h0 t ht).1) (h0 s hs).1).trans
      (congrFun (derivWithin_fun_const ..) s))
  · exact key 2 (.inr ⟨rfl, rfl⟩)
  · exact key 1 (.inl ⟨rfl, rfl⟩)
  · exact hj ((derivWithin_congr (fun t ht => (h0 t ht).2) (h0 s hs).2).trans
      (congrFun (derivWithin_fun_const ..) s))

/-- **Punctures do not count.**  Taking away an interior point from multiplication by `i` on the
half-space changes the pair and not its `Spin^c` structure. -/
theorem exists_spinC_eq_punctures_ne :
    ∃ S S' : AlmostComplexPair (FlatHalfSpace.orientation ⊤),
      S.punctures ≠ S'.punctures ∧ S.spinC = S'.spinC := by
  classical
  obtain ⟨C, hC, ⟨p, hpC, hp⟩, -⟩ := exists_isEmbeddedOneManifold_arc
  let J : ∀ x : ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)),
      TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x := field fun _ => turn 0
  have hJ : ∀ U, IsAlmostComplexFamilyOn (FlatHalfSpace.orientation ⊤) U (fun _ => J) := fun U =>
    ⟨(continuous_field continuous_const).continuousOn,
      fun _ _ x _ => ⟨mulUnit_sq (turn_norm 0), orientation_field (fun _ => turn 0) x⟩⟩
  let S : AlmostComplexPair (FlatHalfSpace.orientation ⊤) :=
    { punctures := ∅, isInterior := by simp, J := J, eq_zero := by simp,
      isAlmostComplex := hJ _ }
  let S' : AlmostComplexPair (FlatHalfSpace.orientation ⊤) :=
    { punctures := {p}
      isInterior := fun q hq => by rwa [Finset.mem_singleton.1 hq]
      J := fun x => if x = p then 0 else J x
      eq_zero := fun q hq => by simp [Finset.mem_singleton.1 hq]
      isAlmostComplex := by
        refine ⟨(hJ _).1.congr fun q hq => ?_, fun t ht x hx => ?_⟩
        · have hne : q.2.1 ≠ p := fun h => hq.2 (by simp [h])
          simp [hne]
        · have hne : x ≠ p := fun h => hx (by simp [h])
          simpa [hne] using (hJ {x}).2 t ht x rfl }
  refine ⟨S, S', fun h => ?_, Quot.sound ⟨C, fun _ => J, hC, by simp [S, S', hpC], hJ _,
    fun x hx => ?_⟩⟩
  · exact Finset.notMem_empty p ((show (∅ : Finset _) = {p} from h) ▸ Finset.mem_singleton_self p)
  · have hne : x ≠ p := fun h => hx (h ▸ hpC)
    simp [S, S', hne]

end Flat

section Distinct

open FlatHalfSpace

/-- The two-sphere of unit imaginary quaternions. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The first vector of `ℝ⁴`. -/
abbrev unit4 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1

/-- An endomorphism with square `-1` does not keep the line of `1` fixed. -/
theorem imagPart_apply_ne_zero {A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hA : ∀ v, A (A v) = -v) : imagPart (A unit4) ≠ 0 := by
  intro h
  let B : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := A
  have hB : B unit4 = (B unit4 0) • unit4 := by
    have hz : imagPart (B unit4) = 0 := h
    rw [imagPart_apply] at hz
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hz
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hz
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hz
    simp at h1 h2 h3
    ext i
    fin_cases i <;> simp [h1, h2, h3]
  have h0 : B (B unit4) = -unit4 := hA unit4
  rw [hB, map_smul, hB, smul_smul] at h0
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h0
  simp at h1
  nlinarith [mul_self_nonneg (B unit4 0)]

/-- The normalised imaginary part. -/
def normalise (v : {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0}) : S2 :=
  ⟨‖v.1‖⁻¹ • v.1, mem_sphere_zero_iff_norm.2 <| by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 v.2)⟩

/-- It is continuous. -/
theorem continuous_normalise : Continuous normalise :=
  ((continuous_subtype_val.norm.inv₀ fun v => norm_ne_zero_iff.2 v.2).smul
    continuous_subtype_val).subtype_mk _

/-- **No puncture on the boundary.**  A point of the boundary sphere is no puncture. -/
theorem equator_notMem_punctures :
    ∀ (S : AlmostComplexPair (orientation punctured))
      (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      equator n ∉ S.punctures :=
  fun S n h => not_isInteriorPoint_equator n (S.isInterior _ h)

/-- The image of `1` under a family over the boundary, as a map of the sphere. -/
theorem continuous_imagPart_family {U : Set ↥punctured}
    {H : ℝ → ∀ x : ↥punctured, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (h : IsAlmostComplexFamilyOn (orientation punctured) U H) (hU : ∀ n, equator n ∈ U) :
    Continuous fun q : unitInterval × S2 => imagPart (H q.1 (equator q.2) unit4) := by
  have hp : Continuous fun q : unitInterval × S2 =>
      ((q.1 : ℝ), (⟨equator q.2, unit4⟩ : TangentBundle (𝓡∂ 4) ↥punctured)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_vector.comp ((continuous_equator.comp continuous_snd).prodMk continuous_const))
  exact imagPart.continuous.comp
    (continuous_coord.comp (h.1.comp_continuous hp fun q => ⟨q.1.2, hU q.2⟩))

/-- A pair as a map of the two-sphere: the direction of its value at `1` on the boundary. -/
def boundaryMap (S : AlmostComplexPair (orientation punctured)) : C(S2, S2) :=
  ⟨fun n => normalise ⟨imagPart (S.J (equator n) unit4), imagPart_apply_ne_zero
      (S.isAlmostComplex.2 0 ⟨le_rfl, zero_le_one⟩ _ (equator_notMem_punctures S n)).1⟩,
    continuous_normalise.comp (Continuous.subtype_mk
      ((continuous_imagPart_family S.isAlmostComplex (equator_notMem_punctures S)).comp
        (continuous_const (y := (0 : unitInterval)) |>.prodMk continuous_id)) _)⟩

/-- The point `(0, r n)` of the boundary over a point `n` of the sphere and a radius `r > 0`. -/
def spherePoint (r : Ioi (0 : ℝ)) (n : S2) : ↥punctured :=
  ⟨⟨(r : ℝ) • (equator n).1.val, by simp [equator, embed_apply]⟩, fun h => (equator n).2 <| by
    have h' : imagPart ((r : ℝ) • (equator n).1.val) = 0 := h
    rw [map_smul] at h'
    exact (smul_eq_zero.1 h').resolve_left (ne_of_gt r.2)⟩

/-- It is a boundary point, and `r` is its distance from the origin. -/
theorem spherePoint_spec (r : Ioi (0 : ℝ)) (n : S2) :
    ¬ (𝓡∂ 4).IsInteriorPoint (spherePoint r n) ∧ ‖imagPart (spherePoint r n).1.val‖ = r := by
  refine ⟨not_isInteriorPoint _ (by simp [spherePoint, equator, embed_apply]), ?_⟩
  have h : imagPart (equator n).1.val = n.1 := by
    ext i
    fin_cases i <;> simp [equator, imagPart_apply, embed_apply]
  rw [show (spherePoint r n).1.val = (r : ℝ) • (equator n).1.val from rfl, map_smul, h, norm_smul,
    norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos r.2]

/-- At radius one it is the point of the equator. -/
theorem spherePoint_one (n : S2) : spherePoint ⟨1, Set.mem_Ioi.2 one_pos⟩ n = equator n :=
  Subtype.ext (Subtype.ext (one_smul ℝ _))

variable {U : Set ↥punctured}
  {H : ℝ → ∀ x : ↥punctured, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}

/-- The directions of a family on spheres whose time and radius depend on a parameter. -/
theorem continuous_sphereDirection {T : Type} [TopologicalSpace T]
    (h : IsAlmostComplexFamilyOn (orientation punctured) U H) {τ : T → unitInterval}
    (hτ : Continuous τ) {ρ : T → Ioi (0 : ℝ)} (hρ : Continuous ρ)
    (hU : ∀ q n, spherePoint (ρ q) n ∈ U) :
    Continuous fun p : T × S2 => normalise ⟨imagPart (H (τ p.1) (spherePoint (ρ p.1) p.2) unit4),
      imagPart_apply_ne_zero (h.2 _ (τ p.1).2 _ (hU p.1 p.2)).1⟩ := by
  have hpt : Continuous fun p : T × S2 => spherePoint (ρ p.1) p.2 :=
    (((continuous_subtype_val.comp (hρ.comp continuous_fst)).smul
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_equator.comp continuous_snd)))).subtype_mk _).subtype_mk _
  have hp : Continuous fun p : T × S2 => ((τ p.1 : ℝ),
      (⟨spherePoint (ρ p.1) p.2, unit4⟩ : TangentBundle (𝓡∂ 4) ↥punctured)) :=
    (continuous_subtype_val.comp (hτ.comp continuous_fst)).prodMk
      (continuous_vector.comp (hpt.prodMk continuous_const))
  exact continuous_normalise.comp ((imagPart.continuous.comp
    (continuous_coord.comp (h.1.comp_continuous hp fun q => ⟨(τ q.1).2, hU q.1 q.2⟩))).subtype_mk _)

/-- The directions of a family on the sphere of one time and radius. -/
def sphereMap (h : IsAlmostComplexFamilyOn (orientation punctured) U H) (t : unitInterval)
    (r : Ioi (0 : ℝ)) (hU : ∀ n, spherePoint r n ∈ U) : C(S2, S2) :=
  ⟨fun n => normalise ⟨imagPart (H t (spherePoint r n) unit4),
      imagPart_apply_ne_zero (h.2 _ t.2 _ (hU n)).1⟩,
    (continuous_sphereDirection h (τ := fun _ : Unit => t) continuous_const
      (ρ := fun _ : Unit => r) continuous_const fun _ => hU).comp
        (f := fun n : S2 => ((), n)) (continuous_const.prodMk continuous_id)⟩

/-- Along a path of times and radii it moves by a homotopy. -/
theorem homotopic_sphereMap (h : IsAlmostComplexFamilyOn (orientation punctured) U H)
    (τ : C(unitInterval, unitInterval)) (ρ : C(unitInterval, Ioi (0 : ℝ)))
    (hU : ∀ q n, spherePoint (ρ q) n ∈ U) :
    (sphereMap h (τ 0) (ρ 0) (hU 0)).Homotopic (sphereMap h (τ 1) (ρ 1) (hU 1)) :=
  ⟨⟨⟨_, continuous_sphereDirection h τ.continuous ρ.continuous hU⟩, fun _ => rfl, fun _ => rfl⟩⟩

/-- A pair gives homotopic maps of all spheres of the boundary, none of which meets a puncture. -/
theorem homotopic_boundaryMap_sphereMap (S : AlmostComplexPair (orientation punctured))
    (r : Ioi (0 : ℝ)) :
    (boundaryMap S).Homotopic
      (sphereMap S.isAlmostComplex 0 r fun n h =>
        (spherePoint_spec r n).1 (S.isInterior _ h)) := by
  have hmem : ∀ u : unitInterval, (1 - (u : ℝ)) + (u : ℝ) * r ∈ Ioi (0 : ℝ) := fun u => by
    simpa using (convex_Ioi (0 : ℝ)) (Set.mem_Ioi.2 one_pos) r.2 (sub_nonneg.2 u.2.2) u.2.1
      (sub_add_cancel 1 (u : ℝ))
  have hhom := homotopic_sphereMap S.isAlmostComplex (ContinuousMap.const _ 0)
    ⟨fun u => ⟨_, hmem u⟩, by fun_prop⟩ fun q n h => (spherePoint_spec _ n).1 (S.isInterior _ h)
  have e0 : (⟨_, hmem 0⟩ : Ioi (0 : ℝ)) = ⟨1, Set.mem_Ioi.2 one_pos⟩ := Subtype.ext (by simp)
  have e1 : (⟨_, hmem 1⟩ : Ioi (0 : ℝ)) = r := Subtype.ext (by simp)
  convert hhom using 1
  · ext1 n
    refine congrArg normalise (Subtype.ext ?_)
    change imagPart (S.J (equator n) unit4) = imagPart (S.J (spherePoint ⟨_, hmem 0⟩ n) unit4)
    rw [e0, spherePoint_one]
  · ext1 n
    refine congrArg normalise (Subtype.ext ?_)
    change imagPart (S.J (spherePoint r n) unit4) = imagPart (S.J (spherePoint ⟨_, hmem 1⟩ n) unit4)
    rw [e1]

/-- Homologous pairs give homotopic maps of the sphere: a sphere of the boundary of some radius
misses the finitely many ends of the one-manifold. -/
theorem homotopic_boundaryMap {S S' : AlmostComplexPair (orientation punctured)}
    (h : S.Homologous S') : (boundaryMap S).Homotopic (boundaryMap S') := by
  obtain ⟨C, H, ⟨m, k, a, c, -, -, hain, hcin, -, rfl⟩, -, hH, he⟩ := h
  obtain ⟨r, hr0, hr⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finite
    ((Set.finite_range fun i => ‖imagPart (a i 0).1.val‖).union
      (Set.finite_range fun i => ‖imagPart (a i 1).1.val‖))
  have hC : ∀ n, spherePoint ⟨r, hr0⟩ n ∈ (Set.range (Sum.elim
      (fun p : Fin m × Icc (0 : ℝ) 1 => a p.1 p.2) fun p : Fin k × Circle => c p.1 p.2))ᶜ := by
    rintro n ⟨⟨i, s⟩ | ⟨i, z⟩, hn⟩
    · have hint := (spherePoint_spec ⟨r, hr0⟩ n).1
      have hnorm : ‖imagPart (spherePoint ⟨r, hr0⟩ n).1.val‖ = r := (spherePoint_spec _ n).2
      rw [← hn] at hint hnorm
      rcases eq_or_lt_of_le s.2.1 with h0 | h0
      · exact hr (Or.inl ⟨i, by simpa [← h0] using hnorm⟩)
      rcases eq_or_lt_of_le s.2.2 with h1 | h1
      · exact hr (Or.inr ⟨i, by simpa [h1] using hnorm⟩)
      exact hint (hain i s ⟨h0, h1⟩)
    · have hint := (spherePoint_spec ⟨r, hr0⟩ n).1
      rw [← hn] at hint
      exact hint (hcin i z)
  have hH' := homotopic_sphereMap hH (ContinuousMap.id _) (ContinuousMap.const _ ⟨r, hr0⟩)
    fun _ => hC
  refine (homotopic_boundaryMap_sphereMap S ⟨r, hr0⟩).trans
    (ContinuousMap.Homotopic.trans ?_ (homotopic_boundaryMap_sphereMap S' ⟨r, hr0⟩).symm)
  convert hH' using 1
  · ext1 n
    refine congrArg normalise (Subtype.ext ?_)
    change imagPart (S.J _ unit4) = imagPart (H 0 _ unit4)
    rw [← (he _ (hC n)).1]
    rfl
  · ext1 n
    refine congrArg normalise (Subtype.ext ?_)
    change imagPart (S'.J _ unit4) = imagPart (H 1 _ unit4)
    rw [← (he _ (hC n)).2]
    rfl

/-- The pair of a continuous field of unit quaternions, without punctures. -/
def quaternionPair {u : ↥punctured → Fin 3 → ℝ} (hu : Continuous u)
    (hn : ∀ x, u x 0 ^ 2 + u x 1 ^ 2 + u x 2 ^ 2 = 1) :
    AlmostComplexPair (orientation punctured) where
  punctures := ∅
  isInterior := by simp
  J := field u
  eq_zero := by simp
  isAlmostComplex := ⟨(continuous_field hu).continuousOn,
    fun _ _ x _ => ⟨mulUnit_sq (hn x), orientation_field u x⟩⟩

/-- Its map of the sphere is the field on the boundary. -/
theorem boundaryMap_quaternionPair {u : ↥punctured → Fin 3 → ℝ} (hu : Continuous u)
    (hn : ∀ x, u x 0 ^ 2 + u x 1 ^ 2 + u x 2 ^ 2 = 1) (n : S2) (i : Fin 3) :
    (boundaryMap (quaternionPair hu hn) n).1 i = u (equator n) i := by
  have hv : imagPart (mulUnit (u (equator n)) unit4) = WithLp.toLp 2 (u (equator n)) := by
    ext j
    fin_cases j <;> simp [imagPart_apply, mulUnit_apply]
  have h1 : ‖(WithLp.toLp 2 (u (equator n)) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [hn]
  change (‖imagPart (mulUnit (u (equator n)) unit4)‖⁻¹ •
    imagPart (mulUnit (u (equator n)) unit4)) i = _
  rw [hv, h1, inv_one, one_smul]

/-- On the half-space without its axis left multiplication by `i` and by `v / |v|` give different
`Spin^c` structures: on the boundary sphere their directions are a constant and the identity. -/
theorem spinC_quaternionPair_ne :
    (quaternionPair (u := fun _ => turn 0) continuous_const fun _ => turn_norm 0).spinC ≠
      (quaternionPair continuous_direction direction_norm).spinC := by
  let S := quaternionPair (u := fun _ => turn 0) continuous_const fun _ => turn_norm 0
  let S' := quaternionPair continuous_direction direction_norm
  refine fun h => Brouwer.not_nullhomotopic_id_sphere (E := EuclideanSpace ℝ (Fin 3)) ?_
  let P : SpinCStructure (orientation punctured) → Prop :=
    Quot.lift (fun T => (boundaryMap T).Nullhomotopic) fun _ _ hT => propext
      ⟨fun ⟨y, hy⟩ => ⟨y, (homotopic_boundaryMap hT).symm.trans hy⟩,
        fun ⟨y, hy⟩ => ⟨y, (homotopic_boundaryMap hT).trans hy⟩⟩
  have hS : P S.spinC := by
    refine ⟨⟨EuclideanSpace.single 0 1, by simp⟩, ?_⟩
    refine (ContinuousMap.ext fun n => Subtype.ext ?_ :
      boundaryMap S = ContinuousMap.const _ _) ▸ ContinuousMap.Homotopic.refl _
    ext i
    rw [boundaryMap_quaternionPair]
    fin_cases i <;> simp [turn]
  rw [show S.spinC = S'.spinC from h] at hS
  have e : boundaryMap S' = ContinuousMap.id S2 := by
    ext n i
    exact (boundaryMap_quaternionPair _ _ n i).trans (congrFun (direction_equator n) i)
  exact e ▸ (show (boundaryMap S').Nullhomotopic from hS)

/-- **Two structures.**  On the half-space without its axis there are pairs without punctures, left
multiplication by `i` and by `v / |v|`, that give different `Spin^c` structures. -/
theorem exists_spinC_ne : ∃ S S' : AlmostComplexPair (orientation punctured),
    S.punctures = ∅ ∧ S'.punctures = ∅ ∧ S.spinC ≠ S'.spinC :=
  ⟨_, _, rfl, rfl, spinC_quaternionPair_ne⟩

/-- A continuous family of unit quaternions gives a family of almost complex structures. -/
theorem isAlmostComplexFamilyOn_field {V : TopologicalSpace.Opens (EuclideanHalfSpace 4)}
    {u : ℝ → V → Fin 3 → ℝ} {U : Set V}
    (hu : ContinuousOn (fun q : ℝ × V => u q.1 q.2) (Icc 0 1 ×ˢ U))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, u t x 0 ^ 2 + u t x 1 ^ 2 + u t x 2 ^ 2 = 1) :
    IsAlmostComplexFamilyOn (orientation V) U fun t => field (u t) := by
  refine ⟨?_, fun t ht x hx => ⟨mulUnit_sq (hn t ht x hx), orientation_field _ x⟩⟩
  have hπ : Continuous fun p : ℝ × TangentBundle (𝓡∂ 4) V => (p.1, p.2.1) :=
    continuous_fst.prodMk ((FiberBundle.continuous_proj _ _).comp continuous_snd)
  have hc := (continuous_coord (U := V)).comp (continuous_snd (X := ℝ))
  have hu' : ∀ i, ContinuousOn (fun p : ℝ × TangentBundle (𝓡∂ 4) V => u p.1 p.2.1 i)
      (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U)) := fun i =>
    (continuous_apply i).comp_continuousOn (hu.comp hπ.continuousOn fun _ hp => hp)
  refine continuous_vector.comp_continuousOn ((Continuous.continuousOn
    ((FiberBundle.continuous_proj _ _).comp continuous_snd)).prodMk ?_)
  exact (((hu' 0).smul (mulI.continuous.comp hc).continuousOn).add
    ((hu' 1).smul (mulJ.continuous.comp hc).continuousOn)).add
      ((hu' 2).smul (mulK.continuous.comp hc).continuousOn)

/-- The points at which the direction `v / |v|` is `-i` are nowhere dense. -/
theorem dense_compl_direction : Dense {x : ↥punctured | direction x 0 = -1}ᶜ := by
  intro x
  by_cases hx : direction x 0 = -1
  · let y : ℝ → ↥punctured := fun s =>
      ⟨⟨x.1.val + s • EuclideanSpace.single 2 1, by simpa using x.1.2⟩, fun h => by
        have h1 : imagPart (x.1.val + s • EuclideanSpace.single 2 1) = 0 := h
        have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h1
        have h3 : x.1.val 1 = 0 := by simpa [imagPart_apply] using h2
        simp [direction, imagPart_apply, h3] at hx⟩
    have hy : Continuous y := ((continuous_const.add
      (continuous_id.smul continuous_const)).subtype_mk _).subtype_mk _
    have hx1 : x.1.val 2 = 0 := by
      have h1 := direction_norm x
      have h2 : direction x 1 = 0 := by
        rw [hx] at h1
        nlinarith [sq_nonneg (direction x 1), sq_nonneg (direction x 2)]
      have hne : ‖imagPart x.1.val‖ ≠ 0 := norm_ne_zero_iff.2 x.2
      simpa [imagPart_apply] using (div_eq_zero_iff.1 h2).resolve_right hne
    have h0 : y 0 = x := Subtype.ext (Subtype.ext (by simp [y]))
    refine mem_closure_of_tendsto (h0 ▸ (hy.tendsto 0).mono_left nhdsWithin_le_nhds :
      Filter.Tendsto y (𝓝[≠] 0) (𝓝 x)) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs h
    have h1 := direction_norm (y s)
    have h2 : direction (y s) 1 = 0 := by
      rw [show direction (y s) 0 = -1 from h] at h1
      nlinarith [sq_nonneg (direction (y s) 1), sq_nonneg (direction (y s) 2)]
    have hne : ‖imagPart (y s).1.val‖ ≠ 0 := norm_ne_zero_iff.2 (y s).2
    have h3 : (y s).1.val 2 = 0 := by
      simpa [imagPart_apply] using (div_eq_zero_iff.1 h2).resolve_right hne
    exact hs (by simpa [y, hx1] using h3)
  · exact subset_closure hx

/-- The length of the segment from `i` to a unit quaternion other than `-i`. -/
theorem segment_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a : Fin 3 → ℝ}
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) (h0 : a 0 ≠ -1) :
    0 < ((1 - t) + t * a 0) ^ 2 + (t * a 1) ^ 2 + (t * a 2) ^ 2 := by
  have h1 : -1 < a 0 := lt_of_le_of_ne (by nlinarith [sq_nonneg (a 1), sq_nonneg (a 2)]) h0.symm
  have h2 : ((1 - t) + t * a 0) ^ 2 + (t * a 1) ^ 2 + (t * a 2) ^ 2 =
      (1 - 2 * t) ^ 2 + 2 * (t * (1 - t)) * (1 + a 0) := by linear_combination t ^ 2 * ha
  rw [h2]
  rcases eq_or_ne t (1 / 2) with rfl | h
  · norm_num
    linarith
  · have h3 : 0 < (1 - 2 * t) ^ 2 := by
      refine sq_pos_of_ne_zero fun h4 => h ?_
      linarith
    have h4 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
    have h5 : 0 ≤ 2 * (t * (1 - t)) * (1 + a 0) := mul_nonneg (by linarith) (by linarith)
    linarith

/-- **Surfaces are too large.**  On the half-space without its axis left multiplication by `i` and by
`v / |v|` are isotopic off a closed nowhere dense set, the surface on which `v / |v|` is `-i`, and
give different `Spin^c` structures. -/
theorem exists_isotopic_spinC_ne : ∃ S S' : AlmostComplexPair (orientation punctured),
    (∃ (C : Set ↥punctured)
        (H : ℝ → ∀ x : ↥punctured, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x),
      IsClosed C ∧ Dense Cᶜ ∧ (S.punctures : Set ↥punctured) ∪ S'.punctures ⊆ C ∧
        IsAlmostComplexFamilyOn (orientation punctured) Cᶜ H ∧
          ∀ x ∉ C, H 0 x = S.J x ∧ H 1 x = S'.J x) ∧
      S.spinC ≠ S'.spinC := by
  let w : ℝ → ↥punctured → Fin 3 → ℝ := fun t x =>
    ![(1 - t) + t * direction x 0, t * direction x 1, t * direction x 2]
  let l : ℝ → ↥punctured → ℝ := fun t x => w t x 0 ^ 2 + w t x 1 ^ 2 + w t x 2 ^ 2
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ↥punctured, direction x 0 ≠ -1 → 0 < l t x :=
    fun t ht x hx => segment_pos ht (direction_norm x) hx
  have hw : Continuous fun q : ℝ × ↥punctured => w q.1 q.2 := by
    have hd : ∀ i, Continuous fun q : ℝ × ↥punctured => direction q.2 i := fun i =>
      (continuous_apply i).comp (continuous_direction.comp continuous_snd)
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [w] <;> fun_prop (disch := assumption)
  refine ⟨_, _, ⟨{x | direction x 0 = -1}, fun t => field fun x => (Real.sqrt (l t x))⁻¹ • w t x,
    isClosed_eq ((continuous_apply 0).comp continuous_direction) continuous_const,
    dense_compl_direction, by simp [quaternionPair], isAlmostComplexFamilyOn_field ?_ ?_,
    fun x hx => ⟨?_, ?_⟩⟩, spinC_quaternionPair_ne⟩
  · have hl' : Continuous fun q : ℝ × ↥punctured => l q.1 q.2 :=
      ((((continuous_apply 0).comp hw).pow 2).add (((continuous_apply 1).comp hw).pow 2)).add
        (((continuous_apply 2).comp hw).pow 2)
    exact ((hl'.sqrt.continuousOn).inv₀ fun q hq =>
      (Real.sqrt_pos.2 (hl _ hq.1 _ hq.2)).ne').smul hw.continuousOn
  · intro t ht x hx
    have h1 := hl t ht x hx
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt h1.le]
    rw [← mul_add, ← mul_add]
    exact inv_mul_cancel₀ h1.ne'
  · have h1 : w 0 x = turn 0 := by
      funext i
      fin_cases i <;> simp [w, turn]
    have h2 : l 0 x = 1 := by simp only [l, h1, turn_norm]
    simp only [h1, h2, Real.sqrt_one, inv_one, one_smul, field]
    rfl
  · have h1 : w 1 x = direction x := by
      funext i
      fin_cases i <;> simp [w]
    have h2 : l 1 x = 1 := by simp only [l, h1, direction_norm]
    simp only [h1, h2, Real.sqrt_one, inv_one, one_smul, field]
    rfl

/-- The boundary map of a pair is nullhomotopic: a property of its class. -/
def IsNullClass : SpinCStructure (orientation punctured) → Prop :=
  Quot.lift (fun T => (boundaryMap T).Nullhomotopic) fun _ _ hT => propext
    ⟨fun ⟨y, hy⟩ => ⟨y, (homotopic_boundaryMap hT).symm.trans hy⟩,
      fun ⟨y, hy⟩ => ⟨y, (homotopic_boundaryMap hT).trans hy⟩⟩

/-- The point of `ℝ³ ∖ 0` at a point of the sphere. -/
def spherePlace : C(S2, boundarySpace) :=
  ⟨fun n => ⟨n.1, ne_zero_of_mem_unit_sphere n⟩, Continuous.subtype_mk continuous_subtype_val _⟩

/-- The first component of `J` on a vector along the boundary. -/
theorem apply_embed_zero_ne_zero
    {A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)} {u : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ w, A (embed u) ≠ embed w) : A (embed u) 0 ≠ 0 := by
  intro h0
  refine h (imagPart (A (embed u))) ?_
  ext i
  fin_cases i
  · simpa [imagPart_apply, embed_apply] using h0
  all_goals simp [imagPart_apply, embed_apply]

/-- A vector is `a + (0, w)`. -/
theorem eq_smul_add_embed (x : EuclideanSpace ℝ (Fin 4)) :
    x = x 0 • unit4 + embed (imagPart x) := by
  ext i
  fin_cases i <;> simp [imagPart_apply, embed_apply]

/-- Transverse to the tangencies are the combinations `p v + r n` of a transverse vector `v` and
the imaginary part `n` of `J 1` with `p ≥ 0` and `-r` of the sign of the first component of `J v`,
unless both vanish. -/
theorem combination_ne_zero {A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hA : ∀ v, A (A v) = -v) {u : EuclideanSpace ℝ (Fin 3)} (hu : A (embed u) 0 ≠ 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • u + (s * -(A (embed u) 0)) • imagPart (A unit4) ≠ 0 := by
  intro h
  have h1 : A (embed (imagPart (A unit4))) 0 = -1 - A unit4 0 ^ 2 := by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) (hA unit4)
    have h3 : A (A unit4) = A unit4 0 • A unit4 + A (embed (imagPart (A unit4))) := by
      conv_lhs => rw [eq_smul_add_embed (A unit4)]
      rw [map_add, map_smul]
    simp only [h3] at h2
    simp at h2
    linarith
  have h4 := congrArg (fun v => A (embed v) 0) h
  simp [h1] at h4
  have h5 : A (embed u) 0 * ((1 - s) + s * (1 + A unit4 0 ^ 2)) = 0 := by linear_combination h4
  exact (ne_of_gt (by nlinarith [hs.1, hs.2, mul_nonneg hs.1 (sq_nonneg (A unit4 0))]))
    ((mul_eq_zero.1 h5).resolve_left hu)

/-- A positive normal has, as a map of the sphere, the homotopy class of the boundary map of the
pair or of its opposite. -/
theorem nullhomotopic_direction_normal {oY : Manifold.Orientation (𝓡 3) boundarySpace}
    {S : AlmostComplexPair (orientation punctured)} {v : boundarySpace → EuclideanSpace ℝ (Fin 3)}
    (hv : IsPositiveNormal oY puncturedIncl S.J v)
    (hc : Continuous fun n => v (spherePlace n)) (h0 : ∀ y, v y ≠ 0)
    (hS : (boundaryMap S).Nullhomotopic) :
    (⟨fun n => normalise ⟨v (spherePlace n), h0 _⟩,
      continuous_normalise.comp (hc.subtype_mk _)⟩ : C(S2, S2)).Nullhomotopic := by
  let A : S2 → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun n => S.J (equator n)
  have hA : ∀ n v, A n (A n v) = -v := fun n =>
    (S.isAlmostComplex.2 0 ⟨le_rfl, zero_le_one⟩ _ (equator_notMem_punctures S n)).1
  have hne : ∀ n, A n (embed (v (spherePlace n))) 0 ≠ 0 := fun n => by
    refine apply_embed_zero_ne_zero fun w hw => (hv (spherePlace n)).1 w ?_
    rw [mfderiv_puncturedIncl]
    exact hw
  have hAc : ∀ u : S2 → EuclideanSpace ℝ (Fin 4), Continuous u →
      Continuous fun n => A n (u n) := fun u hu => by
    have hp : Continuous fun n : S2 => ((0 : ℝ),
        (⟨equator n, u n⟩ : TangentBundle (𝓡∂ 4) ↥punctured)) :=
      continuous_const.prodMk (continuous_vector.comp (continuous_equator.prodMk hu))
    exact continuous_coord.comp (S.isAlmostComplex.1.comp_continuous hp fun n =>
      ⟨⟨le_rfl, zero_le_one⟩, equator_notMem_punctures S n⟩)
  have hn : Continuous fun n => imagPart (A n unit4) :=
    imagPart.continuous.comp (hAc _ continuous_const)
  have ha : Continuous fun n => A n (embed (v (spherePlace n))) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp (hAc _ (embed.continuous.comp hc))
  let G : C(S2, {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0}) :=
    ⟨fun n => ⟨(-(A n (embed (v (spherePlace n))) 0)) • imagPart (A n unit4),
      smul_ne_zero (neg_ne_zero.2 (hne n))
        (imagPart_apply_ne_zero (hA n))⟩, (ha.neg.smul hn).subtype_mk _⟩
  let N : C({x : EuclideanSpace ℝ (Fin 3) // x ≠ 0}, S2) := ⟨normalise, continuous_normalise⟩
  have hhom : (⟨fun n => normalise ⟨v (spherePlace n), h0 _⟩,
      continuous_normalise.comp (hc.subtype_mk _)⟩ : C(S2, S2)).Homotopic (N.comp G) := by
    refine ⟨⟨⟨fun q => normalise ⟨(1 - (q.1 : ℝ)) • v (spherePlace q.2) +
      ((q.1 : ℝ) * -(A q.2 (embed (v (spherePlace q.2))) 0)) • imagPart (A q.2 unit4),
      combination_ne_zero (hA q.2) (hne q.2) q.1.2⟩, continuous_normalise.comp
        ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (hc.comp continuous_snd)).add
          (((continuous_subtype_val.comp continuous_fst).mul (ha.neg.comp continuous_snd)).smul
            (hn.comp continuous_snd))).subtype_mk _)⟩, fun n => ?_, fun n => ?_⟩⟩
    · refine congrArg normalise (Subtype.ext ?_)
      simp
    · refine congrArg normalise (Subtype.ext ?_)
      simp [G]
  have hsign : (∀ n, 0 < -(A n (embed (v (spherePlace n))) 0)) ∨
      ∀ n, -(A n (embed (v (spherePlace n))) 0) < 0 := by
    have : PreconnectedSpace S2 := Subtype.preconnectedSpace (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
    have hpre : IsPreconnected (univ : Set S2) := isPreconnected_univ
    rcases forall_or_exists_not fun n => 0 < -(A n (embed (v (spherePlace n))) 0) with h | ⟨m, hm⟩
    · exact Or.inl h
    refine Or.inr fun n => lt_of_le_of_ne (not_lt.1 fun hn' => ?_) (neg_ne_zero.2 (hne n))
    obtain ⟨k, -, hk⟩ := hpre.intermediate_value (mem_univ m) (mem_univ n)
      ha.neg.continuousOn ⟨not_lt.1 hm, hn'.le⟩
    exact hne k (neg_eq_zero.1 hk)
  obtain ⟨c, hy⟩ := hS
  rcases hsign with h | h
  · refine ⟨c, hhom.trans ?_⟩
    refine (ContinuousMap.ext fun n => Subtype.ext ?_ : N.comp G = boundaryMap S) ▸ hy
    change ‖(-(A n _ 0)) • imagPart (A n unit4)‖⁻¹ • ((-(A n _ 0)) • imagPart (A n unit4)) = _
    rw [norm_smul, Real.norm_of_nonneg (h n).le, mul_inv, smul_smul, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ (h n).ne', one_mul]
    rfl
  · let neg : C(S2, S2) := ⟨fun x => -x, continuous_neg⟩
    refine ⟨neg c, hhom.trans ?_⟩
    refine (ContinuousMap.ext fun n => Subtype.ext ?_ : N.comp G = neg.comp (boundaryMap S)) ▸
      (ContinuousMap.Homotopic.refl neg).comp hy
    change ‖(-(A n _ 0)) • imagPart (A n unit4)‖⁻¹ • ((-(A n _ 0)) • imagPart (A n unit4)) =
      -(‖imagPart (A n unit4)‖⁻¹ • imagPart (A n unit4))
    rw [norm_smul, Real.norm_of_nonpos (h n).le, mul_inv, smul_smul, ← neg_smul]
    congr 1
    rw [inv_neg, mul_comm, ← mul_assoc, mul_neg, mul_inv_cancel₀ (h n).ne, neg_one_mul]

/-- **The restriction depends on the structure.**  Along the boundary `ℝ³ ∖ 0` of the half-space
without its axis some structure does not restrict to the class of `y ↦ y`. -/
theorem exists_not_restrictsTo_radial :
    ∃ s : SpinCStructure (orientation punctured), ∀ oY,
      ¬ RestrictsTo oY puncturedIncl s (Manifold.VectorFieldClass.mk (fun y => y.1)
        (isRelativeVectorField_boundarySpace continuous_subtype_val fun y => y.2)) := by
  let S₀ := quaternionPair (u := fun _ => turn 0) continuous_const fun _ => turn_norm 0
  have hS₀ : IsNullClass S₀.spinC := by
    refine ⟨⟨EuclideanSpace.single 0 1, by simp⟩, ?_⟩
    refine (ContinuousMap.ext fun n => Subtype.ext ?_ :
      boundaryMap S₀ = ContinuousMap.const _ _) ▸ ContinuousMap.Homotopic.refl _
    ext i
    rw [boundaryMap_quaternionPair]
    fin_cases i <;> simp [turn]
  refine ⟨S₀.spinC, fun oY => ?_⟩
  rintro ⟨-, S, hs, v, hv, hn, ht⟩
  rw [← hs] at hS₀
  have hc : Continuous fun n => (v (spherePlace n) : EuclideanSpace ℝ (Fin 3)) :=
    continuous_iff_continuousAt.2 fun n => by
      have h := ((FiberBundle.continuousAt_totalSpace (EuclideanSpace ℝ (Fin 3)) _).1
        ((hv.1.comp spherePlace.continuous).continuousAt (x := n))).2
      refine h.congr ?_
      filter_upwards [(spherePlace.continuous.continuousAt (x := n)).preimage_mem_nhds
        (chart_source_mem_nhds (EuclideanSpace ℝ (Fin 3)) (spherePlace n))] with q hq
      exact Manifold.tangentCoordChange_of_atlas_eq (I := 𝓡 3) atlas_boundarySpace hq _
  obtain ⟨c, hy⟩ := nullhomotopic_direction_normal hn hc hv.2.1 hS₀
  let x : boundarySpace := ⟨(2 : ℝ) • EuclideanSpace.single 0 1, by simp [boundarySpace]⟩
  obtain ⟨F, hF, hF0, hFe⟩ := Quotient.exact ht x
  have : PreconnectedSpace boundarySpace := Subtype.preconnectedSpace
    (isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      0).isConnected.isPreconnected
  have hmem : ∀ n, spherePlace n ∈ connectedComponent x \ {x} := fun n => by
    refine ⟨by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, fun h => ?_⟩
    have h' := congrArg (fun y : boundarySpace => ‖y.1‖) (Set.mem_singleton_iff.1 h)
    simp [spherePlace, x, norm_smul] at h'
  have hFc : Continuous fun q : unitInterval × S2 =>
      (F q.1 (spherePlace q.2) : EuclideanSpace ℝ (Fin 3)) :=
    continuous_iff_continuousAt.2 fun q => by
      have hq := hF.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
        (spherePlace.continuous.comp continuous_snd)) fun q : unitInterval × S2 =>
          ⟨q.1.2, hmem q.2⟩
      have h := ((FiberBundle.continuousAt_totalSpace (EuclideanSpace ℝ (Fin 3)) _).1
        (hq.continuousAt (x := q))).2
      refine h.congr ?_
      filter_upwards [((spherePlace.continuous.comp continuous_snd).continuousAt
        (x := q)).preimage_mem_nhds
        (chart_source_mem_nhds (EuclideanSpace ℝ (Fin 3)) (spherePlace q.2))] with p hp
      exact Manifold.tangentCoordChange_of_atlas_eq (I := 𝓡 3) atlas_boundarySpace hp _
  refine Brouwer.not_nullhomotopic_id_sphere (E := EuclideanSpace ℝ (Fin 3))
    ⟨c, ContinuousMap.Homotopic.trans (ContinuousMap.Homotopic.symm ?_) hy⟩
  refine ⟨⟨⟨fun q => normalise ⟨F q.1 (spherePlace q.2), (hF0 _ q.1.2 _ (hmem q.2)).1⟩,
    continuous_normalise.comp (hFc.subtype_mk _)⟩, fun n => ?_, fun n => ?_⟩⟩
  · exact congrArg normalise (Subtype.ext (hFe _ (hmem n)).1)
  · refine (congrArg normalise (Subtype.ext (hFe _ (hmem n)).2) : _ = normalise
      ⟨n.1, ne_zero_of_mem_unit_sphere n⟩).trans (Subtype.ext ?_)
    exact (congrArg (fun r : ℝ => r⁻¹ • n.1) (norm_eq_of_mem_sphere n)).trans (by simp)

/-- The space `ℝ³ ∖ 0` is a piece of the boundary of the half-space without its axis, so
`exists_not_restrictsTo_radial` is not empty of content. -/
theorem isBoundaryPiece_puncturedIncl : IsBoundaryPiece puncturedIncl :=
  ⟨contMDiff_puncturedIncl, isClosedEmbedding_puncturedIncl,
    fun y v w h => by
      rw [mfderiv_puncturedIncl] at h
      exact (imagPart_embed v).symm.trans ((congrArg imagPart h).trans (imagPart_embed w)),
    fun y => by
      rw [← ModelWithCorners.compl_interior]
      exact not_isInteriorPoint _ (by simp [puncturedIncl, embed_apply])⟩

/-- **Isotopic pairs give one structure.**  On the half-space without its axis left multiplication
by `i` and by `j` differ at every point and give one `Spin^c` structure. -/
theorem exists_spinC_eq_forall_ne :
    ∃ S S' : AlmostComplexPair (orientation punctured),
      (∀ x, S.J x ≠ S'.J x) ∧ S.spinC = S'.spinC := by
  refine ⟨quaternionPair (u := fun _ => turn 0) continuous_const fun _ => turn_norm 0,
    quaternionPair (u := fun _ => turn (Real.pi / 2)) continuous_const fun _ => turn_norm _,
    fun x h => ?_, Quot.sound ⟨∅, fun t => field fun _ => turn (t * (Real.pi / 2)),
      ⟨0, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, Topology.IsEmbedding.of_subsingleton _, (Set.range_eq_empty _).symm⟩,
      by simp [quaternionPair], ⟨?_, fun t _ x _ => ⟨mulUnit_sq (turn_norm _),
        orientation_field _ x⟩⟩, fun x _ => ⟨by simp [quaternionPair], by simp [quaternionPair]⟩⟩⟩
  · have h1 : mulUnit (turn 0) unit4 = mulUnit (turn (Real.pi / 2)) unit4 :=
      congrArg (fun F : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x =>
        (F unit4 : EuclideanSpace ℝ (Fin 4))) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h1
    simp [mulUnit_turn_zero, mulUnit_turn_half, mulI_apply, mulJ_apply] at h2
  · have hπ : Continuous fun p : ℝ × TangentBundle (𝓡∂ 4) ↥punctured => p.2.1 :=
      (FiberBundle.continuous_proj _ _).comp continuous_snd
    have hc := (continuous_coord (U := punctured)).comp (continuous_snd (X := ℝ))
    have ht : ∀ i, Continuous fun p : ℝ × TangentBundle (𝓡∂ 4) ↥punctured =>
        turn (p.1 * (Real.pi / 2)) i := fun i => by
      fin_cases i <;> simp [turn] <;> fun_prop
    refine (continuous_vector.comp (hπ.prodMk ?_)).continuousOn
    exact (((ht 0).smul (mulI.continuous.comp hc)).add
      ((ht 1).smul (mulJ.continuous.comp hc))).add ((ht 2).smul (mulK.continuous.comp hc))

/-- **A structure is a class, not a pair.**  Two complex structures give one `Spin^c` structure. -/
theorem exists_spinC_eq_ne :
    ∃ S S' : AlmostComplexPair (orientation punctured), S.J ≠ S'.J ∧ S.spinC = S'.spinC :=
  let ⟨S, S', h, e⟩ := exists_spinC_eq_forall_ne
  ⟨S, S', fun h' => h (equator ⟨EuclideanSpace.single 0 1, by simp⟩) (congrFun h' _), e⟩

end Distinct

section HopfPuncture

open FlatHalfSpace QuaternionModel
open scoped Quaternion

/-- A point of the whole half-space. -/
abbrev HalfSpace : Type := ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4))

/-- The Hopf map, on `ℝ⁴` without the origin. -/
def hopfDirection (a : Fin 4 → ℝ) : Fin 3 → ℝ :=
  (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2)⁻¹ • ![a 0 ^ 2 + a 1 ^ 2 - a 2 ^ 2 - a 3 ^ 2,
    2 * (a 1 * a 2 - a 0 * a 3), 2 * (a 0 * a 2 + a 1 * a 3)]

/-- The sum of the squares of a vector that is not zero is not zero. -/
theorem sum_sq_ne_zero {a : Fin 4 → ℝ} (ha : a ≠ 0) :
    a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 ≠ 0 := fun h => ha (funext fun i => by
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2),
    sq_nonneg (a 3)])

/-- The Hopf map has values of norm one. -/
theorem hopfDirection_norm {a : Fin 4 → ℝ} (ha : a ≠ 0) :
    hopfDirection a 0 ^ 2 + hopfDirection a 1 ^ 2 + hopfDirection a 2 ^ 2 = 1 := by
  have h := sum_sq_ne_zero ha
  simp [hopfDirection]
  field_simp
  ring

/-- The coordinates of a unit quaternion. -/
theorem normSq_coord (q : Metric.sphere (0 : ℍ[ℝ]) 1) :
    q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2 = 1 := by
  rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere]
  norm_num

/-- The conjugates of `i`. -/
theorem conj_imagUnit (q e : ℍ[ℝ]) (he : e = ⟨0, 1, 0, 0⟩) :
    star q * e * q = ⟨0, q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2,
      2 * (q.imI * q.imJ - q.re * q.imK), 2 * (q.re * q.imJ + q.imI * q.imK)⟩ := by
  have h0 : e.re = 0 := congrArg (fun w : ℍ[ℝ] => w.re) he
  have h1 : e.imI = 1 := congrArg (fun w : ℍ[ℝ] => w.imI) he
  have h2 : e.imJ = 0 := congrArg (fun w : ℍ[ℝ] => w.imJ) he
  have h3 : e.imK = 0 := congrArg (fun w : ℍ[ℝ] => w.imK) he
  ext <;> simp [h0, h1, h2, h3] <;> ring

/-- A quaternion with continuous imaginary parts is continuous. -/
theorem continuous_quaternion {Z : Type} [TopologicalSpace Z]
    {v : Z → EuclideanSpace ℝ (Fin 3)} (hv : Continuous v) :
    Continuous (Y := ℍ[ℝ]) fun z => ⟨0, v z 0, v z 1, v z 2⟩ := by
  have h : ∀ i, Continuous fun z => v z i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv
  exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi
      (f := fun z => ![(0 : ℝ), v z 0, v z 1, v z 2]) fun i => by
        fin_cases i <;> simp <;> first | exact continuous_const | exact h _))

/-- A family of vectors without zeros gives a family of almost complex structures. -/
theorem isAlmostComplexFamilyOn_hopf (g : ℝ → HalfSpace → Fin 4 → ℝ)
    (hg : Continuous fun q : ℝ × HalfSpace => g q.1 q.2) (U : Set HalfSpace)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, g t x ≠ 0) :
    IsAlmostComplexFamilyOn (FlatHalfSpace.orientation ⊤) U
      fun t => field fun x => hopfDirection (g t x) := by
  refine isAlmostComplexFamilyOn_field (continuousOn_pi.2 fun i => ?_)
    fun t ht x hx => hopfDirection_norm (h0 t ht x hx)
  have hk : ∀ k, Continuous fun q : ℝ × HalfSpace => g q.1 q.2 k := fun k =>
    (continuous_apply k).comp hg
  simp only [hopfDirection, Pi.smul_apply, smul_eq_mul]
  refine ContinuousOn.mul (ContinuousOn.inv₀ (Continuous.continuousOn
    (((((hk 0).pow 2).add ((hk 1).pow 2)).add ((hk 2).pow 2)).add ((hk 3).pow 2)))
    fun q hq => sum_sq_ne_zero (h0 _ hq.1 _ hq.2)) (Continuous.continuousOn ?_)
  fin_cases i <;> simp
  · exact ((((hk 0).pow 2).add ((hk 1).pow 2)).sub ((hk 2).pow 2)).sub ((hk 3).pow 2)
  · exact continuous_const.mul (((hk 1).mul (hk 2)).sub ((hk 0).mul (hk 3)))
  · exact continuous_const.mul (((hk 0).mul (hk 2)).add ((hk 1).mul (hk 3)))

/-- Coordinates on the half-space with one zero, at `(1, 1, 0, 0)`, whose negative first axis
is the arc `(u², u, 0, 0)`, `0 ≤ u ≤ 1`. -/
def arcCoord (x : HalfSpace) : Fin 4 → ℝ :=
  ![x.1.val 1 - 1, x.1.val 0 - x.1.val 1 * |x.1.val 1|, x.1.val 2, x.1.val 3]

/-- They are continuous. -/
theorem continuous_arcCoord : Continuous arcCoord := by
  have h : ∀ i, Continuous fun x : HalfSpace => x.1.val i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  exact continuous_pi fun i => by
    fin_cases i <;> simp [arcCoord] <;> fun_prop (disch := assumption)

/-- The zero of the coordinates. -/
def hopfCentre : HalfSpace := ⟨⟨!₂[1, 1, 0, 0], by simp⟩, trivial⟩

/-- It is the only zero. -/
theorem arcCoord_eq_zero_iff {x : HalfSpace} : arcCoord x = 0 ↔ x = hopfCentre := by
  refine ⟨fun h => ?_, fun h => funext fun i => by fin_cases i <;> simp [h, arcCoord, hopfCentre]⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [arcCoord] at h0 h1 h2 h3
  have e1 : x.1.val 1 = 1 := by linarith
  refine Subtype.ext (Subtype.ext ?_)
  ext i
  fin_cases i <;> simp [hopfCentre, h2, h3, e1]
  rw [e1] at h1
  simp at h1
  linarith

/-- The arc from the centre to the boundary is a one-manifold. -/
theorem exists_arc_hopfCentre :
    ∃ C : Set HalfSpace, IsEmbeddedOneManifold C ∧ hopfCentre ∈ C ∧
      ∀ x, x ∉ C → ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • arcCoord x + t • Pi.single 0 1 ≠ 0 := by
  obtain ⟨C, hC, -, -, hseg⟩ := exists_isEmbeddedOneManifold_parabola
  refine ⟨C, hC, hseg hopfCentre 1 ⟨zero_le_one, le_rfl⟩ (by simp [hopfCentre]),
    fun x hx t ht h => ?_⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [arcCoord] at h0 h1 h2 h3
  have ht1 : (1 : ℝ) - t ≠ 0 := fun e => by
    rw [e] at h0
    linarith
  replace h1 := h1.resolve_left ht1
  replace h2 := h2.resolve_left ht1
  replace h3 := h3.resolve_left ht1
  have hu1 : x.1.val 1 ≤ 1 := by
    have : 0 < 1 - t := lt_of_le_of_ne (by linarith [ht.2]) ht1.symm
    nlinarith [ht.1]
  have hu0 : 0 ≤ x.1.val 1 := by
    by_contra hneg
    rw [abs_of_neg (not_le.1 hneg)] at h1
    nlinarith [x.1.property]
  refine hx (hseg x (x.1.val 1) ⟨hu0, hu1⟩ ?_)
  ext i
  fin_cases i <;> simp [h2, h3]
  rw [abs_of_nonneg hu0] at h1
  linarith

open Classical in
/-- The field of the Hopf map of the coordinates, with a puncture at their zero. -/
def hopfPair : AlmostComplexPair (FlatHalfSpace.orientation ⊤) where
  punctures := {hopfCentre}
  isInterior := fun q hq => by
    rw [Finset.mem_singleton.1 hq]
    change extChartAt (𝓡∂ 4) hopfCentre hopfCentre ∈ interior (Set.range (𝓡∂ 4))
    rw [interior_range_modelWithCornersEuclideanHalfSpace, extChartAt,
      OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      atlas_eq _ _ (chart_mem_atlas (EuclideanHalfSpace 4) hopfCentre)]
    change (0 : ℝ) < hopfCentre.1.val 0
    simp [hopfCentre]
  J := fun x => if x = hopfCentre then 0 else field (fun y => hopfDirection (arcCoord y)) x
  eq_zero := fun q hq => if_pos (Finset.mem_singleton.1 hq)
  isAlmostComplex := by
    refine ⟨ContinuousOn.congr (isAlmostComplexFamilyOn_hopf (fun _ x => arcCoord x)
      (by exact continuous_arcCoord.comp continuous_snd) _ fun t _ x hx => ?_).1 ?_,
      fun t ht x hx =>
        ?_⟩
    · exact fun h => hx (by simp [arcCoord_eq_zero_iff.1 h])
    · intro q hq
      have hne : q.2.1 ≠ hopfCentre := fun h => hq.2 (by simp [h])
      simp [hne]
    · have hne : x ≠ hopfCentre := fun h => hx (by simp [h])
      simp only [if_neg hne]
      exact (isAlmostComplexFamilyOn_hopf (fun _ x => arcCoord x)
        (by exact continuous_arcCoord.comp continuous_snd) {hopfCentre}ᶜ
          fun t _ y hy h => hy (arcCoord_eq_zero_iff.1 h)).2 t ht x hne

/-- A small sphere around the centre, on which the coordinates are `r` times the point. -/
def smallSphere (r : Ioo (0 : ℝ) (1 / 4)) (q : Metric.sphere (0 : ℍ[ℝ]) 1) : HalfSpace :=
  ⟨⟨!₂[r * q.1.imI + (1 + r * q.1.re) ^ 2, 1 + r * q.1.re, r * q.1.imJ, r * q.1.imK], by
    have h := normSq_coord q
    have h1 : (-1 : ℝ) ≤ q.1.re := by
      nlinarith [sq_nonneg q.1.imI, sq_nonneg q.1.imJ, sq_nonneg q.1.imK]
    have h2 : (-1 : ℝ) ≤ q.1.imI := by
      nlinarith [sq_nonneg q.1.re, sq_nonneg q.1.imJ, sq_nonneg q.1.imK]
    have h3 := mul_le_mul_of_nonneg_left h1 r.2.1.le
    have h4 := mul_le_mul_of_nonneg_left h2 r.2.1.le
    have h5 := r.2.2
    simp
    nlinarith⟩, trivial⟩

/-- It depends continuously on the quaternion. -/
theorem continuous_smallSphere (r : Ioo (0 : ℝ) (1 / 4)) : Continuous (smallSphere r) := by
  have hq : ∀ (f : ℍ[ℝ] → ℝ), Continuous f → Continuous fun q : Metric.sphere (0 : ℍ[ℝ]) 1 =>
      f q.1 := fun f hf => hf.comp continuous_subtype_val
  have h0 := hq _ Quaternion.continuous_re
  have h1 := hq _ Quaternion.continuous_imI
  have h2 := hq _ Quaternion.continuous_imJ
  have h3 := hq _ Quaternion.continuous_imK
  exact Continuous.subtype_mk (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)) fun q =>
      (smallSphere r q).1.property) _

/-- The coordinates there. -/
theorem arcCoord_smallSphere (r : Ioo (0 : ℝ) (1 / 4)) (q : Metric.sphere (0 : ℍ[ℝ]) 1) :
    arcCoord (smallSphere r q) = (r : ℝ) • ![q.1.re, q.1.imI, q.1.imJ, q.1.imK] := by
  have h := normSq_coord q
  have h0 : (-1 : ℝ) ≤ q.1.re := by
    nlinarith [sq_nonneg q.1.imI, sq_nonneg q.1.imJ, sq_nonneg q.1.imK]
  have h1 : 0 ≤ 1 + (r : ℝ) * q.1.re := by
    nlinarith [mul_le_mul_of_nonneg_left h0 r.2.1.le, r.2.2]
  funext i
  fin_cases i <;> simp [arcCoord, smallSphere, abs_of_nonneg h1] <;> ring

/-- Multiplication by `i` on the half-space, without punctures. -/
def unitPair : AlmostComplexPair (FlatHalfSpace.orientation ⊤) where
  punctures := ∅
  isInterior := by simp
  J := field fun _ => turn 0
  eq_zero := by simp
  isAlmostComplex := ⟨(continuous_field continuous_const).continuousOn, fun _ _ x _ =>
    ⟨mulUnit_sq (turn_norm 0), orientation_field (fun _ => turn 0) x⟩⟩

/-- The field of the Hopf map and multiplication by `i` are homologous, by an arc to the
boundary. -/
theorem homologous_hopfPair : hopfPair.Homologous unitPair := by
  obtain ⟨C, hC, hpC, hCt⟩ := exists_arc_hopfCentre
  let g : ℝ → HalfSpace → Fin 4 → ℝ := fun t x => (1 - t) • arcCoord x + t • Pi.single 0 1
  have hg : Continuous fun q : ℝ × HalfSpace => g q.1 q.2 :=
    ((continuous_const.sub continuous_fst).smul (continuous_arcCoord.comp continuous_snd)).add
      (continuous_fst.smul continuous_const)
  have hi : hopfDirection (Pi.single 0 1) = turn 0 := by
    funext i
    fin_cases i <;> simp [hopfDirection, turn]
  refine ⟨C, fun t => field fun x => hopfDirection (g t x), hC,
    by simpa [hopfPair, unitPair] using hpC,
    isAlmostComplexFamilyOn_hopf g hg _ fun t ht x hx => hCt x hx t ht, fun x hx => ⟨?_, ?_⟩⟩
  · have hne : x ≠ hopfCentre := fun h => hx (h ▸ hpC)
    simp only [hopfPair, if_neg hne]
    simp [g, field]
    rfl
  · simp [g, unitPair, field, hi]
    rfl

/-- They are isotopic off no finite set of points: on a small sphere around the centre that misses
the set one is the Hopf map and the other is constant. -/
theorem not_isotopic_hopfPair (F : Finset HalfSpace) :
    ¬ ∃ H : ℝ → ∀ x : HalfSpace, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x,
      IsAlmostComplexFamilyOn (FlatHalfSpace.orientation ⊤) (F : Set HalfSpace)ᶜ H ∧
        ∀ x ∉ F, H 0 x = hopfPair.J x ∧ H 1 x = unitPair.J x := by
  rintro ⟨H, hH, he⟩
  obtain ⟨r, hr, hrF⟩ := (Set.Ioo_infinite (show (0 : ℝ) < 1 / 4 by norm_num)).exists_notMem_finite
    (F.finite_toSet.image fun x => Real.sqrt (∑ i, arcCoord x i ^ 2))
  lift r to Ioo (0 : ℝ) (1 / 4) using hr
  have hU : ∀ q, smallSphere r q ∉ F := fun q h => by
    refine hrF ⟨_, h, ?_⟩
    simp only [arcCoord_smallSphere, Fin.sum_univ_four]
    have h1 := normSq_coord q
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) r.2.1.le]
    simp
    linear_combination (r : ℝ) ^ 2 * h1
  have hne : ∀ q, smallSphere r q ≠ hopfCentre := fun q h0 => by
    have h1 := arcCoord_eq_zero_iff.2 h0
    rw [arcCoord_smallSphere] at h1
    have h2 := normSq_coord q
    have hr0 := r.2.1.ne'
    have a0 := congrFun h1 0
    have a1 := congrFun h1 1
    have a2 := congrFun h1 2
    have a3 := congrFun h1 3
    simp [hr0] at a0 a1 a2 a3
    simp [a0, a1, a2, a3] at h2
  let A : unitInterval × Metric.sphere (0 : ℍ[ℝ]) 1 →
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun z =>
    H (1 - (z.1 : ℝ)) (smallSphere r z.2)
  have ht : ∀ t : unitInterval, 1 - (t : ℝ) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨sub_nonneg.2 t.2.2, sub_le_self _ t.2.1⟩
  have hv : Continuous fun z => imagPart (A z unit4) := by
    have hp : Continuous fun z : unitInterval × Metric.sphere (0 : ℍ[ℝ]) 1 =>
        ((1 - (z.1 : ℝ)), (⟨smallSphere r z.2, unit4⟩ : TangentBundle (𝓡∂ 4) HalfSpace)) :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_vector.comp (((continuous_smallSphere r).comp continuous_snd).prodMk
          continuous_const))
    exact imagPart.continuous.comp (continuous_coord.comp
      (hH.1.comp_continuous hp fun z => ⟨ht z.1, hU z.2⟩))
  refine Brouwer.not_homotopic_hopf_const
    (fun z => ⟨0, imagPart (A z unit4) 0, imagPart (A z unit4) 1, imagPart (A z unit4) 2⟩)
    (continuous_quaternion hv) (fun z => rfl) (fun z h => ?_) (fun q => ?_) fun q => ?_
  · refine imagPart_apply_ne_zero (A := A z) (hH.2 _ (ht z.1) _ (hU z.2)).1 ?_
    have e0 := congrArg (fun w : ℍ[ℝ] => w.imI) h
    have e1 := congrArg (fun w : ℍ[ℝ] => w.imJ) h
    have e2 := congrArg (fun w : ℍ[ℝ] => w.imK) h
    ext i
    fin_cases i
    exacts [e0, e1, e2]
  · have e : A (0, q) = mulUnit (turn 0) := by
      simp only [A]
      rw [Icc.coe_zero, sub_zero, (he _ (hU q)).2]
      rfl
    simp [e, imagPart_apply, mulUnit_apply, turn]
    rfl
  · have e : A (1, q) = mulUnit (hopfDirection (arcCoord (smallSphere r q))) := by
      simp only [A]
      rw [Icc.coe_one, sub_self, (he _ (hU q)).1]
      simp only [hopfPair, if_neg (hne q)]
      rfl
    rw [e, arcCoord_smallSphere]
    have h2 := normSq_coord q
    have hr0 := r.2.1.ne'
    refine Eq.trans ?_ (conj_imagUnit q.1 _ rfl).symm
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [imagPart_apply, mulUnit_apply, hopfDirection] <;> field_simp
    · linear_combination
        -(q.1.re ^ 2 + q.1.imI ^ 2 - q.1.imJ ^ 2 - q.1.imK ^ 2) * h2
    · linear_combination -(q.1.imI * q.1.imJ - q.1.re * q.1.imK) * h2
    · linear_combination -(q.1.re * q.1.imJ + q.1.imI * q.1.imK) * h2

/-- **The one-manifold is needed, and so are punctures.**  On the half-space the field of the Hopf
map around an interior point and multiplication by `i` are homologous, by an arc to the boundary,
and are not isotopic off the point. -/
theorem exists_homologous_not_isotopic :
    ∃ S S' : AlmostComplexPair (FlatHalfSpace.orientation ⊤),
      S.punctures.Nonempty ∧ S.Homologous S' ∧
        ¬ ∃ H : ℝ → ∀ x : ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)),
            TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x,
          IsAlmostComplexFamilyOn (FlatHalfSpace.orientation ⊤)
              ((S.punctures : Set _) ∪ S'.punctures)ᶜ H ∧
            ∀ x ∉ ((S.punctures : Set _) ∪ S'.punctures), H 0 x = S.J x ∧ H 1 x = S'.J x := by
  classical
  refine ⟨hopfPair, unitPair, ⟨_, Finset.mem_singleton_self _⟩, homologous_hopfPair, ?_⟩
  rintro ⟨H, hH, he⟩
  refine not_isotopic_hopfPair (hopfPair.punctures ∪ unitPair.punctures)
    ⟨H, by rwa [Finset.coe_union], fun x hx => he x fun h => hx ?_⟩
  simpa using h

/-- **Finitely many points are not enough.**  On the half-space the field of the Hopf map around an
interior point and multiplication by `i` give one `Spin^c` structure, and there is no finite set of
points off which they are isotopic. -/
theorem exists_spinC_eq_not_isotopic :
    ∃ S S' : AlmostComplexPair (FlatHalfSpace.orientation ⊤), S.spinC = S'.spinC ∧
      ∀ F : Finset ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)),
        ¬ ∃ H : ℝ → ∀ x : ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4)),
            TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x,
          IsAlmostComplexFamilyOn (FlatHalfSpace.orientation ⊤) (F : Set _)ᶜ H ∧
            ∀ x ∉ F, H 0 x = S.J x ∧ H 1 x = S'.J x :=
  ⟨hopfPair, unitPair, Quot.sound homologous_hopfPair, not_isotopic_hopfPair⟩

end HopfPuncture

section SphereValue

open FlatHalfSpace QuaternionModel OpenCochains

/-- A class with the fibre condition restricts to the generator of the complex orientation, the
opposite of `e_2`, on a family of pairs over one point with determinant the identity. -/
theorem map_fibre_eq (S : AlmostComplexPair (orientation punctured)) {p : punctured}
    (hp : p ∉ S.punctures) (φ : TangentSpace (𝓡∂ 4) p ≃L[ℝ] (ℂ × ℂ))
    (hφ : ∀ v, φ (S.J p v) = Complex.I • φ v)
    (τ : relativeCohomology ℤ S.Pairs ℤ S.independentPairs 2)
    (h : relativeCohomology.map ℤ ℤ 2 (S.pairsAt p hp) (mapsTo_preimage _ _) τ =
      relativeCohomology.map ℤ ℤ 2 (AlmostComplexPair.determinant p φ)
        (S.mapsTo_determinant p hp φ hφ) (relativeCohomology.complexGenerator 1))
    (G : C(Fin 2 → ℝ, S.Pairs)) (hG : MapsTo G {0}ᶜ S.independentPairs)
    (F : C(Fin 2 → ℝ, TangentSpace (𝓡∂ 4) p × TangentSpace (𝓡∂ 4) p))
    (hF : ∀ u, S.pairsAt p hp (F u) = G u)
    (hd : ∀ u, complexCoords (oneCoord (AlmostComplexPair.determinant p φ (F u))) = u) :
    relativeCohomology.map ℤ ℤ 2 G hG τ = -relativeCohomology.euclideanGenerator ℤ 2 := by
  obtain rfl : G = (S.pairsAt p hp).comp F := ContinuousMap.ext fun u => (hF u).symm
  have hf : MapsTo F ({0}ᶜ : Set (Fin 2 → ℝ)) (S.pairsAt p hp ⁻¹' S.independentPairs) := hG
  have hdF : (complexCoords.comp (oneCoord.comp (AlmostComplexPair.determinant p φ))).comp F =
      ContinuousMap.id _ := ContinuousMap.ext hd
  have hφ' := mapsTo_complexCoords.comp (mapsTo_oneCoord.comp (S.mapsTo_determinant p hp φ hφ))
  refine (LinearMap.congr_fun (relativeCohomology.map_comp ℤ ℤ 2 (S.pairsAt p hp) F
    (mapsTo_preimage _ _) hf hG) τ).trans ?_
  rw [LinearMap.comp_apply, h, map_complexGenerator_one, ← LinearMap.comp_apply,
    ← relativeCohomology.map_comp ℤ ℤ 2 (complexCoords.comp (oneCoord.comp
      (AlmostComplexPair.determinant p φ))) F hφ' hf (hφ'.comp hf)]
  simp only [hdF]
  rw [relativeCohomology.map_id, LinearMap.id_apply]

/-- Every Chern class of the turning structure has the value two on the outward sphere. -/
theorem evalChain_sphereCycle_of_isChernClass
    {S : AlmostComplexPair (orientation punctured)} (hP : S.punctures = ∅)
    (hJ : ∀ x, S.J x = field direction x)
    {c : relativeCohomology ℤ punctured ℤ (∅ : Set punctured) 2} (hc : S.IsChernClass c) :
    relativeCohomology.evalChain ℤ ℤ sphereCycle (singularChainBoundary_sphereCycle_mem ∅) c =
      2 := by
  obtain ⟨τ, hτ, hc⟩ := hc
  have hx : ∀ x, x ∉ S.punctures := fun x => by simp [hP]
  let V : C(punctured × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4), S.Pairs) :=
    ⟨fun q => ⟨pairVectors q, hx q.1⟩, pairVectors.continuous.subtype_mk _⟩
  let one : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let Ψ : C(punctured × EuclideanSpace ℝ (Fin 4), S.Pairs) :=
    V.comp ⟨fun q => (q.1, one, q.2), by fun_prop⟩
  have hΨ : MapsTo Ψ transverse S.independentPairs := fun q hq => by
    change LinearIndependent ℝ ![one, S.J q.1 one, q.2, S.J q.1 q.2]
    rw [hJ]
    exact (((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.is_basis_iff_det).2
      (isUnit_iff_ne_zero.2 hq)).1
  have hfibre : ∀ (G : C(Fin 2 → ℝ, punctured × EuclideanSpace ℝ (Fin 4)))
      (hG : MapsTo G {0}ᶜ transverse) (p : punctured)
      (φ : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (ℂ × ℂ))
      (_ : ∀ v, φ (mulUnit (direction p) v) = Complex.I • φ v)
      (_ : ∀ u, (G u).1 = p ∧ ∀ i : Fin 2,
        ![((φ one).1 * (φ (G u).2).2 - (φ one).2 * (φ (G u).2).1).re,
          ((φ one).1 * (φ (G u).2).2 - (φ one).2 * (φ (G u).2).1).im] i = u i),
      relativeCohomology.map ℤ ℤ 2 G hG (relativeCohomology.map ℤ ℤ 2 Ψ hΨ τ) =
        -relativeCohomology.euclideanGenerator ℤ 2 := by
    intro G hG p φ hφ hGp
    have hφ' : ∀ v : TangentSpace (𝓡∂ 4) p, φ (S.J p v) = Complex.I • φ v := fun v => by
      rw [hJ]
      exact hφ v
    refine (LinearMap.congr_fun (relativeCohomology.map_comp ℤ ℤ 2 Ψ G hΨ hG
      (hΨ.comp hG)) τ).symm.trans ?_
    exact map_fibre_eq S (hx p) φ hφ' τ (hτ p (hx p) φ hφ') (Ψ.comp G) (hΨ.comp hG)
      (⟨fun u => (one, (G u).2), continuous_const.prodMk (continuous_snd.comp G.continuous)⟩ :
        C(Fin 2 → ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))
      (fun u => congrArg Ψ (Prod.ext (hGp u).1.symm rfl : ((p, (G u).2) : _) = G u))
      fun u => funext (hGp u).2
  have key := evalChain_sphereCycle_eq_two (relativeCohomology.map ℤ ℤ 2 Ψ hΨ τ)
    (hfibre _ mapsTo_upperFibre upperPole upperFrame upperFrame_field upperFibre_spec)
    (hfibre _ mapsTo_lowerFibre lowerPole lowerFrame lowerFrame_field lowerFibre_spec)
  let r : C(↥punctured, ↥(S.punctures : Set punctured)ᶜ) :=
    ⟨fun x => ⟨x, hx x⟩, continuous_id.subtype_mk _⟩
  let H : C(unitInterval × punctured, S.Pairs) :=
    V.comp ⟨fun q => (q.2, (q.1 : ℝ) • one, (q.1 : ℝ) • !₂[0, 0, 0, 1]), by fun_prop⟩
  have hval : MapsTo ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(S.punctures : Set punctured)ᶜ, punctured)).comp r) ∅ ∅ := mapsTo_empty _ _
  have hz : MapsTo (S.zeroPair.comp r) (∅ : Set punctured) S.independentPairs := mapsTo_empty _ _
  have hk : MapsTo (Ψ.comp constantK) (∅ : Set punctured) S.independentPairs := mapsTo_empty _ _
  have e : c = relativeCohomology.map ℤ ℤ 2 constantK (mapsTo_empty _ _)
      (relativeCohomology.map ℤ ℤ 2 Ψ hΨ τ) := by
    have h1 := congrArg (relativeCohomology.map ℤ ℤ 2 r (mapsTo_empty _ _)) hc
    rw [← LinearMap.comp_apply, ← relativeCohomology.map_comp ℤ ℤ 2 _ r (mapsTo_empty _ _)
      (mapsTo_empty _ _) hval, ← LinearMap.comp_apply (relativeCohomology.map ℤ ℤ 2 r _),
      ← relativeCohomology.map_comp ℤ ℤ 2 _ r (mapsTo_empty _ _) (mapsTo_empty _ _) hz] at h1
    rw [← LinearMap.comp_apply, ← relativeCohomology.map_comp ℤ ℤ 2 Ψ constantK hΨ
      (mapsTo_empty _ _) hk]
    refine ((LinearMap.congr_fun (relativeCohomology.map_id ℤ ℤ (∅ : Set punctured) 2
      (mapsTo_id _)) c).symm.trans h1).trans ?_
    refine LinearMap.congr_fun ?_ τ
    refine relativeCohomology.map_eq_of_homotopy ℤ ℤ 2 hz hk H (fun x => ?_) (fun x => ?_)
      fun _ _ h => h.elim
    · refine Subtype.ext ?_
      change pairVectors (x, ((0 : unitInterval) : ℝ) • one, _) = _
      rw [Icc.coe_zero, zero_smul, zero_smul]
      rfl
    · refine Subtype.ext ?_
      change pairVectors (x, ((1 : unitInterval) : ℝ) • one, _) = _
      rw [Icc.coe_one, one_smul, one_smul]
      rfl
  rw [e]
  exact key

/-- The inclusion of the half-space without its axis in `ℝ⁴`. -/
def spaceIncl (x : punctured) : EuclideanSpace ℝ (Fin 4) := x.1.val

/-- It is smooth. -/
theorem contMDiff_spaceIncl : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ spaceIncl := by
  refine contMDiff_iff.2 ⟨continuous_subtype_val.comp continuous_subtype_val, fun x y => ?_⟩
  refine contDiffOn_id.congr fun z hz => ?_
  simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  simpa [spaceIncl, extChartAt, atlas_eq punctured _ (chart_mem_atlas (EuclideanHalfSpace 4) x)]
    using (extChartAt (𝓡∂ 4) x).right_inv hz.1

/-- Its differential is injective. -/
theorem injective_mfderiv_spaceIncl (x : punctured) :
    Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) spaceIncl x) := by
  have h : mfderiv (𝓡∂ 4) (𝓡 4) spaceIncl x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
    refine HasMFDerivAt.mfderiv ⟨(contMDiff_spaceIncl x).continuousAt, ?_⟩
    have e : writtenInExtChartAt (𝓡∂ 4) (𝓡 4) x spaceIncl =ᶠ[𝓝[range (𝓡∂ 4)] extChartAt (𝓡∂ 4) x x]
        id := by
      filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 4) x] with z hz
      simpa [writtenInExtChartAt, spaceIncl, extChartAt,
        atlas_eq punctured _ (chart_mem_atlas (EuclideanHalfSpace 4) x), chartAt_self_eq] using
        (extChartAt (𝓡∂ 4) x).right_inv hz
    exact (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq e
      (e.self_of_nhdsWithin (mem_range_self _))
  rw [h]
  exact fun _ _ h => h

/-- The turning structure has a Chern class. -/
theorem exists_isChernClass_turning (S : AlmostComplexPair (orientation punctured))
    (hP : S.punctures = ∅) : ∃ c, S.IsChernClass c := by
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  have : SecondCountableTopology punctured :=
    TopologicalSpace.Subtype.secondCountableTopology _
  simp only [S.isChernClass_iff contMDiff_spaceIncl injective_mfderiv_spaceIncl]
  let r : C(↥punctured, ↥(S.punctures : Set punctured)ᶜ) :=
    ⟨fun x => ⟨x, by simp [hP]⟩, continuous_id.subtype_mk fun x => by simp [hP]⟩
  obtain ⟨c, hc⟩ := (relativeCohomology.forget_empty_bijective ℤ ℤ
    (rfl : (∅ : Set punctured) = ∅) 2).2
    (singularCohomologyB.map ℤ ℤ 2 r
      ((S.planeFamily spaceIncl contMDiff_spaceIncl injective_mfderiv_spaceIncl).chernClass ℤ))
  refine ⟨c, ?_⟩
  rw [hc, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  exact LinearMap.congr_fun (singularCohomologyB.map_id ℤ ℤ 2) _

/-- **The sign of the Chern class.**  On the half-space without its axis the structure turning
with the direction has first Chern class two on the sphere oriented outwards: that of the
tangent bundle of the sphere. -/
theorem exists_isChernClass_eq_two :
    ∃ S : AlmostComplexPair (orientation punctured), S.punctures = ∅ ∧
      (∀ x, S.J x = field direction x) ∧ (∃ c, S.IsChernClass c) ∧
      ∀ c, S.IsChernClass c →
        relativeCohomology.evalChain ℤ ℤ sphereCycle (singularChainBoundary_sphereCycle_mem ∅) c =
          2 :=
  ⟨quaternionPair continuous_direction direction_norm, rfl, fun _ => rfl,
    exists_isChernClass_turning _ rfl, fun _ =>
      evalChain_sphereCycle_of_isChernClass rfl fun _ => rfl⟩

end SphereValue

section Rational

variable {Z : Type} [TopologicalSpace Z] {A : Set Z} {n : ℕ}

/-- A relative integral cocycle, with its values read in `ℚ`, is a relative cocycle. -/
theorem intCast_comp_mem_relativeCocycles {φ : singularCochain Z ℤ n}
    (hφ : φ ∈ relativeCocycles ℤ Z ℤ A n) :
    (fun σ => (φ σ : ℚ)) ∈ relativeCocycles ℚ Z ℚ A n := by
  refine ⟨?_, ?_⟩
  · exact LinearMap.mem_ker.2 (funext fun σ =>
      (congrArg (Int.cast : ℤ → ℚ) (congrFun (LinearMap.mem_ker.1 hφ.1) σ)).trans Int.cast_zero)
  · refine (funext fun σ => ?_ : singularCoboundary ℚ Z ℚ n _ = 0)
    have h := congrArg (Int.cast : ℤ → ℚ)
      (congrFun (show singularCoboundary ℤ Z ℤ n φ = 0 from hφ.2) σ)
    simpa [singularCoboundary, zsmul_eq_mul] using h

/-- The relative rational cocycle of a relative integral cocycle. -/
def rationalCocycle (φ : relativeCocycles ℤ Z ℤ A n) : relativeCocycles ℚ Z ℚ A n :=
  ⟨fun σ => (φ.1 σ : ℚ), intCast_comp_mem_relativeCocycles φ.2⟩

/-- Cocycles which differ by an integral coboundary differ by a rational one. -/
theorem rationalCocycle_sub_mem {φ ψ : relativeCocycles ℤ Z ℤ A n}
    (h : φ.1 - ψ.1 ∈ relativeCoboundaries ℤ Z ℤ A n) :
    (rationalCocycle φ).1 - (rationalCocycle ψ).1 ∈ relativeCoboundaries ℚ Z ℚ A n := by
  cases n with
  | zero =>
    have h0 : φ.1 - ψ.1 = 0 := h
    refine (funext fun σ => ?_ : (rationalCocycle φ).1 - (rationalCocycle ψ).1 = 0)
    simp [rationalCocycle, sub_eq_zero.1 h0]
  | succ m =>
    obtain ⟨χ, hχ, e⟩ := h
    refine ⟨fun σ => (χ σ : ℚ), LinearMap.mem_ker.2 (funext fun σ =>
      (congrArg (Int.cast : ℤ → ℚ) (congrFun (LinearMap.mem_ker.1 hχ) σ)).trans Int.cast_zero),
      funext fun σ => ?_⟩
    have h1 := congrArg (Int.cast : ℤ → ℚ) (congrFun e σ)
    simpa [rationalCocycle, singularCoboundary, zsmul_eq_mul] using h1

/-- The natural map `H^n(Z, A; ℤ) → H^n(Z, A; ℚ)` of the change of coefficients. -/
def rationalClass (c : relativeCohomology ℤ Z ℤ A n) : relativeCohomology ℚ Z ℚ A n :=
  Quotient.map' rationalCocycle (fun φ ψ h => (Submodule.quotientRel_def _).2
    (rationalCocycle_sub_mem (φ := φ) (ψ := ψ)
      ((Submodule.quotientRel_def
        ((relativeCoboundaries ℤ Z ℤ A n).submoduleOf (relativeCocycles ℤ Z ℤ A n))).1 h :))) c

end Rational

section Squares

/-- A space without first or higher singular cohomology in one degree has none relative to the
empty set there. -/
theorem subsingleton_relative_empty {Y : Type} [TopologicalSpace Y] {n : ℕ}
    [Subsingleton (singularCohomologyB ℚ Y ℚ (n + 1))] {S : Set Y} (hS : S = ∅) :
    Subsingleton (relativeCohomology ℚ Y ℚ S (n + 1)) := by
  refine relativeCohomology.subsingleton_of_forall fun φ hφ => ?_
  have h0 : (Submodule.Quotient.mk ⟨φ, hφ.2⟩ : singularCohomologyB ℚ Y ℚ (n + 1)) = 0 :=
    @Subsingleton.elim (singularCohomologyB ℚ Y ℚ (n + 1)) ‹_› _ _
  obtain ⟨χ, hχ⟩ := mem_singularCoboundaries_succ.1 ((Submodule.Quotient.mk_eq_zero _).1 h0)
  subst hS
  exact mem_relativeCoboundaries_succ_iff.2
    ⟨χ, mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim, hχ⟩

/-- The ball has no rational cohomology of degree two. -/
theorem subsingleton_absolute : Subsingleton (relativeCohomology ℚ D4 ℚ (∅ : Set D4) 2) :=
  have : Subsingleton (singularCohomologyB ℚ D4 ℚ (1 + 1)) :=
    subsingleton_singularCohomology_of_contractibleSpace ℚ D4 ℚ (by norm_num)
  subsingleton_relative_empty rfl

/-- The boundary of the ball has no rational cohomology of degree one. -/
theorem subsingleton_boundary :
    Subsingleton (relativeCohomology ℚ ↥((𝓡∂ 4).boundary D4) ℚ
      (Subtype.val ⁻¹' (∅ : Set D4)) 1) := by
  have : Subsingleton (singularCohomologyB ℚ S3 ℚ (0 + 1)) :=
    subsingleton_singularCohomology_one_sphere ℚ ℚ (n := 3) (by norm_num)
  have hS := subsingleton_relative_empty (Y := S3) (n := 0) (S := ∅) rfl
  let e : S3 ≃ₜ ↥((𝓡∂ 4).boundary D4) :=
    (ClosedBall.isEmbedding_sphereInclusion 3).toHomeomorph.trans
      (Homeomorph.setCongr (ClosedBall.range_sphereInclusion 3))
  let f : C(S3, ↥((𝓡∂ 4).boundary D4)) := ⟨e, e.continuous⟩
  let g : C(↥((𝓡∂ 4).boundary D4), S3) := ⟨e.symm, e.symm.continuous⟩
  have hfg : f.comp g = ContinuousMap.id _ := ContinuousMap.ext fun y => e.apply_symm_apply y
  refine subsingleton_of_forall_eq 0 fun c => ?_
  have hid : MapsTo (f.comp g) (Subtype.val ⁻¹' (∅ : Set D4))
      (Subtype.val ⁻¹' (∅ : Set D4)) := fun _ h => h.elim
  have h1 := LinearMap.congr_fun (relativeCohomology.map_comp ℚ ℚ 1 f g
    (mapsTo_empty f _) (fun _ h => h.elim) hid) c
  rw [LinearMap.comp_apply, Subsingleton.elim
    (relativeCohomology.map ℚ ℚ 1 f (mapsTo_empty f _) c) 0, map_zero] at h1
  simp only [hfg] at h1
  rwa [relativeCohomology.map_id, LinearMap.id_apply] at h1

/-- The ball has no rational cohomology of degree two relative to its boundary. -/
theorem subsingleton_relative :
    Subsingleton (relativeCohomology ℚ D4 ℚ ((𝓡∂ 4).boundary D4) 2) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  have := subsingleton_absolute
  have := subsingleton_boundary
  obtain ⟨c', rfl⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero ℚ ℚ 1
    (mapsTo_empty _ _) c (Subsingleton.elim _ _)
  rw [Subsingleton.elim c' 0, map_zero]

/-- On the ball the only square of a class is zero. -/
theorem isCupSquare_ball_iff (c : relativeCohomology ℚ D4 ℚ (∅ : Set D4) 2) (q : ℚ) :
    IsCupSquare (ClosedBall.orientation 4) c q ↔ q = 0 := by
  have := subsingleton_absolute
  constructor
  · rintro ⟨z, φ, hz, -, rfl⟩
    have := subsingleton_relative
    have hφ := mem_relativeCoboundaries_of_subsingleton φ.2
    obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_left (LinearMap.mul ℚ ℚ) hφ φ.2
    have h' : singularCoboundaryTo ℚ (ClosedBall 4) ℚ (2 + 2) θ = _ := h
    rw [← h', linearCombination_singularCoboundaryTo]
    exact linearCombination_eq_zero_of_mem_relativeCochains hθ.1 hz.2.1
  · rintro rfl
    obtain ⟨z, hz⟩ := ClosedBall.exists_isFundamentalCycle 4
    exact ⟨z, 0, hz, Subsingleton.elim _ _, by simp⟩

/-- The standard structure of the ball has Chern square zero, and no structure has another. -/
theorem isChernSquare_ball :
    IsChernSquare (ClosedBall.orientation 4) (turnPair 0).spinC 0 ∧
      ∀ s q, IsChernSquare (ClosedBall.orientation 4) s q → q = 0 :=
  ⟨⟨turnPair 0, 0, 0, rfl, isChernClass_standard, ⟨0, 0, fun _ => by simp, rfl, rfl⟩,
      (isCupSquare_ball_iff 0 0).2 rfl⟩,
    fun _ q ⟨_, _, c, _, _, _, hq⟩ => (isCupSquare_ball_iff c q).1 hq⟩

/-- The four-ball, without second Betti number, is negative definite. -/
theorem isNegativeDefinite_ball : IsNegativeDefinite (ClosedBall.orientation 4) := by
  obtain ⟨z, hz⟩ := ClosedBall.exists_isFundamentalCycle 4
  have := subsingleton_relative
  exact ⟨⟨z, hz⟩, fun a h => absurd (Subsingleton.elim a 0) h⟩

/-- **The intersection form.**  In a negative definite manifold the intersection form on
`H₂(X; ℤ)` takes no positive value on the diagonal. -/
theorem intersectionForm_nonpos {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {o : Manifold.Orientation (𝓡∂ 4) X} (h : IsNegativeDefinite o) :
    ∀ Q, Manifold.IsHomologyIntersectionForm o (k := 2) Q → ∀ x, Q x x ≤ 0 := by
  rintro Q ⟨⟨μ, hμ, hdual⟩, hQ⟩ x
  obtain ⟨α, hα⟩ := hdual x
  rw [hQ μ α α x x hμ hα hα]
  let φ := rationalCocycle α
  have hv : cupValue φ.1 μ = ((Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℤ ℤ) 2 2 α.1 α.1) μ : ℤ) : ℚ) := by
    simp [φ, cupValue, rationalCocycle, cochainCup, Finsupp.linearCombination_apply, Finsupp.sum]
  by_cases h0 : (Submodule.Quotient.mk φ :
      relativeCohomology ℚ X ℚ ((𝓡∂ 4).boundary X) 2) = 0
  · have h1 := cupValue_eq_of_map_eq hμ.2.1 (φ := φ) (ψ := 0) (by rw [h0]; simp)
    rw [hv] at h1
    simp [cupValue] at h1
    exact h1.le
  · have h1 := h.2 _ h0 _ ⟨μ, φ, hμ, rfl, rfl⟩
    rw [show Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 φ.1) μ = _ from
      hv] at h1
    exact_mod_cast h1.le

end Squares

section DiscBundle

open Manifold3 QuadricForm

/-- **The sign of the form.**  The disc bundle of the tangent bundle of the sphere, inside the
quadric, is negative definite in the complex orientation, and not with the opposite one. -/
theorem isNegativeDefinite_of_discBundle
    {o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
    (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
      { carrier := SphereQuotient Quaternion.signSubgroup, orientation := o })
    (j : W.carrier → Quadric.Space) (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
    (hinj : Function.Injective j)
    (hr : Set.range j =
      {x : Quadric.Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64})
    (ho : ∀ w : W.carrier, W.orientation.PreservesAt Quadric.Space.orientation j w)
    (hint : ∀ w : W.carrier, (𝓡∂ 4).IsInteriorPoint w ↔
      (j w).val.2 0 ^ 2 + (j w).val.2 1 ^ 2 + (j w).val.2 2 ^ 2 < 1 / 64) :
    IsNegativeDefinite W.orientation ∧ ¬ IsNegativeDefinite (-W.orientation) := by
  obtain ⟨z, hz⟩ := BordismB.exists_isFundamentalCycle W
  obtain ⟨hex, hneg⟩ := forall_square_neg W j hj hinj hr ho hint hz
  refine ⟨⟨⟨z, hz⟩, fun a ha q hq => ?_⟩, ?_⟩
  · obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨z₁, hz₁, he⟩ := hq.eq_cupValue
    exact he φ rfl ▸ (forall_square_neg W j hj hinj hr ho hint hz₁).2 φ ha
  rintro ⟨⟨z', hz'⟩, hneg'⟩
  obtain ⟨φ, hφ⟩ := hex
  have hz'' : Manifold.IsFundamentalCycle W.orientation (-z') := by
    have := hz'.neg_orientation
    rwa [Manifold.Orientation.neg_neg] at this
  have h1 := (forall_square_neg W j hj hinj hr ho hint hz'').2 φ hφ
  rw [map_neg, neg_lt_zero] at h1
  exact lt_asymm h1 (hneg' _ hφ _ ⟨z', φ, hz', rfl, rfl⟩)

/-- **Definite and not definite.**  The disc bundle of the tangent bundle of the sphere, inside
the quadric, is negative definite in the complex orientation with a form that is not zero, and
is not negative definite with the opposite orientation. -/
theorem exists_isNegativeDefinite_discBundle :
    ∃ W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
        { carrier := SphereQuotient Quaternion.signSubgroup,
          orientation := -projectiveOrientation },
      IsNegativeDefinite W.orientation ∧
        (∃ φ : relativeCocycles ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2,
          (Submodule.Quotient.mk φ :
            relativeCohomology ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2) ≠ 0) ∧
        ¬ IsNegativeDefinite (-W.orientation) := by
  obtain ⟨W, j, -, hj, hinj, hr, ho, hint⟩ := Quadric.exists_bordism
  obtain ⟨z, hz⟩ := BordismB.exists_isFundamentalCycle W
  obtain ⟨hex, hneg⟩ := forall_square_neg W j hj hinj hr ho hint hz
  have h := isNegativeDefinite_of_discBundle W j hj hinj hr ho hint
  exact ⟨W, h.1, hex, h.2⟩

end DiscBundle

section Quadric

open Manifold3 QuadricQuaternion OpenCochains

/-- The pair of the turning structure on the thickened sphere, without punctures. -/
def quadricPair : AlmostComplexPair Quadric.Space.orientation where
  punctures := ∅
  isInterior := by simp
  J := field
  eq_zero := by simp
  isAlmostComplex :=
    ⟨continuous_field.continuousOn, fun _ _ x _ => ⟨field_sq x, orientation_field x⟩⟩

/-- Two vectors at a point as an element of the pairs of the turning structure. -/
def quadricVectors : C(Quadric.Space × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
    quadricPair.Pairs) :=
  ⟨fun p => ⟨⟨p.1, (p.2.1, p.2.2)⟩, Finset.notMem_empty _⟩, by
    refine Continuous.subtype_mk ?_ _
    rw [(FiberBundle.Prod.isInducing_diag _ _ _ _).continuous_iff]
    exact (continuous_vector.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk
      (continuous_vector.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩

/-- The first basis vector, the unit of the quaternions. -/
abbrev one4 : EuclideanSpace ℝ (Fin 4) := !₂[1, 0, 0, 0]

/-- The pair `(1, b)` is complex independent when `u × b` is not zero. -/
theorem mem_independentPairs (x : Quadric.Space) (b : EuclideanSpace ℝ (Fin 4))
    (h : det4 ![one4, mulUnit (direction x) one4, b, mulUnit (direction x) b] ≠ 0) :
    quadricVectors (x, one4, b) ∈ quadricPair.independentPairs :=
  (((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 h)).1

/-- A point of the zero section. -/
def zeroPoint (u : Fin 3 → ℝ) (h : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) : Quadric.Space :=
  Quadric.Space.mk (WithLp.toLp 2 u, 0)
    ⟨by simp, by simpa using h, by norm_num⟩

/-- The direction at a point of the zero section is the point. -/
theorem direction_zeroPoint (u : Fin 3 → ℝ) (h : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    direction (zeroPoint u h) = u := by
  funext i
  change u i / Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) = u i
  rw [h, Real.sqrt_one, div_one]

/-- The point over `i`. -/
def base : Quadric.Space := zeroPoint ![1, 0, 0] (by simp)

/-- The direction there. -/
theorem direction_base : direction base = ![1, 0, 0] := direction_zeroPoint _ _

/-- The pairs `(1, z₀ j + z₁ k)` over `i`. -/
def fibrePlane : C(Fin 2 → ℝ, TangentSpace (𝓡∂ 4) base × TangentSpace (𝓡∂ 4) base) :=
  ⟨fun z => ((one4 : EuclideanSpace ℝ (Fin 4)),
    (WithLp.toLp 2 ![0, 0, z 0, z 1] : EuclideanSpace ℝ (Fin 4))),
    (continuous_const.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)) : Continuous fun z : Fin 2 → ℝ =>
        (one4, (WithLp.toLp 2 ![0, 0, z 0, z 1] : EuclideanSpace ℝ (Fin 4))))⟩

/-- The circle in the punctured plane. -/
def circlePlane : C(Circle, ↥({0}ᶜ : Set (Fin 2 → ℝ))) :=
  ⟨fun z => ⟨![(z : ℂ).re, (z : ℂ).im], fun h => by
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      exact Circle.coe_ne_zero z (Complex.ext (by simpa using h0) (by simpa using h1))⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

/-- The circle has squares of coordinates with sum one. -/
theorem circle_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  linarith

/-- A class of the circle that conjugation fixes is zero. -/
theorem eq_zero_of_map_inv {c : relativeCohomology ℚ Circle ℚ (∅ : Set Circle) 1}
    (hc : relativeCohomology.map ℚ ℚ 1 (Circle.zpowMap (-1)) (mapsTo_empty _ _) c = c) :
    c = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff] at hc
  obtain ⟨χ, -, hχ⟩ := mem_relativeCoboundaries_succ_iff.1 hc
  let γ : singularCohomologyB ℚ Circle ℚ 1 := Submodule.Quotient.mk ⟨φ.1, φ.2.2⟩
  have hγ : singularCohomologyB.map ℚ ℚ 1 (Circle.zpowMap (-1)) γ = γ := by
    rw [singularCohomologyB.map_mk]
    exact (Submodule.Quotient.eq _).2 (mem_singularCoboundaries_succ.2 ⟨χ, hχ⟩)
  have h := singularCohomologyOneCircle_map_zpow ℚ ℚ (-1) γ
  rw [hγ, neg_one_zsmul] at h
  have h0 : γ = 0 :=
    (singularCohomologyOneCircle ℚ ℚ).map_eq_zero_iff.1 (self_eq_neg.1 h)
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ.1 ((Submodule.Quotient.mk_eq_zero _).1 h0)
  rw [relativeCohomology.mk_eq_zero_iff]
  exact mem_relativeCoboundaries_succ_iff.2
    ⟨η, mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim, hη⟩

/-- The punctured plane retracts onto the circle up to homotopy. -/
theorem exists_retraction :
    ∃ r : C(↥({0}ᶜ : Set (Fin 2 → ℝ)), Circle),
      (circlePlane.comp r).Homotopic (ContinuousMap.id _) := by
  have hz : ∀ p : ↥({0}ᶜ : Set (Fin 2 → ℝ)), (⟨p.1 0, p.1 1⟩ : ℂ) ≠ 0 := fun p h0 =>
    p.2 (funext fun i => by
      fin_cases i
      · exact congrArg Complex.re h0
      · exact congrArg Complex.im h0)
  have hc : Continuous fun p : ↥({0}ᶜ : Set (Fin 2 → ℝ)) => (⟨p.1 0, p.1 1⟩ : ℂ) :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (((continuous_apply (0 : Fin 2)).comp continuous_subtype_val).prodMk
        ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val))).congr fun _ => rfl
  let n : ↥({0}ᶜ : Set (Fin 2 → ℝ)) → ℝ := fun p => ‖(⟨p.1 0, p.1 1⟩ : ℂ)‖
  have hn : Continuous n := continuous_norm.comp hc
  have hn0 : ∀ p, 0 < n p := fun p => norm_pos_iff.2 (hz p)
  let r : C(↥({0}ᶜ : Set (Fin 2 → ℝ)), Circle) :=
    ⟨fun p => ⟨(⟨p.1 0, p.1 1⟩ : ℂ) / (n p : ℂ), mem_sphere_zero_iff_norm.2 <| by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hn0 p).le]
        exact div_self (hn0 p).ne'⟩,
      Continuous.subtype_mk (hc.div (Complex.continuous_ofReal.comp hn) fun p =>
        Complex.ofReal_ne_zero.2 (hn0 p).ne') _⟩
  have hval : ∀ p, (circlePlane (r p) : Fin 2 → ℝ) = (n p)⁻¹ • p.1 := fun p => by
    funext i
    fin_cases i
    · change ((⟨p.1 0, p.1 1⟩ : ℂ) / (n p : ℂ)).re = (n p)⁻¹ * p.1 0
      rw [Complex.div_ofReal_re]
      exact div_eq_inv_mul _ _
    · change ((⟨p.1 0, p.1 1⟩ : ℂ) / (n p : ℂ)).im = (n p)⁻¹ * p.1 1
      rw [Complex.div_ofReal_im]
      exact div_eq_inv_mul _ _
  refine ⟨r, ⟨⟨⟨fun q => ⟨((1 - (q.1 : ℝ)) * (n q.2)⁻¹ + q.1) • q.2.1, fun h0 => ?_⟩,
    ?_⟩, fun p => ?_, fun p => ?_⟩⟩⟩
  · rcases smul_eq_zero.1 h0 with h | h
    · have h1 : 0 < (n q.2)⁻¹ := inv_pos.2 (hn0 _)
      rcases eq_or_lt_of_le q.1.2.2 with he | hl
      · rw [he] at h
        norm_num at h
      · nlinarith [q.1.2.1, mul_pos (sub_pos.2 hl) h1]
    · exact q.2.2 h
  · refine Continuous.subtype_mk ((Continuous.add (Continuous.mul (by fun_prop)
      ((hn.comp continuous_snd).inv₀ fun q => (hn0 q.2).ne')) (by fun_prop)).smul
      (continuous_subtype_val.comp continuous_snd)) _
  · exact Subtype.ext (by simp [hval])
  · exact Subtype.ext (by simp)

/-- The loop over a path of directions, in the independent pairs of the turning structure. -/
theorem exists_homotopy :
    ∃ H₁ H₂ : C(unitInterval × Circle, ↥quadricPair.independentPairs),
      (∀ z, (H₁ (0, z)).1 = quadricPair.pairsAt base (Finset.notMem_empty _)
        (fibrePlane ![(z : ℂ).re, (z : ℂ).im])) ∧
      (∀ z, H₁ (1, z) = H₂ (0, z)) ∧
      ∀ z, (H₂ (1, z)).1 = quadricPair.pairsAt base (Finset.notMem_empty _)
        (fibrePlane ![(z : ℂ).re, -(z : ℂ).im]) := by
  let u₁ : unitInterval × Circle → Fin 3 → ℝ := fun q =>
    ![Real.cos (Real.pi * q.1), Real.sin (Real.pi * q.1) * (q.2 : ℂ).re,
      Real.sin (Real.pi * q.1) * (q.2 : ℂ).im]
  let b₁ : unitInterval × Circle → EuclideanSpace ℝ (Fin 4) := fun q =>
    WithLp.toLp 2 ![0, -Real.sin (Real.pi * q.1), Real.cos (Real.pi * q.1) * (q.2 : ℂ).re,
      Real.cos (Real.pi * q.1) * (q.2 : ℂ).im]
  let u₂ : unitInterval × Circle → Fin 3 → ℝ := fun q =>
    ![Real.cos (Real.pi * (1 + q.1)), Real.sin (Real.pi * (1 + q.1)), 0]
  let b₂ : unitInterval × Circle → EuclideanSpace ℝ (Fin 4) := fun q =>
    WithLp.toLp 2 ![0, -((q.2 : ℂ).re * Real.sin (Real.pi * (1 + q.1))),
      (q.2 : ℂ).re * Real.cos (Real.pi * (1 + q.1)), -(q.2 : ℂ).im]
  have hu₁ : ∀ q, u₁ q 0 ^ 2 + u₁ q 1 ^ 2 + u₁ q 2 ^ 2 = 1 := fun q => by
    have h := Real.sin_sq_add_cos_sq (Real.pi * q.1)
    simp only [u₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    linear_combination h + Real.sin (Real.pi * q.1) ^ 2 * circle_sq q.2
  have hu₂ : ∀ q, u₂ q 0 ^ 2 + u₂ q 1 ^ 2 + u₂ q 2 ^ 2 = 1 := fun q => by
    simp [u₂]
  have hd₁ : ∀ q, det4 ![one4, mulUnit (u₁ q) one4, b₁ q, mulUnit (u₁ q) (b₁ q)] ≠ 0 := by
    intro q
    have h : det4 ![one4, mulUnit (u₁ q) one4, b₁ q, mulUnit (u₁ q) (b₁ q)] = 1 := by
      rw [det4_frame]
      simp [u₁, b₁]
      have h := Real.sin_sq_add_cos_sq (Real.pi * q.1)
      linear_combination (Real.sin (Real.pi * q.1) ^ 2 + Real.cos (Real.pi * q.1) ^ 2) ^ 2 *
        circle_sq q.2 + (Real.sin (Real.pi * q.1) ^ 2 + Real.cos (Real.pi * q.1) ^ 2 + 1) * h
    rw [h]
    exact one_ne_zero
  have hd₂ : ∀ q, det4 ![one4, mulUnit (u₂ q) one4, b₂ q, mulUnit (u₂ q) (b₂ q)] ≠ 0 := by
    intro q
    have h : det4 ![one4, mulUnit (u₂ q) one4, b₂ q, mulUnit (u₂ q) (b₂ q)] = 1 := by
      rw [det4_frame]
      simp [u₂, b₂]
      have h := Real.sin_sq_add_cos_sq (Real.pi * (1 + q.1))
      linear_combination circle_sq q.2 + ((q.2 : ℂ).im ^ 2 + (q.2 : ℂ).re ^ 2 *
        (Real.sin (Real.pi * (1 + q.1)) ^ 2 + Real.cos (Real.pi * (1 + q.1)) ^ 2 + 1)) * h
    rw [h]
    exact one_ne_zero
  have hmk : ∀ (u : unitInterval × Circle → Fin 3 → ℝ)
      (hu : ∀ q, u q 0 ^ 2 + u q 1 ^ 2 + u q 2 ^ 2 = 1), Continuous u →
      Continuous fun q => zeroPoint (u q) (hu q) := fun u hu hc =>
    (((PiLp.continuous_toLp 2 _).comp hc).prodMk continuous_const).subtype_mk _
  have hc₁ : Continuous u₁ := continuous_pi fun i => by fin_cases i <;> simp [u₁] <;> fun_prop
  have hc₂ : Continuous u₂ := continuous_pi fun i => by fin_cases i <;> simp [u₂] <;> fun_prop
  have hb₁ : Continuous b₁ := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  have hb₂ : Continuous b₂ := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  refine ⟨⟨fun q => ⟨quadricVectors (zeroPoint (u₁ q) (hu₁ q), one4, b₁ q),
      mem_independentPairs _ _ (by rw [direction_zeroPoint]; exact hd₁ q)⟩,
      (quadricVectors.continuous.comp
        ((hmk u₁ hu₁ hc₁).prodMk (continuous_const.prodMk hb₁))).subtype_mk _⟩,
    ⟨fun q => ⟨quadricVectors (zeroPoint (u₂ q) (hu₂ q), one4, b₂ q),
      mem_independentPairs _ _ (by rw [direction_zeroPoint]; exact hd₂ q)⟩,
      (quadricVectors.continuous.comp
        ((hmk u₂ hu₂ hc₂).prodMk (continuous_const.prodMk hb₂))).subtype_mk _⟩,
    fun z => ?_, fun z => ?_, fun z => ?_⟩
  · have e : (zeroPoint (u₁ (0, z)) (hu₁ _), one4, b₁ (0, z)) =
        (base, one4, (WithLp.toLp 2 ![0, 0, (z : ℂ).re, (z : ℂ).im] :
          EuclideanSpace ℝ (Fin 4))) := by
      simp [u₁, b₁, base]
    exact congrArg quadricVectors e
  · refine Subtype.ext (congrArg quadricVectors ?_)
    simp [u₁, b₁, u₂, b₂]
  · have e : (zeroPoint (u₂ (1, z)) (hu₂ _), one4, b₂ (1, z)) =
        (base, one4, (WithLp.toLp 2 ![0, 0, (z : ℂ).re, -(z : ℂ).im] :
          EuclideanSpace ℝ (Fin 4))) := by
      simp [u₂, b₂, base, show Real.pi * (1 + (1 : ℝ)) = 2 * Real.pi by ring]
    exact congrArg quadricVectors e

/-- The complex coordinates over `i`. -/
def baseFrame : TangentSpace (𝓡∂ 4) base ≃L[ℝ] (ℂ × ℂ) := coords

/-- They are complex linear. -/
theorem baseFrame_J (v : TangentSpace (𝓡∂ 4) base) :
    baseFrame (quadricPair.J base v) = Complex.I • baseFrame v := by
  have h : mulUnit (![1, 0, 0] : Fin 3 → ℝ) = mulI := by
    simp [mulUnit, zero_smul ℝ mulJ, zero_smul ℝ mulK]
  change coords (mulUnit (direction base) v) = _
  rw [direction_base, h]
  exact coords_mulI v

/-- The class of `τ` on all pairs is its pull-back by the zero section, pulled back to the
pairs; so it is zero with the first Chern class. -/
theorem map_absolute_eq_zero
    (τ : relativeCohomology ℚ quadricPair.Pairs ℚ quadricPair.independentPairs 2)
    (hzero : relativeCohomology.map ℚ ℚ 2 quadricPair.zeroPair (mapsTo_empty _ _) τ = 0) :
    relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id quadricPair.Pairs)
      (mapsTo_empty _ quadricPair.independentPairs) τ = 0 := by
  let P : C(quadricPair.Pairs, ↥(quadricPair.punctures : Set Quadric.Space)ᶜ) :=
    ⟨fun p => ⟨p.1.proj, p.2⟩,
      ((FiberBundle.continuous_proj _ _).comp continuous_subtype_val).subtype_mk _⟩
  have hsplit : Continuous fun p : quadricPair.Pairs =>
      ((⟨p.1.proj, p.1.2.1⟩ : TangentBundle (𝓡∂ 4) Quadric.Space),
        (⟨p.1.proj, p.1.2.2⟩ : TangentBundle (𝓡∂ 4) Quadric.Space)) :=
    (FiberBundle.Prod.isInducing_diag _ _ _ _).continuous.comp continuous_subtype_val
  let Sh : C(unitInterval × quadricPair.Pairs, quadricPair.Pairs) :=
    ⟨fun q => quadricVectors (q.2.1.proj,
        (1 - (q.1 : ℝ)) • (q.2.1.2.1 : EuclideanSpace ℝ (Fin 4)),
        (1 - (q.1 : ℝ)) • (q.2.1.2.2 : EuclideanSpace ℝ (Fin 4))),
      quadricVectors.continuous.comp
        (((FiberBundle.continuous_proj _ _).comp
            (continuous_subtype_val.comp continuous_snd)).prodMk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              (continuous_coord.comp ((continuous_fst.comp hsplit).comp continuous_snd))).prodMk
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              (continuous_coord.comp ((continuous_snd.comp hsplit).comp continuous_snd)))))⟩
  have hid0 : MapsTo (ContinuousMap.id quadricPair.Pairs) ∅ (∅ : Set quadricPair.Pairs) :=
    mapsTo_empty _ _
  have hzP : MapsTo (quadricPair.zeroPair.comp P) ∅ (∅ : Set quadricPair.Pairs) :=
    mapsTo_empty _ _
  have hhom := relativeCohomology.map_eq_of_homotopy ℚ ℚ 2 hid0 hzP Sh
    (fun p => Subtype.ext (show (Bundle.TotalSpace.mk p.1.proj
      (((1 : ℝ) - 0) • (p.1.2.1 : EuclideanSpace ℝ (Fin 4)),
        ((1 : ℝ) - 0) • (p.1.2.2 : EuclideanSpace ℝ (Fin 4)))) = p.1 by
          simp only [sub_zero, one_smul]))
    (fun p => by
      change quadricVectors (p.1.proj, ((1 : ℝ) - 1) • (p.1.2.1 : EuclideanSpace ℝ (Fin 4)),
        ((1 : ℝ) - 1) • (p.1.2.2 : EuclideanSpace ℝ (Fin 4))) = _
      rw [sub_self, zero_smul, zero_smul]
      rfl)
    (fun _ _ h => h.elim)
  have h1 := LinearMap.congr_fun (relativeCohomology.map_comp ℚ ℚ 2
    (ContinuousMap.id quadricPair.Pairs) (ContinuousMap.id quadricPair.Pairs)
    (mapsTo_empty _ quadricPair.independentPairs) hid0
    (mapsTo_empty _ quadricPair.independentPairs)) τ
  rw [LinearMap.comp_apply, hhom, ← LinearMap.comp_apply, ← relativeCohomology.map_comp ℚ ℚ 2
    (ContinuousMap.id quadricPair.Pairs) (quadricPair.zeroPair.comp P)
    (mapsTo_empty _ quadricPair.independentPairs) hzP (mapsTo_empty _ _)] at h1
  refine h1.trans ?_
  refine (LinearMap.congr_fun (relativeCohomology.map_comp ℚ ℚ 2 quadricPair.zeroPair P
    (mapsTo_empty _ quadricPair.independentPairs) (mapsTo_empty _ _) (mapsTo_empty _ _)) τ).trans ?_
  rw [LinearMap.comp_apply, hzero, map_zero]

/-- The plane of pairs `(1, z₀ j + z₁ k)` over `i`. -/
def planePairs : C(Fin 2 → ℝ, quadricPair.Pairs) :=
  (quadricPair.pairsAt base (Finset.notMem_empty _)).comp fibrePlane

/-- Off the origin these pairs are independent. -/
theorem mapsTo_planePairs :
    MapsTo planePairs ({0}ᶜ : Set (Fin 2 → ℝ)) quadricPair.independentPairs := fun z hz => by
  refine mem_independentPairs base _ ?_
  rw [direction_base, det4_frame]
  simp
  intro h
  refine hz (funext fun i => ?_)
  fin_cases i
  · simpa using (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)] : z 0 = 0)
  · simpa using (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)] : z 1 = 0)

/-- The punctured plane of independent pairs. -/
def puncturedPairs : C(↥({0}ᶜ : Set (Fin 2 → ℝ)), ↥quadricPair.independentPairs) :=
  ⟨fun z => ⟨planePairs z, mapsTo_planePairs z.2⟩,
    (planePairs.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- In the coordinates over `i` the plane of pairs has as determinant the identity. -/
theorem determinant_fibrePlane :
    (complexCoords.comp (oneCoord.comp (AlmostComplexPair.determinant base baseFrame))).comp
      fibrePlane = ContinuousMap.id _ := by
  ext z i
  fin_cases i
  · change ((coords one4).1 * (coords !₂[0, 0, z 0, z 1]).2 -
      (coords one4).2 * (coords !₂[0, 0, z 0, z 1]).1).re = z 0
    simp [coords]
  · change ((coords one4).1 * (coords !₂[0, 0, z 0, z 1]).2 -
      (coords one4).2 * (coords !₂[0, 0, z 0, z 1]).1).im = z 1
    simp [coords]

/-- The change of coefficients commutes with pull-back. -/
theorem rationalClass_map {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {S : Set A}
    {T : Set B} {n : ℕ} (f : C(A, B)) (hf : MapsTo f S T)
    (c : relativeCohomology ℤ B ℤ T n) :
    rationalClass (relativeCohomology.map ℤ ℤ n f hf c) =
      relativeCohomology.map ℚ ℚ n f hf (rationalClass c) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- The change of coefficients keeps the values on relative cycles. -/
theorem evalChain_rationalClass {A : Type} [TopologicalSpace A] {S : Set A} {n : ℕ}
    (z : singularChain A n) (hz : singularChainBoundary A n z ∈ singularChainsIn A S (n - 1))
    (c : relativeCohomology ℤ A ℤ S n) :
    relativeCohomology.evalChain ℚ ℚ z hz (rationalClass c) =
      (relativeCohomology.evalChain ℤ ℤ z hz c : ℚ) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.evalChain_mk]
  change Finsupp.linearCombination ℤ (fun σ => (φ.1 σ : ℚ)) z = _
  simp [Finsupp.linearCombination_apply, Finsupp.sum]

/-- **The change of coefficients is no zero map:** the generator of `H²(ℝ², ℝ² ∖ 0; ℤ)` of the
complex orientation, the opposite of `e_2`, keeps its value one on a square. -/
theorem rationalClass_euclideanGenerator_ne_zero :
    rationalClass (-relativeCohomology.euclideanGenerator ℤ 2) ≠ 0 := by
  intro h
  have h1 := congrArg (Int.cast : ℤ → ℚ) ((map_neg (relativeCohomology.evalChain ℤ ℤ _ _) _).trans
    (neg_eq_iff_eq_neg.2 (relativeCohomology.evalChain_euclideanGenerator_two (R := ℤ))))
  rw [← evalChain_rationalClass,
    show rationalClass (-relativeCohomology.euclideanGenerator ℤ (1 + 1)) = 0 from h, map_zero,
    Int.cast_one] at h1
  exact zero_ne_one h1

/-- A class with the fibre condition over `i` restricts to the generator of the complex
orientation on that plane. -/
theorem map_planePairs
    (τ : relativeCohomology ℤ quadricPair.Pairs ℤ quadricPair.independentPairs 2)
    (h : relativeCohomology.map ℤ ℤ 2 (quadricPair.pairsAt base (Finset.notMem_empty _))
        (mapsTo_preimage _ _) τ =
      relativeCohomology.map ℤ ℤ 2 (AlmostComplexPair.determinant base baseFrame)
        (quadricPair.mapsTo_determinant base (Finset.notMem_empty _) baseFrame baseFrame_J)
        (relativeCohomology.complexGenerator 1)) :
    relativeCohomology.map ℤ ℤ 2 planePairs mapsTo_planePairs τ =
      -relativeCohomology.euclideanGenerator ℤ 2 := by
  have hf : MapsTo fibrePlane ({0}ᶜ : Set (Fin 2 → ℝ))
      (quadricPair.pairsAt base (Finset.notMem_empty _) ⁻¹' quadricPair.independentPairs) :=
    mapsTo_planePairs
  have hd := mapsTo_complexCoords.comp (mapsTo_oneCoord.comp (quadricPair.mapsTo_determinant base
    (Finset.notMem_empty _) baseFrame baseFrame_J))
  have h1 := LinearMap.congr_fun (relativeCohomology.map_comp ℤ ℤ 2
    (quadricPair.pairsAt base (Finset.notMem_empty _)) fibrePlane (mapsTo_preimage _ _) hf
    mapsTo_planePairs) τ
  refine h1.trans ?_
  rw [LinearMap.comp_apply, h, map_complexGenerator_one, ← LinearMap.comp_apply,
    ← relativeCohomology.map_comp ℤ ℤ 2 (complexCoords.comp (oneCoord.comp
      (AlmostComplexPair.determinant base baseFrame))) fibrePlane hd hf (hd.comp hf)]
  simp only [determinant_fibrePlane]
  rw [relativeCohomology.map_id, LinearMap.id_apply]

/-- The small loop and the reflected one have the same values on the classes of degree one of
the independent pairs: they are homotopic around the sphere. -/
theorem map_loop_eq
    (α : relativeCohomology ℚ ↥quadricPair.independentPairs ℚ
      (Subtype.val ⁻¹' (∅ : Set quadricPair.Pairs)) 1) :
    relativeCohomology.map ℚ ℚ 1 (puncturedPairs.comp circlePlane) (mapsTo_empty _ _) α =
      relativeCohomology.map ℚ ℚ 1 ((puncturedPairs.comp circlePlane).comp (Circle.zpowMap (-1)))
        (mapsTo_empty _ _) α := by
  obtain ⟨H₁, H₂, h₁, h₁₂, h₂⟩ := exists_homotopy
  let k : C(Circle, ↥quadricPair.independentPairs) := puncturedPairs.comp circlePlane
  let k' : C(Circle, ↥quadricPair.independentPairs) := k.comp (Circle.zpowMap (-1))
  let mid : C(Circle, ↥quadricPair.independentPairs) :=
    ⟨fun z => H₁ (1, z), H₁.continuous.comp (continuous_const.prodMk continuous_id)⟩
  set T : Set ↥quadricPair.independentPairs := Subtype.val ⁻¹' (∅ : Set quadricPair.Pairs)
  have hk : MapsTo k (∅ : Set Circle) T := mapsTo_empty _ _
  have hk' : MapsTo k' (∅ : Set Circle) T := mapsTo_empty _ _
  have hm : MapsTo mid (∅ : Set Circle) T := mapsTo_empty _ _
  rw [relativeCohomology.map_eq_of_homotopy ℚ ℚ 1 hk hm H₁ (fun z => Subtype.ext (h₁ z))
      (fun z => rfl) (fun _ _ h => h.elim),
    relativeCohomology.map_eq_of_homotopy ℚ ℚ 1 hm hk' H₂ (fun z => (h₁₂ z).symm)
      (fun z => Subtype.ext ((h₂ z).trans ?_)) (fun _ _ h => h.elim)]
  simp [k', k, puncturedPairs, planePairs, circlePlane, Circle.zpowMap]

/-- **A rational Chern class that is not zero.**  On the thickened sphere of the quadric, with left
multiplication by the quaternion of the base point as complex structure, the rational image of a
first Chern class is not zero: the complex plane bundle has degree two or minus two on the
sphere, so `c₁` is no torsion class. -/
theorem rationalClass_ne_zero_quadricPair :
    ∀ c, quadricPair.IsChernClass c → rationalClass c ≠ 0 := by
  rintro c ⟨τ', hτ, hc⟩ h0
  let τ := rationalClass τ'
  have hzero := congrArg rationalClass hc
  rw [rationalClass_map, rationalClass_map, h0, map_zero] at hzero
  let T : Set ↥quadricPair.independentPairs := Subtype.val ⁻¹' (∅ : Set quadricPair.Pairs)
  let T₀ : Set ↥({0}ᶜ : Set (Fin 2 → ℝ)) := Subtype.val ⁻¹' (∅ : Set (Fin 2 → ℝ))
  obtain ⟨α, hα⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero ℚ ℚ 1
    (mapsTo_empty _ _) τ (map_absolute_eq_zero τ hzero.symm)
  have hgen := congrArg rationalClass
    (map_planePairs τ' (hτ base (Finset.notMem_empty _) baseFrame baseFrame_J))
  rw [rationalClass_map] at hgen
  have hT : MapsTo puncturedPairs T₀ T := fun _ h => h.elim
  set β : relativeCohomology ℚ ↥({0}ᶜ : Set (Fin 2 → ℝ)) ℚ T₀ 1 :=
    relativeCohomology.map ℚ ℚ 1 puncturedPairs hT α with hβdef
  have hβ : relativeCohomology.connecting ℚ ℚ ({0}ᶜ : Set (Fin 2 → ℝ)) T₀ 1 β =
      rationalClass (-relativeCohomology.euclideanGenerator ℤ 2) := by
    rw [← hgen, show rationalClass τ' = τ from rfl, ← hα]
    exact (relativeCohomology.map_connecting ℚ ℚ planePairs mapsTo_planePairs puncturedPairs
      (fun _ => rfl) hT 1 α).symm
  have hβ0 : β ≠ 0 := by
    intro h
    rw [h, map_zero] at hβ
    exact rationalClass_euclideanGenerator_ne_zero hβ.symm
  have hcp : MapsTo circlePlane (∅ : Set Circle) T₀ := mapsTo_empty _ _
  have hz : relativeCohomology.map ℚ ℚ 1 (Circle.zpowMap (-1)) (mapsTo_empty _ _)
      (relativeCohomology.map ℚ ℚ 1 circlePlane hcp β) =
        relativeCohomology.map ℚ ℚ 1 circlePlane hcp β := by
    have hk : MapsTo (puncturedPairs.comp circlePlane) (∅ : Set Circle) T := mapsTo_empty _ _
    have h1 := LinearMap.congr_fun
      (relativeCohomology.map_comp ℚ ℚ 1 puncturedPairs circlePlane hT hcp hk) α
    have h2 := LinearMap.congr_fun (relativeCohomology.map_comp ℚ ℚ 1
      (puncturedPairs.comp circlePlane) (Circle.zpowMap (-1)) hk
      (mapsTo_empty (Circle.zpowMap (-1)) ∅) (mapsTo_empty _ _)) α
    rw [LinearMap.comp_apply] at h1 h2
    rw [hβdef, ← h1, ← h2]
    exact (map_loop_eq α).symm
  have hc0 := eq_zero_of_map_inv hz
  obtain ⟨r, ⟨F⟩⟩ := exists_retraction
  have hT₀ : ∀ p, p ∉ T₀ := fun p => Set.notMem_empty _
  have hr : MapsTo r T₀ (∅ : Set Circle) := fun p h => (hT₀ p h).elim
  have hcr : MapsTo (circlePlane.comp r) T₀ T₀ := fun p h => (hT₀ p h).elim
  have hi : MapsTo (ContinuousMap.id ↥({0}ᶜ : Set (Fin 2 → ℝ))) T₀ T₀ := fun p h => h
  have h3 := LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy ℚ ℚ 1 hcr hi
    F.toContinuousMap
    F.apply_zero F.apply_one (fun _ p h => (hT₀ p h).elim)) β
  rw [relativeCohomology.map_comp ℚ ℚ 1 circlePlane r hcp hr hcr, LinearMap.comp_apply, hc0,
    map_zero, relativeCohomology.map_id, LinearMap.id_apply] at h3
  exact hβ0 h3.symm


/-- The rational image is the image under the change of coefficients, and nothing else. -/
theorem isRationalImage_iff {Z : Type} [TopologicalSpace Z]
    (c : relativeCohomology ℤ Z ℤ (∅ : Set Z) 2) (c' : relativeCohomology ℚ Z ℚ (∅ : Set Z) 2) :
    IsRationalImage c c' ↔ c' = rationalClass c := by
  constructor
  · rintro ⟨φ, ψ, h, rfl, rfl⟩
    exact congrArg Submodule.Quotient.mk (Subtype.ext (funext h))
  · rintro rfl
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact ⟨φ, rationalCocycle φ, fun _ => rfl, rfl, rfl⟩

/-- **The rational Chern class.**  On the thickened sphere of the quadric a rational image of a
first Chern class of the pair is not zero. -/
theorem ne_zero_of_isRationalImage_quadricPair :
    ∀ c c', quadricPair.IsChernClass c → IsRationalImage c c' → c' ≠ 0 := by
  intro c c' hc h
  rw [(isRationalImage_iff c c').1 h]
  exact rationalClass_ne_zero_quadricPair c hc

end Quadric

section MoreSquares

open Manifold3 QuadricForm

/-- **Only the class counts.**  In every four-manifold the class zero has no square but zero,
whatever its relative lift. -/
theorem eq_zero_of_isCupSquare_zero :
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
      [IsManifold (𝓡∂ 4) ∞ X] (o : Manifold.Orientation (𝓡∂ 4) X) (q : ℚ),
      IsCupSquare o 0 q → q = 0 := by
  intro X _ _ _ o q h
  obtain ⟨z, hz, he⟩ := h.eq_cupValue
  simpa [cupValue] using (he 0 (map_zero _)).symm

/-- **A square that is not zero.**  On the disc bundle of the tangent bundle of the sphere some
class, not zero, has a negative square `q`; its multiple by `r` then has the square `r² q`, and
with the opposite orientation it has the square `-q`. -/
theorem exists_isCupSquare_neg :
    ∃ W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
        { carrier := SphereQuotient Quaternion.signSubgroup,
          orientation := -projectiveOrientation },
      ∃ (c : relativeCohomology ℚ W.carrier ℚ (∅ : Set W.carrier) 2) (q : ℚ), c ≠ 0 ∧ q < 0 ∧
        IsCupSquare W.orientation c q ∧ IsCupSquare (-W.orientation) c (-q) ∧
        ∀ r : ℚ, IsCupSquare W.orientation (r • c) (r ^ 2 * q) := by
  obtain ⟨W, j, -, hj, hinj, hr, ho, hint⟩ := Quadric.exists_bordism
  obtain ⟨z, hz⟩ := BordismB.exists_isFundamentalCycle W
  obtain ⟨⟨φ, hφ⟩, hneg⟩ := forall_square_neg W j hj hinj hr ho hint hz
  have hq := hneg φ hφ
  have h : IsCupSquare W.orientation (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id W.carrier)
      (mapsTo_empty _ _) (Submodule.Quotient.mk φ)) _ := ⟨z, φ, hz, rfl, rfl⟩
  refine ⟨W, _, _, fun hc => hq.ne ?_, hq, h, h.neg_orientation, fun r => h.smul r⟩
  exact eq_zero_of_isCupSquare_zero _ _ _ (hc ▸ h)

/-- **The rational image.**  Only zero is the rational image of the integral class zero. -/
theorem eq_zero_of_isRationalImage_zero :
    ∀ (X : Type) [TopologicalSpace X] (c' : relativeCohomology ℚ X ℚ (∅ : Set X) 2),
      IsRationalImage 0 c' → c' = 0 := by
  rintro X _ c' ⟨φ, ψ, h, h0, rfl⟩
  obtain ⟨χ, -, hχ⟩ := mem_relativeCoboundaries_succ_iff.1
    ((relativeCohomology.mk_eq_zero_iff _).1 h0)
  rw [relativeCohomology.mk_eq_zero_iff]
  refine mem_relativeCoboundaries_succ_iff.2 ⟨fun σ => (χ σ : ℚ),
    mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim,
    funext fun σ => ?_⟩
  rw [h, ← congrFun hχ σ, singularCoboundary_apply_eq_sum, singularCoboundary_apply_eq_sum]
  simp

/-- **Chern classes are not all zero.** -/
theorem exists_not_isChernClass_zero :
    ∃ S : AlmostComplexPair Quadric.Space.orientation, ¬ S.IsChernClass 0 :=
  ⟨quadricPair, fun h => rationalClass_ne_zero_quadricPair 0 h rfl⟩

end MoreSquares

section WellDefined

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- **One square.**  In a compact manifold the square of a class depends neither on the relative
lift nor on the fundamental cycle. -/
theorem eq_of_isCupSquare {c : relativeCohomology ℚ X ℚ (∅ : Set X) 2} {q q' : ℚ}
    (h : IsCupSquare oX c q) (h' : IsCupSquare oX c q') : q = q' := by
  obtain ⟨z, hz, hq⟩ := h.eq_cupValue
  obtain ⟨z', φ, hz', hc, rfl⟩ := h'
  rw [← hq φ hc]
  exact hz.linearCombination_eq_of_boundary hz'
    ⟨cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 φ.1,
      (cochainCup_mem_relativeCochains_inf _ φ.2.1 φ.2.1).1,
      cochainCup_mem_singularCocycles _ φ.2.2 φ.2.2⟩

/-- **One Chern class.**  A pair on a compact manifold has exactly one first Chern class, and
pairs of one `Spin^c` structure have the same. -/
theorem existsUnique_isChernClass_and_eq (S S' : AlmostComplexPair oX) :
    (∃! c, S.IsChernClass c) ∧
      (S.spinC = S'.spinC → ∀ c, S.IsChernClass c ↔ S'.IsChernClass c) :=
  ⟨S.existsUnique_isChernClass, fun h c => AlmostComplexPair.isChernClass_iff_of_spinC_eq h c⟩

/-- **One square of the Chern class.** -/
theorem eq_of_isChernSquare {s : SpinCStructure oX} {q q' : ℚ} (h : IsChernSquare oX s q)
    (h' : IsChernSquare oX s q') : q = q' := by
  obtain ⟨S, c, d, hS, hc, hd, hq⟩ := h
  obtain ⟨S', c', d', hS', hc', hd', hq'⟩ := h'
  rw [← AlmostComplexPair.isChernClass_iff_of_spinC_eq (hS.trans hS'.symm)] at hc'
  rw [(S.existsUnique_isChernClass).unique hc hc'] at hd
  rw [(existsUnique_isRationalImage c').unique hd hd'] at hq
  exact eq_of_isCupSquare hq hq'

/-- **One restriction.**  On a compact manifold a structure restricts to one class of a boundary
piece, whatever the pair, the normal field and the one-manifold. -/
theorem restriction_unique {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {j : Y → X} {s : SpinCStructure oX}
    {t t' : Manifold.VectorFieldClass (𝓡 3) Y} (h : RestrictsTo oY j s t)
    (h' : RestrictsTo oY j s t') : t = t' :=
  h.eq_of_restrictsTo h'

/-- **Every class has one square** when the boundary is a rational homology sphere. -/
theorem existsUnique_isCupSquare_of_isRationalHomologySphere {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {j : Y → X}
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (hj : oY.IsBoundary j oX)
    {z : singularChain X (2 + 2)} (hz : Manifold.IsFundamentalCycle oX z)
    (c : relativeCohomology ℚ X ℚ (∅ : Set X) 2) : ∃! q, IsCupSquare oX c q :=
  existsUnique_isCupSquare (isRelativeRestrictionBijective_boundary hY hj) hz c

/-- **The form on the image.**  `X` is negative definite exactly when the form on the image of
`H²(X, ∂X; ℚ)` in `H²(X; ℚ)` is and only the class zero of `H²(X, ∂X; ℚ)` has the image zero. -/
theorem isNegativeDefinite_iff_hasNegativeDefiniteForm :
    IsNegativeDefinite oX ↔ FurtherTheory.HasNegativeDefiniteForm oX ∧
      Function.Injective (FurtherTheory.relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2) :=
  FurtherTheory.isNegativeDefinite_iff

section RationalHomologySphere

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {j : Y → X}
  (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (hj : oY.IsBoundary j oX)

include hY hj

open FurtherTheory in
/-- **The form on cohomology.**  When the boundary is a rational homology sphere, `X` is negative
definite exactly when every class other than zero of `H²(X; ℚ)` has a negative square. -/
theorem isNegativeDefinite_iff_forall_isCupSquare :
    IsNegativeDefinite oX ↔ ∀ c ≠ 0, ∃ q < 0, IsCupSquare oX c q := by
  have h := (bijective_relativeToAbsolute_iff ℚ ℚ _ 2).2
    (isRelativeRestrictionBijective_boundary hY hj)
  exact (isNegativeDefinite_iff.trans (and_iff_left h.1)).trans
    (forall_congr' fun c => forall_prop_of_true (h.2 c))

open FurtherTheory in
/-- **The form on homology.**  When the boundary is a rational homology sphere, `X` is negative
definite exactly when its intersection form on `H₂(X; ℤ)` is negative on every class of infinite
order. -/
theorem isNegativeDefinite_iff_homology
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))}
    (hQ : Manifold.IsHomologyIntersectionForm oX Q) :
    IsNegativeDefinite oX ↔ ∀ x, ¬ IsOfFinAddOrder x → Q x x < 0 := by
  have h := (bijective_relativeToAbsolute_iff ℚ ℚ _ 2).2
    (isRelativeRestrictionBijective_boundary hY hj)
  rw [isNegativeDefinite_iff.trans (and_iff_left h.1), hasNegativeDefiniteForm_iff_homology hQ]
  refine forall_congr' fun x => imp_congr_left ⟨?_, exists_apply_ne_zero_of_surjective hQ h.2⟩
  rintro ⟨y, hy⟩ hx
  obtain ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hx
  refine (smul_ne_zero hn.ne' hy) ?_
  rw [← LinearMap.smul_apply, ← map_nsmul, h0, map_zero, LinearMap.zero_apply]

end RationalHomologySphere

end WellDefined

section DiscBundleSquare

open Manifold3 QuadricQuaternion QuaternionModel QuadricForm

/-- The coordinates of the quadric as a map to `ℝ⁴`. -/
def quadricCoord (x : Quadric.Space) : EuclideanSpace ℝ (Fin 4) := (Quadric.chartMap x).val

/-- It is smooth. -/
theorem contMDiff_quadricCoord : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ quadricCoord := by
  refine contMDiff_iff.2 ⟨continuous_subtype_val.comp Quadric.continuous_chartMap, fun x y => ?_⟩
  refine contDiffOn_id.congr fun z hz => ?_
  simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  simpa [quadricCoord, extChartAt, Quadric.atlas_eq _ (chart_mem_atlas (EuclideanHalfSpace 4) x)]
    using (extChartAt (𝓡∂ 4) x).right_inv hz.1

/-- Its differential is the identity. -/
theorem mfderiv_quadricCoord (x : Quadric.Space) :
    mfderiv (𝓡∂ 4) (𝓡 4) quadricCoord x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
  refine HasMFDerivAt.mfderiv ⟨(contMDiff_quadricCoord x).continuousAt, ?_⟩
  have e : writtenInExtChartAt (𝓡∂ 4) (𝓡 4) x quadricCoord
      =ᶠ[𝓝[range (𝓡∂ 4)] extChartAt (𝓡∂ 4) x x] id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 4) x] with z hz
    simpa [writtenInExtChartAt, quadricCoord, extChartAt,
      Quadric.atlas_eq _ (chart_mem_atlas (EuclideanHalfSpace 4) x), chartAt_self_eq] using
      (extChartAt (𝓡∂ 4) x).right_inv hz
  exact (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq e
    (e.self_of_nhdsWithin (mem_range_self _))

/-- It is injective. -/
theorem injective_mfderiv_quadricCoord (x : Quadric.Space) :
    Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) quadricCoord x) := by
  rw [mfderiv_quadricCoord]
  exact fun _ _ h => h

/-- The quadric is second countable. -/
theorem secondCountable_quadric : SecondCountableTopology Quadric.Space :=
  Quadric.Space.isEmbedding_val.secondCountableTopology

/-- A pair of the quadric without punctures has a Chern class. -/
theorem exists_isChernClass_quadric (S : AlmostComplexPair Quadric.Space.orientation)
    (hP : S.punctures = ∅) : ∃ c, S.IsChernClass c := by
  have := secondCountable_quadric
  simp only [S.isChernClass_iff contMDiff_quadricCoord injective_mfderiv_quadricCoord]
  let r : C(Quadric.Space, ↥(S.punctures : Set Quadric.Space)ᶜ) :=
    ⟨fun x => ⟨x, by simp [hP]⟩, continuous_id.subtype_mk fun x => by simp [hP]⟩
  obtain ⟨c, hc⟩ := (relativeCohomology.forget_empty_bijective ℤ ℤ
    (rfl : (∅ : Set Quadric.Space) = ∅) 2).2
    (singularCohomologyB.map ℤ ℤ 2 r
      ((S.planeFamily quadricCoord contMDiff_quadricCoord
        injective_mfderiv_quadricCoord).chernClass ℤ))
  refine ⟨c, ?_⟩
  rw [hc, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  exact LinearMap.congr_fun (singularCohomologyB.map_id ℤ ℤ 2) _

/-- Left multiplication by `i` on the quadric. -/
def constantPair : AlmostComplexPair Quadric.Space.orientation where
  punctures := ∅
  isInterior := by simp
  J := fun _ => mulUnit (turn 0)
  eq_zero := by simp
  isAlmostComplex := by
    refine ⟨(QuadricQuaternion.continuous_vector.comp (((FiberBundle.continuous_proj _ _).comp
      continuous_snd).prodMk ((mulUnit (turn 0)).continuous.comp
        (QuadricQuaternion.continuous_coord.comp continuous_snd)))).continuousOn,
      fun _ _ x _ => ⟨mulUnit_sq (turn_norm 0), fun b h1 h3 => ?_⟩⟩
    let B : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := b
    rw [Basis.orientation_reindex]
    change _ = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4)) _
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
    refine congrArg _ (?_ : B.orientation = _)
    have hne : det4 B ≠ 0 := isUnit_iff_ne_zero.1 <|
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.is_basis_iff_det).1
        ⟨B.linearIndependent, B.span_eq⟩
    exact ((Basis.orientation_eq_iff_det_pos _ _).2 (det4_pos _ B h1 h3 hne)).symm

/-- Its Chern class is zero. -/
theorem isChernClass_constantPair : constantPair.IsChernClass 0 := by
  have := secondCountable_quadric
  rw [constantPair.isChernClass_iff contMDiff_quadricCoord injective_mfderiv_quadricCoord,
    map_zero, map_zero]
  let T := constantPair.planeFamily quadricCoord contMDiff_quadricCoord
    injective_mfderiv_quadricCoord
  have hb : base ∈ (constantPair.punctures : Set Quadric.Space)ᶜ := by simp [constantPair]
  let i : C(PUnit.{1}, ↥(constantPair.punctures : Set Quadric.Space)ᶜ) :=
    ContinuousMap.const _ ⟨base, hb⟩
  let p : C(↥(constantPair.punctures : Set Quadric.Space)ᶜ, PUnit.{1}) :=
    ContinuousMap.const _ PUnit.unit
  have e : T = (T.comap i).comap p := by
    refine PlaneFamily.eq_of_plane (funext fun x => ?_)
    show range (complexifiedDiff quadricCoord (constantPair.J x.1)) =
      range (complexifiedDiff quadricCoord (constantPair.J base))
    congr 1
    funext v k
    simp [complexifiedDiff, differentialAt, mfderiv_quadricCoord, constantPair]
    rfl
  have hs : Subsingleton (singularCohomologyB ℤ PUnit.{1} ℤ 2) := by
    have := relativeCohomology.subsingleton_of_discreteTopology (R := ℤ) (A := ℤ)
      (X := PUnit.{1}) ∅ (two_ne_zero : (2 : ℕ) ≠ 0)
    exact (relativeCohomology.forget_empty_bijective ℤ ℤ rfl 2).2.subsingleton
  change 0 = T.chernClass ℤ
  rw [e, PlaneFamily.chernClass_comap, Subsingleton.elim ((T.comap i).chernClass ℤ) 0, map_zero]

/-- The disc bundle is a retract of the quadric up to homotopy. -/
theorem exists_retraction_discBundle {W : Type} [TopologicalSpace W] [CompactSpace W]
    (j : C(W, Quadric.Space)) (hj : Function.Injective j)
    (hr : range j = {x : Quadric.Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64}) :
    ∃ R : C(Quadric.Space, W), Nonempty ((j.comp R).Homotopy (ContinuousMap.id Quadric.Space)) := by
  let e : W ≃ₜ range j := (j.continuous.isClosedEmbedding hj).isEmbedding.toHomeomorph
  have hmem : ∀ (t : unitInterval) (x : Quadric.Space),
      Quadric.retractPair t x.val ∈ Quadric.region := fun t x =>
    Quadric.retractPair_mem_region t.2.1 t.2.2 x.val_mem
  let H : C(unitInterval × Quadric.Space, Quadric.Space) :=
    ⟨fun q => Quadric.Space.mk (Quadric.retractPair q.1 q.2.val) (hmem q.1 q.2),
      Quadric.Space.isEmbedding_val.continuous_iff.2 (Quadric.continuous_retractPair.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (Quadric.Space.continuous_val.comp continuous_snd)))⟩
  have h0 : ∀ x, H (0, x) ∈ range j := fun x => by
    rw [hr]
    simp [H, Quadric.retractPair]
  refine ⟨⟨fun x => e.symm ⟨H (0, x), h0 x⟩, e.symm.continuous.comp
    ((H.continuous.comp (by fun_prop)).subtype_mk _)⟩, ⟨⟨H, fun x => ?_, fun x => ?_⟩⟩⟩
  · exact (congrArg Subtype.val (e.apply_symm_apply ⟨H (0, x), h0 x⟩)).symm
  · exact Quadric.Space.val_injective (Quadric.retractPair_one x.val)

/-- In degree two the rational cohomology of the disc bundle is at most a line. -/
theorem exists_smul_eq_of_range_eq {W : Type} [TopologicalSpace W] [CompactSpace W]
    (j : C(W, Quadric.Space)) (hj : Function.Injective j)
    (hr : range j = {x : Quadric.Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64})
    {b : relativeCohomology ℚ W ℚ (∅ : Set W) 2} (hb : b ≠ 0)
    (d : relativeCohomology ℚ W ℚ (∅ : Set W) 2) : ∃ r : ℚ, r • b = d := by
  obtain ⟨p, s, -, ⟨H⟩⟩ := Quadric.exists_homotopy_of_range_eq j hj hr
  let f := (relativeCohomology.forget ℚ S2 ℚ ∅ 2).comp
    (relativeCohomology.map ℚ ℚ 2 s (mapsTo_empty _ (∅ : Set W)))
  have hf : Function.Injective f := by
    refine (relativeCohomology.forget_injective_of_eq_empty ℚ ℚ rfl 2).comp fun x y h => ?_
    have hm : MapsTo (s.comp p) (∅ : Set W) ∅ := mapsTo_empty _ _
    have key : ∀ x, relativeCohomology.map ℚ ℚ 2 p (mapsTo_empty _ (∅ : Set S2))
        (relativeCohomology.map ℚ ℚ 2 s (mapsTo_empty _ (∅ : Set W)) x) = x := fun x => by
      rw [← LinearMap.comp_apply, ← relativeCohomology.map_comp ℚ ℚ 2 s p (mapsTo_empty _ _)
        (mapsTo_empty _ _) hm, relativeCohomology.map_eq_of_homotopy ℚ ℚ 2 hm (mapsTo_id _)
        H.toContinuousMap H.apply_zero H.apply_one fun _ _ h => h.elim]
      exact LinearMap.congr_fun (relativeCohomology.map_id ℚ ℚ (∅ : Set W) 2 _) x
    rw [← key x, ← key y, h]
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have h1 := subsingleton_singularHomology_sphere (M := ModuleCat.of ℚ (ULift.{0} ℚ))
    (k := 1) (d := 2) one_ne_zero (by omega)
  obtain ⟨e⟩ := nonempty_singularHomology_sphere_linearEquiv
    (ModuleCat.of ℚ (ULift.{0} ℚ)) (d := 2) two_ne_zero
  have hfin : finrank ℚ (singularCohomologyB ℚ S2 ℚ 2) = 1 := by
    rw [(LinearEquiv.ofBijective _
      (singularCohomologyB.kronecker_two_bijective ℚ _ ℚ h1)).finrank_eq,
      ((e.trans ULift.moduleEquiv).congrLeft ℚ ℚ).finrank_eq,
      (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ).finrank_eq, finrank_self]
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' (f b)
    (fun h => hb (hf (h.trans (map_zero f).symm)))).1 hfin (f d)
  exact ⟨r, hf ((map_smul f r b).trans hr)⟩

/-- The value of a forgotten relative class on a cycle is the value of its cocycle. -/
theorem evalChain_map_id {Y : Type} [TopologicalSpace Y] {T : Set Y} {g : singularChain Y 2}
    (hg : singularChainBoundary Y 2 g ∈ singularChainsIn Y (∅ : Set Y) (2 - 1))
    (φ : relativeCocycles ℚ Y ℚ T 2) :
    relativeCohomology.evalChain ℚ ℚ g hg (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id Y)
      (mapsTo_empty _ _) (Submodule.Quotient.mk φ)) = Finsupp.linearCombination ℤ φ.1 g := by
  rw [relativeCohomology.map_mk, relativeCohomology.evalChain_mk]
  refine congrArg (fun θ => Finsupp.linearCombination ℤ θ g) (funext fun σ => ?_)
  rfl

/-- The map `j` identifies the oriented manifold `W` with the disc bundle of the tangent bundle of
the sphere in the quadric, and `s` is its zero section. -/
def IsDiscBundle {o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
    (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
      { carrier := SphereQuotient Quaternion.signSubgroup, orientation := o })
    (j : W.carrier → Quadric.Space) (s : C(S2, W.carrier)) : Prop :=
  ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j ∧ Function.Injective j ∧
    range j = {x : Quadric.Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64} ∧
    (∀ w, W.orientation.PreservesAt Quadric.Space.orientation j w) ∧
    (∀ w, (𝓡∂ 4).IsInteriorPoint w ↔
      (j w).val.2 0 ^ 2 + (j w).val.2 1 ^ 2 + (j w).val.2 2 ^ 2 < 1 / 64) ∧
    ∀ x, (j (s x)).val = (x.1, 0)

/-- The value of the class `c` of degree two on the sphere `s`. -/
def sphereValue {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y] (s : C(S2, Y))
    (c : relativeCohomology R Y R (∅ : Set Y) 2) : R :=
  relativeCohomology.evalChain R R (sphereImage s) (singularChainBoundary_sphereImage_mem s ∅) c

/-- **The exact square.**  On the disc bundle of the tangent bundle of the sphere the square of a
class with the value `t` on the zero section is `-t² / 2`, and nothing else. -/
theorem isCupSquare_iff_of_discBundle :
    ∀ {o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
      (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
        { carrier := SphereQuotient Quaternion.signSubgroup, orientation := o })
      (j : W.carrier → Quadric.Space) (s : C(S2, W.carrier)), IsDiscBundle W j s →
        ∀ c q, IsCupSquare W.orientation c q ↔ q = -sphereValue s c ^ 2 / 2 := by
  rintro o W j s ⟨hj, hinj, hr, ho, hint, hs⟩ c q
  obtain ⟨z, hz⟩ := BordismB.exists_isFundamentalCycle W
  obtain ⟨φ, hφ⟩ := exists_cocycle_eq_one W j hj hinj hr ho hint hz hs
  let b := relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id W.carrier) (mapsTo_empty _ _)
    (Submodule.Quotient.mk φ)
  have hb : IsCupSquare W.orientation b (-1 / 2) := ⟨z, φ, hz, rfl, by
    rw [linearCombination_cup_eq_zeroSection W j hj hinj hr ho hint hz hs φ, hφ]
    norm_num⟩
  have hv := (evalChain_map_id (singularChainBoundary_sphereImage_mem s ∅) φ).trans hφ
  have hb0 : b ≠ 0 := fun h => by
    have h1 := eq_zero_of_isCupSquare_zero _ _ _ (h ▸ hb)
    norm_num at h1
  obtain ⟨r, rfl⟩ := exists_smul_eq_of_range_eq ⟨j, hj.continuous⟩ hinj hr hb0 c
  have he : -sphereValue s (r • b) ^ 2 / 2 = r ^ 2 * (-1 / 2) := by
    rw [sphereValue, map_smul, hv, smul_eq_mul]
    ring
  rw [he]
  exact ⟨fun h => eq_of_isCupSquare h (hb.smul r), fun h => h ▸ hb.smul r⟩

/-- **A square of exact value.**  A class with the value one on the zero section of the disc
bundle has the square `-1/2`. -/
theorem exists_isCupSquare_neg_half :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
        { carrier := SphereQuotient Quaternion.signSubgroup,
          orientation := -projectiveOrientation }) (j : W.carrier → Quadric.Space)
      (s : C(S2, W.carrier)) (c : relativeCohomology ℚ W.carrier ℚ (∅ : Set W.carrier) 2),
      IsDiscBundle W j s ∧ sphereValue s c = 1 ∧ IsCupSquare W.orientation c (-1 / 2) := by
  obtain ⟨W, j, -, hj, hinj, hr, ho, hint⟩ := Quadric.exists_bordism
  obtain ⟨z, hz⟩ := BordismB.exists_isFundamentalCycle W
  obtain ⟨-, s, hs, -⟩ :=
    Quadric.exists_homotopy_of_range_eq ⟨j, hj.continuous⟩ hinj hr
  obtain ⟨φ, hφ⟩ := exists_cocycle_eq_one W j hj hinj hr ho hint hz hs
  have hv := (evalChain_map_id (singularChainBoundary_sphereImage_mem s ∅) φ).trans hφ
  have h : IsDiscBundle W j s := ⟨hj, hinj, hr, ho, hint, hs⟩
  refine ⟨W, j, s, _, h, hv, (isCupSquare_iff_of_discBundle W j s h _ _).2 ?_⟩
  rw [sphereValue, hv]
  norm_num

/-- On the disc bundle the square of the Chern class is fixed by its value on the zero section. -/
theorem isChernSquare_iff_of_discBundle
    {o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
    (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
      { carrier := SphereQuotient Quaternion.signSubgroup, orientation := o })
    (j : W.carrier → Quadric.Space) (s : C(S2, W.carrier)) (hW : IsDiscBundle W j s)
    (S : AlmostComplexPair W.orientation) (c : relativeCohomology ℤ W.carrier ℤ (∅ : Set _) 2)
    (hc : S.IsChernClass c) (q : ℚ) :
    IsChernSquare W.orientation S.spinC q ↔ q = -((sphereValue s c : ℤ) : ℚ) ^ 2 / 2 := by
  rw [sphereValue, ← evalChain_rationalClass]
  have h : IsChernSquare W.orientation S.spinC _ :=
    ⟨S, c, rationalClass c, rfl, hc, (isRationalImage_iff _ _).2 rfl,
      (isCupSquare_iff_of_discBundle W j s hW _ _).2 rfl⟩
  exact ⟨fun hq => eq_of_isChernSquare hq h, fun e => e ▸ h⟩

/-- On the disc bundle the turning structure has a Chern class whose value on the zero section is
not zero. -/
theorem exists_chernValue_ne_zero
    {o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
    (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
      { carrier := SphereQuotient Quaternion.signSubgroup, orientation := o })
    (j : W.carrier → Quadric.Space) (s : C(S2, W.carrier)) (hW : IsDiscBundle W j s) :
    ∃ (S : AlmostComplexPair W.orientation) (c : relativeCohomology ℤ W.carrier ℤ (∅ : Set _) 2),
      S.IsChernClass c ∧ sphereValue s c ≠ 0 := by
  obtain ⟨hj, hinj, hr, ho, hint, hs⟩ := hW
  obtain ⟨z, hz⟩ := BordismB.exists_isFundamentalCycle W
  obtain ⟨φ, hφ⟩ := exists_cocycle_eq_one W j hj hinj hr ho hint hz hs
  have hv := (evalChain_map_id (singularChainBoundary_sphereImage_mem s ∅) φ).trans hφ
  have hpres : W.orientation.Preserves Quadric.Space.orientation j :=
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 ho
  have := secondCountable_quadric
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  have : SecondCountableTopology W.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) W.carrier
  let jC : C(W.carrier, Quadric.Space) := ⟨j, hj.continuous⟩
  let S := quadricPair.pullback hpres hinj hj fun y h => absurd h (Finset.notMem_empty _)
  obtain ⟨c, hc⟩ := exists_isChernClass_quadric quadricPair rfl
  have hSc := AlmostComplexPair.IsChernClass.pullback_of_immersion (hji := hinj) (hj := hj)
    (hP := fun y h => absurd h (Finset.notMem_empty _)) hpres
    contMDiff_quadricCoord injective_mfderiv_quadricCoord hc
  let d := relativeCohomology.map ℚ ℚ 2 jC (mapsTo_empty _ (∅ : Set Quadric.Space))
    (rationalClass c)
  have hd0 : d ≠ 0 := by
    intro h
    obtain ⟨R, ⟨H⟩⟩ := exists_retraction_discBundle jC hinj hr
    have hm : MapsTo (jC.comp R) (∅ : Set Quadric.Space) ∅ := mapsTo_empty _ _
    have e1 := LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy ℚ ℚ 2 hm (mapsTo_id _)
      H.toContinuousMap H.apply_zero H.apply_one fun _ _ h => h.elim) (rationalClass c)
    replace e1 := e1.trans (LinearMap.congr_fun
      (relativeCohomology.map_id ℚ ℚ (∅ : Set Quadric.Space) 2 _) _)
    rw [relativeCohomology.map_comp ℚ ℚ 2 jC R (mapsTo_empty _ _)
      (mapsTo_empty _ _) hm, LinearMap.comp_apply] at e1
    exact rationalClass_ne_zero_quadricPair c hc
      ((e1.symm.trans (congrArg _ h)).trans (map_zero _))
  let b := relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id W.carrier) (mapsTo_empty _ _)
    (Submodule.Quotient.mk φ)
  have hb0 : b ≠ 0 := fun h => by
    change relativeCohomology.evalChain ℚ ℚ _ _ b = 1 at hv
    rw [h, map_zero] at hv
    exact zero_ne_one hv
  obtain ⟨r, hr'⟩ := exists_smul_eq_of_range_eq jC hinj hr hb0 d
  refine ⟨S, _, hSc, fun h => hd0 ?_⟩
  have h1 := congrArg (fun n : ℤ => (n : ℚ)) h
  simp only [sphereValue, ← evalChain_rationalClass, Int.cast_zero, rationalClass_map] at h1
  change relativeCohomology.evalChain ℚ ℚ _ _ d = 0 at h1
  rw [← hr', map_smul, hv, smul_eq_mul, mul_one] at h1
  rw [← hr', h1, zero_smul]

/-- **The exact square of a Chern class.**  On the disc bundle a structure whose Chern class has
the value `n` on the zero section has `c₁² = -n² / 2`, and for some structure `n` is not zero. -/
theorem exists_isChernSquare_eq :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
        { carrier := SphereQuotient Quaternion.signSubgroup,
          orientation := -projectiveOrientation }) (j : W.carrier → Quadric.Space)
      (s : C(S2, W.carrier)), IsDiscBundle W j s ∧
      (∀ (S : AlmostComplexPair W.orientation) c, S.IsChernClass c → ∀ q,
        IsChernSquare W.orientation S.spinC q ↔ q = -((sphereValue s c : ℤ) : ℚ) ^ 2 / 2) ∧
      ∃ (S : AlmostComplexPair W.orientation) (c : relativeCohomology ℤ W.carrier ℤ (∅ : Set _) 2),
        S.IsChernClass c ∧ sphereValue s c ≠ 0 := by
  obtain ⟨W, j, -, hj, hinj, hr, ho, hint⟩ := Quadric.exists_bordism
  obtain ⟨-, s, hs, -⟩ :=
    Quadric.exists_homotopy_of_range_eq ⟨j, hj.continuous⟩ hinj hr
  have h : IsDiscBundle W j s := ⟨hj, hinj, hr, ho, hint, hs⟩
  exact ⟨W, j, s, h, fun S c hc q => isChernSquare_iff_of_discBundle W j s h S c hc q,
    exists_chernValue_ne_zero W j s h⟩

/-- **The exact square of a Chern class**, in short: on the disc bundle `c₁² = -v² / 2` for an integer
`v` that is linear in the Chern class, and for some structure `v` is not zero. -/
theorem exists_isChernSquare_iff :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
        { carrier := SphereQuotient Quaternion.signSubgroup,
          orientation := -projectiveOrientation })
      (v : relativeCohomology ℤ W.carrier ℤ (∅ : Set _) 2 →ₗ[ℤ] ℤ),
      (∀ (S : AlmostComplexPair W.orientation) c, S.IsChernClass c → ∀ q : ℚ,
        IsChernSquare W.orientation S.spinC q ↔ q = -(v c : ℚ) ^ 2 / 2) ∧
      ∃ (S : AlmostComplexPair W.orientation) (c : _), S.IsChernClass c ∧ v c ≠ 0 := by
  obtain ⟨W, j, s, -, h, h'⟩ := exists_isChernSquare_eq
  exact ⟨W, relativeCohomology.evalChain ℤ ℤ (sphereImage s)
    (singularChainBoundary_sphereImage_mem s ∅), h, h'⟩

/-- **A square of a Chern class that is not zero.**  The disc bundle of the tangent bundle of the
sphere, in its negative definite orientation, has a `Spin^c` structure with `c₁²` negative and
one with `c₁² = 0`. -/
theorem exists_isChernSquare_neg :
    ∃ W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
        { carrier := SphereQuotient Quaternion.signSubgroup,
          orientation := -projectiveOrientation },
      IsNegativeDefinite W.orientation ∧ ∃ (s s' : SpinCStructure W.orientation) (q : ℚ),
        q < 0 ∧ IsChernSquare W.orientation s q ∧ IsChernSquare W.orientation s' 0 ∧
          ¬ IsChernSquare W.orientation s' q := by
  obtain ⟨W, j, -, hj, hinj, hr, ho, hint⟩ := Quadric.exists_bordism
  obtain ⟨z, hz⟩ := BordismB.exists_isFundamentalCycle W
  refine ⟨W, (isNegativeDefinite_of_discBundle W j hj hinj hr ho hint).1, ?_⟩
  have hpres : W.orientation.Preserves Quadric.Space.orientation j :=
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 ho
  have := secondCountable_quadric
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  have : SecondCountableTopology W.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) W.carrier
  let S' := constantPair.pullback hpres hinj hj fun y h => absurd h (Finset.notMem_empty _)
  -- the constant structure
  have h0 : IsChernSquare W.orientation S'.spinC 0 := by
    refine ⟨S', _, 0, rfl, AlmostComplexPair.IsChernClass.pullback_of_immersion hpres
      contMDiff_quadricCoord injective_mfderiv_quadricCoord isChernClass_constantPair, ?_,
      ⟨z, 0, hz, map_zero _, by simp [cochainCup]⟩⟩
    rw [isRationalImage_iff, map_zero]
    rfl
  -- the turning structure
  obtain ⟨-, s, hs, -⟩ := Quadric.exists_homotopy_of_range_eq ⟨j, hj.continuous⟩ hinj hr
  have hW : IsDiscBundle W j s := ⟨hj, hinj, hr, ho, hint, hs⟩
  obtain ⟨S, c, hc, hn⟩ := exists_chernValue_ne_zero W j s hW
  have hn' : 0 < ((sphereValue s c : ℤ) : ℚ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.2 hn)
  have hq := (isChernSquare_iff_of_discBundle W j s hW S c hc _).2 rfl
  exact ⟨S.spinC, S'.spinC, _, by linarith, hq, h0, fun h => by
    have := eq_of_isChernSquare h0 h
    linarith⟩

/-- **Every class has a square.**  On the disc bundle of the tangent bundle of the sphere every
class has exactly one square, and the squares are not all zero. -/
theorem exists_forall_existsUnique_isCupSquare :
    ∃ W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
        { carrier := SphereQuotient Quaternion.signSubgroup,
          orientation := -projectiveOrientation },
      (∀ c, ∃! q, IsCupSquare W.orientation c q) ∧
        ∃ c q, q ≠ 0 ∧ IsCupSquare W.orientation c q := by
  obtain ⟨W, j, -, hj, hinj, hr, ho, hint⟩ := Quadric.exists_bordism
  obtain ⟨z, hz⟩ := BordismB.exists_isFundamentalCycle W
  obtain ⟨⟨φ, hφ⟩, hneg⟩ := forall_square_neg W j hj hinj hr ho hint hz
  let b := relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id W.carrier) (mapsTo_empty _ _)
    (Submodule.Quotient.mk φ)
  have hb : IsCupSquare W.orientation b _ := ⟨z, φ, hz, rfl, rfl⟩
  have hb0 : b ≠ 0 := fun h => (hneg φ hφ).ne (eq_zero_of_isCupSquare_zero _ _ _ (h ▸ hb))
  refine ⟨W, fun c => ?_, b, _, (hneg φ hφ).ne, hb⟩
  obtain ⟨r, rfl⟩ := exists_smul_eq_of_range_eq ⟨j, hj.continuous⟩ hinj hr hb0 c
  exact ⟨_, hb.smul r, fun q hq => eq_of_isCupSquare hq (hb.smul r)⟩

end DiscBundleSquare

section Degenerate

/-- The flat three-torus as a closed oriented manifold. -/
abbrev torusThree : BordismB.ClosedOrientedManifold 3 :=
  { carrier := Manifold.FlatTorus 3, orientation := Manifold.FlatTorus.orientation 3 }

/-- The first rational cohomology of the three-torus is not zero. -/
theorem exists_cocycle_torusThree :
    ∃ α : relativeCocycles ℚ torusThree.carrier ℚ (∅ : Set torusThree.carrier) 1,
      (Submodule.Quotient.mk α :
        relativeCohomology ℚ torusThree.carrier ℚ (∅ : Set torusThree.carrier) 1) ≠ 0 := by
  let c := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  let f : C(torusThree.carrier, Circle) :=
    ⟨fun q => c (q 0), c.continuous.comp (continuous_apply (A := fun _ => UnitAddCircle) 0)⟩
  let i : C(Circle, torusThree.carrier) :=
    ⟨fun z _ => c.symm z, continuous_pi fun _ => c.symm.continuous⟩
  obtain ⟨u, hu⟩ := (relativeCohomology.forget_empty_bijective ℚ ℚ
    (rfl : (∅ : Set Circle) = ∅) 1).2 ((singularCohomologyOneCircle ℚ ℚ).symm 1)
  obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _
    (relativeCohomology.map ℚ ℚ 1 f (mapsTo_empty _ (∅ : Set Circle)) u)
  refine ⟨α, fun h => ?_⟩
  rw [h] at hα
  have hfi : f.comp i = ContinuousMap.id Circle := ContinuousMap.ext fun z => c.apply_symm_apply z
  have hi : MapsTo i (∅ : Set Circle) (∅ : Set torusThree.carrier) := mapsTo_empty _ _
  have hm : MapsTo (f.comp i) (∅ : Set Circle) (∅ : Set Circle) := mapsTo_empty _ _
  have h1 := congrArg (relativeCohomology.map ℚ ℚ 1 i hi) hα
  rw [map_zero, ← LinearMap.comp_apply, ← relativeCohomology.map_comp ℚ ℚ 1 f i
    (mapsTo_empty _ _) hi hm] at h1
  simp only [hfi, relativeCohomology.map_id, LinearMap.id_apply] at h1
  rw [← h1, map_zero] at hu
  exact one_ne_zero (α := ℚ) ((singularCohomologyOneCircle ℚ ℚ).symm.map_eq_zero_iff.1 hu.symm)

/-- The cylinder contracts onto its incoming end. -/
theorem exists_homotopy_inEnd :
    ∃ H : C(unitInterval × (BordismB.cylinder torusThree).carrier,
        (BordismB.cylinder torusThree).carrier),
      (∀ x, H (0, x) = (BordismB.cylinder torusThree).inEnd (BordismB.cylinderSnd torusThree x)) ∧
        ∀ x, H (1, x) = x := by
  let D := BordismB.cylinderDiffeomorph torusThree
  refine ⟨⟨fun q => D.symm (⟨q.1.1 * (D q.2).1.1,
      mul_nonneg q.1.2.1 (D q.2).1.2.1, mul_le_one₀ q.1.2.2 (D q.2).1.2.1 (D q.2).1.2.2⟩,
      (D q.2).2), ?_⟩, fun x => ?_, fun x => ?_⟩
  · have hD : Continuous fun q : unitInterval × (BordismB.cylinder torusThree).carrier => D q.2 :=
      D.continuous.comp continuous_snd
    exact D.symm.continuous.comp ((((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp hD.fst)).subtype_mk _).prodMk hD.snd)
  · refine congrArg D.symm (Prod.ext (Subtype.ext ?_) rfl)
    change (0 : ℝ) * _ = _
    simp [BordismB.collarProfile_zero, halfLineMk, halfLineCoord]
  · refine (congrArg D.symm (?_ : _ = D x)).trans (D.symm_apply_apply x)
    exact Prod.ext (Subtype.ext (one_mul _)) rfl

/-- The boundary of the cylinder is its two ends. -/
theorem boundary_cylinder_ends :
    (𝓡∂ 4).boundary (BordismB.cylinder torusThree).carrier =
      range (BordismB.cylinder torusThree).inEnd ∪ range (BordismB.cylinder torusThree).outEnd := by
  rw [(BordismB.cylinder torusThree).boundary_eq]
  have h : ∀ p : EuclideanHalfSpace 1 × torusThree.carrier, p.1.1 0 = 0 →
      p = (halfLineMk 0, p.2) := fun p hp =>
    Prod.ext (Subtype.ext (PiLp.ext fun i => by
      rw [Subsingleton.elim i 0]
      simp [halfLineMk, hp])) rfl
  congr 1 <;>
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [h p hp]
      exact ⟨p.2, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(halfLineMk 0, y), by simp [halfLineMk], rfl⟩

/-- The ends of the cylinder are disjoint. -/
theorem inEnd_ne_outEnd (x y : torusThree.carrier) :
    (BordismB.cylinder torusThree).inEnd x ≠ (BordismB.cylinder torusThree).outEnd y := fun h =>
  Set.disjoint_left.1 (BordismB.cylinder torusThree).disjoint_range ⟨_, rfl⟩ ⟨_, h.symm⟩

/-- A simplex of the boundary of the cylinder lies in one end. -/
theorem mem_range_inEnd_or_outEnd {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of (BordismB.cylinder torusThree).carrier)).obj
      (Opposite.op ⟨k⟩))
    (hσ : ∀ t, SingularSimplex.toMap σ t ∈ (𝓡∂ 4).boundary (BordismB.cylinder torusThree).carrier) :
    (∀ t, SingularSimplex.toMap σ t ∈ range (BordismB.cylinder torusThree).inEnd) ∨
      ∀ t, SingularSimplex.toMap σ t ∈ range (BordismB.cylinder torusThree).outEnd := by
  have hsub : range (SingularSimplex.toMap σ) ⊆
      range (BordismB.cylinder torusThree).inEnd ∪ range (BordismB.cylinder torusThree).outEnd := by
    rintro _ ⟨t, rfl⟩
    exact boundary_cylinder_ends ▸ hσ t
  have hclosed : ∀ e : C(torusThree.carrier, (BordismB.cylinder torusThree).carrier),
      IsClosed (range e) :=
    fun e => (isCompact_range e.continuous).isClosed
  have hd : range (SingularSimplex.toMap σ) ∩ (range (BordismB.cylinder torusThree).inEnd ∩
      range (BordismB.cylinder torusThree).outEnd) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and, not_exists]
    rintro - ⟨a, rfl⟩ b h
    exact inEnd_ne_outEnd a b h.symm
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_range (SingularSimplex.toMap σ).continuous) _ _ (hclosed _) (hclosed _) hsub hd
    with h | h
  · exact Or.inl fun t => h (mem_range_self t)
  · exact Or.inr fun t => h (mem_range_self t)

/-- **A degenerate form.**  On the cylinder over the three-torus all squares of relative classes
are at most zero, in fact zero, and it is not negative definite: some relative class, not zero,
has square zero. -/
theorem exists_forall_square_nonpos_not_isNegativeDefinite :
    ∃ M : BordismB.ClosedOrientedManifold 3,
      (∃ z : singularChain (BordismB.cylinder M).carrier (2 + 2),
        Manifold.IsFundamentalCycle (BordismB.cylinder M).orientation z) ∧
      (∀ (a : relativeCohomology ℚ (BordismB.cylinder M).carrier ℚ
          ((𝓡∂ 4).boundary (BordismB.cylinder M).carrier) 2) (q : ℚ),
        IsCupSquare (BordismB.cylinder M).orientation
          (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id _) (mapsTo_empty _ _) a) q → q ≤ 0) ∧
      ¬ IsNegativeDefinite (BordismB.cylinder M).orientation := by
  classical
  let W := BordismB.cylinder torusThree
  let p : C(W.carrier, torusThree.carrier) := BordismB.cylinderSnd torusThree
  obtain ⟨z, hz⟩ := BordismB.exists_isFundamentalCycle W
  obtain ⟨H, hH0, hH1⟩ := exists_homotopy_inEnd
  have hin : ∀ x, W.inEnd x ∈ (𝓡∂ 4).boundary W.carrier := fun x => by
    rw [boundary_cylinder_ends]
    exact Or.inl ⟨x, rfl⟩
  -- no relative class survives
  have hforget : ∀ a : relativeCohomology ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2,
      relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id W.carrier) (mapsTo_empty _ _) a = 0 := by
    intro a
    have hm : MapsTo (W.inEnd.comp p) (∅ : Set W.carrier) ((𝓡∂ 4).boundary W.carrier) :=
      mapsTo_empty _ _
    have h := LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy ℚ ℚ 2 hm
      (mapsTo_empty (ContinuousMap.id W.carrier) _) H hH0 hH1 fun _ _ h => h.elim) a
    rw [← h]
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff]
    convert Submodule.zero_mem _ using 1
    funext σ
    exact mem_relativeCochains_iff_forall.1 φ.2.1 _ fun t => hin _
  refine ⟨torusThree, ⟨z, hz⟩, fun a q h => ?_, fun ⟨_, hneg⟩ => ?_⟩
  · rw [hforget] at h
    exact (eq_zero_of_isCupSquare_zero _ _ _ h).le
  -- the coboundary of a class of one end
  obtain ⟨α, hα⟩ := exists_cocycle_torusThree
  let χ : singularCochain W.carrier ℚ 1 := fun σ =>
    if ∀ t, SingularSimplex.toMap σ t ∈ range W.inEnd then singularCochainMap ℚ ℚ 1 p α.1 σ else 0
  have hrel : singularCoboundary ℚ W.carrier ℚ 1 χ ∈
      relativeCocycles ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2 := by
    refine ⟨mem_relativeCochains_iff_forall.2 fun τ hτ => ?_,
      mem_singularCocycles_iff.2 (singularCoboundary_singularCoboundary _ χ)⟩
    rw [singularCoboundary_apply_eq_sum]
    rcases mem_range_inEnd_or_outEnd τ hτ with h | h
    · have h0 := congrFun (mem_singularCocycles_iff.1 α.2.2) (singularSimplexMap 2 p τ)
      have h1 : singularCoboundary ℚ W.carrier ℚ 1 (singularCochainMap ℚ ℚ 1 p α.1) τ = 0 := by
        rw [← singularCochainMap_singularCoboundary]
        exact h0
      rw [singularCoboundary_apply_eq_sum] at h1
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h1
      rw [show χ _ = _ from if_pos (forall_toMap_δ_mem τ i h)]
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [show χ _ = 0 from if_neg fun h' => ?_, smul_zero]
      obtain ⟨a, ha⟩ := forall_toMap_δ_mem τ i h (stdSimplex.vertex 0)
      obtain ⟨b, hb⟩ := h' (stdSimplex.vertex 0)
      exact inEnd_ne_outEnd b a (hb.trans ha.symm)
  refine (hneg (Submodule.Quotient.mk ⟨_, hrel⟩) (fun h => hα ?_) 0 ?_).false
  swap
  · rw [hforget]
    exact isCupSquare_zero_of_isFundamentalCycle hz
  obtain ⟨η, hη, hηχ⟩ := mem_relativeCoboundaries_succ_iff.1
    ((relativeCohomology.mk_eq_zero_iff _).1 h)
  have hψ : χ - η ∈ relativeCocycles ℚ W.carrier ℚ (∅ : Set W.carrier) 1 :=
    ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim,
      mem_singularCocycles_iff.2 (by rw [map_sub, hηχ, sub_self])⟩
  -- the two ends pull it back to the same class
  have hi : MapsTo W.inEnd (∅ : Set torusThree.carrier) (∅ : Set W.carrier) := mapsTo_empty _ _
  have ho : MapsTo W.outEnd (∅ : Set torusThree.carrier) (∅ : Set W.carrier) := mapsTo_empty _ _
  have he := LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy ℚ ℚ 1 hi ho
    (H.comp ((ContinuousMap.id unitInterval).prodMap W.outEnd))
    (fun x => hH0 (W.outEnd x)) (fun x => hH1 (W.outEnd x))
    fun _ _ h => h.elim) (Submodule.Quotient.mk ⟨χ - η, hψ⟩)
  rw [relativeCohomology.map_mk, relativeCohomology.map_mk] at he
  have hv : ∀ (e : C(torusThree.carrier, W.carrier)) (σ),
      (∀ x, e x ∈ (𝓡∂ 4).boundary W.carrier) →
      singularCochainMap ℚ ℚ 1 e (χ - η) σ = singularCochainMap ℚ ℚ 1 e χ σ := fun e σ h => by
    rw [map_sub, Pi.sub_apply, sub_eq_self]
    exact mem_relativeCochains_iff_forall.1 hη _ fun t => h _
  calc (Submodule.Quotient.mk α :
        relativeCohomology ℚ torusThree.carrier ℚ (∅ : Set torusThree.carrier) 1)
      = _ := congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
    _ = _ := he
    _ = 0 := by
      refine (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))).trans
        (Submodule.Quotient.mk_zero _)
      refine (hv W.outEnd σ fun x => boundary_cylinder_ends ▸ Or.inr ⟨x, rfl⟩).trans ?_
      refine if_neg fun h' => ?_
      obtain ⟨b, hb⟩ := h' (stdSimplex.vertex 0)
      exact inEnd_ne_outEnd b _ hb
  refine ((hv W.inEnd σ hin).trans ((if_pos fun t => ⟨_, rfl⟩).trans ?_)).symm
  rw [singularCochainMap_apply]
  exact congrArg α.1 (SingularSimplex.ext_toMap fun t => rfl)

end Degenerate

end FloerAnalysis.SpinCFourSanity

end
