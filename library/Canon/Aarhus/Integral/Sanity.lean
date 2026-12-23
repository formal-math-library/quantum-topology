/-
Tests for the Århus integral.
-/
import Canon.Aarhus.Integral
import Canon.Kontsevich.CheckedStringLink.Sanity
import Canon.Tangle.StringLinkClosure.Sanity
import Canon.Jacobi.GaussianIntegral.Sanity
import Canon.LinearAlgebra.Matrix.Inertia.Sanity
import Canon.Lemmas.Aarhus.StraightStrand
import Canon.Lemmas.Aarhus.UnitIntegral
import Canon.Lemmas.Aarhus.UnknotSeries
import Canon.Lemmas.Jacobi.SetLegs
import Canon.Lemmas.Jacobi.SymmetrizationAll
import Canon.Lemmas.Tangle.Closure.Existence
import Canon.Lemmas.Tangle.Closure.FullTwist
import Canon.Lemmas.Tangle.Morse
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Kirby.SurgeryClosed
import Canon.Lemmas.Kirby.SurgeryDeterminant
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Bordism.Empty
import Canon.Lemmas.Jacobi.GaussianParts.ColourSign

/-!
# Tests for the Århus integral

* The symmetrisation carries `σ Ž(T)` back to `Ž(T)`, degree by degree; `σ Ž(T)` begins with `1`.
* Every prenormalised integral begins with `1`, so those of the two unknots are units and every
  value of the Århus integral begins with `1`; in particular `0` is no value of any manifold.
* Without components the integral is `1`.
* The straight strand computes the integral `1` from the unknot with framing `1` or `-1`, so that
  the normalisation gives `1` to the 3-sphere.
* In degree one `σ Ž` of the straight strand is half the framing times the strut, and the
  integrals of the two unknots have the opposite weights `± 3/8`, so they differ.
* The 3-sphere has the value `1`, also from the unknots with framing `±1`; values pass along
  orientation-preserving diffeomorphisms; the empty manifold and the manifolds obtained from the unknot
  with framing `0` have no value.
* For the full twist, which closes to the Hopf link, the struts of `σ Ž` have the linking
  matrix as coefficients.
* For the Hopf link with framings `0` and `1` the integral uses the whole linking matrix and
  divides by both unknots.
* On the source's regular pure tangles the prenormalised integral depends on the tangle and the
  framings alone, and for the straight strand closing to the unknot with framing `±1` its degree
  one has the weight `± 3/8`.
* The Hopf link with framings `0` and `1` is regular and its integral glues through the inverse
  of its whole linking matrix; flipping the orientations of a link isotopic to its reverse, or
  moving the strand that closes to the unknot, does not change the prenormalised integral.
* The series of the straight strand is Gaussian for its framing in every degree; in degree two
  it has trivalent diagrams besides the square of the strut; flipping one strand of the full
  twist changes the sign of its mixed strut.
* The straight strand descends without maxima, in the middle of the box, and closes to the
  unknot; its series does not depend on the place of the strand.
* The unknot with framing `w ≠ 0` has in degree one the weight `(w ^ 2 + 2) / (8 w)`; the lens
  space that it gives for `w = p > 0` has the weight `(p - 1) (p - 2) / (8 p)`.
-/

noncomputable section

open scoped Manifold

namespace Aarhus

namespace IntegralSanity

open Jacobi GradedCompletion TangleSpace TangleDiagram

variable {m : ℕ}

/-- The empty diagram goes to the empty diagram. -/
theorem pbwEquiv_one (m : ℕ) : pbwEquiv m 1 = 1 := UnitIntegral.pbw_one m

/-- Symmetrising `σ Ž(T)` gives `Ž(T)`. -/
theorem pbwEquiv_symmetrizedIntegral (T : TangleB m 0) (w : Fin m → ℤ) (d : ℕ) :
    pbwEquiv m (component _ d (symmetrizedIntegral T w)) =
      component _ d (Kontsevich.checkedStringLinkIntegral T w) := by
  rw [symmetrizedIntegral, component_mk, LinearEquiv.apply_symm_apply]

/-- `σ Ž(T)` begins with `1`. -/
theorem component_symmetrizedIntegral_zero (T : TangleB m 0) (w : Fin m → ℤ) :
    component _ 0 (symmetrizedIntegral T w) = 1 := by
  refine (pbwEquiv m).injective ?_
  rw [pbwEquiv_symmetrizedIntegral, (Kontsevich.CheckedStringLinkSanity.component_zero_one T w).1]
  exact (pbwEquiv_one m).symm

/-- Every prenormalised integral begins with `1`. -/
theorem component_zero_preIntegral (T : TangleB m 0)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    component _ 0 (preIntegral T L) = 1 :=
  UnitIntegral.component_zero_gaussianIntegral _ T L.framing
    (pbwEquiv_symmetrizedIntegral T L.framing 0)

/-- The integrals of the two unknots begin with `1`, so they are units. -/
theorem isUnit_unknotIntegral (ε : ℤ) :
    component _ 0 (unknotIntegral ε) = 1 ∧ IsUnit (unknotIntegral ε) :=
  have h : component _ 0 (unknotIntegral ε) = 1 :=
    UnitIntegral.component_zero_gaussianIntegral _ straightStrand (fun _ => ε)
      (pbwEquiv_symmetrizedIntegral straightStrand _ 0)
  ⟨h, isUnit_of_component_zero_eq_one _ h⟩

/-- The degree zero of a product of series that begin with `1`. -/
theorem component_zero_mul {x y : Space.Completed ℂ}
    (hx : component (Space.degreePart ℂ) 0 x = 1) (hy : component (Space.degreePart ℂ) 0 y = 1) :
    component (Space.degreePart ℂ) 0 (x * y) = 1 := by
  rw [component_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hx, hy, one_mul]

/-- Every Århus integral begins with `1`. -/
theorem component_zero_integral (T : TangleB m 0)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    component _ 0 (integral T L) = 1 := by
  have hinv : ∀ (ε : ℤ) (j : ℕ),
      component (Space.degreePart ℂ) 0 (Ring.inverse (unknotIntegral ε) ^ j) = 1 := by
    intro ε j
    induction j with
    | zero => rw [pow_zero, component_one, if_pos rfl]
    | succ j ih =>
      rw [pow_succ]
      refine component_zero_mul ih ?_
      have h := congrArg (component (Space.degreePart ℂ) 0)
        (Ring.mul_inverse_cancel _ (isUnit_unknotIntegral ε).2)
      rwa [component_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        (isUnit_unknotIntegral ε).1, one_mul, component_one, if_pos rfl] at h
  exact component_zero_mul (component_zero_mul (hinv 1 _) (hinv (-1) _))
    (component_zero_preIntegral T L)

/-- Without sites there is only the empty diagram, of degree zero. -/
theorem eq_zero_of_fin_zero {κ : Fin 0 → SiteKind} {d : ℕ} (hd : d ≠ 0) {x : TangleSpace ℂ κ}
    (hx : x ∈ TangleSpace.degreePart ℂ κ d) : x = 0 := by
  have h : TangleSpace.degreePart ℂ κ d ≤ ⊥ := Submodule.span_le.mpr (by
    rintro _ ⟨D, hD, rfl⟩
    have hL : IsEmpty D.L := ⟨fun l => (D.legs_cover l).choose.elim0⟩
    have hV : IsEmpty D.V := ⟨fun v => hL.elim (D.linked_leg v).choose⟩
    exfalso
    apply hd
    rw [← hD, TangleDiagram.degree, Fintype.card_eq_zero, Fintype.card_eq_zero])
  exact (Submodule.mem_bot ℂ).1 (h hx)

/-- Without components `σ Ž` is `1`. -/
theorem symmetrizedIntegral_fin_zero (T : TangleB 0 0) (w : Fin 0 → ℤ) :
    symmetrizedIntegral T w = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_one]
  split_ifs with h
  · subst h
    exact component_symmetrizedIntegral_zero T w
  · exact eq_zero_of_fin_zero h (component_mem _ _)

/-- Without components the prenormalised integral is `1`. -/
theorem preIntegral_fin_zero (T : TangleB 0 0)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) : preIntegral T L = 1 := by
  have hq : quadraticExp (-matrixOf L) = 1 := by
    unfold quadraticExp
    refine Eq.trans (congrArg GradedCompletion.exp (GradedCompletion.ext fun d => ?_)) exp_zero
    simp [ofHomogeneous]
  rw [preIntegral, symmetrizedIntegral_fin_zero]
  refine GradedCompletion.ext fun n => ?_
  rw [component_apply]
  unfold gaussianIntegral
  rw [PowerSeries.coeff_mk, gaussianPerturbation, hq, one_mul, component_one]
  rw [Finset.sum_eq_single 0]
  · rw [component_one, if_pos rfl, strutPairing_one_eq]
    split_ifs with h
    · subst h
      exact Space.vertexProj_of_mem ℂ 0 (Space.one_mem_trivalentPart ℂ)
    · exact Space.vertexProj_of_mem_ne ℂ (by omega) (Space.one_mem_trivalentPart ℂ)
  · intro d _ hd
    rw [component_one, if_neg hd, map_zero]
  · simp

/-- Without components the integral is `1`. -/
theorem integral_fin_zero (T : TangleB 0 0)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) : integral T L = 1 := by
  have h0 : ∀ B : Matrix (Fin 0) (Fin 0) ℝ, B.posInertia = 0 ∧ B.negInertia = 0 := fun B => by
    rw [Subsingleton.elim B (Matrix.diagonal ![]), Matrix.posInertia_diagonal,
      Matrix.negInertia_diagonal]
    simp
  rw [integral, (h0 _).1, (h0 _).2, preIntegral_fin_zero, pow_zero, pow_zero, one_mul, one_mul]

/-- The linking matrix of one component carries its framing. -/
theorem linkingMatrix_fin_one (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    L.toSphere.toLink.linkingMatrix L.framing = Matrix.diagonal ![L.framing 0] := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [Knot.Link.linkingMatrix]

/-- The prenormalised integral of the straight strand, for one component of framing `w`. -/
theorem preIntegral_straightStrand (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    {w : ℤ} (hL : L.framing = fun _ => w) :
    preIntegral straightStrand L = unknotIntegral w := by
  rw [preIntegral, unknotIntegral, hL]
  refine congrArg₂ gaussianIntegral ?_ rfl
  ext i j
  simp [matrixOf, Knot.Link.linkingMatrix, hL, Subsingleton.elim i j]

/-- For one component the normalisation divides by the integral of the unknot whose framing has
the sign of its framing. -/
theorem integral_fin_one (T : TangleB 1 0)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (h : L.framing 0 ≠ 0) :
    integral T L = Ring.inverse (unknotIntegral (L.framing 0).sign) * preIntegral T L := by
  have hR : (L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal ![(L.framing 0 : ℝ)] := by
    rw [linkingMatrix_fin_one, Matrix.diagonal_map Int.cast_zero]
    congr 1
    ext i
    simp [Subsingleton.elim i 0]
  rw [integral, hR, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal, Fintype.card_subtype,
    Fintype.card_subtype]
  rcases h.lt_or_gt with h | h
  · simp [h, h.not_gt, Int.sign_eq_neg_one_of_neg h]
  · simp [h, h.not_gt, Int.sign_eq_one_of_pos h]

/-- The straight strand computes `1` from every unknot with framing `1`: the normalisation
divides by its own prenormalised integral. -/
theorem integral_straightStrand_one
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hL : L.framing = fun _ => 1) :
    integral straightStrand L = 1 := by
  rw [integral_fin_one _ _ (by simp [hL]), preIntegral_straightStrand L hL, hL]
  exact Ring.inverse_mul_cancel _ (isUnit_unknotIntegral 1).2

/-- The straight strand computes `1` from every unknot with framing `-1`. -/
theorem integral_straightStrand_neg_one
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hL : L.framing = fun _ => -1) :
    integral straightStrand L = 1 := by
  rw [integral_fin_one _ _ (by simp [hL]), preIntegral_straightStrand L hL, hL]
  exact Ring.inverse_mul_cancel _ (isUnit_unknotIntegral (-1)).2

/-- The prenormalised integrals of the unknots with framings `1` and `-1` differ. -/
theorem unknotIntegral_one_ne_neg_one : unknotIntegral 1 ≠ unknotIntegral (-1) :=
  UnknotSeries.gaussianIntegral_straight_ne 1 1 one_pos one_pos (fun _ => 1 / 2) _ _
    (fun d => pbwEquiv_symmetrizedIntegral straightStrand (fun _ => 1) d)
    (fun d => pbwEquiv_symmetrizedIntegral straightStrand (fun _ => -1) d)

/-- Every value of the Århus integral begins with `1`. -/
theorem component_zero_of_isValue {M : BordismB.ClosedOrientedManifold 3} {z : Space.Completed ℂ}
    (h : IsValue M z) : component _ 0 z = 1 := by
  obtain ⟨m, L, T, -, -, -, -, rfl⟩ := h
  exact component_zero_integral T L

/-- Zero is no value of any manifold. -/
theorem not_isValue_zero (M : BordismB.ClosedOrientedManifold 3) : ¬ IsValue M 0 := by
  intro h
  have h1 := congrArg (Space.epsilonWeight ℂ fun e : Empty => e.elim) (component_zero_of_isValue h)
  have h2 : (Diagram.nil (Fin 0) Empty).stateSum epsilonInt (fun e : Empty => e.elim) = 1 := by
    decide
  rw [map_zero, map_zero, Space.one_def, Space.epsilonWeight_cls, h2] at h1
  simp at h1

/-- The 3-sphere with its orientation as the boundary of the 4-ball. -/
def sphereThree : BordismB.ClosedOrientedManifold 3 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  orientation := Manifold.sphereOrientation 3

/-- The 3-sphere has the value `1`. -/
theorem isValue_sphere : IsValue sphereThree 1 := by
  let L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0 :=
    ⟨Knot.unlink 0, fun i => i.elim0⟩
  refine ⟨0, L, TangleB.StringLinkClosureSanity.emptyStringLink, ?_,
    Kirby.isSurgery_sphere_of_fin_zero L.toSphere, ⟨fun i => i.elim0, fun j => j.elim0⟩,
    TangleB.StringLinkClosureSanity.emptyStringLink_closesTo _, integral_fin_zero _ L⟩
  rw [Matrix.det_isEmpty]
  exact one_ne_zero

/-- The 3-sphere is also obtained from the unknot with framing `1` or `-1`, and there the
normalisation gives the same value `1`. -/
theorem isValue_sphere_unknot (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∃ L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      L.framing = (fun _ => ε) ∧
        Kirby.IsSurgery L.toSphere sphereThree.carrier sphereThree.orientation ∧
        straightStrand.ClosesTo L.toLink ∧
        IsValue sphereThree (integral straightStrand L) ∧ integral straightStrand L = 1 := by
  let L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 := ⟨Knot.unknot, fun _ => ε⟩
  have hS : Kirby.IsSurgery L.toSphere sphereThree.carrier sphereThree.orientation := by
    have e : L.toSphere = ⟨Knot.SphereTube.greatCircle, fun _ => ε⟩ := by
      rw [Surgery.Unknot.greatCircle_eq_unknot_toSphere]
      rfl
    rw [e]
    exact Kirby.isSurgery_greatCircle hε
  have hd : (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    rcases hε with rfl | rfl <;>
      simp [Knot.Link.linkingMatrix, L, Knot.IntFramedLink.toSphere]
  have hc := TangleB.StringLinkClosureSanity.straightStrand_closesTo_unknot
  refine ⟨L, rfl, hS, hc,
    ⟨1, L, straightStrand, hd, hS, straightStrand_isMorse, hc, rfl⟩, ?_⟩
  rcases hε with rfl | rfl
  · exact integral_straightStrand_one L rfl
  · exact integral_straightStrand_neg_one L rfl

/-- A manifold with the oriented diffeomorphism type of `M` has the values of `M`. -/
theorem isValue_of_diffeomorphic {M M' : BordismB.ClosedOrientedManifold 3}
    (h : M.orientation.Diffeomorphic M'.orientation) {z : Space.Completed ℂ} (hz : IsValue M z) :
    IsValue M' z := by
  obtain ⟨m, L, T, hd, hS, hT, hc, rfl⟩ := hz
  exact ⟨m, L, T, hd, hS.of_diffeomorphic h, hT, hc, rfl⟩

/-- A manifold without points is obtained by no surgery, so it has no value. -/
theorem not_isValue_of_isEmpty (M : BordismB.ClosedOrientedManifold 3) [IsEmpty M.carrier]
    (z : Space.Completed ℂ) : ¬ IsValue M z :=
  fun ⟨_, _, _, _, h, _⟩ => Kirby.not_isSurgery_of_isEmpty h

/-- The empty manifold has no value. -/
theorem not_isValue_empty (z : Space.Completed ℂ) :
    ¬ IsValue (BordismB.ClosedOrientedManifold.empty 3) z :=
  not_isValue_of_isEmpty _ z

/-- The unknot with framing `0`. -/
def zeroFramedUnknot : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨Knot.unknot, fun _ => 0⟩

/-- Surgery on the unknot with framing `0` gives a manifold without a value. -/
theorem not_isValue_zeroFramedUnknot {M : BordismB.ClosedOrientedManifold 3}
    (hM : Kirby.IsSurgery zeroFramedUnknot.toSphere M.carrier M.orientation)
    (z : Space.Completed ℂ) : ¬ IsValue M z := fun ⟨_, L, _, hd, h, _⟩ => by
  refine hd ((h.det_linkingMatrix_eq_zero_iff hM (Homeomorph.refl _)).2 ?_)
  rw [Matrix.det_fin_one]
  simp [Knot.Link.linkingMatrix, zeroFramedUnknot, Knot.IntFramedLink.toSphere]

/-- Some closed manifold has no value. -/
theorem exists_forall_not_isValue :
    ∃ M : BordismB.ClosedOrientedManifold 3,
      Kirby.IsSurgery zeroFramedUnknot.toSphere M.carrier M.orientation ∧ ∀ z, ¬ IsValue M z := by
  obtain ⟨M, hM⟩ := Kirby.exists_closedOrientedManifold_isSurgery zeroFramedUnknot
  exact ⟨M, hM, not_isValue_zeroFramedUnknot hM⟩

/-- The Hopf link with framings `0` and `1`. -/
def framedHopfLink : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  ⟨Knot.hopfLink, ![0, 1]⟩

/-- The linking matrix of the Hopf link with framings `0` and `1`, of determinant `-1`. -/
theorem linkingMatrix_framedHopfLink :
    framedHopfLink.toSphere.toLink.linkingMatrix framedHopfLink.framing = !![0, -1; -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Knot.Link.linkingMatrix, framedHopfLink, Knot.IntFramedLink.toSphere,
      Knot.Link.linkingNumber_hopfLink]

/-- The matrix used for a link carries the linking numbers. -/
theorem matrixOf_framedHopfLink : matrixOf framedHopfLink = !![0, -1; -1, 1] := by
  rw [matrixOf, linkingMatrix_framedHopfLink]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The prenormalised integral of two components is taken for the whole linking matrix. -/
theorem preIntegral_framedHopfLink (T : TangleB 2 0) :
    preIntegral T framedHopfLink =
      gaussianIntegral (!![(0 : ℂ), -1; -1, 1] : Matrix (Colour 2) (Colour 2) ℂ)
        (symmetrizedIntegral T ![0, 1]) := by
  refine congrArg₂ gaussianIntegral ?_ rfl
  rw [matrixOf, linkingMatrix_framedHopfLink]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- For two components the integral is taken for the whole linking matrix, and the normalisation
divides by both unknots, as one eigenvalue is positive and one negative. -/
theorem integral_framedHopfLink (T : TangleB 2 0) :
    integral T framedHopfLink = Ring.inverse (unknotIntegral 1) * Ring.inverse (unknotIntegral (-1)) *
      gaussianIntegral (!![(0 : ℂ), -1; -1, 1] : Matrix (Colour 2) (Colour 2) ℂ)
        (symmetrizedIntegral T ![0, 1]) := by
  have hR : ((!![0, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)) =
      !![(0 : ℝ), -1; -1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hH : (!![(0 : ℝ), -1; -1, 1]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hP : IsUnit (!![(0 : ℝ), 1; 1, 1]).det := by
    rw [Matrix.det_fin_two_of]; norm_num
  have hcongr : (!![(0 : ℝ), 1; 1, 1]).transpose * !![(0 : ℝ), -1; -1, 1] * !![(0 : ℝ), 1; 1, 1]
      = Matrix.diagonal ![(1 : ℝ), -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [integral, linkingMatrix_framedHopfLink, hR, preIntegral_framedHopfLink, ← hH.posInertia_congr _ hP,
    ← hH.negInertia_congr _ hP, hcongr, Matrix.InertiaSanity.posInertia_diag_one_neg_one,
    Matrix.InertiaSanity.negInertia_diag_one_neg_one, pow_one, pow_one]

/-- The strut of one colour is not zero. -/
theorem colouredStrut_ne_zero : colouredStrut ℂ (0 : Colour 1) 0 ≠ 0 := fun h => by
  have h2 := UnknotSeries.closedWeight_pbw_strut_sq
  rw [h, mul_zero, map_zero, map_zero] at h2
  norm_num at h2

/-- In degree one `σ Ž` of the straight strand with framing `w` is `w / 2` times the strut. -/
theorem component_one_symmetrizedIntegral_straightStrand (w : ℤ) :
    component _ 1 (symmetrizedIntegral straightStrand fun _ => w) =
      ((w : ℂ) / 2) • colouredStrut ℂ (0 : Colour 1) 0 :=
  UnknotSeries.component_one_straight 1 1 one_pos one_pos (fun _ => 1 / 2) _ _ w
    fun d => pbwEquiv_symmetrizedIntegral straightStrand (fun _ => w) d

/-- In degree one the integral of the unknot with framing `ε = ±1` has the weight `3 ε / 8`, for
the weight system of the cross product. -/
theorem epsilonWeight_component_one_unknotIntegral (ε : ℤ) (hε : (ε : ℂ) * ε = 1) :
    Space.epsilonWeight ℂ Empty.elim (component (Space.degreePart ℂ) 1 (unknotIntegral ε)) =
      3 * ε / 8 :=
  UnknotSeries.epsilonWeight_component_one 1 1 one_pos one_pos (fun _ => 1 / 2) _ _ ε hε
    fun d => pbwEquiv_symmetrizedIntegral straightStrand (fun _ => ε) d

/-- Symmetrising the strut between two colours gives the chord between the two strands. -/
theorem pbwEquiv_colouredStrut_zero_one :
    pbwEquiv 2 (colouredStrut ℂ (0 : Colour 2) 1) =
      Kontsevich.stringLinkIntegral.ofFeet
        (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) := by
  have e : pbwEquiv 2 (colouredStrut ℂ (0 : Colour 2) 1) = symmetrization ℂ (List.finRange 2)
      (colourKinds 2) (fun _ => SiteKind.interval) (List.nodup_finRange 2) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht)
      (of ℂ (colourKinds 2) (SmallDiagram.strandChord (0 : Colour 2) 1)) := rfl
  refine e.trans ((lift_of _ _ _ _ _ _ _).trans ?_)
  have hn : ∀ s : Fin 2, (SmallDiagram.strandChord (0 : Fin 2) 1).numLegs s = 1 := by decide
  rw [reorderings_of_numLegs_le_one (h := fun s _ => (hn s).le)]
  simp only [hn, Nat.factorial_one, Nat.cast_one, inv_one, List.map_const', List.prod_replicate,
    one_pow, one_smul, List.map_singleton, List.sum_singleton]
  have hW : Kontsevich.stringLinkIntegral.IsFeetCode
      (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) := by
    refine ⟨by decide, fun i i' h => ?_, by decide⟩
    fin_cases i <;> fin_cases i' <;> simp_all
  rw [Kontsevich.stringLinkIntegral.ofFeet, dif_pos hW]
  refine of_iso (Iso.of_pair (D := Kontsevich.stringLinkIntegral.feetDiagram _ hW)
    (E := SmallDiagram.strandChord (0 : Fin 2) 1)
    { toFun := fun v : Fin 0 => v.elim0
      invFun := fun v : Empty => v.elim
      left_inv := fun v : Fin 0 => v.elim0
      right_inv := fun v : Empty => v.elim }
    ({ toFun := fun q => if q.2 then 1 else 0
       invFun := fun l => (0, l == 1)
       left_inv := by unfold Function.LeftInverse; decide
       right_inv := by unfold Function.RightInverse Function.LeftInverse; decide } :
      Fin 1 × Bool ≃ Fin 2)
    (fun x => ?_) (fun s => ?_))
  · rcases x with ⟨v, _⟩ | l
    · exact Fin.elim0 v
    · obtain ⟨j, b⟩ := l
      obtain rfl : j = 0 := Subsingleton.elim _ _
      cases b <;> rfl
  · exact SiteKind.SameLegs.of_eq _ (by fin_cases s <;> rfl)

/-- A full twist of two strands has in degree one of `σ Ž` minus the mixed strut. -/
theorem component_one_symmetrizedIntegral_fullTwist (ha : Real.sin (2 * Real.pi) = 0) :
    component _ 1 (symmetrizedIntegral (TangleB.twoHelix 1 one_pos (2 * Real.pi) ha) 0) =
      (-1 : ℂ) • colouredStrut ℂ (0 : Colour 2) 1 := by
  refine (pbwEquiv 2).injective ?_
  rw [pbwEquiv_symmetrizedIntegral, (Kontsevich.CheckedStringLinkSanity.component_zero_one _ _).2,
    Kontsevich.CheckedStringLinkSanity.component_integral,
    Kontsevich.StringLinkSanity.term_twoHelix_one, map_smul, pbwEquiv_colouredStrut_zero_one]
  congr 1
  push_cast
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- The quadratic part of `σ Ž` is that of the linking matrix: the full twist of two strands
closes to the Hopf link, and in degree one its series with framings `0` is half the linking matrix
of that link, the matrix for which `preIntegral` integrates, applied to the struts. -/
theorem component_one_fullTwist_eq_matrixOf :
    (TangleB.twoHelix 1 one_pos (2 * Real.pi) Real.sin_two_pi).IsMorse ∧
      (TangleB.twoHelix 1 one_pos (2 * Real.pi) Real.sin_two_pi).ClosesTo Knot.hopfLink ∧
      component _ 1 (symmetrizedIntegral (TangleB.twoHelix 1 one_pos (2 * Real.pi) Real.sin_two_pi)
          fun _ => 0) =
        (2 : ℂ)⁻¹ • ∑ x : Colour 2, ∑ y : Colour 2,
          matrixOf ⟨Knot.hopfLink, fun _ => 0⟩ x y • colouredStrut ℂ x y := by
  refine ⟨TangleB.isMorse_twoHelix 1 one_pos _ _, TangleB.twoHelix_two_pi_closesTo_hopfLink, ?_⟩
  have hcomm : colouredStrut ℂ (1 : Colour 2) 0 = colouredStrut ℂ 0 1 :=
    (colouredOpenAlgebra.of_strandChord_eq_iff ℂ (1 : Colour 2) 0 0 1).mpr (Or.inr ⟨rfl, rfl⟩)
  refine (component_one_symmetrizedIntegral_fullTwist Real.sin_two_pi).trans ?_
  simp only [Fin.sum_univ_two, matrixOf, Matrix.map_apply, Knot.Link.linkingMatrix,
    Knot.IntFramedLink.toSphere]
  simp [Knot.Link.linkingNumber_hopfLink, hcomm]
  module

/-- The straight strand is a Morse string link whose closure is the unknot. -/
theorem straightStrand_closure :
    straightStrand.IsMorse ∧ straightStrand.ClosesTo Knot.unknot :=
  ⟨straightStrand_isMorse, TangleB.StringLinkClosureSanity.straightStrand_closesTo_unknot⟩

/-- The place of the strand and the size of its box are harmless: every vertical strand has the
series of the straight strand. -/
theorem symmetrizedIntegral_verticalStrand (width height : ℝ) (hw : 0 < width) (hh : 0 < height)
    (p : Fin 1 → ℝ) (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) width) (w : ℤ) :
    symmetrizedIntegral (TangleB.verticalStrands width height hw hh p hp hpw) (fun _ => w) =
      symmetrizedIntegral straightStrand fun _ => w := by
  have hZ : Kontsevich.stringLinkIntegral
      (TangleB.verticalStrands width height hw hh p hp hpw) (fun _ => w) =
        Kontsevich.stringLinkIntegral straightStrand fun _ => w := GradedCompletion.ext fun d => by
    exact ((UnknotSeries.component_stringLinkIntegral _ _ d).trans
      (UnknotSeries.term_straight width height hw hh p hp hpw w d)).trans
        ((UnknotSeries.component_stringLinkIntegral straightStrand _ d).trans
          (UnknotSeries.term_straight 1 1 one_pos one_pos (fun _ => 1 / 2) _ _ w d)).symm
  refine GradedCompletion.ext fun d => (pbwEquiv 1).injective ?_
  rw [pbwEquiv_symmetrizedIntegral, pbwEquiv_symmetrizedIntegral,
    Kontsevich.checkedStringLinkIntegral, Kontsevich.checkedStringLinkIntegral, component_mk,
    component_mk]
  simp only [hZ]

/-- The source's notion: on a string link with its closure the prenormalised integral depends on
the string link and the framings alone, closures being isotopic. -/
theorem preIntegral_eq_of_closesTo {T : TangleB m 0}
    {L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : T.ClosesTo L.toLink) (hL' : T.ClosesTo L'.toLink) (hf : L.framing = L'.framing) :
    preIntegral T L = preIntegral T L' := by
  rw [preIntegral, preIntegral, hf]
  refine congrArg₂ gaussianIntegral ?_ rfl
  rw [matrixOf, matrixOf, hf]
  congr 1
  ext i j
  have h := (hL.isotopicB hL').linkingNumber_eq i j
  simp only [Knot.Link.linkingMatrix, Knot.IntFramedLink.toSphere, Matrix.of_apply,
    Knot.Link.sphereLinkingNumber_toSphere, h]

/-- Value on a regular pure tangle: the straight strand closes to the unknot with framing
`ε = ±1`, and its prenormalised integral has in degree one the weight `3 ε / 8`. -/
theorem epsilonWeight_component_one_preIntegral_unknot (ε : ℤ) (hε : (ε : ℂ) * ε = 1) :
    straightStrand.IsMorse ∧
      straightStrand.ClosesTo (⟨Knot.unknot, fun _ => ε⟩ :
        Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1).toLink ∧
      Space.epsilonWeight ℂ Empty.elim (component (Space.degreePart ℂ) 1
        (preIntegral straightStrand
          (⟨Knot.unknot, fun _ => ε⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1))) =
        3 * ε / 8 := by
  refine ⟨straightStrand_isMorse,
    TangleB.StringLinkClosureSanity.straightStrand_closesTo_unknot, ?_⟩
  rw [preIntegral_straightStrand ⟨Knot.unknot, fun _ => ε⟩ rfl]
  exact epsilonWeight_component_one_unknotIntegral ε hε

/-- The unknot with framing `w`. -/
def framedUnknot (w : ℤ) : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨Knot.unknot, fun _ => w⟩

/-- The degree one of the prenormalised integral of the unknot with framing `w ≠ 0` has the weight
`(w ^ 2 + 2) / (8 w)`: the strut that glues the legs has the weight `1 / w`. -/
theorem epsilonWeight_component_one_preIntegral_framedUnknot (w : ℤ) (hw : w ≠ 0) :
    Space.epsilonWeight ℂ Empty.elim (component (Space.degreePart ℂ) 1
      (preIntegral straightStrand (framedUnknot w))) = ((w : ℂ) ^ 2 + 2) / (8 * w) := by
  rw [preIntegral_straightStrand (framedUnknot w) rfl]
  exact UnknotSeries.epsilonWeight_component_one_of_ne_zero 1 1 one_pos one_pos (fun _ => 1 / 2) _ _
    w hw fun d => pbwEquiv_symmetrizedIntegral straightStrand (fun _ => w) d

/-- The degree one of a quotient of series that begin with `1`. -/
theorem component_one_inverse_mul {x y : Space.Completed ℂ} (hx : IsUnit x)
    (hx0 : component (Space.degreePart ℂ) 0 x = 1) (hy0 : component (Space.degreePart ℂ) 0 y = 1) :
    component (Space.degreePart ℂ) 1 (Ring.inverse x * y) =
      component (Space.degreePart ℂ) 1 y - component (Space.degreePart ℂ) 1 x := by
  have h1 := congrArg (component (Space.degreePart ℂ) 1) (Ring.mul_inverse_cancel_left x y hx)
  have h0 := congrArg (component (Space.degreePart ℂ) 0) (Ring.mul_inverse_cancel_left x y hx)
  rw [component_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hx0, one_mul, hy0] at h0
  rw [component_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, hx0, one_mul, zero_add, h0, mul_one] at h1
  exact eq_sub_of_add_eq h1

/-- Surgery on the unknot with framing `p > 0` gives the lens space with first homology of order
`p`. Its Århus integral has in degree one the weight `(p - 1) (p - 2) / (8 p)`, which is `3 / 2`
times the Dedekind sum `s(1, p)`. -/
theorem exists_isValue_framedUnknot (p : ℕ) (hp : 0 < p) :
    ∃ M : BordismB.ClosedOrientedManifold 3,
      Kirby.IsSurgery (framedUnknot p).toSphere M.carrier M.orientation ∧
        IsValue M (integral straightStrand (framedUnknot p)) ∧
        Space.epsilonWeight ℂ Empty.elim (component (Space.degreePart ℂ) 1
          (integral straightStrand (framedUnknot p))) = ((p : ℂ) - 1) * (p - 2) / (8 * p) := by
  obtain ⟨M, hM⟩ := Kirby.exists_closedOrientedManifold_isSurgery (framedUnknot p)
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have h0 : (framedUnknot p).framing 0 ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
  refine ⟨M, hM, ⟨1, framedUnknot p, straightStrand, ?_, hM, straightStrand_isMorse,
    TangleB.StringLinkClosureSanity.straightStrand_closesTo_unknot, rfl⟩, ?_⟩
  · rw [linkingMatrix_fin_one, Matrix.det_diagonal]
    simpa using h0
  · rw [integral_fin_one _ _ h0, show ((framedUnknot p).framing 0).sign = 1 from
      Int.sign_eq_one_of_pos (Int.natCast_pos.mpr hp),
      component_one_inverse_mul (isUnit_unknotIntegral 1).2 (isUnit_unknotIntegral 1).1
        (component_zero_preIntegral _ _), map_sub,
      epsilonWeight_component_one_preIntegral_framedUnknot _ (Int.natCast_ne_zero.mpr hp.ne'),
      epsilonWeight_component_one_unknotIntegral 1 (by norm_num)]
    push_cast
    field_simp
    ring

/-- The Hopf link with framings `0` and `1` is regular: the inverse of its linking matrix has the
linking number off the diagonal, and its prenormalised integral glues the legs through struts
weighted by that inverse. -/
theorem preIntegral_framedHopfLink_regular (T : TangleB 2 0) :
    IsUnit (matrixOf framedHopfLink).det ∧
      ∀ n, component (Space.degreePart ℂ) n (preIntegral T framedHopfLink) =
        Space.vertexProj ℂ Empty (2 * n) (∑ d ∈ Finset.range (4 * n + 1),
          strutPairing (!![(-1 : ℂ), -1; -1, 0] : Matrix (Colour 2) (Colour 2) ℂ)
            (component _ d (gaussianPerturbation
              (!![(0 : ℂ), -1; -1, 1] : Matrix (Colour 2) (Colour 2) ℂ)
              (symmetrizedIntegral T ![0, 1])))) := by
  have hinv : (!![(0 : ℂ), -1; -1, 1] : Matrix (Colour 2) (Colour 2) ℂ)⁻¹ =
      !![(-1 : ℂ), -1; -1, 0] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, fun n => ?_⟩
  · rw [matrixOf_framedHopfLink, isUnit_iff_ne_zero, Matrix.det_fin_two_of]
    norm_num
  · rw [preIntegral_framedHopfLink, component_apply, gaussianIntegral, PowerSeries.coeff_mk, hinv]

/-- Orientation flips of all components: a string link closing to a link that is isotopic to its
reverse closes to that reverse as well, and gives it the same prenormalised integral. -/
theorem preIntegral_reverse {T : TangleB m 0}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hT : T.ClosesTo L.toLink)
    (h : L.toLink.IsotopicB L.toLink.reverse) :
    T.ClosesTo L.toLink.reverse ∧ preIntegral T ⟨L.toLink.reverse, L.framing⟩ = preIntegral T L :=
  ⟨TangleB.StringLinkClosureSanity.closesTo_of_isotopicB h.symm hT,
    preIntegral_eq_of_closesTo (TangleB.StringLinkClosureSanity.closesTo_of_isotopicB h.symm hT)
      hT rfl⟩

/-- Flipping the orientations of the Hopf link does not change the prenormalised integral
computed from the full twist of two strands, which closes to it. -/
theorem preIntegral_hopfLink_reverse (w : Fin 2 → ℤ) :
    preIntegral (TangleB.twoHelix 1 one_pos (2 * Real.pi) Real.sin_two_pi)
        ⟨Knot.hopfLink.reverse, w⟩ =
      preIntegral (TangleB.twoHelix 1 one_pos (2 * Real.pi) Real.sin_two_pi)
        ⟨Knot.hopfLink, w⟩ :=
  (preIntegral_reverse (L := ⟨Knot.hopfLink, w⟩) TangleB.twoHelix_two_pi_closesTo_hopfLink
    Knot.hopfLink_isotopic_reverse).2

/-- Different string links with the same closure: every vertical strand gives the unknot with
framing `ε = ±1` the prenormalised integral whose weight in degree one is `3 ε / 8`. -/
theorem epsilonWeight_component_one_preIntegral_verticalStrand (width height : ℝ) (hw : 0 < width)
    (hh : 0 < height) (p : Fin 1 → ℝ) (hp : Function.Injective p)
    (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) width) (ε : ℤ) (hε : (ε : ℂ) * ε = 1) :
    Space.epsilonWeight ℂ Empty.elim (component (Space.degreePart ℂ) 1
        (preIntegral (TangleB.verticalStrands width height hw hh p hp hpw)
          (⟨Knot.unknot, fun _ => ε⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1))) =
      3 * ε / 8 := by
  refine (congrArg (fun G => Space.epsilonWeight ℂ Empty.elim (component (Space.degreePart ℂ) 1
    (gaussianIntegral (matrixOf (⟨Knot.unknot, fun _ => ε⟩ :
      Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)) G)))
    (symmetrizedIntegral_verticalStrand width height hw hh p hp hpw ε)).trans ?_
  exact (epsilonWeight_component_one_preIntegral_unknot ε hε).2.2

/-- Orientation flips: when flipping the component `s` changes the signs in its row and column of
the linking matrix and `σ Ž` by the substitution `x ↦ -x` of that colour, the prenormalised
integrals agree. -/
theorem preIntegral_flip {T T' : TangleB m 0}
    {L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (s : Colour m)
    (hM : matrixOf L' = Matrix.diagonal (colourFactor s (-1)) * matrixOf L *
      Matrix.diagonal (colourFactor s (-1)))
    (hZ : symmetrizedIntegral T' L'.framing = GradedCompletion.map (colourScale s (-1))
      (colourScale_mem_degreePart s (-1)) (symmetrizedIntegral T L.framing)) :
    preIntegral T' L' = preIntegral T L := by
  rw [preIntegral, preIntegral, hM, hZ, gaussianIntegral_colourScale_neg_one]

/-- On one strand the flip leaves the linking matrix as it is, so the prenormalised integral is
also the integral of the flipped series `σ Ž`, for every string link and framed knot. -/
theorem preIntegral_flip_one (T : TangleB 1 0)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    gaussianIntegral (matrixOf L) (GradedCompletion.map (colourScale 0 (-1))
      (colourScale_mem_degreePart 0 (-1)) (symmetrizedIntegral T L.framing)) = preIntegral T L := by
  have hM : matrixOf L = Matrix.diagonal (colourFactor (0 : Colour 1) (-1)) * matrixOf L *
      Matrix.diagonal (colourFactor (0 : Colour 1) (-1)) := by
    ext i j
    simp [colourFactor, Subsingleton.elim i 0, Subsingleton.elim j 0]
  conv_lhs => rw [hM]
  exact gaussianIntegral_colourScale_neg_one _ _ _

/-- The symmetrised series of the straight strand with any framing `w` is, in every degree, the
exponential of `w / 2` times the strut times diagrams without strut components. -/
theorem isGaussian_symmetrizedIntegral_straightStrand (w : ℤ) :
    IsGaussian (Matrix.of fun _ _ : Colour 1 => (w : ℂ))
      (symmetrizedIntegral straightStrand fun _ => w) :=
  UnknotSeries.isGaussian_straight 1 1 one_pos one_pos (fun _ => 1 / 2) _ _ w
    fun d => pbwEquiv_symmetrizedIntegral straightStrand (fun _ => w) d

/-- In degree two the closed weight of the series of the straight strand with framing `±1` is
`2`: the copies of `ν` add `1 / 2` to the weight of the square of the chord. -/
theorem closedWeight_component_two_symmetrizedIntegral (w : ℤ) (hw : (w : ℂ) * w = 1) :
    UnknotDegreeOne.closedWeight (pbwEquiv 1 (component _ 2
      (symmetrizedIntegral straightStrand fun _ => w))) = 2 := by
  rw [pbwEquiv_symmetrizedIntegral]
  refine (UnknotSeries.closedWeight_checked_two 1 1 one_pos one_pos (fun _ => 1 / 2) _ _ w).trans ?_
  linear_combination (3 / 2 : ℂ) * hw

/-- Degree two is not made of struts alone: the series has there, besides the square `s ^ 2 / 8`
of its degree one, diagrams with trivalent vertices. -/
theorem component_two_symmetrizedIntegral_ne_struts (w : ℤ) (hw : (w : ℂ) * w = 1) :
    component _ 2 (symmetrizedIntegral straightStrand fun _ => w) ≠
      (8 : ℂ)⁻¹ • (colouredStrut ℂ (0 : Colour 1) 0 * colouredStrut ℂ 0 0) := fun h => by
  have h2 := closedWeight_component_two_symmetrizedIntegral w hw
  rw [h, map_smul, map_smul] at h2
  have h3 := UnknotSeries.closedWeight_pbw_strut_sq
  rw [show pbwEquiv 1 (colouredStrut ℂ (0 : Colour 1) 0 * colouredStrut ℂ 0 0) =
    UnknotDegreeOne.pbw (colouredStrut ℂ (0 : Colour 1) 0 * colouredStrut ℂ 0 0) from rfl, h3] at h2
  norm_num at h2

/-- Flipping a component is the substitution `x ↦ -x`, here in degree one for the string links
of the two Hopf links: the substitution carries the full twist to the opposite twist. -/
theorem colourScale_component_one_fullTwist (ha : Real.sin (2 * Real.pi) = 0)
    (ha' : Real.sin (-(2 * Real.pi)) = 0) :
    colourScale (1 : Colour 2) (-1) (component _ 1
        (symmetrizedIntegral (TangleB.twoHelix 1 one_pos (2 * Real.pi) ha) 0)) =
      component _ 1 (symmetrizedIntegral (TangleB.twoHelix 1 one_pos (-(2 * Real.pi)) ha') 0) := by
  have hr : component _ 1
      (symmetrizedIntegral (TangleB.twoHelix 1 one_pos (-(2 * Real.pi)) ha') 0) =
        (1 : ℂ) • colouredStrut ℂ (0 : Colour 2) 1 := by
    refine (pbwEquiv 2).injective ?_
    rw [pbwEquiv_symmetrizedIntegral, (Kontsevich.CheckedStringLinkSanity.component_zero_one _ _).2,
      Kontsevich.CheckedStringLinkSanity.component_integral,
      Kontsevich.StringLinkSanity.term_twoHelix_one, map_smul, pbwEquiv_colouredStrut_zero_one]
    congr 1
    push_cast
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  have hn : (SmallDiagram.strandChord (0 : Fin 2) 1).numLegs 1 = 1 := by decide
  rw [component_one_symmetrizedIntegral_fullTwist, hr, map_smul, colouredStrut, colourScale_of, hn,
    pow_one, smul_smul, neg_one_mul, neg_neg]

end IntegralSanity

end Aarhus

end
