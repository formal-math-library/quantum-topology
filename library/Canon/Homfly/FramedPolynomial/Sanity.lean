/-
Tests for the framed Homfly polynomial as the coefficient on the empty link.
-/
import Canon.Homfly.FramedPolynomial
import Canon.Homfly.Specialisation
import Canon.Lemmas.Checks.Homfly.DiagramValue
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Homfly.Annulus.LoopTangle
import Canon.Lemmas.Homfly.AugmentationForm
import Canon.Lemmas.Homfly.EmptinessForm
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.Satellite.CoreValue
import Canon.Lemmas.FurtherNotions.FramedHomfly.Exists
import Canon.LinkPoly.FramedHomfly

/-!
# Tests for the framed Homfly polynomial of three-space

For an invertible `z` the skein is free of rank one on the empty link, and there is exactly one
form: the power of `x v⁻¹` given by the writhe times the value of the link without framing. It is
the framed Homfly polynomial of diagrams, satisfies the two local relations and is
`(v⁻¹ - v) / z` on the flat circle, and its substitution gives `X_N`. Non-examples: the zero form,
and every form when `x = v = 1` and `z = 0`, the skein not being a line then.
-/

namespace Homfly.FramedPolynomialSanity

noncomputable section

open Set Skein

variable {R : Type*} [CommRing R] {x v : Rˣ} {z : R}
  {X : ClosedSkein (univ : Set ℂ) x v z →ₗ[R] R}

/-- There is at most one such form. -/
theorem form_unique {X' : ClosedSkein (univ : Set ℂ) x v z →ₗ[R] R}
    (h : IsFramedHomflyPolynomial x v z X) (h' : IsFramedHomflyPolynomial x v z X') : X = X' :=
  LinearMap.ext fun a => by
    conv_rhs => rw [← h.2 a, map_smul, h'.1, smul_eq_mul, mul_one]

/-- For an invertible `z` the skein of three-space is free of rank one, with the empty link as
basis. -/
theorem exists_basis (x v : Rˣ) (hz : IsUnit z) :
    ∃ b : Module.Basis Unit R (ClosedSkein (univ : Set ℂ) x v z),
      b () = ClosedSkein.mk x v z (ClosedLink.empty univ) :=
  (FurtherNotions.FramedHomfly.exists_basis x v hz).imp fun _ h => h.1

/-- For an invertible `z` there is exactly one such form. -/
theorem existsUnique_form (x v : Rˣ) (hz : IsUnit z) : ∃! X, IsFramedHomflyPolynomial x v z X :=
  FurtherNotions.FramedHomfly.existsUnique_isFramedHomflyPolynomial x v hz

/-- For an invertible `z` the form exists. -/
theorem exists_form (x v : Rˣ) (hz : IsUnit z) : ∃ X, IsFramedHomflyPolynomial x v z X :=
  (existsUnique_form x v hz).exists

/-- It is the linear form that takes a framed link to `(x v⁻¹)` to the writhe times the value of
the link without its framing. -/
theorem form_iff_eq_planeValue (hz : IsUnit z) :
    IsFramedHomflyPolynomial x v z X ↔ X = planeValue x v hz :=
  have h := FurtherNotions.FramedHomfly.isFramedHomflyPolynomial_planeValue x v hz
  ⟨fun hX => form_unique hX h, fun hX => hX ▸ h⟩

/-- Whatever `z` is, the form exists exactly when the empty link is a basis of the skein. -/
theorem exists_form_iff : (∃ X, IsFramedHomflyPolynomial x v z X) ↔
    ∃ b : Module.Basis Unit R (ClosedSkein (univ : Set ℂ) x v z),
      b () = ClosedSkein.mk x v z (ClosedLink.empty univ) :=
  FurtherNotions.FramedHomfly.exists_isFramedHomflyPolynomial_iff x v

/-- On a framed link it is `(x v⁻¹)` to the writhe, times the value of the link without its
framing. -/
theorem apply_mk (h : IsFramedHomflyPolynomial x v z X) (hz : IsUnit z)
    (L : ClosedLink (univ : Set ℂ)) :
    X (ClosedSkein.mk x v z L) =
      (((x * v⁻¹) ^ L.1.writhe : Rˣ) : R) * linkValue v hz L.2.link := by
  have := congrArg (planeValue x v hz) (h.2 (ClosedSkein.mk x v z L))
  rw [map_smul, planeValue_empty, planeValue_mk, smul_eq_mul, mul_one] at this
  exact this

/-- On a link with vertical field it is the framed HOMFLY polynomial of every code of its diagram
`D`: the power of `x v⁻¹` given by the sum of the signs of the crossings, times the HOMFLY
polynomial. -/
theorem apply_mk_eq_isFramedHomfly {y : Rˣ} {Y : (Σ D : Diagram.PD, D.Orientation) → R}
    {X : ClosedSkein (univ : Set ℂ) x v (y : R) →ₗ[R] R} (h : IsFramedHomflyPolynomial x v y X)
    (hY : LinkPoly.IsFramedHomfly x v y Y) {k : ℕ}
    {c : Fin (k + 1) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : IsSurfaceTangle (univ : Set ℂ) ∅ ∅
      ⟨0, k + 1, Fin.elim0, fun j => (c j, fun _ => vertical)⟩)
    {D : Diagram.PlaneDiagram (k + 1)} (hD : D.IsProjectionOf hc.link)
    {P : Diagram.PD} {o : P.Orientation} (hP : P.Presents o D) :
    X (ClosedSkein.mk x v y ⟨_, hc⟩) = Y ⟨P, o⟩ := by
  obtain ⟨p, hp, -, hY⟩ := hY
  obtain ⟨q, hq, hqp⟩ := exists_isHomflyPolynomial_of_isHomflyPT y.isUnit.isRegular.left hp
  have hpos : P.numCrossings + P.loops ≠ 0 := fun h0 => by
    have hcr : D.crossings = ∅ := by
      have h1 := hP.numCrossings_eq
      rw [show P.numCrossings = 0 by omega, Diagram.PlaneDiagram.crossingNumber] at h1
      exact (Set.ncard_eq_zero D.finite_crossings).1 h1.symm
    have hl := hP.loops_eq
    rw [hcr, Nat.card_congr (Equiv.subtypeUnivEquiv fun i t => notMem_empty _), Nat.card_fin] at hl
    omega
  rw [Checks.HomflyPlane.apply_eq_writhe_smul_homfly h y.isUnit hq hc hD
      (AnnulusLoop.isotopic_of_points_eq _ _ rfl), hY P o hpos,
    hP.writhe_eq, hqp k _ ⟨P, o⟩ ⟨_, .refl _, hP.isDiagramOf hD⟩, IsUnit.unit_of_val_units]
  ring

/-- A positive curl multiplies it by `x v⁻¹`. -/
theorem apply_curl (h : IsFramedHomflyPolynomial x v z X) (hz : IsUnit z)
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ) {T T' : ClosedLink (univ : Set ℂ)}
    (hT : ShowsPicture φ (twistedStrand 1) T) (hT' : ShowsPicture φ (twistedStrand 0) T')
    (ha : AgreeOff φ T T') :
    X (ClosedSkein.mk x v z T) =
      (x : R) * (↑v⁻¹ : R) * X (ClosedSkein.mk x v z T') := by
  rw [apply_mk h hz, apply_mk h hz]
  exact planeInvariant_twistedStrand x v hz hφ hT hT' ha

/-- At a crossing it satisfies `x⁻¹ X(L₊) - x X(L₋) = z X(L₀)`. -/
theorem apply_crossing (h : IsFramedHomflyPolynomial x v z X) (hz : IsUnit z)
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    {Tp Tm T₀ : ClosedLink (univ : Set ℂ)} (hp : ShowsPicture φ positiveCrossing Tp)
    (hm : ShowsPicture φ negativeCrossing Tm) (h₀ : ShowsPicture φ orientedSmoothing T₀)
    (ham : AgreeOff φ Tp Tm) (ha₀ : AgreeOff φ Tp T₀) :
    (↑x⁻¹ : R) * X (ClosedSkein.mk x v z Tp) - (x : R) * X (ClosedSkein.mk x v z Tm) =
      z * X (ClosedSkein.mk x v z T₀) := by
  rw [apply_mk h hz, apply_mk h hz, apply_mk h hz]
  exact planeInvariant_skein x v hz hφ hp hm h₀ ham ha₀

/-- The flat circle has the value `(v⁻¹ - v) / z`, in the form without division. -/
theorem z_mul_apply_circle (h : IsFramedHomflyPolynomial x v z X)
    (O : ClosedLink (univ : Set ℂ)) (hO : O.1.points = trivialCircle) :
    z * X (ClosedSkein.mk x v z O) = (↑v⁻¹ : R) - v := by
  have := congrArg X (z_smul_mk_eq_of_points_eq x v z O hO)
  rw [map_smul, map_smul, h.1, smul_eq_mul, smul_eq_mul, mul_one] at this
  exact this

/-- The substitution at rank `N` is made on this coefficient. -/
theorem isSpecialised_iff {F : Type*} [Field F] {x v s : Fˣ}
    {X : ClosedSkein (univ : Set ℂ) x v ((s : F) - ((s⁻¹ : Fˣ) : F)) →ₗ[F] F}
    (h : IsFramedHomflyPolynomial x v _ X) (N : ℕ)
    (a : ClosedSkein (univ : Set ℂ) x v ((s : F) - ((s⁻¹ : Fˣ) : F))) (y : RatFunc ℚ) :
    IsSpecialisedFramedHomfly x v s N a y ↔ AlgebraicIndependent ℤ ![(x : F), v, s] ∧
      ∃ p q : MvPolynomial (Fin 3) ℤ, rankSubstitution N q ≠ 0 ∧
        X a * MvPolynomial.aeval ![(x : F), v, s] q = MvPolynomial.aeval ![(x : F), v, s] p ∧
        rankSubstitution N p / rankSubstitution N q = y := by
  constructor
  · rintro ⟨hi, c, p, q, hq, rfl, hc, hy⟩
    exact ⟨hi, p, q, hq, by rwa [map_smul, h.1, smul_eq_mul, mul_one], hy⟩
  · rintro ⟨hi, p, q, hq, hc, hy⟩
    exact ⟨hi, X a, p, q, hq, (h.2 a).symm, hc, hy⟩

/-- Non-example: the zero form. -/
theorem not_form_zero [Nontrivial R] : ¬ IsFramedHomflyPolynomial x v z 0 := fun h =>
  zero_ne_one h.1

/-- Example: the form at `x = v = 1`, `z = 2` over the rationals. -/
theorem exists_form_rat : ∃ X, IsFramedHomflyPolynomial (1 : ℚˣ) (1 : ℚˣ) (2 : ℚ) X :=
  exists_form 1 1 (by norm_num)

/-- Non-example: at `x = v = 1`, `z = 0` there is no such form. -/
theorem not_exists_form_z_zero :
    ¬ ∃ X, IsFramedHomflyPolynomial (1 : ℚˣ) (1 : ℚˣ) (0 : ℚ) X := by
  rintro ⟨X, h1, h2⟩
  obtain ⟨φ, hφ⟩ := exists_emptinessForm (1 : ℚˣ) 1 (0 : ℚ) univ inv_one
  obtain ⟨ψ, hψ⟩ := exists_augmentationForm (1 : ℚˣ) 1 (0 : ℚ) univ rfl (by simp)
  let O : ClosedLink (univ : Set ℂ) := ⟨PlaneCircle.circle, PlaneCircle.isSurfaceTangle_circle⟩
  have hO : O.1.points ≠ ∅ := fun e => by
    rw [PlaneCircle.points_circle] at e
    have hq : (Knot.unknot 0 0, (1 : ℝ) • deriv (Knot.unknot 0) 0,
        (1 : ℝ) • vertical + (0 : ℝ) • deriv (Knot.unknot 0) 0) ∈
        framedPointsOn (Knot.unknot 0) (fun _ => vertical) univ :=
      ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩
    rw [e] at hq
    exact hq
  have he : (ClosedLink.empty (univ : Set ℂ)).1.points = ∅ := by
    simp [ClosedLink.empty, FramedCurves.points]
  have e1 := congrArg φ (h2 (ClosedSkein.mk 1 1 0 O))
  have e2 := congrArg ψ (h2 (ClosedSkein.mk 1 1 0 O))
  rw [map_smul, hφ, hφ, if_pos he, if_neg hO, smul_eq_mul, mul_one] at e1
  rw [map_smul, hψ, hψ, smul_eq_mul, mul_one, e1] at e2
  exact zero_ne_one e2

end

end Homfly.FramedPolynomialSanity
