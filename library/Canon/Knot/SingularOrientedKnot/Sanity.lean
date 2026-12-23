/-
Tests for singular oriented knots with oriented double points.
-/
import Canon.Knot.SingularOrientedKnot
import Canon.Lemmas.Knot.SingularOrientedKnot
import Canon.Lemmas.Knot.SingularKnotCircle
import Canon.Lemmas.Knot.SingularKnotExamples
import Canon.Lemmas.Knot.SingularLinkTranslate
import Canon.Lemmas.Knot.TwoDoublePoints
import Canon.Manifold.Orientation.Euclidean

/-!
# Tests for `Knot.SingularOrientedKnotClass`

Ambient isotopy of singular oriented knots is an equivalence relation, so two of them are the
same element of `K^sg` exactly when an ambient isotopy carries the one to the other; the number
of double points is an invariant; the starting point on the circle, the numbering of the double
points and the order of the two preimages of a double point do not matter; a translation of a
vector space is an ambient isotopy.

In an oriented manifold the orientations of the balls are those of the manifold, so that a
singular oriented knot is a singular knot and nothing more; in `ℝ³` with its standard
orientation they are the orientation of the standard basis.  Without an orientation they are a
choice that an ambient isotopy of a vector space cannot change: the figure-eight curve with the
two orientations of the ball at its double point gives two different elements.  A curve with two
double points and the figure-eight curve are different elements.

A singular oriented knot without double points is an oriented knot.  In `ℝ³` the curves of
singular oriented knots are the immersions of the circle with only double points of
`Knot.HasOnlyDoublePoints`; the circle run through twice and the astroid are not among them.
-/

namespace Knot.SingularOrientedKnotSanity

open scoped Manifold ContDiff

open Module Knot

/-! ### Ambient isotopy -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Option (Manifold.Orientation I M)}

/-- Ambient isotopy of singular oriented knots is an equivalence relation. -/
theorem ambientIsotopic_equivalence :
    Equivalence (SingularOrientedKnot.AmbientIsotopic (I := I) (M := M) (o := o)) :=
  SingularOrientedKnot.ambientIsotopic_equivalence

/-- Two singular oriented knots are the same element of `K^sg` exactly when an ambient isotopy
of the manifold carries the one to the other, with the orientations of the balls. -/
theorem mk_eq_mk_iff (K K' : SingularOrientedKnot I M o) :
    SingularOrientedKnotClass.mk K = SingularOrientedKnotClass.mk K' ↔ K.AmbientIsotopic K' :=
  SingularOrientedKnotClass.mk_eq_mk_iff

/-- Every element of `K^sg` is the class of an immersed circle with orientations of the balls at
its double points. -/
theorem exists_mk_eq (c : SingularOrientedKnotClass I M o) :
    ∃ K : SingularOrientedKnot I M o, SingularOrientedKnotClass.mk K = c :=
  SingularOrientedKnotClass.mk_surjective c

/-- The number of double points is an invariant of a singular oriented knot. -/
theorem numDoublePoints_eq_of_mk_eq {K K' : SingularOrientedKnot I M o}
    (h : SingularOrientedKnotClass.mk K = SingularOrientedKnotClass.mk K') :
    K.numDoublePoints = K'.numDoublePoints :=
  (SingularOrientedKnotClass.mk_eq_mk_iff.1 h).numDoublePoints_eq

/-- The element of `K^sg` depends only on the oriented curve and on the orientations at its
double points: two representatives whose curves differ by a shift of the parameter, with the same
orientation wherever a double point of the one is a double point of the other, are the same
element.  So the starting point on the circle, the numbering of the double points and the order
of the two preimages of a double point are not part of a singular oriented knot. -/
theorem mk_eq_mk_of_shift {K K' : SingularOrientedKnot I M o} (c : ℝ)
    (h : ∀ t, K'.toSingularLink 0 t = K.toSingularLink 0 (t + c))
    (hρ : ∀ j j', K.toSingularLink.doublePoint j = K'.toSingularLink.doublePoint j' →
      K'.ballOrientation j' = K.ballOrientation j) :
    SingularOrientedKnotClass.mk K = SingularOrientedKnotClass.mk K' :=
  SingularOrientedKnotClass.mk_eq_mk_iff.2 (SingularOrientedKnot.ambientIsotopic_of_shift c h hρ)

/-! ### Oriented manifolds -/

/-- In an oriented manifold the orientations of the balls are no choice: a singular oriented
knot is determined by its immersed circle with its double points, and every immersed circle with
only double points is one. -/
theorem forget_bijective_of_oriented (o' : Manifold.Orientation I M) :
    Function.Bijective fun K : SingularOrientedKnot I M (some o') =>
      (⟨K.numDoublePoints, K.toSingularLink⟩ : Σ k, MarkedSingularLink I M 1 k) :=
  SingularOrientedKnot.forget_bijective o'

/-! ### Knots -/

/-- A singular oriented knot has no double point exactly when its curve is injective on the
circle: then it is an oriented knot. -/
theorem numDoublePoints_eq_zero_iff (K : SingularOrientedKnot I M o) :
    K.numDoublePoints = 0 ↔ ∀ s t : ℝ, K.toSingularLink 0 s = K.toSingularLink 0 t →
      ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  rw [← MarkedSingularLink.forall_sameParam_iff_eq_zero K.toSingularLink]
  constructor
  · intro h s t hst
    exact (h (0, s) (0, t) hst).2
  · intro h p q hpq
    obtain ⟨i, s⟩ := p
    obtain ⟨i', t⟩ := q
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : i' = 0 := Subsingleton.elim _ _
    exact ⟨rfl, h s t hpq⟩

/-- In a manifold without boundary every oriented knot is a singular oriented knot without double points, with no further
datum. -/
theorem exists_of_link [BoundarylessManifold I M] (L : Link I M 1) :
    ∃ K : SingularOrientedKnot I M o, K.numDoublePoints = 0 ∧ ∀ t, K.toSingularLink 0 t = L 0 t :=
  ⟨⟨0, MarkedSingularLink.ofLink L, fun j => j.elim0, fun _ _ j => j.elim0⟩, rfl, fun _ => rfl⟩

end General

/-! ### Vector spaces -/

section VectorSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A translate of a singular oriented knot of a vector space, with the same orientations of
the balls, is the same element of `K^sg`: the translations `x ↦ x + u v`, `0 ≤ u ≤ 1`, form an
ambient isotopy. -/
theorem mk_translate_eq {k : ℕ} (K : MarkedSingularLink 𝓘(ℝ, F) F 1 k) (v : F)
    (ρ : Fin k → Orientation ℝ F (Fin (finrank ℝ F))) :
    SingularOrientedKnotClass.mk (⟨k, K.translate v, fun j => ρ j,
        fun _ h => (Option.not_mem_none _ h).elim⟩ : SingularOrientedKnot 𝓘(ℝ, F) F none) =
      SingularOrientedKnotClass.mk ⟨k, K, fun j => ρ j,
        fun _ h => (Option.not_mem_none _ h).elim⟩ :=
  (SingularOrientedKnotClass.mk_eq_mk_iff.2
    (SingularOrientedKnot.ambientIsotopic_of_translate v (fun _ => rfl) fun j j' hjj' => by
      obtain rfl : j = j' := K.doublePoint_injective (add_right_cancel hjj')
      rfl)).symm

/-- An ambient isotopy of a finite-dimensional vector space does not change the orientations of
the balls: if two singular oriented knots are the same element of `K^sg`, their double points
correspond to each other with equal orientations. -/
theorem exists_bijective_ballOrientation_eq_of_mk_eq [FiniteDimensional ℝ F]
    {o : Option (Manifold.Orientation 𝓘(ℝ, F) F)} {K K' : SingularOrientedKnot 𝓘(ℝ, F) F o}
    (h : SingularOrientedKnotClass.mk K = SingularOrientedKnotClass.mk K') :
    ∃ g : Fin K.numDoublePoints → Fin K'.numDoublePoints, Function.Bijective g ∧
      ∀ j, K'.ballOrientation (g j) = K.ballOrientation j :=
  (SingularOrientedKnotClass.mk_eq_mk_iff.1 h).exists_bijective_ballOrientation_eq

end VectorSpace

/-! ### Singular oriented knots of `ℝ³` -/

section Space

/-- Example: the figure-eight curve `t ↦ (sin t, sin t cos t, 0)` of `ℝ³`, taken without an
orientation of `ℝ³`, with an orientation of the ball at its double point.  The two orientations
of the ball give two different singular oriented knots. -/
theorem mk_lemniscate_eq_iff
    (ρ ρ' : Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) :
    SingularOrientedKnotClass.mk (⟨1, lemniscateKnot, fun _ => ρ,
        fun _ h => (Option.not_mem_none _ h).elim⟩ :
        SingularOrientedKnot (𝓡 3) (EuclideanSpace ℝ (Fin 3)) none) =
      SingularOrientedKnotClass.mk ⟨1, lemniscateKnot, fun _ => ρ',
        fun _ h => (Option.not_mem_none _ h).elim⟩ ↔ ρ = ρ' := by
  constructor
  · intro h
    obtain ⟨g, -, hg⟩ := exists_bijective_ballOrientation_eq_of_mk_eq h
    exact (hg 0).symm
  · rintro rfl
    rfl

/-- Example: a plane curve with two double points, `(1, 0, 0)` and `(-1, 0, 0)`, with
orientations of the balls at them, and the figure-eight curve are different singular oriented
knots of `ℝ³`. -/
theorem mk_parallelPair_ne_mk_lemniscate
    (ρ : Fin 2 → Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))))
    (ρ' : Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) :
    SingularOrientedKnotClass.mk (⟨2, parallelPairKnot, fun j => ρ j,
        fun _ h => (Option.not_mem_none _ h).elim⟩ :
        SingularOrientedKnot (𝓡 3) (EuclideanSpace ℝ (Fin 3)) none) ≠
      SingularOrientedKnotClass.mk ⟨1, lemniscateKnot, fun _ => ρ',
        fun _ h => (Option.not_mem_none _ h).elim⟩ :=
  fun h => absurd (numDoublePoints_eq_of_mk_eq h) (Nat.succ_ne_self 1)

/-- For the curve with two double points, reversing the orientation of one of the two balls
gives a different singular oriented knot. -/
theorem mk_parallelPair_ne
    (ρ : Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) :
    SingularOrientedKnotClass.mk (⟨2, parallelPairKnot, fun _ => ρ,
        fun _ h => (Option.not_mem_none _ h).elim⟩ :
        SingularOrientedKnot (𝓡 3) (EuclideanSpace ℝ (Fin 3)) none) ≠
      SingularOrientedKnotClass.mk ⟨2, parallelPairKnot, fun j => if j = 0 then ρ else -ρ,
        fun _ h => (Option.not_mem_none _ h).elim⟩ := by
  intro h
  obtain ⟨g, hg, hρ⟩ := exists_bijective_ballOrientation_eq_of_mk_eq h
  obtain ⟨j, hj⟩ := hg.2 1
  have h1 := hρ j
  rw [hj] at h1
  exact Module.Ray.ne_neg_self ρ h1.symm

/-- Value: in `ℝ³` with its standard orientation, the orientation of the ball at every double
point of a singular oriented knot is the orientation of the standard basis `e₀, e₁, e₂`. -/
theorem ballOrientation_eq_standard
    (K : SingularOrientedKnot (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (some (Manifold.Orientation.euclidean 3)))
    (j : Fin K.numDoublePoints) :
    K.ballOrientation j = ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation := by
  rw [K.compatible _ (Option.mem_some_self _) j, Basis.orientation_reindex]
  rfl

/-- Example: the figure-eight curve is a singular oriented knot of `ℝ³` with its standard
orientation, with one double point. -/
theorem exists_lemniscate_of_oriented :
    ∃ K : SingularOrientedKnot (𝓡 3) (EuclideanSpace ℝ (Fin 3))
        (some (Manifold.Orientation.euclidean 3)),
      K.numDoublePoints = 1 ∧ ∀ t, K.toSingularLink 0 t = lemniscateCurve t :=
  ⟨⟨1, lemniscateKnot, fun j => (Manifold.Orientation.euclidean 3).toFun _, fun o' ho j => by
    obtain rfl := Option.mem_some_iff.1 ho
    rfl⟩, rfl, fun _ => rfl⟩

/-- In `ℝ³` with its standard orientation the orientations of the balls are no datum: two
singular oriented knots with the same curve are the same element of `K^sg`.  Without the
orientation of `ℝ³` this fails, by `mk_lemniscate_eq_iff`. -/
theorem mk_eq_mk_of_oriented
    {K K' : SingularOrientedKnot (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (some (Manifold.Orientation.euclidean 3))}
    (h : ∀ t, K'.toSingularLink 0 t = K.toSingularLink 0 t) :
    SingularOrientedKnotClass.mk K = SingularOrientedKnotClass.mk K' :=
  mk_eq_mk_of_shift 0 (fun t => by rw [h, add_zero]) fun j j' _ =>
    (ballOrientation_eq_standard K' j').trans (ballOrientation_eq_standard K j).symm

/-- Example: in `ℝ³` with its standard orientation the figure-eight curve is one element of
`K^sg`: it has a representative with that curve and one double point, where the ball carries
the orientation of the standard basis `e₀, e₁, e₂`, and every singular oriented knot with that
curve represents it. -/
theorem exists_mk_eq_lemniscate_of_oriented :
    ∃ c : SingularOrientedKnotClass (𝓡 3) (EuclideanSpace ℝ (Fin 3))
        (some (Manifold.Orientation.euclidean 3)),
      (∃ K, SingularOrientedKnotClass.mk K = c ∧ K.numDoublePoints = 1 ∧
        (∀ t, K.toSingularLink 0 t = lemniscateCurve t) ∧
        ∀ j, K.ballOrientation j = ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation) ∧
      ∀ K : SingularOrientedKnot (𝓡 3) (EuclideanSpace ℝ (Fin 3))
          (some (Manifold.Orientation.euclidean 3)),
        (∀ t, K.toSingularLink 0 t = lemniscateCurve t) → SingularOrientedKnotClass.mk K = c := by
  obtain ⟨K, hK, hc⟩ := exists_lemniscate_of_oriented
  exact ⟨SingularOrientedKnotClass.mk K, ⟨K, rfl, hK, hc, ballOrientation_eq_standard K⟩,
    fun K' hK' => (mk_eq_mk_of_oriented fun t => (hK' t).trans (hc t).symm).symm⟩

variable {o : Option (Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}

/-- The curves of the singular oriented knots of `ℝ³`, oriented or not, are the immersions of
the circle whose only singularities are double points: a smooth map `f` of the circle to `ℝ³`
has only double points exactly when `t ↦ f (exp (i t))` is the curve of a singular oriented
knot. -/
theorem hasOnlyDoublePoints_iff_exists {f : Circle → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff (𝓡 1) (𝓡 3) ∞ f) :
    HasOnlyDoublePoints f ↔
      ∃ K : SingularOrientedKnot (𝓡 3) (EuclideanSpace ℝ (Fin 3)) o,
        ∀ t, K.toSingularLink 0 t = f (Circle.exp t) := by
  rw [hasOnlyDoublePoints_iff_exists_singularLink hf]
  constructor
  · rintro ⟨k, K, hK⟩
    obtain ⟨K', hK'⟩ := SingularOrientedKnot.exists_toSingularLink_eq o K
    exact ⟨K', fun t => (hK' t).trans (hK t)⟩
  · rintro ⟨K, hK⟩
    exact ⟨K.numDoublePoints, K.toSingularLink, hK⟩

/-- Non-example: the circle run through twice is not the curve of a singular oriented knot: at
the parameters `0` and `π` it passes through one point with the same velocity. -/
theorem not_exists_doubledCircle :
    ¬ ∃ K : SingularOrientedKnot (𝓡 3) (EuclideanSpace ℝ (Fin 3)) o,
      ∀ t, K.toSingularLink 0 t = doubledCircleCurve t := by
  rintro ⟨K, hK⟩
  have hK' : K.toSingularLink 0 = doubledCircleCurve := funext hK
  have h := K.toSingularLink.linearIndependent_velocity_of_eq (p := (0, 0)) (q := (0, Real.pi))
    (by rw [hK, hK]; exact doubledCircleCurve_zero_eq_pi) fun h => not_exists_zero_sub_pi h.2
  simp only [velocity_eq_deriv, hK', deriv_doubledCircleCurve_zero_eq_pi] at h
  have h01 := h.injective (a₁ := 0) (a₂ := 1) rfl
  exact absurd h01 (by decide)

/-- Non-example: the astroid `t ↦ (cos³ t, sin³ t, 0)` is not the curve of a singular oriented
knot: it is not an immersion, its velocity vanishes at the parameter `0`. -/
theorem not_exists_astroid :
    ¬ ∃ K : SingularOrientedKnot (𝓡 3) (EuclideanSpace ℝ (Fin 3)) o,
      ∀ t, K.toSingularLink 0 t = astroidCurve t := by
  rintro ⟨K, hK⟩
  have hK' : K.toSingularLink 0 = astroidCurve := funext hK
  have h := K.toSingularLink.deriv_ne_zero 0 0
  rw [hK'] at h
  exact h deriv_astroidCurve_zero

/-- Non-example: no element of `K^sg` of `ℝ³` is represented by the circle run through
twice. -/
theorem not_exists_mk_eq_doubledCircle
    (c : SingularOrientedKnotClass (𝓡 3) (EuclideanSpace ℝ (Fin 3)) o) :
    ¬ ∃ K, SingularOrientedKnotClass.mk K = c ∧
      ∀ t, K.toSingularLink 0 t = doubledCircleCurve t :=
  fun ⟨K, _, hK⟩ => not_exists_doubledCircle ⟨K, hK⟩

/-- Non-example: no element of `K^sg` of `ℝ³` is represented by the astroid
`t ↦ (cos³ t, sin³ t, 0)`. -/
theorem not_exists_mk_eq_astroid
    (c : SingularOrientedKnotClass (𝓡 3) (EuclideanSpace ℝ (Fin 3)) o) :
    ¬ ∃ K, SingularOrientedKnotClass.mk K = c ∧ ∀ t, K.toSingularLink 0 t = astroidCurve t :=
  fun ⟨K, _, hK⟩ => not_exists_astroid ⟨K, hK⟩

end Space

end Knot.SingularOrientedKnotSanity
