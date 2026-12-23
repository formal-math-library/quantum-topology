/-
Tests for signs of holomorphic triangles.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOperator.Sanity
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.HeegaardFloer.Holomorphic.GenericPath.Sanity
import Canon.Lemmas.FloerApplications.ContactIndependence.PlaneSplice
import Canon.Lemmas.FloerApplications.ContactIndependence.TrianglePoint
import Canon.Lemmas.FloerTheory.TriangleSystems.Continuity
import Canon.Lemmas.FurtherNotions.StraightTriangles.ReflexSign
import Canon.Lemmas.FurtherNotions.StraightTriangles.Witnesses.Signs
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.HeegaardFloer.Holomorphic.Orientation.Sanity
import Canon.Lemmas.FloerApplications.ContactIndependence.CornerPoint
import Canon.Lemmas.FloerApplications.ContactIndependence.PlaneSystem
import Canon.Lemmas.FloerApplications.ContactIndependence.PlaneTriangle
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange
import Canon.Lemmas.FloerApplications.ContactIndependence.TorusTriple
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleSignUnique
import Canon.Lemmas.FloerApplications.Signs.Triangle.OperatorLinear
import Canon.Lemmas.FloerApplications.Signs.Triangle.RigidSign
import Canon.Lemmas.FloerTheory.TriangleSystems.Choices
import Canon.Lemmas.FloerTheory.TriangleSystems.Existence
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.HeegaardFloer.PointOrientation
import Canon.Published2.DetOrientation
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic
import Canon.Lemmas.Supplements.TriangleRatio.AllFamilies
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Corner
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Potentials

/-!
# Tests for orientations of triangles

In dimension zero, the symmetric product of no circles, the framings are the invertible square
matrices: the determinant line compares them by the signs of determinants, and the coherent systems
are exactly the two that give a framing the sign of its determinant or its opposite.  The constant
triangle then is rigid, has the sign of the empty framing and is counted with it.

At the crossing of three lines of the plane two framings of one operator are opposite, so no system
gives every framing the sign one, and a deformation of the structures carries the empty framing to
itself.  For three curves of the plane that meet twice there are systems in which one first corner
is even, but none in which both are.  The signs at disks of odd index are computed: a disk at the
middle corner changes the sign of a triangle just at the first corner of odd degree.

A system for all `Spin^c` structures at once is one for each of them, and the orientations of one
structure can be reversed alone.  Systems exist for every triple of circle families without a common
point, and any first corner can be made even.

A triangle has a sign if and only if it is rigid, one at most, and the signed count adds the signs
and lifts the count modulo two.  Three straight circles of the torus have a holomorphic triangle in
each of their classes, two for each triangular number as multiplicity: each has a sign in every
system, all choices of signs occur, and the count at a multiplicity is the sum of two signs.  A
holomorphic triangle with a reflex corner is not rigid and has no sign.
-/

noncomputable section

namespace FarFloer.ContactIndependence.TriangleOrientationTest

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis SingularInstanton HeegaardFloer.PointOrientation TrianglePoint

/-! ### Dimension zero -/

section Model

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 0 → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin 0 → ℂ) X)}

theorem nullSign_of_detLineSign {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v}
    {K K' : EndomorphismFamily 𝓘(ℝ, Fin 0 → ℂ) X} {r r' : StripRep 0 X} {b b' : StripBorder 0}
    {σ : ℤˣ} (h : DetLineSign 𝒦 ψ K r b K' r' b' σ) :
    b.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0) ∧
      b'.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0) ∧
      nullSign b' = σ * nullSign b := by
  induction h with
  | compare K r b b' σ h h' hσ =>
    have hb := (isFraming_triangle_iff r K b).1 h.2.2
    have hb' := (isFraming_triangle_iff r K b').1 h'.2.2
    refine ⟨hb, hb', ?_⟩
    rw [← hσ, triangleOperator_eq, triangleSections_eq, triangleTargets_eq, triangleForms_eq,
      nullSign_mul_relSign hb hb', mul_comm]
  | deform K r b b' σ _ _ _ h h' ht =>
    have hb := (isFraming_triangle_iff _ _ b).1 h.2.2
    have hb' := (isFraming_triangle_iff _ _ b').1 h'.2.2
    refine ⟨hb, hb', ?_⟩
    have ht' : TransportSign (fun _ => nullOperator) (stripSections 0) (stripTargets 0)
        (stripForms 0) b b' σ := by
      rw [triangleSections_eq, triangleTargets_eq, triangleForms_eq] at ht
      convert ht using 2
    rw [nullSign_mul_relSign hb hb', TransportSign.eq_sign ht' (transportSign_null hb), mul_comm]
  | reframe K r r' b h _ _ _ =>
    have hb := (isFraming_triangle_iff _ _ b).1 h.2.2
    rw [transport_eq]
    exact ⟨hb, hb, (one_mul _).symm⟩
  | trans K K' K'' r r' r'' b b' b'' σ σ' _ _ h h' =>
    exact ⟨h.1, h'.2.1, by rw [h'.2.2, h.2.2, Units.val_mul]; ring⟩

variable {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X)}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X}

/-- In dimension zero the signs of determinants times `ε` are coherent. -/
theorem isTriangleDetOrientation_nullSign (ε : ℤˣ)
    {sgn : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄,
      TriangleClass Tα Tβ Tγ (x : X) y v → EndomorphismFamily 𝓘(ℝ, Fin 0 → ℂ) X →
        StripRep 0 X → StripBorder 0 → ℤ}
    (hs : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
      (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) K r (b : StripBorder 0),
      b.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0) →
        sgn ψ K r b = ε * nullSign b) :
    IsTriangleDetOrientation (pointOrientation 𝒥ab Tα Tβ) (pointOrientation 𝒥bc Tβ Tγ)
      (pointOrientation 𝒥ac Tα Tγ) Jab Jbc Jac 𝒦 (fun _ _ _ _ => True) sgn := by
  refine ⟨fun _ _ _ ψ K r b _ hb => ?_, fun _ _ _ ψ K r b K' r' b' σ _ hσ => ?_,
    fun _ _ _ _ φ ψ K r' r b' b R _ _ _ _ hb' hb _ _ => ⟨0, fun T _ χ _ _ => ?_⟩,
    fun _ _ _ _ ψ φ K r r' b b' R _ _ _ _ hb' hb _ _ => ⟨0, fun T _ χ _ _ => ?_⟩,
    fun _ => 0, fun _ _ φ r' b' _ hb' => ?_,
    fun _ _ _ _ ψ φ K r r' b b' R _ _ _ _ hb' hb _ _ => ⟨0, fun T _ χ _ _ => ?_⟩⟩
  · have fb := (isFraming_triangle_iff r K b).1 hb.2.2
    rw [hs ψ K r b fb]
    rcases isUnit_nullSign fb with h | h <;> rcases Int.units_eq_one_or ε with h' | h' <;>
      simp [h, h']
  · obtain ⟨fb, fb', e⟩ := nullSign_of_detLineSign hσ
    rw [hs ψ K r b fb, hs ψ K' r' b' fb', e, mul_left_comm]
  · have fb := (isFraming_triangle_iff r K b).1 hb.2.2
    rw [operator_eq] at hb'
    rw [TriangleOrientation.incomingBorder, transport_eq, hs _ _ _ _ (nullSign_append hb' fb).1,
      (nullSign_append hb' fb).2, hs ψ K r b fb]
    simp [pointOrientation]
    ring
  · have fb := (isFraming_triangle_iff r K b).1 hb.2.2
    rw [operator_eq] at hb'
    rw [TriangleOrientation.outgoingBorder, transport_eq, hs _ _ _ _ (nullSign_append fb hb').1,
      (nullSign_append fb hb').2, hs ψ K r b fb]
    simp [pointOrientation]
    ring
  · rw [operator_eq] at hb'
    rw [m_eq_n hb', Nat.cast_add, CharTwo.add_self_eq_zero, add_zero]
  · have fb := (isFraming_triangle_iff r K b).1 hb.2.2
    rw [operator_eq] at hb'
    rw [show TriangleOrientation.cornerBorder r' Jbc b' T = b' from
      transport_eq _ _ _, hs _ _ _ _ (nullSign_append hb' fb).1,
      (nullSign_append hb' fb).2, hs ψ K r b fb]
    simp [pointOrientation]
    ring

/-- The system of the signs of determinants times `ε`, in which all first corners may be even. -/
def pointSystem (ε : ℤˣ) (G : Set ↥(Tα ∩ Tβ)) :
    TriangleOrientation (pointOrientation 𝒥ab Tα Tβ) (pointOrientation 𝒥bc Tβ Tγ)
      (pointOrientation 𝒥ac Tα Tγ) Jab Jbc Jac 𝒦 G where
  sign _ _ _ _ _ _ b := ε * nullSign b
  isCoherent := isTriangleDetOrientation_nullSign ε fun _ _ _ _ _ _ _ _ => rfl
  glue_corner _ _ _ _ ψ φ K r r' b b' R _ _ _ _ _ hb' hb _ _ := by
    have fb := (isFraming_triangle_iff r K b).1 hb.2.2
    rw [operator_eq] at hb'
    refine ⟨0, fun T _ χ _ _ => ?_⟩
    rw [show TriangleOrientation.cornerBorder r' Jbc b' T = b' from transport_eq _ _ _,
      (nullSign_append hb' fb).2]
    simp [pointOrientation]
    ring

end Model

section Point

variable (x : ↥((univ : Set Point) ∩ univ))

/-- The framing of the zero operator by a square matrix. -/
abbrev matrixBorder {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : StripBorder 0 :=
  ⟨k, k, fun _ => 0, fun _ _ => 0, M⟩

theorem isFraming_matrixBorder {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    (matrixBorder M).IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0) ↔
      M.det ≠ 0 := by
  rw [isFraming_iff, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact ⟨fun h => Matrix.mulVec_injective_iff_isUnit.1 h.2.1, fun h =>
    ⟨fun _ => ⟨0, 0, by simp [strip], rfl⟩, Matrix.mulVec_injective_iff_isUnit.2 h,
      Matrix.mulVec_surjective_iff_isUnit.2 h⟩⟩

theorem nullSign_matrixBorder {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (h : M.det ≠ 0) :
    nullSign (matrixBorder M) = (SignType.sign M.det : ℤ) :=
  nullSign_eq_sign_det _ _ M ((isFraming_matrixBorder M).2 h)

/-- Over a point the operators are zero on the zero space and their framings are the invertible
matrices: the determinant line compares them by the sign of their determinants. -/
theorem detLineSign_point_iff (K K' : EndomorphismFamily 𝓘(ℝ, Fin 0 → ℂ) Point)
    (r r' : StripRep 0 Point) {k l : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (N : Matrix (Fin l) (Fin l) ℝ) (σ : ℤˣ) :
    DetLineSign univ (pointClass x) K r (matrixBorder M) K' r' (matrixBorder N) σ ↔
      M.det * N.det ≠ 0 ∧ (σ : ℤ) = SignType.sign (M.det * N.det) := by
  have hsq : ∀ a : ℝ, a ≠ 0 → (SignType.sign a : ℤ) * (SignType.sign a : ℤ) = 1 := fun a h => by
    rcases lt_or_gt_of_ne h with h | h <;> simp [h]
  rw [sign_mul, SignType.coe_mul, mul_ne_zero_iff]
  constructor
  · intro h
    obtain ⟨hM, hN, e⟩ := nullSign_of_detLineSign h
    rw [isFraming_matrixBorder] at hM hN
    rw [nullSign_matrixBorder hM, nullSign_matrixBorder hN] at e
    exact ⟨⟨hM, hN⟩, by rw [e, mul_left_comm, hsq _ hM, mul_one]⟩
  · rintro ⟨⟨hM, hN⟩, hσ⟩
    obtain rfl : r = r' := Subsingleton.elim _ _
    obtain rfl : K = K' := funext fun _ => funext fun _ =>
      Subsingleton.elim (α := Point →L[ℝ] Point) _ _
    have fM := (isFraming_matrixBorder M).2 hM
    have fN := (isFraming_matrixBorder N).2 hN
    have e := nullSign_mul_relSign fM fN
    rw [nullSign_matrixBorder hM, nullSign_matrixBorder hN] at e
    rw [e, ← mul_assoc, hsq _ hM, one_mul] at hσ
    refine .compare K r _ _ σ
      ⟨mem_univ _, isOverTriangle_point x r K, (isFraming_triangle_iff r K _).2 fM⟩
      ⟨mem_univ _, isOverTriangle_point x r K, (isFraming_triangle_iff r K _).2 fN⟩ ?_
    rw [triangleOperator_eq, triangleSections_eq, triangleTargets_eq, triangleForms_eq, hσ]

/-- Every framing over a point is that of a matrix. -/
theorem eq_matrixBorder {b : StripBorder 0}
    (hb : b.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0)) :
    ∃ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ), b = matrixBorder M ∧ M.det ≠ 0 := by
  obtain ⟨m, n, q, Q, M⟩ := b
  obtain rfl : m = n := m_eq_n hb
  obtain rfl : q = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
  obtain rfl : Q = fun _ _ => 0 := funext fun u => funext fun i => eq_zero_form (hb.2.1 i) u
  exact ⟨m, M, rfl, (isFraming_matrixBorder M).1 hb⟩

/-- The signs of framings for the triangles of a point. -/
abbrev PointSigns : Type :=
  ∀ ⦃x : ↥((univ : Set Point) ∩ univ)⦄ ⦃y : ↥((univ : Set Point) ∩ univ)⦄
    ⦃v : ↥((univ : Set Point) ∩ univ)⦄, TriangleClass (univ : Set Point) univ univ (x : Point) y v →
      EndomorphismFamily 𝓘(ℝ, Fin 0 → ℂ) Point → StripRep 0 Point → StripBorder 0 → ℤ

/-- Over a point, with the signs of determinants for the disks of the three pairs, the coherent
systems are the two that give a framing the sign of its determinant or its opposite, also where no
disks are spliced. -/
theorem isTriangleDetOrientation_point_iff
    (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) Point)) (sgn : PointSigns) :
    IsTriangleDetOrientation (pointOrientation 𝒥 (univ : Set Point) univ)
      (pointOrientation 𝒥 (univ : Set Point) univ)
      (pointOrientation 𝒥 (univ : Set Point) univ) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      univ (fun _ _ _ _ => True) sgn ↔
    ∃ ε : ℤˣ, ∀ K r (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ), M.det ≠ 0 →
      sgn (pointClass x) K r (matrixBorder M) = ε * SignType.sign M.det := by
  have hcorner : ∀ y z : ↥((univ : Set Point) ∩ univ), y = z := fun _ _ =>
    Subtype.ext (Subsingleton.elim _ _)
  have hclass : ∀ ψ : TriangleClass (univ : Set Point) univ univ (x : Point) x x,
      ψ = pointClass x := fun ψ => by
    obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
    exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))
  constructor
  · intro h
    let K₀ : EndomorphismFamily 𝓘(ℝ, Fin 0 → ℂ) Point := pointFamily
    let r₀ : StripRep 0 Point := (fun _ => 0, 0, 0, 0)
    let E : Matrix (Fin 0) (Fin 0) ℝ := 1
    have hE : E.det ≠ 0 := by simp [E]
    have hu := Int.isUnit_iff.2 (h.eq_one_or (pointClass x) K₀ r₀ (matrixBorder E) trivial
      ⟨mem_univ _, isOverTriangle_point x r₀ K₀,
        (isFraming_triangle_iff r₀ K₀ _).2 ((isFraming_matrixBorder E).2 hE)⟩)
    refine ⟨hu.unit, fun K r k M hM => ?_⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, (σ : ℤ) = SignType.sign (E.det * M.det) := by
      rcases lt_or_gt_of_ne (mul_ne_zero hE hM) with h | h
      exacts [⟨-1, by rw [sign_neg h]; rfl⟩, ⟨1, by rw [sign_pos h]; rfl⟩]
    have hd := (detLineSign_point_iff x K₀ K r₀ r E M σ).2 ⟨mul_ne_zero hE hM, hσ⟩
    rw [h.eq_mul _ _ _ _ _ _ _ _ trivial hd, hσ, IsUnit.unit_spec, mul_comm]
    simp [E]
  · rintro ⟨ε, h⟩
    refine isTriangleDetOrientation_nullSign ε fun x' y v ψ K r b hb => ?_
    obtain rfl := hcorner x x'
    obtain rfl := hcorner x y
    obtain rfl := hcorner x v
    obtain ⟨k, M, rfl, hM⟩ := eq_matrixBorder hb
    rw [hclass ψ, h K r k M hM, nullSign_matrixBorder hM]

/-- The laws speak of the classes that represent the `Spin^c` structure alone: where there is none,
every function is coherent. -/
theorem isTriangleDetOrientation_point_empty (sgn : PointSigns) :
    IsTriangleDetOrientation (pointOrientation univ (univ : Set Point) univ)
      (pointOrientation univ (univ : Set Point) univ)
      (pointOrientation univ (univ : Set Point) univ) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      univ (fun _ _ _ _ => False) sgn :=
  ⟨fun _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ _ _ _ _ h => h.elim,
    fun _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim,
    fun _ => 0, fun _ _ _ r' b' _ hb' => by
      rw [show r'.operator (fun _ _ => 0) = nullOperator from operator_eq r' _] at hb'
      rw [m_eq_n hb', Nat.cast_add, CharTwo.add_self_eq_zero, add_zero],
    fun _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim⟩

/-- The systems for the point, every family allowed. -/
abbrev PointSystem (G : Set ↥((univ : Set Point) ∩ univ)) : Type :=
  TriangleOrientation (pointOrientation univ (univ : Set Point) univ)
    (pointOrientation univ (univ : Set Point) univ) (pointOrientation univ (univ : Set Point) univ)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) univ G

/-- There are systems for both signs of the constant triangle, whatever corners are to be even; the
framing by a matrix has this sign times that of the determinant. -/
theorem exists_system (G : Set ↥((univ : Set Point) ∩ univ)) (ε : ℤˣ) :
    ∃ o : PointSystem G, ∀ K r (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ), M.det ≠ 0 →
      o.sign (pointClass x) K r (matrixBorder M) = ε * SignType.sign M.det :=
  ⟨pointSystem ε G, fun _ _ _ _ hM => congrArg (_ * ·) (nullSign_matrixBorder hM)⟩

/-- There are no others: every system gives the framings by matrices the signs of the determinants,
or always the opposite signs. -/
theorem exists_sign_eq {G : Set ↥((univ : Set Point) ∩ univ)} (o : PointSystem G) :
    ∃ ε : ℤˣ, ∀ K r (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ), M.det ≠ 0 →
      o.sign (pointClass x) K r (matrixBorder M) = ε * SignType.sign M.det :=
  (isTriangleDetOrientation_point_iff x univ o.sign).1 o.isCoherent

/-- The constant triangle is rigid and has the sign that the system gives to the empty framing. -/
theorem constant_hasTriangleSign (ε : ℤˣ) :
    ∃ o : PointSystem ∅,
      (∀ r : StripRep 0 Point,
        o.sign (pointClass x) pointFamily r ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ = ε) ∧
      o.HasTriangleSign pointFamily (pointClass x) (ContinuousMap.const _ (x : Point)) ε := by
  obtain ⟨o, h⟩ := exists_system x ∅ ε
  have he : ∀ r : StripRep 0 Point,
      o.sign (pointClass x) pointFamily r ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ = ε := by
    intro r
    rw [show (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ : StripBorder 0) = matrixBorder 0 from
      (FloerAnalysis.Orientation.eq_noBorder rfl rfl).trans
        (FloerAnalysis.Orientation.eq_noBorder rfl rfl).symm, h pointFamily r 0 0 (by simp)]
    simp
  let r : StripRep 0 Point := (fun _ => 0, 0, 0, 0)
  refine ⟨o, he, mem_univ _,
    ⟨_, rfl, ?_, fun _ _ => Subsingleton.elim (α := Fin 0 → ℂ) _ _⟩, r,
    PointOrientation.emptyBorder, isOverTriangle_point x r _, fun _ _ => Subsingleton.elim _ _,
    fun _ _ _ _ => Subsingleton.elim _ _, rfl, rfl,
    (isFraming_triangle_iff r _ _).2 isFraming_empty, he r⟩
  exact contMDiffOn_const.congr fun _ _ => Subsingleton.elim _ (x : Point)

/-- The signed count of the point is the sign of its triangle, and zero over no class. -/
theorem signedCount_point (ε : ℤˣ) :
    ∃ o : PointSystem ∅, o.signedCount pointFamily x x x (fun _ => True) = ε ∧
      o.signedCount pointFamily x x x (fun _ => False) = 0 := by
  obtain ⟨o, -, h⟩ := constant_hasTriangleSign x ε
  refine ⟨o, ?_, by simp [TriangleOrientation.signedCount]⟩
  have hs : ∀ u u' : C(Metric.closedBall (0 : ℂ) 1, Point), u = u' := fun u u' =>
    ContinuousMap.ext fun _ => Subsingleton.elim _ _
  have hc : ∀ ψ : TriangleClass (univ : Set Point) univ univ (x : Point) x x,
      ψ = pointClass x := fun ψ => by
    obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
    exact congrArg (Quot.mk _) (Subtype.ext (hs _ _))
  have : Subsingleton C(Metric.closedBall (0 : ℂ) 1, Point) := ⟨hs⟩
  simp only [TriangleOrientation.signedCount, if_true]
  rw [finsum_eq_single _ (pointClass x) fun ψ hψ => absurd (hc ψ) hψ,
    finsum_mem_congr (subsingleton_of_subsingleton.eq_singleton_of_mem h.2.1) (fun _ _ => rfl),
    finsum_mem_singleton, o.triangleSign_eq h]

/-- A family that the system does not admit has no signed triangle and counts none. -/
theorem not_admitted (o : TriangleOrientation (pointOrientation univ (univ : Set Point) univ)
    (pointOrientation univ (univ : Set Point) univ) (pointOrientation univ (univ : Set Point) univ)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) ∅ ∅) :
    (∀ ε : ℤ, ¬ o.HasTriangleSign pointFamily (pointClass x) (ContinuousMap.const _ (x : Point)) ε)
      ∧ o.triangleSign pointFamily (pointClass x) (ContinuousMap.const _ (x : Point)) = 0 :=
  ⟨fun _ h => h.1, o.triangleSign_eq_zero fun _ h => h.1⟩

end Point

/-! ### The determinant line bundle in the plane -/

section Plane

open TrianglePlane

/-- Over the constant triangle at the crossing of three lines of the plane two framings of one
operator are opposite. -/
theorem detLineSign_opposite : ∃ (r : StripRep 1 (Fin 1 → ℂ)) (b b' : StripBorder 1),
    DetLineSign {unsettledFamily} planeClass unsettledFamily r b unsettledFamily r b' (-1) := by
  obtain ⟨r, b, b', hr, hb, hb', e⟩ := exists_opposite_framings
  exact ⟨r, b, b', .compare _ r b b' (-1) ⟨rfl, hr, hb⟩ ⟨rfl, hr, hb'⟩ e⟩

/-- The sign one for all framings is coherent with the systems for the disks. -/
def IsOneCoherent {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {Tα Tβ Tγ : Set X} (oab : CoherentOrientation 𝒥ab Tα Tβ) (obc : CoherentOrientation 𝒥bc Tβ Tγ)
    (oac : CoherentOrientation 𝒥ac Tα Tγ) (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)) : Prop :=
  ∃ Jab Jbc Jac, IsTriangleDetOrientation oab obc oac Jab Jbc Jac 𝒦 (fun _ _ _ _ => True)
    fun _ _ _ _ _ _ _ => 1

/-- So no coherent system gives every framing there the sign one. -/
theorem not_isOneCoherent
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))}
    (oab : CoherentOrientation 𝒥ab (lineAt 0) (lineAt (Real.pi / 3)))
    (obc : CoherentOrientation 𝒥bc (lineAt (Real.pi / 3)) (lineAt (2 * (Real.pi / 3))))
    (oac : CoherentOrientation 𝒥ac (lineAt 0) (lineAt (2 * (Real.pi / 3)))) :
    ¬ IsOneCoherent oab obc oac {unsettledFamily} := fun ⟨_, _, _, h⟩ => by
  obtain ⟨r, b, b', hσ⟩ := detLineSign_opposite
  have := h.eq_mul (x := crossing _ _) (y := crossing _ _) (v := crossing _ _) _ _ _ _ _ _ _ _
    trivial hσ
  norm_num at this

/-- Orientations are carried along deformations: the complex structure of the plane and the family
changed at one vertex are joined by one, which carries the empty framing to itself, and there is no
other sign between the two. -/
theorem detLineSign_deform (σ : ℤˣ) :
    DetLineSign {flatFamily, FloerTheory.TriangleSystems.vertexFamily} planeClass flatFamily
      (planeRep turningPotential) ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
      FloerTheory.TriangleSystems.vertexFamily (planeRep turningPotential)
      ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ σ ↔ σ = 1 :=
  FloerTheory.TriangleSystems.detLineSign_vertexFamily_iff

end Plane

/-! ### Splicing odd disks in the plane -/

section Splice

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ Tγ : Set X}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}

open TriangleOrientation

/-- The framings of the operator of `r` over the class `ψ`. -/
def Frames (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)) {x y v : X}
    (ψ : TriangleClass Tα Tβ Tγ x y v) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (r : StripRep d X) : Set (StripBorder d) :=
  {b | K ∈ 𝒦 ∧ IsOverTriangle r K ψ ∧
    b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d) (triangleForms d)}

/-- The framing `b'` of the disk `r'` has an even number of unknowns, and its index is `k`. -/
def FramesDisk (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) {x y : X} (φ : WhitneyClass Tα Tβ x y)
    (r' : StripRep d X) (b' : StripBorder d) (k : ZMod 2) : Prop :=
  r'.IsOver φ ∧ Even b'.m ∧ (b'.n : ZMod 2) = k ∧
    b'.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d)

/-- A disk of odd index from `x'` to `x` at the first corner of a triangle multiplies the sign of
each framing of the triangle by its own. -/
def HasFirstSign (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) (x' x : ↥(Tα ∩ Tβ)) :
    Prop :=
  ∃ (y : ↥(Tβ ∩ Tγ)) (v : ↥(Tα ∩ Tγ)) (φ : WhitneyClass Tα Tβ (x' : X) x)
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (r' r : StripRep d X) (b' : StripBorder d) (R : ℝ), Jab ∈ 𝒥ab ∧ FramesDisk Jab φ r' b' 1 ∧
    r'.IsStaticBeyond R ∧ IsTriangleStatic r K Jab Jbc Jac R ∧
    (∀ s ∈ Icc (0 : ℝ) 1, r'.frame (s, R) = r.frame (s, -R)) ∧ (Frames 𝒦 ψ K r).Nonempty ∧
    ∀ b ∈ Frames 𝒦 ψ K r, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∃ χ : TriangleClass Tα Tβ Tγ (x' : X) y v,
      IsOverTriangle (glueIncoming r' r T) K χ ∧
        o.sign χ K (glueIncoming r' r T) ((incomingBorder b' T).append b) =
          o.sign ψ K r b * oab.sign φ Jab r' b'

/-- A disk of odd index at the last corner of a triangle multiplies the sign of each framing of the
triangle by its own, and by `-1` for each unknown that it passes. -/
def HasLastSign (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) : Prop :=
  ∃ (x : ↥(Tα ∩ Tβ)) (y : ↥(Tβ ∩ Tγ)) (v v' : ↥(Tα ∩ Tγ))
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (φ : WhitneyClass Tα Tγ (v : X) v')
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (r r' : StripRep d X) (b' : StripBorder d) (R : ℝ), Jac ∈ 𝒥ac ∧ FramesDisk Jac φ r' b' 1 ∧
    r'.IsStaticBeyond R ∧ IsTriangleStatic r K Jab Jbc Jac R ∧
    (∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, R) = r'.frame (s, -R)) ∧ (Frames 𝒦 ψ K r).Nonempty ∧
    ∀ b ∈ Frames 𝒦 ψ K r, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∃ χ : TriangleClass Tα Tβ Tγ (x : X) y v',
      IsOverTriangle (glueOutgoing r r' T) K χ ∧
        o.sign χ K (glueOutgoing r r' T) (b.append (outgoingBorder b' T)) =
          (-1) ^ b.m * (o.sign ψ K r b * oac.sign φ Jac r' b')

/-- A disk of index `k` at the middle corner of a triangle with first corner `x` multiplies the sign
of each framing of the triangle by its own, and by `σ`. -/
def HasMiddleSign (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) (x : ↥(Tα ∩ Tβ))
    (k : ZMod 2) (σ : ℤ) : Prop :=
  ∃ (y' y : ↥(Tβ ∩ Tγ)) (v : ↥(Tα ∩ Tγ)) (φ : WhitneyClass Tβ Tγ (y' : X) y)
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (r r' : StripRep d X) (b' : StripBorder d) (R : ℝ), Jbc ∈ 𝒥bc ∧ FramesDisk Jbc φ r' b' k ∧
    r'.IsStaticBeyond R ∧ IsTriangleStatic r K Jab Jbc Jac R ∧
    (∀ s ∈ Icc (0 : ℝ) 1, r'.frame (s, R) = (cornerRep r K).frame (s, -R)) ∧
    (Frames 𝒦 ψ K r).Nonempty ∧
    ∀ b ∈ Frames 𝒦 ψ K r, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∃ χ : TriangleClass Tα Tβ Tγ (x : X) y' v,
      IsOverTriangle (glueCorner r r' Jbc T) K χ ∧
        o.sign χ K (glueCorner r r' Jbc T) ((cornerBorder r' Jbc b' T).append b) =
          σ * (o.sign ψ K r b * obc.sign φ Jbc r' b')

end Splice

section Curves

open TrianglePlane

/-- The systems for three curves of the plane, the graphs of `0` and of `±√3 x (1 - x)`: systems
for the disks of the three pairs and for the triangles of all tamed families, with the complex
structure at the corners, in which the first corners in `G` are even. -/
abbrev CurveSystem (G : Set ↥(graphSet (fun _ => 0) ∩ graphSet arch)) : Type :=
  Σ (oab : CoherentOrientation
      {J | FloerAnalysis.Orientation.IsTamedPath (graphSet fun _ => 0) (graphSet arch) J}
      (graphSet fun _ => 0) (graphSet arch))
    (obc : CoherentOrientation
      {J | FloerAnalysis.Orientation.IsTamedPath (graphSet arch) (graphSet fun x => -arch x) J}
      (graphSet arch) (graphSet fun x => -arch x))
    (oac : CoherentOrientation
      {J | FloerAnalysis.Orientation.IsTamedPath (graphSet fun _ => 0)
        (graphSet fun x => -arch x) J}
      (graphSet fun _ => 0) (graphSet fun x => -arch x)),
    TriangleOrientation oab obc oac (fun _ _ => Gauge.mulI 1) (fun _ _ => Gauge.mulI 1)
      (fun _ _ => Gauge.mulI 1)
      {K | Signs.IsTamedTriangleFamily (graphSet fun _ => 0) (graphSet arch)
        (graphSet fun x => -arch x) K} G

theorem arch_zero : arch 0 = 0 := by simp [arch]

theorem arch_one : arch 1 = 0 := by simp [arch]

/-- The crossing of the first two graphs at `a`. -/
abbrev firstCrossing {a : ℝ} (h : arch a = 0) : ↥(graphSet (fun _ => 0) ∩ graphSet arch) :=
  ⟨axisPoint a, axisPoint_mem rfl, axisPoint_mem h⟩

/-- The crossing of the last two graphs at `a`. -/
abbrev middleCrossing {a : ℝ} (h : arch a = 0) : ↥(graphSet arch ∩ graphSet fun x => -arch x) :=
  ⟨axisPoint a, axisPoint_mem h, axisPoint_mem (neg_eq_zero.2 h)⟩

/-- The crossing of the outer two graphs at `a`. -/
abbrev lastCrossing {a : ℝ} (h : arch a = 0) :
    ↥(graphSet (fun _ => 0) ∩ graphSet fun x => -arch x) :=
  ⟨axisPoint a, axisPoint_mem rfl, axisPoint_mem (neg_eq_zero.2 h)⟩

variable {G : Set ↥(graphSet (fun _ => 0) ∩ graphSet arch)} (o : CurveSystem G)
  {x : ↥(graphSet (fun _ => 0) ∩ graphSet arch)}

/-- Disks at the middle corner pass the first corner `x` with the degree `c`. -/
abbrev HasDegree (x : ↥(graphSet (fun _ => 0) ∩ graphSet arch)) (c : ZMod 2) : Prop :=
  o.2.2.2.toTriangleDeterminantOrientation.HasCornerLaw o.2.1 (fun _ _ => Gauge.mulI 1)
    (fun _ _ => Gauge.mulI 1) (fun _ _ => Gauge.mulI 1) x c

theorem hasMiddleSign_of_hasDegree
    (hx : (x : Fin 1 → ℂ) = axisPoint 0 ∨ (x : Fin 1 → ℂ) = axisPoint 1) (k : ZMod 2) {c : ZMod 2}
    (h : HasDegree o x c) : HasMiddleSign o.2.2.2 x k ((-1) ^ (c.val * k.val)) := by
  obtain ⟨a, hk⟩ : ∃ a : ℝ, a = 0 ∧ k = 0 ∨ a = 1 ∧ k = 1 := by
    rcases (by decide : ∀ k : ZMod 2, k = 0 ∨ k = 1) k with h | h
    exacts [⟨0, Or.inl ⟨rfl, h⟩⟩, ⟨1, Or.inr ⟨rfl, h⟩⟩]
  have ha : arch a = 0 := by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [arch]
  obtain ⟨φ, b', hφ, hm, hn, hb'⟩ := exists_framing_middle hk
  obtain ⟨ψ, r, b, R, hr, hb, hst', hst, hfr, T₁, hχ⟩ := exists_middle_splice hx ha
  have hJ := isTamedPath_graph isSlope_arch isSlope_neg_arch
  refine ⟨middleCrossing ha, middleCrossing arch_zero, lastCrossing arch_zero, φ, ψ, flatFamily, r,
    middleDisk a, b', R, hJ, ⟨hφ, hm, hn, hb'⟩, hst', hst, hfr,
    ⟨b, isTamedTriangleFamily_arch, hr, hb⟩, fun b hb => ?_⟩
  obtain ⟨T₀, hT⟩ := h (y' := middleCrossing ha) (y := middleCrossing arch_zero)
    (v := lastCrossing arch_zero) ψ φ flatFamily r (middleDisk a) b b' R hJ hb.1 hb.2.1 hφ hst hst'
    hfr hb.2.2 hb'
  refine ⟨max T₀ T₁, fun T hT' => ?_⟩
  obtain ⟨χ, hχ⟩ := hχ T ((le_max_right _ _).trans hT')
  refine ⟨χ, hχ, (hT T ((le_max_left _ _).trans hT') χ hχ).trans ?_⟩
  have hk' : (-1 : ℤ) ^ (b'.m + b'.n) = (-1) ^ k.val := by
    rw [pow_add, hm.neg_one_pow, one_mul, ← hn, ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]
  rw [StripRep.gluingSign, if_neg one_ne_zero, (hm.mul_right _).neg_one_pow, one_mul,
    mul_comm c.val, pow_mul, hk', ← pow_mul, mul_comm k.val]
  exact congrArg _ (mul_comm _ _)

/-- A first corner has one degree at most: the disk of odd index tells the two apart. -/
theorem hasDegree_unique (hx : (x : Fin 1 → ℂ) = axisPoint 0 ∨ (x : Fin 1 → ℂ) = axisPoint 1)
    {c c' : ZMod 2} (h : HasDegree o x c) (h' : HasDegree o x c') : c = c' := by
  obtain ⟨φ, b', hφ, hm, hn, hb'⟩ := exists_framing_middle (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨ψ, r, b, R, hr, hb, hst', hst, hfr, T₁, hχ⟩ := exists_middle_splice hx arch_one
  have hJ := isTamedPath_graph isSlope_arch isSlope_neg_arch
  have hK := isTamedTriangleFamily_arch
  have law := fun {c : ZMod 2} (h : HasDegree o x c) =>
    h (y' := middleCrossing arch_one) (y := middleCrossing arch_zero) (v := lastCrossing arch_zero)
      ψ φ flatFamily r (middleDisk 1) b b' R hJ hK hr hφ hst hst' hfr hb hb'
  obtain ⟨T₂, h₂⟩ := law h
  obtain ⟨T₃, h₃⟩ := law h'
  obtain ⟨χ, hχ⟩ := hχ (max T₁ (max T₂ T₃)) (le_max_left _ _)
  have e := (h₂ _ (by simp) χ hχ).symm.trans (h₃ _ (by simp) χ hχ)
  have hodd : (-1 : ℤ) ^ (b'.m + b'.n) = -1 := by
    rw [pow_add, hm.neg_one_pow, one_mul, (ZMod.natCast_eq_one_iff_odd.1 hn).neg_one_pow]
  have hs := o.2.2.2.sign_eq_one_or (x := x) (y := middleCrossing arch_zero)
    (v := lastCrossing arch_zero) ψ _ _ _ hK hr hb
  have hs' := o.2.1.sign_eq_one_or (x := middleCrossing arch_one) (y := middleCrossing arch_zero)
    φ _ _ _ hJ hφ hb'
  simp only [StripRep.gluingSign, if_neg one_ne_zero, (hm.mul_right _).neg_one_pow, one_mul] at e
  rw [mul_comm c.val, pow_mul, mul_comm c'.val, pow_mul, hodd] at e
  have key : ∀ (c c' : ZMod 2) (s t : ℤ), (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
      (-1) ^ c.val * (t * s) = (-1) ^ c'.val * (t * s) → c = c' := by
    rintro c c' _ _ (rfl | rfl) (rfl | rfl) <;> revert c c' <;> decide
  exact key c c' _ _ hs hs' e

/-- The disks between the two first corners have odd index, so exactly one of them is even. -/
theorem exists_degree_curves : ∃ g : ↥(graphSet (fun _ => 0) ∩ graphSet arch) → ZMod 2,
    IsTriangleDegree o.2.2.2.toTriangleDeterminantOrientation o.1 o.2.1 o.2.2.1
      (fun _ _ => Gauge.mulI 1) (fun _ _ => Gauge.mulI 1) (fun _ _ => Gauge.mulI 1) g ∧
      g (firstCrossing arch_one) = g (firstCrossing arch_zero) + 1 := by
  obtain ⟨φ, b, hφ, hm, hn, hb⟩ := exists_framing_first
  obtain ⟨g, hg⟩ := o.2.2.2.exists_isTriangleDegree
  refine ⟨g, hg, ?_⟩
  rw [hg.of_framing (x' := firstCrossing arch_one) (x := firstCrossing arch_zero) φ _ b hφ hb,
    Nat.cast_add, hn, ZMod.natCast_eq_zero_iff_even.2 hm, zero_add]

/-- No system makes both of them even. -/
theorem isEmpty_curveSystem : IsEmpty (CurveSystem univ) := ⟨fun o => by
  obtain ⟨g, hg, e⟩ := exists_degree_curves o
  have h₀ := hasDegree_unique o (Or.inl rfl) (hg.corner (firstCrossing arch_zero))
    (o.2.2.2.hasCornerLaw_zero trivial)
  have h₁ := hasDegree_unique o (Or.inr rfl) (hg.corner (firstCrossing arch_one))
    (o.2.2.2.hasCornerLaw_zero trivial)
  rw [h₀, h₁] at e
  exact absurd e (by decide)⟩

/-- Systems for the three curves exist, and in each a disk of odd index at the middle corner changes
the sign of a triangle just if the first corner is `0`, which has odd degree; disks of even index do
not change it.  Disks at the first corner do not change it, and those at the last corner pass the
unknowns of the triangle. -/
theorem plane_signs : Nonempty (CurveSystem {x | (x : Fin 1 → ℂ) 0 = 1}) ∧
    ∀ (o : CurveSystem {x | (x : Fin 1 → ℂ) 0 = 1})
      (x₀ x₁ : ↥(graphSet (fun _ => 0) ∩ graphSet arch)),
      (x₀ : Fin 1 → ℂ) 0 = 0 → (x₁ : Fin 1 → ℂ) 0 = 1 →
        HasFirstSign o.2.2.2 x₁ x₀ ∧ HasLastSign o.2.2.2 ∧
        HasMiddleSign o.2.2.2 x₀ 1 (-1) ∧ HasMiddleSign o.2.2.2 x₀ 0 1 ∧
        HasMiddleSign o.2.2.2 x₁ 1 1 ∧ HasMiddleSign o.2.2.2 x₁ 0 1 := by
  obtain ⟨oab, obc, oac, ⟨o⟩⟩ := exists_archSystem
  refine ⟨⟨⟨oab, obc, oac, o⟩⟩, fun o x₀ x₁ h₀ h₁ => ?_⟩
  have hx : ∀ (x : ↥(graphSet (fun _ => 0) ∩ graphSet arch)) {a : ℝ} (ha : arch a = 0),
      (x : Fin 1 → ℂ) 0 = a → x = firstCrossing ha := fun x a ha h =>
    Subtype.ext (funext fun k => by rw [Subsingleton.elim k 0]; exact h)
  obtain rfl := hx x₀ arch_zero (by simpa using h₀)
  obtain rfl := hx x₁ arch_one (by simpa using h₁)
  obtain ⟨φ₁, b₁, hφ₁, hm₁, hn₁, hb₁⟩ := exists_framing_first
  obtain ⟨g, hg, e⟩ := exists_degree_curves o
  have g₁ : g (firstCrossing arch_one) = 0 := hasDegree_unique o (Or.inr rfl) (hg.corner _)
    (o.2.2.2.hasCornerLaw_zero h₁)
  have g₀ : g (firstCrossing arch_zero) = 1 := by
    rw [g₁] at e
    generalize g (firstCrossing arch_zero) = c at e
    revert c
    decide
  have middle := fun {x c} (hx) (h : g x = c) (k : ZMod 2) =>
    hasMiddleSign_of_hasDegree o hx k (h ▸ hg.corner x)
  have hb : (Frames {K | Signs.IsTamedTriangleFamily (graphSet fun _ => 0) (graphSet arch)
      (graphSet fun x => -arch x) K} archClass flatFamily (planeRep turningPotential)).Nonempty :=
    exists_framing_arch.imp fun b hb => ⟨isTamedTriangleFamily_arch, isOverTriangle_arch, hb⟩
  refine ⟨?_, ?_, middle (Or.inl rfl) g₀ 1, middle (Or.inl rfl) g₀ 0, middle (Or.inr rfl) g₁ 1,
    middle (Or.inr rfl) g₁ 0⟩
  · obtain ⟨R, hst', hst, hfr, T₁, hχ⟩ := exists_first_splice
    have hJ := isTamedPath_graph isSlope_zero isSlope_arch
    refine ⟨middleCrossing arch_zero, lastCrossing arch_zero, φ₁, archClass, flatFamily, firstDisk,
      _, b₁, R, hJ, ⟨hφ₁, hm₁, hn₁, hb₁⟩, hst', hst, hfr, hb, fun b hb => ?_⟩
    obtain ⟨T₀, hT⟩ := hg.incoming (x' := firstCrossing arch_one) (x := firstCrossing arch_zero)
      (y := middleCrossing arch_zero) (v := lastCrossing arch_zero) φ₁ archClass flatFamily
      firstDisk _ b₁ b R hJ hb.1 hφ₁ hb.2.1 hst' hst hfr hb₁ hb.2.2
    refine ⟨max T₀ T₁, fun T hT' => ?_⟩
    obtain ⟨χ, hχ⟩ := hχ T ((le_max_right _ _).trans hT')
    refine ⟨χ, hχ, (hT T ((le_max_left _ _).trans hT') χ hχ).trans ?_⟩
    rw [StripRep.gluingSign, if_neg one_ne_zero, (hm₁.mul_right _).neg_one_pow, one_mul]
    exact mul_comm _ _
  · obtain ⟨R, hst', hst, hfr, T₁, hχ⟩ := exists_last_splice
    obtain ⟨φ₃, b₃, hφ₃, hm₃, hn₃, hb₃⟩ := exists_framing_last
    have hJ := isTamedPath_graph isSlope_zero isSlope_neg_arch
    refine ⟨firstCrossing arch_zero, middleCrossing arch_zero, lastCrossing arch_zero,
      lastCrossing arch_one, archClass, φ₃, flatFamily, _, lastDisk, b₃, R, hJ,
      ⟨hφ₃, hm₃, hn₃, hb₃⟩, hst', hst, hfr, hb, fun b hb => ?_⟩
    obtain ⟨T₀, hT⟩ := hg.outgoing (x := firstCrossing arch_zero) (y := middleCrossing arch_zero)
      (v := lastCrossing arch_zero) (v' := lastCrossing arch_one) archClass φ₃ flatFamily _
      lastDisk b b₃ R hJ hb.1 hb.2.1 hφ₃ hst hst' hfr hb.2.2 hb₃
    refine ⟨max T₀ T₁, fun T hT' => ?_⟩
    obtain ⟨χ, hχ⟩ := hχ T ((le_max_right _ _).trans hT')
    refine ⟨χ, hχ, (hT T ((le_max_left _ _).trans hT') χ hχ).trans ?_⟩
    rw [StripRep.gluingSign, if_neg one_ne_zero, mul_comm b.m, pow_mul, pow_add, hm₃.neg_one_pow,
      one_mul, (ZMod.natCast_eq_one_iff_odd.1 hn₃).neg_one_pow]
    rfl

end Curves

/-! ### Three circles on the torus -/

open TorusTriple in
/-- The systems for the circles of slopes zero, infinity and one on the torus: systems for the
disks of the three pairs and for the triangles of all tamed families, with the complex structure
at the three corners. -/
abbrev TorusSystem : Type :=
  Σ (oab : CoherentOrientation {J | FloerAnalysis.Orientation.IsTamedPath (torus (range ∘ first))
        (torus (range ∘ middle)) J} (torus (range ∘ first)) (torus (range ∘ middle)))
    (obc : CoherentOrientation {J | FloerAnalysis.Orientation.IsTamedPath (torus (range ∘ middle))
        (torus (range ∘ last)) J} (torus (range ∘ middle)) (torus (range ∘ last)))
    (oac : CoherentOrientation {J | FloerAnalysis.Orientation.IsTamedPath (torus (range ∘ first))
        (torus (range ∘ last)) J} (torus (range ∘ first)) (torus (range ∘ last)))
    (G : Set ↥(torus (range ∘ first) ∩ torus (range ∘ middle))),
    TriangleOrientation oab obc oac
      (complexStructurePath (d := 1) (SymmetricProductSpace AngleTorus 1))
      (complexStructurePath (d := 1) (SymmetricProductSpace AngleTorus 1))
      (complexStructurePath (d := 1) (SymmetricProductSpace AngleTorus 1))
      {K | Signs.IsTamedTriangleFamily (torus (range ∘ first)) (torus (range ∘ middle))
        (torus (range ∘ last)) K} G

open TorusTriple in
/-- On the torus these circles, which cross pairwise in one point and have no common point, have
systems for their triangles, and the complex structure is tamed for the middle pair. -/
theorem exists_torus_system :
    Nonempty TorusSystem ∧
      FloerAnalysis.Orientation.IsTamedPath (torus (range ∘ middle)) (torus (range ∘ last))
        (complexStructurePath (d := 1) (SymmetricProductSpace AngleTorus 1)) ∧
      (torus (range ∘ first) ∩ torus (range ∘ middle)).Nonempty ∧
      (torus (range ∘ middle) ∩ torus (range ∘ last)).Nonempty ∧
      (torus (range ∘ first) ∩ torus (range ∘ last)).Nonempty := by
  obtain ⟨oab, obc, oac, hJ, G, ⟨o⟩⟩ := exists_triangleOrientation
  have hmem : ∀ (c : Fin 1 → Circle → AngleTorus) (q : AngleTorus), q ∈ range (c 0) →
      SymmetricProductSpace.mk (fun _ : Fin 1 => q) ∈ torus (range ∘ c) := fun c q hq =>
    ⟨_, fun k => by rw [Subsingleton.elim k 0]; exact hq, rfl⟩
  have hl : ∀ u : Circle, BorderedFloer.AnalyticDiagramTest.diagonal u ∈ range (last 0) :=
    fun u => ⟨u, rfl⟩
  refine ⟨⟨⟨oab, obc, oac, G, o⟩⟩, hJ,
    ⟨SymmetricProductSpace.mk fun _ => AngleTorus.mk 1 1, hmem _ _ ?_, hmem _ _ ?_⟩,
    ⟨SymmetricProductSpace.mk fun _ => BorderedFloer.AnalyticDiagramTest.diagonal 1, hmem _ _ ?_,
      hmem _ _ (hl 1)⟩,
    ⟨SymmetricProductSpace.mk fun _ => BorderedFloer.AnalyticDiagramTest.diagonal
      (Circle.exp Real.pi)⁻¹, hmem _ _ ?_, hmem _ _ (hl _)⟩⟩
  all_goals first
    | exact FloerAnalysis.Grid.mem_range_horizontal.2
        (by simp [FloerAnalysis.Grid.gridAngle, BorderedFloer.AnalyticDiagramTest.diagonal,
          AngleTorus.mk])
    | exact FloerAnalysis.Grid.mem_range_vertical.2
        (by simp [FloerAnalysis.Grid.gridAngle, BorderedFloer.AnalyticDiagramTest.diagonal,
          AngleTorus.mk])

/-! ### Where a disk sits -/

/-- A representative in the plane, with all four entries equal to the time. -/
def timeRep : StripRep 1 (Fin 1 → ℂ) :=
  (fun p _ => (p.2 : ℂ), fun p => p.2 • ContinuousLinearMap.id ℝ _,
    fun p => p.2 • ContinuousLinearMap.id ℝ _, fun p => p.2 • ContinuousLinearMap.id ℝ _)

/-- The representative with all entries zero. -/
def zeroRep : StripRep 1 (Fin 1 → ℂ) :=
  (fun _ => 0, 0, 0, 0)

/-- The disk spliced at the first corner sits at the time `-2 T`, the triangle is kept after
`-T`. -/
theorem glueIncoming_values :
    ((TriangleOrientation.glueIncoming timeRep zeroRep 1).map (0, -3) 0 = -1 ∧
        (TriangleOrientation.glueIncoming timeRep zeroRep 1).map (0, 5) 0 = 0) ∧
      ((TriangleOrientation.glueIncoming timeRep zeroRep 1).frame (0, -3) 1 0 = -1 ∧
        (TriangleOrientation.glueIncoming timeRep zeroRep 1).frame (0, 5) 1 0 = 0) := by
  norm_num [TriangleOrientation.glueIncoming, timeRep, zeroRep, StripRep.map, StripRep.frame]

/-- The coframe and the term of order zero of the disk at the first corner are moved alike. -/
theorem glueIncoming_values_coframe :
    ((TriangleOrientation.glueIncoming timeRep zeroRep 1).coframe (0, -3) 1 0 = -1 ∧
        (TriangleOrientation.glueIncoming timeRep zeroRep 1).coframe (0, 5) 1 0 = 0) ∧
      (TriangleOrientation.glueIncoming timeRep zeroRep 1).potential (0, -3) 1 0 = -1 ∧
        (TriangleOrientation.glueIncoming timeRep zeroRep 1).potential (0, 5) 1 0 = 0 := by
  norm_num [TriangleOrientation.glueIncoming, timeRep, zeroRep, StripRep.coframe,
    StripRep.potential]

/-- The disk spliced at the last corner sits at the time `2 T`, the triangle is kept before
`T`. -/
theorem glueOutgoing_values :
    ((TriangleOrientation.glueOutgoing zeroRep timeRep 1).map (0, 3) 0 = 1 ∧
        (TriangleOrientation.glueOutgoing zeroRep timeRep 1).map (0, -5) 0 = 0) ∧
      ((TriangleOrientation.glueOutgoing zeroRep timeRep 1).frame (0, 3) 1 0 = 1 ∧
        (TriangleOrientation.glueOutgoing zeroRep timeRep 1).frame (0, -5) 1 0 = 0) := by
  norm_num [TriangleOrientation.glueOutgoing, timeRep, zeroRep, StripRep.map, StripRep.frame]

/-- The coframe and the term of order zero of the disk at the last corner are moved alike. -/
theorem glueOutgoing_values_coframe :
    ((TriangleOrientation.glueOutgoing zeroRep timeRep 1).coframe (0, 3) 1 0 = 1 ∧
        (TriangleOrientation.glueOutgoing zeroRep timeRep 1).coframe (0, -5) 1 0 = 0) ∧
      (TriangleOrientation.glueOutgoing zeroRep timeRep 1).potential (0, 3) 1 0 = 1 ∧
        (TriangleOrientation.glueOutgoing zeroRep timeRep 1).potential (0, -5) 1 0 = 0 := by
  norm_num [TriangleOrientation.glueOutgoing, timeRep, zeroRep, StripRep.coframe,
    StripRep.potential]

/-- A framing by the time and by the value at the origin. -/
def timeBorder : StripBorder 1 :=
  ⟨1, 1, fun _ p _ => (p.2 : ℂ), fun ξ _ => (ξ (0, 0) 0).re, 0⟩

/-- The framing of a disk at the first or last corner is moved to the times `-2 T` and `2 T`, and
cut off on the other side. -/
theorem border_values :
    (TriangleOrientation.incomingBorder timeBorder 1).ψ (0 : Fin 1) (0, -3) 0 = -1 ∧
      (TriangleOrientation.incomingBorder timeBorder 1).ψ (0 : Fin 1) (0, 5) 0 = 0 ∧
      (TriangleOrientation.incomingBorder timeBorder 1).Q (fun p _ => (p.2 : ℂ)) (0 : Fin 1) = -2 ∧
      (TriangleOrientation.outgoingBorder timeBorder 1).ψ (0 : Fin 1) (0, 3) 0 = 1 ∧
      (TriangleOrientation.outgoingBorder timeBorder 1).ψ (0 : Fin 1) (0, -5) 0 = 0 ∧
      (TriangleOrientation.outgoingBorder timeBorder 1).Q (fun p _ => (p.2 : ℂ)) (0 : Fin 1) =
        2 := by
  show (Real.smoothTransition (-(-3 : ℝ)) • fun _ : Fin 1 => (((-3 : ℝ) + 2 * 1 : ℝ) : ℂ)) 0 = -1 ∧
    (Real.smoothTransition (-(5 : ℝ)) • fun _ : Fin 1 => (((5 : ℝ) + 2 * 1 : ℝ) : ℂ)) 0 = 0 ∧
    (((0 : ℝ) - 2 * 1 : ℝ) : ℂ).re = -2 ∧
    (Real.smoothTransition (3 : ℝ) • fun _ : Fin 1 => (((3 : ℝ) - 2 * 1 : ℝ) : ℂ)) 0 = 1 ∧
    (Real.smoothTransition (-5 : ℝ) • fun _ : Fin 1 => (((-5 : ℝ) - 2 * 1 : ℝ) : ℂ)) 0 = 0 ∧
    (((0 : ℝ) - -(2 * 1) : ℝ) : ℂ).re = 2
  norm_num [Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos]

/-- The framing of a disk at the middle corner is read at the time `-2 T` of that corner. -/
theorem cornerBorder_value :
    (TriangleOrientation.cornerBorder zeroRep (fun _ _ => 0) timeBorder 1).Q
      (fun p _ => ((cornerCoordinate p).2 : ℂ)) (0 : Fin 1) = -2 := by
  show (((cornerCoordinate (cornerPoint (0, 0 - 2 * 1))).2 : ℂ)).re = -2
  rw [cornerCoordinate_cornerPoint (by norm_num) (by norm_num)]
  norm_num

/-- The disk spliced at the middle corner sits at the time `-2 T` of that corner. -/
theorem glueCorner_values :
    let r := TriangleOrientation.glueCorner zeroRep timeRep (fun _ _ => 0) 1
    r.map (cornerPoint (1 / 2, -3)) 0 = -1 ∧ r.frame (cornerPoint (1 / 2, -3)) 1 0 = -1 ∧
      r.coframe (cornerPoint (1 / 2, -3)) 1 0 = -1 ∧
      TriangleOrientation.stripPointAtCorner 1 (cornerPoint (1 / 2, -3)) = (1 / 2, -1) := by
  have h := cornerCoordinate_cornerPoint (q := (1 / 2, -3)) (by norm_num)
    (by norm_num)
  norm_num at h
  norm_num [TriangleOrientation.glueCorner, TriangleOrientation.stripPointAtCorner, timeRep,
    zeroRep, StripRep.map, StripRep.frame, StripRep.coframe, h]

/-- Away from the middle corner the triangle is kept. -/
theorem glueCorner_off :
    let r := TriangleOrientation.glueCorner zeroRep timeRep (fun _ _ => 0) 1
    r.map (cornerPoint (1 / 2, -1 / 2)) 0 = 0 ∧ r.frame (cornerPoint (1 / 2, -1 / 2)) 1 0 = 0 ∧
      r.coframe (cornerPoint (1 / 2, -1 / 2)) 1 0 = 0 := by
  have h := cornerCoordinate_cornerPoint (q := (1 / 2, -1 / 2)) (by norm_num)
    (by norm_num)
  norm_num at h
  norm_num [TriangleOrientation.glueCorner, timeRep, zeroRep, StripRep.map, StripRep.frame,
    StripRep.coframe, h]

/-- A disk in the plane with the frame of the plane and the term of order zero `B`. -/
def potentialRep (B : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) : StripRep 1 (Fin 1 → ℂ) :=
  (fun _ => 0, fun _ => .id ℝ _, fun _ => .id ℝ _, B)

/-- Read in the coordinates of the middle corner, the term of order zero of a disk spliced there is
that of the disk. -/
theorem potential_glueCorner (B : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) {q : ℝ × ℝ}
    (hs : q.1 ∈ Icc (0 : ℝ) 1) (hq : q.2 ≤ -1) :
    (cornerRep (TriangleOrientation.glueCorner zeroRep (potentialRep B) (fun _ _ => Gauge.mulI 1) 1)
      fun _ _ => Gauge.mulI 1).potential q = B (q.1, q.2 + 2) := by
  have hq0 : q.2 < 0 := by linarith
  have hc : starRingEnd ℂ (cornerDerivative q) ≠ 0 := by
    simpa using Signs.cornerDerivative_ne_zero hq0
  have hp := cornerCoordinate_cornerPoint hq0 hs
  have hA : frameStructure (TriangleOrientation.glueCorner zeroRep (potentialRep B)
      (fun _ _ => Gauge.mulI 1) 1) (fun _ _ => Gauge.mulI 1) (cornerPoint q) = Gauge.mulI 1 := by
    simp [frameStructure, TriangleOrientation.glueCorner, StripRep.frame, StripRep.coframe, hp, hq,
      potentialRep]
    rfl
  have hB : (TriangleOrientation.glueCorner zeroRep (potentialRep B) (fun _ _ => Gauge.mulI 1)
      1).potential (cornerPoint q) =
      (scaleBy (starRingEnd ℂ (cornerDerivative q))⁻¹ (Gauge.mulI 1)).comp (B (q.1, q.2 + 2)) := by
    simp [TriangleOrientation.glueCorner, TriangleOrientation.stripPointAtCorner,
      StripRep.potential, StripRep.frame, StripRep.coframe, hp, hq, potentialRep]
    rfl
  ext v : 1
  show scaleBy _ (frameStructure _ _ _) (StripRep.potential _ _ v) = _
  rw [hA, hB, ContinuousLinearMap.comp_apply, Signs.scaleBy_mulI_apply, Signs.scaleBy_mulI_apply,
    smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Read in the coordinates of the middle corner, the right-hand side of the framing by the time is
that of the disk times the weight. -/
theorem ψ_cornerBorder {q : ℝ × ℝ} (hs : q.1 ∈ Icc (0 : ℝ) 1) (hq : q.2 ≤ -2) :
    scaleBy (starRingEnd ℂ (cornerDerivative q)) (Gauge.mulI 1)
      ((TriangleOrientation.cornerBorder (potentialRep 0) (fun _ _ => Gauge.mulI 1) timeBorder 1).ψ
        (0 : Fin 1) (cornerPoint q)) =
      triangleWeight (cornerPoint q) • fun _ => ((q.2 + 2 : ℝ) : ℂ) := by
  have hq0 : q.2 < 0 := by linarith
  have hc : starRingEnd ℂ (cornerDerivative q) ≠ 0 := by
    simpa using Signs.cornerDerivative_ne_zero hq0
  have hp := cornerCoordinate_cornerPoint hq0 hs
  have hm : cornerPoint q ∈ triangleStrip := (Signs.cornerPoint_mem ⟨hs, mem_univ _⟩ hq0).1
  have h1 : Real.smoothTransition (-1 - q.2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h : (TriangleOrientation.cornerBorder (potentialRep 0) (fun _ _ => Gauge.mulI 1) timeBorder
      1).ψ (0 : Fin 1) = triangleStrip.indicator fun p =>
        (Real.smoothTransition (-1 - (cornerCoordinate p).2) * triangleWeight p) •
          scaleBy (starRingEnd ℂ (cornerDerivative (cornerCoordinate p)))⁻¹ (Gauge.mulI 1)
            fun _ => (((cornerCoordinate p).2 + 2 * 1 : ℝ) : ℂ) := rfl
  rw [h, indicator_of_mem hm, hp, h1, one_mul, map_smul, Signs.scaleBy_mulI_apply,
    Signs.scaleBy_mulI_apply, smul_smul, mul_inv_cancel₀ hc, one_smul, mul_one]

/-! ### The linearised equation -/

/-- The rotation by the angle `s`. -/
def rotation (p : ℝ × ℝ) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  FloerAnalysis.Orientation.scalarMul (Complex.exp (p.1 * Complex.I))

/-- The constant map to the origin of the plane, read in the frame turned by the angle `s`, with
the term of order zero `B`. -/
def rotatedRep (B : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) : StripRep 1 (Fin 1 → ℂ) :=
  (fun _ => 0, rotation,
    fun p => FloerAnalysis.Orientation.scalarMul (Complex.exp (p.1 * Complex.I))⁻¹, fun _ => B)

/-- An unknown other than zero is other than zero inside. -/
theorem exists_interior_ne_zero {ξ : ℝ × ℝ → Fin 1 → ℂ} (hξ : ξ ∈ triangleSections 1)
    {q : ℝ × ℝ} (hq : ξ q ≠ 0) : ∃ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ξ p ≠ 0 := by
  have hqs : q ∈ triangleStrip := Classical.byContradiction fun h' => hq (hξ.1.1 q h')
  let c : ℝ → ℝ × ℝ := fun t => ((1 - t) * q.1 + t / 2, q.2)
  have hc : Filter.Tendsto c (nhdsWithin 0 (Ioo 0 1)) (nhds q) := by
    have : Continuous c := by fun_prop
    exact (this.tendsto' 0 q (by simp [c])).mono_left nhdsWithin_le_nhds
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, c t ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun t ht =>
    ⟨⟨show 0 < (1 - t) * q.1 + t / 2 by nlinarith [hqs.1.1.1, ht.1, ht.2],
      show (1 - t) * q.1 + t / 2 < 1 by nlinarith [hqs.1.1.2, ht.1, ht.2]⟩, mem_univ _⟩
  have hct : Filter.Tendsto c (nhdsWithin 0 (Ioo 0 1)) (nhdsWithin q triangleStrip) :=
    tendsto_nhdsWithin_iff.2 ⟨hc, Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
      ⟨⟨Ioo_subset_Icc_self (hmem t ht).1, mem_univ _⟩, fun h0 =>
        lt_irrefl (0 : ℝ) (by simpa [mem_singleton_iff.1 h0] using (hmem t ht).1.1)⟩⟩
  have : (nhdsWithin (0 : ℝ) (Ioo 0 1)).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
  obtain ⟨t, hne', ht⟩ := ((((hξ.1.2.1.continuousOn q hqs).tendsto.comp hct).eventually_ne hq).and
    self_mem_nhdsWithin).exists
  exact ⟨c t, hmem t ht, hne'⟩

open FloerAnalysis.Orientation in
/-- In the frame turned by the angle `s` the equation linearised at a constant map of the plane
has as term of order zero the derivative `i` of the frame; without it the operator is not the
linearised equation. -/
theorem isTriangleLinearization_rotated :
    IsTriangleLinearization (rotatedRep (scalarMul Complex.I)) (fun _ _ => Gauge.mulI 1) ∧
      ¬ IsTriangleLinearization (rotatedRep 0) (fun _ _ => Gauge.mulI 1) := by
  have hD : ∀ (ξ : ℝ × ℝ → Fin 1 → ℂ) (p : ℝ × ℝ), DifferentiableAt ℝ ξ p →
      ∀ w : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ => Complex.exp (q.1 * Complex.I) • ξ q) p w =
        Complex.exp (p.1 * Complex.I) • (fderiv ℝ ξ p w + (w.1 * Complex.I : ℂ) • ξ p) := by
    intro ξ p hξ w
    have h := ((((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt
      (x := p)).mul_const Complex.I).cexp).smul hξ.hasFDerivAt
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      Complex.ofRealCLM_apply] at h
    rw [show (fun q : ℝ × ℝ => Complex.exp (q.1 * Complex.I) • ξ q) =
      (fun q : ℝ × ℝ => Complex.exp (q.1 * Complex.I)) • ξ from rfl, h.fderiv]
    simp [smul_add, smul_smul, mul_comm, mul_left_comm]
  have key : ∀ (B : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)), ∀ ξ ∈ triangleSections 1,
      ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ((rotatedRep B).frame p (triangleOperator (rotatedRep B) (fun _ _ => Gauge.mulI 1) ξ p) =
        triangleWeight p •
          (fderiv ℝ (fun p' => (rotatedRep B).frameInChart ((rotatedRep B).map p) p' (ξ p')) p
              (1, 0) +
            (show Fin 1 → ℂ from Gauge.mulI 1
              (fderiv ℝ (fun p' => (rotatedRep B).frameInChart ((rotatedRep B).map p) p' (ξ p')) p
                (0, 1))) +
            fderiv ℝ (fun e => familyInChart 𝓘(ℝ, Fin 1 → ℂ)
                (fun _ _ => Gauge.mulI 1) ((rotatedRep B).map p) (stripPoint p, e))
              (extChartAt 𝓘(ℝ, Fin 1 → ℂ) ((rotatedRep B).map p) ((rotatedRep B).map p))
              ((rotatedRep B).frame p (ξ p))
              (fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin 1 → ℂ) ((rotatedRep B).map p)
                ((rotatedRep B).map p')) p (0, 1)))) ↔
        B (ξ p) = Complex.I • ξ p := by
    intro B ξ hξ p hp
    have hne : p ≠ 0 := fun h => by rw [h] at hp; exact lt_irrefl (0 : ℝ) hp.1.1
    have hn : HeegaardFloer.strip ∈ nhds p := Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) fun q hq => ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
    have hm : p ∈ triangleStrip := ⟨mem_of_mem_nhds hn, hne⟩
    have hd : DifferentiableAt ℝ ξ p :=
      ((hξ.1.2.1.differentiableOn (by simp)) p hm).differentiableAt
        (Filter.inter_mem hn (isOpen_compl_singleton.mem_nhds hne))
    rw [frameInChart_eq_line, show (fun p' => extChartAt 𝓘(ℝ, Fin 1 → ℂ) ((rotatedRep B).map p)
      ((rotatedRep B).map p')) = fun _ => (0 : Fin 1 → ℂ) from funext fun _ => by
        simp [rotatedRep, StripRep.map, chartAt_self_eq]]
    simp only [fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, map_zero, add_zero]
    unfold triangleOperator
    rw [if_pos hm, fderivWithin_of_mem_nhds hn]
    show Complex.exp (p.1 * Complex.I) • (triangleWeight p •
        (fderiv ℝ ξ p (1, 0) + (Complex.exp (p.1 * Complex.I))⁻¹ • Complex.I •
          Complex.exp (p.1 * Complex.I) • fderiv ℝ ξ p (0, 1) + B (ξ p))) =
      triangleWeight p • (fderiv ℝ (fun q => Complex.exp (q.1 * Complex.I) • ξ q) p (1, 0) +
        Complex.I • fderiv ℝ (fun q => Complex.exp (q.1 * Complex.I) • ξ q) p (0, 1)) ↔ _
    rw [hD ξ p hd, hD ξ p hd, smul_comm Complex.I (Complex.exp _) (fderiv ℝ ξ p (0, 1)),
      smul_smul (Complex.exp _)⁻¹, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul,
      smul_comm _ (triangleWeight p)]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, zero_smul, add_zero]
    rw [smul_right_inj (TriangleOperatorTest.triangleWeight_pos hne).ne',
      smul_comm Complex.I (Complex.exp _), ← smul_add,
      smul_right_inj (Complex.exp_ne_zero _)]
    constructor <;> intro h
    · exact add_left_cancel (a := fderiv ℝ ξ p (1, 0) + Complex.I • fderiv ℝ ξ p (0, 1))
        (h.trans (by abel))
    · rw [h]; abel
  refine ⟨fun ξ hξ p hp => (key _ ξ hξ p hp).2 rfl, fun h => ?_⟩
  obtain ⟨ξ, hξ, hne⟩ := TriangleOperatorTest.exists_triangleSections_ne_zero
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hne
  obtain ⟨p, hp, hp0⟩ := exists_interior_ne_zero hξ hq
  have e := (key 0 ξ hξ p hp).1 (h ξ hξ p hp)
  rw [_root_.zero_apply] at e
  exact hp0 ((smul_eq_zero.1 e.symm).resolve_left Complex.I_ne_zero)

/-- Endomorphisms that vary with the point of the plane: at `w` the product with its
coordinate. -/
def varyingFamily : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) :=
  fun _ w => (w 0) • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)

/-- The map `p ↦ t` to the plane in the standard frame, with the term of order zero `B`. -/
def shiftRep (B : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) : StripRep 1 (Fin 1 → ℂ) :=
  (fun p _ => (p.2 : ℂ), fun _ => ContinuousLinearMap.id ℝ _,
    fun _ => ContinuousLinearMap.id ℝ _, fun _ => B)

/-- Along a map that moves, the linearised equation contains the derivative of the structures
times `∂u/∂t`, here the identity, with this sign. -/
theorem isTriangleLinearization_varying :
    IsTriangleLinearization (shiftRep (ContinuousLinearMap.id ℝ _)) varyingFamily ∧
      ¬ IsTriangleLinearization (shiftRep (-ContinuousLinearMap.id ℝ _)) varyingFamily := by
  have key : ∀ (B : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (ξ : ℝ × ℝ → Fin 1 → ℂ) (p : ℝ × ℝ),
      p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      ((shiftRep B).frame p (triangleOperator (shiftRep B) varyingFamily ξ p) =
        triangleWeight p •
          (fderiv ℝ (fun p' => (shiftRep B).frameInChart ((shiftRep B).map p) p' (ξ p')) p (1, 0) +
            (show Fin 1 → ℂ from varyingFamily (stripPoint p) ((shiftRep B).map p)
              (fderiv ℝ (fun p' => (shiftRep B).frameInChart ((shiftRep B).map p) p' (ξ p')) p
                (0, 1))) +
            fderiv ℝ (fun e => familyInChart 𝓘(ℝ, Fin 1 → ℂ) varyingFamily ((shiftRep B).map p)
                (stripPoint p, e))
              (extChartAt 𝓘(ℝ, Fin 1 → ℂ) ((shiftRep B).map p) ((shiftRep B).map p))
              ((shiftRep B).frame p (ξ p))
              (fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin 1 → ℂ) ((shiftRep B).map p)
                ((shiftRep B).map p')) p (0, 1))) ↔ B (ξ p) = ξ p) := by
    intro B ξ p hp
    have hm : p ∈ triangleStrip := ⟨⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩, fun h =>
      hp.1.1.ne' (congrArg Prod.fst (mem_singleton_iff.1 h))⟩
    have hn : HeegaardFloer.strip ∈ nhds p :=
      Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
        fun q hq => ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
    have hf : ∀ w : Fin 1 → ℂ, (fun e => familyInChart 𝓘(ℝ, Fin 1 → ℂ) varyingFamily w
        (stripPoint p, e)) = fun e => (e 0) • ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := fun w =>
      funext fun e => by
        show pathInChart 𝓘(ℝ, Fin 1 → ℂ) (fun _ => varyingFamily (stripPoint p)) w (0, e) = _
        exact GenericPathSanity.pathInChart_model (E := Fin 1 → ℂ)
          (fun _ => varyingFamily (stripPoint p)) w (0, e)
    set M : ℝ × ℝ →L[ℝ] (Fin 1 → ℂ) :=
      ContinuousLinearMap.pi fun _ : Fin 1 => Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hL := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt
      (x := (shiftRep B).map p)).smul_const (ContinuousLinearMap.id ℝ (Fin 1 → ℂ))
    simp only [ContinuousLinearMap.proj_apply] at hL
    have hu : HasFDerivAt (shiftRep B).map M p := M.hasFDerivAt
    simp only [FloerAnalysis.Orientation.frameInChart_eq_line, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq, hf, hL.fderiv, hu.fderiv]
    unfold triangleOperator
    rw [if_pos hm, fderivWithin_of_mem_nhds hn]
    show triangleWeight p • (fderiv ℝ ξ p (1, 0) +
        (((shiftRep B).map p 0) • fderiv ℝ ξ p (0, 1)) + B (ξ p)) =
      triangleWeight p • (fderiv ℝ ξ p (1, 0) +
        (((shiftRep B).map p 0) • fderiv ℝ ξ p (0, 1)) +
        (ξ p 0) • fun _ : Fin 1 => (((0, 1) : ℝ × ℝ).2 : ℂ)) ↔ _
    rw [smul_right_inj (TriangleOperatorTest.triangleWeight_pos fun h => hm.2 (by simp [h])).ne',
      add_right_inj, show ((ξ p 0) • fun _ : Fin 1 => (((0, 1) : ℝ × ℝ).2 : ℂ)) = ξ p from
        funext fun k => by simp [Subsingleton.elim k 0]]
  refine ⟨fun ξ _ p hp => (key _ ξ p hp).2 rfl, fun h => ?_⟩
  obtain ⟨ξ, hξ, hne⟩ := TriangleOperatorTest.exists_triangleSections_ne_zero
  obtain ⟨p, hp, hp0⟩ : ∃ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ξ p ≠ 0 := by
    obtain ⟨q, hq⟩ := Function.ne_iff.1 hne
    exact exists_interior_ne_zero hξ hq
  have e := (key _ ξ p hp).1 (h ξ hξ p hp)
  rw [_root_.neg_apply, ContinuousLinearMap.id_apply, neg_eq_iff_add_eq_zero, ← two_smul ℝ] at e
  exact hp0 ((smul_eq_zero.1 e).resolve_left two_ne_zero)

/-! ### Any dimension -/

section General

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ Tγ : Set X}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)}
  {v : ↥(Tα ∩ Tγ)}

/-- A triangle has at most one sign, `1` or `-1`, and is counted with it: frame and border do not
matter. -/
theorem sign_unique (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {u : C(Metric.closedBall (0 : ℂ) 1, X)} {ε ε' : ℤ}
    (h : o.HasTriangleSign K ψ u ε) (h' : o.HasTriangleSign K ψ u ε') :
    ε = ε' ∧ (ε = 1 ∨ ε = -1) ∧ o.triangleSign K ψ u = ε := by
  refine ⟨o.hasTriangleSign_unique h h', ?_, o.triangleSign_eq h⟩
  obtain ⟨hK, -, r, b, hr, -, -, -, -, hb, rfl⟩ := h
  exact o.sign_eq_one_or ψ K r b hK hr hb

/-- `u` is rigid in the class `ψ`: it is holomorphic, and in a frame along it the linearised
operator is bijective. -/
def IsRigid (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (u : C(Metric.closedBall (0 : ℂ) 1, X)) : Prop :=
  u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ ∧ ∃ r : StripRep d X, IsOverTriangle r K ψ ∧
    (∀ p ∈ triangleStrip, r.map p = diskExtension u (stripPoint p)) ∧
    IsTriangleLinearization r K ∧
    BijOn (triangleOperator r K) (triangleSections d) (triangleTargets d)

/-- A rigid triangle of an admitted family has one sign, `1` or `-1`. -/
theorem hasTriangleSign_of_rigid (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hK : K ∈ 𝒦) (h : IsRigid K ψ u) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ o.HasTriangleSign K ψ u ε ∧
      ∀ ε', o.HasTriangleSign K ψ u ε' → ε' = ε := by
  obtain ⟨hu, r, h3, h4, h5, h6⟩ := h
  obtain ⟨ε, hε, hs, -⟩ := Signs.exists_hasTriangleSign o hK hu h3 h4 h5 h6
  exact ⟨ε, hε, hs, fun ε' h' => o.hasTriangleSign_unique h' hs⟩

/-- The admitted unknown `ξ` solves the equation of `r` with the right-hand side `f` inside the
triangle. -/
def IsSolution (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X)
    (f ξ : ℝ × ℝ → Fin d → ℂ) : Prop :=
  ξ ∈ triangleSections d ∧ EqOn (triangleOperator r K ξ) f (Ioo (0 : ℝ) 1 ×ˢ univ)

/-- Conversely a triangle with a sign is rigid: in every frame along it the linearised equation has
a solution for every admitted right-hand side, and only one where the structures are continuous. -/
theorem solution_of_hasTriangleSign (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {u : C(Metric.closedBall (0 : ℂ) 1, X)} {ε : ℤ}
    (h : o.HasTriangleSign K ψ u ε) {r : StripRep d X} (hr : IsOverTriangle r K ψ)
    (hmap : ∀ p ∈ triangleStrip, r.map p = diskExtension u (stripPoint p))
    (hlin : IsTriangleLinearization r K) {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ triangleTargets d) :
    ∃ ξ, IsSolution K r f ξ ∧ (ContinuousOn (frameStructure r K) triangleStrip →
      ∀ ξ', IsSolution K r f ξ' → ξ' = ξ) := by
  obtain ⟨-, -, r₀, b, hr₀, hmap₀, hlin₀, hm0, hn0, hb, -⟩ := h
  have hm : ∀ p ∈ triangleStrip, r₀.map p = r.map p := fun p hp => by rw [hmap₀ p hp, hmap p hp]
  have hm' : ∀ p ∈ triangleStrip, r.map p = r₀.map p := fun p hp => (hm p hp).symm
  obtain ⟨m, n, q₀, Q, M⟩ := b
  obtain rfl : m = 0 := hm0
  obtain rfl : n = 0 := hn0
  have hf' := Signs.reframe_mem_triangleTargets hr hr₀ hm hf
  have hext : ∀ (ζ : ℝ × ℝ → Fin d → ℂ) (p : Fin 0 → ℝ), Border.extend (triangleOperator r₀ K)
      q₀ Q M (ζ, p) = (r.reframe r₀ 0 f, 0) ↔ triangleOperator r₀ K ζ = r.reframe r₀ 0 f :=
    fun ζ p => by simp [Border.extend]
  obtain ⟨⟨ξ, p₀⟩, ⟨hξ, he⟩, huniq⟩ := hb.2.2.2.2 _ hf' 0
  replace he := (hext _ _).1 he
  refine ⟨r₀.reframe r 0 ξ, ⟨Signs.reframe_mem_triangleSections hr₀ hr hm' hξ, fun p hp => ?_⟩,
    fun hA ξ' ⟨hξ', hs⟩ => ?_⟩
  · rw [triangleOperator_reframe hr₀ hr hm' hlin₀ hlin hξ hp, he,
      Signs.reframe_reframe_triangle hr hr₀ hf.1]
  have hζ := Signs.reframe_mem_triangleSections hr hr₀ hm hξ'
  have hfr := Signs.isFramedOn_triangle hr
  have hfr₀ := Signs.isFramedOn_triangle hr₀
  have hA₀ : ContinuousOn (frameStructure r₀ K) triangleStrip := by
    refine (((Signs.contDiffOn_coframe_comp_frame hfr hfr₀ hm).continuousOn.clm_comp hA).clm_comp
      (Signs.contDiffOn_coframe_comp_frame hfr₀ hfr hm').continuousOn).congr fun p hp => ?_
    have e : ∀ q q' : X, q = q' → (K (stripPoint p) q : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
        K (stripPoint p) q' := by rintro q _ rfl; rfl
    ext1 w
    show r₀.coframe p ((K (stripPoint p) (r₀.map p) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (r₀.frame p w)) = r₀.coframe p (r.frame p (r.coframe p ((K (stripPoint p) (r.map p) :
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (r.frame p (r.coframe p (r₀.frame p w))))))
    rw [hfr.frame_coframe hp, e _ _ (hm p hp)]
    exact congrArg (r₀.coframe p) (hfr.frame_coframe hp
      ((K (stripPoint p) (r.map p) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (r₀.frame p w))).symm
  have hD : ContinuousOn (fderivWithin ℝ (r.reframe r₀ 0 ξ') HeegaardFloer.strip) triangleStrip :=
    fun p hp => (((Signs.contDiffWithinAt_strip hζ.1.2.1 hp).fderivWithin_right
      FloerAnalysis.Orientation.uniqueDiffOn_strip (m := 0) (by simp) hp.1).continuousWithinAt).mono
        sdiff_subset
  have hcont : ContinuousOn (triangleOperator r₀ K (r.reframe r₀ 0 ξ')) triangleStrip := by
    refine ContinuousOn.congr (f := fun p => triangleWeight p •
      (fderivWithin ℝ (r.reframe r₀ 0 ξ') HeegaardFloer.strip p (1, 0) + frameStructure r₀ K p
        (fderivWithin ℝ (r.reframe r₀ 0 ξ') HeegaardFloer.strip p (0, 1)) +
          r₀.potential p (r.reframe r₀ 0 ξ' p))) ?_ fun p hp => if_pos hp
    exact (Real.continuous_sqrt.comp (continuous_const.sub
      ((continuous_fst.pow 2).add (continuous_snd.pow 2)).neg.rexp)).continuousOn.smul
      (((hD.clm_apply continuousOn_const).add
        (hA₀.clm_apply (hD.clm_apply continuousOn_const))).add
          (hr₀.2.2.2.1.continuousOn.clm_apply hζ.1.2.1.continuousOn))
  have key : triangleOperator r₀ K (r.reframe r₀ 0 ξ') = r.reframe r₀ 0 f := by
    funext p
    by_cases hp : p ∈ triangleStrip
    · refine EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (fun q hq => ?_)
        hcont hf'.2.1.continuousOn
        (fun q hq => mem_triangleStrip_of_mem_interior hq)
        (sdiff_subset.trans FloerAnalysis.Orientation.strip_subset_closure_interior) hp
      rw [triangleOperator_reframe hr hr₀ hm hlin hlin₀ hξ' hq]
      simp only [StripRep.reframe, sub_zero, Prod.mk.eta, hs hq]
    · rw [hf'.1 p hp]
      exact if_neg hp
  have := congrArg Prod.fst (huniq (_, p₀) ⟨hζ, (hext _ _).2 key⟩)
  rw [← show r.reframe r₀ 0 ξ' = ξ from this, Signs.reframe_reframe_triangle hr hr₀ hξ'.1.1]

/-- No system whatever gives the triangle `u` of the class `ψ` a sign for the family `K`. -/
def HasNoSign (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (u : C(Metric.closedBall (0 : ℂ) 1, X)) : Prop :=
  ∀ (𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) (oab : CoherentOrientation 𝒥ab Tα Tβ)
    (obc : CoherentOrientation 𝒥bc Tβ Tγ) (oac : CoherentOrientation 𝒥ac Tα Tγ)
    (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)) (G : Set ↥(Tα ∩ Tβ))
    (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) (ε : ℤ), ¬ o.HasTriangleSign K ψ u ε

/-- Only rigid triangles that are holomorphic for an admitted family have signs. -/
theorem mem_of_hasTriangleSign (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {u : C(Metric.closedBall (0 : ℂ) 1, X)} {ε : ℤ}
    (h : o.HasTriangleSign K ψ u ε) :
    K ∈ 𝒦 ∧ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ :=
  ⟨h.1, h.2.1⟩

/-- The determinant line bundle has signs between framings of operators over the class alone. -/
theorem isFramingOver_of_detLineSign {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v}
    {K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X} {b b' : StripBorder d}
    {σ : ℤˣ} (h : DetLineSign 𝒦 ψ K r b K' r' b' σ) :
    IsFramingOver 𝒦 ψ K r b ∧ IsFramingOver 𝒦 ψ K' r' b' := by
  induction h with
  | compare _ _ _ _ _ h h' _ => exact ⟨h, h'⟩
  | deform _ _ _ _ _ _ _ _ h h' _ => exact ⟨h, h'⟩
  | reframe _ _ _ _ h h' _ _ => exact ⟨h, h'⟩
  | trans _ _ _ _ _ _ _ _ _ _ _ _ _ h h' => exact ⟨h.1, h'.2⟩

/-- For the tamed families the determinant line is that of operators for almost complex structures
alone. -/
theorem sq_of_detLineSign {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v}
    {K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X} {b b' : StripBorder d}
    {σ : ℤˣ} (h : DetLineSign {K | Signs.IsTamedTriangleFamily Tα Tβ Tγ K} ψ K r b K' r' b' σ)
    {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q) :
    K (stripPoint p) q (K (stripPoint p) q w) = -w ∧
      K' (stripPoint p) q (K' (stripPoint p) q w) = -w :=
  have h := isFramingOver_of_detLineSign h
  ⟨h.1.1.sq p hp q w, h.2.1.sq p hp q w⟩

/-- The determinant line has one sign between two framings at most, where a coherent system
exists. -/
theorem detLineSign_unique (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {r r' : StripRep d X} {b b' : StripBorder d} {σ σ' : ℤˣ}
    (h : DetLineSign 𝒦 ψ K r b K' r' b' σ) (h' : DetLineSign 𝒦 ψ K r b K' r' b' σ') : σ = σ' := by
  have e := (o.isCoherent.eq_mul ψ _ _ _ _ _ _ σ trivial h).symm.trans
    (o.isCoherent.eq_mul ψ _ _ _ _ _ _ σ' trivial h')
  refine Units.ext ?_
  rcases o.isCoherent.eq_one_or ψ K r b trivial (isFramingOver_of_detLineSign h).1 with h1 | h1 <;>
    rw [h1] at e <;> linarith

/-- Where no first corner has to be even, the systems are all coherent choices of signs. -/
theorem exists_sign_eq_iff {s : ∀ ⦃x y v : X⦄, TriangleClass Tα Tβ Tγ x y v → Prop}
    {sgn : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄,
      TriangleClass Tα Tβ Tγ (x : X) y v → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X →
        StripRep d X → StripBorder d → ℤ} :
    (∃ o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 ∅ s, o.sign = sgn) ↔
      IsTriangleDetOrientation oab obc oac Jab Jbc Jac 𝒦 s sgn :=
  ⟨fun ⟨o, h⟩ => h ▸ o.isCoherent,
    fun h => ⟨⟨sgn, h, fun _ _ _ _ _ _ _ _ _ _ _ _ hx => hx.elim⟩, rfl⟩⟩

/-- A coherent system for some classes is one for fewer classes. -/
theorem isTriangleDetOrientation_mono
    {s s' : ∀ ⦃x y v : X⦄, TriangleClass Tα Tβ Tγ x y v → Prop}
    {sgn : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄,
      TriangleClass Tα Tβ Tγ (x : X) y v → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X →
        StripRep d X → StripBorder d → ℤ}
    (hs : ∀ ⦃x y v : X⦄ (ψ : TriangleClass Tα Tβ Tγ x y v), s' ψ → s ψ)
    (h : IsTriangleDetOrientation oab obc oac Jab Jbc Jac 𝒦 s sgn) :
    IsTriangleDetOrientation oab obc oac Jab Jbc Jac 𝒦 s' sgn where
  eq_one_or _ _ _ ψ K r b h1 := h.eq_one_or ψ K r b (hs ψ h1)
  eq_mul _ _ _ ψ K r b K' r' b' σ h1 := h.eq_mul ψ K r b K' r' b' σ (hs ψ h1)
  glue_incoming _ _ _ _ φ ψ K r' r b' b R h1 h2 h3 h4 h5 h6 h7 h8 :=
    let ⟨T₀, hT⟩ := h.glue_incoming φ ψ K r' r b' b R (hs ψ h1) h2 h3 h4 h5 h6 h7 h8
    ⟨T₀, fun T hT' χ h9 => hT T hT' χ (hs χ h9)⟩
  glue_outgoing _ _ _ _ ψ φ K r r' b b' R h1 h2 h3 h4 h5 h6 h7 h8 :=
    let ⟨T₀, hT⟩ := h.glue_outgoing ψ φ K r r' b b' R (hs ψ h1) h2 h3 h4 h5 h6 h7 h8
    ⟨T₀, fun T hT' χ h9 => hT T hT' χ (hs χ h9)⟩
  exists_degree :=
    let ⟨g, hg, hc⟩ := h.exists_degree
    ⟨g, hg, fun _ _ _ _ ψ φ K r r' b b' R h1 h2 h3 h4 h5 h6 h7 h8 =>
      let ⟨T₀, hT⟩ := hc ψ φ K r r' b b' R (hs ψ h1) h2 h3 h4 h5 h6 h7 h8
      ⟨T₀, fun T hT' χ h9 => hT T hT' χ (hs χ h9)⟩⟩

/-- There is a system, and for each first corner `x₀` also one in which `x₀` is even, with the same
signs up to a unit of the first two corners. -/
def HasEvenSystems (oab : CoherentOrientation 𝒥ab Tα Tβ) (obc : CoherentOrientation 𝒥bc Tβ Tγ)
    (oac : CoherentOrientation 𝒥ac Tα Tγ) (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)) : Prop :=
  ∃ o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦, ∀ x₀ : ↥(Tα ∩ Tβ),
    ∃ (o' : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 {x₀}) (e : ↥(Tα ∩ Tβ) → ↥(Tβ ∩ Tγ) → ℤˣ),
      ∀ (x : ↥(Tα ∩ Tβ)) (y : ↥(Tβ ∩ Tγ)) (v : ↥(Tα ∩ Tγ))
        (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) K r b,
        o'.sign ψ K r b = e x y * o.sign ψ K r b

open FloerAnalysis.Orientation Signs in
/-- Reversing orientations of generators of the three pairs is again coherent: the sign of a
triangle changes by the three changes at its corners. -/
theorem exists_changeAtGenerators [T2Space X]
    (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    (f : ↥(Tα ∩ Tβ) → ℤˣ) (g : ↥(Tβ ∩ Tγ) → ℤˣ) (h : ↥(Tα ∩ Tγ) → ℤˣ) :
    ∃ o' : TriangleOrientation (changeAtGenerators oab f) (changeAtGenerators obc g)
        (changeAtGenerators oac h) Jab Jbc Jac 𝒦 G,
      ∀ (x : ↥(Tα ∩ Tβ)) (y : ↥(Tβ ∩ Tγ)) (v : ↥(Tα ∩ Tγ))
        (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (u : C(Metric.closedBall (0 : ℂ) 1, X)) (ε : ℤ),
        o.HasTriangleSign K ψ u ε →
          o'.HasTriangleSign K ψ u (((f x * g y * h v : ℤˣ) : ℤ) * ε) := by
  have sq : ∀ e : ℤˣ, e * e = 1 := Int.units_mul_self
  refine ⟨twistTriangle o (fun x y v _ => f x * g y * h v)
    (χab := fun x' x _ => f x' * f x) (χbc := fun y' y _ => g y' * g y)
    (χac := fun v v' _ => h v * h v') (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ => rfl) (fun x' x y v _ _ => ?_) (fun x y' y v _ _ => ?_)
    (fun x y v v' _ _ => ?_), ?_⟩
  · rw [show f x' * f x * (f x * g y * h v) = f x' * (f x * f x) * g y * h v by ac_rfl, sq, mul_one]
  · rw [show g y' * g y * (f x * g y * h v) = f x * g y' * (g y * g y) * h v by ac_rfl, sq, mul_one]
  · rw [show f x * g y * h v * (h v * h v') = f x * g y * (h v * h v) * h v' by ac_rfl, sq, mul_one]
  · rintro x y v ψ u ε ⟨h1, h2, r, b, hr, hm, hl, hm0, hn0, hb, rfl⟩
    exact ⟨h1, h2, r, b, hr, hm, hl, hm0, hn0, hb, rfl⟩

open TrianglePlane FloerAnalysis.Orientation in
/-- The systems for the lines of the plane at the angles `0`, `π/3`, `2π/3`: systems for the disks
of the three pairs and for the triangles of all tamed families, with the complex structure at the
corners. -/
abbrev LineSystem : Type :=
  Σ (oab : CoherentOrientation {J | IsTamedPath (lineAt 0) (lineAt (Real.pi / 3)) J}
      (lineAt 0) (lineAt (Real.pi / 3)))
    (obc : CoherentOrientation
      {J | IsTamedPath (lineAt (Real.pi / 3)) (lineAt (2 * (Real.pi / 3))) J}
      (lineAt (Real.pi / 3)) (lineAt (2 * (Real.pi / 3))))
    (oac : CoherentOrientation {J | IsTamedPath (lineAt 0) (lineAt (2 * (Real.pi / 3))) J}
      (lineAt 0) (lineAt (2 * (Real.pi / 3)))),
    TriangleOrientation oab obc oac flatPlanePath flatPlanePath flatPlanePath
      {K | Signs.IsTamedTriangleFamily (lineAt 0) (lineAt (Real.pi / 3))
        (lineAt (2 * (Real.pi / 3))) K} ∅

open TrianglePlane FloerAnalysis.Orientation in
/-- For either sign `ε` a system for the three lines gives the constant triangle at their crossing
the sign `ε`, and counts it with `ε` in its class: its equation linearised in the turning frame
is bijective, and it is alone in its class. -/
theorem plane_hasTriangleSign (ε : ℤˣ) :
    ∃ o : LineSystem,
      o.2.2.2.HasTriangleSign (x := crossing _ _) (y := crossing _ _) (v := crossing _ _)
          flatFamily planeClass (ContinuousMap.const _ 0) ε ∧
        o.2.2.2.signedCount flatFamily (crossing _ _) (crossing _ _) (crossing _ _)
          (fun φ => φ = planeClass) = ε := by
  obtain ⟨oab, obc, oac, o, δ, h⟩ := exists_plane_hasTriangleSign
  obtain ⟨o', h'⟩ := exists_changeAtGenerators (K := flatFamily) o (fun _ => ε * δ) (fun _ => 1)
    fun _ => 1
  have e : ((ε * δ * 1 * 1 : ℤˣ) : ℤ) * δ = ε := by
    rw [mul_one, mul_one, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]
  have hε := h' _ _ _ _ _ _ h
  rw [e] at hε
  refine ⟨⟨_, _, _, o'⟩, hε, ?_⟩
  rw [TriangleOrientation.signedCount, finsum_eq_single _ planeClass fun φ hφ => if_neg hφ,
    if_pos rfl, triangleModuli_flat, finsum_mem_singleton, o'.triangleSign_eq hε]

/-- The triangles in the classes with `P` are finitely many and each has a sign. -/
def AreSigned (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (P : TriangleClass Tα Tβ Tγ (x : X) y v → Prop) : Prop :=
  {u | ∃ ψ, P ψ ∧ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ}.Finite ∧
    ∀ ψ, P ψ → ∀ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ, ∃ ε, o.HasTriangleSign K ψ u ε

/-- Where every triangle counted has a sign and they are finitely many, the signed count is their
number modulo two. -/
theorem signedCount_mod_two (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    (P : TriangleClass Tα Tβ Tγ (x : X) y v → Prop) (h : AreSigned o K P) :
    (o.signedCount K x y v P : ZMod 2) =
      ({u | ∃ ψ, P ψ ∧ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ}.ncard : ZMod 2) := by
  classical
  obtain ⟨hfin, hsign⟩ := h
  set M := fun ψ => triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ with hM
  set U := {u | ∃ ψ, P ψ ∧ u ∈ M ψ} with hU
  have hdis : ∀ {ψ ψ' : TriangleClass Tα Tβ Tγ (x : X) y v} {u}, u ∈ M ψ → u ∈ M ψ' → ψ = ψ' :=
    fun ⟨_, h1, _⟩ ⟨_, h2, _⟩ => h1.symm.trans h2
  set W := {ψ | P ψ ∧ (M ψ).Nonempty} with hW
  have hWfin : W.Finite := by
    refine (hfin.biUnion fun u _ => ?_).subset
      (fun ψ ⟨hP, u, hu⟩ => mem_biUnion (show u ∈ U from ⟨ψ, hP, hu⟩)
        (show ψ ∈ {φ | u ∈ M φ} from hu))
    exact Set.Subsingleton.finite fun φ hφ φ' hφ' => hdis hφ hφ'
  have hUW : (⋃ ψ ∈ W, M ψ) = U := by
    ext u
    simp only [mem_iUnion, hW, hU, mem_ofPred_eq]
    exact ⟨fun ⟨ψ, h, hu⟩ => ⟨ψ, h.1, hu⟩, fun ⟨ψ, h, hu⟩ => ⟨ψ, ⟨h, u, hu⟩, hu⟩⟩
  have hMfin : ∀ ψ ∈ W, (M ψ).Finite := fun ψ hψ =>
    hfin.subset fun u hu => ⟨ψ, hψ.1, hu⟩
  have h1 : o.signedCount K x y v P = ∑ᶠ ψ ∈ W, ∑ᶠ u ∈ M ψ, o.triangleSign K ψ u := by
    refine finsum_congr fun ψ => ?_
    by_cases hψ : ψ ∈ W
    · rw [finsum_eq_if, if_pos hψ, if_pos hψ.1]
    · rw [finsum_eq_if, if_neg hψ]
      split_ifs with hP
      · refine finsum_mem_eq_zero_of_forall_eq_zero fun u hu => absurd ⟨hP, u, hu⟩ hψ
      · rfl
  have hone : ∀ ψ ∈ W, ∀ u ∈ M ψ, ((o.triangleSign K ψ u : ℤ) : ZMod 2) = 1 := fun ψ hψ u hu => by
    obtain ⟨ε, hε⟩ := hsign ψ hψ.1 u hu
    obtain ⟨-, h, e⟩ := sign_unique o hε hε
    rw [e]
    rcases h with rfl | rfl <;> decide
  rw [h1, finsum_mem_eq_finite_toFinset_sum _ hWfin, Int.cast_sum]
  calc ∑ ψ ∈ hWfin.toFinset, ((∑ᶠ u ∈ M ψ, o.triangleSign K ψ u : ℤ) : ZMod 2)
      = ∑ ψ ∈ hWfin.toFinset, ((M ψ).ncard : ZMod 2) := Finset.sum_congr rfl fun ψ hψ => by
        rw [Set.Finite.mem_toFinset] at hψ
        rw [finsum_mem_eq_finite_toFinset_sum _ (hMfin ψ hψ), Int.cast_sum,
          Finset.sum_congr rfl fun u hu => hone ψ hψ u ((hMfin ψ hψ).mem_toFinset.1 hu),
          Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ (hMfin ψ hψ)]
    _ = ((⋃ ψ ∈ W, M ψ).ncard : ZMod 2) := by
        rw [← Nat.cast_sum, ← finsum_mem_eq_finite_toFinset_sum _ hWfin,
          hWfin.ncard_biUnion hMfin fun ψ _ ψ' _ hne =>
            Set.disjoint_left.2 fun u hu hu' => hne (hdis hu hu')]
    _ = _ := by rw [hUW]

/-- Two triangles in two classes count with the sum of their signs, so opposite ones cancel. -/
theorem signedCount_pair (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    {ψ ψ' : TriangleClass Tα Tβ Tγ (x : X) y v} {u u' : C(Metric.closedBall (0 : ℂ) 1, X)}
    {ε ε' : ℤ} (hne : ψ ≠ ψ') (hM : triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ = {u})
    (hM' : triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ' = {u'}) (h : o.HasTriangleSign K ψ u ε)
    (h' : o.HasTriangleSign K ψ' u' ε') :
    o.signedCount K x y v (fun φ => φ = ψ ∨ φ = ψ') = ε + ε' := by
  classical
  rw [TriangleOrientation.signedCount]
  rw [finsum_eq_sum_of_support_subset _ (s := {ψ, ψ'}) fun φ hφ => by
    by_contra hc
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hc
    exact hφ (if_neg hc)]
  rw [Finset.sum_pair hne, if_pos (Or.inl rfl), if_pos (Or.inr rfl), hM, hM',
    finsum_mem_singleton, finsum_mem_singleton, o.triangleSign_eq h, o.triangleSign_eq h']

/-- Two opposite triangles in one class cancel. -/
theorem signedCount_cancel (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {u u' : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hne : u ≠ u') (hM : triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ = {u, u'})
    (h : o.HasTriangleSign K ψ u 1) (h' : o.HasTriangleSign K ψ u' (-1)) :
    o.signedCount K x y v (fun φ => φ = ψ) = 0 := by
  classical
  rw [TriangleOrientation.signedCount, finsum_eq_single _ ψ fun φ hφ => if_neg hφ, if_pos rfl,
    hM, finsum_mem_pair hne, o.triangleSign_eq h, o.triangleSign_eq h']
  rfl

/-- Reduced modulo two, the signed count at a level is the count of the triangles at that level. -/
theorem levelCount_mod_two {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {a b c : Fin d → Set S}
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
    {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
    {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {G : Set ↥(torus a ∩ torus b)}
    (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) (z : S)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)) (n : ℤ)
    (h : AreSigned o K (x := x) (y := y) (v := v) fun ψ =>
      (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ ∀ m, IsTriangleMultiplicity z ψ m ↔ m = n) :
    (o.levelCount z K x y v n : ZMod 2) = triangleLevelCount a b c z K x y v n := by
  rw [TriangleOrientation.levelCount, signedCount_mod_two o _ h]
  unfold triangleLevelCount
  simp only [and_assoc]

/-- The same for the triangles of one `Spin^c` structure: the signed count of the classes in the
inner sum of the triangle map lifts the coefficient of this map modulo two. -/
theorem signedCount_structure_mod_two {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {a b c : Fin d → Set S}
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
    {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
    {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {G : Set ↥(torus a ∩ torus b)}
    (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) (z : S)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)) (n : ℤ)
    (s : TriangleSpinClass a b c)
    (h : AreSigned o K (x := x) (y := y) (v := v) fun ψ => TriangleSpinClass.mk ψ = s ∧
      (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ ∀ m, IsTriangleMultiplicity z ψ m ↔ m = n) :
    (o.signedCount K x y v fun ψ => TriangleSpinClass.mk ψ = s ∧
      (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ ∀ m, IsTriangleMultiplicity z ψ m ↔ m = n :
        ℤ) = triangleLevelCount a b c z K x y v n (some s) := by
  rw [signedCount_mod_two o _ h]
  unfold triangleLevelCount
  simp only [and_assoc]

/-- The signed count at given corners sees only the system on the classes between them, so for
corners in one structure it is the count of the system of that structure. -/
theorem signedCount_congr (o o' : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    (h : ∀ ψ : TriangleClass Tα Tβ Tγ (x : X) y v, o.sign ψ = o'.sign ψ)
    (P : TriangleClass Tα Tβ Tγ (x : X) y v → Prop) :
    o.signedCount K x y v P = o'.signedCount K x y v P := by
  unfold TriangleOrientation.signedCount
  refine finsum_congr fun ψ => ?_
  have e : o.triangleSign K ψ = o'.triangleSign K ψ := funext fun u => by
    have hε : ∀ ε : ℤ, o.HasTriangleSign K ψ u ε = o'.HasTriangleSign K ψ u ε := fun ε => by
      show (_ ∧ _) = (_ ∧ _)
      rw [h ψ]
    unfold TriangleOrientation.triangleSign
    rw [hε 1, hε (-1)]
  rw [e]

end General

/-! ### One `Spin^c` structure -/

section Structure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S}

/-- Splicing disks at the corners keeps the `Spin^c` structure. -/
theorem structure_splice (s : TriangleSpinClass a b c) :
    (∀ {x x' y v : SymmetricProductSpace S d} (φ : WhitneyClass (torus a) (torus b) x' x)
        (ψ : TriangleClass (torus a) (torus b) (torus c) x y v),
      TriangleSpinClass.mk (spliceFirst φ ψ) = s ↔ TriangleSpinClass.mk ψ = s) ∧
      (∀ {x y y' v : SymmetricProductSpace S d} (φ : WhitneyClass (torus b) (torus c) y' y)
        (ψ : TriangleClass (torus a) (torus b) (torus c) x y v),
      TriangleSpinClass.mk (spliceSecond φ ψ) = s ↔ TriangleSpinClass.mk ψ = s) ∧
      ∀ {x y v v' : SymmetricProductSpace S d}
        (ψ : TriangleClass (torus a) (torus b) (torus c) x y v)
        (φ : WhitneyClass (torus a) (torus c) v v'),
      TriangleSpinClass.mk (spliceThird ψ φ) = s ↔ TriangleSpinClass.mk ψ = s := by
  refine ⟨fun {x x' y v} φ ψ => ?_, fun {x y y' v} φ ψ => ?_, fun {x y v v'} ψ φ => ?_⟩ <;>
    refine ((TriangleSpinClass.mk_eq_mk_iff ψ _).2 ?_).symm.congr_left <;>
    obtain ⟨hx, hy, hv⟩ := corners_mem ψ <;> obtain ⟨φ₁, h₁⟩ := exists_class_zero hx <;>
    obtain ⟨φ₂, h₂⟩ := exists_class_zero hy <;> obtain ⟨φ₃, h₃⟩ := exists_class_zero hv
  · refine ⟨φ, φ₂, φ₃, fun p hp => ?_⟩
    obtain ⟨hpa, hpb, hpc⟩ := notMem_of_notMem_iUnion hp
    obtain ⟨n, hn, -⟩ := existsUnique_isTriangleMultiplicity hpa hpb hpc ψ
    obtain ⟨k, hk⟩ := CLS.exists_hasClassMultiplicity hpa hpb φ
    refine ⟨n, k, 0, 0, hn, hk, h₂ p hpb, h₃ p hpa, ?_⟩
    simpa [add_comm] using isTriangleMultiplicity_spliceFirst hpa hpb hpc hk hn
  · refine ⟨φ₁, φ, φ₃, fun p hp => ?_⟩
    obtain ⟨hpa, hpb, hpc⟩ := notMem_of_notMem_iUnion hp
    obtain ⟨n, hn, -⟩ := existsUnique_isTriangleMultiplicity hpa hpb hpc ψ
    obtain ⟨k, hk⟩ := CLS.exists_hasClassMultiplicity hpb hpc φ
    refine ⟨n, 0, k, 0, hn, h₁ p hpa, hk, h₃ p hpa, ?_⟩
    simpa [add_comm] using isTriangleMultiplicity_spliceSecond hpa hpb hpc hk hn
  · refine ⟨φ₁, φ₂, φ, fun p hp => ?_⟩
    obtain ⟨hpa, hpb, hpc⟩ := notMem_of_notMem_iUnion hp
    obtain ⟨n, hn, -⟩ := existsUnique_isTriangleMultiplicity hpa hpb hpc ψ
    obtain ⟨k, hk⟩ := CLS.exists_hasClassMultiplicity hpa hpc φ
    refine ⟨n, 0, 0, k, hn, h₁ p hpa, h₂ p hpb, hk, ?_⟩
    simpa using isTriangleMultiplicity_spliceThird hpa hpb hpc hn hk

variable [T2Space (SymmetricProductSpace S d)]
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
  {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
  {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {G : Set ↥(torus a ∩ torus b)}

/-- The signs of `o'` are those of `o`, reversed for the structure `s` alone. -/
def IsReversed (s : TriangleSpinClass a b c)
    (o o' : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) : Prop :=
  ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c))
    (ψ : TriangleClass (torus a) (torus b) (torus c) x.1 y.1 v.1) K r b,
    (TriangleSpinClass.mk ψ = s → o'.sign ψ K r b = -o.sign ψ K r b) ∧
      (TriangleSpinClass.mk ψ ≠ s → o'.sign ψ K r b = o.sign ψ K r b)

open scoped Classical in
/-- A system for all `Spin^c` structures at once is a coherent system for the classes of each
structure, and the orientations of one structure can be reversed without those of the others. -/
theorem exists_reversed (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    (s : TriangleSpinClass a b c) :
    IsTriangleDetOrientation oab obc oac Jab Jbc Jac 𝒦 (fun _ _ _ ψ => TriangleSpinClass.mk ψ = s)
        o.sign ∧
      ∃ o', IsReversed s o o' := by
  refine ⟨isTriangleDetOrientation_mono (fun _ _ _ _ _ => trivial) o.isCoherent,
    Signs.twistTriangle o (fun _ _ _ ψ => if TriangleSpinClass.mk ψ = s then -1 else 1)
      (χab := fun _ _ _ => 1) (χbc := fun _ _ _ => 1) (χac := fun _ _ _ => 1)
      (fun _ _ _ _ _ _ _ _ _ => (one_mul _).symm) (fun _ _ _ _ _ _ _ _ _ => (one_mul _).symm)
      (fun _ _ _ _ _ _ _ _ _ => (one_mul _).symm) (fun _ _ _ _ φ ψ => ?_) (fun _ _ _ _ φ ψ => ?_)
      fun _ _ _ _ ψ φ => ?_, fun x y v ψ K r b => ?_⟩
  · exact (if_congr ((structure_splice s).1 φ ψ) rfl rfl).trans (one_mul _).symm
  · exact (if_congr ((structure_splice s).2.1 φ ψ) rfl rfl).trans (one_mul _).symm
  · exact (if_congr ((structure_splice s).2.2 ψ φ) rfl rfl).trans (mul_one _).symm
  · constructor <;> intro h <;>
      show ((if TriangleSpinClass.mk ψ = s then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) * o.sign ψ K r b = _ <;>
      simp [h]

end Structure

section Existence

open HeegaardFloer.CurveFamily FloerAnalysis.Orientation

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- Three families of smooth circles that cross pairwise and have no common point. -/
structure IsCircleTriple (a b c : Fin d → Circle → S) : Prop where
  isCurveFamily : IsCurveFamily a ∧ IsCurveFamily b ∧ IsCurveFamily c
  crosses : Crosses a b ∧ Crosses b c ∧ Crosses a c
  contMDiff : ∀ e ∈ ({a, b, c} : Set (Fin d → Circle → S)), ∀ k,
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => e k (Circle.exp θ)
  inter : ∀ i j k, range (a i) ∩ range (b j) ∩ range (c k) = ∅

/-- The systems for the disks of two families of circles and all tamed paths. -/
abbrev TamedSystem [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
    (a b : Fin d → Circle → S) : Type _ :=
  CoherentOrientation
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
      IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J}
    (torus (range ∘ a)) (torus (range ∘ b))

/-- Example: three families of smooth circles crossing pairwise without a common point have a system
at tamed paths, for all `Spin^c` structures.  For each first corner there is also one in which this
corner is even, whose signs are the same up to a unit of the first two corners. -/
theorem exists_system_curves [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)]
    [T2Space (SymmetricProductSpace S d)] {a b c : Fin d → Circle → S} (hd : 0 < d)
    (habc : IsCircleTriple a b c) :
    ∃ (oab : TamedSystem a b) (obc : TamedSystem b c) (oac : TamedSystem a c),
      ∀ Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) Jab →
        IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) Jbc →
          HasEvenSystems oab obc oac Jab Jbc Jac
            {K | FarFloer.Signs.IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b))
              (torus (range ∘ c)) K} := by
  obtain ⟨⟨ha, hb, hc⟩, ⟨hab, hbc, hac⟩, hs, hno⟩ := habc
  obtain ⟨oab, obc, oac, h⟩ := FloerTheory.TriangleSystems.exists_systems hd ha hb hc hab hbc hac
    (hs a (by simp)) (hs b (by simp)) (hs c (by simp)) hno
  refine ⟨oab, obc, oac, fun Jab Jbc Jac h1 h2 => ?_⟩
  obtain ⟨⟨o⟩, hg⟩ := h Jab Jbc Jac h1
  obtain ⟨g, hg⟩ := hg h2
  obtain ⟨e, he⟩ := o.exists_isTriangleDegree
  refine ⟨o, fun x₀ => ?_⟩
  have h' := FloerTheory.TriangleSystems.isTriangleDegree_add he hg (δ := fun _ => e x₀)
    fun _ _ _ _ _ _ _ => rfl
  refine ⟨.ofDegree _ h' fun x hx => ?_, fun _ y => g y ^ (e x₀).val, fun _ _ _ _ _ _ _ => rfl⟩
  obtain rfl := mem_singleton_iff.1 hx
  have := h'.corner x
  rwa [CharTwo.add_self_eq_zero] at this

/-- The determinant lines over the triangles of such circles are lines: there is one sign between
two framings at most. -/
theorem detLineSign_unique_curves [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)]
    [T2Space (SymmetricProductSpace S d)] {a b c : Fin d → Circle → S} (hd : 0 < d)
    (habc : IsCircleTriple a b c) {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
    {y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))} {v : ↥(torus (range ∘ a) ∩ torus (range ∘ c))}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 y.1 v.1}
    {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {r r' : StripRep d (SymmetricProductSpace S d)} {f f' : StripBorder d} {σ σ' : ℤˣ}
    (h : DetLineSign {K | FarFloer.Signs.IsTamedTriangleFamily (torus (range ∘ a))
      (torus (range ∘ b)) (torus (range ∘ c)) K} ψ K r f K' r' f' σ)
    (h' : DetLineSign {K | FarFloer.Signs.IsTamedTriangleFamily (torus (range ∘ a))
      (torus (range ∘ b)) (torus (range ∘ c)) K} ψ K r f K' r' f' σ') : σ = σ' := by
  obtain ⟨oab, obc, oac, ho⟩ := exists_system_curves hd habc
  obtain ⟨Jab, Jbc, Jac, -, -, h1, h2, -⟩ := (isFramingOver_of_detLineSign h).1.1.exists_endPaths
  obtain ⟨o, -⟩ := ho Jab Jbc Jac h1 h2
  exact detLineSign_unique o h h'

end Existence

/-! ### Triangles that are not constant -/

section Straight

open FloerAnalysis.ScaledTriangle FloerAnalysis.TriangleModel FurtherNotions.StraightTriangles

/-- The complex structure of the torus, at every point of the triangle. -/
abbrev torusFamily : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) :=
  fun _ => HeegaardFloer.complexStructure _

/-- The systems for three straight circles of the torus that cross pairwise once, with the complex
structure everywhere. -/
abbrev StraightSystem : Type :=
  Σ (oab : CoherentOrientation {complexStructurePath _} (torus (range ∘ curveA))
      (torus (range ∘ curveB)))
    (obc : CoherentOrientation {complexStructurePath _} (torus (range ∘ curveB))
      (torus (range ∘ curveC)))
    (oac : CoherentOrientation {complexStructurePath _} (torus (range ∘ curveA))
      (torus (range ∘ curveC))),
    TriangleOrientation oab obc oac (complexStructurePath _) (complexStructurePath _)
      (complexStructurePath _) {torusFamily} univ

/-- These circles have one class of triangles `ψ_m` for each integer `m`, with one holomorphic
triangle, which is not constant.  Every system gives it exactly one sign, `1` or `-1`, and counts
its class with this sign. -/
theorem straight_hasTriangleSign (o : StraightSystem) (m : ℤ) :
    ∃ (u : _) (ε : ℤˣ), triangleModuli 𝓘(ℝ, Fin 1 → ℂ) torusFamily (scaledClass m) = {u} ∧
      (∀ c, u ≠ ContinuousMap.const _ c) ∧
      (∀ ε' : ℤ, o.2.2.2.HasTriangleSign (x := firstCorner) (y := middleCorner) (v := lastCorner)
        torusFamily (scaledClass m) u ε' ↔ ε' = ε) ∧
      o.2.2.2.signedCount torusFamily firstCorner middleCorner lastCorner (· = scaledClass m) =
        ε := by
  obtain ⟨e, he⟩ := exists_hasSigns o.2.2.2 rfl
  obtain ⟨u, hu, h⟩ := he m
  refine ⟨u, e m, hu, ?_, fun ε' => ⟨fun h' => ?_, fun h' => h' ▸ h⟩, ?_⟩
  · rintro c rfl
    obtain ⟨⟨h1, -, h3, -⟩, -⟩ : ContinuousMap.const _ c ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
      torusFamily (scaledClass m) := hu.ge rfl
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1
      ((h1 ⟨-Complex.I, by simp⟩ rfl).symm.trans (h3 ⟨Complex.I, by simp⟩ rfl))
    have h4 : Circle.exp Real.pi = Circle.exp 0 := congrArg Prod.fst (congrFun hσ 0)
    have h5 := congrArg (fun z : Circle => (z : ℂ)) h4
    norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at h5
  · exact (o.2.2.2.triangleSign_eq h').symm.trans (o.2.2.2.triangleSign_eq h)
  · rw [TriangleOrientation.signedCount, finsum_eq_single _ (scaledClass m) fun φ hφ => if_neg hφ,
      if_pos rfl, hu, finsum_mem_singleton, o.2.2.2.triangleSign_eq h]

/-- Every choice of these signs is that of a system.  The classes `m` and `-1 - m` are those of
multiplicity `m (m + 1) / 2` at the basepoint, so this level counts with the sum of two signs,
which is zero when they are opposite; the other levels are empty. -/
theorem exists_straight_levelCount (e : ℤ → ℤˣ) :
    ∃ o : StraightSystem,
      (∀ m, o.2.2.2.signedCount torusFamily firstCorner middleCorner lastCorner
        (· = scaledClass m) = e m) ∧
      ∀ n : ℤ, (∀ m, 2 * n = m * (m + 1) → o.2.2.2.levelCount TorusTriple.basepoint torusFamily
          firstCorner middleCorner lastCorner n = e m + e (-1 - m)) ∧
        ((∀ m, 2 * n ≠ m * (m + 1)) → o.2.2.2.levelCount TorusTriple.basepoint torusFamily
          firstCorner middleCorner lastCorner n = 0) := by
  obtain ⟨oab, obc, oac, o, h⟩ := FurtherNotions.StraightTriangles.exists_system univ e
  refine ⟨⟨oab, obc, oac, o⟩, fun m => ?_, levelCount_eq o h⟩
  obtain ⟨u, hu, h'⟩ := h m
  rw [TriangleOrientation.signedCount, finsum_eq_single _ (scaledClass m) fun φ hφ => if_neg hφ,
    if_pos rfl, hu, finsum_mem_singleton, o.triangleSign_eq h']

/-- A triangle that is not rigid has no sign.  The complex structure has a holomorphic triangle
between two of these circles and a round one that covers three quarters of a disk; with its reflex
corner it lies in a class of index one. -/
theorem hasNoSign_reflex :
    ∃ (x : ↥(torus (range ∘ curveA) ∩ torus (range ∘ curveB)))
      (y : ↥(torus (range ∘ curveB) ∩ torus (range ∘ roundCurve)))
      (v : ↥(torus (range ∘ curveA) ∩ torus (range ∘ roundCurve)))
      (ψ : TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB))
        (torus (range ∘ roundCurve)) x.1 y.1 v.1) (u : _),
      u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ) torusFamily ψ ∧
      IsTriangleIndex (range ∘ curveA) (range ∘ curveB) (range ∘ roundCurve) ψ 1 ∧
      HasNoSign torusFamily ψ u := by
  obtain ⟨x, y, v, ψ, u, hu, hψ, h⟩ := exists_not_hasTriangleSign
  exact ⟨x, y, v, ψ, u, hu, hψ, h⟩

end Straight

end FarFloer.ContactIndependence.TriangleOrientationTest

/-! ### The source's order, and orientations of families -/

namespace Supplements.TriangleOrientationTest

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis SingularInstanton FarFloer.ContactIndependence
open TriangleOrientation Published2.DetOrientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ Tγ : Set X}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X} {b b' : StripBorder d} {R : ℝ}

/-- The border `b` frames the operator of the triangle `r`. -/
def FramesTriangle (b : StripBorder d) (r : StripRep d X)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d) (triangleForms d)

/-- The border `b` frames the operator of the disk `r`. -/
def FramesDisk (b : StripBorder d) (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    Prop :=
  b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)

/-- A framing in two blocks has, with the blocks exchanged, the sign of the exchange of the two
lines. -/
theorem sign_append_comm (hd : d ≠ 0) (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    (χ : TriangleClass Tα Tβ Tγ (x : X) y v) (hK : K ∈ 𝒦) (hr : IsOverTriangle r K χ)
    (h : FramesTriangle (b'.append b) r K) {z : ℤ}
    (hz : o.sign χ K r (b'.append b) = StripRep.gluingSign b' b z) :
    o.sign χ K r (b.append b') =
      StripRep.gluingSign b b' ((-1) ^ ((b.m + b.n) * (b'.m + b'.n)) * z) := by
  obtain ⟨h', e⟩ := Orientation.relSign_append_comm
    (U0 := FarFloer.Signs.triangleSectionSubmodule d)
    (T0 := FarFloer.Signs.triangleTargetSubmodule d) (Q0 := triangleForms d)
    (FarFloer.Signs.isLinearMap_triangleOperator r K) (f := b) (c := b') h
  have h1 := o.sign_mul_relSign χ K r (b'.append b) (b.append b') hK hr h h'
  have e' : relSign (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d) (b'.append b) (b.append b') = (-1) ^ (b.m * b'.m + b.n * b'.n) := by
    exact (relSign_comm (U0 := FarFloer.Signs.triangleSectionSubmodule d)
      (T0 := FarFloer.Signs.triangleTargetSubmodule d)
      (FarFloer.Signs.isLinearMap_triangleOperator r K)).trans e
  have key : ∀ e f : ℕ, ((-1 : ℤ)) ^ (2 * e + f) = (-1) ^ f := fun e f => by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [h1, hz, e', mul_comm]
  simp only [StripRep.gluingSign, if_neg hd, ← mul_assoc, ← pow_add]
  rw [show b.m * b'.m + b.n * b'.n + b'.m * (b.m + b.n) =
      2 * (b.m * b'.m) + (b.n * b'.n + b'.m * b.n) by ring,
    show b.m * (b'.m + b'.n) + (b.m + b.n) * (b'.m + b'.n) =
      2 * (b.m * b'.m + b.m * b'.n) + (b.n * b'.n + b'.m * b.n) by ring, key, key]

/-- **The source's order at the first corner.**  With the triangle written first, as in
`o(ψ + φ₁) = o(ψ) ∧ o(φ₁)`, a disk spliced at the first corner multiplies the orientation up to the
sign of exchanging the two lines, which is `1` for a disk of even index. -/
theorem sign_glue_incoming_source (hd : d ≠ 0)
    (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) {x' : ↥(Tα ∩ Tβ)}
    (φ : WhitneyClass Tα Tβ (x' : X) x) (ψ : TriangleClass Tα Tβ Tγ (x : X) y v)
    (hJ : Jab ∈ 𝒥ab) (hK : K ∈ 𝒦) (hφ : r'.IsOver φ) (hψ : IsOverTriangle r K ψ)
    (hs' : r'.IsStaticBeyond R) (hs : IsTriangleStatic r K Jab Jbc Jac R)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, r'.frame (s, R) = r.frame (s, -R))
    (hb' : FramesDisk b' r' Jab) (hb : FramesTriangle b r K) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x' : X) y v,
      IsOverTriangle (glueIncoming r' r T) K χ →
      FramesTriangle ((incomingBorder b' T).append b) (glueIncoming r' r T) K →
        o.sign χ K (glueIncoming r' r T) (b.append (incomingBorder b' T)) =
          StripRep.gluingSign b b' ((-1) ^ ((b.m + b.n) * (b'.m + b'.n)) *
            (o.sign ψ K r b * oab.sign φ Jab r' b')) := by
  obtain ⟨T₀, h⟩ := o.hasIncomingLaw φ ψ K r' r b' b R hJ hK hφ hψ hs' hs hf hb' hb
  refine ⟨T₀, fun T hT χ hχ hfr => ?_⟩
  rw [mul_comm (o.sign ψ K r b)]
  exact sign_append_comm hd o χ hK hχ hfr (h T hT χ hχ)

/-- **The source's order at the middle corner.**  With the triangle written first, as in
`o(ψ + φ₂) = o(ψ) ∧ o(φ₂)`, a disk spliced at the middle corner multiplies the orientation up to
the signs of passing the triangle and the first corner, which are `1` for a disk of even index. -/
theorem sign_glue_corner_source (hd : d ≠ 0)
    (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) {y' : ↥(Tβ ∩ Tγ)}
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (φ : WhitneyClass Tβ Tγ (y' : X) y)
    (hJ : Jbc ∈ 𝒥bc) (hK : K ∈ 𝒦) (hψ : IsOverTriangle r K ψ) (hφ : r'.IsOver φ)
    (hs : IsTriangleStatic r K Jab Jbc Jac R) (hs' : r'.IsStaticBeyond R)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, r'.frame (s, R) = (cornerRep r K).frame (s, -R))
    (hb : FramesTriangle b r K) (hb' : FramesDisk b' r' Jbc) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y' v,
      IsOverTriangle (glueCorner r r' Jbc T) K χ →
      FramesTriangle ((cornerBorder r' Jbc b' T).append b) (glueCorner r r' Jbc T) K →
        o.sign χ K (glueCorner r r' Jbc T) (b.append (cornerBorder r' Jbc b' T)) =
          StripRep.gluingSign b b'
            ((-1) ^ ((b.m + b.n + (o.degree x).val) * (b'.m + b'.n)) *
              (o.sign ψ K r b * obc.sign φ Jbc r' b')) := by
  obtain ⟨T₀, h⟩ := o.hasCornerLaw x ψ φ K r r' b b' R hJ hK hψ hφ hs hs' hf hb hb'
  refine ⟨T₀, fun T hT χ hχ hfr => ?_⟩
  rw [mul_comm (o.sign ψ K r b), add_mul, pow_add, mul_assoc]
  exact sign_append_comm hd o χ hK hχ hfr (h T hT χ hχ)

/-- The signs of framings over the classes of Whitney triangles. -/
abbrev Signs (Tα Tβ Tγ : Set X) : Type _ :=
  ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄, TriangleClass Tα Tβ Tγ (x : X) y v →
    EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X → StripRep d X → StripBorder d → ℤ

/-- Over each class the signs of a coherent system are an orientation. -/
theorem isClassOrientation {s : ∀ ⦃x y v : X⦄, TriangleClass Tα Tβ Tγ x y v → Prop}
    {sgn : Signs (d := d) Tα Tβ Tγ}
    (h : IsTriangleDetOrientation oab obc oac Jab Jbc Jac 𝒦 s sgn)
    {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} (hψ : s ψ) :
    TriangleRatio.IsClassOrientation 𝒦 ψ (sgn ψ) :=
  ⟨fun K r b => h.eq_one_or ψ K r b hψ, fun K r b K' r' b' σ => h.eq_mul ψ K r b K' r' b' σ hψ⟩

/-- Over a continuous family of triangles of one class whose operators are a continuous family of
Fredholm operators, the signs are an orientation of the determinant line bundle of this family. -/
theorem isOrientation_of_isTriangleDetOrientation {P : Type*} [TopologicalSpace P]
    [LocallyPathConnectedSpace P] {s : ∀ ⦃x y v : X⦄, TriangleClass Tα Tβ Tγ x y v → Prop}
    {sgn : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄,
      TriangleClass Tα Tβ Tγ (x : X) y v → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X →
        StripRep d X → StripBorder d → ℤ}
    (h : IsTriangleDetOrientation oab obc oac Jab Jbc Jac 𝒦 s sgn)
    {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} (hψ : s ψ)
    (K : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : P → StripRep d X)
    (hr : ∀ p, K p ∈ 𝒦 ∧ IsOverTriangle (r p) (K p) ψ)
    (hc : ∀ (p q : P) (γ : Path p q), ContinuousOn (fun t => K (γ.extend t)) (Icc 0 1) ∧
      IsContinuousTriangleFamily (fun t => r (γ.extend t)) (fun t => K (γ.extend t)) (x : X) y v)
    (hD : IsFredholmFamily (fun p => triangleOperator (r p) (K p)) (triangleSections d)
      (triangleTargets d) (triangleForms d)) :
    IsOrientation (fun p => triangleOperator (r p) (K p)) (triangleSections d) (triangleTargets d)
      (triangleForms d) fun p => sgn ψ (K p) (r p) :=
  { hD with
    eq_one_or := fun p b hb => h.eq_one_or ψ (K p) (r p) b hψ ⟨(hr p).1, (hr p).2, hb⟩
    transport := fun p q γ b b' σ hb hb' hσ => by
      have hb₀ : b.IsFraming (triangleOperator (r (γ.extend 0)) (K (γ.extend 0)))
          (triangleSections d) (triangleTargets d) (triangleForms d) := by simpa using hb
      have hb₁ : b'.IsFraming (triangleOperator (r (γ.extend 1)) (K (γ.extend 1)))
          (triangleSections d) (triangleTargets d) (triangleForms d) := by simpa using hb'
      obtain ⟨σ, rfl⟩ := hσ.isUnit (U0 := FarFloer.Signs.triangleSectionSubmodule d)
        (T0 := FarFloer.Signs.triangleTargetSubmodule d)
        (fun t _ => FarFloer.Signs.isLinearMap_triangleOperator (r (γ.extend t)) (K (γ.extend t)))
        hb₀ hb₁
      simpa using h.eq_mul ψ _ _ b _ _ b' σ hψ
        (.deform (fun t => K (γ.extend t)) (fun t => r (γ.extend t)) b b' σ (fun t _ => hr _)
          (hc p q γ).1 (hc p q γ).2 ⟨(hr _).1, (hr _).2, hb₀⟩ ⟨(hr _).1, (hr _).2, hb₁⟩ hσ) }

section Ratio

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n}
  {𝒥ab 𝒥bc 𝒥ac 𝒥ab' 𝒥bc' 𝒥ac' :
    Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {oab' : CoherentOrientation 𝒥ab' (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc' : CoherentOrientation 𝒥bc' (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac' : CoherentOrientation 𝒥ac' (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {G G' : Set (D.Generator i j)}

/-- For three curve families of a diagram and given paths of structures at the corners, **an
orientation over one class of triangles is determined up to one unit**, the same one at all
families of structures with these paths: coherent systems, compatible with any systems for disks,
differ over each class by a unit. -/
theorem exists_unit_orientation (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    {𝒥ab 𝒥bc 𝒥ac 𝒥ab' 𝒥bc' 𝒥ac' :
      Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
    {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
    {oab' : CoherentOrientation 𝒥ab' (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    {obc' : CoherentOrientation 𝒥bc' (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
    {oac' : CoherentOrientation 𝒥ac' (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
    {s : ∀ ⦃x y v : SymmetricProductSpace D.Surface D.d⦄,
      TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y v → Prop}
    {sgn sgn' : ∀ ⦃x : ↥(torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j))⦄
      ⦃y : ↥(torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l))⦄
      ⦃v : ↥(torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve l))⦄,
      TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) (x : SymmetricProductSpace D.Surface D.d) y v →
        EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) →
          StripRep D.d (SymmetricProductSpace D.Surface D.d) → StripBorder D.d → ℤ}
    (h : IsTriangleDetOrientation oab obc oac Jab Jbc Jac
      (TriangleRatio.families Δ i j l Jab Jbc Jac) s sgn)
    (h' : IsTriangleDetOrientation oab' obc' oac' Jab Jbc Jac
      (TriangleRatio.families Δ i j l Jab Jbc Jac) s sgn')
    {x : ↥(torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j))}
    {y : ↥(torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l))}
    {v : ↥(torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve l))}
    (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (x : SymmetricProductSpace D.Surface D.d) y v) (hψ : s ψ) :
    ∃ ε : ℤˣ, ∀ K ∈ TriangleRatio.families Δ i j l Jab Jbc Jac, ∀ r, IsOverTriangle r K ψ →
      ∀ b, FramesTriangle b r K → sgn' ψ K r b = ε * sgn ψ K r b :=
  TriangleRatio.exists_isRatioAt_forall Δ hij hjl hil hab hbc hac (isClassOrientation h hψ)
    (isClassOrientation h' hψ)

end Ratio

end Supplements.TriangleOrientationTest

end
