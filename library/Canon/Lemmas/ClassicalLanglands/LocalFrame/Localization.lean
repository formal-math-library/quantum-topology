/-
Restriction of differential frames to basic open subsets.
-/
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame

/-!
# Differential frames on basic open subsets

Coordinates on an affine open restrict to coordinates on its basic open subsets, and the frames of
`D_X` that they give correspond under restriction: functions restrict, lifts of derivations go to
lifts, and normal forms are mapped coefficientwise.

## Main results

* `DerivedGeometry.restrictOperators_coeff`, `DerivedGeometry.restrictOperators_op`.
* `DerivedGeometry.restrictOperators_nf`: normal forms restrict coefficientwise.
-/

universe u

noncomputable section

namespace DerivedGeometry

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}

attribute [local instance] sectionsAlgebra

variable (g : Γ(X.left, U))

include hU in
omit [CharZero k] in
/-- The coordinates on the basic open subset of a function. -/
def basicOpenCoordinates (c : CoordinateSystem k Γ(X.left, U) (Fin n)) :
    CoordinateSystem k Γ(X.left, X.left.basicOpen g) (Fin n) :=
  letI := restrictionAlgebra X (X.left.basicOpen_le g)
  haveI := isScalarTower_restriction X (X.left.basicOpen_le g)
  haveI : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
    hU.isLocalization_basicOpen g
  c.localization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g)

variable (c : CoordinateSystem k Γ(X.left, U) (Fin n))

omit [CharZero k] in
theorem deriv_basicOpenCoordinates (i : Fin n) (a : Γ(X.left, U)) :
    (basicOpenCoordinates X hU g c).deriv i (restrictSections X (X.left.basicOpen_le g) a) =
      restrictSections X (X.left.basicOpen_le g) (c.deriv i a) :=
  letI := restrictionAlgebra X (X.left.basicOpen_le g)
  haveI := isScalarTower_restriction X (X.left.basicOpen_le g)
  haveI : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
    hU.isLocalization_basicOpen g
  c.deriv_localization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) i a

/-- The frame of the basic open subset. -/
abbrev differentialFrameBasicOpen :
    DifferentialFrame Γ(X.left, X.left.basicOpen g)
      (differentialOperatorsOn X (X.left.basicOpen g)) n :=
  differentialFrameOn X (hU.basicOpen g) (basicOpenCoordinates X hU g c)

/-- Functions as operators restrict to the restricted functions. -/
theorem restrictOperators_coeff (a : Γ(X.left, U)) :
    restrictOperators X (X.left.basicOpen_le g) ((differentialFrameOn X hU c).coeff a) =
      (differentialFrameBasicOpen X hU g c).coeff
        (restrictSections X (X.left.basicOpen_le g) a) := by
  rw [coe_differentialFrameOn_coeff, coe_differentialFrameOn_coeff]
  refine Subtype.ext (funext fun V => ?_)
  rw [restrictOperators_apply]
  exact (congrArg (Algebra.lsmul k k _)
    (restrictSections_restrictSections X (X.left.basicOpen_le g) V.2 a)).symm

/-- The value on `U` of the lift of a coordinate derivation. -/
theorem differentialFrameOn_op_apply (i : Fin n) (a : Γ(X.left, U)) :
    ((differentialFrameOn X hU c).op i).1 ⟨U, le_rfl⟩ a = c.deriv i a :=
  LinearMap.congr_fun (congrArg Subtype.val
    ((AlgEquiv.ofBijective _ (evalOperators_bijective X hU c)).apply_symm_apply
      (c.differentialFrame.op i))) a

/-- The lifts of the coordinate derivations restrict to those on the basic open subset. -/
theorem restrictOperators_op (i : Fin n) :
    restrictOperators X (X.left.basicOpen_le g) ((differentialFrameOn X hU c).op i) =
      (differentialFrameBasicOpen X hU g c).op i := by
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have := isScalarTower_restriction X (X.left.basicOpen_le g)
  have : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
    hU.isLocalization_basicOpen g
  refine evalOperators_injective X (hU.basicOpen g) (Subtype.ext ?_)
  have hB : IsCompact (X.left.basicOpen g : Set X.left) := (hU.basicOpen g).isCompact
  obtain ⟨m, hm⟩ := (evalOperators X hB
    (restrictOperators X (X.left.basicOpen_le g) ((differentialFrameOn X hU c).op i))).2
  obtain ⟨m', hm'⟩ := (evalOperators X hB ((differentialFrameBasicOpen X hU g c).op i)).2
  have h := ((hm.restrictScalars (A := Γ(X.left, U))).mono (le_max_left m m')).add
    (((hm'.restrictScalars (A := Γ(X.left, U))).smul (-1 : k)).mono (le_max_right m m'))
  have h0 := h.eq_zero_of_localization (Submonoid.powers g)
    (fun a ha b hb => by
      rw [Algebra.smul_def] at hb
      exact (IsLocalization.map_units _ (⟨a, ha⟩ : Submonoid.powers g)).mul_right_eq_zero.1 hb)
    fun a => by
      change ((differentialFrameOn X hU c).op i).1 ⟨X.left.basicOpen g, X.left.basicOpen_le g⟩
          (restrictSections X (X.left.basicOpen_le g) a) +
        (-1 : k) • ((differentialFrameBasicOpen X hU g c).op i).1 ⟨X.left.basicOpen g, le_rfl⟩
          (restrictSections X (X.left.basicOpen_le g) a) = 0
      rw [← ((differentialFrameOn X hU c).op i).2.1 ⟨U, le_rfl⟩
          ⟨X.left.basicOpen g, X.left.basicOpen_le g⟩ (X.left.basicOpen_le g),
        differentialFrameOn_op_apply, differentialFrameOn_op_apply, deriv_basicOpenCoordinates,
        neg_one_smul, add_neg_cancel]
  refine LinearMap.ext fun x => ?_
  have h1 := LinearMap.congr_fun h0 x
  rwa [LinearMap.add_apply, LinearMap.smul_apply, neg_one_smul, LinearMap.zero_apply,
    add_neg_eq_zero] at h1

/-- Normal forms restrict coefficient by coefficient. -/
theorem restrictOperators_nf (p : MvPolynomial (Fin n) Γ(X.left, U)) :
    restrictOperators X (X.left.basicOpen_le g) ((differentialFrameOn X hU c).nf p) =
      (differentialFrameBasicOpen X hU g c).nf
        (MvPolynomial.map (restrictSections X (X.left.basicOpen_le g)).toRingHom p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C, DifferentialFrame.nf_C, DifferentialFrame.nf_C,
      restrictOperators_coeff]
    rfl
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, DifferentialFrame.nf_mul_X, hp, restrictOperators_op]

end DerivedGeometry
