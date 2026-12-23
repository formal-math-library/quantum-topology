/-
Tests for the intersection form on the middle cohomology modulo torsion.
-/
import Canon.Bordism.IntersectionFormModTorsion
import Canon.Bordism.Lagrangian.Sanity
import Canon.Lemmas.LinearAlgebra.TorsionQuotientBilinear
import Canon.Lemmas.Manifold.FundamentalCycleGenerates
import Canon.Lemmas.TopManifold.Closed

/-!
# Tests for the intersection form modulo torsion

For the topological notion `TopManifold.IsIntersectionForm`:

* every fundamental cycle of a closed manifold has exactly one form (`existsUnique_top`), which
  is symmetric up to `(-1) ^ k` (`top_apply_symm`) and changes sign with the cycle
  (`top_neg_iff`);
* a closed smooth oriented manifold is an example, with its cup product pairing as form
  (`isClosedManifold_carrier`, `isFundamentalCycle_of_smooth`, `top_iff_smooth`);
* the torus has the hyperbolic form and the point the form `(1)` (`top_flatTorus_value`,
  `top_flatTorus_unimodular`, `top_point`); the zero chain of the torus is no fundamental cycle
  (`not_isFundamentalCycle_zero_flatTorus`), so that no form is taken on it
  (`not_exists_isIntersectionForm_zero_cycle`).

For a closed oriented smooth manifold `M` of dimension `2k`, the form of `IsCupPairing` on the
integral cohomology of degree `k` descends to the quotient by the torsion:

* exactly one form `Q` on the quotient has a composition with the quotient maps that is the cup
  product pairing of `M` (`existsUnique_isCupPairing_mkQ`), so the value does not depend on the
  representatives of the classes modulo torsion, nor on the fundamental cycle.
* It is symmetric for `k` even and skew-symmetric for `k` odd
  (`apply_eq_neg_one_pow_mul_apply`, `apply_comm_of_even`,
  `apply_eq_neg_of_odd`), it vanishes on the diagonal for a surface (`apply_self_of_surface`),
  and it changes sign with the orientation (`isCupPairing_mkQ_reverse_iff`).
* The torus `ℝ² / ℤ²`: the classes of the two winding classes pair to `1` and `-1`
  (`flatTorus_apply_windingClassOne_windingClassTwo`, `flatTorus_apply_windingClass`), they span
  the cohomology modulo torsion (`flatTorus_eq_smul_add_smul`), and the form is unimodular: every
  integral functional is the pairing with exactly one class (`flatTorus_bijective`).  The zero
  form, the opposite form and the transposed form are not the intersection form of the torus
  (`not_isCupPairing_mkQ_flatTorus`).
* The positive point has the form `(1)` and the negative point the form `(-1)`
  (`point_apply`, `negPoint_apply`); the sphere of dimension two has the zero form on the zero
  group (`isCupPairing_mkQ_sphere_iff`).
-/

namespace BordismB.IntersectionFormModTorsionSanity

open AlgebraicTopology Manifold.FlatTorus
open scoped Manifold
open Module CategoryTheory

section General

variable {k : ℕ} {M : ClosedOrientedManifold (k + k)}
  {Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ k ⧸
    Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ k))}

/-- **A closed oriented manifold of dimension `2k` has exactly one intersection form** on its
integral cohomology of degree `k` modulo torsion: the cup product pairing exists, is unique and
vanishes on the torsion classes.  So the value `⟨a ∪ b, [M]⟩` does not depend on the
representatives `a` and `b` of the classes modulo torsion. -/
theorem existsUnique_isCupPairing_mkQ (M : ClosedOrientedManifold (k + k)) :
    ∃! Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ k ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ k)), M.IsCupPairing ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) := by
  obtain ⟨β, hβ, huniq⟩ :=
    ClosedOrientedManifold.existsUnique_isCupPairing (p := k) (q := k) M ℤ
  have e : β.torsionQuotient₂.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _) = β :=
    LinearMap.ext fun a => LinearMap.ext fun b => rfl
  refine ⟨β.torsionQuotient₂, (congrArg (M.IsCupPairing ℤ) e).mpr hβ, ?_⟩
  intro Q' hQ'
  have e' := huniq _ hQ'
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact LinearMap.congr_fun (LinearMap.congr_fun e' a) b

/-- **The symmetry of the intersection form**: `Q(x, y) = (-1) ^ k Q(y, x)` in dimension
`2k`. -/
theorem apply_eq_neg_one_pow_mul_apply
    (h : M.IsCupPairing ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    (x y : singularCohomologyB ℤ M.carrier ℤ k ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ k)) :
    Q x y = (-1) ^ k * Q y x := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact h.apply_eq_neg_one_pow_mul_apply a b

/-- In dimension `4ℓ`, that is for `k` even, the intersection form is symmetric. -/
theorem apply_comm_of_even (hk : Even k)
    (h : M.IsCupPairing ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    (x y : singularCohomologyB ℤ M.carrier ℤ k ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ k)) :
    Q x y = Q y x := by
  rw [apply_eq_neg_one_pow_mul_apply h x y, hk.neg_one_pow, one_mul]

/-- In dimension `4ℓ + 2`, that is for `k` odd, the intersection form is skew-symmetric. -/
theorem apply_eq_neg_of_odd (hk : Odd k)
    (h : M.IsCupPairing ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    (x y : singularCohomologyB ℤ M.carrier ℤ k ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ k)) :
    Q x y = -Q y x := by
  rw [apply_eq_neg_one_pow_mul_apply h x y, hk.neg_one_pow,
    neg_one_mul]

/-- Reversing the orientation of `M` changes the sign of its intersection form. -/
theorem isCupPairing_mkQ_reverse_iff
    (Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ k ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ k))) :
    M.reverse.IsCupPairing (p := k) (q := k) ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) ↔ M.IsCupPairing ℤ
      ((-Q).compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) := by
  have e : (-Q).compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _) =
      -Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _) :=
    LinearMap.ext fun a => LinearMap.ext fun b => rfl
  rw [e]
  exact ClosedOrientedManifold.isCupPairing_reverse_iff (M := M) (p := k) (q := k) _

end General

section Surface

variable {S : ClosedOrientedManifold 2}
  {Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1 ⧸
    Submodule.torsion ℤ (singularCohomologyB ℤ S.carrier ℤ 1))}

/-- The intersection form of a closed oriented surface vanishes on the diagonal. -/
theorem apply_self_of_surface
    (h : S.IsCupPairing (p := 1) (q := 1) ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    (x : singularCohomologyB ℤ S.carrier ℤ 1 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ S.carrier ℤ 1)) :
    Q x x = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact h.apply_self_of_surface a

end Surface

section Torus

/-- **The torus `ℝ² / ℤ²`**, with its standard orientation: a form is its intersection form
exactly when its value on the classes modulo torsion of `a` and `b` is
`p₁(a) p₂(b) - p₂(a) p₁(b)`, where `p₁` and `p₂` are the periods of a class along the lower side
and along the left side of the unit square. -/
theorem isCupPairing_mkQ_flatTorus_iff
    (Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1))) :
    flatTorus.IsCupPairing (p := 1) (q := 1) ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) ↔
      ∀ a b : singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1,
        Q (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
          periodOne ℤ a * periodTwo ℤ b - periodTwo ℤ a * periodOne ℤ b := by
  constructor
  · intro h a b
    have e : Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _) = periodForm ℤ :=
      (ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := 1) flatTorus ℤ).unique
        h (isIntersectionForm_flatTorus_periodForm ℤ)
    exact LinearMap.congr_fun (LinearMap.congr_fun e a) b
  · intro h
    have e : Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _) = periodForm ℤ :=
      LinearMap.ext fun a => LinearMap.ext fun b => h a b
    exact (congrArg (flatTorus.IsCupPairing (p := 1) (q := 1) ℤ) e).mpr
      (isIntersectionForm_flatTorus_periodForm ℤ)

/-- The intersection form of the torus takes the value `1` on the classes modulo torsion of the
first and the second winding class, in this order. -/
theorem flatTorus_apply_windingClassOne_windingClassTwo :
    ∀ Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)),
      flatTorus.IsCupPairing (p := 1) (q := 1) ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) →
        Q (Submodule.Quotient.mk (windingClassOne ℤ))
          (Submodule.Quotient.mk (windingClassTwo ℤ)) = 1 := by
  intro Q h
  rw [(isCupPairing_mkQ_flatTorus_iff Q).1 h, periodOne_windingClassOne,
    periodTwo_windingClassTwo, periodTwo_windingClassOne, periodOne_windingClassTwo]
  norm_num

/-- The other entries of the matrix of the intersection form of the torus on the classes of the
two winding classes: it is the hyperbolic form with matrix `[[0, 1], [-1, 0]]`. -/
theorem flatTorus_apply_windingClass :
    ∀ Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)),
      flatTorus.IsCupPairing (p := 1) (q := 1) ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) →
        Q (Submodule.Quotient.mk (windingClassTwo ℤ))
            (Submodule.Quotient.mk (windingClassOne ℤ)) = -1 ∧
          Q (Submodule.Quotient.mk (windingClassOne ℤ))
            (Submodule.Quotient.mk (windingClassOne ℤ)) = 0 ∧
          Q (Submodule.Quotient.mk (windingClassTwo ℤ))
            (Submodule.Quotient.mk (windingClassTwo ℤ)) = 0 := by
  intro Q h
  have hQ := (isCupPairing_mkQ_flatTorus_iff Q).1 h
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [hQ]
    simp only [periodOne_windingClassOne, periodTwo_windingClassTwo, periodTwo_windingClassOne,
      periodOne_windingClassTwo]
    norm_num

/-- **The two winding classes span the cohomology of the torus modulo torsion**, with the
coefficients given by the intersection form: `x = Q(x, w₂) w₁ + Q(w₁, x) w₂`. -/
theorem flatTorus_eq_smul_add_smul :
    ∀ Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)),
      flatTorus.IsCupPairing (p := 1) (q := 1) ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) →
        ∀ x, x = Q x (Submodule.Quotient.mk (windingClassTwo ℤ)) •
            Submodule.Quotient.mk (windingClassOne ℤ) +
          Q (Submodule.Quotient.mk (windingClassOne ℤ)) x •
            Submodule.Quotient.mk (windingClassTwo ℤ) := by
  intro Q h x
  have hQ := (isCupPairing_mkQ_flatTorus_iff Q).1 h
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [hQ, hQ, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_add]
  refine congrArg Submodule.Quotient.mk ?_
  have hv := eq_periodForm_smul_add_periodForm_smul ℤ v
  rw [periodForm_apply, periodForm_apply] at hv
  exact hv

/-- The intersection form of the torus is skew-symmetric. -/
theorem flatTorus_apply_eq_neg :
    ∀ Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)),
      flatTorus.IsCupPairing (p := 1) (q := 1) ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) → ∀ x y, Q x y = -Q y x :=
  fun _ h => apply_eq_neg_of_odd (M := flatTorus) (k := 1) odd_one h

/-- **The intersection form of the torus is unimodular**: every integral functional on the
cohomology modulo torsion is the pairing `Q(x, ·)` with exactly one class `x`. -/
theorem flatTorus_bijective :
    ∀ Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)),
      flatTorus.IsCupPairing (p := 1) (q := 1) ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) → Function.Bijective ⇑Q := by
  intro Q h
  have hskew := flatTorus_apply_eq_neg Q h
  have hspan := flatTorus_eq_smul_add_smul Q h
  constructor
  · refine (injective_iff_map_eq_zero Q).2 fun x hx => ?_
    rw [hspan x, hskew _ x, hx]
    simp
  · intro f
    refine ⟨f (Submodule.Quotient.mk (windingClassTwo ℤ)) •
        Submodule.Quotient.mk (windingClassOne ℤ) -
      f (Submodule.Quotient.mk (windingClassOne ℤ)) •
        Submodule.Quotient.mk (windingClassTwo ℤ), LinearMap.ext fun y => ?_⟩
    conv_rhs => rw [hspan y]
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul]
    rw [hskew (Submodule.Quotient.mk (windingClassTwo ℤ)) y]
    ring

/-- **The determinant of the intersection form of the torus is `1` or `-1`** in every basis of
the cohomology modulo torsion, as the source states for every closed oriented manifold. -/
theorem flatTorus_det_eq_one_or_eq_neg_one :
    ∀ Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)),
      flatTorus.IsCupPairing (p := 1) (q := 1) ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) →
        ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
          (b : Module.Basis ι ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1 ⧸
            Submodule.torsion ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1))),
          (LinearMap.BilinForm.toMatrix b Q).det = 1 ∨
            (LinearMap.BilinForm.toMatrix b Q).det = -1 := by
  intro Q h ι _ _ b
  have hunit := LinearEquiv.isUnit_det (LinearEquiv.ofBijective Q (flatTorus_bijective Q h)) b
    b.dualBasis
  have e : LinearMap.toMatrix b b.dualBasis
      (LinearEquiv.ofBijective Q (flatTorus_bijective Q h) : _ →ₗ[ℤ] _) =
      (LinearMap.BilinForm.toMatrix b Q).transpose := by
    ext i j
    rw [LinearMap.toMatrix_apply, Module.Basis.dualBasis_repr, Matrix.transpose_apply,
      LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [e, Matrix.det_transpose] at hunit
  exact Int.isUnit_iff.1 hunit

/-- **Non-examples on the torus**: the zero form is not its intersection form, and neither are
the opposite nor the transpose of its intersection form. -/
theorem not_isCupPairing_mkQ_flatTorus :
    ¬ flatTorus.IsCupPairing (p := 1) (q := 1) ℤ
      ((0 : LinearMap.BilinForm ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1))).compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) ∧
      ∀ Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1 ⧸
          Submodule.torsion ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)),
        flatTorus.IsCupPairing (p := 1) (q := 1) ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) →
          ¬ flatTorus.IsCupPairing (p := 1) (q := 1) ℤ
      ((-Q).compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) ∧
            ¬ flatTorus.IsCupPairing (p := 1) (q := 1) ℤ
      (Q.flip.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) := by
  refine ⟨fun h => ?_, fun Q h => ⟨fun h' => ?_, fun h' => ?_⟩⟩
  · have h1 := flatTorus_apply_windingClassOne_windingClassTwo 0 h
    simp at h1
  · have h1 := flatTorus_apply_windingClassOne_windingClassTwo Q h
    have h2 := flatTorus_apply_windingClassOne_windingClassTwo (-Q) h'
    rw [LinearMap.neg_apply, LinearMap.neg_apply, h1] at h2
    norm_num at h2
  · have h1 := (flatTorus_apply_windingClass Q h).1
    have h2 : Q (Submodule.Quotient.mk (windingClassTwo ℤ))
        (Submodule.Quotient.mk (windingClassOne ℤ)) = 1 :=
      flatTorus_apply_windingClassOne_windingClassTwo Q.flip h'
    rw [h1] at h2
    norm_num at h2

end Torus

section Point

/-- **The positive point** `ℝ⁰`, of dimension `0 = 0 + 0`: under `H⁰(point; ℤ) = ℤ` its
intersection form is the multiplication of the integers, the unimodular form `(1)`. -/
theorem point_apply :
    ∀ Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ (EuclideanSpace ℝ (Fin 0)) ℤ 0 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ (EuclideanSpace ℝ (Fin 0)) ℤ 0)),
      (⟨EuclideanSpace ℝ (Fin 0), Manifold.Orientation.euclidean 0⟩ :
          ClosedOrientedManifold 0).IsCupPairing (p := 0) (q := 0) ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) →
        ∀ a b : singularCohomologyB ℤ (EuclideanSpace ℝ (Fin 0)) ℤ 0,
          Q (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
            singularCohomologyZeroEquivOfPathConnected ℤ (EuclideanSpace ℝ (Fin 0)) ℤ a *
              singularCohomologyZeroEquivOfPathConnected ℤ (EuclideanSpace ℝ (Fin 0)) ℤ b := by
  intro Q h a b
  exact (isCupPairing_point_iff_mul _).1 h a b

/-- **The negative point**, `ℝ⁰` with the opposite orientation: its intersection form is minus
the multiplication of the integers, the form `(-1)`. -/
theorem negPoint_apply :
    ∀ Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ (EuclideanSpace ℝ (Fin 0)) ℤ 0 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ (EuclideanSpace ℝ (Fin 0)) ℤ 0)),
      (⟨EuclideanSpace ℝ (Fin 0), -Manifold.Orientation.euclidean 0⟩ :
          ClosedOrientedManifold 0).IsCupPairing (p := 0) (q := 0) ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) →
        ∀ a b : singularCohomologyB ℤ (EuclideanSpace ℝ (Fin 0)) ℤ 0,
          Q (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
            -(singularCohomologyZeroEquivOfPathConnected ℤ (EuclideanSpace ℝ (Fin 0)) ℤ a *
              singularCohomologyZeroEquivOfPathConnected ℤ (EuclideanSpace ℝ (Fin 0)) ℤ b) := by
  intro Q h a b
  have h' := (isCupPairing_mkQ_reverse_iff
    (M := ⟨EuclideanSpace ℝ (Fin 0), Manifold.Orientation.euclidean 0⟩) (k := 0) Q).1 h
  have h1 := point_apply (-Q) h' a b
  rw [LinearMap.neg_apply, LinearMap.neg_apply] at h1
  exact neg_eq_iff_eq_neg.1 h1

end Point

section Sphere

/-- **The sphere of dimension two**, with its standard orientation: its first cohomology
vanishes, so a form is its intersection form exactly when it is zero, the form on the zero
group. -/
theorem isCupPairing_mkQ_sphere_iff
    (Q : LinearMap.BilinForm ℤ
      (singularCohomologyB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1 + 1))) 1) ℤ 1 ⧸
        Submodule.torsion ℤ
          (singularCohomologyB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1 + 1))) 1) ℤ 1))) :
    (⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1 + 1))) 1, Manifold.sphereOrientation (1 + 1)⟩ :
        ClosedOrientedManifold (1 + 1)).IsCupPairing (p := 1) (q := 1) ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) ↔ Q = 0 := by
  constructor
  · intro h
    have h0 := (isCupPairing_sphere_iff (R := ℤ) (q := 1) le_rfl _).1 h
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact LinearMap.congr_fun (LinearMap.congr_fun h0 a) b
  · rintro rfl
    exact (isCupPairing_sphere_iff (R := ℤ) (q := 1) le_rfl _).2
      (LinearMap.ext fun a => LinearMap.ext fun b => rfl)

end Sphere

section Topological

variable {k : ℕ}

/-- A closed smooth oriented manifold is a closed topological manifold. -/
theorem isClosedManifold_carrier {m : ℕ} (M : ClosedOrientedManifold m) :
    TopManifold.IsClosedManifold m M.carrier :=
  TopManifold.IsClosedManifold.of_chartedSpace

/-- **A smooth fundamental cycle generates every local homology group**, so it is a fundamental
cycle of the underlying topological manifold. -/
theorem isFundamentalCycle_of_smooth {n : ℕ} (M : ClosedOrientedManifold n)
    {z : singularChain M.carrier n} (hz : Manifold.IsFundamentalCycle M.orientation z) :
    TopManifold.IsFundamentalCycle z := by
  refine ⟨hz.boundary_eq_zero, fun x c hc => ?_⟩
  obtain ⟨m, w, u, hu, hw⟩ := M.exists_homologousRel_zsmul hz x c hc
  exact ⟨m, w, u, hu, hw⟩

variable {M : Type} [TopologicalSpace M] {hM : TopManifold.IsClosedManifold (k + k) M}
  {z : singularChain M (k + k)} {hz : TopManifold.IsFundamentalCycle z}
  {Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M ℤ k ⧸
    Submodule.torsion ℤ (singularCohomologyB ℤ M ℤ k))}

/-- **Every oriented closed manifold has exactly one intersection form**, so the value does not
depend on the representatives of the classes. -/
theorem existsUnique_top (hM : TopManifold.IsClosedManifold (k + k) M)
    (hz : TopManifold.IsFundamentalCycle z) :
    ∃! Q, TopManifold.IsIntersectionForm hM z hz Q := by
  obtain ⟨β, hβ⟩ := ClosedOrientedManifold.exists_bilinForm_of_boundary_eq_zero (R := ℤ)
    (k := k) hz.1
  refine ⟨β.torsionQuotient₂, hβ, ?_⟩
  intro Q' hQ'
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  exact (hQ' φ ψ).trans (hβ φ ψ).symm

/-- The intersection form of an oriented topological manifold is `(-1) ^ k`-symmetric. -/
theorem top_apply_symm (h : TopManifold.IsIntersectionForm hM z hz Q) :
    ∀ x y, Q x y = (-1) ^ k * Q y x := by
  intro x y
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  have h0 : ClosedOrientedManifold.chainEval ℤ z (cochainCup (LinearMap.mul ℤ ℤ) k k φ.1 ψ.1 -
      (-1 : ℤ) ^ (k * k) • cochainCup (LinearMap.mul ℤ ℤ).flip k k ψ.1 φ.1) = 0 :=
    ClosedOrientedManifold.linearCombination_eq_zero_of_mem_singularCoboundaries
      (cochainCup_sub_mem_singularCoboundaries (LinearMap.mul ℤ ℤ) φ.2 ψ.2) hz.1
  have hsign : (-1 : ℤ) ^ (k * k) = (-1) ^ k := by
    rcases Nat.even_or_odd k with hk | hk
    · rw [(hk.mul_right k).neg_one_pow, hk.neg_one_pow]
    · rw [(hk.mul hk).neg_one_pow, hk.neg_one_pow]
  rw [LinearMap.flip_mul, map_sub, map_zsmul, sub_eq_zero, hsign, zsmul_eq_mul] at h0
  rw [h φ ψ, h ψ φ]
  exact h0

/-- The opposite cycle has the opposite form. -/
theorem top_neg_iff (hz' : TopManifold.IsFundamentalCycle (-z)) :
    TopManifold.IsIntersectionForm hM (-z) hz' Q ↔
      TopManifold.IsIntersectionForm hM z hz (-Q) := by
  unfold TopManifold.IsIntersectionForm
  simp only [map_neg, LinearMap.neg_apply]
  exact forall_congr' fun φ => forall_congr' fun ψ => neg_eq_iff_eq_neg.symm

/-- **The smooth case**: for every fundamental cycle of a closed smooth oriented manifold the
topological form is the cup product pairing modulo torsion. -/
theorem top_iff_smooth {M : ClosedOrientedManifold (k + k)} {z : singularChain M.carrier (k + k)}
    (hz : Manifold.IsFundamentalCycle M.orientation z)
    (Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ k ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ k))) :
    TopManifold.IsIntersectionForm (isClosedManifold_carrier M) z
        (isFundamentalCycle_of_smooth M hz) Q ↔
      M.IsCupPairing ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) := by
  have toSmooth : ∀ Q, TopManifold.IsIntersectionForm (isClosedManifold_carrier M) z
      (isFundamentalCycle_of_smooth M hz) Q → M.IsCupPairing ℤ
      (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) := fun Q h =>
    ⟨z, hz, h⟩
  refine ⟨toSmooth Q, fun h => ?_⟩
  obtain ⟨Q₁, hQ₁, -⟩ := existsUnique_top (isClosedManifold_carrier M)
    (isFundamentalCycle_of_smooth M hz)
  rwa [(existsUnique_isCupPairing_mkQ M).unique h (toSmooth Q₁ hQ₁)]

/-- **The torus**: for every smooth fundamental cycle, the first and second winding class pair
to `1`. -/
theorem top_flatTorus_value :
    ∀ (z : singularChain flatTorus.carrier (1 + 1))
      (hM : TopManifold.IsClosedManifold (1 + 1) flatTorus.carrier)
      (hz : TopManifold.IsFundamentalCycle z),
      Manifold.IsFundamentalCycle flatTorus.orientation z →
      ∀ Q, TopManifold.IsIntersectionForm (k := 1) hM z hz Q →
        Q (Submodule.Quotient.mk (windingClassOne ℤ))
          (Submodule.Quotient.mk (windingClassTwo ℤ)) = 1 := by
  intro z hM hz hz' Q h
  exact flatTorus_apply_windingClassOne_windingClassTwo Q
    ((top_iff_smooth (k := 1) (M := flatTorus) hz' Q).1 h)

/-- The form of the torus is unimodular. -/
theorem top_flatTorus_unimodular (z : singularChain flatTorus.carrier (1 + 1))
    (hz : Manifold.IsFundamentalCycle flatTorus.orientation z) :
    ∀ Q, TopManifold.IsIntersectionForm (k := 1) (isClosedManifold_carrier flatTorus) z
        (isFundamentalCycle_of_smooth flatTorus hz) Q →
      Function.Bijective ⇑Q := fun Q h =>
  flatTorus_bijective Q ((top_iff_smooth (k := 1) (M := flatTorus) hz Q).1 h)

/-- The positive point has the form `(1)`. -/
theorem top_point
    (z : singularChain (EuclideanSpace ℝ (Fin 0)) 0)
    (hz : Manifold.IsFundamentalCycle (Manifold.Orientation.euclidean 0) z) :
    ∀ Q, TopManifold.IsIntersectionForm (k := 0)
        (isClosedManifold_carrier ⟨EuclideanSpace ℝ (Fin 0), Manifold.Orientation.euclidean 0⟩) z
        (isFundamentalCycle_of_smooth
          ⟨EuclideanSpace ℝ (Fin 0), Manifold.Orientation.euclidean 0⟩ hz) Q →
      ∀ a b : singularCohomologyB ℤ (EuclideanSpace ℝ (Fin 0)) ℤ 0,
        Q (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
          singularCohomologyZeroEquivOfPathConnected ℤ (EuclideanSpace ℝ (Fin 0)) ℤ a *
            singularCohomologyZeroEquivOfPathConnected ℤ (EuclideanSpace ℝ (Fin 0)) ℤ b :=
  fun Q h => point_apply Q ((top_iff_smooth (k := 0)
    (M := ⟨EuclideanSpace ℝ (Fin 0), Manifold.Orientation.euclidean 0⟩) hz Q).1 h)

/-- **The zero chain is no fundamental cycle of the torus.** -/
theorem not_isFundamentalCycle_zero_flatTorus :
    ¬ TopManifold.IsFundamentalCycle (0 : singularChain flatTorus.carrier (1 + 1)) := by
  intro h
  obtain ⟨⟨z, hz⟩⟩ : Nonempty {z // Manifold.IsFundamentalCycle flatTorus.orientation z} :=
    let ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace flatTorus.orientation
      finrank_euclideanSpace_fin
    ⟨⟨z, hz⟩⟩
  obtain ⟨x⟩ : Nonempty flatTorus.carrier := inferInstanceAs (Nonempty (Manifold.FlatTorus 2))
  obtain ⟨m, w, u, hu, hw⟩ := h.2 x z (by rw [hz.boundary_eq_zero]; exact Submodule.zero_mem _)
  refine Manifold.IsLocalCycleAt.not_homologousRel_zero (d := 1) hz.1
    BoundarylessManifold.isInteriorPoint (hz.2.2 x BoundarylessManifold.isInteriorPoint)
    (HomologousRel.symm ⟨w, u, hu, ?_⟩)
  rw [hw, smul_zero]

/-- **The torus has an intersection form, with value `1` on the winding classes**: it has a
fundamental cycle. -/
theorem exists_isIntersectionForm_flatTorus :
    ∃ (hM : TopManifold.IsClosedManifold (1 + 1) flatTorus.carrier)
      (z : singularChain flatTorus.carrier (1 + 1)) (hz : TopManifold.IsFundamentalCycle z),
      ∃ Q, TopManifold.IsIntersectionForm (k := 1) hM z hz Q ∧
        Q (Submodule.Quotient.mk (windingClassOne ℤ))
          (Submodule.Quotient.mk (windingClassTwo ℤ)) = 1 := by
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace flatTorus.orientation
    finrank_euclideanSpace_fin
  obtain ⟨Q, hQ, -⟩ := existsUnique_top (isClosedManifold_carrier flatTorus)
    (isFundamentalCycle_of_smooth flatTorus hz)
  exact ⟨_, z, _, Q, hQ, top_flatTorus_value z _ _ hz Q hQ⟩

/-- **The zero chain orients nothing**: no intersection form of the torus is taken on it, the
zero form included. -/
theorem not_exists_isIntersectionForm_zero_cycle :
    ¬ ∃ (hM : TopManifold.IsClosedManifold (1 + 1) flatTorus.carrier)
      (hz : TopManifold.IsFundamentalCycle (0 : singularChain flatTorus.carrier (1 + 1))),
      TopManifold.IsIntersectionForm (k := 1) hM 0 hz 0 := fun ⟨_, hz, _⟩ =>
  not_isFundamentalCycle_zero_flatTorus hz

end Topological

end BordismB.IntersectionFormModTorsionSanity
