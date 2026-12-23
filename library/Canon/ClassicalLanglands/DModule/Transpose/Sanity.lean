import Canon.ClassicalLanglands.DModule.TopForm.Sanity
import Canon.Lemmas.FurtherNotions.DModuleExamples.FormalAdjoint
import Canon.Lemmas.SatakeTheory.DModuleFoundations.TransposeValues

/-!
# Tests for the transpose of a differential operator

The transpose sends a product to the product in the other order, and is the only family of
anti-homomorphisms, compatible with restriction, with its values on functions and vector fields.
In coordinates it is the formal adjoint: on affine space a vector field `θ` sends `f dx` to
`-(θ f + div(θ) f) dx`, and on the affine line `a (d/dx)ⁿ` sends it to `(-d/dx)ⁿ(a f) dx`. So the
transpose of `x d/dx` sends `dx` to `-dx` and that of `d/dx x` kills it: it is no homomorphism for
the product in the given order, and not the action by Lie derivatives.
-/

namespace ClassicalLanglands.TransposeTests

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.DifferentialOperatorSheafTests
  MulOpposite FurtherNotions.FormalAdjoint

attribute [local instance] sectionsAlgebra

section Forms

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  {U : X.left.Opens}

/-- The transpose of an operator on the top forms of its open. -/
def _root_.ClassicalLanglands.transpose.onForms (P : differentialOperatorsOn X U) :
    Module.End k (TopForm X U) :=
  transposeApply X P U le_rfl

/-- The operator on forms is the component of the transpose at the open. -/
theorem onForms_eq (P : differentialOperatorsOn X U) :
    transpose.onForms X P = (transpose X U P).unop.1 ⟨U, le_rfl⟩ :=
  rfl

end Forms

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens}

/-- The identity operator is its own transpose. -/
theorem transpose_one : transpose X U 1 = 1 :=
  map_one _

/-- A function is its own transpose. -/
theorem transpose_function (a : Γ(X.left, U)) :
    transpose X U (mulOn X U a) = op (formMulOn X U a) :=
  transpose_mulOn a

/-- A vector field goes to minus its Lie derivative. -/
theorem transpose_field (θ : vectorFields X U) : transpose X U θ.1 = op (-formLieOn X θ) :=
  transpose_vectorField θ

/-- The transpose reverses products. -/
theorem transpose_mul_unop (P Q : differentialOperatorsOn X U) :
    (transpose X U (P * Q)).unop = (transpose X U Q).unop * (transpose X U P).unop := by
  rw [map_mul, unop_mul]

/-- The transpose of `a θ` is `-L_θ` after multiplication by `a`, and is `-L_{aθ}`. -/
theorem transpose_function_mul_field (a : Γ(X.left, U)) (θ : vectorFields X U) :
    (transpose X U (mulOn X U a * θ.1)).unop = -formLieOn X θ * formMulOn X U a ∧
      (transpose X U (mulOn X U a * θ.1)).unop = -formLieOn X (a • θ) := by
  refine ⟨?_, congrArg unop (transpose_vectorField (a • θ))⟩
  rw [map_mul, transpose_mulOn, transpose_vectorField, unop_mul, unop_op, unop_op]

/-- The transpose is the only family of algebra maps to the opposite operators on forms which
commutes with restriction and has these values on functions and on vector fields. -/
theorem eq_transpose
    (F : ∀ V : X.left.Opens, differentialOperatorsOn X V →ₐ[k] (formOperatorsOn X V)ᵐᵒᵖ)
    (hres : ∀ (V W : X.left.Opens) (h : W ≤ V) (P : differentialOperatorsOn X V),
      F W (restrictOperators X h P) = op (restrictFormOperators X h (F V P).unop))
    (hmul : ∀ (V : X.left.Opens) a, F V (mulOn X V a) = op (formMulOn X V a))
    (hlie : ∀ (V : X.left.Opens) (θ : vectorFields X V), F V θ.1 = op (-formLieOn X θ)) :
    F U = transpose X U := by
  refine AlgHom.ext fun P => ((transpose_eq fun x hx => ?_) : transpose X U P = F U P).symm
  obtain ⟨W, h, hxW, hp⟩ := (mem_transposeGraph X).1 (prod_transpose_mem X P) x hx
  refine ⟨W, h, hxW, ?_⟩
  have hle : transposePairs X W ≤ AlgHom.equalizer ((F W).comp (AlgHom.fst k _ _))
      (AlgHom.snd k (differentialOperatorsOn X W) (formOperatorsOn X W)ᵐᵒᵖ) := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, rfl⟩ | ⟨θ, rfl⟩)
    exacts [hmul W a, hlie W θ]
  have e : F W (restrictOperators X h P) = (restrictPair X h (P, transpose X U P)).2 := hle hp
  have : restrictPair X h (P, F U P) = restrictPair X h (P, transpose X U P) :=
    Prod.ext rfl ((hres U W h P).symm.trans e)
  rw [this]
  exact hp

omit [CharZero k] [Smooth X.hom] in
/-- The differential of one vanishes. -/
theorem differential_one (W : X.left.Opens) : TopFormTests.differential (1 : Γ(X.left, W)) = 0 := by
  refine TopForm.ext fun n V v => ?_
  match n, V, v with
  | 1, V, v =>
    refine (TopFormTests.differential_apply _ V v).trans ?_
    rw [map_one, TopFormTests.vectorField_one]
    rfl
  | 0, V, v => rfl
  | n + 2, V, v => rfl

/-- In coordinates on a chart top forms are functions, by their value on the coordinate fields
`∂ᵢ`, and the transpose of `a ∂ᵢ` sends `f` to `-∂ᵢ(a f)`. -/
theorem exists_transpose_chart {W : X.left.Opens} (hW : IsAffineOpen W) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, W) (Fin n)) (hn : W ≤ dimensionLocus X n) :
    ∃ e : TopForm X W ≃+ Γ(X.left, W),
      (∀ η, e η = η.eval n ⟨W, le_inf le_rfl hn⟩ (coordinateField hW c le_rfl)) ∧ ∀ i a η,
        e (transpose.onForms X (mulOn X W a * (coordinateField hW c le_rfl i).1) η) =
          -c.deriv i (a * e η) :=
  ⟨(formCoordEquiv hW c hn le_rfl).toAddEquiv, fun _ => rfl, transpose_chart hW c hn⟩

/-- On affine space top forms are the multiples of `dx₁ ⋯ dxₙ`, and the transpose of a vector field
`θ` sends `f dx` to `-(θ f + div(θ) f) dx`. -/
theorem exists_transpose_space (k : Type u) [Field k] [CharZero k] (n : ℕ) :
    ∃ (_ : Smooth (affineSpaceOver k n).hom) (e : TopForm (affineSpaceOver k n) ⊤ ≃ₗ[
        Γ((affineSpaceOver k n).left, ⊤)] Γ((affineSpaceOver k n).left, ⊤)),
      ∀ (θ : vectorFields (affineSpaceOver k n) ⊤) (η : TopForm (affineSpaceOver k n) ⊤),
        e (transpose.onForms (affineSpaceOver k n) θ.1 η) =
          -(vectorFieldApply θ (e η) + (∑ i, (affineSpaceCoordinates k n).deriv i
            (vectorFieldApply θ ((affineSpaceCoordinates k n).coord i))) * e η) :=
  exists_transpose_affineSpace k n

section Line

variable (k : Type u) [Field k] [CharZero k]

/-- The affine line. -/
abbrev line : Over (Spec (CommRingCat.of k)) := specOver k (Polynomial k)

/-- The functions on the affine line. -/
abbrev LineFunction : Type u := Γ((line k).left, ⊤)

instance : Smooth (line k).hom :=
  SmoothOfRelativeDimension.smooth 1 _

instance : Nontrivial (LineFunction k) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).commRingCatIsoToRingEquiv.surjective.nontrivial

omit [CharZero k] in
/-- A field `d`, a function `x` and a form `dx` on the affine line with `d x = 1` and `dx(d) = 1`. -/
theorem exists_line_form : ∃ (d : vectorFields (line k) ⊤) (x : LineFunction k)
    (dx : TopForm (line k) ⊤) (h : ⊤ ≤ ⊤ ⊓ dimensionLocus (line k) 1),
    (vectorFieldApply d x = 1 ∧ dx.eval 1 ⟨⊤, h⟩ (fun _ => d) = 1) ∧
      TopForm.lieDerivative d dx = 0 := by
  have h : (⊤ : (line k).left.Opens) ≤ ⊤ ⊓ dimensionLocus (line k) 1 := by
    rw [DimensionTests.dimensionLocus_eq_top (X := line k) 1, inf_idem]
  refine (TopFormTests.exists_vectorField_line k).elim fun d hd => ⟨d, TopFormTests.coord k,
    TopFormTests.differential (TopFormTests.coord k), h,
    ⟨hd, (TopFormTests.differential_eval_one h d _ hd).1⟩, ?_⟩
  exact (TopFormTests.lieDerivative_differential d _).trans
    ((congrArg TopFormTests.differential hd).trans (differential_one _))

/-- On the affine line, with a field `d`, a function `x` and a form `dx` such that `d x = 1` and
`dx(d) = 1`, the transpose of `a dⁿ` is the formal adjoint: it sends `f dx` to `(-d)ⁿ(a f) dx`. -/
theorem exists_formal_adjoint : ∃ (d : vectorFields (line k) ⊤) (x : LineFunction k)
    (dx : TopForm (line k) ⊤) (h : ⊤ ≤ ⊤ ⊓ dimensionLocus (line k) 1),
    (vectorFieldApply d x = 1 ∧ dx.eval 1 ⟨⊤, h⟩ (fun _ => d) = 1) ∧
      ∀ (n : ℕ) (a f : LineFunction k),
        transpose.onForms (line k) (mulOn (line k) ⊤ a * d.1 ^ n) (f • dx) =
          ((-vectorFieldApply d) ^ n) (a * f) • dx :=
  (exists_line_form k).imp fun _ => Exists.imp fun _ => Exists.imp fun _ => Exists.imp
    fun _ => And.imp_right transpose_mul_pow_apply

/-- On the affine line, with a field `d`, a function `x` and a form `dx` such that `d x = 1` and
`dx(d) = 1`, the transpose of `x d` sends `dx` to `-dx` and that of `d x` kills it. -/
theorem exists_transpose_line : ∃ (d : vectorFields (line k) ⊤) (x : LineFunction k)
    (dx : TopForm (line k) ⊤) (h : ⊤ ≤ ⊤ ⊓ dimensionLocus (line k) 1),
    (vectorFieldApply d x = 1 ∧ dx.eval 1 ⟨⊤, h⟩ (fun _ => d) = 1) ∧
      transpose.onForms (line k) (mulOn (line k) ⊤ x * d.1) dx = -dx ∧
      transpose.onForms (line k) (d.1 * mulOn (line k) ⊤ x) dx = 0 :=
  (exists_line_form k).imp fun _ => Exists.imp fun _ => Exists.imp fun _ => Exists.imp
    fun _ h => ⟨h.1, transpose_mul_field h.2 h.1.1, transpose_field_mul h.2 _⟩

/-- On the affine line the transpose is no homomorphism for the product in the given order. -/
theorem transpose_line_not_hom :
    ¬ ∃ F : differentialOperatorsOn (line k) ⊤ →* formOperatorsOn (line k) ⊤,
      ∀ P, F P = (transpose (line k) ⊤ P).unop := by
  obtain ⟨d, x, dx, h, ⟨hd, hdx⟩, h0⟩ := exists_line_form k
  exact not_exists_hom h0 hd fun e => zero_ne_one ((congrArg (fun η : TopForm (line k) ⊤ =>
    η.eval 1 ⟨⊤, h⟩ fun _ => d) e).symm.trans hdx)

/-- On the affine line the transpose of `d/dx` is not its Lie derivative. -/
theorem exists_transpose_ne_lie : ∃ d : vectorFields (line k) ⊤,
    (transpose (line k) ⊤ d.1).unop ≠ formLieOn (line k) d := by
  obtain ⟨d, x, dx, h, ⟨hd, hdx⟩, h0⟩ := exists_line_form k
  exact ⟨d, transpose_ne_formLieOn h0 hd fun e => zero_ne_one ((congrArg
    (fun η : TopForm (line k) ⊤ => η.eval 1 ⟨⊤, h⟩ fun _ => d) e).symm.trans hdx)⟩

end Line

end

end ClassicalLanglands.TransposeTests
