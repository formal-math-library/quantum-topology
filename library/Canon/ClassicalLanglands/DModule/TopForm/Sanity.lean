import Canon.ClassicalLanglands.DModule.Dimension.Sanity
import Canon.ClassicalLanglands.DModule.TopForm
import Canon.DerivedGeometry.DifferentialOperatorSheaf.Sanity
import Canon.Lemmas.ClassicalLanglands.TopForm.FrameEquiv
import Canon.Lemmas.ClassicalLanglands.TopForm.Gluing
import Canon.Lemmas.ClassicalLanglands.VectorField.Frame
import Canon.Lemmas.SatakeTheory.DModuleFoundations.LieDerivative
import Canon.Lemmas.SatakeTheory.DModuleFoundations.VectorFields

/-!
# Tests for top forms and their Lie derivative

Vector fields kill constants and the identity is none; on an affine open they are the derivations
of the functions, they glue, and with the functions they make up the operators of order at most one.
On the affine line they are the multiples of `d/dx`. Forms glue as well; in dimension zero they are
functions. The differential of a function is a form in dimension one, the Lie derivative commutes
with it, obeys the Leibniz rule and represents the bracket, and on the affine line the derivative of
`dx` along `x d/dx` is `dx`. In a chart with coordinates the forms are free of rank one, the value
on the coordinate derivations identifying them with the functions.
-/

namespace ClassicalLanglands.TopFormTests

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.DifferentialOperatorSheafTests
  Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U W : X.left.Opens}

/-- A vector field kills one. -/
theorem vectorField_one (θ : vectorFields X W) : vectorFieldApply θ 1 = 0 := by
  simpa using vectorFieldApply_mul θ 1 1

/-- The identity operator is no vector field where functions are non-zero. -/
theorem one_not_mem_vectorFields [Nontrivial Γ(X.left, U)] :
    (1 : differentialOperatorsOn X U) ∉ vectorFields X U := fun h => by
  have e : (1 : Γ(X.left, U)) * 1 = 1 * 1 + 1 * 1 := h ⟨U, le_rfl⟩ 1 1
  exact one_ne_zero (α := Γ(X.left, U)) (by linear_combination -e)

/-- The bracket of a vector field with itself vanishes. -/
theorem bracket_self (θ : vectorFields X W) : vectorFieldBracket θ θ = 0 :=
  Subtype.ext (sub_self (θ.1 * θ.1))

/-- The bracket is antisymmetric. -/
theorem bracket_antisymm (θ ψ : vectorFields X W) :
    vectorFieldBracket θ ψ = -vectorFieldBracket ψ θ :=
  Subtype.ext (neg_sub (ψ.1 * θ.1) (θ.1 * ψ.1)).symm

/-- On an affine open the vector fields are the derivations of the functions. -/
theorem exists_linearEquiv_derivation (hU : IsAffineOpen U) :
    ∃ e : vectorFields X U ≃ₗ[Γ(X.left, U)] Derivation k Γ(X.left, U) Γ(X.left, U),
      ∀ θ a, e θ a = vectorFieldApply θ a :=
  ⟨vectorFieldsEquivDerivation hU, fun _ _ => rfl⟩

/-- Vector fields which agree on the overlaps of an open cover glue to exactly one. -/
theorem existsUnique_gluing {ι : Type u} (V : ι → X.left.Opens) (θ : ∀ i, vectorFields X (V i))
    (h : ∀ i j, restrictVectorField (inf_le_left : V i ⊓ V j ≤ V i) (θ i) =
      restrictVectorField inf_le_right (θ j)) :
    ∃! ψ : vectorFields X (iSup V), ∀ i, restrictVectorField (le_iSup V i) ψ = θ i :=
  existsUnique_vectorField_gluing V θ h

/-- An operator of order at most one is the sum of exactly one function and one vector field, so
the vector fields are the symbols of degree one. -/
theorem existsUnique_add_of_orderFiltration_one {P : differentialOperatorsOn X U}
    (hP : P ∈ orderFiltration X U 1) :
    ∃! p : Γ(X.left, U) × vectorFields X U, P = mulOn X U p.1 + p.2.1 := by
  obtain ⟨p, hp, huniq⟩ := (orderOneEquiv X U).bijective.existsUnique ⟨P, hP⟩
  exact ⟨p, (congrArg Subtype.val hp).symm, fun q hq => huniq q (Subtype.ext hq.symm)⟩

/-- Evaluation of vector fields at a function. -/
def applyTo (s : Γ(X.left, W)) : vectorFields X W →ₗ[Γ(X.left, W)] Γ(X.left, W) where
  toFun v := vectorFieldApply v s
  map_add' _ _ := rfl
  map_smul' a v := by
    change restrictSections X le_rfl a * vectorFieldApply v s = a * vectorFieldApply v s
    rw [restrictSections_self]

/-- The components of the differential of a function. -/
def differentialComponent (f : Γ(X.left, U)) : ∀ i : FormIndex X U,
    vectorFields X i.2.1 [⋀^Fin i.1]→ₗ[Γ(X.left, i.2.1)] Γ(X.left, i.2.1)
  | ⟨1, W⟩ => AlternatingMap.ofSubsingleton Γ(X.left, W.1) (vectorFields X W.1) Γ(X.left, W.1)
      (0 : Fin 1) (applyTo (restrictSections X (W.2.trans inf_le_left) f))
  | ⟨0, _⟩ => 0
  | ⟨_ + 2, _⟩ => 0

/-- The differential of a function, on the part of dimension one. -/
def differential (f : Γ(X.left, U)) : TopForm X U :=
  ⟨differentialComponent f, fun
    | 1, W, _, h, v => (restrictSections_vectorFieldApply h (v 0) _).trans
        (congrArg (vectorFieldApply (restrictVectorField h (v 0)))
          (restrictSections_restrictSections X (W.2.trans inf_le_left) h f))
    | 0, _, _, _, _ => map_zero _
    | _ + 2, _, _, _, _ => map_zero _⟩

/-- The differential of `f` takes the value `v f` on `v`. -/
theorem differential_apply (f : Γ(X.left, U))
    (W : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X 1}) (v : Fin 1 → vectorFields X W.1) :
    (differential f).eval 1 W v =
      vectorFieldApply (v 0) (restrictSections X (W.2.trans inf_le_left) f) :=
  rfl

/-- The differential obeys the Leibniz rule. -/
theorem differential_mul (f g : Γ(X.left, U)) :
    differential (f * g) = f • differential g + g • differential f := by
  refine TopForm.ext fun n W v => ?_
  match n, W, v with
  | 1, W, v =>
    change vectorFieldApply (v 0) (restrictSections X (W.2.trans inf_le_left) (f * g)) =
      restrictSections X _ f * vectorFieldApply (v 0) (restrictSections X _ g) +
        restrictSections X _ g * vectorFieldApply (v 0) (restrictSections X _ f)
    rw [map_mul, vectorFieldApply_mul]
  | 0, W, v => exact (by simp : (0 : Γ(X.left, W.1)) = _ * 0 + _ * 0)
  | n + 2, W, v => exact (by simp : (0 : Γ(X.left, W.1)) = _ * 0 + _ * 0)

/-- The Lie derivative commutes with the differential. -/
theorem lieDerivative_differential (θ : vectorFields X U) (f : Γ(X.left, U)) :
    TopForm.lieDerivative θ (differential f) = differential (vectorFieldApply θ f) := by
  refine TopForm.ext fun n W v => ?_
  match n, W, v with
  | 1, W, v =>
    refine (lieForm_apply (restrictToPart θ W)
      (differentialComponent f ⟨1, W⟩) v).trans ?_
    rw [Fin.sum_univ_one]
    change vectorFieldApply _ (vectorFieldApply (v 0) _) -
        vectorFieldApply (Function.update v 0 (vectorFieldBracket _ (v 0)) 0) _ =
      vectorFieldApply (v 0) (restrictSections X (W.2.trans inf_le_left) (vectorFieldApply θ f))
    rw [Function.update_self, restrictSections_vectorFieldApply]
    exact sub_sub_cancel _ _
  | 0, W, v =>
    exact (lieForm_apply (restrictToPart θ W) (differentialComponent f ⟨0, W⟩) v).trans
      ((by simp [differentialComponent] : _ = (0 : Γ(X.left, W.1))).trans rfl)
  | n + 2, W, v =>
    exact (lieForm_apply (restrictToPart θ W) (differentialComponent f ⟨n + 2, W⟩) v).trans
      ((by simp [differentialComponent] : _ = (0 : Γ(X.left, W.1))).trans rfl)

/-- If `d f = 1` then `df` has value one on `d`, and so has its Lie derivative along `f d`. -/
theorem differential_eval_one (h : W ≤ W ⊓ dimensionLocus X 1) (d : vectorFields X W)
    (f : Γ(X.left, W)) (hd : vectorFieldApply d f = 1) :
    (differential f).eval 1 ⟨W, h⟩ (fun _ => d) = 1 ∧
      (TopForm.lieDerivative (f • d) (differential f)).eval 1 ⟨W, h⟩ (fun _ => d) = 1 := by
  have e : vectorFieldApply (f • d) f = f := by
    change restrictSections X le_rfl f * vectorFieldApply d f = f
    rw [restrictSections_self, hd, mul_one]
  have e1 : (differential f).eval 1 ⟨W, h⟩ (fun _ => d) = 1 :=
    ((differential_apply f ⟨W, h⟩ fun _ => d).trans
      (congrArg (vectorFieldApply d) (restrictSections_self X W f))).trans hd
  have e2 : TopForm.lieDerivative (f • d) (differential f) = differential f :=
    (lieDerivative_differential (f • d) f).trans (congrArg differential e)
  exact ⟨e1, (congrArg (fun η : TopForm X W => η.eval 1 ⟨W, h⟩ fun _ => d) e2).trans e1⟩

/-- The Lie derivative is a derivation over functions. -/
theorem lieDerivative_smul (θ : vectorFields X U) (a : Γ(X.left, U)) (η : TopForm X U) :
    TopForm.lieDerivative θ (a • η) =
      vectorFieldApply θ a • η + a • TopForm.lieDerivative θ η := by
  refine TopForm.ext fun n W v => ?_
  change lieForm (restrictToPart θ W) ((restrictSections X (W.2.trans inf_le_left) a) • η.1 ⟨n, W⟩)
      v = restrictSections X _ (vectorFieldApply θ a) * η.eval n W v +
        restrictSections X _ a * lieForm (restrictToPart θ W) (η.1 ⟨n, W⟩) v
  simp only [lieForm_apply, AlternatingMap.smul_apply, smul_eq_mul, vectorFieldApply_mul,
    restrictSections_vectorFieldApply, TopForm.eval, restrictToPart, ← Finset.mul_sum]
  ring

/-- The Lie derivative represents the bracket. -/
theorem lieDerivative_vectorFieldBracket (θ ψ : vectorFields X U) (η : TopForm X U) :
    TopForm.lieDerivative (vectorFieldBracket θ ψ) η =
      TopForm.lieDerivative θ (TopForm.lieDerivative ψ η) -
        TopForm.lieDerivative ψ (TopForm.lieDerivative θ η) :=
  lieDerivative_bracket θ ψ η

/-- The Lie derivative is additive in the form. -/
theorem lieDerivative_add (θ : vectorFields X U) (η η' : TopForm X U) :
    TopForm.lieDerivative θ (η + η') =
      TopForm.lieDerivative θ η + TopForm.lieDerivative θ η' := by
  refine TopForm.ext fun n W v => ?_
  change lieForm (restrictToPart θ W) (η.1 ⟨n, W⟩ + η'.1 ⟨n, W⟩) v =
    lieForm (restrictToPart θ W) (η.1 ⟨n, W⟩) v + lieForm (restrictToPart θ W) (η'.1 ⟨n, W⟩) v
  simp only [lieForm_apply, AlternatingMap.add_apply, map_add, Finset.sum_add_distrib]
  abel

/-- Restriction to the open itself changes nothing. -/
theorem restrict_self (η : TopForm X U) : TopForm.restrict (le_refl U) η = η :=
  rfl

/-- A restricted form has the same values. -/
theorem restrict_eval_eq {U' : X.left.Opens} (h : U' ≤ U) (η : TopForm X U) (n : ℕ)
    (W : {W : X.left.Opens // W ≤ U' ⊓ dimensionLocus X n}) (v : Fin n → vectorFields X W.1) :
    (TopForm.restrict h η).eval n W v =
      η.eval n ⟨W.1, W.2.trans (inf_le_inf_right _ h)⟩ v :=
  rfl

/-- Restricting twice is restricting once, and commutes with the Lie derivative. -/
theorem restrict_lieDerivative {U' U'' : X.left.Opens} (h : U' ≤ U) (h' : U'' ≤ U')
    (θ : vectorFields X U) (η : TopForm X U) :
    TopForm.restrict h' (TopForm.restrict h η) = TopForm.restrict (h'.trans h) η ∧
      TopForm.restrict h (TopForm.lieDerivative θ η) =
        TopForm.lieDerivative (restrictVectorField h θ) (TopForm.restrict h η) :=
  ⟨rfl, rfl⟩

/-- Forms which agree on the overlaps of an open cover glue to exactly one. -/
theorem existsUnique_form_gluing {ι : Type u} (V : ι → X.left.Opens) (η : ∀ i, TopForm X (V i))
    (h : ∀ i j, TopForm.restrict (inf_le_left : V i ⊓ V j ≤ V i) (η i) =
      TopForm.restrict inf_le_right (η j)) :
    ∃! ζ : TopForm X (iSup V), ∀ i, TopForm.restrict (le_iSup V i) ζ = η i := by
  obtain ⟨ζ, hζ⟩ := TopForm.exists_gluing V (le_iSup V) le_rfl η h
  refine ⟨ζ, hζ, fun ζ' hζ' => TopForm.ext_nhds fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
  exact ⟨V i, le_iSup V i, hi, (hζ' i).trans (hζ i).symm⟩

/-- The components of the form which is one in dimension zero. -/
def unitComponent : ∀ i : FormIndex X U,
    vectorFields X i.2.1 [⋀^Fin i.1]→ₗ[Γ(X.left, i.2.1)] Γ(X.left, i.2.1)
  | ⟨0, W⟩ => AlternatingMap.constOfIsEmpty Γ(X.left, W.1) (vectorFields X W.1) (Fin 0) 1
  | ⟨_ + 1, _⟩ => 0

/-- The form which is one in dimension zero. -/
def unitForm : TopForm X U :=
  ⟨unitComponent, fun
    | 0, _, _, h, _ => map_one (restrictSections X h)
    | _ + 1, _, _, _, _ => map_zero _⟩

section Field

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

/-- In dimension zero a top form is the same as a function. -/
theorem eval_bijective_of_zero (hU : U ≤ dimensionLocus X 0) :
    Function.Bijective fun η : TopForm X U => η.eval 0 ⟨U, le_inf le_rfl hU⟩ Fin.elim0 := by
  refine ⟨fun η η' h => TopForm.ext fun n W v => ?_, fun a => ⟨formSMul a (unitForm (U := U)), ?_⟩⟩
  · match n, W, v with
    | 0, W, v =>
      obtain rfl : v = fun j => restrictVectorField (W.2.trans inf_le_left) (Fin.elim0 j) :=
        funext fun j => j.elim0
      exact ((TopForm.restrict_eval η (W := ⟨U, le_inf le_rfl hU⟩) (W.2.trans inf_le_left)
        Fin.elim0).symm.trans (congrArg (restrictSections X (W.2.trans inf_le_left)) h)).trans
          (TopForm.restrict_eval η' (W := ⟨U, le_inf le_rfl hU⟩) (W.2.trans inf_le_left) Fin.elim0)
    | n + 1, W, v =>
      have : W.1 = ⊥ := le_bot_iff.1 (by
        calc W.1 ≤ dimensionLocus X 0 ⊓ dimensionLocus X (n + 1) :=
              W.2.trans (inf_le_inf_right _ hU)
          _ = ⊥ := DimensionTests.dimensionLocus_inf_eq_bot n.succ_ne_zero.symm)
      have : Subsingleton Γ(X.left, W.1) := this ▸ inferInstance
      exact Subsingleton.elim _ _
  · change restrictSections X le_rfl a * 1 = a
    rw [restrictSections_self, mul_one]

/-- In a chart with coordinates of a smooth scheme the forms are free of rank one: evaluation on
the coordinate derivations identifies them with the functions. -/
theorem exists_linearEquiv_chart [CharZero k] [Smooth X.hom] {W : X.left.Opens}
    (hW : IsAffineOpen W) {n : ℕ} (c : CoordinateSystem k Γ(X.left, W) (Fin n))
    (hn : W ≤ dimensionLocus X n) :
    ∃ e : TopForm X W ≃ₗ[Γ(X.left, W)] Γ(X.left, W), ∀ η : TopForm X W,
      e η = η.eval n ⟨W, le_inf le_rfl hn⟩ (coordinateField hW c le_rfl) :=
  ⟨formCoordEquiv hW c hn le_rfl, fun _ => rfl⟩

/-- On top forms the Lie derivative along a multiple `a θ` multiplies by `a` first. -/
theorem lieDerivative_smul_left_eq [CharZero k] [Smooth X.hom] (a : Γ(X.left, U))
    (θ : vectorFields X U) (η : TopForm X U) :
    TopForm.lieDerivative (a • θ) η = TopForm.lieDerivative θ (a • η) :=
  lieDerivative_smul_eq a θ η

end Field

section Line

variable (k : Type u) [Field k]

/-- The coordinate of the affine line. -/
abbrev coord : Γ((specOver k (Polynomial k)).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom Polynomial.X

/-- On the affine line `d/dx` is a vector field sending `x` to one. -/
theorem exists_vectorField_line :
    ∃ d : vectorFields (specOver k (Polynomial k)) ⊤, vectorFieldApply d (coord k) = 1 := by
  refine ⟨⟨derivationOperator Polynomial.derivative', fun W a b =>
    germ_injective fun y => localDerivation_mul Polynomial.derivative' (germ a y) (germ b y)⟩, ?_⟩
  refine (derivationOperator_apply (k := k) (A := Polynomial k) Polynomial.derivative'
    Polynomial.X).trans ?_
  simp

/-- On the affine line every vector field is its value at `x` times `d/dx`. -/
theorem vectorFields_line (d P : vectorFields (specOver k (Polynomial k)) ⊤)
    (hd : vectorFieldApply d (coord k) = 1) : P = vectorFieldApply P (coord k) • d := by
  let ι : Polynomial k →+* Γ((specOver k (Polynomial k)).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom
  have hι : ι = (Polynomial.aeval (coord k)).toRingHom := Polynomial.ringHom_ext
    (fun c => ((germ_injective fun y => (germ_algebraMap c y).symm : ι (Polynomial.C c) =
      algebraMap k Γ((specOver k (Polynomial k)).left, ⊤) c)).trans
        (Polynomial.aeval_C (coord k) c).symm)
    (Polynomial.aeval_X (coord k)).symm
  have hgen : Algebra.adjoin k {coord k} = ⊤ := by
    refine eq_top_iff.2 fun s _ => ?_
    obtain ⟨p, hp⟩ := (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv).2 s
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨p, (RingHom.congr_fun hι p).symm.trans hp⟩
  have : IsAffine (specOver k (Polynomial k)).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (Polynomial k))))
  refine vectorFieldDerivation_injective (isAffineOpen_top _)
    (Derivation.ext_of_adjoin_eq_top {coord k} hgen fun s hs => ?_)
  obtain rfl := Set.mem_singleton_iff.1 hs
  change vectorFieldApply P (coord k) =
    restrictSections _ le_rfl (vectorFieldApply P (coord k)) * vectorFieldApply d (coord k)
  rw [restrictSections_self, hd, mul_one]

instance : SmoothOfRelativeDimension 1 (specOver k (Polynomial k)).hom := by
  change SmoothOfRelativeDimension 1 (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1), CommRingCat.hom_ofHom]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 ?_)
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 k (MvPolynomial Unit k) := by
    simpa using Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k Unit
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
    (MvPolynomial.uniqueAlgEquiv k Unit)

/-- On some scheme, the affine line with `d = d/dx` and `f = x`, there is a form with value one
on `d` whose Lie derivative along `f d` has value one on `d` again. -/
theorem exists_form_lieDerivative : ∃ (X : Over (Spec (CommRingCat.of k))) (W : X.left.Opens)
    (_ : Nontrivial Γ(X.left, W)) (h : W ≤ W ⊓ dimensionLocus X 1) (d : vectorFields X W)
    (f : Γ(X.left, W)) (η : TopForm X W), vectorFieldApply d f = 1 ∧
      η.eval 1 ⟨W, h⟩ (fun _ => d) = 1 ∧
      (TopForm.lieDerivative (f • d) η).eval 1 ⟨W, h⟩ (fun _ => d) = 1 := by
  refine (exists_vectorField_line k).elim fun d hd => ?_
  have h : (⊤ : (specOver k (Polynomial k)).left.Opens) ≤
      ⊤ ⊓ dimensionLocus (specOver k (Polynomial k)) 1 := by
    rw [DimensionTests.dimensionLocus_eq_top (X := specOver k (Polynomial k)) 1, inf_idem]
  have : Nontrivial Γ((specOver k (Polynomial k)).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of
      (Polynomial k))).commRingCatIsoToRingEquiv.surjective.nontrivial
  exact ⟨specOver k (Polynomial k), ⊤, this, h, d, coord k, differential (coord k), hd,
    differential_eval_one h d (coord k) hd⟩

end Line

end

end ClassicalLanglands.TopFormTests
