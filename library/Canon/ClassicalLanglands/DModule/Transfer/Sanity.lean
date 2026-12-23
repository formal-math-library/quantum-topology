import Canon.ClassicalLanglands.DModule.Transfer
import Canon.ClassicalLanglands.DModule.Transpose.Sanity
import Canon.Lemmas.ClassicalLanglands.DModule.PullbackOperator
import Canon.Lemmas.ClassicalLanglands.DModule.TransferInverseImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageIdentity
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormFrame
import Canon.Lemmas.ClassicalLanglands.TopForm.TransposeLocal
import Canon.Lemmas.FurtherNotions.DModuleExamples.Conjugation
import Canon.Lemmas.FurtherNotions.DModuleExamples.TransferToPoint
import Canon.Lemmas.SatakeTheory.DModuleFoundations.AffineSpacePoints

/-!
# Tests for the transfer bimodules

For smooth `Y'` the bimodule `D_{Y→Y'}` is the inverse image `O_Y ⊗ f⁻¹D_{Y'}` of `D_{Y'}`. On its
sections `a ⊗ P` the functions of `Y'` pass from one factor to the other, the operators of `Y'`
multiply `P` from the right, and the vector fields of `Y` act by the Leibniz and the chain rule. On
a chart every section is a sum of `bₘ ⊗ ∂ᵐ` in exactly one way; for a polynomial map of affine
spaces the `bₘ` are polynomials. For the identity the two transfer bimodules are free of rank one
over `D_Y` on both sides, with the same operators from left and right. For the map to the point
`D_{pt←Y}` is the canonical bundle of `Y`, and at a point of the affine line `D_{line←pt}` consists
of the derivatives of the delta function. In coordinates `D_{Y'←Y}` is `D_{Y→Y'}` with the formal
adjoints acting from the other sides. On the affine line the operators `x d/dx` and `d/dx x` act
differently on `D_{Y←Y}`, and `D_{pt→line}` at the origin has a section which is no function. As the
sections are linear over `k` and have bounded order, the constants and a square root of minus one
act on them alike from both sides. Tensoring with `D_{Y→Y'}` is right exact, and exact along flat
maps.
-/

namespace ClassicalLanglands.TransferTests

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry
  DerivedGeometry.DifferentialOperatorSheafTests
open AlgebraicGeometry.Scheme.Modules (pullbackSectionHom)
open FurtherNotions (operatorModule transferSheaf)

attribute [local instance] sectionsAlgebra

section Functions

variable {k : Type u} [CommRing k] {Y Y' : Over (Spec (CommRingCat.of k))} (f : Y ⟶ Y')

/-- `D_{Y→Y'}` is a sheaf. -/
theorem isSheaf_transferBimodule :
    TopCat.Presheaf.IsSheaf (transferBimodule f).carrier.presheaf :=
  functionSetting_isSheaf f

/-- The constants act on `D_{Y→Y'}` alike from both sides. -/
theorem constant_act {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V) (c : k)
    (t : (transferBimodule f).carrier.obj (op U)) :
    (transferBimodule f).act h (.op (mulOn Y' V (algebraMap k _ c))) t =
      (show (differentialOperatorSheaf Y).obj.obj (op U) from
        mulOn Y U (algebraMap k _ c)) • t := by
  let φ : (functionSetting f).operators U := t
  refine OperatorSetting.operators_ext fun p m => ?_
  have e : restrictSections Y' (inf_le_right : p.1.1 ⊓ V ≤ V) (algebraMap k _ c) *
      restrictSections Y' inf_le_left m = c • restrictSections Y' inf_le_left m := by
    rw [AlgHom.commutes, Algebra.smul_def]
  have e' (x : Γ(Y.left, p.1.2)) : c • x = restrictSections Y p.2.1 (algebraMap k _ c) * x := by
    rw [AlgHom.commutes, Algebra.smul_def]
  refine (congrArg (φ.1 (OperatorSetting.shrink h p)) e).trans ((map_smul _ c _).trans ?_)
  exact (congrArg (c • ·) (OperatorSetting.apply_shrink φ h p m
    fun n => restrictSections_self Y _ n)).trans (e' _)

/-- If `Y` is not empty then `D_{Y→Y'}` is not zero. -/
theorem exists_section_ne_zero [Nonempty Y.left] :
    ∃ t : (transferBimodule f).carrier.obj (op ⊤), t ≠ 0 :=
  ⟨pullbackOperator f ⊤, pullbackOperator_ne_zero f⟩

/-- The section `a ⊗ P` of `D_{Y→Y'}`: the pullback of functions times `P`, multiplied by `a`. -/
def tensorSection {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V) (a : Γ(Y.left, U))
    (P : (differentialOperatorSheaf Y').obj.obj (op V)) : (transferBimodule f).carrier.obj (op U) :=
  (show (differentialOperatorSheaf Y).obj.obj (op U) from mulOn Y U a) •
    (transferBimodule f).act h (.op P) (pullbackOperator f U)

variable {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V) (a : Γ(Y.left, U))
  (P : differentialOperatorsOn Y' V)

/-- Functions of `Y'` pass from one factor of `a ⊗ P` to the other. -/
theorem tensorSection_mul (b : Γ(Y'.left, V)) :
    tensorSection f h (a * pullbackSections f h b) P = tensorSection f h a (mulOn Y' V b * P) := by
  refine OperatorSetting.operators_ext fun p m => ?_
  change restrictSections Y p.2.1 (a * pullbackSections f h b) *
      pullbackSections f (OperatorSetting.shrink h p).2.2
        (P.1 ⟨p.1.1 ⊓ V, inf_le_right⟩ (restrictSections Y' inf_le_left m)) =
    restrictSections Y p.2.1 a * pullbackSections f (OperatorSetting.shrink h p).2.2
      (restrictSections Y' inf_le_right b *
        P.1 ⟨p.1.1 ⊓ V, inf_le_right⟩ (restrictSections Y' inf_le_left m))
  rw [map_mul, map_mul, mul_assoc, restrict_pullbackSections, ← pullbackSections_restrict]

/-- The operators of `Y'` act on `a ⊗ P` by multiplying `P` from the right. -/
theorem act_tensorSection (Q : differentialOperatorsOn Y' V) :
    (transferBimodule f).act h (.op Q) (tensorSection f h a P) = tensorSection f h a (P * Q) := by
  refine (map_smul ((transferBimodule f).act h (.op Q)) _ _).trans ?_
  refine congrArg (fun t : (transferBimodule f).carrier.obj (op U) =>
    (show (differentialOperatorSheaf Y).obj.obj (op U) from mulOn Y U a) • t) ?_
  exact (DFunLike.congr_fun (map_mul ((transferBimodule f).act h) (.op Q) (.op P))
    (pullbackOperator f U)).symm

end Functions

section FunctionsIdentity

variable {k : Type u} [Field k] (Y : Over (Spec (CommRingCat.of k)))

/-- `D_{Y→Y}` is `D_Y`: it has a generator on which every operator acts from the right as from
the left, and every section is exactly one operator times the generator. -/
theorem exists_generator_id (U : Y.left.Opens) :
    ∃ e : (transferBimodule (𝟙 Y)).carrier.obj (op U),
      Function.Bijective (fun P : (differentialOperatorSheaf Y).obj.obj (op U) => P • e) ∧
      ∀ P : (differentialOperatorSheaf Y).obj.obj (op U),
        (transferBimodule (𝟙 Y)).act (U := U) (V := U) le_rfl (MulOpposite.op P) e = P • e := by
  refine ⟨pullbackOperator (𝟙 Y) U, (isCyclicOn_transferBimodule_id Y).bijective U,
    fun P => ?_⟩
  refine ((isCyclicOn_transferBimodule_id Y).act (U := U) (V := U) le_rfl P).trans ?_
  exact congrArg (fun Q : (differentialOperatorSheaf Y).obj.obj (op U) =>
    Q • (show (transferBimodule (𝟙 Y)).carrier.obj (op U) from pullbackOperator (𝟙 Y) U))
    (Subtype.ext (funext fun _ => rfl))

end FunctionsIdentity

section Forms

variable {k : Type u} [Field k] [CharZero k] {Y Y' : Over (Spec (CommRingCat.of k))}
  [Smooth Y.hom] [Smooth Y'.hom] (f : Y ⟶ Y')

/-- A function of `Y'` acts on `D_{Y'←Y}` by multiplying the argument. -/
theorem function_act {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (a : Γ(Y'.left, V)) (φ : (formSetting f).operators U) (p : OperatorIndex f.left.base U)
    (η : TopForm Y' p.1.1) :
    ((formRelativeAction f).act (U := U) (V := V) h (mulOn Y' V a) φ :
        (formSetting f).operators U).1 p η =
      φ.1 (OperatorSetting.shrink h p)
        (restrictSections Y' (inf_le_right : p.1.1 ⊓ V ≤ V) a •
          TopForm.restrict (inf_le_left : p.1.1 ⊓ V ≤ p.1.1) η : TopForm Y' (p.1.1 ⊓ V)) := by
  exact congrArg (fun ψ : (formOperatorsOn Y' V)ᵐᵒᵖ => φ.1 (OperatorSetting.shrink h p)
    (ψ.unop.1 ⟨p.1.1 ⊓ V, inf_le_right⟩ (TopForm.restrict inf_le_left η))) (transpose_mulOn a)

/-- A vector field of `Y'` acts on `D_{Y'←Y}` through minus the Lie derivative of the argument. -/
theorem field_act {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (θ : vectorFields Y' V) (φ : (formSetting f).operators U) (p : OperatorIndex f.left.base U)
    (η : TopForm Y' p.1.1) :
    ((formRelativeAction f).act (U := U) (V := V) h θ.1 φ : (formSetting f).operators U).1 p η =
      φ.1 (OperatorSetting.shrink h p) (-TopForm.lieDerivative
        (restrictVectorField inf_le_right θ) (TopForm.restrict inf_le_left η)) := by
  exact congrArg (fun ψ : (formOperatorsOn Y' V)ᵐᵒᵖ => φ.1 (OperatorSetting.shrink h p)
    (ψ.unop.1 ⟨p.1.1 ⊓ V, inf_le_right⟩ (TopForm.restrict inf_le_left η)))
      (transpose_vectorField θ)

/-- The product with an operator of `Y` is its right action. -/
theorem formRightMul_eq {U V : Y.left.Opens} (h : U ≤ V) (Q : differentialOperatorsOn Y V)
    (φ : (formRelativeAction f).carrier.obj (op U)) :
    formRightMul f h Q φ = formRightAction f (U := U) (V := V) h (.op Q) φ :=
  rfl

/-- An operator of `Y` on a larger open acts on the sections over `U` through its restriction. -/
theorem formRightAction_restrict {U V : Y.left.Opens} (h : U ≤ V)
    (Q : (differentialOperatorSheaf Y).obj.obj (op V))
    (φ : (formRelativeAction f).carrier.obj (op U)) :
    formRightAction f (U := U) (V := V) h (.op Q) φ =
      formRightAction f (U := U) (V := U) (le_refl U)
        (.op ((differentialOperatorSheaf Y).obj.map (homOfLE h).op Q)) φ :=
  (formRightAction_map f (homOfLE h) (le_refl U) Q φ).symm

/-- A function of `Y` acts on `D_{Y'←Y}` from the right by multiplying the value. -/
theorem function_formRightAction {U : Y.left.Opens} (a : Γ(Y.left, U))
    (φ : (formRelativeAction f).carrier.obj (op U)) (p : OperatorIndex f.left.base U)
    (η : TopForm Y' p.1.1) :
    (formRightMul f (le_refl U) (mulOn Y U a) φ : (formSetting f).operators U).1 p η =
      formMulHom Y p.1.2 (restrictSections Y p.2.1 a) (φ.1 p η) := by
  refine (congrArg (fun ψ : (formSetting f).operators U => ψ.1 p η)
    (formRightAction_eq f (le_refl U) (mulOn Y U a) φ)).trans ?_
  change (transpose Y U (mulOn Y U a)).unop.1 ⟨p.1.2, p.2.1⟩ (φ.1 p η) = _
  rw [transpose_mulOn]
  rfl

/-- A vector field of `Y` acts on `D_{Y'←Y}` from the right through minus the Lie derivative of the
value. -/
theorem field_formRightAction {U : Y.left.Opens} (θ : vectorFields Y U)
    (φ : (formRelativeAction f).carrier.obj (op U)) (p : OperatorIndex f.left.base U)
    (η : TopForm Y' p.1.1) :
    (formRightMul f (le_refl U) θ.1 φ : (formSetting f).operators U).1 p η =
      -TopForm.lieDerivative (restrictVectorField p.2.1 θ) (φ.1 p η) := by
  refine (congrArg (fun ψ : (formSetting f).operators U => ψ.1 p η)
    (formRightAction_eq f (le_refl U) θ.1 φ)).trans ?_
  change (transpose Y U θ.1).unop.1 ⟨p.1.2, p.2.1⟩ (φ.1 p η) = _
  rw [transpose_vectorField]
  rfl

omit [CharZero k] [Smooth Y.hom] [Smooth Y'.hom] in
/-- An operator on an open of `Y'` as a section of `f⁻¹D_{Y'}`. -/
def inverseImageOperator {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (P : (differentialOperatorSheaf Y').obj.obj (op V)) :
    (inverseImageRing f.left.base (differentialOperatorSheaf Y').obj).obj.obj (op U) :=
  toGerms h P

/-- The action of `f⁻¹D_{Y'}` on `D_{Y'←Y}` extends that of the operators on the opens of `Y'`,
and the right action is that of `D_Y`. -/
theorem transferBimoduleLeft_actions {U : Y.left.Opens} {V : Y'.left.Opens}
    (h : U ≤ f.left ⁻¹ᵁ V) (P : (differentialOperatorSheaf Y').obj.obj (op V))
    {W : Y.left.Opens} (hW : U ≤ W) (Q : (differentialOperatorSheaf Y).obj.obj (op W))
    (t : (transferBimoduleLeft f).carrier.obj (op U)) :
    inverseImageOperator f h P • t = (formRelativeAction f).act h P t ∧
      (transferBimoduleLeft f).act (U := U) (V := W) hW (MulOpposite.op Q) t =
        formRightAction f hW (MulOpposite.op Q) t :=
  ⟨(formRelativeAction f).smul_toGerms h P t, rfl⟩

end Forms

section FormsIdentity

variable {k : Type u} [Field k] [CharZero k] (Y : Over (Spec (CommRingCat.of k))) [Smooth Y.hom]

/-- Restriction of top forms, as a section of `D_{Y←Y}`. -/
def restrictionSection (U : Y.left.Opens) : (formSetting (𝟙 Y)).operators U :=
  ⟨fun p => restrictFormLinear Y p.2.2, fun _ _ _ _ _ => rfl,
    fun _ _ => ⟨⊤, trivial, 0, fun p _ => isOrderLE_zero_iff.2 fun a η =>
      (TopForm.restrict_smul p.2.2 a η).trans (congrArg (· • TopForm.restrict p.2.2 η)
        (pullbackSections_id Y p.2.2 a).symm)⟩⟩

omit [CharZero k] [Smooth Y.hom] in
/-- A section of `D_{Y←Y}` as an operator on the forms of the opens of `Y`. -/
def formOperatorOfSection {U : Y.left.Opens} (φ : (formSetting (𝟙 Y)).operators U) :
    BoundedFormOperator (Y := Y) U :=
  ⟨⟨fun W => transferValue (𝟙 Y) φ ⟨(W.1, W.1), W.2, le_refl W.1⟩,
      fun W W' h η =>
        φ.2.1 ⟨(W.1, W.1), W.2, le_refl W.1⟩ ⟨(W'.1, W'.1), W'.2, le_refl W'.1⟩ h h η⟩,
    fun x hx => by
      obtain ⟨W, hW, n, hn⟩ := φ.2.2 x hx
      refine ⟨W, hW, n, fun V hV => ?_⟩
      refine IsOrderLE.change id (fun _ => rfl) (fun a => ?_) (hn ⟨(V.1, V.1), V.2, le_refl V.1⟩ hV)
      refine congrArg (formMulHom Y V.1) ?_
      exact ((pullbackSections_id Y le_rfl a).trans (restrictSections_self Y V.1 a)).symm⟩

/-- Every section of `D_{Y←Y}` is the generator times exactly one operator from the right. -/
theorem bijective_formPostcompose_id (U : Y.left.Opens) :
    Function.Bijective fun P : differentialOperatorsOn Y U =>
      formPostcompose (𝟙 Y) (transposeOn le_rfl P) (restrictionSection Y U) := by
  refine ⟨fun P Q e => transposeOn_injective U (Subtype.ext (Subtype.ext (funext fun W =>
      LinearMap.ext fun η => congrArg (fun ψ : (formSetting (𝟙 Y)).operators U =>
        ψ.1 ⟨(W.1, W.1), W.2, le_rfl⟩ η) e))), fun φ => ?_⟩
  obtain ⟨P, hP, -⟩ := existsUnique_transposeOn_eq (formOperatorOfSection Y φ)
  refine ⟨P, OperatorSetting.operators_ext fun p η => ?_⟩
  refine (congrArg (fun ψ : BoundedFormOperator (Y := Y) U =>
    ψ.1.1 ⟨p.1.2, p.2.1⟩ (TopForm.restrict p.2.2 η)) hP).trans ?_
  exact (φ.2.1 p ⟨(p.1.2, p.1.2), p.2.1, le_rfl⟩ p.2.2 le_rfl η).symm

/-- On the generator the two actions agree, for operators on any open around `U`. -/
theorem formPrecompose_restrictionSection {U V : Y.left.Opens} (h : U ≤ V)
    (h' : U ≤ (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ V) (P : differentialOperatorsOn Y V) :
    formPrecompose (𝟙 Y) h' P (restrictionSection Y U) =
      formPostcompose (𝟙 Y) (transposeOn h P) (restrictionSection Y U) := by
  refine OperatorSetting.operators_ext fun p η => ?_
  change TopForm.restrict (OperatorSetting.shrink h' p).2.2
      ((transpose Y V P).unop.1 ⟨p.1.1 ⊓ V, inf_le_right⟩ (TopForm.restrict inf_le_left η)) =
    (transpose Y V P).unop.1 ⟨p.1.2, p.2.1.trans h⟩ (TopForm.restrict p.2.2 η)
  exact (transpose Y V P).unop.2 ⟨p.1.1 ⊓ V, inf_le_right⟩ ⟨p.1.2, p.2.1.trans h⟩
    (le_inf p.2.2 (p.2.1.trans h)) (TopForm.restrict inf_le_left η)

/-- `D_{Y←Y}` is `D_Y`: it has a generator on which an operator acts through `formRelativeAction`
as through `formRightAction`, and every section is the generator times exactly one operator. -/
theorem exists_form_generator_id (U : Y.left.Opens) :
    ∃ e : (formRelativeAction (𝟙 Y)).carrier.obj (op U),
      Function.Bijective (fun P : (differentialOperatorSheaf Y).obj.obj (op U) =>
        formRightAction (𝟙 Y) (U := U) (V := U) (le_refl U) (.op P) e) ∧
      ∀ P : (differentialOperatorSheaf Y).obj.obj (op U),
        (formRelativeAction (𝟙 Y)).act (U := U) (V := U) (le_refl U) P e =
          formRightAction (𝟙 Y) (U := U) (V := U) (le_refl U) (.op P) e := by
  have h (P : differentialOperatorsOn Y U) :=
    formRightAction_eq (𝟙 Y) (le_refl U) P (restrictionSection Y U)
  exact ⟨restrictionSection Y U,
    (congrArg Function.Bijective (funext h)).mpr (bijective_formPostcompose_id Y U),
    fun P => (formPrecompose_restrictionSection Y (le_refl U) (le_refl U) P).trans (h P).symm⟩

/-- The bimodule `D_{Y←Y}` is free of rank one from the right, with the same operators from the
left. -/
theorem exists_left_generator_id (U : Y.left.Opens) :
    ∃ e : (transferBimoduleLeft (𝟙 Y)).carrier.obj (op U),
      Function.Bijective (fun P : (differentialOperatorSheaf Y).obj.obj (op U) =>
        (transferBimoduleLeft (𝟙 Y)).act (U := U) (V := U) (le_refl U) (.op P) e) ∧
      ∀ P : (differentialOperatorSheaf Y).obj.obj (op U),
        inverseImageOperator (𝟙 Y) (V := U) (le_refl U) P • e =
          (transferBimoduleLeft (𝟙 Y)).act (U := U) (V := U) (le_refl U) (.op P) e := by
  obtain ⟨e, he, he'⟩ := exists_form_generator_id Y U
  exact ⟨e, he, fun P => ((formRelativeAction (𝟙 Y)).smul_toGerms _ P e).trans (he' P)⟩

end FormsIdentity

section Coordinates

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)

/-- For smooth `Y` the bimodule `D_{X→Y}` is the inverse image `f^*D_Y = O_X ⊗_{f⁻¹O} f⁻¹D_Y`: over
the functions of `X` they are isomorphic, and the pullback `1 ⊗ P` of an operator `P` of `Y`
corresponds to the product of the pullback of functions with `P`. -/
theorem exists_inverseImage_iso [Smooth Y.hom] :
    ∃ e : (Scheme.Modules.pullback f.left).obj (operatorModule Y) ≅ transferSheaf f,
      ∀ {U : X.left.Opens} {V : Y.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
        (P : (differentialOperatorSheaf Y).obj.obj (op V)),
        e.hom.val.app (op U) (pullbackSectionHom f.left (operatorModule Y) h P) =
          (transferBimodule f).act h (.op P) (pullbackOperator f U) :=
  exists_iso_pullback_operators f

/-- An affine open of a scheme with coordinates on it. -/
structure Chart (X : Over (Spec (CommRingCat.of k))) where
  /-- The affine open. -/
  domain : X.left.Opens
  isAffineOpen : IsAffineOpen domain
  /-- The dimension. -/
  dim : ℕ
  le_dimensionLocus : domain ≤ dimensionLocus X dim
  /-- The coordinates. -/
  coordinates : CoordinateSystem k Γ(X.left, domain) (Fin dim)

/-- The products of powers of the coordinate derivations. -/
def Chart.monomial (c : Chart X) (m : Fin c.dim →₀ ℕ) :
    (differentialOperatorSheaf X).obj.obj (op c.domain) :=
  (differentialFrameOn X c.isAffineOpen c.coordinates).opMonomial m

/-- On a chart of `Y` with derivations `∂` the sections of `D_{X→Y}` over a quasi-compact open are
the sums `∑ bₘ ⊗ ∂ᵐ`, in exactly one way. -/
theorem existsUnique_coordinates (d : Chart Y) {U : X.left.Opens} (h : U ≤ f.left ⁻¹ᵁ d.domain)
    (hU : IsCompact (U : Set X.left)) (t : (transferBimodule f).carrier.obj (op U)) :
    ∃! b : (Fin d.dim →₀ ℕ) →₀ Γ(X.left, U),
      b.sum (fun m a => tensorSection f h a (d.monomial m)) = t := by
  have H : Function.Bijective ((fun b : (Fin d.dim →₀ ℕ) →₀ Γ(X.left, U) =>
      b.sum fun m a => tensorSection f h a (d.monomial m)) ∘ AddMonoidAlgebra.coeffAddEquiv) :=
    transferSection_bijective f d.isAffineOpen d.coordinates h hU
  exact ((Function.Bijective.of_comp_iff _ AddMonoidAlgebra.coeffAddEquiv.bijective).1
    H).existsUnique t

/-- The coordinate derivations as operators on a chart. -/
def Chart.derivation (c : Chart X) (j : Fin c.dim) :
    (differentialOperatorSheaf X).obj.obj (op c.domain) :=
  (differentialFrameOn X c.isAffineOpen c.coordinates).op j

/-- A vector field `v` of `X` sends `a ⊗ P` to `v(a) ⊗ P + ∑ⱼ a v(f^*yⱼ) ⊗ ∂ⱼ P`, for the
coordinates `yⱼ` on a chart of `Y`: the Leibniz rule and the chain rule. -/
theorem field_smul_tensorSection (d : Chart Y) {U : X.left.Opens} (h : U ≤ f.left ⁻¹ᵁ d.domain)
    (v : vectorFields X U) (a : Γ(X.left, U))
    (P : (differentialOperatorSheaf Y).obj.obj (op d.domain)) :
    (show (differentialOperatorSheaf X).obj.obj (op U) from v.1) • tensorSection f h a P =
      tensorSection f h (vectorFieldApply v a) P +
        ∑ j, tensorSection f h
          (a * vectorFieldApply v (pullbackSections f h (d.coordinates.coord j)))
          (d.derivation j * P) :=
  FurtherNotions.transferLeftAction_operatorPairing f d.isAffineOpen d.coordinates h v.2 a P

/-- The formal adjoint of an operator on a chart: it fixes functions, changes the sign of the
coordinate derivations and reverses products. -/
def Chart.adjoint (c : Chart X) (P : (differentialOperatorSheaf X).obj.obj (op c.domain)) :
    (differentialOperatorSheaf X).obj.obj (op c.domain) :=
  ((differentialFrameOn X c.isAffineOpen c.coordinates).transposeEquiv P).unop

variable [Smooth X.hom] [Smooth Y.hom] (c : Chart X) (d : Chart Y)
  (h : c.domain ≤ f.left ⁻¹ᵁ d.domain)

/-- On charts of `X` and `Y` the sections of `D_{Y←X}` are those of `D_{X→Y}`, by the values of the
top forms on the coordinate fields, as in `ω_X ⊗ D_{X→Y} ⊗ f⁻¹ω_Y⁻¹`. -/
def chartEquiv : (formRelativeAction f).carrier.obj (op c.domain) ≃+
    (transferBimodule f).carrier.obj (op c.domain) :=
  transferFormEquiv f c.isAffineOpen c.coordinates c.le_dimensionLocus d.isAffineOpen
    d.coordinates d.le_dimensionLocus le_rfl h

/-- On charts an operator of `Y` acts on `D_{Y←X}` as its formal adjoint acts on `D_{X→Y}` from the
right. -/
theorem chartEquiv_act (P φ) :
    chartEquiv f c d h ((formRelativeAction f).act (U := c.domain) (V := d.domain) h P φ) =
      (transferBimodule f).act (U := c.domain) (V := d.domain) h (.op (d.adjoint P))
        (chartEquiv f c d h φ) :=
  transferFormEquiv_formPrecompose f c.isAffineOpen c.coordinates c.le_dimensionLocus
    d.isAffineOpen d.coordinates d.le_dimensionLocus le_rfl h P φ

/-- On charts an operator of `X` acts on `D_{Y←X}` as its formal adjoint acts on `D_{X→Y}` from the
left. -/
theorem chartEquiv_right (Q φ) :
    chartEquiv f c d h (formRightAction f (U := c.domain) (V := c.domain) (le_refl _) (.op Q) φ) =
      c.adjoint Q • chartEquiv f c d h φ := by
  refine (congrArg (chartEquiv f c d h) (formRightAction_eq f (le_refl _) Q φ)).trans ?_
  exact transferFormEquiv_formPostcompose f c.isAffineOpen c.coordinates c.le_dimensionLocus
    d.isAffineOpen d.coordinates d.le_dimensionLocus le_rfl h Q φ

end Coordinates

section PolynomialMap

open MvPolynomial

variable (k : Type u) [Field k] [CharZero k]

/-- Affine space with its variables as coordinates. -/
def affineChart (n : ℕ) : Chart (affineSpaceOver k n) where
  domain := ⊤
  isAffineOpen := isAffineOpen_top (Spec _)
  dim := n
  le_dimensionLocus := (LanglandsStatement.dimensionLocus_eq_top _ n).ge
  coordinates := affineSpaceCoordinates k n

/-- The partial derivatives as operators on affine space. -/
def partialDerivative {n : ℕ} (j : Fin n) :
    (differentialOperatorSheaf (affineSpaceOver k n)).obj.obj (op ⊤) :=
  (affineChart k n).derivation j

variable {k} {m n : ℕ} (F : Fin n → MvPolynomial (Fin m) k)

/-- The map of affine spaces with the polynomials `F` as components. -/
def polynomialMap : affineSpaceOver k m ⟶ affineSpaceOver k n :=
  specMapOver (aeval F)

/-- The section `a ⊗ P` of `D_{X→Y}` for a polynomial `a`. -/
def polynomialSection (a : MvPolynomial (Fin m) k)
    (P : (differentialOperatorSheaf (affineSpaceOver k n)).obj.obj (op ⊤)) :
    (transferBimodule (polynomialMap F)).carrier.obj (op ⊤) :=
  tensorSection (polynomialMap F) (V := ⊤) le_top (functionsOnSpec k _ a) P

/-- For a polynomial map every section of `D_{X→Y}` is a sum `∑ aₘ ⊗ ∂ᵐ` with polynomials `aₘ`, in
exactly one way. -/
theorem existsUnique_polynomials (t : (transferBimodule (polynomialMap F)).carrier.obj (op ⊤)) :
    ∃! a : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin m) k,
      a.sum (fun j p => polynomialSection F p ((affineChart k n).monomial j)) = t := by
  let σ := functionsOnSpec k (MvPolynomial (Fin m) k)
  let s (j : Fin n →₀ ℕ) (b : Γ((affineSpaceOver k m).left, ⊤)) :=
    tensorSection (polynomialMap F) (V := ⊤) le_top b ((affineChart k n).monomial j)
  have hs (j) : s j 0 = 0 := by
    unfold s tensorSection
    rw [map_zero]
    exact zero_smul ((differentialOperatorSheaf (affineSpaceOver k m)).obj.obj (op ⊤)) _
  have h : ∃! b : (Fin n →₀ ℕ) →₀ Γ((affineSpaceOver k m).left, ⊤), b.sum s = t :=
    existsUnique_coordinates (polynomialMap F) (affineChart k n) (U := ⊤) le_top
      (isAffineOpen_top (Spec _)).isCompact t
  refine ((Finsupp.mapRange.addEquiv σ.toAddEquiv).toEquiv.existsUnique_congr fun {a} => ?_).2 h
  exact Eq.congr_left (Finsupp.sum_mapRange_index (hf := map_zero σ) hs).symm

/-- For a polynomial map `∂ᵢ` sends `a ⊗ P` to `∂ᵢa ⊗ P + ∑ⱼ a ∂ᵢFⱼ ⊗ ∂ⱼ P`. -/
theorem partialDerivative_smul_polynomialSection (i : Fin m) (a : MvPolynomial (Fin m) k)
    (P : (differentialOperatorSheaf (affineSpaceOver k n)).obj.obj (op ⊤)) :
    partialDerivative k i • polynomialSection F a P =
      polynomialSection F (pderiv i a) P +
        ∑ j, polynomialSection F (a * pderiv i (F j)) (partialDerivative k j * P) := by
  let v : vectorFields (affineSpaceOver k m) ⊤ :=
    ⟨partialDerivative k i,
      frameOp_mem_vectorFields (isAffineOpen_top (Spec _)) (affineSpaceCoordinates k m) i⟩
  have hv (p : MvPolynomial (Fin m) k) :
      vectorFieldApply v (functionsOnSpec k _ p) = functionsOnSpec k _ (pderiv i p) :=
    (differentialFrameOn_op_apply (affineSpaceOver k m) (isAffineOpen_top (Spec _))
      (affineSpaceCoordinates k m) i (functionsOnSpec k _ p)).trans
        (affineSpaceCoordinates_deriv k m i p)
  refine (field_smul_tensorSection (polynomialMap F) (affineChart k n) le_top v _ P).trans ?_
  refine congrArg₂ (· + ·) (congrArg (tensorSection _ _ · P) (hv a))
    (Finset.sum_congr rfl fun (j : Fin n) _ => congrArg (tensorSection _ _ · _) ?_)
  refine (congrArg (functionsOnSpec k _ a * vectorFieldApply v ·)
    (pullbackSections_specMapOver (aeval F) (X j))).trans ?_
  rw [aeval_X, hv, map_mul]

end PolynomialMap

section Point

open Point Polynomial

variable (k : Type u) [Field k] [CharZero k]

instance : Smooth (point k).hom := inferInstanceAs (Smooth (𝟙 _))

instance : Smooth (affineSpaceOver k 1).hom := SmoothOfRelativeDimension.smooth 1 _

variable {k} {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]

/-- For the map `p` to the point `D_{pt←Y}` is the canonical bundle of `Y`: an operator of `Y` acts
through its transpose and a constant by multiplication. -/
theorem exists_equiv_canonical (p : Y ⟶ point k) (U : Y.left.Opens) :
    ∃ e : (formRelativeAction p).carrier.obj (op U) ≃+ TopForm Y U,
      (∀ (V : Y.left.Opens) (h : U ≤ V) (Q : differentialOperatorsOn Y V)
          (φ : (formRelativeAction p).carrier.obj (op U)),
        e (formRightAction p h (.op Q) φ) = (transpose Y V Q).unop.1 ⟨U, h⟩ (e φ)) ∧
      ∀ (c : k) (φ : (formRelativeAction p).carrier.obj (op U)),
        e ((formRelativeAction p).act (V := ⊤) le_top (mulOn (point k) ⊤ (algebraMap k _ c)) φ) =
          c • e φ :=
  exists_equiv_topForm p U

/-- For the map `p` to the point the bimodule `D_{pt←Y}` is the canonical bundle of `Y`, on which
the operators of `Y` act from the right through their transposes. -/
theorem exists_left_equiv_canonical (p : Y ⟶ point k) (U : Y.left.Opens) :
    ∃ e : (transferBimoduleLeft p).carrier.obj (op U) ≃+ TopForm Y U,
      ∀ (V : Y.left.Opens) (h : U ≤ V) (Q : differentialOperatorsOn Y V)
        (t : (transferBimoduleLeft p).carrier.obj (op U)),
        e ((transferBimoduleLeft p).act (U := U) (V := V) h (.op Q) t) =
          (transpose Y V Q).unop.1 ⟨U, h⟩ (e t) :=
  exists_bimodule_equiv_topForm p U

/-- At a point `o` of the affine line `D_{line←pt}` is `k[∂] δ`: for the coordinate `x` at the point
and its derivation `∂` there is a section `δ` with `x δ = 0`, and every section is `q(∂) δ` for
exactly one polynomial `q`. -/
theorem exists_delta (o : point k ⟶ affineSpaceOver k 1) :
    ∃ (x : Γ((affineSpaceOver k 1).left, ⊤)) (d : vectorFields (affineSpaceOver k 1) ⊤)
      (δ : (formRelativeAction o).carrier.obj (op ⊤)), vectorFieldApply d x = 1 ∧
        (formRelativeAction o).act (V := ⊤) le_top (mulOn _ ⊤ x) δ = 0 ∧
        Function.Bijective fun q : k[X] =>
          (formRelativeAction o).act (V := ⊤) le_top (aeval d.1 q) δ :=
  exists_delta_at k o

/-- At a point `o` of the affine line the bimodule `D_{line←pt}` is `k[∂] δ`, with `x δ = 0`, over
the operators of the line near the point. -/
theorem exists_left_delta (o : point k ⟶ affineSpaceOver k 1) :
    ∃ (x : Γ((affineSpaceOver k 1).left, ⊤)) (d : vectorFields (affineSpaceOver k 1) ⊤)
      (δ : (transferBimoduleLeft o).carrier.obj (op ⊤)), vectorFieldApply d x = 1 ∧
        inverseImageOperator o (U := ⊤) (V := ⊤) le_top (mulOn _ ⊤ x) • δ = 0 ∧
        Function.Bijective fun q : k[X] =>
          inverseImageOperator o (U := ⊤) (V := ⊤) le_top (aeval d.1 q) • δ :=
  exists_bimodule_delta_at k o

end Point

section Line

variable (k : Type u) [Field k]

/-- Operators act on `D_{Y←Y}` of the affine line, from either side, without commuting: `x d/dx`
and `d/dx x` send a section to different ones. -/
theorem exists_actions_differ [CharZero k] : ∃ (X : Over (Spec (CommRingCat.of k)))
    (_ : Smooth X.hom) (P Q : (differentialOperatorSheaf X).obj.obj (op ⊤))
    (e : (formRelativeAction (𝟙 X)).carrier.obj (op ⊤)),
    formRightAction (𝟙 X) (V := ⊤) le_top (.op (P * Q)) e ≠
        formRightAction (𝟙 X) (V := ⊤) le_top (.op (Q * P)) e ∧
      (formRelativeAction (𝟙 X)).act (V := ⊤) le_top (P * Q) e ≠
        (formRelativeAction (𝟙 X)).act (V := ⊤) le_top (Q * P) e := by
  obtain ⟨d, x, dx, h, ⟨-, hdx⟩, h₁, h₂⟩ := TransposeTests.exists_transpose_line k
  have hne : mulOn _ ⊤ x * d.1 ≠ d.1 * mulOn _ ⊤ x := fun e => by
    rw [e, h₂, eq_comm, neg_eq_zero] at h₁
    rw [h₁] at hdx
    exact zero_ne_one hdx
  obtain ⟨e, he, he'⟩ := exists_form_generator_id (TransposeTests.line k) ⊤
  refine ⟨_, inferInstance, mulOn _ ⊤ x, d.1, e, fun H => hne (he.injective H), fun H => ?_⟩
  exact hne (he.injective (((he' _).symm.trans H).trans (he' _)))

/-- The bimodule `D_{X→X}` of the line has non-zero sections. -/
theorem exists_nontrivial_transferBimodule : ∃ (X : Over (Spec (CommRingCat.of k)))
    (U : X.left.Opens),
    Nontrivial ((transferBimodule (𝟙 X)).carrier.obj (Opposite.op U)) := by
  let X := specOver k (Polynomial k)
  have : Nonempty X.left := inferInstanceAs (Nonempty (Spec (CommRingCat.of (Polynomial k))))
  obtain ⟨t, ht⟩ := exists_section_ne_zero (𝟙 X)
  exact ⟨X, ⊤, ⟨⟨t, 0, ht⟩⟩⟩

end Line

section Balanced

variable {k : Type} [Field k] [CharZero k] {Y Y' : Over (Spec (CommRingCat.of k))}

/-- A square root of minus one acts on `D_{Y→Y'}` alike from both sides, since the sections have
bounded order. -/
theorem sqrt_neg_one_balanced (f : Y ⟶ Y') (U : Y.left.Opens) (V₀ : Y'.left.Opens)
    (h : U ≤ f.left ⁻¹ᵁ V₀) (a : Γ(Y'.left, V₀)) (ha : a * a = -1)
    (φ : (transferBimodule f).carrier.obj (op U)) :
    (transferBimodule f).act h (MulOpposite.op (mulOn Y' V₀ a)) φ =
      (show (differentialOperatorSheaf Y).obj.obj (op U) from
        mulOn Y U (pullbackSections f h a)) • φ := by
  refine OperatorSetting.operators_ext fun p m => TopCat.Presheaf.IsSheaf.section_ext
    Y.left.sheaf.2 fun x hx => ?_
  set ψ : (functionSetting f).operators U := φ
  obtain ⟨W, hW, n, hn⟩ := ψ.2.2 x (p.2.1 hx)
  let q : OperatorIndex f.left.base U := ⟨(p.1.1 ⊓ V₀, p.1.2 ⊓ W), inf_le_left.trans p.2.1,
    inf_le_left.trans (le_inf p.2.2 (p.2.1.trans h))⟩
  have hb : restrictSections Y' (inf_le_right : p.1.1 ⊓ V₀ ≤ V₀) a *
      restrictSections Y' inf_le_right a = -1 := by rw [← map_mul, ha, map_neg, map_one]
  refine ⟨p.1.2 ⊓ W, inf_le_left, ⟨hx, hW⟩, ?_⟩
  change restrictSections Y inf_le_left (ψ.1 (OperatorSetting.shrink h p)
      (restrictSections Y' inf_le_right a * restrictSections Y' inf_le_left m)) =
    restrictSections Y inf_le_left (restrictSections Y p.2.1 (pullbackSections f h a) *
      (show Γ(Y.left, p.1.2) from ψ.1 p m))
  have e₁ : ∀ z, restrictSections Y inf_le_left (ψ.1 (OperatorSetting.shrink h p) z) = ψ.1 q z :=
    fun z => (ψ.2.1 (OperatorSetting.shrink h p) q le_rfl inf_le_left z).trans
      (congrArg (ψ.1 q) (restrictSections_self Y' _ z))
  refine (e₁ _).trans (Eq.trans ?_ (map_mul (restrictSections Y inf_le_left)
    (restrictSections Y p.2.1 (pullbackSections f h a)) (show Γ(Y.left, p.1.2) from ψ.1 p m)).symm)
  refine Eq.trans (FurtherNotions.Conjugation.isOrderLE_apply_sqrt (hn q inf_le_right) hb
      (restrictSections Y' inf_le_left m))
    (congrArg₂ (fun s t : Γ(Y.left, p.1.2 ⊓ W) => s * t) ?_
      (ψ.2.1 p q inf_le_left inf_le_left m).symm)
  exact ((pullbackSections_restrict f q.2.2 inf_le_right a).symm.trans
    (restrict_pullbackSections f h q.2.1 a).symm).trans
      (restrictSections_restrictSections Y p.2.1 inf_le_left _).symm

end Balanced

section Exactness

open Limits

variable {k : Type u} [Field k] {Y Y' : Over (Spec (CommRingCat.of k))} (f : Y ⟶ Y')

/-- The functor `M ↦ D_{Y→Y'} ⊗ f⁻¹M` from `D_{Y'}`-modules to `D_Y`-modules. -/
def tensorTransfer : SheafOfModules.{u} (differentialOperatorSheaf Y') ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y) :=
  SheafOfModules.forget _ ⋙ (transferBimodule f).tensor ⋙ PresheafOfModules.sheafification (𝟙 _)

/-- Tensoring with `D_{Y→Y'}` is right exact. -/
theorem preservesFiniteColimits_tensorTransfer : PreservesFiniteColimits (tensorTransfer f) :=
  have : (tensorTransfer f).IsLeftAdjoint :=
    (transferBimodule f).sheafTensorAdjunction.isLeftAdjoint
  inferInstance

/-- **Flat maps**: along a flat map to a smooth `Y'` tensoring with `D_{Y→Y'}` is exact. -/
theorem preservesFiniteLimits_tensorTransfer [CharZero k] [Smooth Y'.hom] [Flat f.left] :
    PreservesFiniteLimits (tensorTransfer f) :=
  (isStalkFlat_transferBimodule f).preservesFiniteLimits_sheafTensorOnSheaves

end Exactness

section Origin

/-- At the origin of the affine line `D_{pt→line}` has more than functions: the derivative
followed by evaluation takes one to zero and `x` to one. -/
theorem exists_derivative_at_origin (k : Type u) [Field k] [CharZero k] :
    ∃ (Y Y' : Over (Spec (CommRingCat.of k))) (f : Y ⟶ Y') (_ : Nontrivial Γ(Y.left, ⊤))
      (d : vectorFields Y' ⊤) (x : Γ(Y'.left, ⊤)),
      ((transferBimodule f).act (U := ⊤) (V := ⊤) le_top (.op d.1) (pullbackOperator f ⊤) :
          (functionSetting f).operators ⊤).1 ⟨(⊤, ⊤), le_rfl, le_top⟩ (1 : Γ(Y'.left, ⊤)) =
            (0 : Γ(Y.left, ⊤)) ∧
        ((transferBimodule f).act (U := ⊤) (V := ⊤) le_top (.op d.1) (pullbackOperator f ⊤) :
          (functionSetting f).operators ⊤).1 ⟨(⊤, ⊤), le_rfl, le_top⟩ x = (1 : Γ(Y.left, ⊤)) := by
  obtain ⟨d, hd⟩ := TopFormTests.exists_vectorField_line k
  let o : specOver k k ⟶ specOver k (Polynomial k) :=
    Over.homMk (Spec.map (CommRingCat.ofHom
      (Polynomial.aeval (0 : k)).toRingHom)) (by
        change Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp]
        congr 1
        ext c
        simp)
  have : Nontrivial Γ((specOver k k).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.surjective.nontrivial
  refine ⟨_, _, o, this, d, TopFormTests.coord k, ?_, ?_⟩
  all_goals change pullbackSections o _ (d.1.1 ⟨⊤ ⊓ ⊤, inf_le_right⟩
      (restrictSections _ inf_le_left _)) = _
  · rw [map_one]
    exact (congrArg _ (TopFormTests.vectorField_one (restrictVectorField inf_le_right d))).trans
      (map_zero _)
  · rw [← d.1.2.1 ⟨⊤, le_rfl⟩ ⟨⊤ ⊓ ⊤, inf_le_right⟩ inf_le_left]
    refine (congrArg (fun s => pullbackSections o _ (restrictSections _ inf_le_left s)) hd).trans ?_
    exact (congrArg _ (map_one _)).trans (map_one _)

end Origin

end

end ClassicalLanglands.TransferTests
