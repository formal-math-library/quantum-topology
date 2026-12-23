import Canon.ClassicalLanglands.DModule.DualityTarget
import Canon.ClassicalLanglands.DModule.TopForm.Sanity
import Canon.LanglandsStatement.ExtensionByZero
import Canon.Lemmas.ClassicalLanglands.DModule.PuncturedLineExtension
import Canon.Lemmas.ClassicalLanglands.TopForm.NonOperator

/-!
# Tests for the differential operators from top forms to functions

Evaluation of a form on a vector field `d` of a part of dimension one is such an operator, on
which the second action of `d` is minus the first. On the affine line it takes the value one on
`dx`, so it survives in the associated sheaf; there it takes `x dx` to `x`, so the first action of
`d` gives one and the second minus one.  In a chart the operators from forms to functions are free
of rank one: their values on the coordinate form are all differential operators, each once, and
the sheaf is free of rank one over the first action on a generator on which the second action of a
function is the first and that of a coordinate derivation minus the first.  On the affine line
not every compatible family of linear maps is an operator from forms to functions.
-/

namespace ClassicalLanglands.DualityTargetTests

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.DifferentialOperatorSheafTests
  Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra

section General

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

/-- Evaluation of forms on a vector field is linear over functions. -/
def evalAt {V : X.left.Opens} (hV : V ≤ dimensionLocus X 1) (d : vectorFields X V) :
    TopForm X V →ₗ[Γ(X.left, V)] Γ(X.left, V) where
  toFun η := η.eval 1 ⟨V, le_inf le_rfl hV⟩ (fun _ => d)
  map_add' η η' := eval_add η η' 1 ⟨V, le_inf le_rfl hV⟩ (fun _ => d)
  map_smul' a η := (eval_formSMul a η 1 ⟨V, le_inf le_rfl hV⟩ fun _ => d).trans
    (congrArg (· * _) (restrictSections_self X V a))

theorem evalAt_apply {V : X.left.Opens} (hV : V ≤ dimensionLocus X 1) (d : vectorFields X V)
    (η : TopForm X V) : evalAt hV d η = η.eval 1 ⟨V, le_inf le_rfl hV⟩ (fun _ => d) :=
  rfl

theorem restrict_evalAt {V V' : X.left.Opens} (h : V' ≤ V) (hV : V ≤ dimensionLocus X 1)
    (d : vectorFields X V) (η : TopForm X V) :
    restrictSections X h (evalAt hV d η) =
      evalAt (h.trans hV) (restrictVectorField h d) (TopForm.restrict h η) :=
  TopForm.restrict_eval η (W := ⟨V, le_inf le_rfl hV⟩) (W' := ⟨V', le_inf h (h.trans hV)⟩) h
    (fun _ => d)

/-- Evaluation on a vector field, as a family of maps from forms to functions. -/
def evaluationFamily (hU : U ≤ dimensionLocus X 1) (d : vectorFields X U) : FormHom X U :=
  fun V => (evalAt (V.2.trans hU) (restrictVectorField V.2 d)).restrictScalars k

/-- Evaluation on a vector field is a differential operator from forms to functions. -/
def evaluationOn (hU : U ≤ dimensionLocus X 1) (d : vectorFields X U) : formHomsOn X U :=
  ⟨evaluationFamily hU d,
    fun V V' h η => restrict_evalAt h (V.2.trans hU) (restrictVectorField V.2 d) η,
    fun V η => by
      have e : formHomEval (evaluationFamily hU d) V η =
          (mulOn X V.1 (evalAt (V.2.trans hU) (restrictVectorField V.2 d) η)).1 :=
        funext fun W => LinearMap.ext fun a =>
          (((evalAt ((W.2.trans V.2).trans hU) (restrictVectorField (W.2.trans V.2) d)).map_smul a
            (TopForm.restrict W.2 η)).trans (mul_comm _ _)).trans
            (congrArg (· * a)
              (restrict_evalAt W.2 (V.2.trans hU) (restrictVectorField V.2 d) η).symm)
      rw [e]; exact SetLike.coe_mem _⟩

/-- The value on `v` of the Lie derivative along `v` is `v` of the value on `v`. -/
theorem eval_lieDerivative_same (θ : vectorFields X U)
    (W : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X 1}) (v : vectorFields X W.1)
    (hv : restrictToPart θ W = v) (η : TopForm X U) :
    (TopForm.lieDerivative θ η).eval 1 W (fun _ => v) =
      vectorFieldApply v (η.eval 1 W fun _ => v) := by
  subst hv
  refine (TopForm.eval_lieDerivative θ η 1 W (fun _ => restrictToPart θ W)).trans ?_
  have hb : η.eval 1 W (Function.update (fun _ => restrictToPart θ W) 0
      (vectorFieldBracket (restrictToPart θ W) (restrictToPart θ W))) = 0 :=
    (η.eval 1 W).map_coord_zero 0
      ((Function.update_self _ _ _).trans (TopFormTests.bracket_self (restrictToPart θ W)))
  exact (congrArg (_ - ·) ((Fin.sum_univ_one _).trans hb)).trans (sub_zero _)

/-- The value on `θ` of the Lie derivative along `θ` is `θ` of the value on `θ`. -/
theorem evalAt_lieDerivative {V : X.left.Opens} (hV : V ≤ dimensionLocus X 1)
    (θ : vectorFields X V) (η : TopForm X V) :
    evalAt hV θ (TopForm.lieDerivative θ η) = vectorFieldApply θ (evalAt hV θ η) :=
  (evalAt_apply hV θ _).trans ((eval_lieDerivative_same θ ⟨V, le_inf le_rfl hV⟩ θ
    (Subtype.ext (Subtype.ext (funext fun _ => rfl))) η).trans
      (congrArg (vectorFieldApply θ) (evalAt_apply hV θ η).symm))

theorem neg_postcomp_apply (P : differentialOperatorsOn X U) (Ψ : formHomsOn X U)
    (V : {V : X.left.Opens // V ≤ U}) (η : TopForm X V.1) :
    (-formHomPostcomp P Ψ).1 V η = -P.1 V (Ψ.1 V η) :=
  rfl

theorem evaluationOn_apply (hU : U ≤ dimensionLocus X 1) (d : vectorFields X U)
    (V : {V : X.left.Opens // V ≤ U}) (η : TopForm X V.1) :
    (evaluationOn hU d).1 V η = evalAt (V.2.trans hU) (restrictVectorField V.2 d) η :=
  rfl

end General

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens}

/-- The two actions commute. -/
theorem actions_commute
    (P Q : differentialOperatorsOn X U) (Ψ : formHomsOn X U) :
    formHomPostcomp P (formHomPrecomp X Q Ψ) = formHomPrecomp X Q (formHomPostcomp P Ψ) :=
  rfl

/-- On evaluation at `d` the second action of `d` is minus the first: the transpose of `d` is minus
the Lie derivative, and `(L_d η)(d) = d (η d)`. -/
theorem precomp_evaluationOn (hU : U ≤ dimensionLocus X 1) (d : vectorFields X U) :
    formHomPrecomp X d.1 (evaluationOn hU d) = -formHomPostcomp d.1 (evaluationOn hU d) := by
  refine formHomsOn_ext fun V η => ?_
  let θ := restrictVectorField V.2 d
  let L := evalAt (V.2.trans hU) θ
  have e : transposeApply X d.1 V.1 V.2 η = -TopForm.lieDerivative θ η := by
    unfold transposeApply
    rw [transpose_vectorField]
    rfl
  refine ((formHomPrecomp_apply X d.1 _ V η).trans
    ((evaluationOn_apply hU d V _).trans ((congrArg L e).trans (map_neg L _)))).trans ?_
  refine Eq.trans ?_ (neg_postcomp_apply d.1 (evaluationOn hU d) V η).symm
  refine congrArg Neg.neg (Eq.trans ?_ (congrArg (d.1.1 V) (evaluationOn_apply hU d V η)).symm)
  exact evalAt_lieDerivative (V.2.trans hU) θ η

/-- An operator which is zero in the associated sheaf is zero. -/
theorem eq_zero_of_unit_eq_zero (Ψ : formHomsOn X U)
    (h : ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
      (formHomObj X)).app (op U) Ψ = 0) : Ψ = 0 := by
  let t := toSheafify (Opens.grothendieckTopology X.left) (formHomObj X).presheaf
  have hx := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X.left) t
    (X := op U) (show (formHomObj X).presheaf.obj (op U) from Ψ) 0
    ((show t.app (op U) Ψ = 0 from h).trans (map_zero (t.app (op U)).hom).symm)
  refine formHomsOn_ext fun V η => TopCat.Presheaf.IsSheaf.section_ext X.left.sheaf.2 fun x hx' => ?_
  obtain ⟨W, i, hW, hxW⟩ := hx x (V.2 hx')
  refine ⟨V.1 ⊓ W, inf_le_left, ⟨hx', hxW⟩, ?_⟩
  have e : restrictFormHoms i.le Ψ = 0 :=
    (show restrictFormHoms i.le Ψ = restrictFormHoms i.le 0 from hW).trans (map_zero _)
  refine (Ψ.2.1 V ⟨V.1 ⊓ W, inf_le_left.trans V.2⟩ inf_le_left η).trans ?_
  refine Eq.trans ?_ (map_zero (restrictSections X (inf_le_left : V.1 ⊓ W ≤ V.1))).symm
  exact congrArg (fun Φ : formHomsOn X W =>
    Φ.1 ⟨V.1 ⊓ W, inf_le_right⟩ (TopForm.restrict inf_le_left η)) e

/-- A form with value one on `d` keeps evaluation at `d` alive in the associated sheaf. -/
theorem unit_evaluationOn_ne_zero (hU : U ≤ dimensionLocus X 1) (d : vectorFields X U)
    [Nontrivial Γ(X.left, U)] (η : TopForm X U) (hη : evalAt hU d η = 1) :
    ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
      (formHomObj X)).app (op U) (evaluationOn hU d) ≠ 0 := fun h => by
  have e : evaluationOn hU d = 0 := eq_zero_of_unit_eq_zero _ h
  refine one_ne_zero (α := Γ(X.left, U)) (hη.symm.trans ?_)
  have hd : restrictVectorField (le_refl U) d = d :=
    Subtype.ext (Subtype.ext (funext fun _ => rfl))
  refine (congrArg (fun θ => evalAt hU θ η) hd).symm.trans ?_
  exact (evaluationOn_apply hU d ⟨U, le_rfl⟩ η).symm.trans
    (congrArg (fun Φ : formHomsOn X U => Φ.1 ⟨U, le_rfl⟩ η) e)

/-- On the affine line the sheaf `D_X ⊗ ω⁻¹` is not zero. -/
theorem exists_section_ne_zero_line (k : Type u) [Field k] [CharZero k]
    [Smooth (specOver k (Polynomial k)).hom] :
    ∃ t : (dualityTarget (specOver k (Polynomial k))).val.obj (op ⊤), t ≠ 0 := by
  obtain ⟨d, hd⟩ := TopFormTests.exists_vectorField_line k
  have hU : (⊤ : (specOver k (Polynomial k)).left.Opens) ≤
      dimensionLocus (specOver k (Polynomial k)) 1 := by
    rw [DimensionTests.dimensionLocus_eq_top (X := specOver k (Polynomial k)) 1]
  have : Nontrivial Γ((specOver k (Polynomial k)).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).commRingCatIsoToRingEquiv.surjective.nontrivial
  exact ⟨_, unit_evaluationOn_ne_zero hU d (TopFormTests.differential (TopFormTests.coord k))
    ((evalAt_apply hU d _).trans
      (TopFormTests.differential_eval_one (le_inf le_rfl hU) d (TopFormTests.coord k) hd).1)⟩

open LanglandsStatement in
/-- On the affine line the part of `D_X ⊗ ω⁻¹` supported on everything is not zero, also as a module
through the second action. -/
theorem not_isZero_supported_line (k : Type u) [Field k] [CharZero k]
    [Smooth (specOver k (Polynomial k)).hom] {L : (specOver k (Polynomial k)).left.Opens}
    (hL : L = ⊤) :
    ¬ Limits.IsZero ((SheafOfModules.restrictScalars (secondFactor (specOver k (Polynomial k)))).obj
      (sectionsSupportedIn (dualityTarget (specOver k (Polynomial k))) L)) := by
  subst hL
  obtain ⟨t, ht⟩ := exists_section_ne_zero_line k
  intro h
  have e := congrArg (fun f : (SheafOfModules.restrictScalars (secondFactor (specOver k (Polynomial k)))).obj
      (sectionsSupportedIn (dualityTarget (specOver k (Polynomial k))) ⊤) ⟶
    (SheafOfModules.restrictScalars (secondFactor (specOver k (Polynomial k)))).obj
      (sectionsSupportedIn (dualityTarget (specOver k (Polynomial k))) ⊤) => f.val.app (op ⊤)
    (⟨t, fun x _ hxU => absurd trivial hxU⟩ :
      (sectionsSupportedIn (dualityTarget (specOver k (Polynomial k))) ⊤).val.obj (op ⊤)))
    ((Limits.IsZero.iff_id_eq_zero _).1 h)
  exact ht (congrArg Subtype.val e)

/-- Nothing but zero is supported in the empty open. -/
theorem isZero_supported_bot {L : X.left.Opens} (hL : L = ⊥) :
    Limits.IsZero ((SheafOfModules.restrictScalars (secondFactor X)).obj
      (LanglandsStatement.sectionsSupportedIn (dualityTarget X) L)) := by
  subst hL
  refine (Limits.IsZero.iff_id_eq_zero _).2 (SheafOfModules.hom_ext (PresheafOfModules.hom_ext
    fun W => ModuleCat.hom_ext (LinearMap.ext fun
      (s : (LanglandsStatement.sectionsSupportedIn (dualityTarget X) ⊥).val.obj W) => ?_)))
  refine Subtype.ext (TopCat.Presheaf.IsSheaf.section_ext (dualityTarget X).isSheaf fun x hx => ?_)
  obtain ⟨V, hV, hxV, hs⟩ := s.2 x hx fun h => h
  exact ⟨V, hV, hxV, hs.trans (map_zero ((dualityTarget X).val.map (homOfLE hV).op).hom).symm⟩

section Values

open Presheaf in
/-- The unit of the associated sheaf, on sections. -/
abbrev toTarget (Ψ : formHomsOn X U) : (dualityTarget X).val.obj (op U) :=
  ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
    (formHomObj X)).app (op U) Ψ

/-- In the associated sheaf `P ⊗ 1` acts by composition after. -/
theorem firstFactor_smul_toTarget (P : differentialOperatorsOn X U) (Ψ : formHomsOn X U) :
    (firstFactor X).hom.app (op U) P • toTarget Ψ = toTarget (formHomPostcomp P Ψ) := by
  refine ((((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
    (formHomObj X)).app (op U)).hom.map_smul ((firstFactorPresheaf X).app (op U) P) Ψ).symm.trans ?_
  exact congrArg _ (formHomsOn_ext fun V η =>
    congrArg (fun φ => P.1 V (Ψ.1 V ((MulOpposite.unop φ).1 V η))) (map_one (transpose X U)))

/-- In the associated sheaf `1 ⊗ Q` acts by composition before with the transpose. -/
theorem secondFactor_smul_toTarget (Q : differentialOperatorsOn X U) (Ψ : formHomsOn X U) :
    (secondFactor X).hom.app (op U) Q • toTarget Ψ = toTarget (formHomPrecomp X Q Ψ) := by
  refine ((((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
    (formHomObj X)).app (op U)).hom.map_smul ((secondFactorPresheaf X).app (op U) Q) Ψ).symm.trans ?_
  exact congrArg _ (formHomsOn_ext fun V η => rfl)

/-- The bimodule separates the operators from forms to functions. -/
theorem toTarget_injective : Function.Injective (toTarget (X := X) (U := U)) :=
  (injective_iff_map_eq_zero (((PresheafOfModules.sheafificationAdjunction
    (toBiOperatorSheaf X)).unit.app (formHomObj X)).app (op U)).hom).2
      fun Ψ h => eq_zero_of_unit_eq_zero Ψ h

/-- In the bimodule, on evaluation at `d` the two actions of `d` are opposite. -/
theorem secondFactor_smul_evaluationOn (hU : U ≤ dimensionLocus X 1) (d : vectorFields X U) :
    (secondFactor X).hom.app (op U) d.1 • toTarget (evaluationOn hU d) =
      -((firstFactor X).hom.app (op U) d.1 • toTarget (evaluationOn hU d)) := by
  rw [secondFactor_smul_toTarget, firstFactor_smul_toTarget, precomp_evaluationOn]
  exact (((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
    (formHomObj X)).app (op U)).hom.map_neg _

/-- If `d f = 1` then `d ∘ ε` takes `f · df` to one, where `ε` is evaluation at `d`. -/
theorem postcomp_evaluationOn_apply (hU : U ≤ dimensionLocus X 1) (d : vectorFields X U)
    (f : Γ(X.left, U)) (hd : vectorFieldApply d f = 1) :
    (formHomPostcomp d.1 (evaluationOn hU d)).1 ⟨U, le_rfl⟩
      (f • TopFormTests.differential f) = 1 := by
  refine (formHomPostcomp_apply _ _ _ _).trans ?_
  have h1 : evalAt hU (restrictVectorField le_rfl d) (f • TopFormTests.differential f) = f := by
    have hd' : restrictVectorField (le_refl U) d = d :=
      Subtype.ext (Subtype.ext (funext fun _ => rfl))
    refine (congrArg (fun θ => evalAt hU θ (f • TopFormTests.differential f)) hd').trans ?_
    refine ((evalAt hU d).map_smul f _).trans ?_
    rw [evalAt_apply, (TopFormTests.differential_eval_one (le_inf le_rfl hU) d f hd).1, smul_eq_mul,
      mul_one]
  exact (congrArg (d.1.1 ⟨U, le_rfl⟩) ((evaluationOn_apply hU d ⟨U, le_rfl⟩ _).trans h1)).trans hd

/-- In a chart the operators from forms to functions are free of rank one on the coordinate form:
their values on it are all differential operators, each once. -/
theorem bijective_eval_frame {n : ℕ} {W : X.left.Opens} (hW : IsAffineOpen W)
    (c : CoordinateSystem k Γ(X.left, W) (Fin n)) (hn : W ≤ dimensionLocus X n) :
    Function.Bijective fun Ψ : formHomsOn X W =>
      formHomsOn.eval Ψ ⟨W, le_rfl⟩ ((formCoordEquiv hW c hn le_rfl).symm 1) := by
  have hη : ∀ (V : {V : X.left.Opens // V ≤ W}) (η : TopForm X V.1),
      η = formCoord hW c hn V.2 η •
        TopForm.restrict V.2 ((formCoordEquiv hW c hn le_rfl).symm 1) := fun V η => by
    refine formCoord_injective hW c hn V.2 ?_
    rw [formCoord_smul, formCoord_restrict hW c hn le_rfl V.2,
      ← formCoordEquiv_apply hW c hn le_rfl, LinearEquiv.apply_symm_apply, map_one, mul_one]
  refine ⟨fun Ψ Φ h => formHomsOn_ext fun V η => ?_, fun P => ?_⟩
  · have e := congrArg (fun R : differentialOperatorsOn X W =>
      R.1 V (formCoord hW c hn V.2 η)) h
    exact (congrArg (Ψ.1 V) (hη V η)).trans (e.trans (congrArg (Φ.1 V) (hη V η)).symm)
  · let F : FormHom X W := fun V =>
      (P.1 V).comp (((formCoordEquiv hW c hn V.2).toLinearMap).restrictScalars k)
    have hF : F ∈ formHomsOn X W := by
      refine ⟨fun V V' h η => (P.2.1 V V' h _).trans
        (congrArg (P.1 V') (formCoordEquiv_restrict hW c hn V.2 h η).symm), fun V η => ?_⟩
      have e : formHomEval F V η =
          (restrictOperators X V.2 P * mulOn X V.1 (formCoord hW c hn V.2 η)).1 :=
        funext fun T => LinearMap.ext fun a => congrArg (P.1 ⟨T.1, T.2.trans V.2⟩) <| by
          change formCoord hW c hn (T.2.trans V.2) (a • TopForm.restrict T.2 η) =
            restrictSections X T.2 (formCoord hW c hn V.2 η) * a
          rw [formCoord_smul, formCoord_restrict hW c hn V.2 T.2, mul_comm]
      rw [e]; exact SetLike.coe_mem _
    refine ⟨⟨F, hF⟩, Subtype.ext (funext fun T => LinearMap.ext fun a => ?_)⟩
    refine congrArg (P.1 T) ?_
    change formCoord hW c hn T.2
      (a • TopForm.restrict T.2 ((formCoordEquiv hW c hn le_rfl).symm 1)) = a
    rw [formCoord_smul, formCoord_restrict hW c hn le_rfl T.2,
      ← formCoordEquiv_apply hW c hn le_rfl, LinearEquiv.apply_symm_apply, map_one, mul_one]

/-- If `d f = 1` some operator from forms to functions is taken by `d ∘` to one with value one on
some form, and in the bimodule the second action of `d` on it is minus the first. -/
theorem exists_actions (hU : U ≤ dimensionLocus X 1) (d : vectorFields X U) (f : Γ(X.left, U))
    (hd : vectorFieldApply d f = 1) :
    ∃ (Ψ : formHomsOn X U) (η : TopForm X U),
      (formHomPostcomp d.1 Ψ).1 ⟨U, le_rfl⟩ η = 1 ∧
        (secondFactor X).hom.app (op U) d.1 • toTarget Ψ =
          -((firstFactor X).hom.app (op U) d.1 • toTarget Ψ) :=
  ⟨evaluationOn hU d, f • TopFormTests.differential f, postcomp_evaluationOn_apply hU d f hd,
    secondFactor_smul_evaluationOn hU d⟩

/-- On the affine line the first action of `d/dx` on some operator from forms to functions takes
some form to one, and the second action is minus the first. -/
theorem exists_actions_line (k : Type u) [Field k] [CharZero k]
    [Smooth (specOver k (Polynomial k)).hom] :
    Nontrivial Γ((specOver k (Polynomial k)).left, ⊤) ∧
      ∃ (d : vectorFields (specOver k (Polynomial k)) ⊤)
        (Ψ : formHomsOn (specOver k (Polynomial k)) ⊤)
        (η : TopForm (specOver k (Polynomial k)) ⊤),
      (formHomPostcomp d.1 Ψ).1 ⟨⊤, le_rfl⟩ η = 1 ∧
        (secondFactor (specOver k (Polynomial k))).hom.app (op ⊤) d.1 • toTarget Ψ =
          -((firstFactor (specOver k (Polynomial k))).hom.app (op ⊤) d.1 • toTarget Ψ) :=
  ⟨(Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).commRingCatIsoToRingEquiv.surjective.nontrivial,
    (TopFormTests.exists_vectorField_line k).elim fun d hd => ⟨d, exists_actions
      (DimensionTests.dimensionLocus_eq_top (X := specOver k (Polynomial k)) 1).ge d
      (TopFormTests.coord k) hd⟩⟩

/-- Opposite actions of `P` on `Ψ` differ when `P ∘ Ψ` takes the value one and two is not zero. -/
theorem firstFactor_smul_ne (P : differentialOperatorsOn X U) (Ψ : formHomsOn X U)
    (η : TopForm X U) (hη : (formHomPostcomp P Ψ).1 ⟨U, le_rfl⟩ η = 1)
    (h2 : (secondFactor X).hom.app (op U) P • toTarget Ψ =
      -((firstFactor X).hom.app (op U) P • toTarget Ψ)) (hU : (1 : Γ(X.left, U)) + 1 ≠ 0) :
    (firstFactor X).hom.app (op U) P • toTarget Ψ ≠
      (secondFactor X).hom.app (op U) P • toTarget Ψ := fun h => by
  rw [h2, firstFactor_smul_toTarget] at h
  have h0 : toTarget (formHomPostcomp P Ψ + formHomPostcomp P Ψ) = 0 :=
    ((((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
      (formHomObj X)).app (op U)).hom.map_add _ _).trans (eq_neg_iff_add_eq_zero.1 h)
  refine hU (((congrArg₂ (· + ·) hη hη).symm).trans ?_)
  exact congrArg (fun Φ : formHomsOn X U => Φ.1 ⟨U, le_rfl⟩ η) (eq_zero_of_unit_eq_zero _ h0)

/-- On the affine line some operator from forms to functions has different images under the two
actions of one operator, the first being composition after. -/
theorem exists_firstFactor_ne_secondFactor :
    ∃ (k : Type) (_ : Field k) (_ : CharZero k) (X : Over (Spec (CommRingCat.of k)))
      (_ : Smooth X.hom) (U : X.left.Opens) (P : differentialOperatorsOn X U)
      (Ψ : formHomsOn X U),
      let t : formHomsOn X U → (dualityTarget X).val.obj (op U) :=
        fun Φ => ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
          (formHomObj X)).app (op U) Φ
      (firstFactor X).hom.app (op U) P • t Ψ = t (formHomPostcomp P Ψ) ∧
        (firstFactor X).hom.app (op U) P • t Ψ ≠ (secondFactor X).hom.app (op U) P • t Ψ := by
  have : Smooth (specOver ℚ (Polynomial ℚ)).hom := SmoothOfRelativeDimension.smooth (n := 1) _
  obtain ⟨hnt, d, Ψ, η, hη, h2⟩ := exists_actions_line ℚ
  refine ⟨ℚ, inferInstance, inferInstance, specOver ℚ (Polynomial ℚ), inferInstance, ⊤, d.1, Ψ,
    firstFactor_smul_toTarget d.1 Ψ, firstFactor_smul_ne d.1 Ψ η hη h2 fun h => ?_⟩
  exact two_ne_zero (α := ℚ) ((algebraMap ℚ Γ((specOver ℚ (Polynomial ℚ)).left, ⊤)).injective
    (by rw [map_ofNat, map_zero, ← one_add_one_eq_two]; exact h))

end Values

section Generator

open LanglandsStatement

/-- In a chart `D_X ⊗ ω⁻¹` has a section `g` such that `P ↦ (P ⊗ 1) g` identifies `D_X` with it on
every open inside. -/
theorem exists_generator_chart {n : ℕ} {W : X.left.Opens} (hW : IsAffineOpen W)
    (c : CoordinateSystem k Γ(X.left, W) (Fin n)) (hn : W ≤ dimensionLocus X n) :
    ∃ g : (dualityTarget X).val.obj (op W), ∀ (V : X.left.Opens) (hV : V ≤ W),
      Function.Bijective fun P : differentialOperatorsOn X V =>
        ((firstFactor X).hom.app (op V) P • restrictSection (dualityTarget X) hV g :
          (dualityTarget X).val.obj (op V)) :=
  ⟨dualityGenerator hW c hn, fun _ hV => bijective_smul_dualityGenerator hW c hn hV⟩

/-- In a chart some section of `D_X ⊗ ω⁻¹` generates it freely under the first action, the second
action of a function on it being the first and that of a coordinate derivation minus the first. -/
theorem exists_generator_relations {n : ℕ} {W : X.left.Opens} (hW : IsAffineOpen W)
    (c : CoordinateSystem k Γ(X.left, W) (Fin n)) (hn : W ≤ dimensionLocus X n) :
    ∃ g : (dualityTarget X).val.obj (op W),
      (Function.Bijective fun P : differentialOperatorsOn X W =>
        ((firstFactor X).hom.app (op W) P • g : (dualityTarget X).val.obj (op W))) ∧
      (∀ b : Γ(X.left, W),
        ((secondFactor X).hom.app (op W) ((differentialFrameOn X hW c).coeff b) • g :
            (dualityTarget X).val.obj (op W)) =
          (firstFactor X).hom.app (op W) ((differentialFrameOn X hW c).coeff b) • g) ∧
      ∀ i : Fin n,
        ((secondFactor X).hom.app (op W) ((differentialFrameOn X hW c).op i) • g :
            (dualityTarget X).val.obj (op W)) =
          (firstFactor X).hom.app (op W) (-(differentialFrameOn X hW c).op i) • g := by
  refine ⟨dualityGenerator hW c hn, ?_, fun b => ?_, fun i => ?_⟩
  · have h := bijective_smul_dualityGenerator hW c hn (le_refl W)
    have e : restrictSection (dualityTarget X) le_rfl (dualityGenerator hW c hn) =
        dualityGenerator hW c hn :=
      ConcreteCategory.congr_hom ((dualityTarget X).val.presheaf.map_id (op W)) _
    rw [e] at h
    exact h
  · rw [secondFactor_smul_dualityGenerator hW c hn, DifferentialFrame.transposeEquiv_coeff,
      MulOpposite.unop_op]
  · rw [secondFactor_smul_dualityGenerator hW c hn, DifferentialFrame.transposeEquiv_op,
      MulOpposite.unop_op]

/-- On the affine line `D ⊗ ω⁻¹` is free of rank one over the first action on a section, and its
sections come from fewer families than all the compatible linear maps from forms to functions. -/
theorem exists_generator_line :
    ∃ (k : Type) (_ : Field k) (_ : CharZero k) (X : Over (Spec (CommRingCat.of k)))
      (_ : Smooth X.hom),
      (∃ g : (dualityTarget X).val.obj (op ⊤), ∀ (V : X.left.Opens),
        Function.Bijective fun P : differentialOperatorsOn X V =>
          ((firstFactor X).hom.app (op V) P • restrictSection (dualityTarget X) le_top g :
            (dualityTarget X).val.obj (op V))) ∧
      ∃ F : FormHom X ⊤,
        (∀ (V V' : {V : X.left.Opens // V ≤ ⊤}) (h : V'.1 ≤ V.1) (η : TopForm X V.1),
          restrictSections X h (F V η) = F V' (TopForm.restrict h η)) ∧
        F ∉ formHomsOn X ⊤ := by
  have := smooth_affineLineOver ℚ
  have : SmoothOfRelativeDimension 1 (affineLineOver ℚ).hom := by
    change SmoothOfRelativeDimension 1 (Spec.map _)
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1), CommRingCat.hom_ofHom]
    refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 ?_)
    simpa using Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial ℚ (Fin 1)
  have : IsIntegral (affineLineOver ℚ).left :=
    inferInstanceAs (IsIntegral (Spec (CommRingCat.of (MvPolynomial (Fin 1) ℚ))))
  have hX : IsAffineOpen (⊤ : (affineLineOver ℚ).left.Opens) :=
    isAffineOpen_top (Spec (CommRingCat.of (MvPolynomial (Fin 1) ℚ)))
  have hn : ⊤ ≤ dimensionLocus (affineLineOver ℚ) 1 :=
    (DimensionTests.dimensionLocus_eq_top (X := affineLineOver ℚ) 1).ge
  obtain ⟨g, hg⟩ := exists_generator_chart hX (affineLineCoordinate ℚ) hn
  exact ⟨ℚ, inferInstance, inferInstance, affineLineOver ℚ, inferInstance,
    ⟨g, fun V => hg V le_top⟩, exists_formHom_not_mem hX (affineLineCoordinate ℚ) hn 0⟩

end Generator

end

end ClassicalLanglands.DualityTargetTests
