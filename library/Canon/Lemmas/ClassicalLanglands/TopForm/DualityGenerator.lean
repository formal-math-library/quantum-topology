import Canon.ClassicalLanglands.DModule.DualityTarget
import Canon.Lemmas.ClassicalLanglands.TopForm.FrameEquiv
import Canon.LanglandsStatement.ExtensionByZero

/-!
# A generator of `D_X ⊗ ω⁻¹` in a chart

In a chart with coordinates the value on the coordinate derivations is a differential operator
from top forms to functions. Every operator from forms to functions on an open inside the chart is
a unique operator after it, so `P ↦ (P ⊗ 1) · gen` identifies `D_X` with the sheaf `D_X ⊗ ω⁻¹`
there, and the second action of an operator is the first action of its transpose.

## Main results

* `ClassicalLanglands.bijective_smul_dualityGenerator`
* `ClassicalLanglands.secondFactor_smul_dualityGenerator`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry Opposite TensorProduct

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

/-- Operators from forms to functions as sections of `D_X ⊗ ω⁻¹`. -/
def dualityTargetSection (V : X.left.Opens) : formHomsOn X V →+ (dualityTarget X).val.obj (op V) :=
  (((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
    (formHomObj X)).app (op V)).hom.toAddMonoidHom

/-- Operators on an open act on operators from forms to functions there by `formHomAction`. -/
theorem formHomAction_eq_smul {V : X.left.Opens} {U : (Opens X.left)ᵒᵖ} (h : V = U.unop)
    (a : BiOperators X V) (Ψ : formHomsOn X V) :
    @Eq ((formHomObj X).obj U)
      (Eq.rec (motive := fun W _ => formHomsOn X W) (formHomAction X V a Ψ) h)
      (@HSMul.hSMul ((biOperatorPresheaf X).obj U) ((formHomObj X).obj U) _ _
        (Eq.rec (motive := fun W _ => BiOperators X W) a h)
        (Eq.rec (motive := fun W _ => formHomsOn X W) Ψ h)) := by
  subst h
  rfl

theorem dualityTargetSection_action {V : X.left.Opens} (a : BiOperators X V) (Ψ : formHomsOn X V) :
    dualityTargetSection X V (formHomAction X V a Ψ) =
      (toBiOperatorSheaf X).app (op V) a • dualityTargetSection X V Ψ :=
  (congrArg (dualityTargetSection X V)
    (formHomAction_eq_smul X (V := V) (U := op V) rfl a Ψ)).trans
      ((((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app
        (formHomObj X)).app (op V)).hom.map_smul a Ψ)

/-- Restriction in the presheaf of operators from forms to functions. -/
theorem map_formHomObj {V V' : X.left.Opens} {U U' : (Opens X.left)ᵒᵖ} (hV : V = U.unop)
    (hV' : V' = U'.unop) (h : V' ≤ V) (i : U ⟶ U') (Ψ : formHomsOn X V)
    (Φ : (formHomObj X).obj U) (hΦ : HEq Ψ Φ) (Φ' : (formHomObj X).obj U')
    (hΦ' : HEq (restrictFormHoms h Ψ) Φ') :
    @Eq ((formHomObj X).obj U') ((formHomObj X).map i Φ) Φ' := by
  subst hV hV'
  obtain rfl := eq_of_heq hΦ
  exact eq_of_heq hΦ'

theorem restrictSection_dualityTargetSection {V V' : X.left.Opens} (h : V' ≤ V) (Ψ : formHomsOn X V) :
    LanglandsStatement.restrictSection (dualityTarget X) h (dualityTargetSection X V Ψ) =
      dualityTargetSection X V' (restrictFormHoms h Ψ) :=
  (PresheafOfModules.naturality_apply (M₁ := formHomObj X)
    ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).unit.app (formHomObj X))
      (homOfLE h).op Ψ).symm.trans
      (congrArg (dualityTargetSection X V')
        (map_formHomObj X (V := V) (V' := V') (U := (op V : X.left.Opensᵒᵖ))
          (U' := (op V' : X.left.Opensᵒᵖ)) rfl rfl h (homOfLE h).op Ψ Ψ HEq.rfl _ HEq.rfl))

omit [CharZero k] [Smooth X.hom] in
/-- An operator vanishing on a smaller open kills the forms on the opens inside. -/
theorem formHom_eq_zero {V W : X.left.Opens} (h : W ≤ V) {Ψ : formHomsOn X V}
    (e : restrictFormHoms h Ψ = 0) (T : {T : X.left.Opens // T ≤ V}) (hT : T.1 ≤ W)
    (η : TopForm X T.1) : Ψ.1 T η = 0 :=
  congrArg (fun Φ : formHomsOn X W => Φ.1 ⟨T.1, hT⟩ η) e

/-- Operators from forms to functions inject into the sections of the associated sheaf. -/
theorem dualityTargetSection_injective (V : X.left.Opens) :
    Function.Injective (dualityTargetSection X V) := by
  refine (injective_iff_map_eq_zero _).2 fun Ψ h => ?_
  let t := toSheafify (Opens.grothendieckTopology X.left) (formHomObj X).presheaf
  have hx := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X.left) t
    (X := op V) (show (formHomObj X).presheaf.obj (op V) from Ψ) 0
    ((show t.app (op V) Ψ = 0 from h).trans (map_zero (t.app (op V)).hom).symm)
  refine formHomsOn_ext fun U η => TopCat.Presheaf.IsSheaf.section_ext X.left.sheaf.2
    fun x hx' => ?_
  obtain ⟨W, i, hW, hxW⟩ := hx x (U.2 hx')
  refine ⟨U.1 ⊓ W, inf_le_left, ⟨hx', hxW⟩, ?_⟩
  have e : restrictFormHoms i.le Ψ = 0 :=
    (map_formHomObj X (V := V) (V' := W) (U := op V) (U' := op W) rfl rfl i.le i.op Ψ Ψ HEq.rfl _
      HEq.rfl).symm.trans (hW.trans (map_zero _))
  refine (Ψ.2.1 U ⟨U.1 ⊓ W, inf_le_left.trans U.2⟩ inf_le_left η).trans ?_
  refine Eq.trans ?_ (map_zero (restrictSections X (inf_le_left : U.1 ⊓ W ≤ U.1))).symm
  exact formHom_eq_zero X i.le e ⟨U.1 ⊓ W, inf_le_left.trans U.2⟩ inf_le_right _

/-- Every section of `D_X ⊗ ω⁻¹` comes near each point from an operator from forms to
functions. -/
theorem exists_dualityTargetSection_eq {V : X.left.Opens} (t : (dualityTarget X).val.obj (op V))
    {x : X.left} (hx : x ∈ V) :
    ∃ (V' : X.left.Opens) (h : V' ≤ V), x ∈ V' ∧ ∃ Ψ, dualityTargetSection X V' Ψ =
      LanglandsStatement.restrictSection (dualityTarget X) h t := by
  obtain ⟨V', i, ⟨Ψ, hΨ⟩, hxV'⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X.left)
    (toSheafify (Opens.grothendieckTopology X.left) (formHomObj X).presheaf) (U := op V) t x hx
  exact ⟨V', i.le, hxV', Ψ, hΨ⟩

variable {X} {n : ℕ} {W : X.left.Opens} (hW : IsAffineOpen W)
  (c : CoordinateSystem k Γ(X.left, W) (Fin n)) (hn : W ≤ dimensionLocus X n)

/-- The value on the coordinate derivations as an operator from forms to functions. -/
def coordinateFormHom : formHomsOn X W :=
  ⟨fun V => (formCoordEquiv hW c hn V.2).toLinearMap.restrictScalars k,
    fun V V' h η => (formCoordEquiv_restrict hW c hn V.2 h η).symm,
    fun V η => by
      have e : formHomEval (fun V : {V : X.left.Opens // V ≤ W} =>
          (formCoordEquiv hW c hn V.2).toLinearMap.restrictScalars k) V η =
          (mulOn X V.1 (formCoordEquiv hW c hn V.2 η)).1 :=
        funext fun U => LinearMap.ext fun a =>
          (((formCoordEquiv hW c hn (U.2.trans V.2)).map_smul a (TopForm.restrict U.2 η)).trans
            (mul_comm _ _)).trans
            (congrArg (· * a) (formCoordEquiv_restrict hW c hn V.2 U.2 η))
      rw [e]; exact SetLike.coe_mem _⟩

theorem coordinateFormHom_apply (V : {V : X.left.Opens // V ≤ W}) (η : TopForm X V.1) :
    (coordinateFormHom hW c hn).1 V η = formCoordEquiv hW c hn V.2 η :=
  rfl

/-- Every operator from forms to functions inside the chart is a unique operator after the value
on the coordinate derivations. -/
theorem bijective_postcomp_coordinateFormHom {V : X.left.Opens} (hV : V ≤ W) :
    Function.Bijective fun P : differentialOperatorsOn X V =>
      formHomPostcomp P (restrictFormHoms hV (coordinateFormHom hW c hn)) := by
  refine ⟨fun P Q h => Subtype.ext (funext fun U => LinearMap.ext fun a => ?_), fun Ψ => ?_⟩
  · have h' := congrArg (fun Φ : formHomsOn X V =>
      Φ.1 U ((formCoordEquiv hW c hn (U.2.trans hV)).symm a)) h
    have e : formCoordEquiv hW c hn (U.2.trans hV)
        ((formCoordEquiv hW c hn (U.2.trans hV)).symm a) = a :=
      LinearEquiv.apply_symm_apply _ a
    exact (congrArg (P.1 U) e).symm.trans (h'.trans (congrArg (Q.1 U) e))
  · refine ⟨formHomsOn.eval Ψ ⟨V, le_rfl⟩ ((formCoordEquiv hW c hn hV).symm 1),
      formHomsOn_ext fun U η => congrArg (Ψ.1 U) ?_⟩
    refine (congrArg ((formCoordEquiv hW c hn (U.2.trans hV) η) • ·)
      ((formCoordEquiv_symm_restrict hW c hn hV U.2 1).trans
        (congrArg _ (map_one (restrictSections X U.2))))).trans ?_
    rw [← LinearEquiv.map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

/-- The second action of an operator on the value on the coordinate derivations is the first
action of its transpose. -/
theorem precomp_coordinateFormHom (P : differentialOperatorsOn X W) :
    formHomPrecomp X P (coordinateFormHom hW c hn) =
      formHomPostcomp ((differentialFrameOn X hW c).transposeEquiv P).unop
        (coordinateFormHom hW c hn) :=
  formHomsOn_ext fun V η => formCoord_transpose hW c hn P V η

/-- The generator of `D_X ⊗ ω⁻¹` over a chart. -/
def dualityGenerator : (dualityTarget X).val.obj (op W) :=
  dualityTargetSection X W (coordinateFormHom hW c hn)

/-- The generator acted on by the first action of an operator. -/
theorem firstFactor_smul_dualityGenerator {V : X.left.Opens} (hV : V ≤ W)
    (P : differentialOperatorsOn X V) :
    (firstFactor X).hom.app (op V) P •
        LanglandsStatement.restrictSection (dualityTarget X) hV (dualityGenerator hW c hn) =
      dualityTargetSection X V (formHomPostcomp P
        (restrictFormHoms hV (coordinateFormHom hW c hn))) := by
  rw [dualityGenerator, restrictSection_dualityTargetSection]
  refine (dualityTargetSection_action X (P ⊗ₜ[k] (1 : differentialOperatorsOn X V)) _).symm.trans ?_
  refine congrArg (dualityTargetSection X V) ?_
  exact congrArg (fun T : Module.End k (formHomsOn X V) =>
    T (restrictFormHoms hV (coordinateFormHom hW c hn)))
    ((congrArg (formHomPostcomp P * ·) (map_one (formHomPrecomp X))).trans (mul_one _))

/-- **`D_X ⊗ ω⁻¹` is free of rank one over `D_X` in a chart.** -/
theorem bijective_smul_dualityGenerator {V : X.left.Opens} (hV : V ≤ W) :
    Function.Bijective fun P : differentialOperatorsOn X V =>
      ((firstFactor X).hom.app (op V) P •
        LanglandsStatement.restrictSection (dualityTarget X) hV (dualityGenerator hW c hn) :
          (dualityTarget X).val.obj (op V)) := by
  have inj : ∀ {V : X.left.Opens} (hV : V ≤ W), Function.Injective fun P :
      differentialOperatorsOn X V => ((firstFactor X).hom.app (op V) P •
        LanglandsStatement.restrictSection (dualityTarget X) hV (dualityGenerator hW c hn) :
          (dualityTarget X).val.obj (op V)) := fun hV P Q h =>
    (bijective_postcomp_coordinateFormHom hW c hn hV).1 (dualityTargetSection_injective X _
      ((firstFactor_smul_dualityGenerator hW c hn hV P).symm.trans
        (h.trans (firstFactor_smul_dualityGenerator hW c hn hV Q))))
  refine ⟨inj hV, fun t => ?_⟩
  choose U hU hxU Ψ hΨ using fun x : V => exists_dualityTargetSection_eq X t x.2
  choose P hP using fun x : V => (bijective_postcomp_coordinateFormHom hW c hn
    ((hU x).trans hV)).2 (Ψ x)
  have key : ∀ {U U' : X.left.Opens} (h : U' ≤ U) (hUV : U ≤ W) (Q : differentialOperatorsOn X U),
      LanglandsStatement.restrictSection (dualityTarget X) h
          ((firstFactor X).hom.app (op U) Q •
            LanglandsStatement.restrictSection (dualityTarget X) hUV (dualityGenerator hW c hn)) =
        ((firstFactor X).hom.app (op U') (restrictOperators X h Q) •
          LanglandsStatement.restrictSection (dualityTarget X) (h.trans hUV)
            (dualityGenerator hW c hn) : (dualityTarget X).val.obj (op U')) := fun h hUV Q => by
    rw [firstFactor_smul_dualityGenerator, firstFactor_smul_dualityGenerator,
      restrictSection_dualityTargetSection, restrictFormHoms_postcomp]
    rfl
  have hP' : ∀ x, ((firstFactor X).hom.app (op (U x)) (P x) •
      LanglandsStatement.restrictSection (dualityTarget X) ((hU x).trans hV)
        (dualityGenerator hW c hn) : (dualityTarget X).val.obj (op (U x))) =
      LanglandsStatement.restrictSection (dualityTarget X) (hU x) t := fun x =>
    (firstFactor_smul_dualityGenerator hW c hn _ (P x)).trans
      ((congrArg (dualityTargetSection X (U x)) (hP x)).trans (hΨ x))
  let D : TopCat.Sheaf RingCat X.left := differentialOperatorSheaf X
  obtain ⟨Q, hQ, -⟩ := D.existsUnique_gluing' U V (fun x => homOfLE (hU x))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxU _⟩) P fun x y => inj
      ((inf_le_left.trans (hU x)).trans hV) <| by
    refine (key (inf_le_left : U x ⊓ U y ≤ U x) ((hU x).trans hV) (P x)).symm.trans ?_
    refine Eq.trans ?_ (key (inf_le_right : U x ⊓ U y ≤ U y) ((hU y).trans hV) (P y))
    rw [hP' x, hP' y, LanglandsStatement.restrictSection_restrictSection,
      LanglandsStatement.restrictSection_restrictSection]
  refine ⟨Q, TopCat.Presheaf.IsSheaf.section_ext (dualityTarget X).isSheaf fun x hx =>
    ⟨U ⟨x, hx⟩, hU _, hxU _, ?_⟩⟩
  refine ((key (hU ⟨x, hx⟩) hV Q).trans ?_).trans (hP' ⟨x, hx⟩)
  exact congrArg (fun R : differentialOperatorsOn X (U ⟨x, hx⟩) =>
    ((firstFactor X).hom.app (op (U ⟨x, hx⟩)) R •
      LanglandsStatement.restrictSection (dualityTarget X) ((hU _).trans hV)
        (dualityGenerator hW c hn) : (dualityTarget X).val.obj (op (U ⟨x, hx⟩)))) (hQ ⟨x, hx⟩)

/-- The second action of an operator on the generator is the first action of its transpose. -/
theorem secondFactor_smul_dualityGenerator (P : differentialOperatorsOn X W) :
    ((secondFactor X).hom.app (op W) P • dualityGenerator hW c hn :
        (dualityTarget X).val.obj (op W)) =
      (firstFactor X).hom.app (op W) ((differentialFrameOn X hW c).transposeEquiv P).unop •
        dualityGenerator hW c hn := by
  refine ((dualityTargetSection_action X ((1 : differentialOperatorsOn X W) ⊗ₜ[k] P) _).symm).trans ?_
  refine Eq.trans ?_ (dualityTargetSection_action X
    (((differentialFrameOn X hW c).transposeEquiv P).unop ⊗ₜ[k]
      (1 : differentialOperatorsOn X W)) _)
  refine congrArg (dualityTargetSection X W) ?_
  refine Eq.trans ?_ ((precomp_coordinateFormHom hW c hn P).trans ?_)
  · exact congrArg (fun T : Module.End k (formHomsOn X W) => T (coordinateFormHom hW c hn))
      ((congrArg (· * formHomPrecomp X P) (map_one formHomPostcomp)).trans (one_mul _))
  · exact congrArg (fun T : Module.End k (formHomsOn X W) => T (coordinateFormHom hW c hn))
      ((congrArg (formHomPostcomp _ * ·) (map_one (formHomPrecomp X))).trans (mul_one _)).symm

end ClassicalLanglands
