import Canon.Lemmas.AlgebraicGeometry.SmoothDimension
import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Assembly
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.ProjectiveAllDegrees
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.Representable
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Generation
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.GroupClasses
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.GroupObj
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.PointMap
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.CurveCohomology
import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.ClassicalLanglands.Mukai.IdealModule
import Canon.Lemmas.ClassicalLanglands.Mukai.PointBundle
import Canon.Lemmas.ClassicalLanglands.Picard.EllipticWitness.Curve
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# An abelian variety of positive dimension with its dual

The Jacobian of `ω² = t³ - t` is not a point: otherwise the ideal of `(1, 0)` would be free on the
affine cubic, and it is not principal there. So the dual of this Jacobian has a non-trivial
rational point.

## Main results

* `AlgebraicGeometry.exists_isDualAbelianVariety_positive`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open ClassicalLanglands ClassicalLanglands.Picard ClassicalLanglands.CurveBridge AlgebraicSet CurveField

noncomputable section

namespace AlgebraicGeometry.EllipticWitness

open Scheme.Modules (idealModule idealModuleι)

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- Where the closed subscheme is absent, its ideal is free. -/
theorem nonempty_pullback_idealModule_iso_unit {Z Y U : Scheme.{u}} {i : Z ⟶ Y} (g : U ⟶ Y)
    [IsOpenImmersion g] (h : i ⁻¹ᵁ g.opensRange = ⊥) :
    Nonempty ((Scheme.Modules.pullback g).obj (idealModule i) ≅
      SheafOfModules.unit U.ringCatSheaf) := by
  have : IsIso ((Scheme.Modules.restrictFunctor g).map (idealModuleι i)) := by
    refine Scheme.Modules.isIso_of_bijective_app _ fun W => ?_
    change Function.Bijective ((idealModuleι i).app (g ''ᵁ W))
    refine ⟨Scheme.Modules.idealModuleι_app_injective i _, fun a =>
      (Scheme.Modules.mem_range_idealModuleι_app i a).2 ?_⟩
    have hW : i ⁻¹ᵁ (g ''ᵁ W) = ⊥ :=
      le_bot_iff.1 ((i.preimage_mono (g.image_le_opensRange W)).trans h.le)
    have : Subsingleton Γ(Z, i ⁻¹ᵁ (g ''ᵁ W)) := by rw [hW]; infer_instance
    exact Subsingleton.elim _ _
  exact ⟨((Scheme.Modules.restrictFunctorIsoPullback g).app _).symm ≪≫
    asIso ((Scheme.Modules.restrictFunctor g).map (idealModuleι i)) ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback g).app _ ≪≫ Scheme.Modules.pullbackUnitIso g⟩

/-- The ideal of `(1, 0)` is not free on the affine cubic. -/
theorem isEmpty_pullback_idealModule_iso_unit {Y : Scheme.{u}} (g : affine k ⟶ Y)
    [IsOpenImmersion g] {i : Spec (CommRingCat.of k) ⟶ Y}
    (hi : i = Spec.map (CommRingCat.ofHom (evalOne k).toRingHom) ≫ g) :
    IsEmpty ((Scheme.Modules.pullback g).obj (idealModule i) ≅
      SheafOfModules.unit (affine k).ringCatSheaf) := by
  refine ⟨fun φ₀ => ?_⟩
  let M := (idealModule i).restrict g
  let φ : M ≅ SheafOfModules.unit (affine k).ringCatSheaf :=
    (Scheme.Modules.restrictFunctorIsoPullback g).app _ ≪≫ φ₀
  let v : Γ(M, ⊤) := φ.inv.app ⊤ (show Γ(SheafOfModules.unit (affine k).ringCatSheaf, ⊤) from
    (1 : Γ(affine k, ⊤)))
  let V := g ''ᵁ (⊤ : (affine k).Opens)
  let a₀ : Γ(Y, V) := (idealModuleι i).app V v
  let e := Spec.map (CommRingCat.ofHom (evalOne k).toRingHom)
  let δ := (Scheme.ΓSpecIso (CommRingCat.of (coordRing k))).commRingCatIsoToRingEquiv
  have hV : (⊤ : (Spec (CommRingCat.of k)).Opens) ≤ i ⁻¹ᵁ V := fun q _ => by
    subst hi
    exact ⟨e q, trivial, rfl⟩
  have hkill : ∀ y : Γ(Y, V), i.app V y = 0 ↔ evalOne k (δ ((g.appIso ⊤).hom y)) = 0 := by
    intro y
    have h₁ : i.appLE V ⊤ hV = g.appLE V ⊤ (g.preimage_image_eq ⊤).ge ≫ e.appTop := by
      subst hi
      exact (Scheme.Hom.appLE_comp_appLE e g V ⊤ ⊤ (g.preimage_image_eq ⊤).ge le_rfl).symm.trans
        (congrArg (g.appLE V ⊤ _ ≫ ·) (Scheme.Hom.appLE_eq_app _))
    have h₂ : i.app V y = 0 ↔ i.appLE V ⊤ hV y = 0 := by
      have htop : i ⁻¹ᵁ V = ⊤ := top_le_iff.1 hV
      have hinj : Function.Injective
          ((Spec (CommRingCat.of k)).presheaf.map (homOfLE hV).op) :=
        (ConcreteCategory.bijective_of_isIso
          ((Spec (CommRingCat.of k)).presheaf.map (eqToHom htop.symm).op)).1
      exact (map_eq_zero_iff _ hinj).symm
    have h₃ : (Scheme.ΓSpecIso (CommRingCat.of k)).hom (e.appTop ((g.appIso ⊤).hom y)) =
        evalOne k (δ ((g.appIso ⊤).hom y)) :=
      congr($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (evalOne k).toRingHom))
        ((g.appIso ⊤).hom y))
    rw [h₂, h₁, ConcreteCategory.comp_apply, ← h₃, Scheme.Hom.appIso_hom',
      map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of k)).hom).1]
  refine ker_evalOne_ne_span_singleton (δ ((g.appIso ⊤).hom a₀)) (le_antisymm (fun z hz => ?_) ?_)
  · let y : Γ(Y, V) := (g.appIso ⊤).inv (δ.symm z)
    obtain ⟨m, hm⟩ := (Scheme.Modules.mem_range_idealModuleι_app i y).2 ((hkill y).2 (by
      rw [show δ ((g.appIso ⊤).hom y) = z by
        simp only [y, ← ConcreteCategory.comp_apply, Iso.inv_hom_id]
        exact δ.apply_symm_apply z]
      exact RingHom.mem_ker.1 hz))
    let r : Γ(affine k, ⊤) := φ.hom.app ⊤ (show Γ(M, ⊤) from m)
    have hrv : (show Γ(M, ⊤) from m) = r • v := by
      refine Eq.trans ?_ (φ.inv.app_smul _ _)
      refine Eq.trans ?_ (congrArg (φ.inv.app ⊤) (_root_.mul_one r).symm)
      exact congr($(congrArg (fun q => Scheme.Modules.Hom.app q ⊤) φ.hom_inv_id.symm)
        (show Γ(M, ⊤) from m))
    have hy : y = (g.appIso ⊤).inv r * a₀ := by
      rw [← hm]
      exact (congrArg ((idealModuleι i).app V) hrv).trans
        ((idealModuleι i).app_smul ((g.appIso ⊤).inv r) v)
    refine Ideal.mem_span_singleton'.2 ⟨δ r, ?_⟩
    have := congrArg (fun w => δ ((g.appIso ⊤).hom w)) hy
    simp only [y, map_mul, ← ConcreteCategory.comp_apply, Iso.inv_hom_id] at this
    exact this.symm.trans (δ.apply_symm_apply z)
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact (hkill a₀).1 ((Scheme.Modules.mem_range_idealModuleι_app i a₀).1 ⟨v, rfl⟩)

variable (k) in
/-- The cubic over the field. -/
abbrev cubicCurve : Over (Spec (CommRingCat.of k)) := Over.mk (structureMap k)

end EllipticWitness

open EllipticWitness
open Scheme.Modules (idealModule)

/-- There is an abelian variety of positive dimension with a dual that has a non-trivial rational
point. -/
theorem exists_isDualAbelianVariety_positive (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ (A : Over (Spec (CommRingCat.of k))) (_ : GrpObj A) (_ : IsAbelianVariety A)
      (D : Over (Spec (CommRingCat.of k))) (_ : GrpObj D) (Q : RigidifiedLineBundle η[A] D),
      IsDualAbelianVariety A D Q ∧ Q.IsTensorLaw ∧ IsAbelianVariety D ∧
        0 < topologicalKrullDim A.left ∧
        ∃ b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ D, b ≠ 1 := by
  let X := cubicCurve k
  let O := 𝟙_ (Over (Spec (CommRingCat.of k)))
  have hcurve : IsSmoothProjectiveCurve X.hom := isSmoothProjectiveCurve k
  let x : O ⟶ X := Over.homMk (infinity k) (infinity_structureMap k)
  let p : O ⟶ X := Over.homMk (pointOne k) (pointOne_structureMap k)
  obtain ⟨C⟩ : Nonempty (TwoChartCover X.hom) := by
    have := CurveBridge.isIntegral X.hom
    let _ := functionFieldAlgebra X.hom
    have := isCurveField X.hom
    obtain ⟨u, hu⟩ := exists_transcendental (k := k) (K := X.left.functionField)
    exact ⟨(exists_twoChartCover X.hom hu).choose⟩
  obtain ⟨J, r, j, hj, -, hju, hsm⟩ := C.exists_picardScheme x (d := 0)
  let U : RigidifiedLineBundle x J :=
    Quotient.out (s := RigidifiedLineBundle.setoid x J) (r.homEquiv (𝟙 J)).1
  have hU : (r.homEquiv (𝟙 J)).1 = Quotient.mk'' U := (Quotient.out_eq _).symm
  let grp : GrpObj J := jacobianGrpObj C x r
  obtain ⟨f, hf₀⟩ := C.exists_pointMap x r
  have hf := C.nonempty_tensor_idealModule_iso x r hf₀ hU
  have : Smooth J.hom := SmoothOfRelativeDimension.smooth
    (n := (TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1) _
  obtain ⟨_, hconn⟩ : IsProper J.hom ∧ ConnectedSpace J.left :=
    C.isProper_and_connectedSpace x f r
      (fun a b c c' hc hc' ↦ C.classAt_mul_eq_homEquiv x r a b c c' hc hc') hf₀
  have hA : IsAbelianVariety J :=
    have := GeometricallyReduced.of_smooth J.hom
    have : IsAlgebraicVariety J.hom := {}
    have : IsGroupVariety J := {}
    { connectedSpace := hconn }
  have := isCommMonObj_jacobianGrpObj C x r
  obtain ⟨D, grpD, Q, hQ, hQT, hD, φ, -, -⟩ :=
    Autoduality.exists_isDualAbelianVariety_jacobian C f r hU hj hju
      (nonempty_pullback_mul_iso C x r hU) hf
  have hne : ¬ Subsingleton (O ⟶ J) := fun _ => by
    obtain ⟨ep⟩ := hf p
    obtain ⟨ex⟩ := hf x
    rw [Subsingleton.elim (p ≫ f) (x ≫ f)] at ep
    let N := (Scheme.Modules.pullback (X ◁ (x ≫ f)).left).obj U.bundle.1
    have hN : N.IsInvertible := U.bundle.2.pullback _
    let g : affine k ⟶ (X ⊗ O).left := first k ≫ (ρ_ X).inv.left
    have hρ : ∀ y : O ⟶ X, (lift y (𝟙 O)).left = y.left ≫ (ρ_ X).inv.left := fun y => by
      rw [← Over.comp_left]
      congr 1
      rw [← cancel_mono (ρ_ X).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        rightUnitor_hom, lift_fst]
    have hsnd : ∀ y : O ⟶ X, (lift y (𝟙 O)).left ≫ (X ⊗ O).hom = 𝟙 _ := fun y => Over.w _
    have : IsIso (ρ_ X).hom.left := inferInstanceAs (IsIso ((Over.forget _).map (ρ_ X).hom))
    have : IsIso (ρ_ X).inv.left := inferInstanceAs (IsIso ((Over.forget _).map (ρ_ X).inv))
    have : IsSmoothProjectiveCurve (X ⊗ O).hom := by
      rw [show (X ⊗ O).hom = (ρ_ X).hom.left ≫ X.hom from (Over.w _).symm]
      refine { toSmoothOfRelativeDimension := ?_, toIsProper := inferInstance,
               connectedSpace := connectedSpace_iff_univ.2 ?_ }
      · simpa using inferInstanceAs
          (SmoothOfRelativeDimension (0 + 1) ((ρ_ X).hom.left ≫ X.hom))
      · have := hcurve.connectedSpace
        rw [← Set.range_eq_univ.2 (ρ_ X).inv.left.surjective]
        exact isConnected_range (ρ_ X).inv.left.continuous
    have hinv : ∀ y : O ⟶ X, (idealModule (lift y (𝟙 O)).left).IsInvertible := fun y =>
      DetCohomology.isInvertible_idealModule_point (hsnd y)
    obtain ⟨ux⟩ : Nonempty ((Scheme.Modules.pullback g).obj (idealModule (lift x (𝟙 O)).left) ≅
        SheafOfModules.unit (affine k).ringCatSheaf) := by
      refine nonempty_pullback_idealModule_iso_unit g (le_bot_iff.1 fun q hq => ?_)
      obtain ⟨z, hz⟩ := hq
      refine infinity_notMem_opensRange k q ⟨z, ?_⟩
      have hz' : (ρ_ X).inv.left (first k z) = (ρ_ X).inv.left (infinity k q) := by
        rw [hρ] at hz
        exact hz
      exact (ρ_ X).inv.left.homeomorph.injective hz'
    let π := Scheme.LineClass.pullback g
    have hx : π (Scheme.LineClass.mk _ (hinv x)) = 1 :=
      (Scheme.LineClass.pullback_mk g (hinv x)).trans (Scheme.LineClass.mk_eq_one_iff.2 ⟨ux⟩)
    have heq : ∀ y : O ⟶ X, Nonempty (Scheme.Modules.tensorObj N
        (idealModule (lift y (𝟙 O)).left) ≅ idealModule (lift x (𝟙 O)).left) →
        π (Scheme.LineClass.mk N hN) * π (Scheme.LineClass.mk _ (hinv y)) = 1 := fun y hy => by
      rw [← map_mul, Scheme.LineClass.mk_mul_mk,
        (Scheme.LineClass.mk_eq_mk_iff (hM := hinv x)).2 hy, hx]
    have hN1 : π (Scheme.LineClass.mk N hN) = 1 := by
      have := heq x ⟨ex⟩
      rwa [hx, _root_.mul_one] at this
    have hp := heq p ⟨ep⟩
    rw [hN1, _root_.one_mul] at hp
    obtain ⟨φp⟩ := Scheme.LineClass.mk_eq_one_iff.1
      ((Scheme.LineClass.pullback_mk g (hinv p)).symm.trans hp)
    refine (isEmpty_pullback_idealModule_iso_unit g (i := (lift p (𝟙 O)).left) ?_).false φp
    rw [hρ]
    exact Category.assoc _ _ _
  refine ⟨J, grp, hA, D, grpD, Q, hQ, hQT, hD, ?_, ?_⟩
  · refine lt_of_not_ge fun hle => hne ⟨fun a b => ?_⟩
    have := IsAbelianVariety.isIntegral J
    have hsub : Subsingleton J.left := by
      refine ⟨fun y z => ?_⟩
      have key : ∀ y : J.left, y = genericPoint J.left := fun y => by
        by_contra hy
        let c : TopologicalSpace.IrreducibleCloseds J.left :=
          ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
        let d : TopologicalSpace.IrreducibleCloseds J.left :=
          ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
        have hcd : c < d := by
          refine lt_of_le_of_ne (show closure {y} ⊆ Set.univ from Set.subset_univ _) fun h => hy ?_
          exact IsGenericPoint.eq (congrArg SetLike.coe h : closure {y} = Set.univ)
            (genericPoint_spec _)
        let l : LTSeries (TopologicalSpace.IrreducibleCloseds J.left) :=
          ⟨1, ![c, d], fun i => by fin_cases i; exact hcd⟩
        exact not_lt_of_ge hle (lt_of_lt_of_le (by simp [l]) (Order.LTSeries.length_le_krullDim l))
      rw [key y, key z]
    refine Over.OverMorphism.ext (ext_of_apply_closedPoint_eq J.hom (Over.w a) (Over.w b) ?_)
    exact hsub.elim _ _
  · by_contra h
    push Not at h
    exact hne ⟨fun a b => by
      have := (h (a ≫ φ.inv)).trans (h (b ≫ φ.inv)).symm
      simpa using congrArg (· ≫ φ.hom) this⟩

end AlgebraicGeometry
