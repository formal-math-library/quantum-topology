import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-!
# Maps of smooth projective curves and maps of their function fields

Let `X` and `Y` be smooth projective connected curves over an algebraically closed field.  A
homomorphism over the field from the rational functions on `X` to those on `Y` is the pull-back
along exactly one morphism `Y ⟶ X`.  A rational function on `X` is regular at the image of a closed
point of `Y` exactly when its pull-back is regular at the point.

## Main results

* `ClassicalLanglands.CurveBridge.existsUnique_hom_of_functionField`: the morphism with a given
  pull-back.
* `ClassicalLanglands.CurveBridge.exists_isClosed_apply`: the local ring at the image of a point.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing AlgebraicSet

noncomputable section

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k]

/-- The generic point of an integral scheme over `k`, over `k`. -/
theorem fromSpecStalk_genericPoint_comp {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (.of k)) :
    letI := functionFieldAlgebra f
    X.fromSpecStalk (genericPoint X) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k X.functionField)) := by
  have hfac : f = X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) := by
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  conv_lhs => rw [hfac, Scheme.fromSpecStalk_toSpecΓ_assoc, ← Spec.map_comp]
  rfl

/-- The spectrum of the function field of an integral scheme is dense in it. -/
theorem isDominant_fromSpecStalk_genericPoint (X : Scheme.{u}) [AlgebraicGeometry.IsIntegral X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  refine ⟨dense_iff_closure_eq.2 (Set.eq_univ_of_univ_subset ?_)⟩
  rw [← genericPoint_closure]
  exact closure_mono (Set.singleton_subset_iff.2
    (Scheme.range_fromSpecStalk ▸ specializes_rfl))

variable {X Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))

/-- The map that a morphism gives on local rings is compatible with its pull-back of rational
functions. -/
theorem stalkMap_comp_stalkSpecializes {φ : Y ⟶ X} {ψ : X.functionField ⟶ Y.functionField}
    (h : Y.fromSpecStalk (genericPoint Y) ≫ φ = Spec.map ψ ≫ X.fromSpecStalk (genericPoint X))
    (y : Y) : φ.stalkMap y ≫ Y.presheaf.stalkSpecializes (genericPoint_specializes y) =
      X.presheaf.stalkSpecializes (genericPoint_specializes (φ y)) ≫ ψ := by
  apply Spec.map_injective
  rw [← cancel_mono (X.fromSpecStalk (φ y)), Spec.map_comp, Spec.map_comp, Category.assoc,
    Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  exact h

variable [IsAlgClosed k] [IsSmoothProjectiveCurve f] [IsSmoothProjectiveCurve g]

/-- **The local ring at the image of a point**: a morphism of smooth projective curves that pulls
back rational functions by `ψ` carries closed points to closed points, and a rational function is
regular at the image of a closed point exactly when its pull-back is regular at the point. -/
theorem exists_isClosed_apply {φ : Y ⟶ X} (hφ : φ ≫ f = g) {ψ : X.functionField ⟶ Y.functionField}
    (h : Y.fromSpecStalk (genericPoint Y) ≫ φ = Spec.map ψ ≫ X.fromSpecStalk (genericPoint X))
    (y : closedPoints Y) :
    letI := functionFieldAlgebra f; letI := functionFieldAlgebra g
    ∃ hy : IsClosed {φ y.1}, ∀ z : X.functionField,
      z ∈ (toPlace f ⟨φ y.1, hy⟩).ring ↔ ψ z ∈ (toPlace g y).ring := by
  let _ := functionFieldAlgebra f
  let _ := functionFieldAlgebra g
  have : IsProper (φ ≫ f) := hφ ▸ inferInstance
  have : IsProper φ := .of_comp φ f
  have hcl : IsClosed {φ y.1} := by
    simpa using φ.isClosedMap _ y.2
  refine ⟨hcl, fun z => ?_⟩
  have hs (a : X.presheaf.stalk (φ y.1)) : algebraMap (Y.presheaf.stalk y.1) Y.functionField
      (φ.stalkMap y.1 a) = ψ (algebraMap (X.presheaf.stalk (φ y.1)) X.functionField a) :=
    congr($(stalkMap_comp_stalkSpecializes h y.1) a)
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, hs a⟩
  · rintro ⟨b, hb⟩
    rcases (toPlace f ⟨φ y.1, hcl⟩).ring.mem_or_inv_mem z with hz | ⟨a, ha⟩
    · exact hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact zero_mem _
    have hu : IsUnit (φ.stalkMap y.1 a) := by
      refine IsUnit.of_mul_eq_one b (IsFractionRing.injective (Y.presheaf.stalk y.1)
        Y.functionField ?_)
      rw [map_mul, map_one, hs, ha, hb, ← map_mul, inv_mul_cancel₀ hz0, map_one]
    obtain ⟨u, rfl⟩ := IsLocalHom.map_nonunit (f := (φ.stalkMap y.1).hom) a hu
    refine ⟨(↑u⁻¹ : X.presheaf.stalk (φ y.1)), ?_⟩
    rw [map_units_inv, ha, inv_inv]

omit [AlgebraicGeometry.IsIntegral X] in
/-- The value of a partial map at the generic point, from its value at a point. -/
theorem stalkSpecializes_fromSpecStalkOfMem (P : Y.PartialMap X) {y : Y} (hy : y ∈ P.domain) :
    Spec.map (Y.presheaf.stalkSpecializes (genericPoint_specializes y)) ≫ P.fromSpecStalkOfMem hy =
      P.fromFunctionField := by
  rw [Scheme.PartialMap.fromSpecStalkOfMem, ← Category.assoc]
  refine congrArg (· ≫ P.hom) ?_
  rw [← cancel_mono P.domain.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  exact (Scheme.Opens.fromSpecStalkOfMem_ι _ _ _).symm

omit [AlgebraicGeometry.IsIntegral X] [IsSmoothProjectiveCurve f] in
/-- **The valuative criterion at a point of a curve**: a map of the generic point of `Y` to a proper
scheme over `k` extends to the local ring of a closed point. -/
theorem exists_lift_stalk [IsProper f] {m : Spec Y.functionField ⟶ X}
    (hm : m ≫ f = Y.fromSpecStalk (genericPoint Y) ≫ g) {y : Y} (hy : IsClosed {y}) :
    ∃ l : Spec (Y.presheaf.stalk y) ⟶ X, l ≫ f = Y.fromSpecStalk y ≫ g ∧
      Spec.map (Y.presheaf.stalkSpecializes (genericPoint_specializes y)) ≫ l = m := by
  have := isDiscreteValuationRing_stalk g hy
  have hdom : IsDomain (Y.presheaf.stalk y) :=
    Function.Injective.isDomain _ (IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField)
  let S : ValuativeCommSq f :=
    { R := Y.presheaf.stalk y
      domain := hdom
      K := Y.functionField
      i₁ := m
      i₂ := Y.fromSpecStalk y ≫ g
      commSq := ⟨by
        rw [hm, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes y),
          Category.assoc]
        rfl⟩ }
  have hex : ValuativeCriterion.Existence f :=
    (IsProper.eq_valuativeCriterion ▸ (inferInstance : IsProper f)).1.1.1.existence
  obtain ⟨⟨l, hl, hl'⟩⟩ := (hex S).exists_lift
  exact ⟨l, hl', hl⟩

omit [AlgebraicGeometry.IsIntegral X] [IsSmoothProjectiveCurve f] in
/-- **A map of the generic point of a curve to a proper scheme extends to the curve.** -/
theorem exists_hom_of_fromSpecStalk [IsProper f] {m : Spec Y.functionField ⟶ X}
    (hm : m ≫ f = Y.fromSpecStalk (genericPoint Y) ≫ g) :
    ∃ φ : Y ⟶ X, Y.fromSpecStalk (genericPoint Y) ≫ φ = m := by
  have : X.IsSeparated := ⟨Limits.terminal.comp_from f ▸ inferInstance⟩
  let r : Y ⤏ X := .ofFunctionField g f m hm
  have hr : r.toPartialMap.domain = ⊤ := by
    refine top_unique fun y _ => ?_
    rcases eq_genericPoint_or_isClosed g y with rfl | hy
    · exact (genericPoint_specializes _).mem_open r.domain.2 r.dense_domain.nonempty.choose_spec
    obtain ⟨l, hl, hl'⟩ := exists_lift_stalk f g hm hy
    refine Scheme.RationalMap.mem_domain.2 ⟨.ofFromSpecStalk g f l hl,
      Scheme.PartialMap.mem_domain_ofFromSpecStalk g f l hl,
      Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
    rw [Scheme.RationalMap.fromFunctionField_ofFunctionField,
      Scheme.RationalMap.fromFunctionField_toRationalMap,
      ← stalkSpecializes_fromSpecStalkOfMem _
        (Scheme.PartialMap.mem_domain_ofFromSpecStalk g f l hl),
      Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk, hl']
  have hP : r.toPartialMap.fromFunctionField = m := by
    rw [← Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.RationalMap.toRationalMap_toPartialMap,
      Scheme.RationalMap.fromFunctionField_ofFunctionField]
  obtain ⟨φ, hφ⟩ : ∃ φ : Y ⟶ X, φ.toPartialMap = r.toPartialMap := by
    generalize r.toPartialMap = P at hr
    obtain ⟨U, hU, h⟩ := P
    subst hr
    exact ⟨Y.topIso.inv ≫ h, Scheme.PartialMap.ext _ _ rfl ((Y.topIso.hom_inv_id_assoc h).trans
      ((congrArg (·.hom ≫ h) (Y.isoOfEq_rfl ⊤)).trans (Category.id_comp h)).symm)⟩
  rw [← hφ] at hP
  exact ⟨φ, (Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap φ _).symm.trans hP⟩

/-- **A map of function fields is the pull-back along exactly one morphism** of smooth projective
curves. -/
theorem existsUnique_hom_of_functionField (ψ : X.functionField ⟶ Y.functionField)
    (hψ : letI := functionFieldAlgebra f; letI := functionFieldAlgebra g
      ∀ c : k, ψ (algebraMap k X.functionField c) = algebraMap k Y.functionField c) :
    ∃! φ : Y ⟶ X, φ ≫ f = g ∧
      Y.fromSpecStalk (genericPoint Y) ≫ φ = Spec.map ψ ≫ X.fromSpecStalk (genericPoint X) := by
  let _ := functionFieldAlgebra f
  let _ := functionFieldAlgebra g
  have := isDominant_fromSpecStalk_genericPoint Y
  let m : Spec Y.functionField ⟶ X := Spec.map ψ ≫ X.fromSpecStalk (genericPoint X)
  have hm : m ≫ f = Y.fromSpecStalk (genericPoint Y) ≫ g := by
    refine (Category.assoc _ _ _).trans ((congrArg (Spec.map ψ ≫ ·)
      (fromSpecStalk_genericPoint_comp f)).trans ((Spec.map_comp _ ψ).symm.trans ?_))
    refine Eq.trans (congrArg Spec.map ?_) (fromSpecStalk_genericPoint_comp g).symm
    ext c
    exact hψ c
  obtain ⟨φ, hφ⟩ := exists_hom_of_fromSpecStalk f g hm
  have h : φ ≫ f = g := by
    refine ext_of_isDominant (Y.fromSpecStalk (genericPoint Y)) ?_
    rw [← Category.assoc, hφ, hm]
  refine ⟨φ, ⟨h, hφ⟩, fun φ' h' => ?_⟩
  exact ext_of_isDominant_of_isSeparated f (h'.1.trans h.symm) (Y.fromSpecStalk (genericPoint Y))
    (h'.2.trans hφ.symm)

end ClassicalLanglands.CurveBridge
