/-
The closed points of a smooth projective curve are the places of its function field.
-/
import Canon.AlgebraicSet.SmoothCompletion
import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Canon.Lemmas.ClassicalLanglands.CurveField.Place
import Canon.Lemmas.RingTheory.FibrePrime
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Closed points and places

For a smooth projective connected curve `f : X ⟶ Spec k` over an algebraically closed field the
function field is a curve field and `x ↦ 𝒪ₓ` is a bijection from the closed points to its places:
it is injective because `X` is separated and surjective because it is proper.

## Main results

* `CurveBridge.isCurveField`, `CurveBridge.placeEquiv`, `CurveBridge.eq_of_range_algebraMap_stalk`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite IsLocalRing AlgebraicSet

noncomputable section

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- A smooth projective connected curve is integral. -/
theorem isIntegral [IsSmoothProjectiveCurve f] : AlgebraicGeometry.IsIntegral X :=
  have := IsSmoothProjectiveCurve.connectedSpace f
  isIntegral_of_connected f

/-- A place is determined by its ring. -/
theorem place_ext {k K : Type*} [Field k] [Field K] [Algebra k K] {P Q : Place k K}
    (h : P.ring = Q.ring) : P = Q := by
  obtain ⟨R, h₁, h₂⟩ := P
  subst h
  rfl

variable [AlgebraicGeometry.IsIntegral X]

/-- The constants in the function field, through a non-empty open. -/
theorem germToFunctionField_constants (U : X.Opens) [Nonempty U] (c : k) :
    letI := functionFieldAlgebra f
    X.germToFunctionField U (constants f U c) = algebraMap k X.functionField c := by
  let _ := functionFieldAlgebra f
  simp only [constants, ← ConcreteCategory.comp_apply, Category.assoc, Scheme.germToFunctionField,
    TopCat.Presheaf.germ_res, RingHom.algebraMap_toAlgebra]
  rfl

variable [IsAlgClosed k] [IsSmoothProjectiveCurve f]

include f

omit [IsAlgClosed k] in
/-- There is a closed point, with a discrete valuation ring as local ring. -/
theorem exists_isClosed_singleton : ∃ x : X, IsClosed ({x} : Set X) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨x, -, hx⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := X))
  exact ⟨x, hx⟩

/-- The function field of a smooth projective curve is finitely generated of transcendence degree
one. -/
theorem isCurveField :
    letI := functionFieldAlgebra f
    CurveField.IsCurveField k X.functionField := by
  let _ := functionFieldAlgebra f
  obtain ⟨x, hx⟩ := exists_isClosed_singleton f
  obtain ⟨V, hV, hxV, hsm⟩ := exists_standardSmooth_chart f x
  let _ := (constants f V).toAlgebra
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1 (R := k) (S := Γ(X, V))
  have := functionField_isFractionRing_of_isAffineOpen X V hV
  have htower : IsScalarTower k Γ(X, V) X.functionField :=
    .of_algebraMap_eq fun c ↦ (germToFunctionField_constants f V c).symm
  have hdim : Ring.KrullDimLE 1 Γ(X, V) := Ring.KrullDimLE.mk₁' fun I hI hI' ↦ by
    refine (PrimeSpectrum.isClosed_singleton_iff_isMaximal ⟨I, hI'⟩).mp ?_
    have hne : hV.fromSpec ⟨I, hI'⟩ ≠ genericPoint X := fun h ↦ hI <| by
      have hg := hV.primeIdealOf_genericPoint
      rw [genericPoint_eq_bot_of_affine] at hg
      have h2 : hV.fromSpec ⟨I, hI'⟩ = hV.fromSpec (⊥ : PrimeSpectrum Γ(X, V)) := by
        rw [h, ← hg, hV.fromSpec_primeIdealOf]
      exact congrArg PrimeSpectrum.asIdeal (hV.fromSpec.isOpenEmbedding.injective h2)
    have := ((eq_genericPoint_or_isClosed f _).resolve_left hne).preimage hV.fromSpec.continuous
    refine (congrArg IsClosed (Set.ext fun q ↦ ?_)).mp this
    exact hV.fromSpec.isOpenEmbedding.injective.eq_iff
  have hess : Algebra.EssFiniteType k X.functionField :=
    have : Algebra.EssFiniteType Γ(X, V) X.functionField :=
      .of_isLocalization _ (nonZeroDivisors Γ(X, V))
    .comp k Γ(X, V) X.functionField
  refine { trdeg_eq_one := le_antisymm ?_ ?_ }
  · have h1 := Algebra.FiniteType.trdeg_le_one_of_krullDimLE_one k Γ(X, V)
    have h2 := trdeg_add_eq k Γ(X, V) (A := X.functionField)
    have : Algebra.IsAlgebraic Γ(X, V) X.functionField :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors Γ(X, V))
    rw [trdeg_eq_zero (R := Γ(X, V)) (A := X.functionField), add_zero] at h2
    exact h2 ▸ h1
  · rw [Cardinal.one_le_iff_ne_zero, ne_eq, trdeg_eq_zero_iff]
    intro halg
    have := isDiscreteValuationRing_stalk f hx
    refine CurveField.ring_ne_top (Place.ofStalk f x) (top_unique fun z _ ↦ ?_)
    obtain ⟨c, rfl⟩ :=
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := X.functionField)).2 z
    exact (Place.ofStalk f x).algebraMap_mem c

/-- The place of a closed point. -/
def toPlace (x : closedPoints X) :
    letI := functionFieldAlgebra f
    Place k X.functionField :=
  haveI := isDiscreteValuationRing_stalk f x.2
  Place.ofStalk f x.1

/-- The ring of the place of a closed point is its local ring. -/
theorem mem_toPlace_ring_iff (x : closedPoints X) (z : X.functionField) :
    letI := functionFieldAlgebra f
    z ∈ (toPlace f x).ring ↔
      z ∈ (algebraMap (X.presheaf.stalk x.1) X.functionField).range :=
  Iff.rfl

omit [IsAlgClosed k] in
/-- Two points with isomorphic local rings in the function field are equal. -/
theorem eq_of_range_algebraMap_stalk {x y : X} [IsDiscreteValuationRing (X.presheaf.stalk x)]
    (h : (algebraMap (X.presheaf.stalk x) X.functionField).range =
      (algebraMap (X.presheaf.stalk y) X.functionField).range) : x = y := by
  let ex := RingEquiv.ofBijective (algebraMap (X.presheaf.stalk x) X.functionField).rangeRestrict
    ⟨fun _ _ e ↦ IsFractionRing.injective (X.presheaf.stalk x) X.functionField
      (congrArg Subtype.val e), RingHom.rangeRestrict_surjective _⟩
  let ey := RingEquiv.ofBijective (algebraMap (X.presheaf.stalk y) X.functionField).rangeRestrict
    ⟨fun _ _ e ↦ IsFractionRing.injective (X.presheaf.stalk y) X.functionField
      (congrArg Subtype.val e), RingHom.rangeRestrict_surjective _⟩
  let e : X.presheaf.stalk y ≃+* X.presheaf.stalk x :=
    ey.trans ((RingEquiv.subringCongr h.symm).trans ex.symm)
  let φ : X.presheaf.stalk y ⟶ X.presheaf.stalk x := CommRingCat.ofHom e.toRingHom
  have hφ : φ ≫ X.presheaf.stalkSpecializes (genericPoint_specializes x) =
      X.presheaf.stalkSpecializes (genericPoint_specializes y) := by
    ext a
    exact congrArg Subtype.val (ex.apply_symm_apply ((RingEquiv.subringCongr h.symm) (ey a)))
  have hgen (z : X) : Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes z)) ≫
      X.fromSpecStalk z = X.fromSpecStalk (genericPoint X) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk _
  let l : Spec (X.presheaf.stalk x) ⟶ X := Spec.map φ ≫ X.fromSpecStalk y
  have hl : Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ l =
      X.fromSpecStalk (genericPoint X) := by
    rw [← hgen y, ← hφ, Spec.map_comp, Category.assoc]
  have hf : l ≫ f = X.fromSpecStalk x ≫ f := by
    have hmono : Mono (X.presheaf.stalkSpecializes (genericPoint_specializes x)) :=
      ConcreteCategory.mono_of_injective _
        (IsFractionRing.injective (X.presheaf.stalk x) X.functionField)
    have hfac : f = X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) := by
      rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
        Category.comp_id]
    rw [hfac]
    simp only [l, Category.assoc, Scheme.fromSpecStalk_toSpecΓ_assoc, ← Spec.map_comp]
    congr 1
    rw [← cancel_mono (X.presheaf.stalkSpecializes (genericPoint_specializes x))]
    simp only [Category.assoc, hφ]
    congr 2
    exact (TopCat.Presheaf.germ_stalkSpecializes _ _ _).trans
      (TopCat.Presheaf.germ_stalkSpecializes _ _ _).symm
  have hdom : IsDomain (X.presheaf.stalk x) :=
    Function.Injective.isDomain _ (IsFractionRing.injective (X.presheaf.stalk x) X.functionField)
  let S : ValuativeCommSq f :=
    { R := X.presheaf.stalk x
      domain := hdom
      K := X.functionField
      i₁ := X.fromSpecStalk (genericPoint X)
      i₂ := X.fromSpecStalk x ≫ f
      commSq := ⟨by rw [← hgen x, Category.assoc]; rfl⟩ }
  have := IsSeparated.valuativeCriterion f S
  have heq : (⟨X.fromSpecStalk x, hgen x, rfl⟩ : S.commSq.LiftStruct) = ⟨l, hl, hf⟩ :=
    Subsingleton.elim _ _
  have h1 := congrArg (fun m : Spec (X.presheaf.stalk x) ⟶ X ↦ m (closedPoint _))
    (congrArg CommSq.LiftStruct.l heq)
  have : IsLocalHom φ.hom := ⟨fun a ha ↦ (isUnit_map_iff e a).mp ha⟩
  exact Scheme.fromSpecStalk_closedPoint.symm.trans (h1.trans
    ((congrArg (X.fromSpecStalk y) Spec_closedPoint).trans Scheme.fromSpecStalk_closedPoint))

/-- Every place is the local ring of a closed point. -/
theorem toPlace_surjective : Function.Surjective (toPlace f) := by
  let _ := functionFieldAlgebra f
  intro P
  let ι : CommRingCat.of P.ring ⟶ X.functionField := CommRingCat.ofHom P.ring.subtype
  let κ : CommRingCat.of k ⟶ CommRingCat.of P.ring := CommRingCat.ofHom (algebraMap k P.ring)
  have hfac : f = X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) := by
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  have hsq : X.fromSpecStalk (genericPoint X) ≫ f = Spec.map ι ≫ Spec.map κ := by
    rw [← Spec.map_comp]
    conv_lhs => rw [hfac, Scheme.fromSpecStalk_toSpecΓ_assoc, ← Spec.map_comp]
    congr 1
  let S : ValuativeCommSq f :=
    { R := P.ring
      K := X.functionField
      i₁ := X.fromSpecStalk (genericPoint X)
      i₂ := Spec.map κ
      commSq := ⟨hsq⟩ }
  have hex : ValuativeCriterion.Existence f :=
    (IsProper.eq_valuativeCriterion ▸ (inferInstance : IsProper f)).1.1.1.existence
  obtain ⟨⟨l, hl, -⟩⟩ := (hex S).exists_lift
  let x : X := l (closedPoint P.ring)
  let φ : X.presheaf.stalk x ⟶ CommRingCat.of P.ring := Scheme.stalkClosedPointTo l
  have hφ : φ ≫ ι = X.presheaf.stalkSpecializes (genericPoint_specializes x) := by
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk x), Spec.map_comp, Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact hl
  have hval (a : X.presheaf.stalk x) :
      ((φ a : P.ring) : X.functionField) = algebraMap _ X.functionField a :=
    congr($hφ a)
  have hne : x ≠ genericPoint X := fun h ↦ by
    refine CurveField.ring_ne_top P (top_unique fun z _ ↦ ?_)
    obtain ⟨a, rfl⟩ : z ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
      have : Function.Surjective (X.presheaf.stalkSpecializes (genericPoint_specializes x)) := by
        have : IsIso (X.presheaf.stalkSpecializes (genericPoint_specializes x)) :=
          (X.presheaf.stalkCongr (.of_eq h)).isIso_hom
        exact (ConcreteCategory.bijective_of_isIso _).2
      exact this z
    exact hval a ▸ (φ a).2
  have hcl := (eq_genericPoint_or_isClosed f x).resolve_left hne
  have := isDiscreteValuationRing_stalk f hcl
  refine ⟨⟨x, hcl⟩, ?_⟩
  refine place_ext (le_antisymm ?_ fun z hz ↦ ?_)
  · rintro _ ⟨a, rfl⟩
    exact hval a ▸ (φ a).2
  · rcases (toPlace f ⟨x, hcl⟩).ring.mem_or_inv_mem z with hz' | ⟨a, ha⟩
    · exact hz'
    rcases eq_or_ne z 0 with rfl | hz0
    · exact zero_mem _
    have hu : IsUnit (φ a) := by
      refine IsUnit.of_mul_eq_one ⟨z, hz⟩ (Subtype.ext ?_)
      change ((φ a : P.ring) : X.functionField) * z = 1
      rw [hval, ha, inv_mul_cancel₀ hz0]
    obtain ⟨u, rfl⟩ := IsLocalHom.map_nonunit (f := φ.hom) a hu
    refine ⟨(↑u⁻¹ : X.presheaf.stalk x), ?_⟩
    rw [map_units_inv, ha, inv_inv]

/-- Distinct closed points give distinct places. -/
theorem toPlace_injective : Function.Injective (toPlace f) := by
  let _ := functionFieldAlgebra f
  intro x y h
  have := isDiscreteValuationRing_stalk f x.2
  refine Subtype.ext (eq_of_range_algebraMap_stalk f ?_)
  ext z
  rw [← mem_toPlace_ring_iff f x, h, mem_toPlace_ring_iff]

/-- The closed points of a smooth projective curve are the places of its function field. -/
def placeEquiv :
    letI := functionFieldAlgebra f
    closedPoints X ≃ Place k X.functionField :=
  Equiv.ofBijective (toPlace f) ⟨toPlace_injective f, toPlace_surjective f⟩

end ClassicalLanglands.CurveBridge
