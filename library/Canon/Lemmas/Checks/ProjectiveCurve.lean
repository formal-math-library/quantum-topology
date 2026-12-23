import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen
import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.FiniteOfSeparation
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Smooth proper curves are projective

`AlgebraicGeometry.IsSmoothProjectiveCurve` asks a curve to be proper. Over every field this is the
same as being closed in a projective space: a rational function that vanishes somewhere defines a
finite map to the projective line, since all local rings of the curve are valuation rings, and a
scheme finite over a projective space is projective.

## Main statements

* `Checks.ProjectiveCurve.exists_projectiveCoordinates`: rational functions on a scheme whose local
  rings are valuation rings are homogeneous coordinates.
* `Checks.ProjectiveCurve.exists_isClosedImmersion`: the closed immersion.
* `Checks.ProjectiveCurve.isSmoothProjectiveCurve_iff`: proper and projective curves are the same.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing Polynomial
open ClassicalLanglands.CurveBridge

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Checks.ProjectiveCurve

section Etale

/-- The local rings of an algebra étale over a principal ideal domain have principal maximal
ideals. -/
theorem isPrincipal_maximalIdeal (P : Type*) {A : Type*} [CommRing P] [IsPrincipalIdealRing P]
    [CommRing A] [Algebra P A] [Algebra.Etale P A] (q : Ideal A) [q.IsPrime] :
    (maximalIdeal (Localization.AtPrime q)).IsPrincipal := by
  let p := q.under P
  let := Localization.AtPrime.algebraOfLiesOver p q
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal p
  have h := ((Algebra.isUnramifiedAt_iff_map_eq P p q).1 inferInstance).2
  refine ⟨algebraMap P (Localization.AtPrime q) g, ?_⟩
  rw [← h, hg]
  exact (Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton)

/-- A ring that is étale over the affine line over a field is no field. -/
theorem not_isField {k A : Type*} [Field k] [CommRing A] [Algebra k[X] A] [Algebra.Etale k[X] A] :
    ¬IsField A := by
  intro h
  let _ := h.toField
  let _ : Algebra k A := ((algebraMap k[X] A).comp C).toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq' rfl
  have : Algebra.FiniteType k A := .trans (S := k[X]) inferInstance inferInstance
  have : Module.Flat k[X] A := inferInstance
  have hinj : Function.Injective (algebraMap k[X] A) := FaithfulSMul.algebraMap_injective _ _
  have := finite_of_finite_type_of_isJacobsonRing k A
  obtain ⟨p, hp, hp0⟩ := Algebra.IsIntegral.isIntegral (R := k) (algebraMap k[X] A X)
  refine hp.ne_zero (hinj ?_)
  rw [map_zero, ← hp0, ← aeval_def, aeval_algebraMap_apply, aeval_X_left_apply]

end Etale

section Points

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 f]

/-- Every point of a smooth curve has an affine neighbourhood that is étale over the affine
line. -/
theorem exists_etale_chart (x : X) : ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧
    ∃ t : Γ(X, V), (eval₂RingHom (constants f V) t).Etale := by
  obtain ⟨V, hV, hx, hsm⟩ := exists_standardSmooth_chart f x
  let _ := (constants f V).toAlgebra
  obtain ⟨g, hg⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 k Γ(X, V)
  let e : k[X] ≃ₐ[k] MvPolynomial (Fin 1) k :=
    ((MvPolynomial.renameEquiv k (Equiv.ofUnique (Fin 1) PUnit.{1})).trans
      (MvPolynomial.uniqueAlgEquiv k PUnit.{1})).symm
  refine ⟨V, hV, hx, g (e Polynomial.X), ?_⟩
  have he : eval₂RingHom (constants f V) (g (e Polynomial.X)) =
      (g : MvPolynomial (Fin 1) k →+* Γ(X, V)).comp (e : k[X] →+* MvPolynomial (Fin 1) k) := by
    refine Polynomial.ringHom_ext (fun c => ?_) (by simp)
    simp only [coe_eval₂RingHom, eval₂_C, RingHom.comp_apply]
    exact (g.commutes c).symm.trans (congrArg g (e.commutes c).symm)
  rw [he]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e.bijective) hg

include f

/-- The local rings of a smooth curve are principal ideal domains. -/
theorem isPrincipalIdealRing_stalk (x : X) : IsPrincipalIdealRing (X.presheaf.stalk x) := by
  have := isDomain_stalk f x
  have := SmoothOfRelativeDimension.smooth (n := 1) f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨V, hV, hx, t, ht⟩ := exists_etale_chart f x
  let _ := (eval₂RingHom (constants f V) t).toAlgebra
  have : Algebra.Etale k[X] Γ(X, V) := ht
  let q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : V)
  have := hV.isLocalization_stalk ⟨x, hx⟩
  let e := (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q)
    (X.presheaf.stalk x)).toRingEquiv
  obtain ⟨g, hg⟩ := isPrincipal_maximalIdeal k[X] q
  have h : (maximalIdeal (X.presheaf.stalk x)).IsPrincipal := ⟨e g, by
    rw [← map_ringEquiv_maximalIdeal e, hg]
    exact (Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton)⟩
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (X.presheaf.stalk x)).out 0 4).2 h

variable [IsIntegral X]

/-- A point of a smooth curve that specializes to another one is the generic point. -/
theorem eq_genericPoint_or_eq_of_specializes {x y : X} (h : x ⤳ y) :
    x = genericPoint X ∨ x = y := by
  have := isPrincipalIdealRing_stalk f y
  have hmem (z : X) (hz : z ⤳ y) : ∃ q, X.fromSpecStalk y q = z :=
    X.range_fromSpecStalk.ge hz
  obtain ⟨q, rfl⟩ := hmem x h
  by_cases hq : q.asIdeal = ⊥
  · obtain ⟨p, hp⟩ := hmem _ (genericPoint_specializes y)
    refine Or.inl (Specializes.antisymm ?_ (genericPoint_specializes _)).eq
    rw [← hp]
    exact ((PrimeSpectrum.le_iff_specializes q p).1 (show q.asIdeal ≤ p.asIdeal by
      simp [hq])).map (X.fromSpecStalk y).continuous
  · right
    rw [show q = closedPoint _ from PrimeSpectrum.ext
      (eq_maximalIdeal (Ideal.IsPrime.isMaximal q.2 hq)), Scheme.fromSpecStalk_closedPoint]

/-- A closed set of a smooth curve without the generic point is finite. -/
theorem finite_of_isClosed [QuasiCompact f] {Z : Set X} (hZ : IsClosed Z)
    (h : genericPoint X ∉ Z) : Z.Finite := by
  have := SmoothOfRelativeDimension.smooth (n := 1) f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  obtain ⟨S, hS, hcl, hirr, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  refine hS.sUnion fun W hW => ?_
  obtain ⟨w, hw⟩ := QuasiSober.sober (hirr W hW) (hcl W hW)
  refine (Set.finite_singleton w).subset fun z hz => ?_
  have hwz : w ⤳ z := specializes_iff_mem_closure.2 (hw.def ▸ hz)
  exact ((eq_genericPoint_or_eq_of_specializes f hwz).resolve_left fun e =>
    h (e ▸ Set.mem_sUnion_of_mem hw.mem hW)).symm

end Points

section Coordinates

variable {X : Scheme.{u}} [IsIntegral X]

/-- The germ at a point of a function on an open set, as a rational function. -/
theorem algebraMap_germ {U : X.Opens} [Nonempty U] (s : Γ(X, U)) {x : X} (hx : x ∈ U) :
    algebraMap _ X.functionField (X.presheaf.germ U x hx s) = X.germToFunctionField U s :=
  TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hx (genericPoint_specializes x) s

/-- The open set of the points where a rational function is regular. -/
def regularLocus (t : X.functionField) : X.Opens where
  carrier := {x | t ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range}
  is_open' := isOpen_iff_forall_mem_open.2 fun x ⟨a, ha⟩ => by
    obtain ⟨V, hV, s, rfl⟩ := X.presheaf.exists_germ_eq a
    have : Nonempty V := ⟨⟨x, hV⟩⟩
    refine ⟨V, fun y hy => ⟨X.presheaf.germ V y hy s, ?_⟩, V.2, hV⟩
    rw [← ha, algebraMap_germ, algebraMap_germ]

variable {n : ℕ} (x : Fin (n + 1) → X.functionField)

/-- The open set on which the quotients of all functions of a family by the function `x i` are
regular. -/
def chart (i : Fin (n + 1)) : X.Opens where
  carrier := ⋂ l, regularLocus (x l / x i)
  is_open' := isOpen_iInter_of_finite fun l => (regularLocus (x l / x i)).2

/-- A point lies in the chart of `i` exactly when all quotients of the functions by `x i` are
regular there. -/
theorem mem_chart {i : Fin (n + 1)} {y : X} : y ∈ chart x i ↔ ∀ l, y ∈ regularLocus (x l / x i) :=
  Set.mem_iInter

/-- The generic point lies in every chart. -/
theorem genericPoint_mem_chart (i : Fin (n + 1)) : genericPoint X ∈ chart x i :=
  (mem_chart x).2 fun l => ⟨x l / x i, congrArg (fun e => (e : X.presheaf.stalk _ ⟶ _) (x l / x i))
    (X.presheaf.stalkSpecializes_refl (genericPoint X))⟩

instance (i : Fin (n + 1)) : Nonempty (chart x i) := ⟨⟨_, genericPoint_mem_chart x i⟩⟩

instance (i j : Fin (n + 1)) : Nonempty ↑(chart x i ⊓ chart x j) :=
  ⟨⟨_, genericPoint_mem_chart x i, genericPoint_mem_chart x j⟩⟩

/-- If the local rings are valuation rings, the charts of a family cover. -/
theorem exists_mem_chart {x : Fin (n + 1) → X.functionField} (hx : x ≠ 0) (y : X)
    [IsDomain (X.presheaf.stalk y)] [ValuationRing (X.presheaf.stalk y)] :
    ∃ i, x i ≠ 0 ∧ y ∈ chart x i := by
  let v := ValuationRing.valuation (X.presheaf.stalk y) X.functionField
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => v (x i)
  have hi0 : x i ≠ 0 := fun h => hx (funext fun j => by
    have := hi j
    rwa [h, map_zero, le_zero_iff, map_eq_zero] at this)
  refine ⟨i, hi0, (mem_chart x).2 fun l => ?_⟩
  refine (ValuationRing.mem_integer_iff (X.presheaf.stalk y) X.functionField _).1 ?_
  rw [Valuation.mem_integer_iff, map_div₀]
  exact div_le_one_of_le₀ (hi l) zero_le

/-- **Rational functions as homogeneous coordinates.** On an integral scheme over a ring whose
local rings are valuation rings a family of rational functions, not all zero, gives coordinates in
projective space on the charts of the family. -/
theorem exists_projectiveCoordinates {A : Type u} [CommRing A] (s : X ⟶ Spec (.of A))
    [∀ y : X, IsDomain (X.presheaf.stalk y)] [∀ y : X, ValuationRing (X.presheaf.stalk y)]
    {x : Fin (n + 1) → X.functionField} (hx : x ≠ 0) :
    ∃ D : ProjectiveCoordinates s n, ∀ i, x i ≠ 0 → ∃ a : D.index, D.chart a = chart x i := by
  choose r hr using fun i l : Fin (n + 1) =>
    exists_germToFunctionField_eq (U := chart x i) (x l / x i) fun _ hy => (mem_chart x).1 hy l
  refine ⟨{ index := {i // x i ≠ 0}
            pivot := fun i => i.1
            chart := fun i => chart x i.1
            iSup_chart := top_le_iff.1 fun y _ => ?_
            ratio := fun i l => r i.1 l
            ratio_pivot := fun i => ?_
            basicOpen_ratio := fun ⟨i, hi⟩ ⟨j, hj⟩ => ?_
            ratio_mul := fun ⟨i, hi⟩ ⟨j, hj⟩ l => ?_ }, fun i hi => ⟨⟨i, hi⟩, rfl⟩⟩
  · obtain ⟨i, hi, hy⟩ := exists_mem_chart hx y
    exact Opens.mem_iSup.2 ⟨⟨i, hi⟩, hy⟩
  · refine X.germToFunctionField_injective _ ?_
    rw [hr, div_self i.2, map_one]
  · refine Opens.ext (Set.ext fun y => (X.mem_basicOpen'' _ y).trans
      ⟨fun ⟨hy, h⟩ => ⟨hy, (mem_chart x).2 fun l => ?_⟩, fun ⟨hy, hy'⟩ => ⟨hy, ?_⟩⟩)
    · obtain ⟨a, ha⟩ := (mem_chart x).1 hy l
      obtain ⟨b, hb⟩ := h.exists_right_inv
      have hb' := congrArg (algebraMap _ X.functionField) hb
      rw [map_mul, algebraMap_germ, hr, map_one] at hb'
      refine ⟨a * b, ?_⟩
      rw [map_mul, ha]
      field_simp at hb' ⊢
      linear_combination x l * hb'
    · obtain ⟨b, hb⟩ := (mem_chart x).1 hy' i
      refine IsUnit.of_mul_eq_one b (IsFractionRing.injective _ X.functionField ?_)
      rw [map_mul, algebraMap_germ, hr, hb, map_one]
      field_simp
  · have hres {U V : X.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U) (a : Γ(X, U)) :
        X.germToFunctionField V (X.presheaf.map (homOfLE h).op a) = X.germToFunctionField U a :=
      X.presheaf.germ_res_apply (homOfLE h) _ _ a
    refine X.germToFunctionField_injective _ ?_
    rw [map_mul, hres, hres, hres, hr, hr, hr]
    field_simp

end Coordinates

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **A smooth proper connected curve over a field is projective.** -/
theorem exists_isClosedImmersion [IsSmoothProjectiveCurve f] :
    ∃ (N : ℕ) (i : X ⟶ projectiveSpaceRing N k),
      IsClosedImmersion i ∧ i ≫ projectiveSpaceToBase N k = f := by
  have := IsSmoothProjectiveCurve.connectedSpace f
  have := isIntegral_of_connected f
  have := isDomain_stalk f
  have := isPrincipalIdealRing_stalk f
  obtain ⟨V, hV, hηV, u, hu⟩ := exists_etale_chart f (genericPoint X)
  have : Nonempty V := ⟨⟨_, hηV⟩⟩
  -- a rational function with a zero at a point `y`
  obtain ⟨a, ha, ha'⟩ : ∃ a : Γ(X, V), a ≠ 0 ∧ ¬IsUnit a := by
    by_contra! h
    let _ := (eval₂RingHom (constants f V) u).toAlgebra
    have : Algebra.Etale k[X] Γ(X, V) := hu
    exact not_isField (k := k) (A := Γ(X, V)) ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun hb =>
      (h _ hb).exists_right_inv⟩
  obtain ⟨y, hy, hya⟩ : ∃ (y : X) (hy : y ∈ V), ¬IsUnit (X.presheaf.germ V y hy a) := by
    by_contra! h
    exact ha' (X.toRingedSpace.isUnit_of_isUnit_germ V a h)
  let t := X.germToFunctionField V a
  have ht : t ≠ 0 := fun h => ha (X.germToFunctionField_injective V (h.trans (map_zero _).symm))
  let x : Fin 2 → X.functionField := ![1, t]
  obtain ⟨D, hD⟩ := exists_projectiveCoordinates f (x := x) fun h => one_ne_zero (congrFun h 0)
  obtain ⟨b, hb⟩ := hD 1 ht
  have hyb : y ∉ D.chart b := by
    rw [hb]
    intro h
    obtain ⟨c, hc⟩ := (mem_chart x).1 h 0
    refine hya (IsUnit.of_mul_eq_one c (IsFractionRing.injective _ X.functionField ?_))
    rw [map_mul, algebraMap_germ, hc, map_one]
    exact mul_one_div_cancel ht
  -- the map to the projective line is finite, as it is not constant
  let g := D.toProjectiveSpace
  have : IsProper (g ≫ projectiveSpaceToBase 1 k) := by
    rw [D.toProjectiveSpace_toBase]
    infer_instance
  have : IsProper g := IsProper.of_comp g (projectiveSpaceToBase 1 k)
  have : JacobsonSpace ↥(projectiveSpaceRing 1 k) :=
    LocallyOfFiniteType.jacobsonSpace (projectiveSpaceToBase 1 k)
  have hη : ¬IsClosed {g (genericPoint X)} := fun h => by
    have hy' : g y = g (genericPoint X) := by
      have := ((genericPoint_specializes y).map g.continuous).mem_closure
      rwa [h.closure_eq] at this
    have hb' : g (genericPoint X) ∈ Proj.basicOpen _ _ :=
      (D.preimage_basicOpen b).ge (hb.ge (genericPoint_mem_chart x 1))
    rw [← hy'] at hb'
    exact hyb ((D.preimage_basicOpen b).le hb')
  have : IsFinite g := isFinite_of_finite_fibres g fun z hz =>
    finite_of_isClosed f (hz.preimage g.continuous) fun h => hη (by rwa [show g _ = z from h])
  exact exists_isClosedImmersion_of_isFinite f g D.toProjectiveSpace_toBase

/-- A smooth connected curve over a field is proper exactly when it is closed in a projective
space. -/
theorem isSmoothProjectiveCurve_iff :
    IsSmoothProjectiveCurve f ↔ SmoothOfRelativeDimension 1 f ∧ ConnectedSpace X ∧
      ∃ (N : ℕ) (i : X ⟶ projectiveSpaceRing N k),
        IsClosedImmersion i ∧ i ≫ projectiveSpaceToBase N k = f := by
  refine ⟨fun h => ⟨h.toSmoothOfRelativeDimension, h.connectedSpace, exists_isClosedImmersion f⟩,
    ?_⟩
  rintro ⟨h, h', N, i, hi, rfl⟩
  exact { toSmoothOfRelativeDimension := h, toIsProper := inferInstance, connectedSpace := h' }

end Checks.ProjectiveCurve
