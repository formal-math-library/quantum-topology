import Canon.AlgebraicGeometry.Curve.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.Integral
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous

universe u v

open CategoryTheory Order

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

/-- The spectrum of a field has exactly one point. -/
theorem subsingleton_spec_field : Subsingleton (Spec (.of k)) :=
  ⟨fun x y ↦ PrimeSpectrum.ext <| by
    have hx : x.asIdeal = ⊥ := by have := x.isPrime; exact Ideal.eq_bot_of_prime _
    have hy : y.asIdeal = ⊥ := by have := y.isPrime; exact Ideal.eq_bot_of_prime _
    rw [hx, hy]⟩

/-- The point `Spec k` is not an algebraic curve over `k`: its function field is `k`, of
transcendence degree `0`. -/
theorem not_isAlgebraicCurve_spec_self : ¬ IsAlgebraicCurve (𝟙 (Spec (.of k))) := by
  intro h
  have h1 := h.dimension_eq_one
  have hz : ∀ inst : Algebra k (Spec (.of k)).functionField, letI := inst;
      Function.Surjective (algebraMap k (Spec (.of k)).functionField) →
        Algebra.trdeg k (Spec (.of k)).functionField = 0 := by
    intro inst hs
    have : Algebra.IsAlgebraic k (Spec (.of k)).functionField :=
      ⟨fun x ↦ by obtain ⟨a, rfl⟩ := hs x; exact isAlgebraic_algebraMap a⟩
    exact trdeg_eq_zero
  have : Nonempty (⊤ : (Spec (.of k)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  have hΓ : IsField Γ(Spec (.of k), ⊤) :=
    MulEquiv.isField (Field.toIsField k)
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv
  have hs : Function.Surjective (algebraMap Γ(Spec (.of k), ⊤) (Spec (.of k)).functionField) := by
    have := functionField_isFractionRing_of_isAffineOpen (Spec (.of k)) ⊤ (isAffineOpen_top _)
    exact IsFractionRing.surjective_iff_isField.mpr hΓ
  simp only [Scheme.dimension] at h1
  refine zero_ne_one ((hz _ ?_).symm.trans h1)
  intro y
  obtain ⟨a, rfl⟩ := hs y
  refine ⟨(Scheme.ΓSpecIso (.of k)).hom.hom a, ?_⟩
  have key : (Scheme.ΓSpecIso (.of k)).inv.hom ((Scheme.ΓSpecIso (.of k)).hom.hom a) = a := by
    show ((Scheme.ΓSpecIso (.of k)).hom ≫ (Scheme.ΓSpecIso (.of k)).inv).hom a = a
    rw [Iso.hom_inv_id]
    rfl
  exact congrArg (fun z ↦ ((Spec (.of k)).germToFunctionField ⊤).hom z) key

/-- An algebraic curve is an integral scheme (irreducible and reduced). -/
theorem IsAlgebraicCurve.isIntegral {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [h : IsAlgebraicCurve f] : IsIntegral X := by
  have := h.irreducibleSpace
  have : Subsingleton (Spec (.of k)) := subsingleton_spec_field
  have : IsReduced X := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f
  exact isIntegral_of_irreducibleSpace_of_isReduced X

/-- A complete curve is exactly an algebraic curve whose structure morphism is proper. -/
theorem isCompleteCurve_iff {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    IsCompleteCurve f ↔ IsAlgebraicCurve f ∧ IsProper f := by
  constructor
  · intro h
    exact ⟨inferInstance, IsProper.mk⟩
  · rintro ⟨h1, h2⟩
    exact IsCompleteCurve.mk

/-- The point `Spec k`, although proper over `k`, is not a complete curve. -/
theorem not_isCompleteCurve_spec_self : ¬ IsCompleteCurve (𝟙 (Spec (.of k))) :=
  fun h ↦ not_isAlgebraicCurve_spec_self h.toIsAlgebraicCurve

/-- Linear equivalence is reflexive. -/
theorem Scheme.linearlyEquivalent_refl (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    (D : AlgebraicCycle X ℤ) : X.LinearlyEquivalent D D := by
  show D - D ∈ X.principalDivisors
  rw [sub_self]
  exact zero_mem _

/-- The divisor `div(φ)` of a nonzero rational function is linearly equivalent to `0`. -/
theorem Scheme.linearlyEquivalent_div_zero (X : Scheme.{u}) [IsIntegral X]
    [IsLocallyNoetherian X] (φ : X.functionField) (hφ : φ ≠ 0) (D : AlgebraicCycle X ℤ)
    (hD : ∀ x, D x = Scheme.ord φ x) : X.LinearlyEquivalent D 0 := by
  show D - 0 ∈ X.principalDivisors
  rw [sub_zero]
  exact AddSubgroup.subset_closure ⟨φ, hφ, hD⟩

open Classical in
/-- On `Spec k` every principal divisor vanishes (no point has codimension one), so the cycle
`1 · pt` is not linearly equivalent to `0`. -/
theorem Scheme.not_linearlyEquivalent_single_spec :
    ¬ (Spec (.of k)).LinearlyEquivalent
      (Function.locallyFinsuppWithin.single (genericPoint (Spec (.of k))) 1) 0 := by
  intro h
  have : Subsingleton (Spec (.of k)) := subsingleton_spec_field
  have hc : ∀ x : Spec (.of k), coheight x ≠ 1 := fun x ↦ by
    rw [coheight_eq_zero.mpr fun y _ ↦ (Subsingleton.elim y x).le]
    exact zero_ne_one
  have hbot : (Spec (.of k)).principalDivisors ≤ ⊥ := by
    refine (AddSubgroup.closure_le _).mpr fun D ⟨φ, _, hD⟩ ↦ AddSubgroup.mem_bot.mpr ?_
    refine DFunLike.ext _ _ fun x ↦ ?_
    rw [hD x, Scheme.ord_eq_zero_of_coheight_neq_one (hc x)]
    rfl
  have h0 := AddSubgroup.mem_bot.mp (hbot h)
  rw [sub_zero] at h0
  have := DFunLike.congr_fun h0 (genericPoint _)
  rw [Function.locallyFinsuppWithin.single_apply, if_pos rfl] at this
  exact one_ne_zero this

/-- `(f, g, Φ) = (X, 0, Y)` is a plane model of the rational function field `k(X)`. -/
theorem exists_planeModel_ratFunc :
    ∃ P : PlaneModel k (RatFunc k), P.f = RatFunc.X ∧ P.g = 0 ∧ P.Φ = MvPolynomial.X 1 :=
  ⟨{ f := RatFunc.X
     g := 0
     Φ := MvPolynomial.X 1
     irreducible := (MvPolynomial.X_prime (σ := Fin 2) (R := k) (i := 1)).irreducible
     aeval_eq_zero := by simp
     adjoin_eq_top := by
       rw [eq_top_iff, ← RatFunc.adjoin_X]
       exact IntermediateField.adjoin.mono _ _ _
         (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
     trdeg_eq_one := by
       have : Algebra.IsAlgebraic (Polynomial k) (RatFunc k) :=
         IsLocalization.isAlgebraic _ (nonZeroDivisors _)
       rw [← trdeg_add_eq k (Polynomial k) (A := RatFunc k), Polynomial.trdeg_of_isDomain,
         trdeg_eq_zero, add_zero] }, rfl, rfl, rfl⟩

/-- At the degenerate boundary, `k` itself (algebraic over `k`, of transcendence degree `0`) has
no plane model. -/
theorem isEmpty_planeModel_self : IsEmpty (PlaneModel k k) :=
  ⟨fun P ↦ zero_ne_one ((trdeg_eq_zero (R := k) (A := k)).symm.trans P.trdeg_eq_one)⟩

namespace PlaneModel

variable {K : Type v} [Field K] [Algebra k K]

/-- The coordinates `f, g` of a plane model are algebraically dependent over `k`. -/
theorem not_algebraicIndependent (P : PlaneModel k K) : ¬ AlgebraicIndependent k ![P.f, P.g] :=
  fun h ↦ P.irreducible.ne_zero (h.eq_zero_of_aeval_eq_zero _ P.aeval_eq_zero)

/-- A field with a plane model is finitely generated over `k`. -/
theorem fg_top (P : PlaneModel k K) : (⊤ : IntermediateField k K).FG := by
  classical
  exact ⟨{P.f, P.g}, by simpa using P.adjoin_eq_top⟩

/-- The plane curve `Φ = 0` of a plane model is integral. -/
theorem isIntegral_curve (P : PlaneModel k K) : IsIntegral P.curve := by
  have : (Ideal.span {P.Φ}).IsPrime :=
    (Ideal.span_singleton_prime P.irreducible.ne_zero).mpr P.irreducible.prime
  unfold PlaneModel.curve
  infer_instance

/-- `(f, g)` is a point of the plane curve `Φ = 0` with values in `K`: there is a ring map from the
coordinate ring of the curve to `K` sending the coordinates `X, Y` to `f, g`. -/
theorem exists_coordinates (P : PlaneModel k K) :
    ∃ ψ : Γ(P.curve, ⊤) →+* K,
      ψ ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) k ⧸ Ideal.span {P.Φ}))).inv
          (Ideal.Quotient.mk _ (MvPolynomial.X 0))) = P.f ∧
      ψ ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) k ⧸ Ideal.span {P.Φ}))).inv
          (Ideal.Quotient.mk _ (MvPolynomial.X 1))) = P.g := by
  let ψ : (MvPolynomial (Fin 2) k ⧸ Ideal.span {P.Φ}) →+* K :=
    Ideal.Quotient.lift _ (MvPolynomial.aeval ![P.f, P.g]).toRingHom fun a ha ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      simp [P.aeval_eq_zero]
  let R : CommRingCat.{u} := .of (MvPolynomial (Fin 2) k ⧸ Ideal.span {P.Φ})
  have key (x : R) : (Scheme.ΓSpecIso R).hom.hom ((Scheme.ΓSpecIso R).inv.hom x) = x := by
    show ((Scheme.ΓSpecIso R).inv ≫ (Scheme.ΓSpecIso R).hom).hom x = x
    rw [Iso.inv_hom_id]
    rfl
  refine ⟨ψ.comp (Scheme.ΓSpecIso R).hom.hom, ?_, ?_⟩
  · show ψ ((Scheme.ΓSpecIso R).hom.hom ((Scheme.ΓSpecIso R).inv.hom _)) = P.f
    rw [key]
    simp [ψ]
  · show ψ ((Scheme.ΓSpecIso R).hom.hom ((Scheme.ΓSpecIso R).inv.hom _)) = P.g
    rw [key]
    simp [ψ]

end PlaneModel

end AlgebraicGeometry

namespace AlgebraicGeometry.CurvePrep

open CategoryTheory Limits MvPolynomial HomogeneousLocalization
open scoped TensorProduct

variable (F : Type u) [Field F]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The grading of `F[X₀, X₁]` by total degree. -/
abbrev grading : ℕ → Submodule F (MvPolynomial (Fin 2) F) := homogeneousSubmodule (Fin 2) F

lemma X_mem (i : Fin 2) : (X i : MvPolynomial (Fin 2) F) ∈ grading F 1 :=
  isHomogeneous_X F i

lemma algebraMap_gradeZero_bijective :
    Function.Bijective (algebraMap F (grading F 0)) := by
  refine ⟨fun a b h => C_injective (Fin 2) F (congrArg Subtype.val h), fun p => ?_⟩
  have hp : (p : MvPolynomial (Fin 2) F) ∈ (1 : Submodule F (MvPolynomial (Fin 2) F)) := by
    rw [← homogeneousSubmodule_zero]; exact p.2
  obtain ⟨c, hc⟩ := Submodule.mem_one.1 hp
  exact ⟨c, Subtype.ext hc⟩

lemma adjoin_X : Algebra.adjoin (grading F 0)
    (Set.range (X : Fin 2 → MvPolynomial (Fin 2) F)) = ⊤ := by
  refine eq_top_iff.2 fun p hp' => ?_
  clear hp'
  have hp : p ∈ Algebra.adjoin F (Set.range (X : Fin 2 → MvPolynomial (Fin 2) F)) := by
    rw [adjoin_range_X]; trivial
  induction hp using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap c => exact Subalgebra.algebraMap_mem _ (algebraMap F (grading F 0) c)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- `F ≅ 𝒜₀`, the constants of `F[X₀, X₁]`. -/
noncomputable def gradeZeroEquiv : F ≃+* grading F 0 :=
  RingEquiv.ofBijective _ (algebraMap_gradeZero_bijective F)

variable {F}

/-- The coordinate `X_{i+1}/X_i` on the chart `D₊(X_i)` of `ℙ¹`. -/
noncomputable def chartCoord (i : Fin 2) : Away (grading F) (X i) :=
  Away.mk (grading F) (X_mem F i) 1 (X (i + 1)) (by simpa using X_mem F (i + 1))

/-- The constants `F → (F[X₀, X₁]_{X_i})₀`. -/
noncomputable def chartConst (i : Fin 2) : F →+* Away (grading F) (X i) :=
  (fromZeroRingHom (grading F) _).comp (algebraMap F (grading F 0))

/-- `F[t] → (F[X₀, X₁]_{X_i})₀`, `t ↦ X_{i+1}/X_i`. -/
noncomputable def chartInv (i : Fin 2) : MvPolynomial Unit F →+* Away (grading F) (X i) :=
  eval₂Hom (chartConst i) fun _ => chartCoord i

/-- Dehomogenisation `F[X₀, X₁] → F[t]`, `X_i ↦ 1`, `X_{i+1} ↦ t`. -/
noncomputable def dehom (i : Fin 2) : MvPolynomial (Fin 2) F →+* MvPolynomial Unit F :=
  (aeval (R := F) fun k : Fin 2 => if k = i then 1 else X ()).toRingHom

/-- `(F[X₀, X₁]_{X_i})₀ → F[t]`, induced by dehomogenisation. -/
noncomputable def chartFwd (i : Fin 2) : Away (grading F) (X i) →+* MvPolynomial Unit F :=
  (IsLocalization.Away.lift (S := Localization.Away (X i : MvPolynomial (Fin 2) F)) (X i)
    (g := dehom i) (by simp [dehom])).comp
    (algebraMap (Away (grading F) (X i)) (Localization.Away (X i)))

lemma chartFwd_chartInv (i : Fin 2) (p : MvPolynomial Unit F) :
    chartFwd i (chartInv i p) = p := by
  suffices h : (chartFwd i).comp (chartInv i) = RingHom.id _ from RingHom.congr_fun h p
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun _ => ?_)
  · simp only [chartFwd, chartInv, chartConst, RingHom.comp_apply, eval₂Hom_C]
    change IsLocalization.Away.lift _ _ (Localization.mk _ 1) = _
    rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift, IsLocalization.lift_eq]
    simp [dehom]
  · simp only [chartFwd, chartInv, chartCoord, RingHom.comp_apply, eval₂Hom_X']
    change IsLocalization.Away.lift _ _ (Localization.mk _ _) = _
    rw [Localization.mk_eq_mk'_apply, IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    fin_cases i <;> simp [dehom]

lemma chartInv_surjective (i : Fin 2) : Function.Surjective (chartInv (F := F) i) := by
  let S : Subalgebra (grading F 0) (Away (grading F) (X i)) :=
    { (chartInv i).range with
      algebraMap_mem' := fun r => by
        obtain ⟨c, rfl⟩ := (algebraMap_gradeZero_bijective F).2 r
        exact ⟨C c, by simp [chartInv, chartConst]; rfl⟩ }
  have htop := Away.adjoin_mk_prod_pow_eq_top (X_mem F i) (Fin 2) X (adjoin_X F) (fun _ => 1)
    (fun k => X_mem F k)
  have hle : (⊤ : Subalgebra (grading F 0) (Away (grading F) (X i))) ≤ S := by
    rw [← htop, Algebra.adjoin_le_iff]
    rintro _ ⟨a, ai, hai, -, rfl⟩
    refine ⟨X () ^ ai (i + 1), ?_⟩
    ext
    simp only [smul_eq_mul, mul_one, Fin.sum_univ_two] at hai
    subst hai
    simp [chartInv, chartCoord, Localization.mk_pow]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    fin_cases i <;> simp <;> ring
  intro x
  exact hle (Algebra.mem_top (x := x))

lemma chartInv_bijective (i : Fin 2) : Function.Bijective (chartInv (F := F) i) :=
  ⟨Function.LeftInverse.injective (chartFwd_chartInv i), chartInv_surjective i⟩

/-- The chart `F[t] ≅ (F[X₀, X₁]_{X_i})₀`. -/
noncomputable def chartEquiv (i : Fin 2) : MvPolynomial Unit F ≃+* Away (grading F) (X i) :=
  RingEquiv.ofBijective _ (chartInv_bijective i)

instance (i : Fin 2) : IsDomain (Away (grading F) (X i)) :=
  Function.Injective.isDomain (chartEquiv (F := F) i).symm (chartEquiv i).symm.injective

variable (F)

/-- The projective line `ℙ¹_F = Proj F[X₀, X₁]`. -/
noncomputable abbrev projectiveLine : Scheme.{u} := Proj (grading F)

/-- The structure morphism `ℙ¹_F → Spec F`. -/
noncomputable def projectiveLineHom : projectiveLine F ⟶ Spec (CommRingCat.of F) :=
  Proj.toSpecZero (grading F) ≫ Spec.map (gradeZeroEquiv F).toCommRingCatIso.hom

instance : Algebra.FiniteType (grading F 0) (MvPolynomial (Fin 2) F) :=
  by classical exact ⟨⟨Finset.univ.image X, by simp [adjoin_X]⟩⟩

instance : IsProper (projectiveLineHom F) := by
  unfold projectiveLineHom
  infer_instance

lemma iSup_basicOpen : ⨆ i : Fin 2, Proj.basicOpen (grading F) (X i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1, X_mem F i⟩) (adjoin_X F)

/-- The chart `Spec (F[X₀, X₁]_{X_i})₀ ⟶ ℙ¹_F`. -/
noncomputable abbrev chart (i : Fin 2) :
    Spec (.of (Away (grading F) (X i))) ⟶ projectiveLine F :=
  Proj.awayι _ _ (X_mem F i) one_pos

lemma exists_chart (x : projectiveLine F) : ∃ i y, chart F i y = x := by
  have hx : x ∈ ⨆ i : Fin 2, Proj.basicOpen (grading F) (X i) := by
    rw [iSup_basicOpen F]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  rw [← Proj.opensRange_awayι _ _ (X_mem F i) one_pos] at hi
  obtain ⟨y, hy⟩ := hi
  exact ⟨i, y, hy⟩

/-- Every local ring of `ℙ¹_F` is a localisation of some `(F[X₀, X₁]_{X_i})₀ ≅ F[t]` at a
prime. -/
lemma exists_stalk_equiv (x : projectiveLine F) : ∃ (i : Fin 2)
    (y : Spec (.of (Away (grading F) (X i)))),
    letI := y.isPrime
    Nonempty ((projectiveLine F).presheaf.stalk x ≃+* Localization.AtPrime y.asIdeal) := by
  obtain ⟨i, y, rfl⟩ := exists_chart F x
  have e := asIso ((chart F i).stalkMap y)
  exact ⟨i, y, ⟨e.commRingCatIsoToRingEquiv.trans
    (Spec.stalkIso _ y).commRingCatIsoToRingEquiv⟩⟩

instance (x : projectiveLine F) : _root_.IsReduced ((projectiveLine F).presheaf.stalk x) := by
  obtain ⟨i, y, ⟨e⟩⟩ := exists_stalk_equiv F x
  have := y.isPrime
  exact isReduced_of_injective e e.injective

/-- The generic point of `ℙ¹_F`: the zero ideal of `F[X₀, X₁]`. -/
noncomputable def genericPt : ProjectiveSpectrum (grading F) where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  not_irrelevant_le h := by
    have hX : (X 0 : MvPolynomial (Fin 2) F) ∈ HomogeneousIdeal.irrelevant (grading F) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne _ (X_mem F 0) one_ne_zero]
    have := h hX
    rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at this
    exact X_ne_zero _ this

instance : IrreducibleSpace (projectiveLine F) := by
  have h : closure ({(genericPt F : projectiveLine F)} : Set (projectiveLine F)) = Set.univ :=
    Set.eq_univ_of_forall fun y => (ProjectiveSpectrum.le_iff_mem_closure _ _ _).1
      (show (⊥ : HomogeneousIdeal (grading F)) ≤ _ from bot_le)
  rw [irreducibleSpace_def, Set.top_eq_univ, ← h]
  exact isIrreducible_singleton.closure

instance : IsIntegral (projectiveLine F) := by
  have := isReduced_of_isReduced_stalk (projectiveLine F)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- `F[t]` is geometrically reduced over `F`. -/
lemma geometricallyReduced_polynomial :
    GeometricallyReduced
      (Spec.map (CommRingCat.ofHom (algebraMap F (MvPolynomial Unit F)))) := by
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  let e : MvPolynomial Unit F ⊗[F] K ≃ₐ[F] MvPolynomial Unit K :=
    (Algebra.TensorProduct.comm F _ _).trans
      ((MvPolynomial.algebraTensorAlgEquiv F K).restrictScalars F)
  have : _root_.IsReduced (MvPolynomial Unit F ⊗[F] K) := isReduced_of_injective e e.injective
  exact ObjectProperty.prop_of_iso _ (pullbackSpecIso F _ K).symm inferInstance

variable {F} in
lemma chartConst_eq (i : Fin 2) :
    chartConst (F := F) i = (chartEquiv (F := F) i).toRingHom.comp (algebraMap F _) := by
  ext c
  simp [chartEquiv, chartInv]

lemma chart_comp (i : Fin 2) :
    chart F i ≫ projectiveLineHom F = Spec.map (CommRingCat.ofHom (chartConst i)) := by
  rw [projectiveLineHom, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

lemma chart_comp' (i : Fin 2) :
    chart F i ≫ projectiveLineHom F = Spec.map (chartEquiv (F := F) i).toCommRingCatIso.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap F (MvPolynomial Unit F))) := by
  rw [chart_comp, ← Spec.map_comp, chartConst_eq]
  rfl

instance : GeometricallyReduced (projectiveLineHom F) := by
  rw [geometricallyReduced_iff]
  intro K _ g Y fst snd h
  have hi (i : Fin 2) : GeometricallyReduced (chart F i ≫ projectiveLineHom F) := by
    have : MorphismProperty.RespectsIso @GeometricallyReduced.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    rw [chart_comp']
    exact MorphismProperty.RespectsIso.precomp _ _ _ (geometricallyReduced_polynomial F)
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers (Fin 2) (fun i => pullback (chart F i) fst)
    (fun i => pullback.snd _ _) fun y => by
      obtain ⟨i, z, hz⟩ := exists_chart F (fst y)
      obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback z y hz
      exact ⟨i, w, hw⟩
  have (i : 𝒰.I₀) : IsReduced (𝒰.X i) :=
    (hi i).geometrically_isReduced g _ _ ((IsPullback.of_hasPullback _ _).paste_vert h)
  exact IsReduced.of_openCover (X := Y) 𝒰

/-- The chart `D₊(X₀)` of `ℙ¹_F` as an open subset. -/
noncomputable abbrev chartOpen : (projectiveLine F).Opens :=
  Proj.basicOpen (grading F) (X 0 : MvPolynomial (Fin 2) F)

instance : Nonempty (chartOpen F) := by
  refine ⟨⟨genericPt F, ?_⟩⟩
  show X 0 ∉ (genericPt F).asHomogeneousIdeal
  intro h
  change X 0 ∈ (⊥ : HomogeneousIdeal (grading F)).toIdeal at h
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h
  exact X_ne_zero _ h

/-- On `D₊(X₀)`, the structure map `ℙ¹_F → Spec 𝒜₀` is `𝒜₀ → (F[X₀, X₁]_{X₀})₀`. -/
lemma toSpecZero_appTop_res :
    (Proj.toSpecZero (grading F)).appTop ≫
      (projectiveLine F).presheaf.map (homOfLE (le_top : chartOpen F ≤ ⊤)).op =
    (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (fromZeroRingHom (grading F) _) ≫
      Proj.awayToSection (grading F) (X 0) := by
  have h : (chartOpen F).ι ≫ Proj.toSpecZero (grading F) =
      Proj.basicOpenToSpec (grading F) (X 0) ≫
        Spec.map (CommRingCat.ofHom (fromZeroRingHom (grading F) _)) := by
    rw [← Proj.basicOpenIsoSpec_hom (grading F) (X 0) (X_mem F 0) one_pos,
      ← Proj.awayι_toSpecZero (grading F) (X 0) (X_mem F 0) one_pos,
      ← Proj.basicOpenIsoSpec_inv_ι]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have h2 := congrArg (fun g => g.appTop ≫ (chartOpen F).topIso.hom) h
  simp only [Scheme.Hom.comp_appTop, Category.assoc] at h2
  have e : (Proj.basicOpenToSpec (grading F) (X 0)).appTop = _ :=
    Proj.basicOpenToSpec_app_top (grading F) (X 0)
  rw [e] at h2
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Scheme.ΓSpecIso_naturality_assoc] at h2
  rw [← h2]
  congr 1

/-- The `F`-structure of the function field of `ℙ¹_F`, through `F = Γ(Spec F) → Γ(ℙ¹_F)`. -/
noncomputable def toFunctionField : F →+* (projectiveLine F).functionField :=
  letI : Nonempty (⊤ : (projectiveLine F).Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  ((Scheme.ΓSpecIso (.of F)).inv ≫ (projectiveLineHom F).appTop ≫
    (projectiveLine F).germToFunctionField ⊤).hom

/-- `(F[X₀, X₁]_{X₀})₀ ≅ Γ(D₊(X₀)) → F(ℙ¹)`. -/
noncomputable def chartToFunctionField :
    Away (grading F) (X 0) →+* (projectiveLine F).functionField :=
  (Proj.awayToSection (grading F) (X 0) ≫
    (projectiveLine F).germToFunctionField (chartOpen F)).hom

lemma chartToFunctionField_comp_chartConst :
    (chartToFunctionField F).comp (chartConst 0) = toFunctionField F := by
  let : Nonempty (⊤ : (projectiveLine F).Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  have hres : (projectiveLine F).germToFunctionField ⊤ =
      (projectiveLine F).presheaf.map (homOfLE (le_top : chartOpen F ≤ ⊤)).op ≫
        (projectiveLine F).germToFunctionField (chartOpen F) :=
    ((projectiveLine F).presheaf.germ_res _ _ _).symm
  have key := toSpecZero_appTop_res F
  rw [← Iso.inv_comp_eq] at key
  have : (Scheme.ΓSpecIso (.of F)).inv ≫ (projectiveLineHom F).appTop ≫
      (projectiveLine F).germToFunctionField ⊤ =
      CommRingCat.ofHom (chartConst 0) ≫ Proj.awayToSection (grading F) (X 0) ≫
        (projectiveLine F).germToFunctionField (chartOpen F) := by
    rw [hres, projectiveLineHom, Scheme.Hom.comp_appTop, Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality_assoc]
    try simp only [Category.assoc]
    rw [reassoc_of% key]
    rfl
  ext c
  exact (congrArg (fun g => g.hom c) this).symm

lemma chartToFunctionField_injective : Function.Injective (chartToFunctionField F) := by
  have h1 : Function.Injective (Proj.awayToSection (grading F) (X 0)) := by
    rw [← Proj.basicOpenIsoAway_hom (grading F) (X 0) (X_mem F 0) one_pos]
    exact (Proj.basicOpenIsoAway _ _ (X_mem F 0) one_pos).commRingCatIsoToRingEquiv.injective
  exact (germ_injective_of_isIntegral _ _ _).comp h1

/-- The coordinate function `y = X₁/X₀` of `ℙ¹_F`. -/
noncomputable def coordY : (projectiveLine F).functionField :=
  chartToFunctionField F (chartCoord 0)

lemma aeval_coordY (p : MvPolynomial Unit F) :
    letI := (toFunctionField F).toAlgebra
    aeval (fun _ => coordY F) p = chartToFunctionField F (chartInv 0 p) := by
  let := (toFunctionField F).toAlgebra
  have h : (aeval (fun _ => coordY F) : MvPolynomial Unit F →ₐ[F] _).toRingHom =
      (chartToFunctionField F).comp (chartInv 0) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun _ => ?_)
    · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.comp_apply, chartInv,
        eval₂Hom_C, ← RingHom.comp_apply, chartToFunctionField_comp_chartConst]
      rfl
    · simp [chartInv, coordY]
  exact DFunLike.congr_fun h p

lemma algebraicIndependent_coordY :
    letI := (toFunctionField F).toAlgebra
    AlgebraicIndependent F (fun _ : Unit => coordY F) := by
  let := (toFunctionField F).toAlgebra
  rw [algebraicIndependent_iff_injective_aeval]
  intro p q h
  simp only [aeval_coordY] at h
  exact (chartInv_bijective 0).1 (chartToFunctionField_injective F h)

lemma chartToFunctionField_mem_adjoin (a : Away (grading F) (X 0)) :
    letI := (toFunctionField F).toAlgebra
    chartToFunctionField F a ∈ Algebra.adjoin F (Set.range fun _ : Unit => coordY F) := by
  let := (toFunctionField F).toAlgebra
  obtain ⟨p, rfl⟩ := chartInv_surjective 0 a
  rw [← aeval_coordY, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨p, rfl⟩

/-- Every element of `F(ℙ¹)` is a quotient of two elements of `F[y]`. -/
lemma exists_eq_div (z : (projectiveLine F).functionField) :
    letI := (toFunctionField F).toAlgebra
    ∃ a b, a ∈ Algebra.adjoin F (Set.range fun _ : Unit => coordY F) ∧
      b ∈ Algebra.adjoin F (Set.range fun _ : Unit => coordY F) ∧ b ≠ 0 ∧ z = a / b := by
  let := (toFunctionField F).toAlgebra
  have := functionField_isFractionRing_of_isAffineOpen (projectiveLine F) (chartOpen F)
    (Proj.isAffineOpen_basicOpen (grading F) (X 0) (X_mem F 0) one_pos)
  obtain ⟨a, b, hb, rfl⟩ :=
    IsFractionRing.div_surjective (A := Γ(projectiveLine F, chartOpen F)) z
  let e :=
    (Proj.basicOpenIsoAway (grading F) (X 0) (X_mem F 0) one_pos).commRingCatIsoToRingEquiv
  obtain ⟨a', rfl⟩ := e.surjective a
  obtain ⟨b', rfl⟩ := e.surjective b
  refine ⟨_, _, chartToFunctionField_mem_adjoin F a', chartToFunctionField_mem_adjoin F b', ?_,
    rfl⟩
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb

lemma isTranscendenceBasis_coordY :
    letI := (toFunctionField F).toAlgebra
    IsTranscendenceBasis F (fun _ : Unit => coordY F) := by
  let := (toFunctionField F).toAlgebra
  refine (algebraicIndependent_coordY F).isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun z => ?_⟩
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := exists_eq_div F z
  refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - Polynomial.C ⟨a, ha⟩, fun h => hb0 ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · 1) h
    simpa using congrArg Subtype.val this
  · simp [mul_div_cancel₀ _ hb0]

lemma trdeg_eq_one :
    letI := (toFunctionField F).toAlgebra
    Algebra.trdeg F (projectiveLine F).functionField = 1 := by
  let := (toFunctionField F).toAlgebra
  have h := (isTranscendenceBasis_coordY F).lift_cardinalMk_eq_trdeg
  simpa [eq_comm] using h

/-- The parabola `Φ = X - Y²` in `F[X, Y]`. -/
noncomputable def parabola : MvPolynomial (Fin 2) F := X 0 - X 1 ^ 2

/-- The parabola `X - Y²` is irreducible: under `F[X, Y] ≅ F[Y][X]` it is monic of degree one. -/
lemma irreducible_parabola : Irreducible (parabola F) := by
  rw [← MulEquiv.irreducible_iff (finSuccEquiv F 1)]
  have h1 : (X 1 : MvPolynomial (Fin 2) F) = X (Fin.succ (0 : Fin 1)) := rfl
  have h : finSuccEquiv F 1 (parabola F) = Polynomial.X - Polynomial.C (X 0 ^ 2) := by
    rw [parabola, h1, map_sub, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ, map_pow]
  rw [h]
  exact Polynomial.Monic.irreducible_of_degree_eq_one (Polynomial.degree_X_sub_C _)
    (Polynomial.monic_X_sub_C _)

/-- The projective line `ℙ¹_F ⟶ Spec F` is an algebraic curve: a separated prevariety,
irreducible, with function field of transcendence degree one over `F`. -/
instance isAlgebraicCurve_projectiveLineHom : IsAlgebraicCurve (projectiveLineHom F) where
  irreducibleSpace := inferInstance
  dimension_eq_one := trdeg_eq_one F

/-- The projective line `ℙ¹_F ⟶ Spec F` is a complete curve: its structure morphism is
proper. -/
instance isCompleteCurve_projectiveLineHom : IsCompleteCurve (projectiveLineHom F) where

/-- The projective line `ℙ¹_ℚ = Proj ℚ[X₀, X₁] ⟶ Spec ℚ` is an algebraic curve over `ℚ`
(Milne, Modular functions and modular forms, p. 94).

Catalogue: nt-def-algebraic-curve. -/
theorem curveP1Q_prepWitness : IsAlgebraicCurve (projectiveLineHom ℚ) :=
  isAlgebraicCurve_projectiveLineHom ℚ

/-- The projective line `ℙ¹_ℚ = Proj ℚ[X₀, X₁] ⟶ Spec ℚ` is a complete curve over `ℚ`
(Milne, Modular functions and modular forms, p. 94).

Catalogue: nt-def-complete-curve. -/
theorem completeP1Q_prepWitness : IsCompleteCurve (projectiveLineHom ℚ) :=
  isCompleteCurve_projectiveLineHom ℚ

/-- The plane model `(f, g) = (t², t)` of the rational function field `F(t)` on the parabola
`X = Y²`. -/
noncomputable def parabolaModel : PlaneModel F (RatFunc F) where
  f := RatFunc.X ^ 2
  g := RatFunc.X
  Φ := parabola F
  irreducible := irreducible_parabola F
  aeval_eq_zero := by simp [parabola]
  adjoin_eq_top := by
    rw [eq_top_iff, ← RatFunc.adjoin_X]
    exact IntermediateField.adjoin.mono _ _ _
      (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))
  trdeg_eq_one := by
    have : Algebra.IsAlgebraic (Polynomial F) (RatFunc F) :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors _)
    rw [← trdeg_add_eq F (Polynomial F) (A := RatFunc F), Polynomial.trdeg_of_isDomain,
      trdeg_eq_zero, add_zero]

/-- The plane model of `ℚ(t)` on the parabola `X = Y²`, `(f, g) = (t², t)`: Milne's
realisation of the Riemann sphere (function field `ℂ(t)`) as a plane curve, over `ℚ`
(Milne, Modular functions and modular forms, p. 23).

Catalogue: nt-con-realizing-a-riemann-surface-as-a-possibly-singular-plane-alg. -/
noncomputable def parabolaModelRat_prepWitness : PlaneModel ℚ (RatFunc ℚ) := by
  convert parabolaModel ℚ
  exact Subsingleton.elim _ _

end AlgebraicGeometry.CurvePrep

