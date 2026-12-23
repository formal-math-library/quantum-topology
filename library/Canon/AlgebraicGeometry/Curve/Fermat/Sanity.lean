import Canon.AlgebraicGeometry.Curve.Fermat
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Polynomial

universe u

open MvPolynomial CategoryTheory AlgebraicGeometry

namespace AffinePlaneCurve

/-- An integer point `a ∈ ℤ²` lies on the curve `F = 0` over `ℚ` if and only if `F(a) = 0`. -/
theorem ofInt_mem_points_iff (F : MvPolynomial (Fin 2) ℤ) (hF : F ≠ 0) (a : Fin 2 → ℤ) :
    (fun i ↦ (a i : ℚ)) ∈ (ofInt F hF).points ℚ ↔ eval a F = 0 := by
  have key : ∀ G : MvPolynomial (Fin 2) ℤ,
      aeval (fun i ↦ (a i : ℚ)) (G.map (Int.castRingHom ℚ)) = ((eval a G : ℤ) : ℚ) := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp only [map_add, hp, hq, Int.cast_add]
    | mul_X p n hp => simp only [map_mul, hp, map_X, aeval_X, eval_X, Int.cast_mul]
  show aeval (fun i ↦ (a i : ℚ)) (F.map (Int.castRingHom ℚ)) = 0 ↔ _
  rw [key]
  exact Int.cast_eq_zero

/-- The line `X − 2 = 0` over `ℚ`, defined over `ℤ`. -/
noncomputable def lineXTwo : AffinePlaneCurve ℚ :=
  ofInt (X 0 - C 2) fun h ↦ by
    have := congrArg (eval ![0, 0]) h
    simp at this

/-- On the line `X − 2 = 0`, the point `(2, 5)` lies on the curve and `(5, 2)` does not. -/
theorem lineXTwo_points :
    ![(2 : ℚ), 5] ∈ lineXTwo.points ℚ ∧ ![(5 : ℚ), 2] ∉ lineXTwo.points ℚ := by
  norm_num [lineXTwo, ofInt, points]

variable {k : Type u} [Field k]

/-- The prime of `k[C]` of a `k`-rational point `x` of `C`: the kernel of evaluation at `x`. -/
noncomputable def ratPoint (C : AffinePlaneCurve k) (x : Fin 2 → k) (hx : aeval x C.eqn = 0) :
    PrimeSpectrum C.coordinateRing :=
  ⟨RingHom.ker (Ideal.Quotient.lift _ (aeval x).toRingHom fun a ha ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, hx, zero_mul]),
    RingHom.ker_isPrime _⟩

/-- A `k`-rational point `x` of `C` lies in `C^ns` if and only if it is not a singular point of
`C`, i.e. if and only if `∂f/∂X` and `∂f/∂Y` do not both vanish at `x`. -/
theorem ratPoint_mem_nonsingularLocus_iff (C : AffinePlaneCurve k) (x : Fin 2 → k)
    (hx : aeval x C.eqn = 0) :
    C.ratPoint x hx ∈ C.nonsingularLocus ↔ ¬ C.IsSingularPoint x := by
  change (Ideal.Quotient.mk _ (pderiv 0 C.eqn) ∉ (C.ratPoint x hx).asIdeal ∨
    Ideal.Quotient.mk _ (pderiv 1 C.eqn) ∉ (C.ratPoint x hx).asIdeal) ↔ _
  simp only [ratPoint, RingHom.mem_ker, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, IsSingularPoint, Fin.forall_fin_two]
  tauto

/-- The line `Y = 0`. -/
noncomputable def lineY : AffinePlaneCurve k := ⟨X 1, X_ne_zero _⟩

/-- The node `XY = 0`. -/
noncomputable def node : AffinePlaneCurve k := ⟨X 0 * X 1, mul_ne_zero (X_ne_zero _) (X_ne_zero _)⟩

/-- The origin lies in `C^ns` for the line `Y = 0`, where `∂f/∂X = 0` and `∂f/∂Y = 1`. -/
theorem origin_mem_nonsingularLocus_lineY :
    (lineY (k := k)).ratPoint 0 (by simp [lineY]) ∈ (lineY (k := k)).nonsingularLocus := by
  rw [ratPoint_mem_nonsingularLocus_iff]
  simp [IsSingularPoint, lineY, Fin.forall_fin_two]

/-- The origin, the crossing point of the node `XY = 0`, is not in `C^ns`. The point `(1, 0)`
is in `C^ns`. -/
theorem nonsingularLocus_node :
    (node (k := k)).ratPoint 0 (by simp [node]) ∉ (node (k := k)).nonsingularLocus ∧
      (node (k := k)).ratPoint ![1, 0] (by simp [node]) ∈ (node (k := k)).nonsingularLocus := by
  rw [ratPoint_mem_nonsingularLocus_iff, ratPoint_mem_nonsingularLocus_iff]
  simp [IsSingularPoint, node, Fin.forall_fin_two]

/-- A square `g² = 0` has empty `C^ns`: both partial derivatives `2g ∂g` are nilpotent modulo
`g²`, so neither basic open contains a prime. For `g = X` this is the double line `X² = 0`. -/
theorem nonsingularLocus_sq_eq_bot (g : MvPolynomial (Fin 2) k) (hg : g ≠ 0) :
    (⟨g ^ 2, pow_ne_zero _ hg⟩ : AffinePlaneCurve k).nonsingularLocus = ⊥ := by
  have key : ∀ i, Ideal.Quotient.mk (Ideal.span {g ^ 2}) (pderiv i (g ^ 2)) ^ 2 = 0 := by
    intro i
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨4 * pderiv i g ^ 2, by rw [Derivation.leibniz_pow]; simp; ring⟩
  change PrimeSpectrum.basicOpen _ ⊔ PrimeSpectrum.basicOpen _ = ⊥
  rw [(PrimeSpectrum.basicOpen_eq_bot_iff _).mpr ⟨2, key 0⟩,
    (PrimeSpectrum.basicOpen_eq_bot_iff _).mpr ⟨2, key 1⟩, sup_bot_eq]

/-- The curve `1 = 0`: a nonzero constant, with no points. -/
noncomputable def constOne : AffinePlaneCurve k := ⟨1, one_ne_zero⟩

/-- The curve given by the constant `1` has no complete regular model, since `1 ≠ 0` in `k(C̄)`. -/
theorem isEmpty_completeRegularModel_constOne :
    IsEmpty (CompleteRegularModel (constOne (k := k))) := by
  refine ⟨fun M ↦ ?_⟩
  have h := M.aeval_eq_zero
  simp only [constOne, map_one] at h
  exact one_ne_zero h

/-- The line `X = 0`. -/
noncomputable def lineX : AffinePlaneCurve k := ⟨X 0, X_ne_zero _⟩

/-- On a model of the line `X = 0`, the coordinate function `x` is zero. -/
theorem CompleteRegularModel.x_eq_zero_lineX (M : CompleteRegularModel (lineX (k := k))) :
    M.x = 0 := by
  have h := M.aeval_eq_zero
  simpa [lineX] using h

/-- On a model of the line `X = 0`, the function field is generated by `y` alone:
`k(C̄) = k(y)`. -/
theorem CompleteRegularModel.adjoin_y_eq_top_lineX (M : CompleteRegularModel (lineX (k := k))) :
    letI : Nonempty (⊤ : M.X.Opens) := ⟨⟨Classical.arbitrary M.X, trivial⟩⟩
    letI : Algebra k M.X.functionField :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ M.toSpec.appTop ≫ M.X.germToFunctionField ⊤).hom.toAlgebra
    IntermediateField.adjoin k {M.y} = ⊤ := by
  let : Nonempty (⊤ : M.X.Opens) := ⟨⟨Classical.arbitrary M.X, trivial⟩⟩
  let : Algebra k M.X.functionField :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ M.toSpec.appTop ≫ M.X.germToFunctionField ⊤).hom.toAlgebra
  have hx := M.x_eq_zero_lineX
  have h := M.adjoin_eq_top
  rw [eq_top_iff, ← h, IntermediateField.adjoin_le_iff]
  rintro _ (rfl | rfl)
  · rw [hx]; exact IntermediateField.zero_mem _
  · exact IntermediateField.subset_adjoin k {M.y} (Set.mem_singleton _)

/-- The structure morphism of a complete regular model is proper (Milne's ⸢complete⸣). -/
theorem CompleteRegularModel.isProper_toSpec {C : AffinePlaneCurve k}
    (M : CompleteRegularModel C) : IsProper M.toSpec := by
  have := M.isCompleteCurve
  constructor

section ProjectiveLinePrep

open Limits HomogeneousLocalization
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectiveLinePrep

variable (F : Type u) [Field F]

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

instance (i : Fin 2) : IsRegularRing (Away (grading F) (X i)) :=
  IsRegularRing.of_ringEquiv (chartEquiv i)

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

/-- Every local ring of `ℙ¹_F` is a localisation of some `(F[X₀, X₁]_{X_i})₀ ≅ F[t]` at a prime. -/
lemma exists_stalk_equiv (x : projectiveLine F) : ∃ (i : Fin 2)
    (y : Spec (.of (Away (grading F) (X i)))),
    letI := y.isPrime
    Nonempty ((projectiveLine F).presheaf.stalk x ≃+* Localization.AtPrime y.asIdeal) := by
  obtain ⟨i, y, rfl⟩ := exists_chart F x
  have e := asIso ((chart F i).stalkMap y)
  exact ⟨i, y, ⟨e.commRingCatIsoToRingEquiv.trans (Spec.stalkIso _ y).commRingCatIsoToRingEquiv⟩⟩

/-- Every local ring of `ℙ¹_F` is regular. -/
lemma isRegularLocalRing_stalk (x : projectiveLine F) :
    IsRegularLocalRing ((projectiveLine F).presheaf.stalk x) := by
  obtain ⟨i, y, ⟨e⟩⟩ := exists_stalk_equiv F x
  have := y.isPrime
  exact IsRegularLocalRing.of_ringEquiv e.symm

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
    GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap F (MvPolynomial Unit F)))) := by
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
  (Proj.awayToSection (grading F) (X 0) ≫ (projectiveLine F).germToFunctionField (chartOpen F)).hom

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
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Γ(projectiveLine F, chartOpen F)) z
  let e := (Proj.basicOpenIsoAway (grading F) (X 0) (X_mem F 0) one_pos).commRingCatIsoToRingEquiv
  obtain ⟨a', rfl⟩ := e.surjective a
  obtain ⟨b', rfl⟩ := e.surjective b
  refine ⟨_, _, chartToFunctionField_mem_adjoin F a', chartToFunctionField_mem_adjoin F b', ?_, rfl⟩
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

lemma adjoin_coordY_eq_top :
    letI := (toFunctionField F).toAlgebra
    IntermediateField.adjoin F {(0 : (projectiveLine F).functionField), coordY F} = ⊤ := by
  let := (toFunctionField F).toAlgebra
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨a, b, ha, hb, -, rfl⟩ := exists_eq_div F z
  have hle : Algebra.adjoin F (Set.range fun _ : Unit => coordY F) ≤
      (IntermediateField.adjoin F
        {(0 : (projectiveLine F).functionField), coordY F}).toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨_, rfl⟩
    exact IntermediateField.subset_adjoin F _ (Set.mem_insert_of_mem _ rfl)
  exact div_mem (hle ha) (hle hb)

instance : IsCompleteCurve (projectiveLineHom F) where
  irreducibleSpace := inferInstance
  dimension_eq_one := trdeg_eq_one F

instance : IsRegularVariety (projectiveLineHom F) where
  isRegularLocalRing_stalk := isRegularLocalRing_stalk F

end ProjectiveLinePrep

/-- The projective line `ℙ¹_F = Proj F[X₀, X₁]`, with coordinate functions `x = 0` and
`y = X₁/X₀`, is a complete regular model of the line `X = 0` over any field `F`.
Catalogue: nt-con-the-complete-regular-curve-c-with-coordinate-functions-x-y. -/
noncomputable def projectiveLineModel_prep {F : Type u} [Field F] :
    CompleteRegularModel (lineX (k := F)) where
  X := ProjectiveLinePrep.projectiveLine F
  toSpec := ProjectiveLinePrep.projectiveLineHom F
  isCompleteCurve := inferInstance
  isRegularVariety := inferInstance
  x := 0
  y := ProjectiveLinePrep.coordY F
  aeval_eq_zero := by simp [lineX]
  adjoin_eq_top := ProjectiveLinePrep.adjoin_coordY_eq_top F

/-- The projective line `ℙ¹_ℚ` with `x = 0`, `y = X₁/X₀`: a complete regular model of the line
`X = 0` over `ℚ` (Milne, Modular functions and modular forms, p. 95). It is a genuine curve:
`ℚ(ℙ¹) = ℚ(y)` has transcendence degree one and `ℙ¹_ℚ` is proper and regular.
Catalogue: nt-con-the-complete-regular-curve-c-with-coordinate-functions-x-y. -/
noncomputable def projectiveLineRat_prepWitness : CompleteRegularModel (lineX (k := ℚ)) :=
  projectiveLineModel_prep

end ProjectiveLinePrep

end AffinePlaneCurve
