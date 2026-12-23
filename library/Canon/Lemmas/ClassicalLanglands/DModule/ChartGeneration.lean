import Canon.Lemmas.ClassicalLanglands.DModule.ChartDimension
import Canon.Lemmas.ClassicalLanglands.DModule.Serre
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GlobalDimension
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ChartCover
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Generation over an affine chart

Let `U` be an affine open with coordinates of a smooth scheme. A property of objects of the
derived category of D-modules that is closed under triangles and retracts, holds of the free
module on `U` and holds of the modules with zero stalks at the points of `U`, holds of every
coherent D-module. So a natural transformation of exact functors which only see `U` is invertible
on coherent modules as soon as it is on the free module on `U`.

## Main results

* `ClassicalLanglands.prop_single_of_isCoherentDModule`
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry LanglandsStatement Opposite
  SheafOfModules Pretriangulated Triangulated DerivedCategory

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing Abelian.hasFiniteBiproducts

/-- A property closed under triangles passes to the target of a map from its kernel, source and
cokernel. -/
theorem prop_single_of_kernel_cokernel {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory.{w} C] (P : ObjectProperty (DerivedCategory C)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] {A B : C} (f : A ⟶ B)
    (hK : P ((singleFunctor C 0).obj (kernel f))) (hA : P ((singleFunctor C 0).obj A))
    (hQ : P ((singleFunctor C 0).obj (cokernel f))) : P ((singleFunctor C 0).obj B) := by
  have h₁ : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
      (by rw [← cancel_mono (Abelian.image.ι f)]; simp)).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
    refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun g hg =>
      ⟨kernel.lift f g ?_, kernel.lift_ι _ _ _⟩)
    rw [← Abelian.image.fac f, ← Category.assoc, hg, zero_comp]
  have h₂ : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _))
      inferInstance inferInstance
  exact P.ext_of_isTriangulatedClosed₂ _ h₂.singleTriangle_distinguished
    (P.ext_of_isTriangulatedClosed₃ _ h₁.singleTriangle_distinguished hK hA) hQ

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

section Cover

variable (U : X.left.Opens) {m : ℕ} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A finite sum of the free sheaf on an open. -/
abbrev sumFreeOn (m : ℕ) : SheafOfModules.{u} (differentialOperatorSheaf X) :=
  ⨁ fun _ : Fin m => freeOn (differentialOperatorSheaf X) U

/-- The generators of a finite sum of the free sheaf. -/
def sumFreeGenerator (i : Fin m) : sectionsModule X (sumFreeOn U m) U :=
  sectionsMapLinear (biproduct.ι (fun _ : Fin m => freeOn (differentialOperatorSheaf X) U) i) U
    (freeOnSection _ U)

/-- The map out of a finite sum of the free sheaf given by sections. -/
def sumFreeDesc (s : Fin m → sectionsModule X M U) : sumFreeOn U m ⟶ M :=
  biproduct.desc fun i => sectionHom U (s i)

omit [CharZero k] in
theorem sumFreeDesc_generator (s : Fin m → sectionsModule X M U) (i : Fin m) :
    sectionsMapLinear (sumFreeDesc U s) U (sumFreeGenerator U i) = s i := by
  refine (congrArg (fun f : freeOn _ U ⟶ M => sectionsMapLinear f U (freeOnSection _ U))
    (biproduct.ι_desc (fun i => sectionHom U (s i)) i)).trans ?_
  exact sectionHom_app U (s i)

omit [CharZero k] in
theorem surjective_sumFreeDesc (s : Fin m → sectionsModule X M U)
    (hs : Submodule.span (differentialOperatorsOn X U) (Set.range s) = ⊤) :
    Function.Surjective (sectionsMapLinear (sumFreeDesc U s) U) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨_, sumFreeDesc_generator U s i⟩

omit [CharZero k] in
theorem surjective_toSpanSingleton_freeOnSection :
    Function.Surjective (LinearMap.toSpanSingleton (differentialOperatorsOn X U)
      (sectionsModule X (freeOn (differentialOperatorSheaf X) U) U) (freeOnSection _ U)) :=
  (bijective_smul_freeOnSection (R := differentialOperatorSheaf X) U).2

omit [CharZero k] in
theorem span_sumFreeGenerator :
    Submodule.span (differentialOperatorsOn X U)
      (Set.range (sumFreeGenerator U : Fin m → sectionsModule X (sumFreeOn U m) U)) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  rw [sectionsMapLinear_biproduct_total _ U y]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨a, ha⟩ := surjective_toSpanSingleton_freeOnSection U
    (sectionsMapLinear (biproduct.π _ i) U y)
  rw [← ha, LinearMap.toSpanSingleton_apply, LinearMap.map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

omit [CharZero k] in
theorem finite_sections_sumFreeOn :
    Module.Finite (differentialOperatorsOn X U) (sectionsModule X (sumFreeOn U m) U) :=
  ⟨⟨(Set.finite_range (sumFreeGenerator U)).toFinset, by
    rw [Set.Finite.coe_toFinset, span_sumFreeGenerator]⟩⟩

theorem isLocalizingOn_sumFreeOn [Smooth X.hom] (hU : IsAffineOpen U) :
    ((forgetAction X).obj (sumFreeOn U m)).IsLocalizingOn U :=
  isLocalizingOn_biproduct U _ fun _ => isLocalizingOn_freeOn U hU

omit [CharZero k] in
theorem projective_sectionsAt_sumFreeOn : Projective ((sectionsAt U).obj (sumFreeOn U m)) := by
  have h : ∀ i : Fin m, Projective (((sectionsAt U).obj ∘
      fun _ : Fin m => freeOn (differentialOperatorSheaf X) U) i) :=
    fun _ => projective_sectionsAt_freeOn (X := X) U
  refine Projective.of_iso ((sectionsAt U).mapBiproduct _).symm
    ⟨fun f e _ => ⟨biproduct.desc fun i => Projective.factorThru (biproduct.ι _ i ≫ f) e, ?_⟩⟩
  exact biproduct.hom_ext' _ _ fun i => by rw [biproduct.ι_desc_assoc, Projective.factorThru_comp]

end Cover

variable {U : X.left.Opens}

omit [CharZero k] in
/-- A module localising on `U` with no sections there has zero stalks at its points. -/
theorem isZero_stalkAb_of_subsingleton (hU : IsAffineOpen U)
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hN : ((forgetAction X).obj N).IsLocalizingOn U) [Subsingleton (sectionsModule X N U)]
    {x : X.left} (hx : x ∈ U) : IsZero ((stalkAb (differentialOperatorSheaf X) x).obj N) := by
  rw [IsZero.iff_id_eq_zero]
  have := epi_stalkAb_of_surjective U hU (p := (0 : N ⟶ N)) hN
    (fun y => ⟨y, Subsingleton.elim _ _⟩) hx
  rw [← cancel_epi ((stalkAb (differentialOperatorSheaf X) x).map (0 : N ⟶ N))]
  simp

omit [CharZero k] in
/-- The image of a split endomorphism of sections, as a summand of the sum of the free sheaf. -/
theorem sumFreeDesc_idem {m : ℕ} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (p : sumFreeOn U m ⟶ M)
    (σ : sectionsModule X M U →ₗ[differentialOperatorsOn X U] sectionsModule X (sumFreeOn U m) U)
    (hσ : ∀ y, sectionsMapLinear p U (σ y) = y) :
    let E := sumFreeDesc U fun i => σ (sectionsMapLinear p U (sumFreeGenerator U i))
    (∀ y, sectionsMapLinear E U y = σ (sectionsMapLinear p U y)) ∧ E ≫ E = E := by
  intro E
  have hE : sectionsMapLinear E U = σ.comp (sectionsMapLinear p U) :=
    LinearMap.ext_on_range (span_sumFreeGenerator U) fun i => sumFreeDesc_generator U _ i
  refine ⟨fun y => LinearMap.congr_fun hE y, biproduct.hom_ext' _ _ fun i => ?_⟩
  rw [← Category.assoc]
  simp only [E, sumFreeDesc, biproduct.ι_desc, sectionHom_comp]
  exact congrArg (sectionHom U) ((LinearMap.congr_fun hE _).trans (congrArg σ (hσ _)))

omit [CharZero k] in
/-- A lift fixed by an endomorphism which factors through the map has no sections in its kernel. -/
theorem eq_zero_of_map_fixed {A F M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {ι : A ⟶ F} (hι : Function.Injective (sectionsMapLinear ι U)) (p : F ⟶ M)
    (σ : sectionsModule X M U →ₗ[differentialOperatorsOn X U] sectionsModule X F U) (E : F ⟶ F)
    (hE : ∀ y, sectionsMapLinear E U y = σ (sectionsMapLinear p U y)) (hιE : ι ≫ E = ι)
    (y : sectionsModule X A U) (h : sectionsMapLinear (ι ≫ p) U y = 0) : y = 0 := by
  refine hι ?_
  have hy : sectionsMapLinear E U (sectionsMapLinear ι U y) = sectionsMapLinear ι U y :=
    congrArg (fun f : A ⟶ F => sectionsMapLinear f U y) hιE
  exact ((hy.symm.trans (hE _)).trans ((congrArg σ h).trans (map_zero σ))).trans
    (map_zero (sectionsMapLinear ι U)).symm

omit [CharZero k] in
/-- The kernel of a map injective on sections has no sections. -/
theorem subsingleton_sections_kernel {A B : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (q : A ⟶ B) (h : ∀ y, sectionsMapLinear q U y = 0 → y = 0) :
    Subsingleton (sectionsModule X (kernel q) U) :=
  subsingleton_of_forall_eq 0 fun z => injective_sectionsMapLinear_kernel_ι q U
    ((h _ (sectionsMapLinear_kernel_condition q U z)).trans (map_zero _).symm)

section Summand

variable [Smooth X.hom]

/-- A chart module with projective sections is the image, bijectively on sections, of a summand
of a finite sum of the free sheaf. -/
theorem exists_summand_of_projective (hU : IsAffineOpen U)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsChartModule U M)
    [Projective ((sectionsAt U).obj M)] :
    ∃ (m : ℕ) (A : SheafOfModules.{u} (differentialOperatorSheaf X)) (q : A ⟶ M),
      Nonempty (Retract A (sumFreeOn U m)) ∧ ((forgetAction X).obj A).IsLocalizingOn U ∧
        Function.Surjective (sectionsMapLinear q U) ∧
          ∀ y, sectionsMapLinear q U y = 0 → y = 0 := by
  have : Module.Finite (differentialOperatorsOn X U) (sectionsModule X M U) := hM.2
  obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := differentialOperatorsOn X U)
    (M := sectionsModule X M U)
  let p := sumFreeDesc U s
  have hp : Function.Surjective (sectionsMapLinear p U) := surjective_sumFreeDesc U s hs
  have : Epi ((sectionsAt U).map p) := (ModuleCat.epi_iff_surjective _).2 hp
  let σ : sectionsModule X M U →ₗ[differentialOperatorsOn X U]
      sectionsModule X (sumFreeOn U m) U :=
    (Projective.factorThru (𝟙 _) ((sectionsAt U).map p)).hom
  have hσ : ∀ y, sectionsMapLinear p U (σ y) = y := fun y =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (Projective.factorThru_comp (𝟙 _) ((sectionsAt U).map p))) y
  obtain ⟨hE, hEE⟩ := sumFreeDesc_idem p σ hσ
  generalize sumFreeDesc U (fun i => σ (sectionsMapLinear p U (sumFreeGenerator U i))) = E
    at hE hEE
  -- the summand of the free sum lifting the sections of `M`
  let ι := kernel.ι (𝟙 (sumFreeOn U m) - E)
  let π : sumFreeOn U m ⟶ kernel (𝟙 (sumFreeOn U m) - E) := kernel.lift _ E (by
    rw [Preadditive.comp_sub, Category.comp_id, hEE, sub_self])
  have hιE : ι ≫ E = ι := by
    have h := kernel.condition (𝟙 (sumFreeOn U m) - E)
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h
    exact h.symm
  refine ⟨m, _, ι ≫ p, ⟨⟨ι, π, ?_⟩⟩,
    isLocalizingOn_kernel U (isLocalizingOn_sumFreeOn U hU) (isLocalizingOn_sumFreeOn U hU),
    fun y => ?_, eq_zero_of_map_fixed (injective_sectionsMapLinear_kernel_ι
      (𝟙 (sumFreeOn U m) - E) U) p σ E hE hιE⟩
  · rw [← cancel_mono ι, Category.assoc, kernel.lift_ι, Category.id_comp, hιE]
  · refine ⟨sectionsMapLinear π U (σ y), ?_⟩
    have h := congrArg (fun f : sumFreeOn U m ⟶ sumFreeOn U m => sectionsMapLinear f U (σ y))
      (show π ≫ ι = E from kernel.lift_ι _ _ _)
    refine (congrArg (sectionsMapLinear p U) (h.trans (hE _))).trans ?_
    rw [hσ, hσ]

end Summand

section Dimension

/-- Finite global dimension over a ring of the category of rings that is the ring of the frame. -/
theorem hasProjectiveDimensionLT_of_eq {R D : Type u} [CommRing R] [Ring D] {n : ℕ}
    {Φ : DifferentialFrame R D n} [IsNoetherianRing R] [Algebra k R] [Algebra.FiniteType k R]
    (hΦ : Φ.IsCoordinate k)
    (hreg : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      IsRegularLocalRing (Localization.AtPrime P))
    (hdim : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) R ⧸ P) = (n + n : ℕ))
    {R' : RingCat.{u}} (h : R' = RingCat.of D) (M : ModuleCat.{u} R') (hM : Module.Finite R' M) :
    HasProjectiveDimensionLT M (n + 2) := by
  subst h
  exact Φ.hasProjectiveDimensionLT hΦ hreg hdim M

/-- The sections of a chart module over an affine open with `n` coordinates have projective
dimension at most `n + 1`. -/
theorem hasProjectiveDimensionLT_sectionsAt [Smooth X.hom] (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsChartModule U M) :
    HasProjectiveDimensionLT ((sectionsAt U).obj M) (n + 2) := by
  have := smooth_sections (k := k) hU
  have := finiteType_sections (X := X) hU
  have := isNoetherianRing_sections (X := X) hU
  have : IsRegularRing Γ(X.left, U) := (Algebra.smooth_iff_isRegularRing k _).1 inferInstance
  exact hasProjectiveDimensionLT_of_eq (Φ := differentialFrameOn X hU c)
    (isCoordinate_differentialFrameOn hU c) (fun Q _ => inferInstance)
    (fun Q _ => c.height_add_ringKrullDim_quotient_mvPolynomial Q) rfl _ hM.2

end Dimension

section Property

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))))
  [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
  (hnull : ∀ N, (∀ x ∈ U, IsZero ((stalkAb (differentialOperatorSheaf X) x).obj N)) →
    P ((singleFunctor _ 0).obj N))

include hnull in
omit [CharZero k] in
/-- Where a property holds of the modules with zero stalks on `U`, it passes from the source to
the target of a map onto on those stalks whose kernel has the property. -/
theorem prop_single_of_epi_stalkAb
    {A B : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : A ⟶ B)
    (hA : P ((singleFunctor _ 0).obj A)) (hK : P ((singleFunctor _ 0).obj (kernel f)))
    (hf : ∀ x ∈ U, Epi ((stalkAb (differentialOperatorSheaf X) x).map f)) :
    P ((singleFunctor _ 0).obj B) := by
  refine prop_single_of_kernel_cokernel P f hK hA (hnull _ fun x hx => ?_)
  have := hf x hx
  exact (isZero_cokernel_of_epi ((stalkAb (differentialOperatorSheaf X) x).map f)).of_iso
    (PreservesCokernel.iso (stalkAb (differentialOperatorSheaf X) x) f)

variable (hgen : P ((singleFunctor _ 0).obj (freeOn (differentialOperatorSheaf X) U)))

include hgen in
omit [CharZero k] in
/-- A property of the free module on `U` closed under triangles holds of its finite sums. -/
theorem prop_single_sumFreeOn (m : ℕ) : P ((singleFunctor _ 0).obj (sumFreeOn U m)) :=
  P.prop_of_iso (((singleFunctor _ 0).mapBiproduct _).trans (biproduct.isoProduct _)).symm
    (P.prop_product fun _ => hgen)

variable [P.IsStableUnderRetracts] [Smooth X.hom] (hU : IsAffineOpen U)

include hgen hnull hU in
/-- Chart modules with projective sections. -/
theorem prop_single_of_projective {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsChartModule U M) [Projective ((sectionsAt U).obj M)] :
    P ((singleFunctor _ 0).obj M) := by
  obtain ⟨m, A, q, ⟨r⟩, hA, hsurj, hinj⟩ := exists_summand_of_projective hU hM
  refine prop_single_of_epi_stalkAb P hnull q
    (P.prop_of_retract (r.map (singleFunctor _ 0)) (prop_single_sumFreeOn P hgen m))
    (hnull _ fun x hx => ?_) fun x hx => epi_stalkAb_of_surjective U hU hM.1 hsurj hx
  have := subsingleton_sections_kernel (U := U) q hinj
  exact isZero_stalkAb_of_subsingleton hU (isLocalizingOn_kernel U hA hM.1) hx

include hgen hnull hU in
/-- The dévissage: chart modules of finite projective dimension over the sections. -/
theorem prop_single_of_isChartModule [IsNoetherianRing (differentialOperatorsOn X U)] (d : ℕ) :
    ∀ M, IsChartModule U M → HasProjectiveDimensionLT ((sectionsAt U).obj M) (d + 1) →
      P ((singleFunctor _ 0).obj M) := by
  induction d with
  | zero => exact fun M hM _ => prop_single_of_projective P hnull hgen hU hM
  | succ d ih =>
    intro M hM hd
    have : Module.Finite (differentialOperatorsOn X U) (sectionsModule X M U) := hM.2
    obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := differentialOperatorsOn X U)
      (M := sectionsModule X M U)
    let p := sumFreeDesc U s
    have hp : Function.Surjective (sectionsMapLinear p U) := surjective_sumFreeDesc U s hs
    have := finite_sections_sumFreeOn (X := X) U (m := m)
    have : _root_.IsNoetherian (differentialOperatorsOn X U)
        (sectionsModule X (sumFreeOn U m) U) := isNoetherian_of_isNoetherianRing_of_finite _ _
    have hK : IsChartModule U (kernel p) :=
      ⟨isLocalizingOn_kernel U (isLocalizingOn_sumFreeOn U hU) hM.1,
        Module.Finite.of_injective (sectionsMapLinear (kernel.ι p) U)
          (injective_sectionsMapLinear_kernel_ι p U)⟩
    have hS : ((ShortComplex.mk (kernel.ι p) p (kernel.condition p)).map
        (sectionsAt U)).ShortExact := ShortComplex.ShortExact.mk'
      ((ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)).map_of_mono_of_preservesKernel
        (sectionsAt U) inferInstance inferInstance)
      ((ModuleCat.mono_iff_injective _).2 (injective_sectionsMapLinear_kernel_ι p U))
      ((ModuleCat.epi_iff_surjective _).2 hp)
    exact prop_single_of_epi_stalkAb P hnull p (prop_single_sumFreeOn P hgen m)
      (ih _ hK ((hS.hasProjectiveDimensionLT_X₃_iff d
        (projective_sectionsAt_sumFreeOn U)).1 hd))
      fun x hx => epi_stalkAb_of_surjective U hU hM.1 hp hx

include hgen hnull hU in
/-- **Generation by the free module of a chart.** A property closed under triangles and retracts
that holds of the free module on an affine open with coordinates and of the modules vanishing on
it holds of every coherent D-module. -/
theorem prop_single_of_isCoherentDModule {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsCoherentDModule M) :
    P ((singleFunctor _ 0).obj M) := by
  have := smooth_sections (k := k) hU
  have := isNoetherianRing_sections (X := X) hU
  have : IsNoetherianRing (differentialOperatorsOn X U) :=
    isNoetherianRing_differentialOperatorsOn U hU c
  have hM' := isChartModule_of_isCoherentDModule U hU hM
  exact prop_single_of_isChartModule P hnull hgen hU (n + 1) M hM'
    (hasProjectiveDimensionLT_sectionsAt hU c hM')

end Property

end ClassicalLanglands
