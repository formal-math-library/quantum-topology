import Canon.ClassicalLanglands.AffineDeRham
import Canon.ClassicalLanglands.AffineDModule.Sanity
import Canon.ClassicalLanglands.ExponentialDModule.Sanity
import Canon.ClassicalLanglands.Hypercohomology.Sanity
import Canon.Lemmas.ClassicalLanglands.Exponential.DeRhamVanishing
import Canon.Lemmas.ClassicalLanglands.Exponential.Polynomial
import Canon.Lemmas.FurtherNotions.LanglandsTests.AffineSpaceCohomology
import Canon.Lemmas.FurtherNotions.LanglandsTests.PuncturedLine

/-!
# Tests for the de Rham complex of an affine D-module
-/

noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AffineDModule

open MvPolynomial (pderiv)

section

variable {k : Type u} [CommRing k] {σ : Type} [Fintype σ]

attribute [local instance] functionsModule functions_isScalarTower forms_isScalarTower

/-- A cochain as an alternating form on constant vector fields. -/
def toForm {M : ModuleCat.{u} (WeylAlgebra k σ)} {p : ℕ} (ω : (deRhamComplex M).X p) :
    (σ → k) [⋀^Fin p]→ₗ[k] functions M := ω

/-- The differential of the complex is the de Rham differential. -/
theorem deRhamComplex_d (M : ModuleCat.{u} (WeylAlgebra k σ)) (p : ℕ) (ω : forms M p) :
    toForm (((deRhamComplex M).d p (p + 1)).hom ω) = deRhamDifferential M p ω :=
by
  unfold deRhamComplex
  simp only [CochainComplex.of_d]
  rfl

/-- The differential of a function `f` of the structure sheaf is `v ↦ ∑ v_i ∂_i f`. -/
theorem deRhamComplex_d_zero (f : MvPolynomial σ k) (v : Fin 1 → σ → k) :
    toForm (((deRhamComplex (structureSheaf k σ)).d 0 1).hom
        (AlternatingMap.constOfIsEmpty k (σ → k) (Fin 0) (toFunctions (toStructureSheaf f)))) v =
      toFunctions (toStructureSheaf (∑ i, v 0 i • pderiv i f)) := by
  rw [deRhamComplex_d, deRhamDifferential_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, AlternatingMap.constOfIsEmpty_apply, nabla_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (map_sum (AddMonoidHom.mk'
    (fun q : MvPolynomial σ k => toFunctions (toStructureSheaf q)) fun _ _ => rfl) _ _).symm
  show algebraMap k (MvPolynomial σ k) (v 0 i) •
      toFunctions ((WeylAlgebra.D i : WeylAlgebra k σ) • toStructureSheaf f) = _
  rw [structureSheaf_D_smul, MvPolynomial.smul_eq_C_mul]
  exact structureSheaf_ofPolynomial_smul _ _

/-- The differential of a one-form `ω` is `(v, w) ↦ ∇_v ω(w) - ∇_w ω(v)`. -/
theorem deRhamComplex_d_one (M : ModuleCat.{u} (WeylAlgebra k σ)) (ω : forms M 1) (v w : σ → k) :
    toForm (((deRhamComplex M).d 1 2).hom ω) ![v, w] = nabla M v (ω ![w]) - nabla M w (ω ![v]) := by
  rw [deRhamComplex_d, deRhamDifferential_apply, Fin.sum_univ_two]
  have e0 : (0 : Fin 2).removeNth ![v, w] = ![w] := by ext j; fin_cases j; rfl
  have e1 : (1 : Fin 2).removeNth ![v, w] = ![v] := by ext j; fin_cases j; rfl
  simp [e0, e1, sub_eq_add_neg]

/-- The de Rham complex stops at the dimension. -/
theorem deRhamComplex_subsingleton {K : Type u} [Field K]
    (M : ModuleCat.{u} (WeylAlgebra K σ)) (p : ℕ) (hp : Fintype.card σ < p) :
    Subsingleton ((deRhamComplex M).X p) := by
  refine ⟨fun a b => AlternatingMap.ext fun v => ?_⟩
  have h : ¬ LinearIndependent K v := fun h => by
    have := h.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at this
    omega
  exact ((a : (σ → K) [⋀^Fin p]→ₗ[K] functions M).map_linearDependent v h).trans
    ((b : (σ → K) [⋀^Fin p]→ₗ[K] functions M).map_linearDependent v h).symm

/-- In degrees `p ≥ 0` the complex of sheaves consists of the sheaves of `p`-forms, and in negative
degrees it is zero. -/
theorem deRhamSheafComplex_X (M : ModuleCat.{u} (WeylAlgebra k σ)) (p : ℕ) :
    Nonempty ((deRhamSheafComplex M).X (p : ℤ) ≅ FirstOrder.moduleSheaf k (forms M p)) ∧
      ∀ n : ℤ, n < 0 → Limits.IsZero ((deRhamSheafComplex M).X n) :=
  ⟨⟨HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat rfl⟩, fun n hn =>
    HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat n fun i (hi : (i : ℤ) = n) =>
      by omega⟩

/-- The differential of the complex of sheaves is, up to the identifications of its terms with
the sheaves of forms, the extension of the de Rham differential. -/
theorem deRhamSheafComplex_d (M : ModuleCat.{u} (WeylAlgebra k σ)) (p : ℕ) :
    ∃ (e : (deRhamSheafComplex M).X (p : ℤ) ≅ FirstOrder.moduleSheaf k (forms M p))
      (e' : (deRhamSheafComplex M).X ((p + 1 : ℕ) : ℤ) ≅
        FirstOrder.moduleSheaf k (forms M (p + 1))),
      (deRhamSheafComplex M).d (p : ℤ) ((p + 1 : ℕ) : ℤ) =
        e.hom ≫ FirstOrder.sheafMap (deRhamDifferential M p)
          (isFirstOrder_deRhamDifferential M p) ≫ e'.inv :=
  ⟨HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat rfl,
    HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat rfl,
    (HomologicalComplex.extend_d_eq _ ComplexShape.embeddingUpNat rfl rfl).trans (by
      simp only [CochainComplex.of_d]; rfl)⟩

open AlgebraicGeometry AlgebraicGeometry.StructureSheaf in
/-- On the sections coming from global ones the extended differential is the differential of the
complex of global sections. -/
theorem sheafMap_toOpen (M : ModuleCat.{u} (WeylAlgebra k σ)) (p : ℕ)
    (U : Opens (PrimeSpectrum.Top (MvPolynomial σ k))) (ω : forms M p) :
    ((FirstOrder.sheafMap (deRhamDifferential M p) (isFirstOrder_deRhamDifferential M p)).hom.app
        (Opposite.op U)).hom (toOpenₗ (MvPolynomial σ k) (forms M p) U ω) =
      toOpenₗ (MvPolynomial σ k) (forms M (p + 1)) U (deRhamDifferential M p ω) := by
  refine Subtype.ext (funext fun x => ?_)
  show FirstOrder.localizeAt _ _ x.1 (LocalizedModule.mk ω 1) = LocalizedModule.mk _ 1
  refine (FirstOrder.localize_mk ..).trans ?_
  have h : FirstOrder.numerator (deRhamDifferential M p) ω 1 = deRhamDifferential M p ω := by
    simp [FirstOrder.numerator, FirstOrder.commutator]
  rw [mul_one]
  exact congrArg (LocalizedModule.mk · 1) h

end

/-- On the line the complex sends the coordinate to the form with value `1` on the unit vector
field. -/
theorem deRhamComplex_d_coordinate {k : Type u} [CommRing k]
    (ω : forms (structureSheaf k (Fin 1)) 0)
    (hω : ω ![] = (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)) :
    (show forms (structureSheaf k (Fin 1)) 1 from
        ((deRhamComplex (structureSheaf k (Fin 1))).d 0 1).hom ω) ![fun _ => (1 : k)] =
      (1 : MvPolynomial (Fin 1) k) := by
  refine (congrArg (fun η : forms (structureSheaf k (Fin 1)) 1 => η ![fun _ => (1 : k)])
    (deRhamComplex_d _ 0 ω)).trans ?_
  rw [deRhamDifferential_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, nabla_apply, Fin.sum_univ_one, Matrix.cons_val_zero]
  rw [show (0 : Fin 1).removeNth ![fun _ => (1 : k)] = ![] from Subsingleton.elim _ _, hω]
  refine (structureSheaf_D_smul 0 _).trans ?_
  exact congrArg toStructureSheaf (MvPolynomial.pderiv_X_self (R := k) 0)

/-- The exponential module on the line has no closed `0`-form other than zero. -/
theorem exponential_d_zero_injective {K : Type u} [Field K] [CharZero K]
    (ω : forms (exponential K) 0) (h : deRhamDifferential (exponential K) 0 ω = 0) : ω = 0 := by
  let := functionsModule (exponential K)
  obtain ⟨p, hp⟩ : ∃ p : MvPolynomial (Fin 1) K, toFunctions (toExponential p) = ω ![] :=
    ⟨ω ![], rfl⟩
  have h' : deRhamDifferential (exponential K) 0 ω ![fun _ => (1 : K)] = 0 := by rw [h]; rfl
  rw [deRhamDifferential_apply, Fin.sum_univ_one] at h'
  simp only [Fin.val_zero, pow_zero, one_smul, nabla_apply, Fin.sum_univ_one,
    Matrix.cons_val_zero] at h'
  have hz : p = 0 := exponential_no_horizontal_section (by
    rw [show (0 : Fin 1).removeNth ![fun _ => (1 : K)] = ![] from Subsingleton.elim _ _, ← hp] at h'
    exact h')
  refine AlternatingMap.ext fun v => ?_
  rw [Subsingleton.elim v ![], ← hp, hz]
  rfl

section Cohomology

open Limits ClassicalLanglands

variable {k : Type u} [CommRing k] {σ : Type} [Fintype σ]

/-- For a complex in degrees `≥ 0`, `H⁰` of the complex is the kernel of its first differential on
global sections. -/
theorem hypercohomology_zero_of_complex {X : TopCat.{u}}
    (K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X)) [K.obj.IsStrictlyGE 0] :
    Nonempty ((hypercohomology k X 0).obj K ≅
      ModuleCat.of k (LinearMap.ker (((globalSections k X).map (K.obj.d 0 1)).hom))) := by
  obtain ⟨L, hL, f, hf⟩ := CochainComplex.Plus.exists_quasiIso_injective K 0
  have hfi : QuasiIso f.hom := hf
  have := hypercohomology_map_isIso k X 0 f
  obtain ⟨e⟩ := hypercohomology_of_injective k X 0 L
  let M := ((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj
  have hM : M.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _) _).2 hL
  let G := ((globalSections k X).mapHomologicalComplex (.up ℤ)).obj M
  have h₀ : K.obj.d (-1) 0 = 0 := (K.obj.isZero_of_isStrictlyGE 0 (-1)).eq_of_src _ _
  have h₁ : M.d (-1) 0 = 0 := (M.isZero_of_isStrictlyGE 0 (-1)).eq_of_src _ _
  have h₂ : G.d (-1) 0 = 0 := by
    change (globalSections k X).map (M.d (-1) 0) = 0
    rw [h₁, Functor.map_zero]
  have : PreservesFiniteLimits (globalSections k X) := by
    have : PreservesFiniteLimits (TopCat.Sheaf.forget (ModuleCat.{u} k) X) :=
      inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf _ _))
    have : PreservesFiniteLimits
        ((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} k)).obj (Opposite.op ⊤)) :=
      ⟨fun J _ _ => inferInstance⟩
    exact comp_preservesFiniteLimits _ _
  have hk (N : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ) :
      IsLimit (KernelFork.ofι ((globalSections k X).map (N.iCycles 0)) (by
        rw [← Functor.map_comp, N.iCycles_d, Functor.map_zero]) :
          KernelFork ((globalSections k X).map (N.d 0 1))) :=
    KernelFork.mapIsLimit _ (N.cyclesIsKernel 0 1 (by simp)) _
  exact ⟨asIso ((hypercohomology k X 0).map f) ≪≫ e ≪≫
    (G.isoHomologyπ (-1) 0 (by simp) h₂).symm ≪≫
    IsLimit.conePointUniqueUpToIso (G.cyclesIsKernel 0 1 (by simp)) (hk M) ≪≫
    (globalSections k X).mapIso (M.isoHomologyπ (-1) 0 (by simp) h₁ ≪≫
      (asIso (HomologicalComplex.homologyMap f.hom 0)).symm ≪≫
      (K.obj.isoHomologyπ (-1) 0 (by simp) h₀).symm) ≪≫
    IsLimit.conePointUniqueUpToIso (hk K.obj) (ModuleCat.kernelIsLimit _)⟩

/-- The de Rham cohomology of the structure sheaf is not zero in degree `0`: the constant `1` is a
horizontal section. -/
theorem deRhamCohomology_structureSheaf_zero [Nontrivial k] :
    Nontrivial (deRhamCohomology (structureSheaf k σ) 0) := by
  let M := structureSheaf k σ
  let K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k)
      (AlgebraicGeometry.PrimeSpectrum.Top (MvPolynomial σ k))) :=
    ⟨deRhamSheafComplex M, 0, inferInstanceAs
      (CochainComplex.IsStrictlyGE (HomologicalComplex.extend _ ComplexShape.embeddingUpNat) 0)⟩
  have : K.obj.IsStrictlyGE 0 := inferInstanceAs
    (CochainComplex.IsStrictlyGE (HomologicalComplex.extend _ ComplexShape.embeddingUpNat) 0)
  obtain ⟨i⟩ := hypercohomology_zero_of_complex K
  obtain ⟨e, e', hd⟩ := deRhamSheafComplex_d M 0
  let := functionsModule M
  have := functions_isScalarTower M
  let one : forms M 0 := AlternatingMap.constOfIsEmpty k (σ → k) (Fin 0)
    (toFunctions (toStructureSheaf (1 : MvPolynomial σ k)))
  let g := AlgebraicGeometry.StructureSheaf.toOpenₗ (MvPolynomial σ k) (forms M 0)
    (⊤ : TopologicalSpace.Opens (AlgebraicGeometry.PrimeSpectrum.Top (MvPolynomial σ k))) one
  have hone : deRhamDifferential M 0 one = 0 := AlternatingMap.ext fun v =>
    ((deRhamComplex_d M 0 one).symm ▸ deRhamComplex_d_zero (1 : MvPolynomial σ k) v).trans
      (by simp; rfl)
  let s := ((globalSections k _).map e.inv).hom g
  have hs : s ∈ LinearMap.ker (((globalSections k _).map (K.obj.d 0 1)).hom) := by
    rw [LinearMap.mem_ker]
    change ((globalSections k _).map
      (e.inv ≫ (deRhamSheafComplex M).d ((0 : ℕ) : ℤ) ((1 : ℕ) : ℤ))).hom g = 0
    rw [hd, Iso.inv_hom_id_assoc]
    refine (congrArg ((globalSections k _).map e'.inv).hom
      ((sheafMap_toOpen M 0 ⊤ one).trans (by rw [hone]; exact map_zero _))).trans ?_
    exact map_zero _
  have hne : (⟨s, hs⟩ : LinearMap.ker (((globalSections k _).map (K.obj.d 0 1)).hom)) ≠ 0 := by
    intro h
    have hg : g = 0 := by
      have h' : ((globalSections k _).map e.inv ≫ (globalSections k _).map e.hom).hom g =
          ((globalSections k _).map e.hom).hom 0 :=
        congrArg ((globalSections k _).map e.hom).hom (congrArg Subtype.val h)
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, map_zero] at h'
      exact h'
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (MvPolynomial σ k)
    have hx := congrFun (congrArg Subtype.val hg) ⟨⟨P, hP.isPrime⟩, trivial⟩
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.1
      ((hx : LocalizedModule.mk one 1 = 0).trans (LocalizedModule.zero_mk 1).symm)
    simp only [one_smul, smul_zero] at hu
    have hu' : ((u : MvPolynomial σ k) • one) ![] =
        toFunctions (toStructureSheaf (u : MvPolynomial σ k)) :=
      (structureSheaf_ofPolynomial_smul _ 1).trans (congrArg toStructureSheaf (mul_one _))
    have hu0 : (u : MvPolynomial σ k) = 0 :=
      hu'.symm.trans (congrArg (fun ω : forms M 0 => ω ![]) hu)
    exact u.2 (hu0 ▸ P.zero_mem)
  exact (i.toLinearEquiv.toEquiv.nontrivial_congr).2 ⟨⟨⟨s, hs⟩, 0, hne⟩⟩

/-- Unlike the structure sheaf, the exponential module has no de Rham cohomology in any degree. -/
theorem deRhamCohomology_exponential {K : Type u} [Field K] [CharZero K] (n : ℤ) :
    IsZero (deRhamCohomology (exponential K) n) := by
  let := functionsModule (exponential K)
  have h : (nabla (exponential K) (fun _ => 1) : functions (exponential K) → _) =
      fun p => (∑ i : Fin 1, (1 : K) • (pderiv i).toLinearMap + 1 :
        Module.End K (MvPolynomial (Fin 1) K)) p := funext fun p => by
    obtain ⟨q, rfl⟩ : ∃ q, toFunctions (toExponential q) = p := ⟨p, rfl⟩
    rw [nabla_apply]
    simp only [Fin.sum_univ_one, one_smul]
    exact exponential_D_smul q
  refine isZero_deRhamCohomology_of_nabla_bijective _ (v := fun _ => (1 : K)) ?_ n
  rw [h]
  exact ExponentialOperator.bijective_derivation_add_one (k := K) fun _ => 1

/-- There is no de Rham cohomology in negative degrees. -/
theorem deRhamCohomology_neg (M : ModuleCat.{u} (WeylAlgebra k σ)) (n : ℤ) (hn : n < 0) :
    IsZero (deRhamCohomology M n) :=
  haveI : (deRhamSheafComplex M).IsStrictlyGE 0 := inferInstanceAs
    (CochainComplex.IsStrictlyGE (HomologicalComplex.extend _ ComplexShape.embeddingUpNat) 0)
  isZero_hypercohomology k _ ⟨deRhamSheafComplex M, 0, inferInstance⟩ 0 n hn

end Cohomology

section Fractions

open AlgebraicGeometry.StructureSheaf (const)

variable {k : Type u} [CommRing k] {σ : Type} [Fintype σ]

attribute [local instance] functionsModule functions_isScalarTower forms_isScalarTower

/-- The section `ω / s ^ n` of the de Rham complex of sheaves over the basic open set of `s`. -/
def fraction {M : ModuleCat.{u} (WeylAlgebra k σ)} {p : ℕ} (ω : forms M p) (s : MvPolynomial σ k)
    (n : ℕ) : ((deRhamSheafComplex M).X p).obj.obj (Opposite.op (PrimeSpectrum.basicOpen s)) :=
  let e : (deRhamSheafComplex M).X p ≅ FirstOrder.moduleSheaf k (forms M p) :=
    HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat rfl
  (e.inv.hom.app _).hom (const ω (s ^ n) (PrimeSpectrum.basicOpen s)
    fun x hx h => hx (x.isPrime.mem_of_pow_mem n h))

/-- A polynomial as a form of degree zero. -/
abbrev functionForm (f : MvPolynomial σ k) : forms (structureSheaf k σ) 0 :=
  AlternatingMap.constOfIsEmpty k (σ → k) (Fin 0) (toFunctions (toStructureSheaf f))

/-- The differential of a function is `v ↦ ∑ v_i ∂_i f`. -/
theorem deRhamDifferential_functionForm (f : MvPolynomial σ k) (v : Fin 1 → σ → k) :
    deRhamDifferential (structureSheaf k σ) 0 (functionForm f) v =
      toFunctions (toStructureSheaf (∑ i, v 0 i • pderiv i f)) :=
  (congrArg (fun ω => ω v) (deRhamComplex_d (structureSheaf k σ) 0 (functionForm f))).symm.trans
    (deRhamComplex_d_zero f v)

/-- The product rule for functions. -/
theorem deRhamDifferential_smul_functionForm (s f : MvPolynomial σ k) :
    deRhamDifferential (structureSheaf k σ) 0 (s • functionForm f) =
      s • deRhamDifferential (structureSheaf k σ) 0 (functionForm f) +
        f • deRhamDifferential (structureSheaf k σ) 0 (functionForm s) := by
  have hs (p q : MvPolynomial σ k) : p • toFunctions (toStructureSheaf q) =
      toFunctions (toStructureSheaf (p * q)) := structureSheaf_ofPolynomial_smul p q
  have h : s • functionForm f = functionForm (s * f) := AlternatingMap.ext fun v => hs s f
  refine AlternatingMap.ext fun v => ?_
  rw [h, deRhamDifferential_functionForm]
  show _ = s • deRhamDifferential (structureSheaf k σ) 0 (functionForm f) v +
    f • deRhamDifferential (structureSheaf k σ) 0 (functionForm s) v
  rw [deRhamDifferential_functionForm, deRhamDifferential_functionForm, hs, hs]
  refine congrArg toFunctions ((congrArg toStructureSheaf ?_).trans
    (rfl : toStructureSheaf (s * ∑ i, v 0 i • pderiv i f + f * ∑ i, v 0 i • pderiv i s) = _))
  simp only [MvPolynomial.pderiv_mul, smul_add, Finset.sum_add_distrib, Finset.mul_sum,
    mul_smul_comm, add_comm, mul_comm]

/-- The quotient rule in the complex of sheaves: `d (f / s) = (s df - f ds) / s²`. -/
theorem deRhamSheafComplex_quotient_rule (f s : MvPolynomial σ k) :
    (((deRhamSheafComplex (structureSheaf k σ)).d (0 : ℕ) (1 : ℕ)).hom.app _).hom
        (fraction (functionForm f) s 1) =
      fraction (s • deRhamDifferential _ 0 (functionForm f) -
        f • deRhamDifferential _ 0 (functionForm s)) s 2 := by
  let O := structureSheaf k σ
  let U := PrimeSpectrum.basicOpen s
  let e₀ := deRhamSheafComplexXIso O 0
  let e₁ := deRhamSheafComplexXIso O 1
  have h : e₀.inv ≫ (deRhamSheafComplex O).d (0 : ℕ) (1 : ℕ) =
      FirstOrder.sheafMap (deRhamDifferential O 0) (isFirstOrder_deRhamDifferential O 0) ≫
        e₁.inv := by
    rw [Iso.inv_comp_eq]
    exact deRhamSheafComplex_d_eq O 0
  have hn : FirstOrder.numerator (deRhamDifferential O 0) (functionForm f) (s ^ 1) =
      s • deRhamDifferential O 0 (functionForm f) -
        f • deRhamDifferential O 0 (functionForm s) := by
    rw [FirstOrder.numerator, FirstOrder.commutator, pow_one, deRhamDifferential_smul_functionForm]
    abel
  let a : (FirstOrder.moduleSheaf k (forms O 0)).obj.obj (Opposite.op U) :=
    const (functionForm f) (s ^ 1) U fun x hx h => hx (x.isPrime.mem_of_pow_mem 1 h)
  refine (congrArg (fun g => (g.hom.app (Opposite.op U)).hom a) h).trans
    (congrArg (e₁.inv.hom.app (Opposite.op U)).hom (Subtype.ext (funext fun x => ?_)))
  refine (FirstOrder.localize_mk ..).trans (congrArg₂ LocalizedModule.mk hn (Subtype.ext ?_))
  exact (pow_two (s ^ 1)).symm.trans (by rw [pow_one])

end Fractions
section Sections

open Limits ClassicalLanglands FurtherNotions.LanglandsTests

variable {k : Type u} [CommRing k] {σ : Type} [Fintype σ]

/-- The complex of sections over an open set of a complex of sheaves. -/
def sectionsOver {X : TopCat.{u}} (U : Opens X)
    (K : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ) :
    CochainComplex (ModuleCat.{u} k) ℤ :=
  let Γ := TopCat.Sheaf.forget (ModuleCat.{u} k) X ⋙ (evaluation _ _).obj (Opposite.op U)
  haveI : Γ.Additive := ⟨by intros; rfl⟩
  (Γ.mapHomologicalComplex (.up ℤ)).obj K

/-- The global sections of the complex of sheaves form the algebraic de Rham complex. -/
theorem deRhamSheafComplex_globalSections (M : ModuleCat.{u} (WeylAlgebra k σ)) :
    Nonempty (sectionsOver ⊤ (deRhamSheafComplex M) ≅
      (deRhamComplex M).extend ComplexShape.embeddingUpNat) :=
  nonempty_globalSections_iso M

/-- On affine space the de Rham cohomology is that of the algebraic de Rham complex. -/
theorem deRhamCohomology_iso_homology (M : ModuleCat.{u} (WeylAlgebra k σ)) (p : ℕ) :
    Nonempty (deRhamCohomology M p ≅ (deRhamComplex M).homology p) :=
  nonempty_deRhamCohomology_iso M p

/-- The de Rham cohomology of affine space over a `ℚ`-algebra is that of a point. -/
theorem deRhamCohomology_structureSheaf [Algebra ℚ k] :
    Nonempty (deRhamCohomology (structureSheaf k σ) 0 ≅ ModuleCat.of k k) ∧
      ∀ n : ℕ, IsZero (deRhamCohomology (structureSheaf k σ) (n + 1)) :=
  ⟨nonempty_deRhamCohomology_structureSheaf_iso, isZero_deRhamCohomology_structureSheaf⟩

/-- The Poincaré lemma: on affine space over a `ℚ`-algebra the closed functions are the constants,
and every closed form of positive degree is exact. -/
theorem deRhamSheafComplex_poincare [Algebra ℚ k] :
    Nonempty ((sectionsOver ⊤ (deRhamSheafComplex (structureSheaf k σ))).homology 0 ≅
        ModuleCat.of k k) ∧
      ∀ p : ℤ, 0 < p → (sectionsOver ⊤ (deRhamSheafComplex (structureSheaf k σ))).ExactAt p := by
  obtain ⟨i⟩ := deRhamSheafComplex_globalSections (structureSheaf k σ)
  have e (p : ℕ) : Nonempty ((sectionsOver ⊤ (deRhamSheafComplex (structureSheaf k σ))).homology p ≅
      deRhamCohomology (structureSheaf k σ) p) := by
    obtain ⟨j⟩ := nonempty_deRhamCohomology_iso (structureSheaf k σ) p
    exact ⟨(HomologicalComplex.homologyFunctor _ _ _).mapIso i ≪≫
      (deRhamComplex _).extendHomologyIso ComplexShape.embeddingUpNat rfl ≪≫ j.symm⟩
  refine ⟨?_, fun p hp => ?_⟩
  · obtain ⟨e⟩ := e 0
    obtain ⟨j⟩ := nonempty_deRhamCohomology_structureSheaf_iso (k := k) (σ := σ)
    exact ⟨e ≪≫ j⟩
  · obtain ⟨n, rfl⟩ := Int.eq_succ_of_zero_lt hp
    obtain ⟨e⟩ := e (n + 1)
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      ((isZero_deRhamCohomology_structureSheaf n).of_iso e)

attribute [local instance] functionsModule functions_isScalarTower forms_isScalarTower in
/-- On the punctured line the complex of sections is not exact in degree one: the form `dx / x` is
closed, and not the differential of a function. -/
theorem deRhamSheafComplex_puncturedLine {K : Type u} [Field K] :
    ¬ (sectionsOver (PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 1) K))
      (deRhamSheafComplex (structureSheaf K (Fin 1)))).ExactAt 1 := by
  let U := PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 1) K)
  obtain ⟨i⟩ := (deRhamSheafComplex_X (structureSheaf K (Fin 1)) 2).1
  have : Subsingleton (forms (structureSheaf K (Fin 1)) 2) :=
    deRhamComplex_subsingleton (structureSheaf K (Fin 1)) 2 (by simp)
  have h0 (y : (FirstOrder.moduleSheaf K (forms (structureSheaf K (Fin 1)) 2)).obj.obj
      (Opposite.op U)) : y = 0 := by
    refine Subtype.ext (funext fun x => ?_)
    obtain ⟨m, s, h⟩ : ∃ m s, y.1 x = LocalizedModule.mk m s :=
      LocalizedModule.induction_on (fun m s => ⟨m, s, rfl⟩) (y.1 x)
    exact h.trans ((congrArg (LocalizedModule.mk · s) (Subsingleton.elim m 0)).trans
      (LocalizedModule.zero_mk s))
  have h2 (y : ((deRhamSheafComplex (structureSheaf K (Fin 1))).X 2).obj.obj (Opposite.op U)) :
      y = 0 :=
    (congrArg (fun g : (deRhamSheafComplex (structureSheaf K (Fin 1))).X 2 ⟶ _ =>
      (g.hom.app (Opposite.op U)).hom y) i.hom_inv_id).symm.trans
        ((congrArg (i.inv.hom.app (Opposite.op U)).hom (h0 _)).trans (map_zero _))
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  intro h
  obtain ⟨w, hw⟩ := exists_forall_d_ne K
  obtain ⟨f, hf⟩ := h w (h2 _)
  exact hw f hf

end Sections
end AffineDModule

end
