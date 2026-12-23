import Canon.AlgebraicGeometry.Curve.Genus
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.Data.Nat.Prime.Int

universe u

open CategoryTheory Opposite Order

noncomputable section

namespace AlgebraicGeometry.Scheme

attribute [local instance] Modules.moduleSections functionFieldModule

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Restrictions compose. -/
theorem restrictₗ_restrictₗ (M : X.Modules) {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V)
    (s : Γ(M, U)) : M.restrictₗ k h₂ (M.restrictₗ k h₁ s) = M.restrictₗ k (h₂.trans h₁) s := by
  change M.presheaf.map _ (M.presheaf.map _ s) = M.presheaf.map _ s
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Restriction to the same open is the identity. -/
theorem restrictₗ_self (M : X.Modules) {U : X.Opens} (h : U ≤ U) (s : Γ(M, U)) :
    M.restrictₗ k h s = s := by
  change M.presheaf.map (𝟙 _) s = s
  rw [M.presheaf.map_id]
  rfl

/-- Morphisms of `𝒪_X`-modules commute with restriction. -/
theorem app_restrictₗ {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (h : V ≤ U) (s : Γ(M, U)) :
    φ.app V (M.restrictₗ k h s) = N.restrictₗ k h (φ.app U s) :=
  NatTrans.naturality_apply φ.mapPresheaf (homOfLE h).op s

/-- A Čech `1`-cocycle vanishes on the diagonal: `c(U, U) = 0`. -/
theorem cechCocycle_apply_self (M : X.Modules) (c : M.Cech1)
    (hc : c ∈ LinearMap.ker (M.cechD1 k)) (U : X.affineOpens) : c U U = 0 := by
  have h := congrFun (congrFun (congrFun (LinearMap.mem_ker.mp hc) U) U) U
  simp only [Modules.cechD1, LinearMap.coe_mk, AddHom.coe_mk, sub_self, zero_add,
    Pi.zero_apply] at h
  have h' := congrArg (M.restrictₗ k
    (le_inf le_rfl inf_le_left : (U : X.Opens) ⊓ U ≤ (U : X.Opens) ⊓ U ⊓ U)) h
  rwa [restrictₗ_restrictₗ, restrictₗ_self, map_zero] at h'

/-- On an affine scheme every Čech `1`-cocycle is a coboundary. -/
theorem mem_range_cechD0_of_isAffine [IsAffine X] (M : X.Modules) (c : M.Cech1)
    (hc : c ∈ LinearMap.ker (M.cechD1 k)) : c ∈ LinearMap.range (M.cechD0 k) := by
  let T : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  refine ⟨fun V ↦
    M.restrictₗ k (le_inf le_top le_rfl : (V : X.Opens) ≤ (T : X.Opens) ⊓ V) (c T V), ?_⟩
  funext U V
  have h := congrArg (M.restrictₗ k (le_inf (le_inf le_top inf_le_left) inf_le_right :
    (U : X.Opens) ⊓ V ≤ (T : X.Opens) ⊓ U ⊓ V))
    (congrFun (congrFun (congrFun (LinearMap.mem_ker.mp hc) T) U) V)
  simp only [Modules.cechD1, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sub, map_zero,
    Pi.zero_apply, restrictₗ_restrictₗ, restrictₗ_self] at h
  simp only [Modules.cechD0, LinearMap.coe_mk, AddHom.coe_mk, restrictₗ_restrictₗ]
  rw [← sub_eq_zero, ← neg_eq_zero, ← h]
  abel

/-- `H¹(X, M) = 0` on an affine scheme. -/
theorem subsingleton_cechH1_of_isAffine [IsAffine X] (M : X.Modules) :
    Subsingleton (M.CechH1 k) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Submodule.Quotient.eq]
  exact Submodule.mem_comap.mpr (mem_range_cechD0_of_isAffine k M _ (a - b).2)

/-- An affine `k`-scheme (e.g. `Spec k`, `𝔸¹_k`) has arithmetic genus `0`. -/
theorem arithmeticGenus_eq_zero_of_isAffine [IsAffine X] : arithmeticGenus k X = 0 :=
  haveI := subsingleton_cechH1_of_isAffine k (SheafOfModules.unit X.ringCatSheaf)
  Module.finrank_zero_of_subsingleton

/-- On an affine scheme every morphism from a coherent sheaf to a dualizing sheaf is zero. -/
theorem DualizingSheaf.hom_eq_zero_of_isAffine [IsAffine X] (ω : DualizingSheaf k X)
    {F : X.Modules} (hF : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) F)
    (φ : F ⟶ ω.sheaf) : φ = 0 := by
  have key : ∀ ψ : F ⟶ ω.sheaf, ∀ c ∈ LinearMap.ker (F.cechD1 k),
      (0 : F.Cech1 →ₗ[k] k) c = ω.trace fun U V ↦ ψ.app _ (c U V) := by
    intro ψ c hc
    obtain ⟨b, rfl⟩ := mem_range_cechD0_of_isAffine k F c hc
    rw [LinearMap.zero_apply, ← ω.trace_cechD0 (fun U ↦ ψ.app _ (b U))]
    congr 1
    funext U V
    simp only [Modules.cechD0, LinearMap.coe_mk, AddHom.coe_mk, map_sub, app_restrictₗ]
  obtain ⟨ψ, -, huniq⟩ := ω.existsUnique_hom F hF 0 fun _ ↦ rfl
  rw [huniq φ (key φ), huniq 0 (key 0)]

/-- On an affine scheme a dualizing sheaf (in the sense of curves) is the zero module. -/
theorem DualizingSheaf.isZero_of_isAffine [IsAffine X] (ω : DualizingSheaf k X) :
    Limits.IsZero ω.sheaf :=
  (Limits.IsZero.iff_id_eq_zero _).mpr (ω.hom_eq_zero_of_isAffine k ω.isFinitePresentation _)

/-- On an affine scheme a dualizing sheaf has no nonzero sections. -/
theorem DualizingSheaf.sections_eq_zero_of_isAffine [IsAffine X] (ω : DualizingSheaf k X)
    (U : X.Opens) (s : Γ(ω.sheaf, U)) : s = 0 := by
  have h := ω.hom_eq_zero_of_isAffine k ω.isFinitePresentation (𝟙 _)
  simpa using congrArg (fun φ : ω.sheaf ⟶ ω.sheaf ↦ φ.app U s) h

/-- On an affine scheme the geometric genus is `0`. -/
theorem DualizingSheaf.geometricGenus_eq_zero_of_isAffine [IsAffine X] (ω : DualizingSheaf k X) :
    ω.geometricGenus = 0 :=
  haveI : Subsingleton Γ(ω.sheaf, ⊤) :=
    ⟨fun s t ↦ by rw [ω.sections_eq_zero_of_isAffine k ⊤ s, ω.sections_eq_zero_of_isAffine k ⊤ t]⟩
  Module.finrank_zero_of_subsingleton

/-- The generic point of `Spec ℤ` is not closed, so no Weil divisor on `Spec ℤ` involves it. -/
theorem weilDivisors_spec_int_generic (D : AlgebraicCycle (Spec (.of ℤ)) ℤ)
    (hD : D ∈ weilDivisors (Spec (.of ℤ))) :
    D (show Spec (.of ℤ) from ⟨⊥, Ideal.isPrime_bot⟩) = 0 := by
  by_contra h
  have hc := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp (hD _ h)
  exact Ring.ne_bot_of_isMaximal_of_not_isField hc Int.not_isField rfl

/-- On a scheme whose points are closed every cycle is a Weil divisor. -/
theorem weilDivisors_eq_top [T1Space X] : weilDivisors X = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ ↦ isClosed_singleton

/-- Degenerate case (dimension zero): `Spec k` has no nonzero principal divisors, so its class
group is `ℤ`, in particular nontrivial. -/
theorem nontrivial_weilDivisorClassGroup_spec :
    Nontrivial (WeilDivisorClassGroup (Spec (.of k))) := by
  classical
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain ⟨x⟩ : Nonempty (Spec (.of k)) := inferInstance
  have hD : Function.locallyFinsuppWithin.single x (1 : ℤ) ∈ weilDivisors (Spec (.of k)) :=
    fun y _ ↦ by
      rw [show ({y} : Set (Spec (.of k))) = Set.univ from
        Set.eq_univ_of_forall fun z ↦ Subsingleton.elim z y]
      exact isClosed_univ
  refine ⟨⟨QuotientAddGroup.mk ⟨_, hD⟩, 0, ?_⟩⟩
  rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  intro hmem
  have hle : principalDivisors (Spec (.of k)) ≤ ⊥ := by
    rw [principalDivisors, AddSubgroup.closure_le]
    rintro D ⟨g, -, hg⟩
    simp only [SetLike.mem_coe, AddSubgroup.mem_bot]
    ext y
    have hy : coheight y ≠ 1 := by
      rw [coheight_eq_zero.mpr fun b _ ↦ le_of_eq (Subsingleton.elim b y)]
      exact zero_ne_one
    rw [hg y, ord_eq_zero_of_coheight_neq_one hy]
    rfl
  have h1 := congrArg (fun D : AlgebraicCycle (Spec (.of k)) ℤ ↦ D x)
    (AddSubgroup.mem_bot.mp (hle hmem))
  simp at h1

/-- The class of a principal divisor `div g` lying in `Div X` is `0` in `Div X / ∼`. -/
theorem weilDivisorClassGroup_mk_eq_zero [IsIntegral X] [IsLocallyNoetherian X]
    {g : X.functionField} (hg : g ≠ 0) (D : weilDivisors X) (hD : ∀ x, D.1 x = ord g x) :
    (QuotientAddGroup.mk D : WeilDivisorClassGroup X) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.mem_addSubgroupOf.mpr
      (show D.1 ∈ principalDivisors X from AddSubgroup.subset_closure ⟨g, hg, hD⟩))

/-- The free `𝒪_X`-module of rank one is a line bundle. -/
theorem isLineBundle_free_punit :
    Modules.IsLineBundle (SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1}) :=
  ⟨(SheafOfModules.free.generatingSections PUnit.{u + 1}).localGeneratorsData, inferInstance,
    fun _ ↦ ⟨inferInstanceAs (Unique PUnit.{u + 1})⟩⟩

/-- `Pic X` contains the class of the trivial bundle. -/
theorem nonempty_picard : Nonempty (Picard X) :=
  ⟨Quotient.mk _ ⟨_, isLineBundle_free_punit⟩⟩

/-- `O(D) ⊆ O(D')` when `D ≤ D'`. -/
theorem divisorSections_mono [IsIntegral X] [IsLocallyNoetherian X] {D D' : AlgebraicCycle X ℤ}
    (h : ∀ x, D x ≤ D' x) (U : X.Opens) : divisorSections D U ⊆ divisorSections D' U :=
  fun g hg hg0 x hx ↦ (hg hg0 x hx).trans (by linarith [h x])

/-- `0` is a section of every `O(D)`. -/
theorem zero_mem_divisorSections [IsIntegral X] [IsLocallyNoetherian X] (D : AlgebraicCycle X ℤ)
    (U : X.Opens) : (0 : X.functionField) ∈ divisorSections D U :=
  fun h ↦ absurd rfl h

/-- The constant `1` has order `0` everywhere. -/
theorem ord_one_eq_zero [IsIntegral X] [IsLocallyNoetherian X] (x : X) :
    ord (1 : X.functionField) x = 0 := by
  have h := ord_mul (x := x) (one_ne_zero : (1 : X.functionField) ≠ 0) one_ne_zero
  rw [mul_one] at h
  omega

/-- `ord (g⁻¹) = -ord g` for `g ≠ 0`. -/
theorem ord_inv_eq_neg [IsIntegral X] [IsLocallyNoetherian X] {g : X.functionField} (hg : g ≠ 0)
    (x : X) : ord g⁻¹ x = -ord g x := by
  have h := ord_mul (x := x) hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, ord_one_eq_zero] at h
  omega

/-- `L(D) ⊆ L(D')` when `D ≤ D'`. -/
theorem riemannRochSpace_mono [IsIntegral X] [IsLocallyNoetherian X] {D D' : AlgebraicCycle X ℤ}
    (h : ∀ x, D x ≤ D' x) : riemannRochSpace k D ≤ riemannRochSpace k D' :=
  Submodule.span_mono (divisorSections_mono h ⊤)

/-- The constant `1` lies in `L(D)` for effective `D`. -/
theorem one_mem_riemannRochSpace [IsIntegral X] [IsLocallyNoetherian X] {D : AlgebraicCycle X ℤ}
    (h : ∀ x, 0 ≤ D x) : (1 : X.functionField) ∈ riemannRochSpace k D :=
  Submodule.subset_span fun _ x _ ↦ by rw [ord_one_eq_zero]; linarith [h x]

/-- `Spec k` over itself. -/
local instance specSelfOver : (Spec (.of k)).Over (Spec (.of k)) := ⟨𝟙 _⟩

/-- `divisorDegree` (an abbreviation for Canon's `Scheme.degree`) is the finite sum
`Σ_x D(x) [κ(x) : k]`, with `[κ(x) : k]` the residue degree of the structure morphism. -/
theorem divisorDegree_eq_finsum [CompactSpace X] (D : AlgebraicCycle X ℤ) :
    divisorDegree k X D = ∑ᶠ x, D x * ((X ↘ Spec (.of k)).residueDegree x : ℤ) :=
  rfl

/-- On `Spec k` over itself the degree of a cycle is its multiplicity at the point. -/
theorem divisorDegree_spec_self (D : AlgebraicCycle (Spec (.of k)) ℤ) (x : Spec (.of k)) :
    divisorDegree k (Spec (.of k)) D = D x := by
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  rw [divisorDegree_eq_finsum]
  change ∑ᶠ y, D y * ((Hom.residueDegree (𝟙 (Spec (.of k))) y : ℕ) : ℤ) = D x
  simp only [Hom.residueDegree_id, Nat.cast_one, mul_one]
  exact finsum_eq_single _ x fun y hy ↦ absurd (Subsingleton.elim y x) hy

/-- For a field `F` and the point `x` of `Spec F`, `F → Γ(Spec F, ⊤) → κ(x)` is bijective. -/
theorem bijective_ΓSpecIso_inv_Γevaluation (F : Type u) [Field F] (x : Spec (.of F)) :
    Function.Bijective ((Scheme.ΓSpecIso (.of F)).inv ≫ (Spec (.of F)).Γevaluation x) := by
  have : x.asIdeal.IsMaximal := by
    rcases Ideal.eq_bot_or_top x.asIdeal with h | h
    · rw [h]; exact Ideal.bot_isMaximal
    · exact absurd h x.isPrime.ne_top
  change Function.Bijective ((Scheme.ΓSpecIso (.of F)).inv ≫
    (Spec (.of F)).presheaf.germ ⊤ x trivial ≫ (Spec (.of F)).residue x)
  rw [← Spec.algebraMap_residueFieldIso_inv]
  refine ⟨RingHom.injective _, ?_⟩
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp]
  exact ((Spec.residueFieldIso _ x).commRingCatIsoToRingEquiv.symm.surjective).comp
    x.asIdeal.algebraMap_residueField_surjective

/-- The residue degree of `Spec K → Spec k` at the point of `Spec K` is `[K : k]`. -/
theorem residueDegree_specMap_algebraMap (K : Type u) [Field K] [Algebra k K]
    (x : Spec (.of K)) :
    (Spec.map (CommRingCat.ofHom (algebraMap k K))).residueDegree x = Module.finrank k K := by
  set f := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let ek := RingEquiv.ofBijective _ (bijective_ΓSpecIso_inv_Γevaluation k (f x))
  let eK := RingEquiv.ofBijective _ (bijective_ΓSpecIso_inv_Γevaluation K x)
  let := (f.residueFieldMap x).hom.toAlgebra
  refine (Algebra.finrank_eq_of_equiv_equiv ek eK ?_).symm
  ext c
  change f.residueFieldMap x ((Spec (.of k)).Γevaluation (f x) ((Scheme.ΓSpecIso (.of k)).inv c)) =
    (Spec (.of K)).Γevaluation x ((Scheme.ΓSpecIso (.of K)).inv (algebraMap k K c))
  rw [Γevaluation_naturality_apply]
  congr 1
  exact (congrArg (fun φ ↦ φ.hom c)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k K)))).symm

/-- For a field extension `K/k`, on `Spec K` over `Spec k` the degree of a cycle is its
multiplicity at the point times `[K : k]` (e.g. `2 · D x` for `Spec ℂ` over `Spec ℝ`). -/
theorem divisorDegree_spec_algebraMap (K : Type u) [Field K] [Algebra k K]
    [(Spec (.of K)).Over (Spec (.of k))]
    (h : Spec (.of K) ↘ Spec (.of k) = Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (D : AlgebraicCycle (Spec (.of K)) ℤ) (x : Spec (.of K)) :
    divisorDegree k (Spec (.of K)) D = D x * Module.finrank k K := by
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  rw [divisorDegree_eq_finsum, h, finsum_eq_single _ x fun y hy ↦ absurd (Subsingleton.elim y x) hy,
    residueDegree_specMap_algebraMap]

/-- For a field `F` and the point `x` of `Spec F`, the germ `F → Γ(Spec F, ⊤) → 𝒪_x` is
bijective. -/
theorem bijective_ΓSpecIso_inv_germ (F : Type u) [Field F] (x : Spec (.of F)) :
    Function.Bijective
      ((Scheme.ΓSpecIso (.of F)).inv ≫ (Spec (.of F)).presheaf.germ ⊤ x trivial) := by
  have : x.asIdeal.IsPrime := x.isPrime
  have e := Spec.algebraMap_stalkIso_inv (R := .of F) x
  refine e ▸ ⟨RingHom.injective _, ?_⟩
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp]
  have H : x.asIdeal.primeCompl ≤ IsUnit.submonoid F := fun s hs ↦
    (IsUnit.mem_submonoid_iff s).mpr (isUnit_iff_ne_zero.mpr fun h ↦ hs (h ▸ x.asIdeal.zero_mem))
  exact ((Spec.stalkIso _ x).commRingCatIsoToRingEquiv.symm.surjective).comp
    (IsLocalization.atUnits F x.asIdeal.primeCompl
      (S := Localization.AtPrime x.asIdeal) H).surjective

/-- `ℓ(0) = 1` on `Spec k` over itself: `L(0)` is all of `k(Spec k)`, which is `k`. -/
theorem ell_spec_zero : ell k (0 : AlgebraicCycle (Spec (.of k)) ℤ) = 1 := by
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hs : divisorSections (0 : AlgebraicCycle (Spec (.of k)) ℤ) ⊤ = Set.univ := by
    refine Set.eq_univ_of_forall fun g _ x _ ↦ ?_
    have hx : coheight x ≠ 1 := by
      rw [coheight_eq_zero.mpr fun b _ ↦ le_of_eq (Subsingleton.elim b x)]
      exact zero_ne_one
    rw [ord_eq_zero_of_coheight_neq_one hx]
    simp
  have : Nonempty (⊤ : (Spec (.of k)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  let φ : k →+* (Spec (.of k)).functionField :=
    ((Spec (.of k)).germToFunctionField ⊤).hom.comp (sectionScalars k ⊤)
  have hφ : Function.Bijective φ := by
    have hb := bijective_ΓSpecIso_inv_germ k (genericPoint (Spec (.of k)))
    convert hb using 1
    ext c
    simp [φ, sectionScalars]
    rfl
  let lm : k →ₗ[k] (Spec (.of k)).functionField := LinearMap.toSpanSingleton k _ 1
  have hlm : Function.Bijective lm := by
    convert hφ using 1
    ext c
    change φ c * 1 = φ c
    exact mul_one (φ c)
  rw [ell, riemannRochSpace, hs, Submodule.span_univ, finrank_top,
    ← (LinearEquiv.ofBijective lm hlm).finrank_eq, Module.finrank_self]

/-- If `K` is canonical and `K' = K + div g`, then `K'` is canonical. -/
theorem DualizingSheaf.isCanonicalDivisor_of_eq_add_ord [IsIntegral X] [IsLocallyNoetherian X]
    (ω : DualizingSheaf k X) {K K' : AlgebraicCycle X ℤ} (hK : ω.IsCanonicalDivisor K)
    (hK' : K' ∈ weilDivisors X) {g : X.functionField} (hg : g ≠ 0)
    (h : ∀ x, K' x = K x + ord g x) : ω.IsCanonicalDivisor K' := by
  obtain ⟨-, ⟨e⟩⟩ := hK
  have hmem (U : X.Opens) (f : X.functionField) :
      f ∈ divisorSections K U ↔ f * g⁻¹ ∈ divisorSections K' U := by
    by_cases hf : f = 0
    · simp [divisorSections, hf]
    have hfg : f * g⁻¹ ≠ 0 := mul_ne_zero hf (inv_ne_zero hg)
    simp only [divisorSections, Set.mem_ofPred_eq, ne_eq, hf, hfg, not_false_eq_true,
      forall_const, h, ord_mul hf (inv_ne_zero hg), ord_inv_eq_neg hg]
    exact forall₂_congr fun x _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨hK', ⟨{ toFun := fun U s ↦ e.toFun U s * g⁻¹,
                   mem := fun U s ↦ (hmem U _).mp (e.mem U s),
                   bijective := fun U _ ↦ ⟨fun s t hst ↦ ?_, fun f ↦ ?_⟩,
                   map_add := fun U s t ↦ by rw [e.map_add, add_mul],
                   map_smul := fun U _ a s ↦ by rw [e.map_smul, mul_assoc],
                   map_restrict := fun U V hUV _ s ↦ by rw [e.map_restrict] }⟩⟩
  · refine (e.bijective U).1 (Subtype.ext ?_)
    exact mul_right_cancel₀ (inv_ne_zero hg) (congrArg Subtype.val hst)
  · obtain ⟨s, hs⟩ := (e.bijective U).2
      ⟨f.1 * g, (hmem U _).mpr (by rw [mul_inv_cancel_right₀ hg]; exact f.2)⟩
    refine ⟨s, Subtype.ext ?_⟩
    change e.toFun U s * g⁻¹ = f.1
    rw [show e.toFun U s = f.1 * g from congrArg Subtype.val hs, mul_inv_cancel_right₀ hg]

/-- On an affine scheme a canonical divisor `K` has `Γ(U, O(K)) = 0` for every nonempty `U`. -/
theorem DualizingSheaf.eq_zero_of_isCanonicalDivisor_of_isAffine [IsAffine X] [IsIntegral X]
    [IsLocallyNoetherian X] (ω : DualizingSheaf k X) {K : AlgebraicCycle X ℤ}
    (hK : ω.IsCanonicalDivisor K) (U : X.Opens) [Nonempty U] {f : X.functionField}
    (hf : f ∈ divisorSections K U) : f = 0 := by
  obtain ⟨-, ⟨e⟩⟩ := hK
  obtain ⟨s, hs⟩ := (e.bijective U).2 ⟨f, hf⟩
  have h0 : e.toFun U 0 = 0 := by
    have := e.map_add U 0 0
    rw [add_zero] at this
    linear_combination -this
  have hf' : e.toFun U s = f := congrArg Subtype.val hs
  rw [← hf', ω.sections_eq_zero_of_isAffine k U s, h0]

/-- The zero `𝒪_X`-module, as the free module on no generators. -/
abbrev zeroModule : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{u + 1}

/-- The free module on no generators is a zero object. -/
theorem isZero_zeroModule : Limits.IsZero (zeroModule (X := X)) :=
  Limits.IsInitial.isZero (Limits.IsInitial.ofUniqueHom
    (fun Y ↦ Y.freeHomEquiv.symm fun e ↦ e.elim)
    (fun Y _ ↦ Y.freeHomEquiv.injective (funext fun e ↦ e.elim)))

/-- On a nonempty scheme the zero module is not a line bundle: a one-element local basis on a
nonempty member `U` of the cover would make `Γ(X, U)` the zero ring. -/
theorem not_isLineBundle_zeroModule [Nonempty X] : ¬ (zeroModule (X := X)).IsLineBundle := by
  rintro ⟨q, hq, hI⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨V, -, ⟨i, ⟨g⟩⟩, hxV⟩ := q.coversTop (⊤ : X.Opens) x trivial
  let U := q.X i
  have : Nonempty U := ⟨⟨x, leOfHom g hxV⟩⟩
  obtain ⟨_⟩ := hI i
  let σ := q.generators i
  let i0 : σ.I := default
  have hz (W : X.Opens) (s : (zeroModule (X := X)).val.obj (op W)) : s = 0 := by
    have h := congrArg (fun φ : zeroModule (X := X) ⟶ zeroModule ↦ φ.val.app (op W) s)
      ((Limits.IsZero.iff_id_eq_zero _).mp isZero_zeroModule)
    exact h
  let T : (Over U)ᵒᵖ := op (Over.mk (𝟙 U : U ⟶ U))
  let O := SheafOfModules.unit (X.ringCatSheaf.over U)
  let ρ : SheafOfModules.free σ.I ⟶ O := O.freeHomEquiv.symm fun _ ↦ O.unitHomEquiv (𝟙 O)
  have h0 : SheafOfModules.ιFree i0 ≫ σ.π = 0 := by
    apply (SheafOfModules.unitHomEquiv _).injective
    ext W
    exact hz _ _ |>.trans (hz _ _).symm
  have h1 : 𝟙 O = 0 := by
    have : SheafOfModules.ιFree i0 ≫ ρ = 𝟙 _ := by
      rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
      simp [ρ, O]
    rw [← this, ← Category.id_comp ρ, ← IsIso.hom_inv_id σ.π, ← Category.assoc, ← Category.assoc,
      h0, Limits.zero_comp, Limits.zero_comp]
  have h2 := congrArg (fun φ : O ⟶ O ↦ (O.unitHomEquiv φ).val T) h1
  simp only [SheafOfModules.unitHomEquiv_apply_coe] at h2
  exact one_ne_zero (α := Γ(X, U)) h2

/-- The zero module is finitely presented (no generators, no relations). -/
theorem isFinitePresentation_zeroModule :
    SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) (zeroModule (X := X)) := by
  let P : SheafOfModules.Presentation (zeroModule (X := X)) :=
    SheafOfModules.presentationOfIsCokernelFree (0 : zeroModule (X := X) ⟶ _) (𝟙 _)
      (Limits.zero_comp)
      (Limits.CokernelCofork.IsColimit.ofId _ rfl)
  constructor
  refine ⟨P.quasicoherentData.shrink, ?_⟩
  constructor
  intro i
  exact ⟨⟨inferInstanceAs (Finite PEmpty)⟩, ⟨inferInstanceAs (Finite PEmpty)⟩⟩

/-- On an affine `k`-scheme the zero module, with the zero trace, is a dualizing sheaf
(`H¹` vanishes, so both sides of the duality are zero). -/
def DualizingSheaf.zeroOfIsAffine [IsAffine X] : DualizingSheaf k X where
  sheaf := zeroModule
  isFinitePresentation := isFinitePresentation_zeroModule
  trace := 0
  trace_cechD0 _ := rfl
  existsUnique_hom F _ l hl := ⟨0, fun c hc ↦ by
      obtain ⟨b, rfl⟩ := mem_range_cechD0_of_isAffine k F c hc
      rw [hl, LinearMap.zero_apply],
    fun _ _ ↦ isZero_zeroModule.eq_of_tgt _ _⟩

/-- The degenerate dualizing sheaf: `ω = 0` on the point `Spec ℚ`. -/
def DualizingSheaf.zeroSpecRat : DualizingSheaf ℚ (Spec (.of ℚ)) :=
  DualizingSheaf.zeroOfIsAffine ℚ

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.DivisorSheafIsoPrep

open TopologicalSpace

section Integral

variable {X : Scheme.{u}} [IsIntegral X]

theorem germToFunctionField_res {U V : X.Opens} (h : V ≤ U) [Nonempty V] [Nonempty U]
    (s : Γ(X, U)) :
    X.germToFunctionField V (X.presheaf.map (homOfLE h).op s) = X.germToFunctionField U s := by
  simp only [germToFunctionField, TopCat.Presheaf.germ_res_apply]

/-- A rational function lying in every stalk over `U` is the germ of a section over `U`. -/
theorem exists_section_of_mem_stalks (U : X.Opens) [Nonempty U] (g : X.functionField)
    (h : ∀ x ∈ U, g ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField)) :
    ∃ s : Γ(X, U), X.germToFunctionField U s = g := by
  choose t ht using h
  choose W hxW s hs using fun x : U ↦ X.presheaf.exists_germ_eq (t x.1 x.2)
  let V : U → X.Opens := fun x ↦ W x ⊓ U
  have hV (x : U) : Nonempty (V x) := ⟨⟨x.1, hxW x, x.2⟩⟩
  let sf : ∀ x : U, Γ(X, V x) := fun x ↦ X.presheaf.map (homOfLE inf_le_left).op (s x)
  have hsf (x : U) : X.germToFunctionField (V x) (sf x) = g := by
    have := hV x
    have : Nonempty (W x) := ⟨⟨x.1, hxW x⟩⟩
    rw [germToFunctionField_res, ← ht x.1 x.2, ← hs x,
      algebraMap_germ_eq_germToFunctionField]
  have hinter (x y : U) : Nonempty (V x ⊓ V y : X.Opens) := by
    obtain ⟨z, hz⟩ := nonempty_preirreducible_inter (V x).isOpen (V y).isOpen
      ⟨x.1, hxW x, x.2⟩ ⟨y.1, hxW y, y.2⟩
    exact ⟨⟨z, hz⟩⟩
  obtain ⟨s0, hs0, -⟩ := X.sheaf.existsUnique_gluing' V U (fun x ↦ homOfLE inf_le_right)
    (fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxW _, hy⟩) sf (by
      intro x y
      have := hinter x y
      have := hV x
      have := hV y
      apply germToFunctionField_injective X (V x ⊓ V y)
      change X.germToFunctionField _ (X.presheaf.map (homOfLE inf_le_left).op (sf x)) =
        X.germToFunctionField _ (X.presheaf.map (homOfLE inf_le_right).op (sf y))
      rw [germToFunctionField_res (U := V x), germToFunctionField_res (U := V y), hsf, hsf])
  obtain ⟨x⟩ := ‹Nonempty U›
  have := hV x
  refine ⟨s0, ?_⟩
  rw [← hsf x, ← hs0 x]
  exact (germToFunctionField_res (inf_le_right : V x ≤ U) _).symm

end Integral

section Dedekind

variable (R : CommRingCat.{u}) [IsDedekindDomain R]

/-- On `Spec R`, a nonzero rational function with `ord ≥ 0` at `x` (if `x` has codimension one)
lies in the stalk at `x`. -/
theorem mem_range_stalk (x : Spec R) (g : (Spec R).functionField) (hg : g ≠ 0)
    (h : coheight x = 1 → 0 ≤ ord g x) :
    g ∈ Set.range (algebraMap ((Spec R).presheaf.stalk x) (Spec R).functionField) := by
  let S := (Spec R).presheaf.stalk x
  have : x.asIdeal.IsPrime := x.isPrime
  let : Algebra R S := StructureSheaf.stalkAlgebra R x
  have : IsLocalization.AtPrime S x.asIdeal := StructureSheaf.IsLocalization.to_stalk R x
  by_cases hx : x.asIdeal = ⊥
  · have h0 : coheight x = 0 := by
      rw [← idealHeight_eq_coheight, hx]
      exact Ideal.height_eq_zero_iff_eq_bot.mpr rfl
    have hdim : ringKrullDim S = 0 := by
      rw [ringKrullDim_stalk_eq_coheight, h0]; rfl
    have : Ring.KrullDimLE 0 S := Ring.krullDimLE_iff.mpr hdim.le
    have hS : IsField S := Ring.KrullDimLE.isField_of_isDomain
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) g
    obtain ⟨c, hc⟩ := hS.mul_inv_cancel (nonZeroDivisors.ne_zero hb)
    refine ⟨a * c, ?_⟩
    have hb' : algebraMap S (Spec R).functionField b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    rw [map_mul, eq_div_iff hb', mul_assoc, ← map_mul, mul_comm c, hc, map_one, mul_one]
  · have : IsDiscreteValuationRing S :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hx S
    have hcoh : coheight x = 1 := by
      have := ringKrullDim_stalk_eq_coheight x
      rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at this
      exact_mod_cast this.symm
    have hord := h hcoh
    rw [le_ord_iff hcoh hg, ordHom] at hord
    rw [← RingHom.coe_range]
    refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := S) _ g fun v ↦ ?_
    have hv : v = IsDiscreteValuationRing.maximalIdeal S := by
      ext1
      exact (IsLocalRing.eq_maximalIdeal (v.isPrime.isMaximal v.ne_bot))
    subst hv
    rw [Ring.ordFrac_eq_valuation_inv] at hord
    rw [ofAdd_zero, WithZero.coe_one] at hord
    by_contra hc
    exact absurd hord (not_le.mpr (inv_lt_one_of_one_lt₀ (not_le.mp hc)))

/-- A section of the `𝒪_X`-module `𝒪_X` is a function. -/
def secOf {U : (Spec R).Opens} (s : Γ(SheafOfModules.unit (Spec R).ringCatSheaf, U)) :
    Γ(Spec R, U) := s

/-- Sections of `𝒪_X` on `U` as rational functions (`0` on the empty open). -/
def unitToFunctionField (U : (Spec R).Opens)
    (s : Γ(SheafOfModules.unit (Spec R).ringCatSheaf, U)) : (Spec R).functionField :=
  open scoped Classical in
  if _ : Nonempty U then (Spec R).germToFunctionField U (secOf R s) else 0

theorem unitToFunctionField_of_nonempty (U : (Spec R).Opens) [Nonempty U]
    (s : Γ(SheafOfModules.unit (Spec R).ringCatSheaf, U)) :
    unitToFunctionField R U s = (Spec R).germToFunctionField U (secOf R s) := by
  rw [unitToFunctionField, dif_pos ‹_›]

end Dedekind

/-- The closed point `(2)` of `Spec ℤ`. -/
def pointTwo : Spec (.of ℤ) :=
  ⟨Ideal.span {2}, (Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two⟩

theorem pointTwo_isMaximal : pointTwo.asIdeal.IsMaximal :=
  ((Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two).isMaximal (by simp)

theorem two_ne_zero_functionField : (2 : (Spec (.of ℤ)).functionField) ≠ 0 := by
  have key (R : CommRingCat.{0}) [IsDomain R] {r : R} (hr : r ≠ 0) :
      algebraMap R (Spec R).functionField r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr hr
  have := key (.of ℤ) (r := 2) two_ne_zero
  rwa [map_ofNat] at this

/-- `2` has order `0` away from `(2)`. -/
theorem ord_two_eq_zero (x : Spec (.of ℤ)) (hx : x ≠ pointTwo) :
    ord (2 : (Spec (.of ℤ)).functionField) x = 0 := by
  by_cases hc : coheight x = 1
  swap
  · exact ord_eq_zero_of_coheight_neq_one hc _
  have h2 : (2 : ℤ) ∉ x.asIdeal := fun h ↦ hx (PrimeSpectrum.ext
    (pointTwo_isMaximal.eq_of_le x.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr h)).symm)
  let S := (Spec (.of ℤ)).presheaf.stalk x
  have : x.asIdeal.IsPrime := x.isPrime
  let : Algebra ℤ S := StructureSheaf.stalkAlgebra _ x
  have : IsLocalization.AtPrime S x.asIdeal := StructureSheaf.IsLocalization.to_stalk _ x
  have : Ring.KrullDimLE 1 S := krullDimLE_of_coheight_le hc.le
  have hu : IsUnit (algebraMap ℤ S 2) := IsLocalization.map_units S (⟨2, h2⟩ : x.asIdeal.primeCompl)
  have h2K : (2 : (Spec (.of ℤ)).functionField) =
      algebraMap S (Spec (.of ℤ)).functionField (algebraMap ℤ S 2) := by
    rw [map_ofNat (algebraMap ℤ S) 2, map_ofNat]
  rw [ord_eq_iff hc two_ne_zero_functionField, ordHom, h2K, Ring.ordFrac_of_isUnit hu, ofAdd_zero,
    WithZero.coe_one]

/-- The principal divisor `div 2 = [(2)]` on `Spec ℤ`. -/
def divTwo : AlgebraicCycle (Spec (.of ℤ)) ℤ where
  toFun x := ord (2 : (Spec (.of ℤ)).functionField) x
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' _ _ := ⟨Set.univ, Filter.univ_mem,
    (Set.finite_singleton pointTwo).subset fun x hx ↦
      by_contra fun h ↦ hx.2 (ord_two_eq_zero x h)⟩

/-- `div 2` has multiplicity `1` at `(2)`, so it is not the zero divisor. -/
theorem divTwo_pointTwo : divTwo pointTwo = 1 := by
  have hc : coheight pointTwo = 1 := by
    rw [← idealHeight_eq_coheight]
    have : pointTwo.asIdeal.IsMaximal := pointTwo_isMaximal
    exact IsPrincipalIdealRing.height_eq_one_of_isMaximal (R := ℤ) _ Int.not_isField
  let S := (Spec (.of ℤ)).presheaf.stalk pointTwo
  have : pointTwo.asIdeal.IsPrime := pointTwo.isPrime
  let : Algebra ℤ S := StructureSheaf.stalkAlgebra _ pointTwo
  have : IsLocalization.AtPrime S pointTwo.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk _ pointTwo
  have : IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (CommRingCat.of ℤ)
      (P := pointTwo.asIdeal) (by simp [pointTwo]) S
  have hirr : Irreducible (algebraMap ℤ S 2) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal pointTwo.asIdeal S]
    change Ideal.map _ (Ideal.span {(2 : ℤ)}) = _
    rw [Ideal.map_span, Set.image_singleton]
  have h2K : (2 : (Spec (.of ℤ)).functionField) =
      algebraMap S (Spec (.of ℤ)).functionField (algebraMap ℤ S 2) := by
    rw [map_ofNat (algebraMap ℤ S) 2, map_ofNat]
  change ord (2 : (Spec (.of ℤ)).functionField) pointTwo = 1
  rw [ord_eq_iff hc two_ne_zero_functionField, ordHom, h2K, Ring.ordFrac_irreducible hirr]
  rfl

/-- `𝒪_X ≅ O(0)` on `X = Spec R`, `R` a Dedekind domain: a section is its rational function. -/
def unitDivisorSheafIsoZero (R : CommRingCat.{u}) [IsDedekindDomain R] :
    Scheme.Modules.DivisorSheafIso (SheafOfModules.unit (Spec R).ringCatSheaf)
      (0 : AlgebraicCycle (Spec R) ℤ) where
  toFun := unitToFunctionField R
  mem U s := by
    by_cases h : Nonempty U
    · rw [unitToFunctionField_of_nonempty]
      intro hs x hx
      have hs0 : secOf R s ≠ 0 := fun h0 ↦ hs (by rw [h0, map_zero])
      have := ord_le_smul hx hs0 (1 : (Spec R).functionField)
      rw [ord_one_eq_zero, Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra] at this
      simpa using this
    · rw [unitToFunctionField, dif_neg h]
      exact zero_mem_divisorSections _ _
  bijective U _ := by
    constructor
    · intro s t hst
      have := congrArg Subtype.val hst
      simp only [unitToFunctionField_of_nonempty] at this
      exact germToFunctionField_injective (Spec R) U this
    · rintro ⟨f, hf⟩
      by_cases hf0 : f = 0
      · subst hf0
        exact ⟨0, Subtype.ext ((unitToFunctionField_of_nonempty R U 0).trans (map_zero _))⟩
      obtain ⟨s, hs⟩ := exists_section_of_mem_stalks U f fun x hx ↦
        mem_range_stalk R x f hf0 fun _ ↦ by simpa using hf hf0 x hx
      exact ⟨s, Subtype.ext ((unitToFunctionField_of_nonempty R U s).trans hs)⟩
  map_add U s t := by
    by_cases h : Nonempty U
    · simp only [unitToFunctionField_of_nonempty]
      exact map_add _ _ _
    · simp [unitToFunctionField, dif_neg h]
  map_smul U _ a s := by
    simp only [unitToFunctionField_of_nonempty]
    exact map_mul _ a (secOf R s)
  map_restrict U V h _ s := by
    have : Nonempty U := ⟨⟨_, h (Classical.arbitrary V).2⟩⟩
    simp only [unitToFunctionField_of_nonempty]
    exact germToFunctionField_res h (secOf R s)

/-- `M ≅ O(D)` gives `M ≅ O(D + div g)` through `f ↦ f / g`. -/
def twist {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {M : X.Modules}
    {D D' : AlgebraicCycle X ℤ} (e : M.DivisorSheafIso D) {g : X.functionField}
    (hg : g ≠ 0) (h : ∀ x, D' x = D x + ord g x) : M.DivisorSheafIso D' := by
  have hmem (U : X.Opens) (f : X.functionField) :
      f ∈ divisorSections D U ↔ f * g⁻¹ ∈ divisorSections D' U := by
    by_cases hf : f = 0
    · simp [divisorSections, hf]
    have hfg : f * g⁻¹ ≠ 0 := mul_ne_zero hf (inv_ne_zero hg)
    simp only [divisorSections, Set.mem_ofPred_eq, ne_eq, hf, hfg, not_false_eq_true,
      forall_const, h, ord_mul hf (inv_ne_zero hg), ord_inv_eq_neg hg]
    exact forall₂_congr fun x _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine { toFun := fun U s ↦ e.toFun U s * g⁻¹,
           mem := fun U s ↦ (hmem U _).mp (e.mem U s),
           bijective := fun U _ ↦ ⟨fun s t hst ↦ ?_, fun f ↦ ?_⟩,
           map_add := fun U s t ↦ by rw [e.map_add, add_mul],
           map_smul := fun U _ a s ↦ by rw [e.map_smul, mul_assoc],
           map_restrict := fun U V hUV _ s ↦ by rw [e.map_restrict] }
  · refine (e.bijective U).1 (Subtype.ext ?_)
    exact mul_right_cancel₀ (inv_ne_zero hg) (congrArg Subtype.val hst)
  · obtain ⟨s, hs⟩ := (e.bijective U).2
      ⟨f.1 * g, (hmem U _).mpr (by rw [mul_inv_cancel_right₀ hg]; exact f.2)⟩
    refine ⟨s, Subtype.ext ?_⟩
    change e.toFun U s * g⁻¹ = f.1
    rw [show e.toFun U s = f.1 * g from congrArg Subtype.val hs, mul_inv_cancel_right₀ hg]

/-- `div 2` is a genuine Weil divisor of `Spec ℤ`: supported on the closed point `(2)`, and
nonzero (multiplicity `1` there). -/
theorem divTwo_mem_weilDivisors_and_ne_zero :
    divTwo ∈ weilDivisors (Spec (.of ℤ)) ∧ divTwo ≠ 0 := by
  refine ⟨fun x hx ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl : x = pointTwo := by_contra fun h ↦ hx (ord_two_eq_zero x h)
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr pointTwo_isMaximal
  · have := divTwo_pointTwo
    rw [h] at this
    exact zero_ne_one this

end AlgebraicGeometry.Scheme.DivisorSheafIsoPrep

namespace AlgebraicGeometry.Scheme

/-- **`𝒪 ≅ O(div 2)` on `Spec ℤ`**: sections of `O([(2)])` are the rationals with at most a simple
pole at `2`; `s ↦ s / 2` identifies them with `𝒪`. A line bundle identified with `O(D)` for the
nonzero Weil divisor `D = div 2 = [(2)]` (`divTwo_mem_weilDivisors_and_ne_zero`), on the
one-dimensional integral scheme `Spec ℤ`.
Catalogue: nt-def-weil-divisor-group-and-picard-group. -/
def divTwoIso_prepWitness :
    Modules.DivisorSheafIso (SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf)
      DivisorSheafIsoPrep.divTwo :=
  DivisorSheafIsoPrep.twist (DivisorSheafIsoPrep.unitDivisorSheafIsoZero (.of ℤ))
    DivisorSheafIsoPrep.two_ne_zero_functionField fun x ↦ by
      change ord _ x = 0 + ord _ x
      rw [zero_add]

end AlgebraicGeometry.Scheme

