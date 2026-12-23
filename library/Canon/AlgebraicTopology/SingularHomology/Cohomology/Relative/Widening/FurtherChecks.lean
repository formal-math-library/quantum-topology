import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Canon.AlgebraicTopology.SingularHomology.Cohomology.Relative
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat


universe u

noncomputable section

namespace TopPair.RelativeCohomologyFurtherChecks

open CategoryTheory Limits Simplicial

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R) (P : TopPair.{u})

def cochainRestriction :
    TopPair.singularCochainComplex R M P ⟶ TopCat.singularCochainComplex R M P.fst :=
  (((linearYoneda R (ModuleCat.{u} R)).obj M).mapHomologicalComplex _).map
    ((HomologicalComplex.opFunctor _ _).map
      (cokernel.π ((TopCat.singularChainComplex R).map P.map)).op)

theorem cochainRestriction_f_apply (n : ℕ)
    (φ : (TopPair.singularChainComplex R P).X n ⟶ M) :
    ((cochainRestriction R M P).f n).hom φ =
      (cokernel.π ((TopCat.singularChainComplex R).map P.map)).f n ≫ φ :=
  rfl

theorem cochainRestriction_f_injective (n : ℕ) :
    Function.Injective ((cochainRestriction R M P).f n).hom := by
  intro φ ψ h
  exact (cancel_epi ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f n)).1 h

theorem mem_range_cochainRestriction_f_iff (n : ℕ)
    (φ : ((TopCat.singularChainComplex R).obj P.fst).X n ⟶ M) :
    φ ∈ Set.range ((cochainRestriction R M P).f n).hom ↔
      ∀ τ : (TopCat.toSSet.obj P.snd) _⦋n⦌,
        (TopCat.toSSet.obj P.fst).ιChainComplex (R := ModuleCat.of R R)
          ((TopCat.toSSet.map P.map).app _ τ) ≫ φ = 0 := by
  have hπ : ((TopCat.singularChainComplex R).map P.map).f n ≫
      (cokernel.π ((TopCat.singularChainComplex R).map P.map)).f n = 0 := by
    rw [← HomologicalComplex.comp_f, cokernel.condition, HomologicalComplex.zero_f]
  constructor
  · rintro ⟨ψ, rfl⟩ τ
    have h3 : ((TopCat.singularChainComplex R).map P.map).f n ≫
        (cokernel.π ((TopCat.singularChainComplex R).map P.map)).f n ≫
          (ψ : (TopPair.singularChainComplex R P).X n ⟶ M) = 0 :=
      (Category.assoc _ _ _).symm.trans ((hπ =≫ _).trans zero_comp)
    exact (SSet.ι_chainComplexMap_f_assoc _ _ (TopCat.toSSet.map P.map) (ModuleCat.of R R) τ
      ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f n ≫
        (ψ : (TopPair.singularChainComplex R P).X n ⟶ M))).symm.trans
      ((congrArg (fun g => (TopCat.toSSet.obj P.snd).ιChainComplex
        (R := ModuleCat.of R R) τ ≫ g) h3).trans comp_zero)
  · intro h
    have h0 : ((TopCat.singularChainComplex R).map P.map).f n ≫ φ = 0 :=
      SSet.chainComplex_hom_ext fun τ =>
        (SSet.ι_chainComplexMap_f_assoc _ _ (TopCat.toSSet.map P.map) (ModuleCat.of R R) τ
          φ).trans ((h τ).trans comp_zero.symm)
    let hc := CokernelCofork.mapIsColimit _
      (cokernelIsCokernel ((TopCat.singularChainComplex R).map P.map))
      (HomologicalComplex.eval _ _ n)
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hc φ h0
    exact ⟨l, hl⟩

theorem cochainRestriction_comm (n : ℕ) :
    (cochainRestriction R M P).f n ≫ (TopCat.singularCochainComplex R M P.fst).d n (n + 1) =
      (TopPair.singularCochainComplex R M P).d n (n + 1) ≫
        (cochainRestriction R M P).f (n + 1) :=
  (cochainRestriction R M P).comm n (n + 1)

theorem cochainRestriction_d_apply (n : ℕ)
    (φ : (TopPair.singularCochainComplex R M P).X n) :
    ((TopCat.singularCochainComplex R M P.fst).d n (n + 1)).hom
        (((cochainRestriction R M P).f n).hom φ) =
      ((cochainRestriction R M P).f (n + 1)).hom
        (((TopPair.singularCochainComplex R M P).d n (n + 1)).hom φ) :=
  congrArg (fun g => g.hom φ) (cochainRestriction_comm R M P n)

section Comparison

variable (M₀ : Type u) [AddCommGroup M₀] [Module R M₀]

def simplexChain (X : TopCat.{u}) {k : ℕ} (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    ModuleCat.of R R ⟶ ((TopCat.singularChainComplex R).obj X).X k :=
  (TopCat.toSSet.obj X).ιChainComplex σ

theorem simplexChain_ext (X : TopCat.{u}) {k : ℕ} {T : ModuleCat.{u} R}
    {f g : ((TopCat.singularChainComplex R).obj X).X k ⟶ T}
    (h : ∀ σ, simplexChain R X σ ≫ f = simplexChain R X σ ≫ g) : f = g :=
  SSet.chainComplex_hom_ext h

theorem simplexChain_d (X : TopCat.{u}) {k : ℕ} (σ : (TopCat.toSSet.obj X) _⦋k + 1⦌) :
    simplexChain R X σ ≫ ((TopCat.singularChainComplex R).obj X).d (k + 1) k =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
        simplexChain R X ((TopCat.toSSet.obj X).map (SimplexCategory.δ i).op σ) :=
  SSet.ιChainComplex_d _ _ σ

theorem simplexChain_map {Y X : TopCat.{u}} (f : Y ⟶ X) {k : ℕ}
    (τ : (TopCat.toSSet.obj Y) _⦋k⦌) :
    simplexChain R Y τ ≫ ((TopCat.singularChainComplex R).map f).f k =
      simplexChain R X ((TopCat.toSSet.map f).app _ τ) :=
  SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map f) _ τ

def simplexEval (X : TopCat.{u}) (k : ℕ) :
    (((TopCat.singularChainComplex R).obj X).X k ⟶ ModuleCat.of R M₀) →ₗ[R]
      ((TopCat.toSSet.obj X) _⦋k⦌ → M₀) where
  toFun g σ := (simplexChain R X σ ≫ g).hom 1
  map_add' _ _ := funext fun σ => by
    simp only [Preadditive.comp_add, ModuleCat.hom_add, LinearMap.add_apply, Pi.add_apply]
  map_smul' _ _ := funext fun σ => by
    simp only [Linear.comp_smul, ModuleCat.hom_smul, LinearMap.smul_apply, Pi.smul_apply,
      RingHom.id_apply]

theorem simplexEval_injective (X : TopCat.{u}) (k : ℕ) :
    Function.Injective (simplexEval R M₀ X k) := fun _ _ hgh =>
  simplexChain_ext R X fun σ => ModuleCat.hom_ext (LinearMap.ext_ring (congrFun hgh σ))

theorem simplexEval_surjective (X : TopCat.{u}) (k : ℕ) :
    Function.Surjective (simplexEval R M₀ X k) := by
  intro f
  refine ⟨Cofan.IsColimit.desc ((TopCat.toSSet.obj X).isColimitChainComplexXCofan
      (ModuleCat.of R R) k) fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton R M₀ (f σ)),
    funext fun σ => ?_⟩
  have h := Cofan.IsColimit.fac ((TopCat.toSSet.obj X).isColimitChainComplexXCofan
      (ModuleCat.of R R) k) (fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton R M₀ (f σ))) σ
  exact (congrArg (fun φ : ModuleCat.of R R ⟶ ModuleCat.of R M₀ => φ.hom (1 : R)) h).trans
    (one_smul R (f σ))

theorem simplexEval_d (X : TopCat.{u}) (k : ℕ)
    (g : ((TopCat.singularChainComplex R).obj X).X k ⟶ ModuleCat.of R M₀)
    (σ : (TopCat.toSSet.obj X) _⦋k + 1⦌) :
    simplexEval R M₀ X (k + 1) (((TopCat.singularChainComplex R).obj X).d (k + 1) k ≫ g) σ =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
        simplexEval R M₀ X k g ((TopCat.toSSet.obj X).map (SimplexCategory.δ i).op σ) := by
  change (simplexChain R X σ ≫ _ ≫ g).hom 1 = _
  rw [← Category.assoc, simplexChain_d, Preadditive.sum_comp, ModuleCat.hom_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.zsmul_comp, ModuleCat.hom_zsmul, LinearMap.smul_apply]
  rfl

variable {X : TopCat.{u}} (A : Set X)

def cochainComparison (k : ℕ) :
    (TopPair.singularCochainComplex R (ModuleCat.of R M₀) (TopPair.ofSubset A)).X k →ₗ[R]
      ((TopCat.toSSet.obj X) _⦋k⦌ → M₀) :=
  simplexEval R M₀ X k ∘ₗ
    ((cochainRestriction R (ModuleCat.of R M₀) (TopPair.ofSubset A)).f k).hom

theorem cochainComparison_injective (k : ℕ) :
    Function.Injective (cochainComparison R M₀ A k) :=
  (simplexEval_injective R M₀ X k).comp
    (cochainRestriction_f_injective R (ModuleCat.of R M₀) (TopPair.ofSubset A) k)

theorem mem_relativeSingularCochains_iff (k : ℕ) (f : (TopCat.toSSet.obj X) _⦋k⦌ → M₀) :
    f ∈ AlgebraicTopology.relativeSingularCochains R M₀ X {A} k ↔
      ∃ ψ, cochainComparison R M₀ A k ψ = f := by
  simp only [AlgebraicTopology.relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.proj_apply, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro hf
    obtain ⟨g, rfl⟩ := simplexEval_surjective R M₀ X k f
    obtain ⟨ψ, hψ⟩ := (mem_range_cochainRestriction_f_iff R (ModuleCat.of R M₀)
      (TopPair.ofSubset A) k g).2 fun τ => ModuleCat.hom_ext (LinearMap.ext_ring (by
        refine (hf _ ?_).trans rfl
        rintro _ ⟨z, rfl⟩
        exact ((TopCat.of A).toSSetObjEquiv _ τ z).2))
    exact ⟨ψ, congrArg (simplexEval R M₀ X k) hψ⟩
  · rintro ⟨ψ, rfl⟩ σ hσ
    let τ : (TopCat.toSSet.obj (TopCat.of A)) _⦋k⦌ := ((TopCat.of A).toSSetObjEquiv _).symm
      ⟨fun z => ⟨X.toSSetObjEquiv _ σ z, hσ ⟨z, rfl⟩⟩,
        (X.toSSetObjEquiv _ σ).continuous.subtype_mk _⟩
    have hτ : (TopCat.toSSet.map (TopPair.ofSubset A).map).app _ τ = σ :=
      (X.toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl)
    have h0 := (mem_range_cochainRestriction_f_iff R (ModuleCat.of R M₀) (TopPair.ofSubset A) k
      _).1 ⟨ψ, rfl⟩ τ
    rw [hτ] at h0
    exact (congrArg (fun φ => φ.hom (1 : R)) h0).trans rfl

theorem singularCochainCoboundary_cochainComparison (k : ℕ)
    (ψ : (TopPair.singularCochainComplex R (ModuleCat.of R M₀) (TopPair.ofSubset A)).X k) :
    AlgebraicTopology.singularCochainCoboundary R M₀ X k (cochainComparison R M₀ A k ψ) =
      (-1 : ℤ) ^ k • cochainComparison R M₀ A (k + 1)
        (((TopPair.singularCochainComplex R (ModuleCat.of R M₀)
          (TopPair.ofSubset A)).d k (k + 1)).hom ψ) := by
  have e : ∀ φ : (TopPair.singularChainComplex R (TopPair.ofSubset A)).X k ⟶
      ModuleCat.of R M₀,
      (cokernel.π ((TopCat.singularChainComplex R).map (TopPair.ofSubset A).map)).f (k + 1) ≫
        (TopPair.singularChainComplex R (TopPair.ofSubset A)).d (k + 1) k ≫ φ =
      ((TopCat.singularChainComplex R).obj X).d (k + 1) k ≫
        (cokernel.π ((TopCat.singularChainComplex R).map (TopPair.ofSubset A).map)).f k ≫ φ :=
    fun φ => by
      rw [← Category.assoc, HomologicalComplex.Hom.comm
        (cokernel.π ((TopCat.singularChainComplex R).map (TopPair.ofSubset A).map)) (k + 1) k]
      exact Category.assoc _ _ _
  have h1 : ∀ σ, cochainComparison R M₀ A (k + 1)
      (((TopPair.singularCochainComplex R (ModuleCat.of R M₀)
        (TopPair.ofSubset A)).d k (k + 1)).hom ψ) σ =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
        cochainComparison R M₀ A k ψ ((TopCat.toSSet.obj X).map (SimplexCategory.δ i).op σ) :=
    fun σ => (congrArg (fun g => simplexEval R M₀ X (k + 1) g σ) (e ψ)).trans
      (simplexEval_d R M₀ X k _ σ)
  ext σ
  simp only [AlgebraicTopology.singularCochainCoboundary, LinearMap.smul_apply,
    LinearMap.sum_apply, Finset.sum_apply, LinearMap.funLeft_apply, Pi.smul_apply]
  rw [h1]

theorem neg_one_pow_smul_smul {V : Type*} [AddCommGroup V] (k : ℕ) (v : V) :
    (-1 : ℤ) ^ k • (-1 : ℤ) ^ k • v = v := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

theorem cochainComparison_mem_relativeSingularCocycles_iff (n : ℕ)
    (ψ : (TopPair.singularCochainComplex R (ModuleCat.of R M₀) (TopPair.ofSubset A)).X n) :
    cochainComparison R M₀ A n ψ ∈ AlgebraicTopology.relativeSingularCocycles R M₀ X {A} n ↔
      ((TopPair.singularCochainComplex R (ModuleCat.of R M₀)
        (TopPair.ofSubset A)).d n (n + 1)).hom ψ = 0 := by
  rw [AlgebraicTopology.relativeSingularCocycles, Submodule.mem_inf,
    AlgebraicTopology.singularCocycles, LinearMap.mem_ker,
    singularCochainCoboundary_cochainComparison]
  refine ⟨fun h => cochainComparison_injective R M₀ A (n + 1) ?_, fun h => ⟨
    (mem_relativeSingularCochains_iff R M₀ A n _).2 ⟨ψ, rfl⟩, by rw [h, map_zero, smul_zero]⟩⟩
  rw [map_zero, ← neg_one_pow_smul_smul n (cochainComparison R M₀ A (n + 1) _), h.2,
    smul_zero]

theorem cochainComparison_mem_relativeSingularCoboundaries_iff (n : ℕ)
    (ψ : (TopPair.singularCochainComplex R (ModuleCat.of R M₀) (TopPair.ofSubset A)).X n) :
    cochainComparison R M₀ A n ψ ∈ AlgebraicTopology.relativeSingularCoboundaries R M₀ X {A} n ↔
      ψ ∈ LinearMap.range ((TopPair.singularCochainComplex R (ModuleCat.of R M₀)
        (TopPair.ofSubset A)).sc n).f.hom := by
  change _ ↔ ψ ∈ LinearMap.range ((TopPair.singularCochainComplex R (ModuleCat.of R M₀)
    (TopPair.ofSubset A)).d ((ComplexShape.up ℕ).prev n) n).hom
  cases n with
  | zero =>
    rw [CochainComplex.prev_nat_zero, HomologicalComplex.shape _ _ _
      (fun h => Nat.succ_ne_zero _ h), ModuleCat.hom_zero, LinearMap.range_zero,
      Submodule.mem_bot]
    change cochainComparison R M₀ A 0 ψ ∈ (⊥ : Submodule R _) ↔ _
    rw [Submodule.mem_bot]
    exact ⟨fun h => cochainComparison_injective R M₀ A 0 (h.trans (map_zero _).symm),
      fun h => h ▸ map_zero _⟩
  | succ m =>
    rw [CochainComplex.prev_nat_succ]
    change cochainComparison R M₀ A (m + 1) ψ ∈ (AlgebraicTopology.relativeSingularCochains
      R M₀ X {A} m).map (AlgebraicTopology.singularCochainCoboundary R M₀ X m) ↔ _
    constructor
    · rintro ⟨c, hc, hcψ⟩
      obtain ⟨x, rfl⟩ := (mem_relativeSingularCochains_iff R M₀ A m c).1 hc
      rw [singularCochainCoboundary_cochainComparison, ← map_zsmul] at hcψ
      exact ⟨(-1 : ℤ) ^ m • x, by
        rw [map_zsmul]
        exact cochainComparison_injective R M₀ A (m + 1) hcψ⟩
    · rintro ⟨x, rfl⟩
      refine ⟨(-1 : ℤ) ^ m • cochainComparison R M₀ A m x,
        zsmul_mem ((mem_relativeSingularCochains_iff R M₀ A m _).2 ⟨x, rfl⟩) _, ?_⟩
      rw [map_zsmul, singularCochainCoboundary_cochainComparison, neg_one_pow_smul_smul]

def singularCohomologyEquivRelative (n : ℕ) :
    TopPair.singularCohomology R (ModuleCat.of R M₀) (TopPair.ofSubset A) n ≃ₗ[R]
      AlgebraicTopology.relativeSingularCohomology R M₀ X {A} n := by
  let S := (TopPair.singularCochainComplex R (ModuleCat.of R M₀) (TopPair.ofSubset A)).sc n
  have hker : ∀ ψ, ψ ∈ LinearMap.ker S.g.hom ↔ ((TopPair.singularCochainComplex R
      (ModuleCat.of R M₀) (TopPair.ofSubset A)).d n (n + 1)).hom ψ = 0 := fun ψ => by
    change ((TopPair.singularCochainComplex R (ModuleCat.of R M₀) (TopPair.ofSubset A)).d n
      ((ComplexShape.up ℕ).next n)).hom ψ = 0 ↔ _
    rw [CochainComplex.next]
  let f := (cochainComparison R M₀ A n).restrict (p := LinearMap.ker S.g.hom)
    (q := AlgebraicTopology.relativeSingularCocycles R M₀ X {A} n) fun ψ hψ =>
      (cochainComparison_mem_relativeSingularCocycles_iff R M₀ A n ψ).2 ((hker ψ).1 hψ)
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => Subtype.ext (cochainComparison_injective R M₀ A n
      (congrArg Subtype.val hab)), fun z => ?_⟩
    obtain ⟨ψ, hψ⟩ := (mem_relativeSingularCochains_iff R M₀ A n z.1).1 z.2.1
    have hz := z.2
    rw [← hψ] at hz
    exact ⟨⟨ψ, (hker ψ).2
      ((cochainComparison_mem_relativeSingularCocycles_iff R M₀ A n ψ).1 hz)⟩, Subtype.ext hψ⟩
  let e := LinearEquiv.ofBijective f hf
  refine S.moduleCatHomologyIso.toLinearEquiv ≪≫ₗ Submodule.Quotient.equiv _ _ e ?_
  ext z
  rw [Submodule.mem_map, Submodule.mem_comap]
  constructor
  · rintro ⟨w, ⟨x, rfl⟩, rfl⟩
    exact (cochainComparison_mem_relativeSingularCoboundaries_iff R M₀ A n _).2 ⟨x, rfl⟩
  · intro hz
    have h1 : cochainComparison R M₀ A n (e.symm z).1 = z.1 :=
      congrArg Subtype.val (e.apply_symm_apply z)
    have hz' : cochainComparison R M₀ A n (e.symm z).1 ∈
        AlgebraicTopology.relativeSingularCoboundaries R M₀ X {A} n := by
      rw [h1]
      exact hz
    obtain ⟨x, hx⟩ := (cochainComparison_mem_relativeSingularCoboundaries_iff R M₀ A n _).1 hz'
    exact ⟨e.symm z, ⟨x, Subtype.ext hx⟩, e.apply_symm_apply z⟩

theorem singularCohomologyEquivRelative_homologyπ (n : ℕ)
    (z : LinearMap.ker ((TopPair.singularCochainComplex R (ModuleCat.of R M₀)
      (TopPair.ofSubset A)).sc n).g.hom)
    (hz : cochainComparison R M₀ A n z.1 ∈
      AlgebraicTopology.relativeSingularCocycles R M₀ X {A} n) :
    singularCohomologyEquivRelative R M₀ A n
      (((TopPair.singularCochainComplex R (ModuleCat.of R M₀) (TopPair.ofSubset A)).sc n).homologyπ
        (((TopPair.singularCochainComplex R (ModuleCat.of R M₀)
          (TopPair.ofSubset A)).sc n).moduleCatCyclesIso.inv z)) =
      Submodule.Quotient.mk ⟨cochainComparison R M₀ A n z.1, hz⟩ := by
  refine (congrArg (singularCohomologyEquivRelative R M₀ A n)
    (ShortComplex.moduleCatCyclesIso_inv_π_apply _ z)).trans ?_
  simp only [singularCohomologyEquivRelative]
  erw [LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, Iso.inv_hom_id_apply]
  rfl

end Comparison

end TopPair.RelativeCohomologyFurtherChecks
