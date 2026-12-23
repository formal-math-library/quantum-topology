import Canon.AlgebraicTopology.SingularHomology.Cohomology.Relative
import Canon.AlgebraicTopology.SingularHomology.Cohomology.Relative.Widening.FurtherChecks
import Canon.AlgebraicTopology.SingularHomology.ReducedCohomology
import Canon.Lemmas.SingularHomology.DualAugmented
import Canon.Models.FirstHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.Topology.Separation.Connected

universe u

open CategoryTheory Limits MonoidalCategory HomologicalComplex Simplicial
open scoped TensorProduct

namespace SingularHomology.Cohomology.Relative.Sanity

/-- The one-point space. -/
abbrev pt : TopCat.{u} := TopCat.of PUnit.{u + 1}

instance : Unique pt.{u} := inferInstanceAs (Unique PUnit)

/-- The empty space. -/
abbrev emp : TopCat.{u} := TopCat.of PEmpty.{u + 1}

/-- The two-point discrete space `S⁰`. -/
abbrev two : TopCat.{0} := TopCat.of Bool

instance : DiscreteTopology two := inferInstanceAs (DiscreteTopology Bool)

/-- The chain complex of `ℤ`-modules with `ℤ` in every degree `n ≥ 0` and zero differentials. -/
abbrev exC : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of (fun _ => ModuleCat.of ℤ ℤ) (fun _ => 0) (fun _ => zero_comp)

/-- `exC ⊗ ℤ`. -/
abbrev exT : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((tensorRight (ModuleCat.of ℤ ℤ)).mapHomologicalComplex _).obj exC

/-- `Hom_ℤ(exC, ℤ)`. -/
abbrev exD : HomologicalComplex (ModuleCat.{0} ℤ) (ComplexShape.down ℕ).symm :=
  (((linearYoneda ℤ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).mapHomologicalComplex _).obj exC.op

/-- The map `ℤ → Z₀(exC ⊗ ℤ)`, `1 ↦ 1 ⊗ 1`. -/
noncomputable def exCycleMap : ModuleCat.of ℤ ℤ ⟶ exT.cycles 0 :=
  exT.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (exT.X 0)
    ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)))) 0 ChainComplex.next_nat_zero
    (by rw [exT.shape 0 0 (fun h => absurd (h : _ + 1 = 0) (Nat.succ_ne_zero _))]; exact comp_zero)

/-- The cycle `1 ⊗ 1 ∈ Z₀(exC ⊗ ℤ)`. -/
noncomputable def exCycle : exT.cycles 0 := exCycleMap.hom 1

/-- The map `ℤ → Z⁰(Hom_ℤ(exC, ℤ))`, `1 ↦ 𝟙`. -/
noncomputable def exCocycleMap : ModuleCat.of ℤ ℤ ⟶ exD.cycles 0 :=
  exD.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (exD.X 0)
    (𝟙 (ModuleCat.of ℤ ℤ) : exC.X 0 ⟶ ModuleCat.of ℤ ℤ))) 1 (ComplexShape.next_eq' _ rfl)
    (by
      have h0 : exC.d 1 0 = 0 :=
        ChainComplex.of_d (fun _ => ModuleCat.of ℤ ℤ) (fun _ => (0 : ModuleCat.of ℤ ℤ ⟶ _)) 0
      have h1 : exD.d 0 1 = 0 := by
        change ((linearYoneda ℤ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map (exC.d 1 0).op = 0
        rw [h0, op_zero, Functor.map_zero]
      rw [h1]
      exact comp_zero)

/-- The cocycle `𝟙 : ℤ → ℤ` in `Z⁰(Hom_ℤ(exC, ℤ))`. -/
noncomputable def exCocycle : exD.cycles 0 := exCocycleMap.hom 1

/-- Elementwise form of `ShortComplex.π_descHomology` in `ModuleCat`. -/
theorem descHomology_π_apply {R : Type u} [Ring R] (S : ShortComplex (ModuleCat.{u} R))
    {A : ModuleCat.{u} R} (k : S.cycles ⟶ A) (hk : S.toCycles ≫ k = 0) (x : S.cycles) :
    (S.descHomology k hk).hom (S.homologyπ.hom x) = k.hom x :=
  congrArg (fun φ => φ.hom x) (S.π_descHomology k hk)

/-- `ModuleCat.ofHom F.flip` applied twice, in `ModuleCat`. -/
theorem hom_ofHom_flip_apply {R : Type u} [CommRing R] {A B C : Type u} [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (F : A →ₗ[R] B →ₗ[R] C) (b : B) (a : A) : (ModuleCat.ofHom F.flip).hom b a = F a b :=
  rfl

/-- The augmentation of the point is an isomorphism `C₀(pt) ≅ R`. -/
theorem isIso_singularAugmentation_pt (R : Type u) [CommRing R] :
    IsIso (TopCat.singularAugmentation R pt.{u}) := by
  have hx (a b : (TopCat.toSSet.obj pt.{u}) _⦋0⦌) : a = b :=
    (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)
  let x₀ : (TopCat.toSSet.obj pt.{u}) _⦋0⦌ :=
    (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ default)
  refine ⟨⟨(TopCat.toSSet.obj pt).ιChainComplex x₀, ?_, by simp⟩⟩
  refine SSet.chainComplex_hom_ext fun x ↦ ?_
  rw [hx x x₀]
  simp

/-- `H⁰(X; ℤ) ≠ 0` for a nonempty space `X`: the augmentation is a nonzero `0`-cocycle. -/
theorem nontrivial_singularCochainComplex_homology_zero (X : TopCat.{0}) [Nonempty X] :
    Nontrivial ((TopCat.singularCochainComplex ℤ (ModuleCat.of ℤ ℤ) X).homology 0) := by
  let K := TopCat.singularCochainComplex ℤ (ModuleCat.of ℤ ℤ) X
  obtain ⟨p⟩ := ‹Nonempty X›
  rw [← not_subsingleton_iff_nontrivial]
  intro hs
  have hz : IsZero (K.homology 0) := @ModuleCat.isZero_of_subsingleton _ _ _ hs
  have hS : (K.sc 0).Exact := (exactAt_iff K 0).1 ((exactAt_iff_isZero_homology K 0).2 hz)
  have hw : ((TopCat.singularChainComplex ℤ).obj X).d 1 0 ≫ TopCat.singularAugmentation ℤ X = 0 :=
    (TopCat.augmentedSingularChainComplex ℤ X).d_comp_d 2 1 0
  have hn : (ComplexShape.down ℕ).symm.next 0 = 1 := ComplexShape.next_eq' _ rfl
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hS (TopCat.singularAugmentation ℤ X)
    (by
      change ((TopCat.singularChainComplex ℤ).obj X).d ((ComplexShape.down ℕ).symm.next 0) 0 ≫
        TopCat.singularAugmentation ℤ X = 0
      rw [hn]
      exact hw)
  have hf : (K.sc 0).f = 0 := K.shape _ _ (fun h => absurd (h : _ + 1 = 0) (Nat.succ_ne_zero _))
  rw [hf] at hy
  have hε : TopCat.singularAugmentation ℤ X = 0 := hy.symm
  have h1 := TopCat.ιChainComplex_singularAugmentation ℤ X (TopCat.toSSetObj₀Equiv.symm p)
  rw [hε, comp_zero] at h1
  have := congrArg (fun g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => g.hom (1 : ℤ)) h1
  simp at this

/-- In the discrete space `S⁰` every singular `1`-simplex is constant, so `∂₁ = 0`. -/
theorem chainComplex_d_one_zero_two :
    ((TopCat.toSSet.obj two).chainComplex (ModuleCat.of ℤ ℤ)).d 1 0 = 0 := by
  refine SSet.chainComplex_hom_ext fun y ↦ ?_
  have hp : ∀ i : Fin 2, TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj two).δ i y) ∈
      Set.range (two.toSSetObjEquiv _ y) := fun i ↦ ⟨_, rfl⟩
  have h : (TopCat.toSSet.obj two).δ (0 : Fin 2) y = (TopCat.toSSet.obj two).δ (1 : Fin 2) y :=
    TopCat.toSSetObj₀Equiv.injective
      ((isPreconnected_range (ContinuousMap.continuous _)).subsingleton (hp 0) (hp 1))
  rw [SSet.ιChainComplex_d (n := 0), Fin.sum_univ_two, comp_zero, h]
  simp

/-- Degenerate case `A = X`: `Hⁿ(X, X; M) = 0`. Fails if the cochains of the ambient space are
used in place of those of the pair (`H⁰(pt; M) = M`).
Catalogue: ht-def-relative-cohomology-group. -/
theorem isZero_singularCohomology_diag (R : Type u) [CommRing R] (M : ModuleCat.{u} R)
    (X : TopCat.{u}) (n : ℕ) :
    IsZero (TopPair.singularCohomology R M (TopPair.diag.obj X) n) := by
  have : Epi ((TopCat.singularChainComplex R).map (TopPair.diag.obj X).map) := by
    change Epi ((TopCat.singularChainComplex R).map (𝟙 X))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  have h : IsZero ((TopPair.singularChainComplex R (TopPair.diag.obj X)).X n) :=
    (HomologicalComplex.eval _ _ n).map_isZero (isZero_cokernel_of_epi _)
  exact (ExactAt.of_isZero (K := TopPair.singularCochainComplex R M (TopPair.diag.obj X))
    (i := n) (((linearYoneda R (ModuleCat.{u} R)).obj M).map_isZero h.op)).isZero_homology

/-- Agreement, case `A = ∅`: `Hⁿ(X, ∅; M) ≅ Hⁿ(X; M)`, the cohomology of
`TopCat.singularCochainComplex` in the same degree. Fails under a degree shift.
Catalogue: ht-def-relative-cohomology-group. -/
theorem nonempty_singularCohomology_ofTopCat_iso (R : Type u) [CommRing R]
    (M : ModuleCat.{u} R) (X : TopCat.{u}) (n : ℕ) :
    Nonempty (TopPair.singularCohomology R M (TopPair.ofTopCat X) n ≅
      (TopCat.singularCochainComplex R M X).homology n) := by
  have h : (TopCat.singularChainComplex R).map (TopPair.ofTopCat X).map = 0 :=
    HomologicalComplex.hom_ext _ _ fun _ ↦ SSet.chainComplex_hom_ext fun x ↦
      PEmpty.elim ((TopCat.toSSetObjEquiv _ _ x) (stdSimplex.vertex 0))
  let e : TopPair.singularChainComplex R (TopPair.ofTopCat X) ≅
      (TopCat.singularChainComplex R).obj X :=
    cokernelIsoOfEq h ≪≫ cokernelZeroIsoTarget
  exact ⟨(HomologicalComplex.homologyFunctor _ _ n).mapIso
    ((((linearYoneda R (ModuleCat.{u} R)).obj M).mapHomologicalComplex _).mapIso
      ((HomologicalComplex.opFunctor _ _).mapIso e.symm.op))⟩

/-- `H⁰(pt, ∅; ℤ) ≠ 0` (it is `ℤ`). Fails for the zero group and under a degree shift.
Catalogue: ht-def-relative-cohomology-group. -/
theorem nontrivial_singularCohomology_pt_empty :
    Nontrivial (TopPair.singularCohomology ℤ (ModuleCat.of ℤ ℤ) (TopPair.ofTopCat pt.{0}) 0) := by
  obtain ⟨e⟩ := nonempty_singularCohomology_ofTopCat_iso ℤ (ModuleCat.of ℤ ℤ) pt.{0} 0
  have := nontrivial_singularCochainComplex_homology_zero pt.{0}
  exact e.toLinearEquiv.toEquiv.nontrivial

/-- Characterisation: `⟨f, a ⊗ m⟩ = f(a) • m`.
Catalogue: ht-con-adjoint-of-the-second-kronecker-type-pairing. -/
theorem kroneckerTensorPairing_tmul {R : Type u} [CommRing R] (A M : ModuleCat.{u} R)
    (f : A ⟶ ModuleCat.of R R) (a : A) (m : M) :
    ModuleCat.kroneckerTensorPairing A M f (a ⊗ₜ m) = f.hom a • m := by
  change TensorProduct.lid R M (f.hom.rTensor M (a ⊗ₜ m)) = _
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]

/-- `⟨𝟙_ℤ, 2 ⊗ 3⟩ = 6` in `Hom_ℤ(ℤ, ℤ) × (ℤ ⊗ ℤ) → ℤ`. Fails under a sign flip (`-6`)
or a zero pairing.
Catalogue: ht-con-adjoint-of-the-second-kronecker-type-pairing. -/
theorem kroneckerTensorPairing_int :
    ModuleCat.kroneckerTensorPairing (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) (𝟙 _)
      ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) = (6 : ℤ) := by
  rw [kroneckerTensorPairing_tmul]
  simp only [ModuleCat.hom_id, LinearMap.id_apply, smul_eq_mul]
  norm_num

/-- Characterisation: on classes, `α[z][f] = ⟨f, z⟩`, the chain-level pairing of the
representatives.
Catalogue: ht-con-adjoint-of-the-second-kronecker-type-pairing. -/
theorem kroneckerTensorAdjoint_homologyπ {R : Type u} [CommRing R] {ι : Type*}
    [AddRightCancelSemigroup ι] [One ι] (C : ChainComplex (ModuleCat.{u} R) ι)
    (M : ModuleCat.{u} R) (q : ι) (z : (((tensorRight M).mapHomologicalComplex _).obj C).cycles q)
    (f : ((((linearYoneda R (ModuleCat.{u} R)).obj (ModuleCat.of R R)).mapHomologicalComplex
      _).obj C.op).cycles q) :
    (ChainComplex.kroneckerTensorAdjoint C M q).hom
        (((((tensorRight M).mapHomologicalComplex _).obj C).homologyπ q).hom z)
        ((((((linearYoneda R (ModuleCat.{u} R)).obj (ModuleCat.of R R)).mapHomologicalComplex
          _).obj C.op).homologyπ q).hom f) =
      ModuleCat.kroneckerTensorPairing (C.X q) M
        ((((((linearYoneda R (ModuleCat.{u} R)).obj (ModuleCat.of R R)).mapHomologicalComplex
          _).obj C.op).iCycles q).hom f)
        (((((tensorRight M).mapHomologicalComplex _).obj C).iCycles q).hom z) := by
  refine (LinearMap.congr_fun (descHomology_π_apply
    ((((tensorRight M).mapHomologicalComplex _).obj C).sc q) _ _ z) _).trans ?_
  refine (hom_ofHom_flip_apply _ _ _).trans ((LinearMap.congr_fun (descHomology_π_apply
    (((((linearYoneda R (ModuleCat.{u} R)).obj (ModuleCat.of R R)).mapHomologicalComplex
      _).obj C.op).sc q) _ _ f) z).trans ?_)
  rfl

/-- For `C = exC` (`ℤ` in each degree, `∂ = 0`) and `M = ℤ`,
`α[1 ⊗ 1][𝟙] = 1`. Fails for the zero map and under a sign flip of the pairing (`-1`).
Catalogue: ht-con-adjoint-of-the-second-kronecker-type-pairing. -/
theorem kroneckerTensorAdjoint_exC :
    (ChainComplex.kroneckerTensorAdjoint exC (ModuleCat.of ℤ ℤ) 0).hom
      ((exT.homologyπ 0).hom exCycle) ((exD.homologyπ 0).hom exCocycle) = (1 : ℤ) := by
  refine (kroneckerTensorAdjoint_homologyπ exC (ModuleCat.of ℤ ℤ) 0 exCycle exCocycle).trans ?_
  have hz : (exT.iCycles 0).hom exCycle = (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ) :=
    (congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ exT.X 0 => φ.hom (1 : ℤ))
      (show exCycleMap ≫ exT.iCycles 0 = _ from exT.liftCycles_i _ _ _ _)).trans (one_smul ℤ _)
  have hf : ((exD.iCycles 0).hom exCocycle : exC.X 0 ⟶ ModuleCat.of ℤ ℤ) =
      𝟙 (ModuleCat.of ℤ ℤ) :=
    (congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ exD.X 0 => φ.hom (1 : ℤ))
      (show exCocycleMap ≫ exD.iCycles 0 = _ from exD.liftCycles_i _ _ _ _)).trans (one_smul ℤ _)
  calc _ = ModuleCat.kroneckerTensorPairing (exC.X 0) (ModuleCat.of ℤ ℤ) (𝟙 (ModuleCat.of ℤ ℤ))
        ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) := congrArg₂ (fun a b =>
        ModuleCat.kroneckerTensorPairing (exC.X 0) (ModuleCat.of ℤ ℤ) a b) hf hz
    _ = (1 : ℤ) := by
      rw [kroneckerTensorPairing_tmul]
      simp only [ModuleCat.hom_id, LinearMap.id_apply, smul_eq_mul, mul_one]

/-- The source's group back, for every subspace `A ⊆ X` and every degree: `Hⁿ(X, A; M)` is the
group of `M`-valued functions `φ` on the singular `n`-simplices of `X` that vanish on the
simplices with image in `A` and have `δφ = 0`, modulo the coboundaries `δψ` of such functions `ψ`
on the `(n - 1)`-simplices (none for `n = 0`).
Catalogue: ht-def-relative-cohomology-group. -/
theorem nonempty_singularCohomology_ofSubset_equiv (R : Type u) [CommRing R] (M₀ : Type u)
    [AddCommGroup M₀] [Module R M₀] {X : TopCat.{u}} (A : Set X) (n : ℕ) :
    Nonempty (TopPair.singularCohomology R (ModuleCat.of R M₀) (TopPair.ofSubset A) n ≃ₗ[R]
      AlgebraicTopology.relativeSingularCocycles R M₀ X {A} n ⧸
        (AlgebraicTopology.relativeSingularCoboundaries R M₀ X {A} n).comap
          (AlgebraicTopology.relativeSingularCocycles R M₀ X {A} n).subtype) :=
  ⟨TopPair.RelativeCohomologyFurtherChecks.singularCohomologyEquivRelative R M₀ A n⟩

/-- A cochain on the points of `X` vanishes on the `0`-simplices lying in `A` exactly when it
vanishes at the points of `A`. -/
theorem mem_relativeSingularCochains_zero_iff (R : Type u) [CommRing R] (M₀ : Type u)
    [AddCommGroup M₀] [Module R M₀] {X : TopCat.{u}} (A : Set X)
    (φ : (TopCat.toSSet.obj X) _⦋0⦌ → M₀) :
    φ ∈ AlgebraicTopology.relativeSingularCochains R M₀ X {A} 0 ↔
      ∀ a ∈ A, φ (TopCat.toSSetObj₀Equiv.symm a) = 0 := by
  simp only [AlgebraicTopology.relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.proj_apply, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro h a ha
    refine h _ ?_
    rintro _ ⟨z, rfl⟩
    exact ha
  · intro h σ hσ
    have hx : TopCat.toSSetObj₀Equiv σ ∈ A := hσ ⟨default, rfl⟩
    have := h _ hx
    rwa [Equiv.symm_apply_apply] at this

/-- The coboundary of a cochain `φ` on the points of `X`, on a singular `1`-simplex `τ`: the
value of `φ` at the end of `τ` minus its value at the start. -/
theorem singularCochainCoboundary_zero_apply (R : Type u) [CommRing R] (M₀ : Type u)
    [AddCommGroup M₀] [Module R M₀] (X : TopCat.{u}) (φ : (TopCat.toSSet.obj X) _⦋0⦌ → M₀)
    (τ : (TopCat.toSSet.obj X) _⦋1⦌) :
    AlgebraicTopology.singularCochainCoboundary R M₀ X 0 φ τ =
      φ ((TopCat.toSSet.obj X).δ 0 τ) - φ ((TopCat.toSSet.obj X).δ 1 τ) := by
  simp only [AlgebraicTopology.singularCochainCoboundary, LinearMap.smul_apply,
    LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply, LinearMap.funLeft_apply]
  rw [Fin.sum_univ_two]
  change (-1 : ℤ) ^ 0 • ((-1 : ℤ) ^ (0 : ℕ) • φ ((TopCat.toSSet.obj X).δ 0 τ) +
    (-1 : ℤ) ^ (1 : ℕ) • φ ((TopCat.toSSet.obj X).δ 1 τ)) = _
  simp only [pow_one, pow_zero, one_smul, neg_smul]
  abel

/-- A cochain on the points of `X` is a cocycle exactly when it takes the same value at the two
ends of every path. -/
theorem mem_singularCocycles_zero_iff (R : Type u) [CommRing R] (M₀ : Type u)
    [AddCommGroup M₀] [Module R M₀] {X : TopCat.{u}} (φ : (TopCat.toSSet.obj X) _⦋0⦌ → M₀) :
    φ ∈ AlgebraicTopology.singularCocycles R M₀ X 0 ↔
      ∀ x y : X, Joined x y →
        φ (TopCat.toSSetObj₀Equiv.symm x) = φ (TopCat.toSSetObj₀Equiv.symm y) := by
  have key := singularCochainCoboundary_zero_apply R M₀ X φ
  rw [AlgebraicTopology.singularCocycles, LinearMap.mem_ker]
  constructor
  · rintro h x y ⟨γ⟩
    let p : TopCat.I ⟶ X := TopCat.ofHom ⟨fun t => γ t.down, by fun_prop⟩
    have h0 : p 0 = x := γ.source
    have h1 : p 1 = y := γ.target
    have hτ := (key (TopCat.toSSetObj₁Equiv.symm p)).symm.trans (congrFun h _)
    rw [TopCat.δ_one_toSSetObj₁Equiv.symm, TopCat.δ_zero_toSSetObj₁Equiv.symm, h0, h1] at hτ
    exact (sub_eq_zero.1 hτ).symm
  · intro h
    funext τ
    rw [key]
    have hj : Joined (X.toSSetObj₁Equiv τ 0) (X.toSSetObj₁Equiv τ 1) :=
      ⟨⟨⟨fun t => X.toSSetObj₁Equiv τ ⟨t⟩, by fun_prop⟩, rfl, rfl⟩⟩
    have := h _ _ hj
    rw [TopCat.toSSetObj₁Equiv_apply_zero, TopCat.toSSetObj₁Equiv_apply_one,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
    exact sub_eq_zero.2 this.symm

/-- Value in degree `0`, for every subspace `A ⊆ X`: `H⁰(X, A; M)` is the group of functions
`X → M` that vanish on `A` and are constant along paths. So it is neither `H⁰(X; M)` (functions
constant along paths) nor zero, in general.
Catalogue: ht-def-relative-cohomology-group. -/
theorem exists_singularCohomology_zero_injective (R : Type u) [CommRing R] (M₀ : Type u)
    [AddCommGroup M₀] [Module R M₀] {X : TopCat.{u}} (A : Set X) :
    ∃ ev : TopPair.singularCohomology R (ModuleCat.of R M₀) (TopPair.ofSubset A) 0 →ₗ[R]
        (X → M₀),
      Function.Injective ev ∧ Set.range ev =
        {f | (∀ a ∈ A, f a = 0) ∧ ∀ x y : X, Joined x y → f x = f y} := by
  let Z := AlgebraicTopology.relativeSingularCocycles R M₀ X {A} 0
  have hbot : (AlgebraicTopology.relativeSingularCoboundaries R M₀ X {A} 0).comap Z.subtype =
      ⊥ := by
    change (⊥ : Submodule R _).comap Z.subtype = ⊥
    rw [Submodule.comap_bot, LinearMap.ker_eq_bot]
    exact Subtype.val_injective
  let e : TopPair.singularCohomology R (ModuleCat.of R M₀) (TopPair.ofSubset A) 0 ≃ₗ[R] Z :=
    TopPair.RelativeCohomologyFurtherChecks.singularCohomologyEquivRelative R M₀ A 0 ≪≫ₗ
      Submodule.quotEquivOfEqBot _ hbot
  let c : ((TopCat.toSSet.obj X) _⦋0⦌ → M₀) ≃ₗ[R] (X → M₀) :=
    LinearEquiv.funCongrLeft R M₀ TopCat.toSSetObj₀Equiv.symm
  have hc : ∀ φ x, c φ x = φ (TopCat.toSSetObj₀Equiv.symm x) := fun _ _ => rfl
  have hZ : ∀ φ, φ ∈ Z ↔ (∀ a ∈ A, c φ a = 0) ∧ ∀ x y : X, Joined x y → c φ x = c φ y :=
    fun φ => by
      change φ ∈ AlgebraicTopology.relativeSingularCochains R M₀ X {A} 0 ⊓
        AlgebraicTopology.singularCocycles R M₀ X 0 ↔ _
      rw [Submodule.mem_inf, mem_relativeSingularCochains_zero_iff,
        mem_singularCocycles_zero_iff]
      rfl
  refine ⟨c.toLinearMap ∘ₗ Z.subtype ∘ₗ e.toLinearMap,
    c.injective.comp (Subtype.val_injective.comp e.injective), Set.ext fun f => ?_⟩
  constructor
  · rintro ⟨h, rfl⟩
    exact (hZ _).1 (e h).2
  · intro hf
    have hm : c.symm f ∈ Z := (hZ _).2 (by rwa [LinearEquiv.apply_symm_apply])
    refine ⟨e.symm ⟨c.symm f, hm⟩, ?_⟩
    change c ((e (e.symm ⟨c.symm f, hm⟩) : Z) : _ → M₀) = f
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Value: `H⁰(X, A; M) = 0` when `X` is path-connected and `A` is not empty, for instance for a
point of the interval. Absolute cohomology gives `M` there.
Catalogue: ht-def-relative-cohomology-group. -/
theorem subsingleton_singularCohomology_zero (R : Type u) [CommRing R] (M₀ : Type u)
    [AddCommGroup M₀] [Module R M₀] {X : TopCat.{u}} [PathConnectedSpace X] {A : Set X}
    (hA : A.Nonempty) :
    Subsingleton (TopPair.singularCohomology R (ModuleCat.of R M₀) (TopPair.ofSubset A) 0) := by
  obtain ⟨ev, hinj, hrange⟩ := exists_singularCohomology_zero_injective R M₀ A
  obtain ⟨a, ha⟩ := hA
  refine ⟨fun s t => hinj ?_⟩
  have key : ∀ s, ev s = 0 := fun s => by
    have hs : ev s ∈ Set.range ev := ⟨s, rfl⟩
    rw [hrange] at hs
    funext x
    rw [hs.2 x a (PathConnectedSpace.joined x a), hs.1 a ha]
    rfl
  rw [key s, key t]

/-- A proper pair computed: `H⁰(S⁰, pt; ℤ) ≅ ℤ`, for the two-point space and one of its points.
Absolute cohomology of `S⁰` has rank two, and `H⁰(S⁰, S⁰; ℤ) = 0`.
Catalogue: ht-def-relative-cohomology-group. -/
theorem nonempty_singularCohomology_zero_two_equiv :
    Nonempty (TopPair.singularCohomology ℤ (ModuleCat.of ℤ ℤ)
      (TopPair.ofSubset ({true} : Set two)) 0 ≃ₗ[ℤ] ℤ) := by
  obtain ⟨ev, hinj, hrange⟩ := exists_singularCohomology_zero_injective ℤ ℤ ({true} : Set two)
  have hj : ∀ x y : two, Joined x y → x = y := fun x y ⟨γ⟩ => by
    have h := (isPreconnected_range γ.continuous).subsingleton ⟨0, rfl⟩ ⟨1, rfl⟩
    rwa [γ.source, γ.target] at h
  let val : (two → ℤ) →ₗ[ℤ] ℤ := LinearMap.proj (false : two)
  refine ⟨LinearEquiv.ofBijective (val ∘ₗ ev) ⟨fun s t hst => hinj ?_, fun m => ?_⟩⟩
  · have hs : ev s ∈ Set.range ev := ⟨s, rfl⟩
    have ht : ev t ∈ Set.range ev := ⟨t, rfl⟩
    rw [hrange] at hs ht
    funext x
    rcases Bool.eq_false_or_eq_true x with hx | hx
    · rw [hx, hs.1 true rfl, ht.1 true rfl]
    · rw [hx]
      exact hst
  · have hm : (fun x : two => if x = false then m else 0) ∈ Set.range ev := by
      rw [hrange]
      refine ⟨fun a ha => ?_, fun x y hxy => by rw [hj x y hxy]⟩
      rw [Set.mem_singleton_iff.1 ha]
      rfl
    obtain ⟨s, hs⟩ := hm
    refine ⟨s, ?_⟩
    change ev s false = m
    rw [hs]
    rfl

section PositiveDegree

open FirstHomology FirstHomology.Singular

variable {R : Type} [CommRing R] {M₀ : Type} [AddCommGroup M₀] [Module R M₀]
  {X : Type} [TopologicalSpace X]

/-- The coboundary of a cochain `φ` on the `1`-simplices of `Y`, on a singular `2`-simplex:
minus the alternating sum of the values of `φ` on its three edges. -/
theorem singularCochainCoboundary_one_apply (Y : TopCat.{0})
    (φ : (TopCat.toSSet.obj Y) _⦋1⦌ → M₀) (σ : (TopCat.toSSet.obj Y) _⦋2⦌) :
    AlgebraicTopology.singularCochainCoboundary R M₀ Y 1 φ σ =
      -(φ ((TopCat.toSSet.obj Y).δ 0 σ) - φ ((TopCat.toSSet.obj Y).δ 1 σ) +
        φ ((TopCat.toSSet.obj Y).δ 2 σ)) := by
  simp only [AlgebraicTopology.singularCochainCoboundary, LinearMap.smul_apply,
    LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply, LinearMap.funLeft_apply]
  rw [Fin.sum_univ_three]
  change (-1 : ℤ) ^ 1 • ((-1 : ℤ) ^ (0 : ℕ) • φ ((TopCat.toSSet.obj Y).δ 0 σ) +
    (-1 : ℤ) ^ (1 : ℕ) • φ ((TopCat.toSSet.obj Y).δ 1 σ) +
      (-1 : ℤ) ^ (2 : ℕ) • φ ((TopCat.toSSet.obj Y).δ 2 σ)) = _
  simp only [pow_one, pow_zero, one_smul, neg_smul, even_two, Even.neg_pow, one_pow]
  abel

/-- A `1`-cocycle vanishes on the constant paths. -/
theorem singularCocycle_refl {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → M₀}
    (hφ : φ ∈ AlgebraicTopology.singularCocycles R M₀ (TopCat.of X) 1) (x : X) :
    φ (sim1 (pth (Path.refl x))) = 0 := by
  have h := congrFun (LinearMap.mem_ker.1 hφ) (sim2 (tconst x))
  rw [singularCochainCoboundary_one_apply, tconst_face, tconst_face, tconst_face, sub_self,
    zero_add] at h
  exact neg_eq_zero.1 h

/-- A `1`-cocycle is additive along the concatenation of paths. -/
theorem singularCocycle_trans {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → M₀}
    (hφ : φ ∈ AlgebraicTopology.singularCocycles R M₀ (TopCat.of X) 1) {x y z : X}
    (γ : Path x y) (δ : Path y z) :
    φ (sim1 (pth (γ.trans δ))) = φ (sim1 (pth γ)) + φ (sim1 (pth δ)) := by
  have h := congrFun (LinearMap.mem_ker.1 hφ) (sim2 (tcat γ δ))
  rw [singularCochainCoboundary_one_apply, tcat0, tcat1, tcat2, Pi.zero_apply, neg_eq_zero,
    sub_add_eq_add_sub, sub_eq_zero] at h
  rw [← h, add_comm]

/-- A `1`-cocycle takes the same value on two paths that are homotopic with fixed ends. -/
theorem singularCocycle_homotopy {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → M₀}
    (hφ : φ ∈ AlgebraicTopology.singularCocycles R M₀ (TopCat.of X) 1) {x y : X}
    {γ δ : Path x y} (F : Path.Homotopy γ δ) :
    φ (sim1 (pth γ)) = φ (sim1 (pth δ)) := by
  have h1 := congrFun (LinearMap.mem_ker.1 hφ) (sim2 (tsq1 F))
  have h2 := congrFun (LinearMap.mem_ker.1 hφ) (sim2 (tsq2 F))
  rw [singularCochainCoboundary_one_apply, tsq1_0, tsq1_1, tsq1_2, singularCocycle_refl hφ,
    Pi.zero_apply, neg_eq_zero, zero_sub, neg_add_eq_sub, sub_eq_zero] at h1
  rw [singularCochainCoboundary_one_apply, tsq2_0, tsq2_1, tsq2_2, singularCocycle_refl hφ,
    Pi.zero_apply, neg_eq_zero, add_zero, sub_eq_zero] at h2
  rw [h1, h2]

/-- The two ends of the singular `1`-simplex of a path. -/
theorem δ_sim1 {x y : X} (γ : Path x y) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 0 (sim1 (pth γ)) = sim0 y ∧
      (TopCat.toSSet.obj (TopCat.of X)).δ 1 (sim1 (pth γ)) = sim0 x :=
  ⟨δ_zero_sim1 γ, δ_one_sim1 γ⟩

/-- Value in degree `1`, where the connecting map enters: `H¹(X, {a, b}; M) ≅ M` for two distinct
points `a`, `b` of a simply connected `T₁` space `X`. The isomorphism sends a class to the value
of a representing cochain on a path from `a` to `b`.
Catalogue: ht-def-relative-cohomology-group. -/
theorem nonempty_singularCohomology_one_pair_equiv (R : Type) [CommRing R] (M₀ : Type)
    [AddCommGroup M₀] [Module R M₀] {X : Type} [TopologicalSpace X] [T1Space X]
    [SimplyConnectedSpace X] {a b : X} (hab : a ≠ b) :
    Nonempty (TopPair.singularCohomology R (ModuleCat.of R M₀)
      (TopPair.ofSubset ({a, b} : Set (TopCat.of X))) 1 ≃ₗ[R] M₀) := by
  let T : TopCat.{0} := TopCat.of X
  let A : Set T := {a, b}
  let Z := AlgebraicTopology.relativeSingularCocycles R M₀ T {A} 1
  let B := (AlgebraicTopology.relativeSingularCoboundaries R M₀ T {A} 1).comap Z.subtype
  let q : ∀ x : X, Path a x := fun x => PathConnectedSpace.somePath a x
  let E : Z →ₗ[R] M₀ := LinearMap.proj (sim1 (pth (q b))) ∘ₗ Z.subtype
  have hcoc : ∀ φ : Z, (φ : _ → M₀) ∈ AlgebraicTopology.singularCocycles R M₀ T 1 :=
    fun φ => (Submodule.mem_inf.1 φ.2).2
  have hhom : ∀ (φ : Z) {x y : X} (γ δ : Path x y),
      (φ : _ → M₀) (sim1 (pth γ)) = (φ : _ → M₀) (sim1 (pth δ)) := fun φ _ _ γ δ =>
    singularCocycle_homotopy (hcoc φ) (SimplyConnectedSpace.paths_homotopic γ δ).some
  have hker : LinearMap.ker E = B := by
    ext φ
    rw [LinearMap.mem_ker]
    change (φ : _ → M₀) (sim1 (pth (q b))) = 0 ↔ (φ : _ → M₀) ∈
      (AlgebraicTopology.relativeSingularCochains R M₀ T {A} 0).map
        (AlgebraicTopology.singularCochainCoboundary R M₀ T 0)
    constructor
    · intro h0
      refine ⟨fun τ => (φ : _ → M₀) (sim1 (pth (q (TopCat.toSSetObj₀Equiv τ)))), ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_relativeSingularCochains_zero_iff]
        intro c hc
        rw [Equiv.apply_symm_apply]
        rcases hc with rfl | hc
        · rw [hhom φ (q c) (Path.refl c)]
          exact singularCocycle_refl (hcoc φ) c
        · rw [Set.mem_singleton_iff.1 hc]
          exact h0
      · funext s
        obtain ⟨x, y, γ, rfl⟩ : ∃ (x y : X) (γ : Path x y), s = sim1 (pth γ) :=
          ⟨_, _, (pth1 X s).2.2, (sim1_pth1 X s).symm⟩
        rw [singularCochainCoboundary_zero_apply, (δ_sim1 γ).1, (δ_sim1 γ).2]
        change (φ : _ → M₀) (sim1 (pth (q (TopCat.toSSetObj₀Equiv (sim0 y))))) -
          (φ : _ → M₀) (sim1 (pth (q (TopCat.toSSetObj₀Equiv (sim0 x))))) = _
        rw [sim0, sim0, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          hhom φ (q y) ((q x).trans γ), singularCocycle_trans (hcoc φ)]
        abel
    · rintro ⟨ψ, hψ, hψφ⟩
      rw [SetLike.mem_coe, mem_relativeSingularCochains_zero_iff] at hψ
      rw [← hψφ, singularCochainCoboundary_zero_apply, (δ_sim1 _).1, (δ_sim1 _).2, sim0, sim0,
        hψ a (Set.mem_insert _ _), hψ b (Set.mem_insert_of_mem _ rfl), sub_zero]
  have hsurj : Function.Surjective E := by
    intro m
    have := Classical.decEq X
    let f : (TopCat.toSSet.obj T) _⦋0⦌ → M₀ := fun τ =>
      if TopCat.toSSetObj₀Equiv τ = b then m else 0
    have hmem : AlgebraicTopology.singularCochainCoboundary R M₀ T 0 f ∈ Z := by
      refine Submodule.mem_inf.2 ⟨?_, ?_⟩
      · simp only [AlgebraicTopology.relativeSingularCochains, Submodule.mem_iInf,
          LinearMap.mem_ker, LinearMap.proj_apply, Set.mem_singleton_iff, exists_eq_left]
        intro σ hσ
        have hp : ∀ i : Fin 2, TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj T).map
            (SimplexCategory.δ i).op σ) ∈ Set.range (T.toSSetObjEquiv _ σ) :=
          fun i => ⟨_, rfl⟩
        have hsub : (Set.range (T.toSSetObjEquiv _ σ)).Subsingleton := by
          by_contra hns
          exact IsPreconnected.infinite_of_nontrivial
            (isPreconnected_range (ContinuousMap.continuous _))
            (Set.not_subsingleton_iff.1 hns) ((Set.toFinite A).subset hσ)
        rw [singularCochainCoboundary_zero_apply]
        change (if TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj T).map
          (SimplexCategory.δ 0).op σ) = b then m else 0) -
          (if TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj T).map
            (SimplexCategory.δ 1).op σ) = b then m else 0) = 0
        rw [hsub (hp 0) (hp 1), sub_self]
      · exact LinearMap.mem_ker.2 (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          ((AlgebraicTopology.singularCochainComplex R M₀ T).d_comp_d 0 1 2)) _)
    refine ⟨⟨_, hmem⟩, ?_⟩
    change AlgebraicTopology.singularCochainCoboundary R M₀ T 0 f (sim1 (pth (q b))) = m
    rw [singularCochainCoboundary_zero_apply, (δ_sim1 _).1, (δ_sim1 _).2]
    change (if TopCat.toSSetObj₀Equiv (sim0 b) = b then m else 0) -
      (if TopCat.toSSetObj₀Equiv (sim0 a) = b then m else 0) = m
    rw [sim0, sim0, Equiv.apply_symm_apply, Equiv.apply_symm_apply, if_pos rfl,
      if_neg hab, sub_zero]
  exact ⟨TopPair.RelativeCohomologyFurtherChecks.singularCohomologyEquivRelative R M₀ A 1 ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ E.quotKerEquivOfSurjective hsurj⟩

/-- A pair of the source's kind computed in positive degree: `H¹(I, ∂I; ℤ) ≅ ℤ` for the unit
interval and its two ends, although `H¹(I; ℤ) = 0`.
Catalogue: ht-def-relative-cohomology-group. -/
theorem nonempty_singularCohomology_one_interval_equiv :
    Nonempty (TopPair.singularCohomology ℤ (ModuleCat.of ℤ ℤ)
      (TopPair.ofSubset ({0, 1} : Set (TopCat.of unitInterval))) 1 ≃ₗ[ℤ] ℤ) :=
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  nonempty_singularCohomology_one_pair_equiv ℤ ℤ (zero_ne_one' unitInterval)

end PositiveDegree

end SingularHomology.Cohomology.Relative.Sanity
