import Canon.AlgebraicGeometry.AbelianVariety.Isogeny
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Flat.Rank

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped Obj TensorProduct

namespace AlgebraicGeometry

universe u

variable {K : Type u} [Field K]

/-- An isomorphism of group schemes is an isogeny. -/
theorem isIsogeny_of_isIso {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B] (f : A ⟶ B)
    [IsIso f] [IsMonHom f] : IsIsogeny f := by
  have : IsIso f.left := (inferInstance : IsIso ((Over.forget _).map f))
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The identity of a group scheme is an isogeny (the identity `A → A` is an isogeny with
trivial kernel). -/
theorem isIsogeny_id (A : Over (Spec (.of K))) [GrpObj A] : IsIsogeny (𝟙 A) :=
  isIsogeny_of_isIso _

/-- Every group scheme is isogenous to itself. -/
theorem isogenous_refl (A : Over (Spec (.of K))) [GrpObj A] : Isogenous A A :=
  ⟨𝟙 A, isIsogeny_id A⟩

/-- If the identity section `Spec K → A` is an isogeny, then `A` has a single point: a
non-surjective homomorphism is never an isogeny. -/
theorem subsingleton_of_isIsogeny_η (A : Over (Spec (.of K))) [GrpObj A]
    (h : IsIsogeny η[A]) : Subsingleton A.left := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := h.surjective.surj x
  obtain ⟨b, rfl⟩ := h.surjective.surj y
  rw [Subsingleton.elim (α := Spec (.of K)) a b]

/-- If the map `A → 0` to the trivial group scheme is an isogeny, then `A` is finite over `K`: a
positive-dimensional group scheme is not isogenous to zero. -/
theorem isFinite_of_isIsogeny_toUnit (A : Over (Spec (.of K))) [GrpObj A]
    (h : IsIsogeny (toUnit A)) : IsFinite A.hom := by
  have := h.isFinite_kernel
  have hη : η[𝟙_ (Over (Spec (.of K)))] = 𝟙 _ := toUnit_unique _ _
  have : IsIso η[𝟙_ (Over (Spec (.of K)))].left := by rw [hη]; exact inferInstanceAs (IsIso (𝟙 _))
  have hA : A.hom = inv (pullback.fst (toUnit A).left η[𝟙_ (Over (Spec (.of K)))].left) ≫
      pullback.snd _ _ ≫ η[𝟙_ (Over (Spec (.of K)))].left := by
    rw [← pullback.condition, IsIso.inv_hom_id_assoc]
    rfl
  rw [hA]
  infer_instance

/-- The trivial group scheme `Spec K` is not a simple abelian variety (simple varieties are
nonzero). -/
theorem not_isSimpleAbelianVariety_tensorUnit :
    ¬ IsSimpleAbelianVariety (𝟙_ (Over (Spec (.of K)))) :=
  fun h => h.2.2.1 (inferInstanceAs (IsIso (𝟙 _)))

/-- The identity section of a simple abelian variety is not an isomorphism: a simple abelian
variety is not the trivial group. -/
theorem not_isIso_η_of_isSimpleAbelianVariety (A : Over (Spec (.of K))) [GrpObj A]
    (h : IsSimpleAbelianVariety A) : ¬ IsIso η[A].left := by
  intro hη
  apply h.2.2.1
  have hw : η[A].left ≫ A.hom = 𝟙 _ := Over.w η[A]
  have : A.hom = inv η[A].left := by rw [← cancel_epi η[A].left, hw, IsIso.hom_inv_id]
  rw [this]
  infer_instance

/-- The square `A ⊗ A` of a nonzero abelian variety is not simple: the diagonal `A → A ⊗ A` is
a nonzero proper abelian subvariety. -/
theorem not_isSimpleAbelianVariety_tensorObj_self (A : Over (Spec (.of K))) [GrpObj A]
    (hp : IsProper A.hom) (hg : GeometricallyIntegral A.hom) (h0 : ¬ IsIso A.hom) :
    ¬ IsSimpleAbelianVariety (A ⊗ A) := by
  intro h
  have hci : IsClosedImmersion (lift (𝟙 A) (𝟙 A)).left := by
    have : IsClosedImmersion ((lift (𝟙 A) (𝟙 A)).left ≫ (fst A A).left) := by
      rw [← Over.comp_left, lift_fst, Over.id_left]; infer_instance
    have : IsSeparated (fst A A).left := by
      rw [Over.fst_left]; infer_instance
    exact IsClosedImmersion.of_comp _ (fst A A).left
  rcases h.2.2.2 A hp hg (lift (𝟙 A) (𝟙 A)) inferInstance hci with h1 | h1
  · exact h0 h1
  · have : IsIso ((Over.forget _).map (lift (𝟙 A) (𝟙 A))) := h1
    have : IsIso (lift (𝟙 A) (𝟙 A)) := isIso_of_reflects_iso _ (Over.forget _)
    have hfs : fst A A = snd A A := by
      rw [← cancel_epi (lift (𝟙 A) (𝟙 A)), lift_fst, lift_snd]
    have hid : 𝟙 A = toUnit A ≫ η[A] := by
      rw [← lift_fst (𝟙 A) (toUnit A ≫ η[A]), hfs, lift_snd]
    have : IsIso (toUnit A) := ⟨η[A], hid.symm, toUnit_unique _ _⟩
    apply h0
    rw [← Over.w (toUnit A)]
    have : IsIso (toUnit A).left := (inferInstance : IsIso ((Over.forget _).map (toUnit A)))
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ this (inferInstanceAs (IsIso (𝟙 _)))

/-- The adelic Tate module of the trivial group scheme is trivial. -/
theorem subsingleton_adelicTateModule_tensorUnit :
    Subsingleton (adelicTateModule (𝟙_ (Over (Spec (.of K))))) := by
  have (X : Over (Spec (.of K))) : Subsingleton (X ⟶ 𝟙_ _) := ⟨toUnit_unique⟩
  exact ⟨fun x y => Subtype.ext (funext fun m => Subsingleton.elim _ _)⟩

/-- The level-`m` component of an element of the adelic Tate module is an `m`-torsion point. -/
theorem pow_eq_one_of_mem_adelicTateModule (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    {x : ℕ+ → (geometricPointOver K ⟶ A)} (hx : x ∈ adelicTateModule A) (m : ℕ+) :
    x m ^ (m : ℕ) = 1 := by
  have := hx.2 1 m
  rwa [_root_.one_mul, hx.1] at this

/-- The rational adelic Tate module of the trivial group scheme is zero. -/
theorem subsingleton_rationalAdelicTateModule_tensorUnit :
    Subsingleton (rationalAdelicTateModule (𝟙_ (Over (Spec (.of K))))) := by
  have := subsingleton_adelicTateModule_tensorUnit (K := K)
  refine subsingleton_of_forall_eq 0 fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul q m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- `V_f A` is uniquely divisible: through its `ℚ`-module structure, multiplication by a nonzero
natural number `n` is a bijection of `V_f A`, with inverse the scalar `1/n ∈ ℚ`. -/
theorem bijective_nsmul_rationalAdelicTateModule (A : Over (Spec (.of K))) [GrpObj A]
    [IsCommMonObj A] {n : ℕ} (hn : n ≠ 0) :
    Function.Bijective (fun v : rationalAdelicTateModule A => n • v) := by
  have h (v : rationalAdelicTateModule A) : n • v = (n : ℚ) • v :=
    (Nat.cast_smul_eq_nsmul ℚ n v).symm
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨fun v w hvw => ?_, fun v => ⟨(n : ℚ)⁻¹ • v, ?_⟩⟩
  · have := congrArg ((n : ℚ)⁻¹ • ·) hvw
    simpa only [h, inv_smul_smul₀ hn'] using this
  · simp only [h, smul_inv_smul₀ hn']

/-- `σ ∈ Gal(Kᵃ/K)` acts on the level-`m` component of `T_f A` by precomposition with the
automorphism `Spec σ` of `Spec Kᵃ` over `K`, whose inverse is `Spec σ⁻¹`. -/
theorem galois_smul_adelicTateModule_apply (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (x : adelicTateModule A) (m : ℕ+) :
    (σ • x).1 m = geometricPointOver.galoisHom σ ≫ x.1 m ∧
      geometricPointOver.galoisHom σ ≫ geometricPointOver.galoisHom σ⁻¹ = 𝟙 _ := by
  refine ⟨rfl, ?_⟩
  ext1
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom) =
    𝟙 _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  convert Spec.map_id (CommRingCat.of (AlgebraicClosure K))
  ext a
  exact σ.apply_symm_apply a

/-- The topology of `T_f A` is the inverse-limit topology: `T_f A` is a closed subspace of the
product `∏_{m ≥ 1} A(Kᵃ)` of discrete point groups (so it is complete). -/
theorem isClosedEmbedding_adelicTateModule_val (A : Over (Spec (.of K))) [GrpObj A]
    [IsCommMonObj A] :
    letI : TopologicalSpace (geometricPointOver K ⟶ A) := ⊥
    Topology.IsClosedEmbedding
      (Subtype.val : adelicTateModule A → (ℕ+ → (geometricPointOver K ⟶ A))) := by
  let : TopologicalSpace (geometricPointOver K ⟶ A) := ⊥
  have : DiscreteTopology (geometricPointOver K ⟶ A) := ⟨rfl⟩
  have hset : (adelicTateModule A : Set (ℕ+ → (geometricPointOver K ⟶ A))) =
      {x | x 1 = 1} ∩ ⋂ m : ℕ+, ⋂ n : ℕ+, {x | x (m * n) ^ (n : ℕ) = x m} := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact Iff.rfl
  refine IsClosed.isClosedEmbedding_subtypeVal ?_
  rw [hset]
  refine (isClosed_eq (continuous_apply 1) continuous_const).inter
    (isClosed_iInter fun m => isClosed_iInter fun n => isClosed_eq ?_ (continuous_apply m))
  exact (continuous_of_discreteTopology (f := fun P : geometricPointOver K ⟶ A => P ^ (n : ℕ))).comp
    (continuous_apply (m * n))

/-- `σ ∈ Gal(Kᵃ/K)` acts on `V_f A` by `σ (q ⊗ x) = q ⊗ σx`, and the action on `V_f A` detects
the action on `T_f A`: `σ` fixes `V_f A` pointwise iff it fixes `T_f A` pointwise (`T_f A` is
torsion-free, so `T_f A → V_f A` is injective). -/
theorem galois_smul_rationalAdelicTateModule (A : Over (Spec (.of K))) [GrpObj A]
    [IsCommMonObj A] (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    (∀ (q : ℚ) (x : adelicTateModule A),
      σ • (q ⊗ₜ[ℤ] Additive.ofMul x : rationalAdelicTateModule A) =
        q ⊗ₜ Additive.ofMul (σ • x)) ∧
    ((∀ v : rationalAdelicTateModule A, σ • v = v) ↔ ∀ x : adelicTateModule A, σ • x = x) := by
  have h1 (q : ℚ) (x : adelicTateModule A) :
      σ • (q ⊗ₜ[ℤ] Additive.ofMul x : rationalAdelicTateModule A) =
        q ⊗ₜ Additive.ofMul (σ • x) := by
    change rationalAdelicTateModule.map _ _ = _
    rw [rationalAdelicTateModule.map, LinearMap.baseChange_tmul]
    rfl
  have tf (z : adelicTateModule A) (k : ℕ+) (hz : z ^ (k : ℕ) = 1) : z = 1 := by
    apply Subtype.ext; funext m
    have hpow := congrFun (congrArg Subtype.val hz) (m * k)
    simp only [SubgroupClass.coe_pow, Pi.pow_apply, OneMemClass.coe_one, Pi.one_apply] at hpow
    rw [OneMemClass.coe_one, Pi.one_apply, ← z.2.2 m k]
    exact hpow
  have : IsLocalizedModule (nonZeroDivisors ℤ)
      (TensorProduct.mk ℤ ℚ (Additive (adelicTateModule A)) 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).2
      (TensorProduct.isBaseChange _ _ _)
  refine ⟨h1, ⟨fun h x => ?_, fun h v => ?_⟩⟩
  · obtain ⟨⟨s, hs⟩, hs0⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
      (TensorProduct.mk ℤ ℚ (Additive (adelicTateModule A)) 1)
      (m := Additive.ofMul (σ • x / x))).1 (by
        change (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (σ • x / x) = 0
        rw [ofMul_div, TensorProduct.tmul_sub, ← h1, h, sub_self])
    have hs' : (σ • x / x) ^ s = 1 := by
      rw [Submonoid.smul_def] at hs0
      exact ofMul_eq_zero.1 ((ofMul_zpow _ _).trans hs0)
    rw [← pow_natAbs_eq_one] at hs'
    exact div_eq_one.1 (tf _ ⟨s.natAbs, Int.natAbs_pos.2 (nonZeroDivisors.ne_zero hs)⟩ hs')
  · induction v using TensorProduct.induction_on with
    | zero => exact smul_zero σ
    | tmul q x => exact (h1 q (Additive.toMul x)).trans (by rw [h]; rfl)
    | add v w hv hw => rw [smul_add, hv, hw]

variable {L : Type u} [Field L]

/-- Base change along the identity of `K` returns the original scheme. -/
theorem nonempty_baseChange_id_iso (A : Over (Spec (.of K))) :
    Nonempty (baseChange (RingHom.id K) A ≅ A) := by
  have key (g : Spec (.of K) ⟶ Spec (.of K)) (hg : g = 𝟙 _) :
      Nonempty ((Over.pullback g).obj A ≅ A) := by
    subst hg
    exact ⟨Over.pullbackId.app A⟩
  exact key _ (by rw [CommRingCat.ofHom_id, Spec.map_id])

/-- The base change of the trivial group scheme `Spec K` is the trivial group scheme `Spec L`. -/
theorem nonempty_baseChange_tensorUnit_iso (τ : K →+* L) :
    Nonempty (baseChange τ (𝟙_ (Over (Spec (.of K)))) ≅ 𝟙_ _) :=
  ⟨(Functor.Monoidal.εIso _).symm⟩

/-- Base change of morphisms is functorial: `τ(β ∘ α) = τβ ∘ τα`. -/
theorem baseChangeMap_comp (τ : K →+* L) {A B C : Over (Spec (.of K))} (α : A ⟶ B) (β : B ⟶ C) :
    baseChangeMap τ (α ≫ β) = baseChangeMap τ α ≫ baseChangeMap τ β :=
  Functor.map_comp _ _ _

/-- In an `E`-action, `n : ℕ` acts as `1 ⊗ n ∈ End⁰(A)`, where `n ∈ End(A)` is multiplication by
`n`, the `n`-th power of the identity in the Hom group. -/
theorem EndAction.act_natCast {E : Type*} [Field E] {A : Over (Spec (.of K))} [GrpObj A]
    [IsCommMonObj A] (i : EndAction E A) (n : ℕ) :
    i n = (1 : ℚ) ⊗ₜ[ℤ] (n : EndHom A) ∧ (n : EndHom A).hom = (𝟙 A) ^ n := by
  refine ⟨by rw [map_natCast, Algebra.TensorProduct.natCast_def'], ?_⟩
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.cast_succ, pow_succ, ← ih]; rfl

/-- A field of characteristic `p > 0` acts on no commutative group scheme on which no
multiplication by `n > 0` is trivial; in particular on no nonzero abelian variety. -/
theorem isEmpty_endAction_of_charP (E : Type*) [Field E] (p : ℕ) [CharP E p]
    (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A] (hp0 : p ≠ 0)
    (h : ∀ n : ℕ, 0 < n → (𝟙 A) ^ n ≠ 1) : IsEmpty (EndAction E A) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨hp, hpow⟩ := i.act_natCast p
  rw [CharP.cast_eq_zero, map_zero] at hp
  have : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ (EndHom A) 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).2
      (TensorProduct.isBaseChange _ _ _)
  obtain ⟨⟨s, hs⟩, hs0⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ (EndHom A) 1)).1 hp.symm
  have h1 : ((𝟙 A) ^ p) ^ s = 1 := by
    rw [← hpow]
    exact congrArg EndHom.hom hs0
  rw [← zpow_natCast, ← zpow_mul, ← pow_natAbs_eq_one] at h1
  exact h _ (Int.natAbs_pos.2 (mul_ne_zero (by exact_mod_cast hp0)
    (nonZeroDivisors.ne_zero hs))) h1

/-- `ℚ` acts on every commutative group scheme, through `ℚ → End⁰(A) = ℚ ⊗ End(A)`. -/
theorem nonempty_endAction_rat (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A] :
    Nonempty (EndAction ℚ A) :=
  ⟨algebraMap ℚ (EndRat A)⟩

/-- Base change along `τ = id_K` does not change an `E`-action: there is an isomorphism
`e : A^{id} ≅ A` with `τf = e⁻¹ ∘ f ∘ e` for every `f ∈ End(A)`, so that `(τi)(x) = q ⊗ τf`
whenever `i(x) = q ⊗ f`. -/
theorem EndAction.baseChange_id (E : Type*) [Field E] (A : Over (Spec (.of K))) [GrpObj A]
    [IsCommMonObj A] :
    ∃ e : AlgebraicGeometry.baseChange (RingHom.id K) A ≅ A,
      ∀ (i : EndAction E A) (x : E) (q : ℚ) (f : EndHom A), i x = q ⊗ₜ f →
        ∃ g : EndHom (AlgebraicGeometry.baseChange (RingHom.id K) A),
          EndAction.baseChange (RingHom.id K) i x = q ⊗ₜ g ∧ g.hom ≫ e.hom = e.hom ≫ f.hom := by
  have key (g : Spec (.of K) ⟶ Spec (.of K)) (hg : g = 𝟙 _) :
      ∃ e : (Over.pullback g).obj A ≅ A,
        ∀ f : A ⟶ A, (Over.pullback g).map f ≫ e.hom = e.hom ≫ f := by
    subst hg
    exact ⟨Over.pullbackId.app A, fun f => Over.pullbackId.hom.naturality f⟩
  obtain ⟨e, he⟩ := key (Spec.map (CommRingCat.ofHom (RingHom.id K)))
    (by rw [CommRingCat.ofHom_id, Spec.map_id])
  refine ⟨e, fun i x q f hx => ⟨EndHom.baseChange (RingHom.id K) A f, ?_, he f.hom⟩⟩
  rw [EndAction.baseChange, RingHom.comp_apply, hx]
  rfl

/-- The base change `τx ∈ T_f(A^τ)` of `x ∈ T_f A` lies over `x`: each level of `τx`, followed by
the projection `A^τ → A`, is `x_m ∘ Spec σ`; and on `V_f A`, `τ(q ⊗ x) = q ⊗ τx`. -/
theorem adelicTateModule.baseChange_apply_fst (τ : K →+* L)
    (σ : AlgebraicClosure K →+* AlgebraicClosure L)
    (h : σ.comp (algebraMap K _) = (algebraMap L _).comp τ) (A : Over (Spec (.of K))) [GrpObj A]
    [IsCommMonObj A] (x : adelicTateModule A) (m : ℕ+) :
    ((adelicTateModule.baseChange τ σ h A x).1 m).left ≫
        pullback.fst A.hom (Spec.map (CommRingCat.ofHom τ)) =
      Spec.map (CommRingCat.ofHom σ) ≫ (x.1 m).left ∧
    ∀ q : ℚ, rationalAdelicTateModule.baseChange τ σ h A (q ⊗ₜ Additive.ofMul x) =
      q ⊗ₜ Additive.ofMul (adelicTateModule.baseChange τ σ h A x) := by
  refine ⟨?_, fun q => rfl⟩
  change ((Over.mapPullbackAdj _).unit.app _ ≫
    (Over.pullback _).map (geometricPointOver.baseChangeHom τ σ h ≫ x.1 m)).left ≫ _ = _
  simp only [Over.comp_left, Over.pullback_map_left, Over.mapPullbackAdj_unit_app, Over.homMk_left,
    Category.assoc, pullback.lift_fst, Over.map_obj_hom, pullback.lift_fst_assoc,
    geometricPointOver.baseChangeHom]
  exact Category.id_comp _

namespace GmSquarePrep

open LaurentPolynomial

/-- The multiplicative group `𝔾_m = Spec ℚ[T, T⁻¹]` over `ℚ`. -/
noncomputable abbrev gmRatPrep : Over (Spec (.of ℚ)) :=
  (Spec (.of (LaurentPolynomial ℚ))).asOver (Spec (.of ℚ))

/-- The comorphism of squaring on `𝔾_m`: the convolution square of the identity of `ℚ[T, T⁻¹]`. -/
noncomputable def sqConvPrep : WithConv (LaurentPolynomial ℚ →ₐ[ℚ] LaurentPolynomial ℚ) :=
  WithConv.toConv (AlgHom.id ℚ _) * WithConv.toConv (AlgHom.id ℚ _)

/-- The squaring map `x ↦ x²` of `𝔾_m` over `ℚ`. -/
noncomputable def gmSquarePrep : gmRatPrep ⟶ gmRatPrep := Spec.mapMulEquiv sqConvPrep

/-- The comorphism of squaring sends `T ^ n` to `T ^ (2 n)`. -/
theorem sqConvPrep_T (n : ℤ) : sqConvPrep.ofConv (T n) = T (2 * n) := by
  rw [two_mul, T_add]
  exact AddMonoidAlgebra.convMul_algHom_single_one _ _ n

/-- The comorphism of squaring is `mapDomain` along `n ↦ 2 n`. -/
theorem sqConvPrep_eq : sqConvPrep.ofConv =
    AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (AddMonoidHom.mulLeft (2 : ℤ)) := by
  apply AddMonoidAlgebra.algHom_ext
  intro n
  change sqConvPrep.ofConv (T n) = _
  rw [sqConvPrep_T]
  change _ = AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single n 1)
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl
  case single_zero_left => exact Subsingleton.elim _ _

/-- The comorphism `T ↦ T²` of squaring is injective. -/
theorem injective_sqConvPrep : Function.Injective sqConvPrep.ofConv := by
  rw [sqConvPrep_eq]
  exact AddMonoidAlgebra.mapDomain_injective (mul_right_injective₀ (two_ne_zero' ℤ))

/-- `ℚ[T, T⁻¹]` is integral over itself through `T ↦ T²`: `T ^ n` is a root of `X² - T ^ (2 n)`. -/
theorem isIntegral_sqConvPrep : sqConvPrep.ofConv.toRingHom.IsIntegral := by
  have hT (n : ℤ) : sqConvPrep.ofConv.toRingHom.IsIntegralElem (T n) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (T n), Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    have : sqConvPrep.ofConv.toRingHom (T n) = T n ^ 2 := by
      change sqConvPrep.ofConv (T n) = _
      rw [sqConvPrep_T, T_pow]; norm_num
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, this, sub_self]
  have hC (a : ℚ) : sqConvPrep.ofConv.toRingHom.IsIntegralElem (C a) := by
    have : (C a : LaurentPolynomial ℚ) = sqConvPrep.ofConv.toRingHom (C a) := by
      change _ = sqConvPrep.ofConv (algebraMap ℚ _ a)
      rw [AlgHom.commutes]; rfl
    rw [this]
    exact RingHom.isIntegralElem_map _
  intro x
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact RingHom.IsIntegralElem.add _ hp hq
  | C_mul_T n a => exact (hC a).mul _ (hT n)

/-- The comorphism `T ↦ T²` of squaring is finite (integral and of finite type). -/
theorem finite_sqConvPrep : sqConvPrep.ofConv.toRingHom.Finite := by
  refine RingHom.finite_iff_isIntegral_and_finiteType.2 ⟨isIntegral_sqConvPrep, ?_⟩
  refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℚ (LaurentPolynomial ℚ)) ?_
  have : sqConvPrep.ofConv.toRingHom.comp (algebraMap ℚ (LaurentPolynomial ℚ)) =
      algebraMap ℚ (LaurentPolynomial ℚ) := sqConvPrep.ofConv.comp_algebraMap
  rw [this]
  exact RingHom.finiteType_algebraMap.2 inferInstance

/-- The underlying morphism of schemes of squaring is `Spec` of `T ↦ T²`. -/
theorem gmSquarePrep_left :
    gmSquarePrep.left = Spec.map (CommRingCat.ofHom sqConvPrep.ofConv.toRingHom) := rfl

/-- Squaring is the square of the identity in the group `Hom(𝔾_m, 𝔾_m)`. -/
theorem gmSquarePrep_eq : gmSquarePrep = 𝟙 gmRatPrep * 𝟙 gmRatPrep := by
  have h : Spec.mapMulEquiv (WithConv.toConv (AlgHom.id ℚ (LaurentPolynomial ℚ))) =
      𝟙 gmRatPrep := by
    ext1
    change Spec.map (CommRingCat.ofHom (RingHom.id _)) = 𝟙 _
    rw [CommRingCat.ofHom_id, Spec.map_id]
  rw [gmSquarePrep, sqConvPrep, map_mul, h]

/-- Squaring is a homomorphism of group schemes (`𝔾_m` is commutative). -/
instance isMonHom_gmSquarePrep : IsMonHom gmSquarePrep := by
  rw [gmSquarePrep_eq]
  exact (endHomSubgroup gmRatPrep).mul_mem (show IsMonHom (𝟙 gmRatPrep) from inferInstance)
    (show IsMonHom (𝟙 gmRatPrep) from inferInstance)

/-- Squaring `x ↦ x²` on `𝔾_m` over `ℚ` is an isogeny: it is the multiplication-by-`2` map of the
commutative group scheme `𝔾_m`; its comorphism `T ↦ T²` makes `ℚ[T, T⁻¹]` a free module of rank 2
over itself (finite and injective, so `Spec` of it is finite and surjective), and its kernel is
`μ₂ = Spec ℚ[T]/(T² - 1)`, finite over `ℚ`. It is not an isomorphism (`T` is not in the image of
the comorphism), so this is a non-degenerate isogeny.
Catalogue: nt-def-isogenous-abelian-varieties. -/
theorem isIsogeny_gmSquare_prepWitness : IsIsogeny gmSquarePrep where
  isMonHom := inferInstance
  surjective := by
    refine ⟨?_⟩
    rw [gmSquarePrep_left, Spec.map_base]
    exact isIntegral_sqConvPrep.comap_surjective injective_sqConvPrep
  isFinite_kernel := by
    have : IsFinite (Spec.map (CommRingCat.ofHom sqConvPrep.ofConv.toRingHom)) := by
      rw [IsFinite.SpecMap_iff]
      exact finite_sqConvPrep
    have : IsFinite gmSquarePrep.left := this
    infer_instance

end GmSquarePrep

end AlgebraicGeometry
