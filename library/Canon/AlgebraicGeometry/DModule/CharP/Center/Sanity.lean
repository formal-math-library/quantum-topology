import Canon.AlgebraicGeometry.DModule.CharP.Center
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

noncomputable section

open LieAlgebra UniversalEnvelopingAlgebra Polynomial

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra.CharPCenterSanity

/-- The Lie algebra map `K → B`, `c ↦ c • b`, from the abelian Lie algebra `K` to a
commutative `K`-algebra. -/
def lineHom (K B : Type*) [CommRing K] [CommRing B] [Algebra K B] (b : B) : K →ₗ⁅K⁆ B :=
  { LinearMap.toSpanSingleton K B b with
    map_lie' := fun {x y} => by simp [LieRing.of_associative_ring_bracket, mul_comm] }

@[simp]
lemma lineHom_apply (K B : Type*) [CommRing K] [CommRing B] [Algebra K B] (b : B) (c : K) :
    lineHom K B b c = c • b := rfl

variable (p : ℕ) [hp : Fact p.Prime]

/-- `S = 𝔫⁻ ∪ 𝔫⁺` with `𝔫^± = 0` in `𝔤 = 𝔽_p`. -/
abbrev botBot : Set (ZMod p) :=
  ((⊥ : LieSubalgebra (ZMod p) (ZMod p)) : Set (ZMod p)) ∪ (⊥ : LieSubalgebra (ZMod p) (ZMod p))

/-- `U = U(𝔽_p)/I` (`𝔫^± = 0`, `x^{[p]} = x`) → `𝔽_p[X]`, `x ↦ b`. -/
def descendBot (b : (ZMod p)[X]) :
    restrictedQuotient (ZMod p) p id (botBot p) →ₐ[ZMod p] (ZMod p)[X] :=
  RingQuot.liftAlgHom (ZMod p) ⟨lift (ZMod p) (lineHom (ZMod p) (ZMod p)[X] b), by
    rintro _ _ ⟨x, hx, rfl, rfl⟩
    obtain rfl : x = 0 := by rcases hx with hx | hx <;> simpa using hx
    simp [hp.out.ne_zero]⟩

lemma descendBot_mk (b : (ZMod p)[X]) (c : ZMod p) :
    descendBot p b (RingQuot.mkAlgHom (ZMod p) (restrictedRel (ZMod p) p id (botBot p))
      (ι (ZMod p) c)) = c • b := by
  simp [descendBot]

/-- In `U = U(𝔤)/I`, `x^p = x^{[p]}` for `x ∈ 𝔫⁺`.
Catalogue: rt-con-restricted-enveloping-algebra. -/
theorem restrictedQuotient_pow_eq {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (q : ℕ) (pMap : L → L) (Nm Np : LieSubalgebra K L) {x : L} (hx : x ∈ Np) :
    RingQuot.mkAlgHom K (restrictedRel K q pMap ((Nm : Set L) ∪ Np)) (ι K x) ^ q =
      RingQuot.mkAlgHom K (restrictedRel K q pMap ((Nm : Set L) ∪ Np)) (ι K (pMap x)) := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub,
    ← map_zero (RingQuot.mkAlgHom K (restrictedRel K q pMap ((Nm : Set L) ∪ Np)))]
  exact RingQuot.mkAlgHom_rel K ⟨x, Or.inr hx, rfl, rfl⟩

/-- In `u(𝔤)`, `x^p = x^{[p]}` for every `x ∈ 𝔤`.
Catalogue: rt-con-restricted-enveloping-algebra. -/
theorem restrictedEnvelopingAlgebra_pow_eq {K L : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] (q : ℕ) (pMap : L → L) (x : L) :
    (RingQuot.mkAlgHom K _ : UniversalEnvelopingAlgebra K L →ₐ[K]
      restrictedEnvelopingAlgebra K q pMap) (ι K x) ^ q =
      (RingQuot.mkAlgHom K _ : UniversalEnvelopingAlgebra K L →ₐ[K]
        restrictedEnvelopingAlgebra K q pMap) (ι K (pMap x)) := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub,
    ← map_zero (RingQuot.mkAlgHom K (restrictedRel K q pMap (Set.univ : Set L)))]
  exact RingQuot.mkAlgHom_rel K ⟨x, Set.mem_univ x, rfl, rfl⟩

/-- `u(𝔽_p) ≠ 0` (`x^{[p]} = x`): the restricted character `x ↦ 1` is an algebra map to `𝔽_p`.
Catalogue: rt-con-restricted-enveloping-algebra. -/
theorem restrictedEnvelopingAlgebra_nontrivial :
    Nontrivial (restrictedEnvelopingAlgebra (ZMod p) p (id : ZMod p → ZMod p)) := by
  let g : restrictedEnvelopingAlgebra (ZMod p) p (id : ZMod p → ZMod p) →ₐ[ZMod p] ZMod p :=
    RingQuot.liftAlgHom (ZMod p) ⟨lift (ZMod p) (lineHom (ZMod p) (ZMod p) 1), by
      rintro _ _ ⟨x, -, rfl, rfl⟩
      simp [ZMod.pow_card]⟩
  exact ⟨⟨1, 0, fun h => one_ne_zero (α := ZMod p) (by simpa using congrArg g h)⟩⟩

/-- Only `x ∈ 𝔫⁻ ∪ 𝔫⁺` are restricted: for `𝔫^± = 0` in `𝔤 = 𝔽_p` (`x^{[p]} = x`), `x^p ≠ x` in `U`
(`U⁰ = S(𝔥)`, not the restricted enveloping algebra of `𝔥`).
Catalogue: rt-con-restricted-enveloping-algebra. -/
theorem restrictedQuotient_bot_pow_ne :
    RingQuot.mkAlgHom (ZMod p) (restrictedRel (ZMod p) p id (botBot p)) (ι (ZMod p) 1) ^ p ≠
      RingQuot.mkAlgHom (ZMod p) (restrictedRel (ZMod p) p id (botBot p)) (ι (ZMod p) 1) := by
  intro h
  have h1 := congrArg (descendBot p X) h
  rw [map_pow, descendBot_mk, one_smul] at h1
  have hd := congrArg natDegree h1
  rw [natDegree_X_pow, natDegree_X] at hd
  exact hp.out.one_lt.ne' hd

/-- `U(𝔤'')` only sees `𝔤''`: the image of `U(0)` in `U` does not contain `x`.
Catalogue: rt-con-restricted-enveloping-algebra. -/
theorem mk_one_not_mem_restrictedImage_bot :
    RingQuot.mkAlgHom (ZMod p) (restrictedRel (ZMod p) p id (botBot p)) (ι (ZMod p) 1) ∉
      restrictedImage (ZMod p) p id (botBot p) ⊥ := by
  intro h
  have hle : restrictedImage (ZMod p) p id (botBot p) ⊥ ≤
      AlgHom.equalizer (descendBot p X) (descendBot p 0) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain rfl : x = 0 := by simpa using hx
    simp only [Function.comp_apply, map_zero]
    exact zero_mem _
  have h1 := (AlgHom.mem_equalizer _ _ _).1 (hle h)
  rw [descendBot_mk, descendBot_mk] at h1
  simp at h1

/-- `U(𝔤)` is generated as an algebra by `𝔤`. -/
theorem adjoin_range_ι {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] :
    Algebra.adjoin K (Set.range (ι K : L → UniversalEnvelopingAlgebra K L)) = ⊤ := by
  have h : (ι K : L → UniversalEnvelopingAlgebra K L) = mkAlgHom K L ∘ TensorAlgebra.ι K := rfl
  rw [h, Set.range_comp, Algebra.adjoin_image, TensorAlgebra.adjoin_range_ι, Algebra.map_top,
    AlgHom.range_eq_top]
  exact RingCon.mk'_surjective _

/-- `U(𝔤'')` for `𝔤'' = 𝔤` is all of `U`: the image of `𝔤` generates `U`.
Catalogue: rt-con-restricted-enveloping-algebra. -/
theorem restrictedImage_top {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] (q : ℕ)
    (pMap : L → L) (S : Set L) : restrictedImage K q pMap S ⊤ = ⊤ := by
  rw [restrictedImage, show ((⊤ : LieSubalgebra K L) : Set L) = Set.univ from rfl, Set.image_univ,
    Set.range_comp, Algebra.adjoin_image, adjoin_range_ι, Algebra.map_top, AlgHom.range_eq_top]
  exact RingQuot.mkAlgHom_surjective K _

/-- Over `𝔽_p` with `x^{[p]} = x`, `x ∉ Z_Fr` (`Z_Fr = 𝔽_p[x^p - x]`, not the centre `U(𝔤)`).
Catalogue: rt-def-p-center-universal-enveloping-algebra. -/
theorem one_not_mem_pCenter_id : ι (ZMod p) (1 : ZMod p) ∉ pCenter (ZMod p) p id := by
  intro h
  have hle : pCenter (ZMod p) p (id : ZMod p → ZMod p) ≤
      AlgHom.equalizer (lift (ZMod p) (LieHom.id : ZMod p →ₗ⁅ZMod p⁆ ZMod p))
        (lift (ZMod p) 0) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨c, rfl⟩
    simp [ZMod.pow_card, hp.out.ne_zero]
  have h1 := (AlgHom.mem_equalizer _ _ _).1 (hle h)
  simp at h1

/-- Over `𝔽_p` with `x^{[p]} = 0`, `x ∉ Z_Fr = 𝔽_p[x^p]`: the generators are `p`-th powers.
Catalogue: rt-def-p-center-universal-enveloping-algebra. -/
theorem one_not_mem_pCenter_zero : ι (ZMod p) (1 : ZMod p) ∉ pCenter (ZMod p) p 0 := by
  intro h
  have hε : (DualNumber.eps : DualNumber (ZMod p)) ^ p = 0 :=
    pow_eq_zero_of_le hp.out.two_le (by rw [sq, DualNumber.eps_mul_eps])
  have hle : pCenter (ZMod p) p (0 : ZMod p → ZMod p) ≤
      AlgHom.equalizer (lift (ZMod p) (lineHom (ZMod p) (DualNumber (ZMod p)) DualNumber.eps))
        (lift (ZMod p) 0) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨c, rfl⟩
    simp [smul_pow, hε, hp.out.ne_zero]
  have h1 := (AlgHom.mem_equalizer _ _ _).1 (hle h)
  rw [lift_ι_apply, lift_ι_apply] at h1
  have h2 := congrArg TrivSqZeroExt.snd h1
  simp at h2

/-- Over `𝔽_p` with `x^{[p]} = 0`, the generator `x^p` lies in `Z_Fr` and is not a scalar:
`Z_Fr ≠ 𝔽_p`.
Catalogue: rt-def-p-center-universal-enveloping-algebra. -/
theorem ι_one_pow_mem_pCenter_zero :
    ι (ZMod p) (1 : ZMod p) ^ p ∈ pCenter (ZMod p) p 0 ∧
      ι (ZMod p) (1 : ZMod p) ^ p ∉
        (⊥ : Subalgebra (ZMod p) (UniversalEnvelopingAlgebra (ZMod p) (ZMod p))) := by
  refine ⟨?_, fun h => ?_⟩
  · have h : ι (ZMod p) (1 : ZMod p) ^ p - ι (ZMod p) ((0 : ZMod p → ZMod p) 1) ∈
        pCenter (ZMod p) p 0 := Algebra.subset_adjoin ⟨1, rfl⟩
    simpa using h
  · obtain ⟨c, hc⟩ := Algebra.mem_bot.1 h
    have h1 := congrArg (lift (ZMod p) (lineHom (ZMod p) (ZMod p)[X] X)) hc
    rw [AlgHom.commutes, map_pow, lift_ι_apply, lineHom_apply, one_smul,
      Polynomial.algebraMap_eq] at h1
    have hd := congrArg natDegree h1
    rw [natDegree_X_pow, natDegree_C] at hd
    exact hp.out.ne_zero hd.symm

/-- `ι_𝔤(1 ⊗ x) = x^p - x^{[p]}` on the generators `1 ⊗ x` of `Sym(𝔤^{(1)})` (`x ↦ 1 ⊗ x` the unit
`𝔤 → 𝔤^{(1)}` of base change).
Catalogue: rt-def-p-center-universal-enveloping-algebra. -/
theorem pCenterEmbedding_unit {K L : Type u} [CommRing K] [LieRing L] [LieAlgebra K L] (q : ℕ)
    [Fact q.Prime] [CharP K q] (pMap : L → L)
    (hadd : ∀ x y : L, ι K (x + y) ^ q - ι K (pMap (x + y)) =
      (ι K x ^ q - ι K (pMap x)) + (ι K y ^ q - ι K (pMap y)))
    (hsemi : ∀ (c : K) (x : L),
      ι K (c • x) ^ q - ι K (pMap (c • x)) = c ^ q • (ι K x ^ q - ι K (pMap x)))
    (hcent : ∀ x : L,
      ι K x ^ q - ι K (pMap x) ∈ Subalgebra.center K (UniversalEnvelopingAlgebra K L))
    (x : L) :
    pCenterEmbedding K q pMap hadd hsemi hcent (SymmetricAlgebra.ι K _
      ((ModuleCat.extendRestrictScalarsAdj (frobenius K q)).unit.app (ModuleCat.of K L) x)) =
      ι K x ^ q - ι K (pMap x) := by
  rw [pCenterEmbedding, AlgHom.comp_apply]
  erw [SymmetricAlgebra.lift_ι_apply, ← ModuleCat.extendRestrictScalarsAdj_homEquiv_apply,
    Equiv.apply_symm_apply]
  rfl

/-- Degenerate case: for the trivial action, `Z_HC` is all of `U(𝔤)`.
Catalogue: rt-def-harish-chandra-center. -/
theorem harishChandraCenter_trivial {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] :
    harishChandraPart (fun _ : Unit => (LieHom.id : L →ₗ⁅K⁆ L)) = ⊤ := by
  have hid : lift K (ι K) = AlgHom.id K (UniversalEnvelopingAlgebra K L) := by
    apply hom_ext
    ext x
    simp
  refine eq_top_iff.2 fun u _ => Algebra.mem_iInf.2 fun _ => (AlgHom.mem_equalizer _ _ _).2 ?_
  rw [LieHom.comp_id, hid]

/-- Invariance under every group element: with `G` acting on `𝔤 = ℚ` through `1` and `2`, the
element `x` (central in the commutative `U(𝔤)`) is not in `Z_HC`.
Catalogue: rt-def-harish-chandra-center. -/
theorem one_not_mem_harishChandraCenter_scale :
    ι ℚ (1 : ℚ) ∉ harishChandraPart (fun b : Bool => cond b LieHom.id (lineHom ℚ ℚ 2)) := by
  intro h
  have h2 := (AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 h false)
  have h3 := congrArg (lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ)) h2
  norm_num [lift_ι_apply] at h3

/-- `U(𝔤) → B` factors through `U⁰` iff `Z_HC` acts by the character of the trivial module
(`B = End(M)`: `U⁰`-modules are the `U(𝔤)`-modules with that central character).
Catalogue: rt-def-central-reduction-u-0-enveloping-algebra. -/
theorem trivialCentralReduction_factor_iff {K L G B : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] [Ring B] [Algebra K B] (ρ : G → L →ₗ⁅K⁆ L)
    (f : UniversalEnvelopingAlgebra K L →ₐ[K] B) :
    (∃ g : trivialCentralReduction K L ρ →ₐ[K] B, g.comp (RingQuot.mkAlgHom K _) = f) ↔
      ∀ z ∈ harishChandraPart ρ, f z = algebraMap K B (counitAlgHom K L z) := by
  constructor
  · rintro ⟨g, rfl⟩ z hz
    rw [AlgHom.comp_apply, RingQuot.mkAlgHom_rel K ⟨hz, rfl⟩]
    simp only [AlgHom.commutes]
  · intro h
    refine ⟨RingQuot.liftAlgHom K ⟨f, ?_⟩, AlgHom.ext fun x => ?_⟩
    · rintro a b ⟨ha, rfl⟩
      rw [h a ha, AlgHom.commutes]
    · exact RingQuot.liftAlgHom_mkAlgHom_apply K f _ x

/-- `U⁰ ≠ 0`: the trivial module `k` is a `U⁰`-module.
Catalogue: rt-def-central-reduction-u-0-enveloping-algebra. -/
theorem trivialCentralReduction_nontrivial {K L G : Type*} [CommRing K] [Nontrivial K]
    [LieRing L] [LieAlgebra K L] (ρ : G → L →ₗ⁅K⁆ L) :
    Nontrivial (trivialCentralReduction K L ρ) := by
  obtain ⟨g, -⟩ :=
    (trivialCentralReduction_factor_iff ρ (counitAlgHom K L)).2 fun z _ => rfl
  exact ⟨⟨1, 0, fun h => one_ne_zero (α := K) (by simpa using congrArg g h)⟩⟩

/-- Degenerate case: for the trivial action (`Z_HC = U(𝔤)`), every `x ∈ 𝔤` is `0` in `U⁰ = k`.
Catalogue: rt-def-central-reduction-u-0-enveloping-algebra. -/
theorem trivialCentralReduction_mk_ι {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (x : L) :
    (RingQuot.mkAlgHom K _ : UniversalEnvelopingAlgebra K L →ₐ[K]
      trivialCentralReduction K L (fun _ : Unit => (LieHom.id : L →ₗ⁅K⁆ L))) (ι K x) = 0 := by
  have hx : ι K x ∈ harishChandraPart (fun _ : Unit => (LieHom.id : L →ₗ⁅K⁆ L)) := by
    rw [harishChandraCenter_trivial]; trivial
  rw [RingQuot.mkAlgHom_rel K ⟨hx, rfl⟩, counitAlgHom, lift_ι_apply]
  simp

/-- The tautological connection on `O` (`∇_ξ = ξ`, the Frobenius pull-back of `O^{(1)}`) has
`p`-curvature `0`.
Catalogue: rt-def-p-curvature. -/
theorem pCurvature_tautological {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (q : ℕ)
    [Fact q.Prime] (hq : (q : A) = 0) (D : Derivation k A A) :
    Derivation.pCurvature q hq (fun D : Derivation k A A => (D : Module.End k A)) D = 0 :=
  sub_eq_zero.2 rfl

/-- On `𝔽₃[x]`, the connection `∇ = d + dx` (`∇_∂ e = ∂e + ∂(x) e`) has `ψ(d/dx) = 1`:
`ψ(d/dx)(x) = x`.
Catalogue: rt-def-p-curvature. -/
theorem pCurvature_derivative_X :
    Derivation.pCurvature 3 (CharP.cast_eq_zero _ 3)
      (fun D : Derivation (ZMod 3) (ZMod 3)[X] (ZMod 3)[X] =>
      (D : Module.End (ZMod 3) (ZMod 3)[X]) + LinearMap.mulLeft (ZMod 3) (D X))
      derivative' X = X := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 3)[X] 3
  have hpow (f : (ZMod 3)[X]) : Derivation.pthPower 3 (CharP.cast_eq_zero _ 3)
      (derivative' : Derivation (ZMod 3) (ZMod 3)[X] (ZMod 3)[X]) f =
      derivative (derivative (derivative f)) := rfl
  simp only [Derivation.pCurvature, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.mulLeft_apply, pow_succ, pow_zero, one_mul, Module.End.mul_apply,
    Derivation.coeFn_coe, hpow, derivative'_apply, derivative_X,
    derivative_one, derivative_add, derivative_zero, zero_mul,
    add_zero, zero_add]
  linear_combination h3

/-- The `D_X`-module instance (BMR Lemma 2.1.1): for `E` a module over `D_X = CrystallineDiffOp k A`
and `∇_ξ` the action of `ξ`, `ψ(ξ)` is the action of `ξ^p - ξ^{[p]} ∈ D_X` (`pthPowerSub`).
Catalogue: rt-def-p-curvature. -/
theorem pCurvature_crystalline {k A E : Type*} [CommRing k] [CommRing A] [Algebra k A] (q : ℕ)
    [Fact q.Prime] (hq : (q : A) = 0) [AddCommGroup E] [Module k E]
    [Module (Algebra.CrystallineDiffOp k A) E] [IsScalarTower k (Algebra.CrystallineDiffOp k A) E]
    (ξ : Derivation k A A) :
    Derivation.pCurvature q hq (fun η : Derivation k A A =>
        Algebra.lsmul k k E (LieRinehartAlgebra.Enveloping.ofLie k A _ η)) ξ =
      Algebra.lsmul k k E (Algebra.CrystallineDiffOp.pthPowerSub q hq ξ) := by
  rw [Derivation.pCurvature, Algebra.CrystallineDiffOp.pthPowerSub, map_sub, map_pow]

/-- In `M_n(k)`, `S` lies in the trace-zero matrices.
Catalogue: rt-con-commutator-subspace-s-radical-type-subspace-t-algebra. -/
theorem commutatorSpan_le_ker_trace {k n : Type*} [CommRing k] [Fintype n] [DecidableEq n] :
    Algebra.commutatorSpan k (Matrix n n k) ≤ LinearMap.ker (Matrix.traceLinearMap n k k) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, b, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace_sub,
    Matrix.trace_mul_comm, sub_self]

/-- For `M₂(k)`, every trace-zero matrix lies in `S`.
Catalogue: rt-con-commutator-subspace-s-radical-type-subspace-t-algebra. -/
theorem mem_commutatorSpan_of_trace_eq_zero {k : Type*} [Field k]
    (M : Matrix (Fin 2) (Fin 2) k) (hM : M.trace = 0) :
    M ∈ Algebra.commutatorSpan k (Matrix (Fin 2) (Fin 2) k) := by
  have hc (a b : Matrix (Fin 2) (Fin 2) k) : a * b - b * a ∈ Algebra.commutatorSpan k _ :=
    Submodule.subset_span ⟨a, b, rfl⟩
  rw [Matrix.trace_fin_two] at hM
  have h11 : M 1 1 = -M 0 0 := by linear_combination hM
  have hM' : M = M 0 0 • (!![0, 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0]) +
      M 0 1 • (!![1, 0; 0, 0] * !![0, 1; 0, 0] - !![0, 1; 0, 0] * !![1, 0; 0, 0]) +
      M 1 0 • (!![0, 0; 0, 1] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 0; 0, 1]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11]
  rw [hM']
  exact add_mem (add_mem (Submodule.smul_mem _ _ (hc _ _)) (Submodule.smul_mem _ _ (hc _ _)))
    (Submodule.smul_mem _ _ (hc _ _))

/-- In `M_n(𝔽_p)`, `tr(M^{p^n}) = tr(M)`. -/
theorem trace_pow_pow_card {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (ZMod p))
    (m : ℕ) : (M ^ p ^ m).trace = M.trace := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_mul, ZMod.trace_pow_card, ih, ZMod.pow_card]

/-- The `T` half for `M₂(𝔽_p)`: `T` is the trace-zero matrices (`tr(M^{p^n}) = tr M`).
Catalogue: rt-con-commutator-subspace-s-radical-type-subspace-t-algebra. -/
theorem mem_commutatorRadical_iff_trace_eq_zero (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    M ∈ Algebra.commutatorRadical (ZMod p) (Matrix (Fin 2) (Fin 2) (ZMod p)) p ↔ M.trace = 0 := by
  constructor
  · rintro ⟨n, -, hn⟩
    have h := commutatorSpan_le_ker_trace hn
    rwa [LinearMap.mem_ker, Matrix.traceLinearMap_apply, trace_pow_pow_card] at h
  · intro hM
    refine ⟨1, one_pos, mem_commutatorSpan_of_trace_eq_zero _ ?_⟩
    rw [pow_one, ZMod.trace_pow_card, hM, zero_pow hp.out.ne_zero]

/-- In `M₂(𝔽₅)`, `diag(1, 2) ∉ T`: its `5^n`-th powers are itself, of trace `3` (its square, of
trace `0`, lies in `S`: the exponents are powers of `p`).
Catalogue: rt-con-commutator-subspace-s-radical-type-subspace-t-algebra. -/
theorem diagonal_not_mem_commutatorRadical :
    Matrix.diagonal ![(1 : ZMod 5), 2] ∉
      Algebra.commutatorRadical (ZMod 5) (Matrix (Fin 2) (Fin 2) (ZMod 5)) 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rintro ⟨n, -, hn⟩
  have h := commutatorSpan_le_ker_trace hn
  rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.diagonal_pow,
    Matrix.trace_diagonal, Fin.sum_univ_two] at h
  simp only [Pi.pow_apply, ZMod.pow_card_pow, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  revert h
  decide

/-- Nilpotent elements lie in `T` (for `p > 1`).
Catalogue: rt-con-commutator-subspace-s-radical-type-subspace-t-algebra. -/
theorem mem_commutatorRadical_of_isNilpotent {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {q : ℕ} (hq : 1 < q) {r : A} (hr : IsNilpotent r) : r ∈ Algebra.commutatorRadical k A q := by
  obtain ⟨m, hm⟩ := hr
  refine ⟨m + 1, m.succ_pos, ?_⟩
  rw [pow_eq_zero_of_le (by have := (m + 1).lt_pow_self hq; omega) hm]
  exact zero_mem _

end UniversalEnvelopingAlgebra.CharPCenterSanity
