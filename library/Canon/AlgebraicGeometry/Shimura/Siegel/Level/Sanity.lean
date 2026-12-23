import Canon.AlgebraicGeometry.Shimura.Siegel.Level
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section

open TensorProduct
open LinearMap (BilinForm GeneralLinearGroup)

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ

namespace SiegelLevelSanity

/-- The standard symplectic form `u₀v₁ - u₁v₀` on `R²`. -/
def stdForm (R : Type*) [CommRing R] : BilinForm R (Fin 2 → R) :=
  LinearMap.mk₂ R (fun u v => u 0 * v 1 - u 1 * v 0)
    (fun u u' v => by simp only [Pi.add_apply]; ring)
    (fun c u v => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v v' => by simp only [Pi.add_apply]; ring)
    (fun c u v => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Evaluation of `stdForm`. -/
lemma stdForm_apply {R : Type*} [CommRing R] (u v : Fin 2 → R) :
    stdForm R u v = u 0 * v 1 - u 1 * v 0 := rfl

/-- The lattice `ℤ² ⊆ ℚ²`. -/
def intLattice : Submodule ℤ (Fin 2 → ℚ) := Submodule.pi Set.univ fun _ => 1

/-- Membership in `ℤ²`. -/
lemma mem_intLattice (x : Fin 2 → ℚ) :
    x ∈ intLattice ↔ (∃ n : ℤ, (n : ℚ) = x 0) ∧ ∃ n : ℤ, (n : ℚ) = x 1 := by
  simp [intLattice, Submodule.mem_pi, Submodule.mem_one, Fin.forall_fin_two]

/-- The element `x ↦ A x` of `GL(ℚ²)`, for `A` with inverse `B`. -/
def glOf (A B : Matrix (Fin 2) (Fin 2) ℚ) (h : A * B = 1) (h' : B * A = 1) :
    GeneralLinearGroup ℚ (Fin 2 → ℚ) where
  val := Matrix.toLin' A
  inv := Matrix.toLin' B
  val_inv := LinearMap.ext fun x => by
    rw [Module.End.mul_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, h,
      Matrix.one_mulVec, Module.End.one_apply]
  inv_val := LinearMap.ext fun x => by
    rw [Module.End.mul_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, h',
      Matrix.one_mulVec, Module.End.one_apply]

/-- Evaluation of `glOf`. -/
lemma glOf_apply (A B : Matrix (Fin 2) (Fin 2) ℚ) (h h' u) :
    ((glOf A B h h' : GeneralLinearGroup ℚ (Fin 2 → ℚ)) : Module.End ℚ (Fin 2 → ℚ)) u =
      A.mulVec u :=
  Matrix.toLin'_apply A u

/-- The coordinate swap `(x₀, x₁) ↦ (x₁, x₀)`. -/
def swap : GeneralLinearGroup ℚ (Fin 2 → ℚ) :=
  glOf !![0, 1; 1, 0] !![0, 1; 1, 0] (by rw [Matrix.one_fin_two, Matrix.mul_fin_two]; norm_num)
    (by rw [Matrix.one_fin_two, Matrix.mul_fin_two]; norm_num)

/-- The diagonal element `diag(2, 1/2)`. -/
def diagTwo : GeneralLinearGroup ℚ (Fin 2 → ℚ) :=
  glOf !![2, 0; 0, 1/2] !![1/2, 0; 0, 2] (by rw [Matrix.one_fin_two, Matrix.mul_fin_two]; norm_num)
    (by rw [Matrix.one_fin_two, Matrix.mul_fin_two]; norm_num)

/-- The unipotent element `(x₀, x₁) ↦ (x₀ + x₁, x₁)`. -/
def unip : GeneralLinearGroup ℚ (Fin 2 → ℚ) :=
  glOf !![1, 1; 0, 1] !![1, -1; 0, 1] (by rw [Matrix.one_fin_two, Matrix.mul_fin_two]; norm_num)
    (by rw [Matrix.one_fin_two, Matrix.mul_fin_two]; norm_num)

/-- `-1` lies in the level-`2` congruence subgroup of every lattice: `-x - x = 2 (-x)`.
Catalogue: nt-def-principal-congruence-subgroup-k-n-of-gsp-a-f. -/
theorem neg_one_mem_latticeCongruenceSubgroup_two {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (L : Submodule ℤ M) :
    (-1 : GeneralLinearGroup R M) ∈ GeneralLinearGroup.latticeCongruenceSubgroup L 2 := by
  refine GeneralLinearGroup.mem_latticeCongruenceSubgroup.2 ⟨fun x => ?_, fun x hx => ?_⟩
  · simp only [Units.val_neg, Units.val_one, LinearMap.neg_apply, Module.End.one_apply,
      neg_mem_iff]
  · refine ⟨-x, L.neg_mem hx, ?_⟩
    simp only [Units.val_neg, Units.val_one, LinearMap.neg_apply, Module.End.one_apply]
    abel

/-- `-1` does not lie in the level-`3` congruence subgroup of `ℤ ⊆ ℚ`: `-2 ∉ 3ℤ`.
Catalogue: nt-def-principal-congruence-subgroup-k-n-of-gsp-a-f. -/
theorem neg_one_not_mem_latticeCongruenceSubgroup_three :
    (-1 : GeneralLinearGroup ℚ ℚ) ∉
      GeneralLinearGroup.latticeCongruenceSubgroup (1 : Submodule ℤ ℚ) 3 := by
  intro h
  obtain ⟨y, hy, e⟩ :=
    (GeneralLinearGroup.mem_latticeCongruenceSubgroup.1 h).2 1 (Submodule.mem_one.2 ⟨1, by simp⟩)
  obtain ⟨n, rfl⟩ := Submodule.mem_one.1 hy
  simp only [Units.val_neg, Units.val_one, LinearMap.neg_apply, Module.End.one_apply,
    algebraMap_int_eq, eq_intCast, nsmul_eq_mul] at e
  norm_num at e
  have h2 : ((3 * n : ℤ) : ℚ) = ((-2 : ℤ) : ℚ) := by push_cast; linarith
  have h3 : 3 * n = -2 := by exact_mod_cast h2
  omega

/-- The swap of `ℤ²` preserves the lattice but is not symplectic (`ψ(swap u, swap v) = -ψ(u, v)`),
so it is not in `S(ℤ)`.
Catalogue: nt-def-integral-points-s-z-of-sp. -/
theorem swap_not_mem_integralSymplecticGroup :
    swap ∉ (stdForm ℚ).integralSymplecticGroup intLattice := by
  intro h
  have h1 := (Subgroup.mem_inf.1 h).1 ![1, 0] ![0, 1]
  simp [swap, glOf_apply, stdForm_apply] at h1
  norm_num at h1

/-- `diag(2, 1/2)` is symplectic but does not preserve `ℤ²`, so it is not in `S(ℤ)`.
Catalogue: nt-def-integral-points-s-z-of-sp. -/
theorem diagTwo_not_mem_integralSymplecticGroup :
    diagTwo ∉ (stdForm ℚ).integralSymplecticGroup intLattice := by
  intro h
  have h2 := ((GeneralLinearGroup.mem_latticeCongruenceSubgroup.1 (Subgroup.mem_inf.1 h).2).1
    ![1/2, 0]).1
  simp only [diagTwo, glOf_apply, mem_intLattice] at h2
  obtain ⟨⟨n, hn⟩, -⟩ := h2 ⟨⟨1, by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩,
    ⟨0, by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩⟩
  have h3 : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast; rw [hn]; norm_num
  have h4 : 2 * n = 1 := by exact_mod_cast h3
  omega

/-- The unipotent `(1 1; 0 1) ∈ SL₂(ℤ) = Sp₂(ℤ)` lies in `Γ(1)` for `(ℚ², ψ, ℤ²)`.
Catalogue: nt-def-full-siegel-modular-group-1. -/
theorem unip_mem_fullSiegelModularGroup :
    unip ∈ (stdForm ℚ).integralSymplecticGroup intLattice := by
  have hu : ∀ u : Fin 2 → ℚ, ((unip : GeneralLinearGroup ℚ (Fin 2 → ℚ)) :
      Module.End ℚ (Fin 2 → ℚ)) u = ![u 0 + u 1, u 1] := fun u => by
    rw [unip, glOf_apply]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine Subgroup.mem_inf.2 ⟨fun u v => ?_, ?_⟩
  · simp only [MonoidHom.inl_apply, Units.val_one, one_mul, hu, stdForm_apply]
    simp
    ring
  refine GeneralLinearGroup.mem_latticeCongruenceSubgroup.2 ⟨fun x => ?_, fun x hx => ?_⟩
  · rw [hu, mem_intLattice, mem_intLattice]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨⟨a - b, by push_cast; linarith⟩, ⟨b, hb⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨⟨a + b, by push_cast; linarith⟩, ⟨b, hb⟩⟩
  · rw [mem_intLattice] at hx
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
    refine ⟨![x 1, 0], (mem_intLattice _).2 ⟨⟨b, by simp [hb]⟩, ⟨0, by simp⟩⟩, ?_⟩
    rw [hu, one_smul]
    ext i; fin_cases i <;> simp

/-- Degenerate case `V(ℤ) = V`: the integrality condition is empty, so `S(ℤ) = Sp(ψ)(ℚ)`
for every `(V, ψ)` (for `ψ = 0` this is all of `GL(V)`).
Catalogue: nt-def-integral-points-s-z-of-sp. -/
theorem integralSymplecticGroup_top {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ψ : BilinForm ℚ V) : ψ.integralSymplecticGroup ⊤ = ψ.symplecticGroup :=
  inf_eq_left.2 fun _ _ => GeneralLinearGroup.mem_latticeCongruenceSubgroup.2
    ⟨fun _ => Iff.rfl, fun _ _ => ⟨_, Submodule.mem_top, (one_smul ℕ _).symm⟩⟩

/-- `(-1, 1)` is a symplectic similitude of every form. -/
lemma negOne_mem_similitudeGroup {A W : Type*} [CommRing A] [AddCommGroup W] [Module A W]
    (φ : BilinForm A W) : ((-1 : GeneralLinearGroup A W), (1 : Aˣ)) ∈ φ.similitudeGroup := by
  intro u v
  simp

/-- `(-1, 1) ∈ K(2)` for every `(V, ψ, V(ℤ))`.
Catalogue: nt-def-principal-congruence-subgroup-k-n-of-gsp-a-f. -/
theorem negOne_mem_principalCongruenceSubgroup_two {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ψ : BilinForm ℚ V) (L : Submodule ℤ V) :
    (⟨_, negOne_mem_similitudeGroup (ψ.baseChange 𝔸f)⟩ : (ψ.baseChange 𝔸f).similitudeGroup) ∈
      ψ.principalCongruenceSubgroup L 2 := by
  refine Subgroup.mem_inf.2 ⟨neg_one_mem_latticeCongruenceSubgroup_two _, ?_⟩
  rw [Subgroup.mem_comap, MonoidHom.comp_apply]
  have h1 : LinearMap.BilinForm.multiplier (ψ.baseChange 𝔸f)
      ⟨_, negOne_mem_similitudeGroup (ψ.baseChange 𝔸f)⟩ = 1 := rfl
  rw [h1, map_one]
  exact Subgroup.one_mem _

/-- The multiplier of an element of `K(N)` is `≡ 1 mod N Ẑ`.
Catalogue: nt-def-principal-congruence-subgroup-k-n-of-gsp-a-f. -/
theorem multiplier_sub_one_of_mem_principalCongruenceSubgroup {V : Type*} [AddCommGroup V]
    [Module ℚ V] (ψ : BilinForm ℚ V) (L : Submodule ℤ V) (N : ℕ)
    (g : (ψ.baseChange 𝔸f).similitudeGroup) (hg : g ∈ ψ.principalCongruenceSubgroup L N) :
    ∃ a ∈ Submodule.span ℤ {a : 𝔸f |
      ∀ v : IsDedekindDomain.HeightOneSpectrum ℤ, a v ∈ v.adicCompletionIntegers ℚ},
      (g.1.2 : 𝔸f) - 1 = N • a := by
  have h := (GeneralLinearGroup.mem_latticeCongruenceSubgroup.1 (Subgroup.mem_inf.1 hg).2).2 1
    (Submodule.subset_span fun v => one_mem _)
  obtain ⟨a, ha, e⟩ := h
  exact ⟨a, ha, by simpa [LinearMap.BilinForm.multiplier] using e⟩

/-- The place `(3)` of `ℚ`. -/
def placeThree : IsDedekindDomain.HeightOneSpectrum ℤ :=
  ⟨Ideal.span {3}, (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_three,
    by rw [Ne, Ideal.span_singleton_eq_bot]; norm_num⟩

/-- The component at `(3)` of `𝔸_f ⊗_ℚ ℚ ≅ 𝔸_f`. -/
def evalThree : 𝔸f ⊗[ℚ] ℚ →+ placeThree.adicCompletion ℚ :=
  (⟨⟨fun a : 𝔸f => a placeThree, rfl⟩, fun _ _ => rfl⟩ : 𝔸f →+ _).comp
    (TensorProduct.rid ℚ 𝔸f).toLinearMap.toAddMonoidHom

/-- The component at `(3)` of an element of `V(Ẑ) ⊆ 𝔸_f ⊗ ℚ` for `V(ℤ) = ℤ` lies in `ℤ₃`. -/
lemma evalThree_mem {x : 𝔸f ⊗[ℚ] ℚ} (hx : x ∈ Submodule.span ℤ {x | ∃ a : 𝔸f,
      (∀ v : IsDedekindDomain.HeightOneSpectrum ℤ, a v ∈ v.adicCompletionIntegers ℚ) ∧
        ∃ y ∈ (1 : Submodule ℤ ℚ), x = a ⊗ₜ[ℚ] y}) :
    evalThree x ∈ placeThree.adicCompletionIntegers ℚ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, y, hy, rfl⟩ := hx
    obtain ⟨n, rfl⟩ := Submodule.mem_one.1 hy
    have h1 : evalThree (a ⊗ₜ[ℚ] (algebraMap ℤ ℚ n)) = n • a placeThree := by
      rw [algebraMap_int_eq, eq_intCast, ← zsmul_one, TensorProduct.tmul_smul, map_zsmul]
      congr 1
      simp [evalThree]
      rfl
    rw [h1]
    exact zsmul_mem (ha placeThree) n
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul n x _ hx => rw [map_zsmul]; exact zsmul_mem hx n

/-- `|3|₃ < 1`. -/
lemma valued_three_lt_one : Valued.v (3 : placeThree.adicCompletion ℚ) < 1 := by
  have := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation
    (K := ℚ) (v := placeThree) (3 : ℤ)
  have h3 := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
    (K := ℚ) placeThree (3 : ℤ)).2 (Ideal.subset_span rfl)
  rw [← this] at h3
  simpa using h3

/-- `(-1, 1) ∉ K(3)` for `(V, ψ, V(ℤ)) = (ℚ, 0, ℤ)`: the multiplier clause holds, but
`-x - x = -2x ∉ 3 V(Ẑ)` for `x = 1 ⊗ 1`, since `-2 ∉ 3ℤ₃` at the place `(3)`.
Catalogue: nt-def-principal-congruence-subgroup-k-n-of-gsp-a-f. -/
theorem negOne_not_mem_principalCongruenceSubgroup_three :
    (⟨_, negOne_mem_similitudeGroup ((0 : BilinForm ℚ ℚ).baseChange 𝔸f)⟩ :
        ((0 : BilinForm ℚ ℚ).baseChange 𝔸f).similitudeGroup) ∉
      (0 : BilinForm ℚ ℚ).principalCongruenceSubgroup (1 : Submodule ℤ ℚ) 3 := by
  intro h
  have hx : (1 : 𝔸f) ⊗ₜ[ℚ] (1 : ℚ) ∈ Submodule.span ℤ {x | ∃ a : 𝔸f,
      (∀ v : IsDedekindDomain.HeightOneSpectrum ℤ, a v ∈ v.adicCompletionIntegers ℚ) ∧
        ∃ y ∈ (1 : Submodule ℤ ℚ), x = a ⊗ₜ[ℚ] y} :=
    Submodule.subset_span ⟨1, fun v => one_mem _, 1, Submodule.mem_one.2 ⟨1, by simp⟩, rfl⟩
  obtain ⟨y, hy, e⟩ :=
    (GeneralLinearGroup.mem_latticeCongruenceSubgroup.1 (Subgroup.mem_inf.1 h).1).2 _ hx
  have e' := congrArg evalThree e
  have h1 : evalThree ((1 : 𝔸f) ⊗ₜ[ℚ] (1 : ℚ)) = 1 := by
    simp [evalThree]
    rfl
  simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply, MonoidHom.coe_fst,
    Units.val_neg, Units.val_one, LinearMap.neg_apply, Module.End.one_apply, map_sub, map_neg,
    map_nsmul, h1] at e'
  have key : (1 : placeThree.adicCompletion ℚ) = 3 * (evalThree y + 1) := by
    rw [nsmul_eq_mul] at e'
    push_cast at e'
    linear_combination e'
  have hv := congrArg Valued.v key
  rw [map_one, map_mul] at hv
  have hy1 : Valued.v (evalThree y + 1) ≤ 1 := add_mem (evalThree_mem hy) (one_mem _)
  exact (lt_of_le_of_lt (mul_le_of_le_one_right' hy1) valued_three_lt_one).ne' hv

/-- Degenerate case `V(ℤ) = 0`: `V(Ẑ) = 0`, so every `g` passes and `(g, ν) ∈ K(N)` is the
multiplier clause alone, `ν Ẑ = Ẑ` and `ν a - a ∈ N Ẑ` for `a ∈ Ẑ`.
Catalogue: nt-def-principal-congruence-subgroup-k-n-of-gsp-a-f. -/
theorem mem_principalCongruenceSubgroup_bot_iff {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ψ : BilinForm ℚ V) (N : ℕ) (g : (ψ.baseChange 𝔸f).similitudeGroup) :
    g ∈ ψ.principalCongruenceSubgroup ⊥ N ↔
      (∀ a : 𝔸f, (g.1.2 : 𝔸f) * a ∈ Submodule.span ℤ {a : 𝔸f |
          ∀ v : IsDedekindDomain.HeightOneSpectrum ℤ, a v ∈ v.adicCompletionIntegers ℚ} ↔
        a ∈ Submodule.span ℤ {a : 𝔸f |
          ∀ v : IsDedekindDomain.HeightOneSpectrum ℤ, a v ∈ v.adicCompletionIntegers ℚ}) ∧
      ∀ a ∈ Submodule.span ℤ {a : 𝔸f |
          ∀ v : IsDedekindDomain.HeightOneSpectrum ℤ, a v ∈ v.adicCompletionIntegers ℚ},
        ∃ b ∈ Submodule.span ℤ {a : 𝔸f |
          ∀ v : IsDedekindDomain.HeightOneSpectrum ℤ, a v ∈ v.adicCompletionIntegers ℚ},
          (g.1.2 : 𝔸f) * a - a = N • b := by
  have hbot : Submodule.span ℤ {x : 𝔸f ⊗[ℚ] V | ∃ a : 𝔸f,
      (∀ v : IsDedekindDomain.HeightOneSpectrum ℤ, a v ∈ v.adicCompletionIntegers ℚ) ∧
        ∃ y ∈ (⊥ : Submodule ℤ V), x = a ⊗ₜ[ℚ] y} = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro x ⟨a, -, y, hy, rfl⟩
    rw [(Submodule.mem_bot ℤ).1 hy, TensorProduct.tmul_zero]
  have hg : ∀ k : GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V),
      k ∈ GeneralLinearGroup.latticeCongruenceSubgroup (⊥ : Submodule ℤ (𝔸f ⊗[ℚ] V)) N := by
    intro k
    have hk : Function.Injective (k : Module.End 𝔸f (𝔸f ⊗[ℚ] V)) :=
      ((Module.End.isUnit_iff _).1 k.isUnit).1
    refine GeneralLinearGroup.mem_latticeCongruenceSubgroup.2 ⟨fun x => ?_, fun x hx => ?_⟩
    · simp only [Submodule.mem_bot]
      exact map_eq_zero_iff _ hk
    · refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [(Submodule.mem_bot ℤ).1 hx, map_zero, sub_zero, smul_zero]
  rw [LinearMap.BilinForm.principalCongruenceSubgroup, hbot, Subgroup.mem_inf, Subgroup.mem_comap,
    Subgroup.mem_comap, GeneralLinearGroup.mem_latticeCongruenceSubgroup]
  exact and_iff_right (hg _)

/-- `ψ_N` is perfect for the standard `(ℤ², ψ)`: if `ψ_N(x, y) = 0` for all `y` then `x = 0`.
Catalogue: nt-def-v-z-nz-and-the-induced-pairing-n. -/
theorem baseChange_stdForm_separatingLeft (N : ℕ) (x : ZMod N ⊗[ℤ] (Fin 2 → ℤ))
    (hx : ∀ y, (stdForm ℤ).baseChange (ZMod N) x y = 0) : x = 0 := by
  let b := (Pi.basisFun ℤ (Fin 2)).baseChange (ZMod N)
  have key : ∀ i j, (stdForm ℤ).baseChange (ZMod N) (b i) (b j) =
      ((stdForm ℤ (Pi.single i 1) (Pi.single j 1) : ℤ) : ZMod N) := by
    intro i j
    simp [b, Module.Basis.baseChange_apply, Pi.basisFun_apply]
  have h0 := hx (b 1)
  have h1 := hx (b 0)
  rw [← b.sum_repr x] at h0 h1
  simp only [Fin.sum_univ_two, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    key, stdForm_apply, smul_eq_mul] at h0 h1
  simp at h0 h1
  have hr : b.repr x = 0 := by
    ext i; fin_cases i
    · simpa using h0
    · simpa using h1
  exact b.repr.map_eq_zero_iff.1 hr

/-- Degenerate case `N = 1`: `V(ℤ/1ℤ) = 0` and `ψ_1 = 0`, for every `ℤ`-valued `ψ`.
Catalogue: nt-def-v-z-nz-and-the-induced-pairing-n. -/
theorem baseChange_zmod_one {L : Type*} [AddCommGroup L] (ψ : BilinForm ℤ L) :
    ψ.baseChange (ZMod 1) = 0 :=
  LinearMap.ext fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _

/-- `g ∈ ker(GL(R) → GL(S))` iff every entry of `g - 1` lies in `ker f`. -/
lemma mem_ker_map_iff {h : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : GL (Fin h) R) : g ∈ (Matrix.GeneralLinearGroup.map f).ker ↔
      ∀ i j, (g : Matrix (Fin h) (Fin h) R) i j - (1 : Matrix (Fin h) (Fin h) R) i j ∈
        RingHom.ker f := by
  rw [MonoidHom.mem_ker, Units.ext_iff, ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Matrix.GeneralLinearGroup.map_apply, RingHom.sub_mem_ker_iff, Units.val_one,
    Matrix.one_apply, Matrix.one_apply, apply_ite f, map_one, map_zero]

/-- `N_n = {g ≡ 1 mod ℓ^n}` is the kernel of `GL_h(ℤ_ℓ) → GL_h(ℤ/ℓ^n)`.
Catalogue: nt-con-principal-congruence-subgroup-2. -/
theorem principalCongruenceSubgroupMod_eq_ker_toZModPow (p : ℕ) [Fact p.Prime] (h n : ℕ) :
    Matrix.GeneralLinearGroup.principalCongruenceSubgroupMod (Fin h)
        (Ideal.span {(p : ℤ_[p]) ^ n}) =
      (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n))).ker := by
  ext g
  rw [Matrix.GeneralLinearGroup.principalCongruenceSubgroupMod, mem_ker_map_iff, mem_ker_map_iff,
    Ideal.mk_ker, PadicInt.ker_toZModPow]

/-- `-1 ≡ 1 mod 2`: `-1 ∈ N(2) ⊆ GL₂(ℤ)`.
Catalogue: nt-con-principal-congruence-subgroup-2. -/
theorem neg_one_mem_principalCongruenceSubgroupMod_two :
    (-1 : GL (Fin 2) ℤ) ∈
      Matrix.GeneralLinearGroup.principalCongruenceSubgroupMod (Fin 2) (Ideal.span {(2 : ℤ)}) := by
  rw [Matrix.GeneralLinearGroup.principalCongruenceSubgroupMod, mem_ker_map_iff, Ideal.mk_ker]
  intro i j
  rw [Units.val_neg, Units.val_one, Matrix.neg_apply, Ideal.mem_span_singleton]
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq]; exact ⟨-1, by norm_num⟩
  · rw [Matrix.one_apply_ne hij]; simp

/-- `-1 ≢ 1 mod 3`: `-1 ∉ N(3) ⊆ GL₂(ℤ)`, although `det(-1) = 1` and `-1` is scalar.
Catalogue: nt-con-principal-congruence-subgroup-2. -/
theorem neg_one_not_mem_principalCongruenceSubgroupMod_three :
    (-1 : GL (Fin 2) ℤ) ∉
      Matrix.GeneralLinearGroup.principalCongruenceSubgroupMod (Fin 2) (Ideal.span {(3 : ℤ)}) := by
  rw [Matrix.GeneralLinearGroup.principalCongruenceSubgroupMod, mem_ker_map_iff, Ideal.mk_ker]
  intro h
  have h00 := h 0 0
  rw [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq,
    Ideal.mem_span_singleton] at h00
  omega

/-- Degenerate case `I = 0`: `N((0)) = 1`, reduction modulo `(0)` being injective.
Catalogue: nt-con-principal-congruence-subgroup-2. -/
theorem principalCongruenceSubgroupMod_bot {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] :
    Matrix.GeneralLinearGroup.principalCongruenceSubgroupMod ι (⊥ : Ideal R) = ⊥ := by
  refine eq_bot_iff.2 fun g hg => (Subgroup.mem_bot).2 (Units.ext (Matrix.ext fun i j => ?_))
  rw [Matrix.GeneralLinearGroup.principalCongruenceSubgroupMod, MonoidHom.mem_ker,
    ← map_one (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk ⊥)), Units.ext_iff,
    ← Matrix.ext_iff] at hg
  exact sub_eq_zero.1 (Ideal.mem_bot.1 (Ideal.Quotient.eq.1 (hg i j)))

section Level

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- Every polarised `V/Λ` has a level-`1` structure relative to `(ℤ², ψ)`: `V(ℤ/1) = 0 = A(ℂ)_1`.
Catalogue: nt-def-level-structure-2. -/
theorem nonempty_levelStructure_one (E : RiemannForm Λ) (ψ : BilinForm ℤ (Fin 2 → ℤ)) :
    Nonempty (E.LevelStructure ψ 1) := by
  have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.2 rfl
  have : Unique (nsmulAddMonoidHom 1 : V ⧸ Λ.toAddSubgroup →+ V ⧸ Λ.toAddSubgroup).ker :=
    { default := 0
      uniq := fun x => Subtype.ext (by
        have hx : (1 : ℕ) • x.1 = 0 := AddMonoidHom.mem_ker.1 x.2
        simpa using hx) }
  exact ⟨⟨AddEquiv.ofUnique, 1, fun _ _ => Subsingleton.elim _ _⟩⟩

/-- Under a level-`N` structure, `ψ_N(x, y) = 1` forces `e_N(η x, η y)` to be a unit.
Catalogue: nt-def-level-structure-2. -/
theorem isUnit_weilPairing_of_levelStructure {L : Type*} [AddCommGroup L] {ψ : BilinForm ℤ L}
    {E : RiemannForm Λ} {N : ℕ} (η : E.LevelStructure ψ N) (x y : ZMod N ⊗[ℤ] L)
    (hxy : ψ.baseChange (ZMod N) x y = 1) :
    IsUnit (E.weilPairing N (η.toAddEquiv x) (η.toAddEquiv y)) := by
  obtain ⟨u, hu⟩ := η.exists_unit
  rw [hu, hxy, mul_one]
  exact u.isUnit

/-- A level-`N` structure for `ψ = 0` forces the Weil pairing `e_N` to vanish on `A(ℂ)_N`.
Catalogue: nt-def-level-structure-2. -/
theorem weilPairing_eq_zero_of_levelStructure_zero {L : Type*} [AddCommGroup L]
    {E : RiemannForm Λ} {N : ℕ} (η : E.LevelStructure (0 : BilinForm ℤ L) N) (x y) :
    E.weilPairing N x y = 0 := by
  obtain ⟨u, hu⟩ := η.exists_unit
  simpa using hu (η.toAddEquiv.symm x) (η.toAddEquiv.symm y)

end Level

/-- The form `Re(ū v)` on `ℂ`. -/
def reForm : BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ (fun u v => (star u * v).re)
    (fun u u' v => by simp [add_mul])
    (fun c u v => by simp [Complex.mul_re]; ring)
    (fun u v v' => by simp [mul_add])
    (fun c u v => by simp [Complex.mul_re]; ring)

/-- The form `Re(u v)` on `ℂ` (no conjugation). -/
def mulForm : BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ (fun u v => (u * v).re)
    (fun u u' v => by simp [add_mul])
    (fun c u v => by simp [Complex.mul_re]; ring)
    (fun u v v' => by simp [mul_add])
    (fun c u v => by simp [Complex.mul_re]; ring)

/-- `(ℂ, Re(ū v))` is a Hermitian module over `(ℂ, conj)`.
Catalogue: nt-def-hermitian-module. -/
theorem exists_hermitianModule_reForm : ∃ M : HermitianModule ℝ ℂ ℂ, M.form = reForm :=
  ⟨⟨reForm, ⟨⟨fun u v => by
      change (star u * v).re = (star v * u).re
      rw [← Complex.conj_re, ← Complex.star_def, star_mul, star_star]⟩,
    fun b u v => by
      change (star (star b • u) * v).re = (star u * (b • v)).re
      simp only [smul_eq_mul, star_mul, star_star, mul_assoc]⟩⟩, rfl⟩

/-- **Model.** The Hermitian `(ℂ, conj)`-module `(ℂ, Re(ū v))` over `k = ℝ` (Kottwitz §2, `B = ℂ`
a finite-dimensional semisimple `ℝ`-algebra with involution): `Re(ū v)` is symmetric and
`(b u, v) = (u, b̄ v)`.
Catalogue: nt-def-hermitian-module. -/
def reFormHermitianModule : HermitianModule ℝ ℂ ℂ where
  form := reForm
  isBalancedHermitian := ⟨⟨fun u v => by
      change (star u * v).re = (star v * u).re
      rw [← Complex.conj_re, ← Complex.star_def, star_mul, star_star]⟩,
    fun b u v => by
      change (star (star b • u) * v).re = (star u * (b • v)).re
      simp only [smul_eq_mul, star_mul, star_star, mul_assoc]⟩

/-- The form of `reFormHermitianModule` is `Re(ū v)`, nonzero: `(1, 1) = 1`.
Catalogue: nt-def-hermitian-module. -/
theorem reFormHermitianModule_form_one : reFormHermitianModule.form 1 1 = 1 := by
  change (star (1 : ℂ) * 1).re = 1
  simp

/-- `(ℂ, 0)` is a Hermitian module over `(ℂ, conj)`: no positivity is required.
Catalogue: nt-def-hermitian-module. -/
theorem exists_hermitianModule_zero : ∃ M : HermitianModule ℝ ℂ ℂ, M.form = 0 :=
  ⟨⟨0, ⟨⟨fun _ _ => rfl⟩, fun _ _ _ => rfl⟩⟩, rfl⟩

/-- The symmetric form `Re(u v)` does not make `ℂ` a Hermitian `(ℂ, conj)`-module.
Catalogue: nt-def-hermitian-module. -/
theorem not_exists_hermitianModule_mulForm : ¬ ∃ M : HermitianModule ℝ ℂ ℂ, M.form = mulForm := by
  rintro ⟨M, hM⟩
  have h := M.isBalancedHermitian.isBalanced Complex.I 1 Complex.I
  rw [hM] at h
  change ((star Complex.I • (1 : ℂ)) * Complex.I).re = ((1 : ℂ) * (Complex.I • Complex.I)).re at h
  simp at h
  norm_num at h

end SiegelLevelSanity
