/-
Tests for ℓ-weight spaces, characters and q-characters in category O.
-/
import Canon.GarsideBaxter.CategoryO
import Canon.Lemmas.GarsideBaxter.Baxter.LCharacterRing
import Canon.Lemmas.GarsideBaxter.Baxter.OneDimensionalSimple
import Canon.Lemmas.GarsideBaxter.Baxter.RestrictCharacter
import Canon.Lemmas.GarsideBaxter.Baxter.SlTwo
import Canon.Lemmas.GarsideBaxter.Baxter.WeightSums
import Canon.Lemmas.GarsideBaxter.Examples.BorelSlTwo
import Canon.Lemmas.GarsideBaxter.Examples.ExpSeries
import Canon.Lemmas.GarsideBaxter.Examples.PrefundamentalSlTwo
import Canon.Lemmas.GarsideBaxter.Prefundamental.QCharacterShape
import Canon.Lemmas.GarsideBaxter.QChar.RationalLWeight
import Canon.Lemmas.GarsideBaxter.QChar.TrivialModule
import Canon.Lemmas.RootSystem.TypeAFinite
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for characters and q-characters in category `O`

* A vector of `V_Ψ` is killed by one power of all `φ^+_{i,m} - Ψ_{i,m}`, and in category `O` the
  power may as well depend on the operator; spaces of different
  ℓ-weights meet in `0`; where the `k_i` are diagonalisable `V_Ψ` has weight `Ψ(0)`; spaces of
  isomorphic modules correspond.
* For `C` indecomposable of finite type and `q` no root of unity all `φ^+_{i,m}` are in the Borel
  algebra. In category `O` the q-character is in `ℰ_ℓ` and a character is the sum of the
  q-character over the ℓ-weights of that weight; on restrictions of modules over the quantum
  affine algebra it is their q-character, each monomial replaced by its ℓ-weight.
* On the evaluation module of `sl(2)` there are two lines, with the series
  `q (1 - a q⁻² z) / (1 - a z)` and `q⁻¹ (1 - a q² z) / (1 - a z)`; on its self-extension two
  planes, not made of eigenvectors; the top of a Verma module; the one-dimensional modules `[μ]`.
* On the restriction of the two-dimensional module of the quantum affine algebra the q-character
  is that of the module with each `Y` replaced by its series.
* The q-characters and characters of these modules, and `χ_q = [1 - b z] χ` for the prefundamental
  module `L^+_b`.
* `ℰ_ℓ` contains the classes of the rational ℓ-weights and the series going down, and neither a
  series going up, nor infinitely many ℓ-weights of one weight, nor `[exp z]`; it is closed under
  its product, which is associative, commutative and distributive there, with unit `[1]`, and is the
  one of the group algebra on finite sums, commutes, and squares the series going down to the
  series with coefficients `n + 1`.
* The sum over the ℓ-weights of each weight is multiplicative on `ℰ_ℓ` and undoes `∑ c_ω [ω]`;
  every one-dimensional module `[ω]`, in every rank, has q-character and character `[ω]`.
* In type `B₂` the inverse of the short simple root and of the sum of the roots lie below `1`; the
  weights below a weight are those allowed in category `O`.
-/

namespace GarsideBaxter

namespace CategoryOSanity

open QuantumGroup QuantumGroup.QuantumAffine SlTwoModels
open scoped ModuleCat

section general

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

/-- Property. A vector of `V_Ψ` is one killed by a power, the same for all `i` and `m`, of
`φ^+_{i,m} - Ψ_{i,m}`. -/
theorem mem_lWeightSpace_iff (hphi : ∀ i (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q)
    (Ψ : I → PowerSeries ℂ) (v : V) :
    v ∈ Borel.lWeightSpace C q V Ψ ↔
      ∃ p : ℕ, ∀ i (m : ℕ), ∀ h : toLoop C q (phi C q 1 i m) ∈ borel C q,
        ((Algebra.lsmul ℂ ℂ V (⟨_, h⟩ : borel C q) - PowerSeries.coeff m (Ψ i) • 1) ^ p :
          Module.End ℂ V) v = 0 := by
  rw [Borel.lWeightSpace, Submodule.mem_iSup_of_directed]
  · refine exists_congr fun p => ?_
    simp only [Submodule.mem_iInf]
    refine forall_congr' fun i => forall_congr' fun m => ?_
    rw [iSup_pos (hphi i m), Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
    exact ⟨fun H _ => H, fun H => H _⟩
  · refine Monotone.directed_le fun _ _ hp => iInf_mono fun i => iInf_mono fun m =>
      iSup_mono fun h => ?_
    exact (Module.End.genEigenspace _ _).monotone (by exact_mod_cast hp)

/-- Property. The vectors of `V_Ψ` lie in each generalised eigenspace. -/
theorem lWeightSpace_le_maxGenEigenspace (Ψ : I → PowerSeries ℂ) (i : I) (m : ℕ)
    (h : toLoop C q (phi C q 1 i m) ∈ borel C q) :
    Borel.lWeightSpace C q V Ψ ≤ Module.End.maxGenEigenspace
      (Algebra.lsmul ℂ ℂ V (⟨_, h⟩ : borel C q)) (PowerSeries.coeff m (Ψ i)) :=
  iSup_le fun _ => iInf_le_of_le i <| iInf_le_of_le m <| iSup_le fun _ =>
    (Module.End.genEigenspace _ _).monotone le_top

/-- Property. The spaces of two different ℓ-weights meet in `0`. -/
theorem lWeightSpace_disjoint (hphi : ∀ i (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q)
    {Ψ Ψ' : I → PowerSeries ℂ} (hne : Ψ ≠ Ψ') :
    Disjoint (Borel.lWeightSpace C q V Ψ) (Borel.lWeightSpace C q V Ψ') := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  obtain ⟨m, hm⟩ : ∃ m, PowerSeries.coeff m (Ψ i) ≠ PowerSeries.coeff m (Ψ' i) := by
    by_contra h
    push Not at h
    exact hi (PowerSeries.ext h)
  exact (Module.End.disjoint_genEigenspace _ hm ⊤ ⊤).mono
    (lWeightSpace_le_maxGenEigenspace Ψ i m (hphi i m))
    (lWeightSpace_le_maxGenEigenspace Ψ' i m (hphi i m))

/-- Property. If the weight spaces span, then `V_Ψ` lies in the weight space of the constant
terms of `Ψ`. -/
theorem lWeightSpace_le_weightSpace
    (hV : (⨆ ω : I → ℂˣ, QuantumAffine.Borel.weightSpace C q V ω) = ⊤) (Ψ : I → PowerSeries ℂ)
    (ω : I → ℂˣ) (hω : ∀ i, PowerSeries.constantCoeff (Ψ i) = (ω i : ℂ)) :
    Borel.lWeightSpace C q V Ψ ≤ QuantumAffine.Borel.weightSpace C q V ω := by
  intro v hv
  refine (Submodule.mem_iInf _).2 fun i => ?_
  set A : Module.End ℂ V := Algebra.lsmul ℂ ℂ V (QuantumAffine.Borel.k C q 1 i)
  have hg : v ∈ A.maxGenEigenspace (ω i : ℂ) := by
    have h0 : toLoop C q (phi C q 1 i (0 : ℕ)) = QuantumAffine.Borel.k C q 1 i :=
      congrArg (toLoop C q) (phi_zero 1 i)
    have h := lWeightSpace_le_maxGenEigenspace Ψ i 0
      (h0 ▸ (QuantumAffine.Borel.k C q 1 i).2) hv
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hω] at h
    convert h using 3
    exact Subtype.ext h0.symm
  have hle : (⨆ ω' : I → ℂˣ, QuantumAffine.Borel.weightSpace C q V ω') ≤
      A.eigenspace (ω i : ℂ) ⊔ ⨆ μ, ⨆ (_ : μ ≠ (ω i : ℂ)), A.maxGenEigenspace μ := by
    refine iSup_le fun ω' => (iInf_le _ i).trans ?_
    by_cases h : (ω' i : ℂ) = ω i
    · rw [h]; exact le_sup_left
    · exact le_sup_of_le_right
        (le_iSup₂_of_le _ h Module.End.eigenspace_le_maxGenEigenspace)
  obtain ⟨x, hx, y, hy, rfl⟩ :=
    Submodule.mem_sup.1 (hle (hV.symm ▸ (Submodule.mem_top : v ∈ ⊤)))
  have hy' : y ∈ A.maxGenEigenspace (ω i : ℂ) := by
    simpa using sub_mem hg (Module.End.eigenspace_le_maxGenEigenspace hx)
  have hy0 : y = 0 :=
    Submodule.disjoint_def.1 (A.independent_maxGenEigenspace (ω i : ℂ)) y hy' hy
  rwa [hy0, add_zero]

/-- Property. A family of series with a constant term `0`, which is no ℓ-weight, has the space
`0`: the `k_i` are invertible. -/
theorem lWeightSpace_of_constantCoeff_eq_zero (Ψ : I → PowerSeries ℂ) (i : I)
    (hi : PowerSeries.constantCoeff (Ψ i) = 0) : Borel.lWeightSpace C q V Ψ = ⊥ := by
  refine eq_bot_iff.2 <| iSup_le fun p => iInf_le_of_le i <| iInf_le_of_le 0 <| iSup_le fun h => ?_
  intro v hv
  rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hi, zero_smul, sub_zero, ← map_pow] at hv
  have hk : (⟨_, h⟩ : borel C q) = QuantumAffine.Borel.k C q 1 i :=
    Subtype.ext (congrArg (toLoop C q) (phi_zero 1 i))
  have e : ∀ s, QuantumAffine.Borel.k C q s i * QuantumAffine.Borel.k C q (-s) i = 1 := fun s =>
    Subtype.ext <| (map_mul (toLoop C q) _ _).symm.trans <|
      (congrArg (toLoop C q) (k_mul_k_neg s i)).trans (map_one _)
  have hu : IsUnit (⟨_, h⟩ : borel C q) :=
    hk ▸ ⟨⟨_, _, e 1, by simpa using e (-1)⟩, rfl⟩
  rw [Submodule.mem_bot]
  exact (hu.pow p).smul_eq_zero.1 hv

/-- Property. An isomorphism carries `V_Ψ` to the space of the same ℓ-weight. -/
theorem lWeightSpace_equiv {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (borel C q) W]
    [IsScalarTower ℂ (borel C q) W]
    (hphi : ∀ i (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q) (e : V ≃ₗ[borel C q] W)
    (Ψ : I → PowerSeries ℂ) (v : V) :
    v ∈ Borel.lWeightSpace C q V Ψ ↔ e v ∈ Borel.lWeightSpace C q W Ψ := by
  rw [mem_lWeightSpace_iff hphi, mem_lWeightSpace_iff hphi]
  refine exists_congr fun p =>
    forall_congr' fun i => forall_congr' fun m => forall_congr' fun h => ?_
  have key : ∀ u, e ((Algebra.lsmul ℂ ℂ V (⟨_, h⟩ : borel C q) -
      PowerSeries.coeff m (Ψ i) • 1 : Module.End ℂ V) u) =
      (Algebra.lsmul ℂ ℂ W (⟨_, h⟩ : borel C q) -
        PowerSeries.coeff m (Ψ i) • 1 : Module.End ℂ W) (e u) := fun u => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Algebra.lsmul_coe,
      map_sub, map_smul]
    rw [← algebraMap_smul (borel C q) _ u, map_smul, algebraMap_smul]
  have hp : ∀ n (u : V), e (((Algebra.lsmul ℂ ℂ V (⟨_, h⟩ : borel C q) -
      PowerSeries.coeff m (Ψ i) • 1) ^ n : Module.End ℂ V) u) =
      ((Algebra.lsmul ℂ ℂ W (⟨_, h⟩ : borel C q) -
        PowerSeries.coeff m (Ψ i) • 1) ^ n : Module.End ℂ W) (e u) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro u
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, key, ih]
  rw [← hp, e.map_eq_zero_iff]

/-- The powers of a diagonal operator minus a scalar. -/
theorem diag_pow {ι : Type*} (e : (ι → ℂ) ≃ₗ[ℂ] V) (A : Module.End ℂ V) (c : ι → ℂ) (t : ℂ)
    (hA : ∀ f, A (e f) = e (fun j => c j * f j)) (p : ℕ) (f : ι → ℂ) :
    ((A - t • 1) ^ p) (e f) = e fun j => (c j - t) ^ p * f j := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hA, ← map_smul,
      ← map_sub]
    congr 1
    funext j
    simp [pow_succ]; ring

/-- Property. Where all `φ^+_{i,m}` are diagonal in coordinates, a vector is in `V_Ψ` exactly
when `Ψ` is the series of each of its nonzero coordinates. -/
theorem mem_lWeightSpace_of_diagonal {ι : Type*} (e : (ι → ℂ) ≃ₗ[ℂ] V) (c : I → ℕ → ι → ℂ)
    (hphi : ∀ i (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q)
    (hc : ∀ i (m : ℕ), ∀ h : toLoop C q (phi C q 1 i m) ∈ borel C q, ∀ f,
      (⟨_, h⟩ : borel C q) • e f = e (fun j => c i m j * f j))
    (Ψ : I → PowerSeries ℂ) (f : ι → ℂ) :
    e f ∈ Borel.lWeightSpace C q V Ψ ↔
      ∀ j, f j ≠ 0 → ∀ i m, c i m j = PowerSeries.coeff m (Ψ i) := by
  rw [mem_lWeightSpace_iff hphi]
  constructor
  · rintro ⟨p, hp⟩ j hj i m
    have := hp i m (hphi i m)
    rw [diag_pow e _ (c i m) _ (hc i m _), e.map_eq_zero_iff] at this
    have := congrFun this j
    simp [hj] at this
    exact sub_eq_zero.1 this.1
  · intro H
    refine ⟨1, fun i m h => ?_⟩
    rw [diag_pow e _ (c i m) _ (hc i m h), e.map_eq_zero_iff]
    funext j
    by_cases hj : f j = 0
    · simp [hj]
    · simp [H j hj i m]

/-- Property. In the source's domain all `φ^+_{i,m}` lie in the Borel algebra, so `V_Ψ` is the
generalised eigenspace of all of them with no further hypothesis. -/
theorem mem_lWeightSpace_of_finiteType (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (Ψ : I → PowerSeries ℂ) (v : V) :
    (∀ i (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q) ∧
      (v ∈ Borel.lWeightSpace C q V Ψ ↔
        ∃ p : ℕ, ∀ i (m : ℕ), ∀ h : toLoop C q (phi C q 1 i m) ∈ borel C q,
          ((Algebra.lsmul ℂ ℂ V (⟨_, h⟩ : borel C q) - PowerSeries.coeff m (Ψ i) • 1) ^ p :
            Module.End ℂ V) v = 0) :=
  ⟨fun i m => Borel.phi_mem_borel hC hind hq i m,
    mem_lWeightSpace_iff (fun i m => Borel.phi_mem_borel hC hind hq i m) Ψ v⟩

/-- Property. Where some `φ^+_{i,m}` is not in the Borel algebra every `V_Ψ` is `0`. -/
theorem lWeightSpace_eq_bot (i : I) (m : ℕ) (h : toLoop C q (phi C q 1 i m) ∉ borel C q)
    (Ψ : I → PowerSeries ℂ) : Borel.lWeightSpace C q V Ψ = ⊥ :=
  eq_bot_iff.2 <| iSup_le fun _ => iInf_le_of_le i <| iInf_le_of_le m <|
    iSup_le fun h' => absurd h' h

/-- Property. In category `O` the power may depend on the operator. -/
theorem lWeightSpace_eq_iInf_maxGenEigenspace (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (hV : QuantumAffine.Borel.IsCategoryO C q V)
    (Ψ : I → PowerSeries ℂ) :
    Borel.lWeightSpace C q V Ψ = ⨅ (i : I) (m : ℕ), Module.End.maxGenEigenspace
      (Algebra.lsmul ℂ ℂ V (⟨_, Borel.phi_mem_borel hC hind hq i m⟩ : borel C q))
      (PowerSeries.coeff m (Ψ i)) := by
  have hφ : ∀ i (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q :=
    fun i m => Borel.phi_mem_borel hC hind hq i m
  rw [QChar.lWeightSpace_eq_phiSpace hφ hV, QChar.phiSpace, iInf_prod]
  refine iInf_congr fun i => iInf_congr fun m => ?_
  rw [QChar.phiPlus_eq hφ (i, m)]
  rfl

/-- Property. In category `O` the q-character lies in `ℰ_ℓ`, so it is zero off the rational
ℓ-weights, and the character at `ω` is the sum of the q-character over the ℓ-weights of weight
`ω`. -/
theorem qCharacter_categoryO (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (hV : QuantumAffine.Borel.IsCategoryO C q V) :
    Borel.qCharacter C q V ∈ Borel.lCharacterGroup C q ∧
      (∀ Ψ, ¬ QuantumAffine.Borel.IsRationalLWeight Ψ → Borel.qCharacter C q V Ψ = 0) ∧
      ∀ ω : I → ℂˣ, Borel.character C q V ω =
        ∑ᶠ Ψ ∈ {Ψ : I → PowerSeries ℂ | ∀ i, PowerSeries.constantCoeff (Ψ i) = (ω i : ℂ)},
          Borel.qCharacter C q V Ψ := by
  have hφ : ∀ i (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q :=
    fun i m => Borel.phi_mem_borel hC hind hq i m
  have hmem := QChar.qCharacter_mem_lCharacterGroup hφ hV fun Ψ h =>
    QChar.isRationalLWeight_of_lWeightSpace_ne_bot hC hind hq hV h
  refine ⟨hmem, fun Ψ h => by_contra fun h' => h (hmem.1 Ψ h'), fun ω => ?_⟩
  have hfin := QChar.finite_setOf_lWeightSpace_ne_bot hφ hV ω
  rw [finsum_mem_eq_sum_of_subset
      (s := {Ψ : I → PowerSeries ℂ | ∀ i, PowerSeries.constantCoeff (Ψ i) = (ω i : ℂ)}) _
      (t := hfin.toFinset) (fun Ψ hΨ => ?_) (fun Ψ hΨ => ((Set.Finite.mem_toFinset _).1 hΨ).2),
    Borel.character, QChar.finrank_weightSpace_eq_sum hφ hV ω
      (P := hfin.toFinset) (fun Ψ hΨ => ((Set.Finite.mem_toFinset _).1 hΨ).2)
      fun Ψ h h' => (Set.Finite.mem_toFinset _).2 ⟨h', h⟩, Nat.cast_sum]
  · rfl
  · exact (Set.Finite.mem_toFinset _).2 ⟨fun h0 => hΨ.2 <| by
      rw [Borel.qCharacter, h0, finrank_bot, Nat.cast_zero], hΨ.1⟩

/-- Property. In category `O` the character vanishes outside finitely many cones, as an element of
`ℰ` does, and the q-character is additive on exact sequences. -/
theorem character_support_and_qCharacter_exact (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (hV : QuantumAffine.Borel.IsCategoryO C q V) {N P : Type*}
    [AddCommGroup N] [Module ℂ N] [Module (borel C q) N] [IsScalarTower ℂ (borel C q) N]
    [AddCommGroup P] [Module ℂ P] [Module (borel C q) P] [IsScalarTower ℂ (borel C q) P]
    (f : N →ₗ[borel C q] V) (g : V →ₗ[borel C q] P) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    (∃ S : Finset (I → ℂˣ), ∀ ω, Borel.character C q V ω ≠ 0 →
        ∃ top ∈ S, ω ∈ Borel.weightsBelow C q top) ∧
      Borel.qCharacter C q V = Borel.qCharacter C q N + Borel.qCharacter C q P := by
  obtain ⟨S, hS⟩ := hV.2.2
  exact ⟨⟨S, fun ω hω => hS ω fun h => hω (by rw [Borel.character, h, finrank_bot, Nat.cast_zero])⟩,
    QChar.qCharacter_add_of_exact (fun i m => Borel.phi_mem_borel hC hind hq i m) hV f g hf hg hex⟩

omit [IsScalarTower ℂ (borel C q) V] in
/-- Property. `ℰ_ℓ` is closed under its product, each coefficient of which has finitely many
terms; on `ℰ_ℓ` the product is associative, commutative and distributive, with unit `[1]`. -/
theorem lCharacterGroup_laws (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {c d e : (I → PowerSeries ℂ) → ℤ} (hc : c ∈ Borel.lCharacterGroup C q)
    (hd : d ∈ Borel.lCharacterGroup C q) (he : e ∈ Borel.lCharacterGroup C q) :
    (∀ Φ, {p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ) |
        p.1 * p.2 = Φ ∧ c p.1 ≠ 0 ∧ d p.2 ≠ 0}.Finite) ∧
      Borel.lCharacterMul c d ∈ Borel.lCharacterGroup C q ∧
      Borel.lCharacterMul (Borel.lCharacterMul c d) e =
        Borel.lCharacterMul c (Borel.lCharacterMul d e) ∧
      Borel.lCharacterMul c d = Borel.lCharacterMul d c ∧
      Borel.lCharacterMul c (d + e) = Borel.lCharacterMul c d + Borel.lCharacterMul c e ∧
      Borel.lClass 1 ∈ Borel.lCharacterGroup C q ∧ Borel.lCharacterMul (Borel.lClass 1) c = c := by
  classical
  have hfin : ∀ {x : (I → PowerSeries ℂ) → ℤ}, x ∈ Borel.lCharacterGroup C q → ∀ Φ,
      {p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ) |
        p.1 * p.2 = Φ ∧ c p.1 ≠ 0 ∧ x p.2 ≠ 0}.Finite := fun {x} hx Φ => by
    refine ((Baxter.finite_pairs hC hq hc hx Φ).image fun Ψ => (Ψ, Ψ⁻¹ * Φ)).subset ?_
    rintro ⟨Ψ, Θ⟩ ⟨rfl, hΨ, hΘ⟩
    have h : Ψ⁻¹ * (Ψ * Θ) = Θ := by
      rw [← mul_assoc, Baxter.inv_mul_self_of_constantCoeff_ne_zero fun i => (hc.1 Ψ hΨ i).1,
        one_mul]
    exact ⟨Ψ, ⟨hΨ, by rwa [h]⟩, Prod.ext rfl h⟩
  refine ⟨hfin hd, Baxter.lCharacterMul_mem hC hq hc hd, Baxter.lCharacterMul_assoc hC hq hc hd he,
    Baxter.lCharacterMul_comm c d, funext fun Φ => ?_, ?_, Baxter.lClass_one_mul c⟩
  · simp only [Borel.lCharacterMul, Pi.add_apply]
    rw [← finsum_add_distrib ((hfin hd Φ).subset ?_) ((hfin he Φ).subset ?_)]
    · exact finsum_congr fun p => by split_ifs <;> simp [mul_add]
    all_goals
      intro p hp
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hp
      obtain ⟨h, hp⟩ := hp
      exact ⟨h, left_ne_zero_of_mul hp, right_ne_zero_of_mul hp⟩
  · exact Baxter.lClass_mem fun i => ⟨by simp, 1, 1, by simp, by simp⟩

/-- Property. The q-character of a restriction is the q-character over the quantum affine algebra
with each monomial replaced by its ℓ-weight. -/
theorem qCharacter_restrict (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (W : TypeOneModule C q) :
    Borel.qCharacter C q (QuantumAffine.Borel.restrict C q W) =
      ∑ m ∈ (QuantumAffine.qCharacter C q W).coeff.support,
        (QuantumAffine.qCharacter C q W).coeff m •
          Borel.lClass (Baxter.monomialLWeight C q m) :=
  Baxter.qCharacter_restrict W (fun i m => Borel.phi_mem_borel hC hind hq i m) hC hq

omit [Fintype I] [DecidableEq I] in
/-- Value. The class `[Ψ]` is the basis vector of `Ψ`, and different classes differ. -/
theorem lClass_value (Ψ Φ : I → PowerSeries ℂ) :
    (Borel.lClass Ψ Ψ = 1) ∧ (Φ ≠ Ψ → Borel.lClass Ψ Φ = 0) ∧
      (Borel.lClass Ψ = Borel.lClass Φ → Ψ = Φ) ∧
      Borel.lClass Ψ = ⇑(MonoidAlgebra.single Ψ (1 : ℤ)).coeff := by
  classical
  refine ⟨by simp [Borel.lClass], fun h => by simp [Borel.lClass, h], fun h => ?_,
    funext fun X => ?_⟩
  · have := congrFun h Ψ
    simpa [Borel.lClass] using this
  · simp [Borel.lClass, Finsupp.single_apply, eq_comm]

omit [DecidableEq I] in
/-- Property. On finite sums the product of `ℰ_ℓ` is that of the group algebra, so it is
associative, distributive and has the unit `[1]` there. -/
theorem lCharacterMul_monoidAlgebra (x y : MonoidAlgebra ℤ (I → PowerSeries ℂ)) :
    Borel.lCharacterMul ⇑x.coeff ⇑y.coeff = ⇑(x * y).coeff := by
  classical
  funext Φ
  rw [Borel.lCharacterMul, MonoidAlgebra.coeff_mul,
    finsum_eq_sum_of_support_subset _ (s := x.coeff.support ×ˢ y.coeff.support) ?_,
    Finset.sum_product]
  · simp only [Finsupp.sum]
  · intro p hp
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hp
    obtain ⟨-, hp⟩ := hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finsupp.mem_support_iff]
    exact ⟨left_ne_zero_of_mul hp, right_ne_zero_of_mul hp⟩

omit [DecidableEq I] in
/-- Value. `[Ψ][Ψ'] = [ΨΨ']`. -/
theorem lCharacterMul_lClass (Ψ Ψ' : I → PowerSeries ℂ) :
    Borel.lCharacterMul (Borel.lClass Ψ) (Borel.lClass Ψ') = Borel.lClass (Ψ * Ψ') := by
  rw [(lClass_value Ψ Ψ).2.2.2, (lClass_value Ψ' Ψ').2.2.2, (lClass_value (Ψ * Ψ') Ψ).2.2.2,
    lCharacterMul_monoidAlgebra]
  simp

omit [DecidableEq I] in
/-- Property. The product commutes, for infinite sums too, and `[1]` is its unit. -/
theorem lCharacterMul_comm_one (c d : (I → PowerSeries ℂ) → ℤ) :
    Borel.lCharacterMul c d = Borel.lCharacterMul d c ∧
      Borel.lCharacterMul (Borel.lClass 1) c = c := by
  classical
  refine ⟨funext fun Φ => ?_, funext fun Φ => ?_⟩
  · simp only [Borel.lCharacterMul]
    rw [← finsum_comp_equiv (Equiv.prodComm _ _)]
    refine finsum_congr fun p => ?_
    simp [mul_comm]
  · simp only [Borel.lCharacterMul]
    rw [finsum_eq_single _ ((1 : I → PowerSeries ℂ), Φ) fun p hp => ?_]
    · simp [Borel.lClass]
    · rcases p with ⟨p, r⟩
      rcases eq_or_ne p 1 with rfl | h
      · rw [if_neg]
        simpa using hp
      · simp [Borel.lClass, h]

omit [Fintype I] [DecidableEq I] in
/-- Value. `∑ c_ω [ω]` is `c_ω` at the constant ℓ-weight of `ω` and `0` at every other
ℓ-weight; it sends `δ_ω` to the class of that ℓ-weight. -/
theorem ofCharacter_value (c : (I → ℂˣ) → ℤ) :
    (∀ ω, Borel.ofCharacter c (QuantumAffine.Borel.constantLWeight ω) = c ω) ∧
      (∀ Φ, (∀ ω, Φ ≠ QuantumAffine.Borel.constantLWeight ω) → Borel.ofCharacter c Φ = 0) ∧
      ∀ ω : I → ℂˣ, ∀ [DecidableEq (I → ℂˣ)], Borel.ofCharacter (Pi.single ω 1) =
        Borel.lClass (QuantumAffine.Borel.constantLWeight ω) := by
  classical
  have hinj : Function.Injective (QuantumAffine.Borel.constantLWeight (I := I)) :=
    fun ω ω' h => funext fun i => Units.ext (PowerSeries.C_injective (congrFun h i))
  have h1 : ∀ (d : (I → ℂˣ) → ℤ) ω,
      Borel.ofCharacter d (QuantumAffine.Borel.constantLWeight ω) = d ω := fun d ω => by
    rw [Borel.ofCharacter, finsum_eq_single _ ω fun ω' h => if_neg fun e => h (hinj e).symm,
      if_pos rfl]
  have h2 : ∀ (d : (I → ℂˣ) → ℤ) Φ, (∀ ω, Φ ≠ QuantumAffine.Borel.constantLWeight ω) →
      Borel.ofCharacter d Φ = 0 := fun d Φ h => by simp [Borel.ofCharacter, h]
  refine ⟨h1 c, h2 c, fun ω _ => funext fun Φ => ?_⟩
  by_cases h : ∃ ω', Φ = QuantumAffine.Borel.constantLWeight ω'
  · obtain ⟨ω', rfl⟩ := h
    rw [h1, Borel.lClass, Pi.single_apply]
    simp [hinj.eq_iff]
  · push Not at h
    rw [h2 _ _ h, Borel.lClass, if_neg (h ω)]

omit [DecidableEq I] in
/-- Property. `[Ψ]` lies in `ℰ_ℓ` exactly when `Ψ` is rational. -/
theorem lClass_mem_iff (Ψ : I → PowerSeries ℂ) :
    Borel.lClass Ψ ∈ Borel.lCharacterGroup C q ↔ QuantumAffine.Borel.IsRationalLWeight Ψ := by
  refine ⟨fun h => h.1 Ψ (by simp [Borel.lClass]), fun hΨ => ?_⟩
  have key : ∀ Φ, Borel.lClass Ψ Φ ≠ 0 → Φ = Ψ := fun Φ h => by
    by_contra h'
    exact h (by simp [Borel.lClass, h'])
  refine ⟨fun Φ h => key Φ h ▸ hΨ, ⟨{fun i => Units.mk0 _ (hΨ i).1}, fun Φ h =>
    ⟨_, Finset.mem_singleton_self _, fun i => Units.mk0 _ (hΨ i).1, ⟨0, ?_⟩, fun i => ?_⟩⟩,
    fun ω => ?_⟩
  · simp
  · rw [key Φ h]; rfl
  · exact (Set.finite_singleton Ψ).subset fun Φ h => key Φ h.1

/-- Property. `ϖ`, the sum over the ℓ-weights of each weight, carries the product of `ℰ_ℓ` to
that of formal sums of weights. -/
theorem weightSums_lCharacterMul (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {c d : (I → PowerSeries ℂ) → ℤ} (hc : c ∈ Borel.lCharacterGroup C q)
    (hd : d ∈ Borel.lCharacterGroup C q) (ω : I → ℂˣ) :
    ∑ᶠ Φ ∈ {Φ : I → PowerSeries ℂ | ∀ i, PowerSeries.constantCoeff (Φ i) = (ω i : ℂ)},
        Borel.lCharacterMul c d Φ =
      ∑ᶠ μ : I → ℂˣ,
        (∑ᶠ Ψ ∈ {Ψ : I → PowerSeries ℂ | ∀ i, PowerSeries.constantCoeff (Ψ i) = (μ i : ℂ)}, c Ψ) *
          ∑ᶠ Λ ∈ {Λ : I → PowerSeries ℂ | ∀ i,
            PowerSeries.constantCoeff (Λ i) = ((μ⁻¹ * ω) i : ℂ)}, d Λ :=
  Baxter.finsum_weight_lCharacterMul hC hq hc hd ω

omit [DecidableEq I] in
/-- Property. `∑ c_ω [ω]` lies in `ℰ_ℓ` for `c` zero outside finitely many cones, and its sum over
the ℓ-weights of the weight `ω` is `c_ω`: the map to formal sums of weights is onto. -/
theorem ofCharacter_section {c : (I → ℂˣ) → ℤ} {S : Finset (I → ℂˣ)}
    (hc : ∀ ω, c ω ≠ 0 → ∃ top ∈ S, ω ∈ Borel.weightsBelow C q top) :
    Borel.ofCharacter c ∈ Borel.lCharacterGroup C q ∧
      ∀ ω, ∑ᶠ Φ ∈ {Φ : I → PowerSeries ℂ | ∀ i, PowerSeries.constantCoeff (Φ i) = (ω i : ℂ)},
          Borel.ofCharacter c Φ = c ω := by
  have key : ∀ Φ, Borel.ofCharacter c Φ ≠ 0 →
      ∃ ω, Φ = QuantumAffine.Borel.constantLWeight ω ∧ c ω ≠ 0 := fun Φ h => by
    by_cases hΦ : ∃ ω, Φ = QuantumAffine.Borel.constantLWeight ω
    · obtain ⟨ω, rfl⟩ := hΦ
      exact ⟨ω, rfl, by rwa [(ofCharacter_value c).1] at h⟩
    · push Not at hΦ
      exact absurd ((ofCharacter_value c).2.1 Φ hΦ) h
  have hfib : ∀ ω : I → ℂˣ, ∀ i,
      PowerSeries.constantCoeff (QuantumAffine.Borel.constantLWeight ω i) = (ω i : ℂ) :=
    fun ω i => PowerSeries.constantCoeff_C _
  have huniq : ∀ {ω : I → ℂˣ} {Φ : I → PowerSeries ℂ},
      (∀ i, PowerSeries.constantCoeff (Φ i) = (ω i : ℂ)) → Borel.ofCharacter c Φ ≠ 0 →
      Φ = QuantumAffine.Borel.constantLWeight ω := fun {ω Φ} hΦ h => by
    obtain ⟨μ, rfl, -⟩ := key Φ h
    rw [funext fun i => Units.ext ((hfib μ i).symm.trans (hΦ i))]
  refine ⟨⟨fun Φ h => ?_, ⟨S, fun Φ h => ?_⟩, fun ω => ?_⟩, fun ω => ?_⟩
  · obtain ⟨μ, rfl, -⟩ := key Φ h
    exact fun i => ⟨by simp [QuantumAffine.Borel.constantLWeight], Polynomial.C (μ i : ℂ), 1,
      by simp, by simp [QuantumAffine.Borel.constantLWeight]⟩
  · obtain ⟨μ, rfl, hμ⟩ := key Φ h
    obtain ⟨top, htop, hμ'⟩ := hc μ hμ
    exact ⟨top, htop, μ, hμ', hfib μ⟩
  · exact (Set.finite_singleton (QuantumAffine.Borel.constantLWeight ω)).subset fun Φ h =>
      huniq h.2 h.1
  · rw [finsum_mem_eq_sum_of_inter_support_eq _
      (t := if c ω = 0 then ∅ else {QuantumAffine.Borel.constantLWeight ω})]
    · split_ifs with h <;> simp [h, (ofCharacter_value c).1]
    · ext Φ
      split_ifs with h
      · simp only [Finset.coe_empty, Set.empty_inter, Set.mem_inter_iff, Set.mem_empty_iff_false,
          iff_false, Function.mem_support, not_and, not_not]
        intro hΦ
        by_contra hne
        exact hne (by rw [huniq hΦ hne, (ofCharacter_value c).1, h])
      · simp only [Finset.coe_singleton, Set.mem_inter_iff, Function.mem_support,
          Set.mem_singleton_iff]
        refine ⟨fun h' => ⟨huniq h'.1 h'.2, h'.2⟩, ?_⟩
        rintro ⟨rfl, h'⟩
        exact ⟨hfib ω, h'⟩

end general

section slTwo

variable {q : ℂˣ}
  (hv : (qPow CartanDatum.slTwo q 0 : ℂ) - ((qPow CartanDatum.slTwo q 0)⁻¹ : ℂˣ) ≠ 0)
  (hv2 : qInt (qPow CartanDatum.slTwo q 0) 2 ≠ 0) (a : ℂˣ)

/-- The series of `φ^+` on the two basis vectors of the evaluation module. -/
noncomputable def evalSeries (q a : ℂˣ) (p : Fin 2) : Fin 1 → PowerSeries ℂ :=
  fun _ => PowerSeries.mk (evalCoeff q a p)

/-- Value. The two series are `q (1 - a q⁻² z) / (1 - a z)` and `q⁻¹ (1 - a q² z) / (1 - a z)`. -/
theorem evalSeries_mul :
    evalSeries q a 0 0 * (1 - PowerSeries.C (a : ℂ) * PowerSeries.X) =
        PowerSeries.C (q : ℂ) * (1 - PowerSeries.C ((a : ℂ) * ((q : ℂ) ^ 2)⁻¹) * PowerSeries.X) ∧
      evalSeries q a 1 0 * (1 - PowerSeries.C (a : ℂ) * PowerSeries.X) =
        PowerSeries.C (q : ℂ)⁻¹ * (1 - PowerSeries.C ((a : ℂ) * (q : ℂ) ^ 2) * PowerSeries.X) := by
  have hq := q.ne_zero
  constructor <;> refine PowerSeries.ext fun m => ?_ <;>
    rcases m with _ | _ | m <;>
    simp [evalSeries, evalCoeff, mul_sub, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mul_C, PowerSeries.coeff_C, pow_succ] <;>
    field_simp <;> ring

include hv in
/-- Value. The two series differ. -/
theorem evalSeries_ne : evalSeries q a 0 ≠ evalSeries q a 1 := by
  intro H
  have := congrArg (PowerSeries.coeff 1) (congrFun H 0)
  simp [evalSeries, evalCoeff] at this
  rw [qPow_slTwo, Units.val_inv_eq_inv_val] at hv
  have : ((q : ℂ) - (q : ℂ)⁻¹) * a * 2 = 0 := by linear_combination this
  simp [hv] at this

/-- Value. The weights of the two series are `q` and `q⁻¹`. -/
theorem evalSeries_constantCoeff (p : Fin 2) :
    PowerSeries.constantCoeff (evalSeries q a p 0) = ((![q, q⁻¹] p : ℂˣ) : ℂ) := by
  fin_cases p <;> simp [evalSeries, evalCoeff]

include hv2 in
/-- Example. The ℓ-weight spaces of the evaluation module: each vector's nonzero coordinates
have the series `Ψ`. -/
theorem eval_mem (Ψ : Fin 1 → PowerSeries ℂ) (w : Fin 2 → ℂ) :
    RepModule.of (evalHom hv a) w ∈
        Borel.lWeightSpace CartanDatum.slTwo q (RepModule (evalHom hv a)) Ψ ↔
      ∀ p, w p ≠ 0 → evalSeries q a p = Ψ := by
  rw [mem_lWeightSpace_of_diagonal (RepModule.of (evalHom hv a)) (fun _ m p => evalCoeff q a p m)
    (phi_mem_borel hv hv2) (fun i m h f => by rw [RepModule.smul_of, evalHom_phi])]
  refine forall_congr' fun p => imp_congr_right fun _ => ⟨fun H => funext fun i => ?_, ?_⟩
  · exact PowerSeries.ext fun m => by simp [evalSeries, H i m]
  · rintro rfl i m
    simp [evalSeries]

include hv2 in
/-- Value. The q-character of the evaluation module is the sum of the two classes. -/
theorem eval_qCharacter :
    Borel.qCharacter CartanDatum.slTwo q (RepModule (evalHom hv a)) =
      Borel.lClass (evalSeries q a 0) + Borel.lClass (evalSeries q a 1) := by
  have hne := evalSeries_ne hv a
  have key : ∀ p Ψ, evalSeries q a p = Ψ →
      Borel.lWeightSpace CartanDatum.slTwo q (RepModule (evalHom hv a)) Ψ =
        Submodule.span ℂ {RepModule.of (evalHom hv a) (Pi.single p 1)} := by
    rintro p _ rfl
    refine le_antisymm (fun u hu => ?_) ((Submodule.span_singleton_le_iff_mem ..).2 ?_)
    · obtain ⟨w, rfl⟩ := (RepModule.of (evalHom hv a)).surjective u
      refine Submodule.mem_span_singleton.2 ⟨w p, ?_⟩
      rw [← map_smul]
      congr 1
      funext s
      rcases eq_or_ne s p with rfl | hs
      · simp
      · have h0 : w s = 0 := by
          by_contra h
          have := (eval_mem hv hv2 a _ w).1 hu s h
          fin_cases s <;> fin_cases p
          · exact hs rfl
          · exact hne this
          · exact hne this.symm
          · exact hs rfl
        simp [hs, h0]
    · refine (eval_mem hv hv2 a _ _).2 fun s hs => ?_
      obtain rfl : s = p := by by_contra h; simp [h] at hs
      rfl
  funext Ψ
  by_cases h : ∃ p, evalSeries q a p = Ψ
  · obtain ⟨p, rfl⟩ := h
    rw [Borel.qCharacter, key p _ rfl, finrank_span_singleton]
    · fin_cases p <;> simp [Borel.lClass, hne, hne.symm]
    · rw [ne_eq, LinearEquiv.map_eq_zero_iff]
      exact fun h => by simpa using congrFun h p
  · push Not at h
    have : Borel.lWeightSpace CartanDatum.slTwo q (RepModule (evalHom hv a)) Ψ = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
      obtain ⟨w, rfl⟩ := (RepModule.of (evalHom hv a)).surjective u
      rw [LinearEquiv.map_eq_zero_iff]
      funext s
      by_contra hs
      exact h s ((eval_mem hv hv2 a _ w).1 hu s hs)
    rw [Borel.qCharacter, this, finrank_bot]
    simp [Borel.lClass, fun p => Ne.symm (h p)]

include hv2 in
/-- Example. The q-character of the evaluation module lies in `ℰ_ℓ`. -/
theorem eval_qCharacter_mem :
    Borel.qCharacter CartanDatum.slTwo q (RepModule (evalHom hv a)) ∈
      Borel.lCharacterGroup CartanDatum.slTwo q := by
  have h : ∀ p, QuantumAffine.Borel.IsRationalLWeight (evalSeries q a p) := fun p i => by
    rw [Fin.eq_zero i]
    refine ⟨by rw [evalSeries_constantCoeff]; exact Units.ne_zero _, ?_⟩
    fin_cases p
    · exact ⟨Polynomial.C (q : ℂ) *
          (1 - Polynomial.C ((a : ℂ) * ((q : ℂ) ^ 2)⁻¹) * Polynomial.X),
        1 - Polynomial.C (a : ℂ) * Polynomial.X, by simp,
        by simpa using (evalSeries_mul a).1⟩
    · exact ⟨Polynomial.C (q : ℂ)⁻¹ *
          (1 - Polynomial.C ((a : ℂ) * (q : ℂ) ^ 2) * Polynomial.X),
        1 - Polynomial.C (a : ℂ) * Polynomial.X, by simp,
        by simpa using (evalSeries_mul a).2⟩
  rw [eval_qCharacter hv hv2]
  exact add_mem ((lClass_mem_iff _).2 (h 0)) ((lClass_mem_iff _).2 (h 1))

omit hv hv2 in
/-- Value. On the restriction of the two-dimensional module of `U_q(ŝl₂)` the q-character is the
sum of the classes of the two series, while the q-character over `U_q(ŝl₂)` is the sum of
`Y_{a/q}` and `Y_{aq}⁻¹`, whose series these are. -/
theorem restrict_qCharacter (hq : ¬ IsOfFinOrder q) :
    Borel.qCharacter CartanDatum.slTwo q (QuantumAffine.Borel.restrict CartanDatum.slTwo q
        (Baxter.evalModule CartanDatum.slTwo hq a)) =
        Borel.lClass (evalSeries q a 0) + Borel.lClass (evalSeries q a 1) ∧
      QuantumAffine.qCharacter CartanDatum.slTwo q (Baxter.evalModule CartanDatum.slTwo hq a) =
        AddMonoidAlgebra.single (Finsupp.single (0, a * q⁻¹) 1) 1 +
          AddMonoidAlgebra.single (Finsupp.single (0, a * q) (-1)) 1 ∧
      Baxter.monomialLWeight CartanDatum.slTwo q (Finsupp.single (0, a * q⁻¹) 1) =
        evalSeries q a 0 ∧
      Baxter.monomialLWeight CartanDatum.slTwo q (Finsupp.single (0, a * q) (-1)) =
        evalSeries q a 1 := by
  classical
  set m₀ : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a * q⁻¹) 1
  set m₁ : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a * q) (-1)
  have h0 : Baxter.monomialLWeight CartanDatum.slTwo q m₀ = evalSeries q a 0 := by
    funext i
    refine PowerSeries.ext fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn <;>
      simp [Fin.eq_zero i, m₀, Baxter.monomialLWeight, evalSeries, evalCoeff, qPow_slTwo,
        _root_.QuantumAffine.monomialSeries_single, _root_.QuantumAffine.coeff_variableSeries, *]
    ring
  have h1 : Baxter.monomialLWeight CartanDatum.slTwo q m₁ = evalSeries q a 1 := by
    funext i
    refine PowerSeries.ext fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn <;>
      simp [Fin.eq_zero i, m₁, Baxter.monomialLWeight, evalSeries, evalCoeff, qPow_slTwo,
        -Finsupp.single_neg, _root_.QuantumAffine.monomialSeries_single,
        ← Baxter.variableSeries_inv, _root_.QuantumAffine.coeff_variableSeries, *]
    ring
  have hV := Baxter.qCharacter_evalModule (C := CartanDatum.slTwo) hq a
  rw [qPow_slTwo] at hV
  refine ⟨?_, hV, h0, h1⟩
  rw [Baxter.qCharacter_restrict _ (fun i m => QuantumAffine.phi_mem_borel
    (Baxter.sub_inv_ne_zero hq) (Baxter.qInt_two_slTwo_ne_zero hq) i m)
    (CartanDatum.isFiniteType_typeA 1) hq, hV,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
  change Finsupp.sum _ (fun m (c : ℤ) =>
    c • Borel.lClass (Baxter.monomialLWeight CartanDatum.slTwo q m)) = _
  rw [Finsupp.sum_add_index' (h := fun m (c : ℤ) =>
      c • Borel.lClass (Baxter.monomialLWeight CartanDatum.slTwo q m))
      (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _),
    Finsupp.sum_single_index, Finsupp.sum_single_index, one_smul, one_smul, h0, h1]
  exacts [zero_smul ℤ _, zero_smul ℤ _]

/-- The operator `φ^+_{i,m} - t` on the self-extension. -/
theorem jet_pow (i : Fin 1) (m : ℕ) (t : ℂ)
    (h : toLoop CartanDatum.slTwo q (phi CartanDatum.slTwo q 1 i m) ∈ borel CartanDatum.slTwo q)
    (n : ℕ) (w : Fin 2 ⊕ Fin 2 → ℂ) :
    ((Algebra.lsmul ℂ ℂ (RepModule (jetHom hv a)) (⟨_, h⟩ : borel CartanDatum.slTwo q) -
        t • 1) ^ n : Module.End ℂ (RepModule (jetHom hv a))) (RepModule.of (jetHom hv a) w) =
      RepModule.of (jetHom hv a) (Sum.elim
        (fun p => (evalCoeff q a p m - t) ^ n * w (.inl p) +
          n * (evalCoeff q a p m - t) ^ (n - 1) * jetCoeff q a p m * w (.inr p))
        (fun p => (evalCoeff q a p m - t) ^ n * w (.inr p))) := by
  induction n with
  | zero =>
    rw [pow_zero, Module.End.one_apply]
    refine congrArg (RepModule.of (jetHom hv a)) (funext fun s => ?_)
    rcases s with s | s <;> simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Algebra.lsmul_coe,
      RepModule.smul_of, jetHom_phi, ← map_smul, ← map_sub]
    congr 1
    funext s
    rcases s with s | s
    · rcases n with _ | n <;> simp [pow_succ] <;> ring
    · simp [pow_succ]; ring

include hv2 in
/-- Example. The ℓ-weight spaces of the self-extension: both coordinates over a basis vector of
the evaluation module go with its series. -/
theorem jet_mem (Ψ : Fin 1 → PowerSeries ℂ) (w : Fin 2 ⊕ Fin 2 → ℂ) :
    RepModule.of (jetHom hv a) w ∈
        Borel.lWeightSpace CartanDatum.slTwo q (RepModule (jetHom hv a)) Ψ ↔
      ∀ p, w (.inl p) ≠ 0 ∨ w (.inr p) ≠ 0 → evalSeries q a p = Ψ := by
  rw [mem_lWeightSpace_iff (phi_mem_borel hv hv2)]
  constructor
  · rintro ⟨n, hn⟩ p hp
    refine funext fun i => PowerSeries.ext fun m => ?_
    have := hn i m (phi_mem_borel hv hv2 i m)
    rw [jet_pow hv a, LinearEquiv.map_eq_zero_iff] at this
    have hl := congrFun this (.inl p)
    have hr := congrFun this (.inr p)
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at hl hr
    simp only [evalSeries, PowerSeries.coeff_mk]
    refine sub_eq_zero.1 ?_
    by_contra hne
    rcases mul_eq_zero.1 hr with h | h
    · exact hne (eq_zero_of_pow_eq_zero h)
    · rw [h, mul_zero, add_zero, mul_eq_zero] at hl
      rcases hl with h' | h'
      · exact hne (eq_zero_of_pow_eq_zero h')
      · exact hp.elim (· h') (· h)
  · intro H
    refine ⟨2, fun i m h => ?_⟩
    rw [jet_pow hv a, LinearEquiv.map_eq_zero_iff]
    funext s
    by_cases hs : ∀ p, w (.inl p) = 0 ∧ w (.inr p) = 0
    · rcases s with s | s <;> simp [(hs s).1, (hs s).2]
    rcases s with s | s <;> by_cases hp : w (.inl s) ≠ 0 ∨ w (.inr s) ≠ 0
    · simp [← H s hp, evalSeries]
    · push Not at hp; simp [hp.1, hp.2]
    · simp [← H s hp, evalSeries]
    · push Not at hp; simp [hp.2]

/-- The two coordinates over the `p`-th basis vector of the evaluation module. -/
noncomputable def planeMap (p : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 ⊕ Fin 2 → ℂ) where
  toFun c := Sum.elim (Pi.single p (c 0)) (Pi.single p (c 1))
  map_add' c d := by
    funext s
    rcases s with s | s <;> by_cases h : s = p <;> simp [h]
  map_smul' r c := by
    funext s
    rcases s with s | s <;> by_cases h : s = p <;> simp [h]

/-- The coordinates determine the pair. -/
theorem planeMap_injective (p : Fin 2) : Function.Injective (planeMap p) := fun c d h => by
  funext s
  fin_cases s
  · simpa [planeMap] using congrFun h (.inl p)
  · simpa [planeMap] using congrFun h (.inr p)

/-- The vectors of such a plane. -/
theorem planeMap_eq (p : Fin 2) (w : Fin 2 ⊕ Fin 2 → ℂ)
    (hz : ∀ r, r ≠ p → w (.inl r) = 0 ∧ w (.inr r) = 0) :
    planeMap p ![w (.inl p), w (.inr p)] = w := by
  funext s
  rcases s with s | s <;> by_cases h : s = p
  · subst h; simp [planeMap]
  · simp [planeMap, h, (hz s h).1]
  · subst h; simp [planeMap]
  · simp [planeMap, h, (hz s h).2]

/-- Outside its index the plane has no coordinates. -/
theorem planeMap_apply_ne {p r : Fin 2} (h : r ≠ p) (c : Fin 2 → ℂ) :
    planeMap p c (.inl r) = 0 ∧ planeMap p c (.inr r) = 0 := by
  simp [planeMap, h]

include hv2 in
/-- Value. Each of the two series has a plane in the self-extension: the multiplicity is that of
generalised eigenvectors. -/
theorem jet_qCharacter (p : Fin 2) :
    Borel.qCharacter CartanDatum.slTwo q (RepModule (jetHom hv a)) (evalSeries q a p) = 2 := by
  classical
  have hne := evalSeries_ne hv a
  let f : (Fin 2 → ℂ) →ₗ[ℂ] RepModule (jetHom hv a) :=
    (RepModule.of (jetHom hv a)).toLinearMap ∘ₗ planeMap p
  have hinj : Function.Injective f :=
    (RepModule.of (jetHom hv a)).injective.comp (planeMap_injective p)
  have : Borel.lWeightSpace CartanDatum.slTwo q (RepModule (jetHom hv a)) (evalSeries q a p) =
      LinearMap.range f := by
    refine le_antisymm (fun u hu => ?_) ?_
    · obtain ⟨w, rfl⟩ := (RepModule.of (jetHom hv a)).surjective u
      refine ⟨![w (.inl p), w (.inr p)], congrArg (RepModule.of (jetHom hv a))
        (planeMap_eq p w fun r hr => ?_)⟩
      by_contra h
      have := (jet_mem hv hv2 a _ w).1 hu r (by tauto)
      fin_cases r <;> fin_cases p
      · exact hr rfl
      · exact hne this
      · exact hne this.symm
      · exact hr rfl
    · rintro _ ⟨c, rfl⟩
      refine (jet_mem hv hv2 a _ (planeMap p c)).2 fun r hr => ?_
      obtain rfl : r = p := by
        by_contra h
        exact hr.elim (· (planeMap_apply_ne h c).1) (· (planeMap_apply_ne h c).2)
      rfl
  rw [Borel.qCharacter, this, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  rfl

include hv in
/-- Non-example. A vector of such a plane need not be an eigenvector of `φ^+_1`. -/
theorem jet_not_eigen
    (h : toLoop CartanDatum.slTwo q (phi CartanDatum.slTwo q 1 0 (1 : ℕ)) ∈
      borel CartanDatum.slTwo q) :
    (⟨_, h⟩ : borel CartanDatum.slTwo q) • RepModule.of (jetHom hv a) (Pi.single (.inr 0) 1) ≠
      PowerSeries.coeff 1 (evalSeries q a 0 0) •
        RepModule.of (jetHom hv a) (Pi.single (.inr 0) 1) := by
  intro H
  rw [RepModule.smul_of, ← map_smul, (RepModule.of (jetHom hv a)).injective.eq_iff] at H
  have e := congrFun H (.inl 0)
  rw [jetHom_phi] at e
  simp [jetCoeff, evalSeries] at e
  rw [qPow_slTwo] at hv
  simp_all

/-- The series of the top vector of the evaluation Verma module:
`μ (1 - a μ⁻² z) / (1 - a z)`. -/
noncomputable def vermaSeries (μ a : ℂˣ) : Fin 1 → PowerSeries ℂ :=
  fun _ => PowerSeries.mk fun m => if m = 0 then (μ : ℂ) else
    ((μ : ℂ) - (μ : ℂ)⁻¹) * (a : ℂ) ^ m

include hv2 in
/-- Example. The top vector of an evaluation Verma module, of infinite dimension. -/
theorem verma_top (μ : ℂˣ) :
    RepModule.toCat (vermaBorel hv μ a) (Pi.single 0 1) ∈
      Borel.lWeightSpace CartanDatum.slTwo q (RepModule.cat (vermaBorel hv μ a))
        (vermaSeries μ a) := by
  refine (mem_lWeightSpace_of_diagonal (RepModule.toCat (vermaBorel hv μ a)) _
    (phi_mem_borel hv hv2) (fun i m h f => vermaBorel_phi hv a μ i m h f) _ _).2 fun j hj i m => ?_
  obtain rfl : j = 0 := by by_contra h; simp [h] at hj
  rcases eq_or_ne m 0 with rfl | hm
  · simp [vermaSeries, vermaWeight]
  · have hd : (q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ) ≠ 0 := by rwa [qPow_slTwo] at hv
    rw [qPow_slTwo]
    simp only [vermaSeries, if_neg hm, PowerSeries.coeff_mk, Nat.cast_zero, zero_sub,
      vermaCoeff_neg_one, zero_mul, sub_zero]
    simp only [vermaCoeff, vermaPoint, qInt, qPow_slTwo]
    norm_num
    have hd' : (q : ℂ) ^ 2 - 1 ≠ 0 := fun e => hd (by
      rw [Units.val_inv_eq_inv_val]
      field_simp
      rw [e, mul_zero])
    field_simp

/-- The one-dimensional module `[μ]`. -/
noncomputable def charHom (μ : ℂˣ) :
    borel CartanDatum.slTwo q →ₐ[ℂ] Module.End ℂ (Fin 1 → ℂ) :=
  (Algebra.ofId ℂ (Module.End ℂ (Fin 1 → ℂ))).comp (borelCharacter hv μ)

/-- Its values. -/
theorem charHom_smul (μ : ℂˣ) (b : borel CartanDatum.slTwo q) (w : Fin 1 → ℂ) :
    b • RepModule.of (charHom hv μ) w =
      RepModule.of (charHom hv μ) (fun j => borelCharacter hv μ b * w j) := by
  rw [RepModule.smul_of]
  congr 1

include hv2 in
/-- Value. `χ_q([μ])` is the class of the constant ℓ-weight `μ`. -/
theorem char_qCharacter (μ : ℂˣ) :
    Borel.qCharacter CartanDatum.slTwo q (RepModule (charHom hv μ)) =
      Borel.lClass (QuantumAffine.Borel.constantLWeight fun _ => μ) := by
  have hmem : ∀ Ψ w, RepModule.of (charHom hv μ) w ∈
      Borel.lWeightSpace CartanDatum.slTwo q (RepModule (charHom hv μ)) Ψ ↔
        (w ≠ 0 → Ψ = QuantumAffine.Borel.constantLWeight fun _ => μ) := fun Ψ w => by
    rw [mem_lWeightSpace_of_diagonal (RepModule.of (charHom hv μ))
      (fun _ m _ => if m = 0 then (μ : ℂ) else 0) (phi_mem_borel hv hv2)
      (fun i m h f => by rw [charHom_smul, borelCharacter_phi])]
    constructor
    · intro H hw
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
      refine funext fun i => PowerSeries.ext fun m => ?_
      rw [← H j hj i m, QuantumAffine.Borel.constantLWeight, PowerSeries.coeff_C]
    · rintro H j hj i m
      rw [H fun e => hj (by simp [e]), QuantumAffine.Borel.constantLWeight, PowerSeries.coeff_C]
  funext Ψ
  by_cases h : Ψ = QuantumAffine.Borel.constantLWeight fun _ => μ
  · have : Borel.lWeightSpace CartanDatum.slTwo q (RepModule (charHom hv μ)) Ψ = ⊤ :=
      Submodule.eq_top_iff'.2 fun u => by
        obtain ⟨w, rfl⟩ := (RepModule.of (charHom hv μ)).surjective u
        exact (hmem Ψ w).2 fun _ => h
    rw [Borel.qCharacter, this, finrank_top,
      ← (RepModule.of (charHom hv μ)).finrank_eq, Module.finrank_fin_fun]
    simp [Borel.lClass, h]
  · have : Borel.lWeightSpace CartanDatum.slTwo q (RepModule (charHom hv μ)) Ψ = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun u hu => by
        obtain ⟨w, rfl⟩ := (RepModule.of (charHom hv μ)).surjective u
        by_contra hw
        exact h ((hmem Ψ w).1 hu fun e => hw (by rw [e, map_zero]))
    rw [Borel.qCharacter, this, finrank_bot]
    simp [Borel.lClass, h]

/-- Value. The character of `[μ]` is `1` at `μ` and `0` at every other weight. -/
theorem char_character (μ : ℂˣ) (ω : Fin 1 → ℂˣ) :
    Borel.character CartanDatum.slTwo q (RepModule (charHom hv μ)) ω =
      if ω = fun _ => μ then 1 else 0 := by
  have hmem : ∀ w : Fin 1 → ℂ, RepModule.of (charHom hv μ) w ∈
      QuantumAffine.Borel.weightSpace CartanDatum.slTwo q (RepModule (charHom hv μ)) ω ↔
        (w ≠ 0 → ω = fun _ => μ) := fun w => by
    simp only [QuantumAffine.Borel.weightSpace, Submodule.mem_iInf,
      Module.End.mem_eigenspace_iff, Algebra.lsmul_coe, charHom_smul, borelCharacter_k,
      ← map_smul, (RepModule.of (charHom hv μ)).injective.eq_iff]
    simp only [funext_iff, Units.val_one, zpow_one, Pi.smul_apply, smul_eq_mul,
      mul_eq_mul_right_iff, Units.val_inj, Fin.forall_fin_one, ne_eq, Pi.zero_apply]
    constructor <;> intro H
    · exact fun h => (H.resolve_right h).symm
    · by_cases h : w 0 = 0
      · exact Or.inr h
      · exact Or.inl (H h).symm
  split_ifs with h
  · rw [Borel.character, show QuantumAffine.Borel.weightSpace CartanDatum.slTwo q
        (RepModule (charHom hv μ)) ω = ⊤ from Submodule.eq_top_iff'.2 fun u => by
          obtain ⟨w, rfl⟩ := (RepModule.of (charHom hv μ)).surjective u
          exact (hmem w).2 fun _ => h,
      finrank_top, ← (RepModule.of (charHom hv μ)).finrank_eq, Module.finrank_fin_fun]
    rfl
  · rw [Borel.character, show QuantumAffine.Borel.weightSpace CartanDatum.slTwo q
        (RepModule (charHom hv μ)) ω = ⊥ from (Submodule.eq_bot_iff _).2 fun u hu => by
          obtain ⟨w, rfl⟩ := (RepModule.of (charHom hv μ)).surjective u
          by_contra hw
          exact h ((hmem w).1 hu fun e => hw (by rw [e, map_zero])),
      finrank_bot]
    rfl

include hv2 in
/-- Value. `χ_q([μ]) = χ([μ])`, read on constant ℓ-weights. -/
theorem char_qCharacter_eq_ofCharacter (μ : ℂˣ) :
    Borel.qCharacter CartanDatum.slTwo q (RepModule (charHom hv μ)) =
      Borel.ofCharacter (Borel.character CartanDatum.slTwo q (RepModule (charHom hv μ))) := by
  classical
  rw [char_qCharacter hv hv2, funext (char_character hv μ),
    ← (ofCharacter_value fun _ => 0).2.2 fun _ => μ]
  congr 1
  funext ω
  rw [Pi.single_apply]

/-- Value. The character of the self-extension is `2` at the weight `q` and at the weight `q⁻¹`
and `0` elsewhere, when `q² ≠ 1`. -/
theorem jet_character (ω : Fin 1 → ℂˣ) :
    Borel.character CartanDatum.slTwo q (RepModule (jetHom hv a)) ω =
      if ω 0 = q ∨ ω 0 = q⁻¹ then 2 else 0 := by
  classical
  have hq : (q : ℂ) ≠ ((q⁻¹ : ℂˣ) : ℂ) := by
    rw [qPow_slTwo] at hv; exact sub_ne_zero.1 hv
  have h0 : toLoop CartanDatum.slTwo q (phi CartanDatum.slTwo q 1 0 (0 : ℕ)) =
      QuantumAffine.Borel.k CartanDatum.slTwo q 1 0 :=
    congrArg (toLoop CartanDatum.slTwo q) (phi_zero 1 0)
  have hmem : ∀ w, RepModule.of (jetHom hv a) w ∈
      QuantumAffine.Borel.weightSpace CartanDatum.slTwo q (RepModule (jetHom hv a)) ω ↔
        ∀ p, (![q, q⁻¹] p : ℂˣ) ≠ ω 0 → w (.inl p) = 0 ∧ w (.inr p) = 0 := fun w => by
    have hk : QuantumAffine.Borel.k CartanDatum.slTwo q 1 0 • RepModule.of (jetHom hv a) w =
        RepModule.of (jetHom hv a) (fun s => s.elim
          (fun p => ((![q, q⁻¹] p : ℂˣ) : ℂ) * w (.inl p))
          fun p => ((![q, q⁻¹] p : ℂˣ) : ℂ) * w (.inr p)) := by
      rw [show QuantumAffine.Borel.k CartanDatum.slTwo q 1 0 =
        (⟨_, h0 ▸ (QuantumAffine.Borel.k CartanDatum.slTwo q 1 0).2⟩ :
          borel CartanDatum.slTwo q) from Subtype.ext h0.symm, RepModule.smul_of, jetHom_phi]
      congr 1
      funext s
      rcases s with s | s <;> fin_cases s <;> simp [evalCoeff, jetCoeff]
    simp only [QuantumAffine.Borel.weightSpace, Submodule.mem_iInf, Fin.forall_fin_one,
      Module.End.mem_eigenspace_iff, Algebra.lsmul_coe, hk, ← map_smul,
      (RepModule.of (jetHom hv a)).injective.eq_iff]
    simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
      mul_eq_mul_right_iff, Units.val_inj, ← forall_and]
    refine forall_congr' fun p => ?_
    tauto
  by_cases h : ∃ p, (![q, q⁻¹] p : ℂˣ) = ω 0
  · obtain ⟨p, hp⟩ := h
    have hother : ∀ r, r ≠ p → (![q, q⁻¹] r : ℂˣ) ≠ ω 0 := fun r hr e => by
      rw [← hp] at e
      have e' := congrArg Units.val e
      fin_cases r <;> fin_cases p
      · exact hr rfl
      · exact hq e'
      · exact hq e'.symm
      · exact hr rfl
    let g : (Fin 2 → ℂ) →ₗ[ℂ] RepModule (jetHom hv a) :=
      (RepModule.of (jetHom hv a)).toLinearMap ∘ₗ planeMap p
    have hg : Function.Injective g :=
      (RepModule.of (jetHom hv a)).injective.comp (planeMap_injective p)
    have : QuantumAffine.Borel.weightSpace CartanDatum.slTwo q (RepModule (jetHom hv a)) ω =
        LinearMap.range g := by
      refine le_antisymm (fun u hu => ?_) ?_
      · obtain ⟨w, rfl⟩ := (RepModule.of (jetHom hv a)).surjective u
        exact ⟨![w (.inl p), w (.inr p)], congrArg (RepModule.of (jetHom hv a))
          (planeMap_eq p w fun r hr => (hmem w).1 hu r (hother r hr))⟩
      · rintro _ ⟨c, rfl⟩
        exact (hmem (planeMap p c)).2 fun r hr =>
          planeMap_apply_ne (fun e => hr (by subst e; exact hp)) c
    rw [Borel.character, this, LinearMap.finrank_range_of_inj hg, Module.finrank_fin_fun,
      if_pos (by fin_cases p <;> simp at hp <;> simp [← hp])]
    rfl
  · push Not at h
    rw [Borel.character, show QuantumAffine.Borel.weightSpace CartanDatum.slTwo q
        (RepModule (jetHom hv a)) ω = ⊥ from (Submodule.eq_bot_iff _).2 fun u hu => by
          obtain ⟨w, rfl⟩ := (RepModule.of (jetHom hv a)).surjective u
          rw [LinearEquiv.map_eq_zero_iff]
          funext s
          rcases s with s | s
          · exact ((hmem w).1 hu s (h s)).1
          · exact ((hmem w).1 hu s (h s)).2,
      finrank_bot, if_neg (by
        rintro (e | e)
        · exact h 0 (by simp [e])
        · exact h 1 (by simp [e]))]
    rfl

end slTwo

section prefundamental

variable {q : ℂˣ} (hq : ¬ IsOfFinOrder q) (b : ℂˣ)

/-- The ℓ-weight of the `j`-th basis vector of `L^+_b`: `q^{-2j} (1 - b z)`. -/
noncomputable def prefundamentalSeries (q b : ℂˣ) (j : ℕ) : Fin 1 → PowerSeries ℂ :=
  QuantumAffine.Borel.prefundamentalLWeight 0 b 1 *
    QuantumAffine.Borel.constantLWeight fun _ => qPow CartanDatum.slTwo q 0 ^ (-2 * (j : ℤ))

/-- Its coefficients. -/
theorem prefundamentalSeries_coeff (j : ℕ) (i : Fin 1) (m : ℕ) :
    PowerSeries.coeff m (prefundamentalSeries q b j i) =
      PowerSeries.coeff m (QuantumAffine.Borel.prefundamentalLWeight (0 : Fin 1) b 1 0) *
        ((qPow CartanDatum.slTwo q 0 ^ (-2 * (j : ℤ)) : ℂˣ) : ℂ) := by
  rw [Fin.eq_zero i]
  exact PowerSeries.coeff_mul_C ..

/-- Example. The ℓ-weight spaces of `L^+_b`. -/
theorem prefundamental_mem (Ψ : Fin 1 → PowerSeries ℂ) (f : ℕ →₀ ℂ) :
    RepModule.of (SlTwo.prefundamentalRep hq b) f ∈
        Borel.lWeightSpace CartanDatum.slTwo q (RepModule (SlTwo.prefundamentalRep hq b)) Ψ ↔
      ∀ j, f j ≠ 0 → prefundamentalSeries q b j = Ψ := by
  set ρ := SlTwo.prefundamentalRep hq b
  have hphi : ∀ i (m : ℕ), toLoop CartanDatum.slTwo q (phi CartanDatum.slTwo q 1 i m) ∈
      borel CartanDatum.slTwo q := fun i m => (SlTwo.prefundamentalRep_phi hq b i m).1
  have key : ∀ i (m : ℕ), ∀ h : toLoop CartanDatum.slTwo q (phi CartanDatum.slTwo q 1 i m) ∈
      borel CartanDatum.slTwo q, ∀ (t : ℂ) (n : ℕ) (g : ℕ →₀ ℂ), ∃ g' : ℕ →₀ ℂ,
        ((Algebra.lsmul ℂ ℂ (RepModule ρ) (⟨_, h⟩ : borel CartanDatum.slTwo q) - t • 1) ^ n :
          Module.End ℂ (RepModule ρ)) (RepModule.of ρ g) = RepModule.of ρ g' ∧
        ∀ j, g' j = (PowerSeries.coeff m (prefundamentalSeries q b j i) - t) ^ n * g j := by
    intro i m h t n g
    induction n with
    | zero => exact ⟨g, by simp, fun j => by simp⟩
    | succ n ih =>
      obtain ⟨g', he, hg⟩ := ih
      obtain ⟨hh, hval⟩ := SlTwo.prefundamentalRep_phi hq b i m
      refine ⟨(PowerSeries.coeff m (QuantumAffine.Borel.prefundamentalLWeight (0 : Fin 1) b 1 0) •
          SlTwo.familyOp q b 1 0 (.k 1)) g' - t • g', ?_, fun j => ?_⟩
      · rw [pow_succ', Module.End.mul_apply, he]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          Algebra.lsmul_coe, RepModule.smul_of, map_sub, map_smul, ρ, hval]
      · simp only [Finsupp.sub_apply, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul,
          SlTwo.familyOp_k_apply, Units.val_one, zpow_one, one_mul, hg,
          prefundamentalSeries_coeff]
        ring
  rw [mem_lWeightSpace_iff hphi]
  constructor
  · rintro ⟨n, hn⟩ j hj
    refine funext fun i => PowerSeries.ext fun m => ?_
    obtain ⟨g', he, hg⟩ := key i m (hphi i m) (PowerSeries.coeff m (Ψ i)) n f
    rw [hn i m (hphi i m), eq_comm, LinearEquiv.map_eq_zero_iff] at he
    have := (hg j).symm
    rw [he, Finsupp.zero_apply, mul_eq_zero] at this
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero (this.resolve_right hj))
  · intro H
    refine ⟨1, fun i m h => ?_⟩
    obtain ⟨g', he, hg⟩ := key i m h (PowerSeries.coeff m (Ψ i)) 1 f
    rw [he, LinearEquiv.map_eq_zero_iff]
    refine Finsupp.ext fun j => ?_
    rw [hg]
    by_cases hj : f j = 0
    · simp [hj]
    · simp [H j hj]

/-- The ℓ-weights of the basis vectors are distinct. -/
theorem prefundamentalSeries_injective (hq : ¬ IsOfFinOrder q) :
    Function.Injective (prefundamentalSeries q b) := fun j k h => by
  refine SlTwo.qPow_zpow_injective hq (Units.ext ?_)
  have := congrArg (PowerSeries.coeff 0) (congrFun h 0)
  simpa [prefundamentalSeries, QuantumAffine.Borel.prefundamentalLWeight,
    QuantumAffine.Borel.constantLWeight] using this

/-- Value. The q-character of `L^+_b` is `1` at each `q^{-2j} (1 - b z)` and its character is `1`
at each `q^{-2j}`; by `prefundamental_mem` no other ℓ-weight occurs. -/
theorem prefundamental_values (j : ℕ) :
    Borel.qCharacter CartanDatum.slTwo q (RepModule (SlTwo.prefundamentalRep hq b))
        (prefundamentalSeries q b j) = 1 ∧
      Borel.character CartanDatum.slTwo q (RepModule (SlTwo.prefundamentalRep hq b))
        (fun _ => qPow CartanDatum.slTwo q 0 ^ (-2 * (j : ℤ))) = 1 := by
  set of := RepModule.of (SlTwo.prefundamentalRep hq b)
  have span : ∀ (S : Submodule ℂ (RepModule (SlTwo.prefundamentalRep hq b))),
      (∀ f, of f ∈ S ↔ ∀ k, f k ≠ 0 → k = j) → Module.finrank ℂ S = 1 := by
    intro S hS
    have : S = Submodule.span ℂ {of (Finsupp.single j 1)} := by
      refine le_antisymm (fun u hu => ?_) ((Submodule.span_singleton_le_iff_mem ..).2
        ((hS _).2 fun k hk => by by_contra h; simp [h] at hk))
      obtain ⟨f, rfl⟩ := of.surjective u
      refine Submodule.mem_span_singleton.2 ⟨f j, ?_⟩
      rw [← map_smul]
      refine congrArg _ (Finsupp.ext fun k => ?_)
      rcases eq_or_ne k j with rfl | hk
      · simp
      · have : f k = 0 := by
          by_contra h
          exact hk ((hS f).1 hu k h)
        simp [hk, this]
    rw [this, finrank_span_singleton]
    simp
  constructor
  · rw [Borel.qCharacter, span _ fun f => ?_]
    · rfl
    · rw [prefundamental_mem]
      exact forall_congr' fun k => imp_congr_right fun _ =>
        ⟨fun h => prefundamentalSeries_injective b hq h, fun h => h ▸ rfl⟩
  · rw [Borel.character, span _ fun f => ?_]
    · rfl
    · rw [SlTwo.prefundamental_mem_weightSpace]
      exact forall_congr' fun k => imp_congr_right fun _ =>
        ⟨fun h => SlTwo.qPow_zpow_injective hq h, fun h => h ▸ rfl⟩

/-- Value. `χ_q(L^+_b) = [1 - b z] χ(L^+_b)`. -/
theorem prefundamental_qCharacter :
    Borel.qCharacter CartanDatum.slTwo q (RepModule (SlTwo.prefundamentalRep hq b)) =
      Borel.lCharacterMul (Borel.lClass (QuantumAffine.Borel.prefundamentalLWeight 0 b 1))
        (Borel.ofCharacter
          (Borel.character CartanDatum.slTwo q (RepModule (SlTwo.prefundamentalRep hq b)))) := by
  classical
  set V := RepModule (SlTwo.prefundamentalRep hq b)
  set of := RepModule.of (SlTwo.prefundamentalRep hq b)
  set P : Fin 1 → PowerSeries ℂ := QuantumAffine.Borel.prefundamentalLWeight 0 b 1
  have hP : IsUnit P := Pi.isUnit_iff.2 fun i => PowerSeries.isUnit_iff_constantCoeff.2 <| by
    rw [Fin.eq_zero i]
    simp [P, QuantumAffine.Borel.prefundamentalLWeight]
  funext Φ
  have hmul : ∀ c Φ', Borel.lCharacterMul (Borel.lClass P) c (P * Φ') = c Φ' := by
    intro c Φ'
    rw [Borel.lCharacterMul, finsum_eq_single _ (P, Φ') fun p hp => ?_]
    · simp [Borel.lClass]
    · rcases p with ⟨x, y⟩
      rcases eq_or_ne x P with rfl | h
      · rw [if_neg]
        intro e
        exact hp (Prod.ext rfl (hP.mul_left_cancel e))
      · simp [Borel.lClass, h]
  obtain ⟨Φ', rfl⟩ : ∃ Φ', P * Φ' = Φ :=
    ⟨↑hP.unit⁻¹ * Φ, by rw [← mul_assoc, hP.mul_val_inv, one_mul]⟩
  rw [hmul]
  by_cases h : ∃ ω, Φ' = QuantumAffine.Borel.constantLWeight ω
  · obtain ⟨ω, rfl⟩ := h
    rw [(ofCharacter_value _).1]
    by_cases hj : ∃ j : ℕ, (fun _ : Fin 1 => qPow CartanDatum.slTwo q 0 ^ (-2 * (j : ℤ))) = ω
    · obtain ⟨j, rfl⟩ := hj
      exact ((prefundamental_values hq b j).1).trans (prefundamental_values hq b j).2.symm
    · rw [Borel.qCharacter, Borel.character,
        show Borel.lWeightSpace CartanDatum.slTwo q V (P * QuantumAffine.Borel.constantLWeight ω) =
          ⊥ from (Submodule.eq_bot_iff _).2 fun u hu => by
          obtain ⟨f, rfl⟩ := of.surjective u
          rw [LinearEquiv.map_eq_zero_iff]
          refine Finsupp.ext fun k => by_contra fun hk => hj ⟨k, ?_⟩
          have e := hP.mul_left_cancel ((prefundamental_mem hq b _ f).1 hu k hk)
          exact funext fun i => Units.ext (PowerSeries.C_injective (congrFun e i)),
        show QuantumAffine.Borel.weightSpace CartanDatum.slTwo q V ω = ⊥ from
          (Submodule.eq_bot_iff _).2 fun u hu => by
          obtain ⟨f, rfl⟩ := of.surjective u
          rw [LinearEquiv.map_eq_zero_iff]
          refine Finsupp.ext fun k => by_contra fun hk => hj ⟨k, funext fun i => ?_⟩
          rw [Fin.eq_zero i]
          exact (SlTwo.prefundamental_mem_weightSpace hq b ω f).1 hu k hk]
  · push Not at h
    rw [(ofCharacter_value _).2.1 Φ' h, Borel.qCharacter,
      show Borel.lWeightSpace CartanDatum.slTwo q V (P * Φ') = ⊥ from
        (Submodule.eq_bot_iff _).2 fun u hu => by
          obtain ⟨f, rfl⟩ := of.surjective u
          rw [LinearEquiv.map_eq_zero_iff]
          refine Finsupp.ext fun k => by_contra fun hk => ?_
          exact h _ (hP.mul_left_cancel ((prefundamental_mem hq b _ f).1 hu k hk)).symm,
      finrank_bot]
    rfl

end prefundamental

section series

/-- The parameter `q = 2`. -/
noncomputable abbrev two : ℂˣ := Units.mk0 2 two_ne_zero

/-- The integer powers of `2` are distinct. -/
theorem two_zpow_injective {m n : ℤ} (h : two ^ m = two ^ n) : m = n := by
  have h' : ‖((two ^ m : ℂˣ) : ℂ)‖ = ‖((two ^ n : ℂˣ) : ℂ)‖ := by rw [h]
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, norm_zpow, norm_zpow] at h'
  exact zpow_right_injective₀ (by norm_num) (by norm_num) h'

/-- The weight `2^z` of `sl(2)`. -/
noncomputable def power (z : ℤ) : Fin 1 → ℂˣ := fun _ => two ^ z

/-- The simple root is `q²`. -/
theorem simpleRoot :
    QuantumAffine.Borel.weightCharacter CartanDatum.slTwo two
      (fun j => CartanDatum.slTwo.cartan j 0) 0 = two ^ (2 : ℤ) := by
  rw [QuantumAffine.Borel.weightCharacter, qPow_slTwo, CartanDatum.slTwo.cartan_diag]

open Classical in
/-- The series `∑_n f n [2^{z n}]`, `z n` given. -/
noncomputable def series (z : ℕ → ℤ) (f : ℕ → ℤ) : (Fin 1 → PowerSeries ℂ) → ℤ :=
  fun Φ => ∑ᶠ n, if Φ = QuantumAffine.Borel.constantLWeight (power (z n)) then f n else 0

/-- The constant ℓ-weights of distinct powers differ. -/
theorem power_injective {z z' : ℤ}
    (h : QuantumAffine.Borel.constantLWeight (power z) =
      QuantumAffine.Borel.constantLWeight (power z')) : z = z' :=
  two_zpow_injective (Units.ext (PowerSeries.C_injective (congrFun h 0)))

/-- Value. A series at one of its ℓ-weights. -/
theorem series_apply {z : ℕ → ℤ} (hz : Function.Injective z) (f : ℕ → ℤ) (n : ℕ) :
    series z f (QuantumAffine.Borel.constantLWeight (power (z n))) = f n := by
  classical
  rw [series, finsum_eq_single _ n fun n' h => if_neg fun e => h (hz (power_injective e)).symm,
    if_pos rfl]

/-- A series is supported on its ℓ-weights. -/
theorem series_support {z : ℕ → ℤ} {f : ℕ → ℤ} {Φ : Fin 1 → PowerSeries ℂ}
    (h : series z f Φ ≠ 0) : ∃ n, Φ = QuantumAffine.Borel.constantLWeight (power (z n)) := by
  by_contra hn
  push Not at hn
  exact h (by simp [series, hn])

/-- The series going down, each weight once: `∑_n [q^{-2n}]`. -/
noncomputable def downSeries : (Fin 1 → PowerSeries ℂ) → ℤ :=
  series (fun n => -2 * (n : ℤ)) 1

/-- Example. The series going down lies in `ℰ_ℓ`, though it is infinite. -/
theorem downSeries_mem :
    downSeries ∈ Borel.lCharacterGroup CartanDatum.slTwo two ∧
      {Φ | downSeries Φ ≠ 0}.Infinite := by
  have hz : Function.Injective fun n : ℕ => -2 * (n : ℤ) := fun m n h => by
    simp only [neg_mul, neg_inj] at h; omega
  refine ⟨⟨fun Φ h => ?_, ⟨{1}, fun Φ h => ?_⟩, fun ω => ?_⟩, ?_⟩
  · obtain ⟨n, rfl⟩ := series_support h
    exact fun i => ⟨by simp [QuantumAffine.Borel.constantLWeight],
      Polynomial.C (power (-2 * (n : ℤ)) i : ℂ), 1, by simp,
      by simp [QuantumAffine.Borel.constantLWeight]⟩
  · obtain ⟨n, rfl⟩ := series_support h
    refine ⟨1, Finset.mem_singleton_self _, power (-2 * n), ⟨fun _ => n, funext fun i => ?_⟩,
      fun i => by simp [QuantumAffine.Borel.constantLWeight]⟩
    rw [Fin.eq_zero i]
    simp only [power, Pi.mul_apply, Pi.one_apply, one_mul, Pi.inv_apply, Pi.pow_apply,
      Fin.prod_univ_one, simpleRoot]
    rw [← zpow_natCast, ← zpow_mul, ← zpow_neg]
    congr 1
  · refine Set.Subsingleton.finite fun Φ hΦ Φ' hΦ' => ?_
    obtain ⟨n, rfl⟩ := series_support hΦ.1
    obtain ⟨n', rfl⟩ := series_support hΦ'.1
    have e : power (-2 * (n : ℤ)) = power (-2 * (n' : ℤ)) := funext fun i => Units.ext <| by
      simpa [QuantumAffine.Borel.constantLWeight] using (hΦ.2 i).trans (hΦ'.2 i).symm
    rw [e]
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => QuantumAffine.Borel.constantLWeight (power (-2 * (n : ℤ))))
      (fun m n h => hz (power_injective h)) fun n => ?_
    simp only [Set.mem_ofPred_eq, downSeries]
    rw [series_apply hz]
    exact one_ne_zero

/-- Non-example. The series going up is not in `ℰ_ℓ`. -/
theorem upSeries_notMem :
    series (fun n => 2 * (n : ℤ)) 1 ∉ Borel.lCharacterGroup CartanDatum.slTwo two := by
  rintro ⟨-, ⟨S, hS⟩, -⟩
  have hz : Function.Injective fun n : ℕ => 2 * (n : ℤ) := fun m n h => by simpa using h
  have hbound : ∀ n : ℕ, ∃ top ∈ S, ∃ k : ℕ, two ^ (2 * (n : ℤ) + 2 * (k : ℤ)) = top 0 := by
    intro n
    obtain ⟨top, ht, ω, ⟨k, hk⟩, hω⟩ :=
      hS (QuantumAffine.Borel.constantLWeight (power (2 * (n : ℤ))))
        (by rw [series_apply hz]; exact one_ne_zero)
    refine ⟨top, ht, k 0, ?_⟩
    have e : two ^ (2 * (n : ℤ)) = ω 0 := Units.ext <| by
      simpa [QuantumAffine.Borel.constantLWeight, power] using hω 0
    have hk0 := congrFun hk 0
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, Fin.prod_univ_one, simpleRoot] at hk0
    rw [zpow_add, e, hk0, ← zpow_natCast (two ^ (2 : ℤ)), ← zpow_mul, inv_mul_cancel_right]
  have hfin : ({z : ℤ | ∃ top ∈ S, two ^ z = top 0}).Finite := by
    refine Set.Finite.of_finite_image (f := fun z => two ^ z) ?_
      fun a _ b _ h => two_zpow_injective h
    refine (S.finite_toSet.image fun t => t 0).subset ?_
    rintro _ ⟨z, ⟨top, ht, he⟩, rfl⟩
    exact ⟨top, ht, he.symm⟩
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨top, htop, k, hk⟩ := hbound (B.toNat + 1)
  have := hB ⟨top, htop, hk⟩
  omega

open Classical in
/-- Non-example. Infinitely many ℓ-weights `1 - (n + 1) z` of one weight are not in `ℰ_ℓ`. -/
theorem one_weight_notMem :
    (fun Φ : Fin 1 → PowerSeries ℂ =>
      if ∃ n : ℕ, Φ = fun _ => 1 - PowerSeries.C ((n : ℂ) + 1) * PowerSeries.X then (1 : ℤ)
      else 0) ∉ Borel.lCharacterGroup CartanDatum.slTwo two := by
  rintro ⟨-, -, hfin⟩
  refine Set.infinite_of_injective_forall_mem
    (f := fun (n : ℕ) (_ : Fin 1) =>
      (1 : PowerSeries ℂ) - PowerSeries.C ((n : ℂ) + 1) * PowerSeries.X)
    (fun m n h => ?_) (fun n => ?_) (hfin 1)
  · have := congrArg (PowerSeries.coeff 1) (congrFun h 0)
    simpa using this
  · exact ⟨by simp only; rw [if_pos ⟨n, rfl⟩]; exact one_ne_zero, fun i => by simp⟩

/-- Non-example. `[exp z]` is not in `ℰ_ℓ`. -/
theorem exp_notMem :
    Borel.lClass (fun _ : Fin 1 => PowerSeries.exp ℂ) ∉
      Borel.lCharacterGroup CartanDatum.slTwo two :=
  fun h => SlTwoModels.exp_not_isRationalLWeight ((lClass_mem_iff _).1 h)

/-- Value. The square of the series going down has the coefficient `n + 1` at `q^{-2n}`. -/
theorem downSeries_sq (n : ℕ) :
    Borel.lCharacterMul downSeries downSeries
      (QuantumAffine.Borel.constantLWeight (power (-2 * (n : ℤ)))) = n + 1 := by
  classical
  have hz : Function.Injective fun n : ℕ => -2 * (n : ℤ) := fun m n h => by
    simp only [neg_mul, neg_inj] at h; omega
  set cst := fun m : ℕ => QuantumAffine.Borel.constantLWeight (power (-2 * (m : ℤ)))
  have hmul : ∀ a b : ℕ, cst a * cst b = cst (a + b) := fun a b => funext fun i => by
    simp only [cst, QuantumAffine.Borel.constantLWeight, power, Pi.mul_apply, ← map_mul,
      ← Units.val_mul, ← zpow_add]
    congr 3
    push_cast
    ring
  rw [Borel.lCharacterMul, finsum_eq_sum_of_support_subset _
    (s := (Finset.HasAntidiagonal.antidiagonal n).image fun p : ℕ × ℕ => (cst p.1, cst p.2)) ?_,
    Finset.sum_image fun a _ b _ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hz (power_injective h.1)) (hz (power_injective h.2))]
  · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) fun p hp => by
      rw [if_pos (by rw [hmul, Finset.HasAntidiagonal.mem_antidiagonal.1 hp])]
      simp only [cst, downSeries]
      rw [series_apply hz, series_apply hz]
      rfl]
    simp
  · intro p hp
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hp
    obtain ⟨e, hp⟩ := hp
    obtain ⟨a, ha⟩ := series_support (left_ne_zero_of_mul hp)
    obtain ⟨b, hb⟩ := series_support (right_ne_zero_of_mul hp)
    rw [ha, hb] at e
    have : a + b = n := hz (power_injective ((hmul a b).symm.trans e))
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.HasAntidiagonal.mem_antidiagonal]
    exact ⟨(a, b), this, Prod.ext ha.symm hb.symm⟩

/-- Example. At `q = 2` the hypotheses on the parameter of the examples hold. -/
theorem two_hypotheses :
    ((qPow CartanDatum.slTwo two 0 : ℂ) - ((qPow CartanDatum.slTwo two 0)⁻¹ : ℂˣ) ≠ 0) ∧
      qInt (qPow CartanDatum.slTwo two 0) 2 ≠ 0 := by
  refine ⟨qPow_two_sub_inv_ne, fun h => ?_⟩
  have := sub_inv_mul_qInt (qPow CartanDatum.slTwo two 0) 2
  rw [h, mul_zero, qPow_slTwo] at this
  norm_num [Units.val_zpow_eq_zpow_val] at this

end series

section trivial

/-- Value. In every rank the trivial module has the q-character `[1]`: every node is looked at. -/
theorem trivial_qCharacter {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
    (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) :
    ∃ V : ModuleCat.{0} (borel C q), QuantumAffine.Borel.IsCategoryO C q V ∧
      Module.finrank ℂ V = 1 ∧ Borel.qCharacter C q V = Borel.lClass 1 := by
  obtain ⟨V, hV, hs, hd⟩ := QChar.exists_isCategoryO_isSimpleOfLWeight_one hC hind hq
  exact ⟨V, hV, hd, Baxter.qCharacter_of_finrank_eq_one hd hs.2⟩

/-- Value. In every rank each one-dimensional module `[ω]` exists, and `χ_q([ω]) = χ([ω]) = [ω]`. -/
theorem onedim_qCharacter {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
    (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (ω : I → ℂˣ) :
    ∃ V : ModuleCat.{0} (borel C q), QuantumAffine.Borel.IsCategoryO C q V ∧
      Module.finrank ℂ V = 1 ∧
      Borel.qCharacter C q V = Borel.lClass (QuantumAffine.Borel.constantLWeight ω) ∧
      Borel.qCharacter C q V = Borel.ofCharacter (Borel.character C q V) := by
  obtain ⟨V, hV, hd, hs⟩ := Baxter.exists_constant_finrank_one hC hind hq ω
  have hval := Baxter.qCharacter_of_finrank_eq_one hd hs.2
  refine ⟨V, hV, hd, hval, funext fun Φ => ?_⟩
  have hshape : ∀ Θ, Borel.lWeightSpace C q V Θ ≠ ⊥ →
      ∃ μ, Θ = (1 : I → PowerSeries ℂ) * QuantumAffine.Borel.constantLWeight μ := fun Θ hΘ => by
    refine ⟨ω, ?_⟩
    have : Module.Finite ℂ V := Module.finite_of_finrank_eq_succ hd
    by_contra hne
    refine hΘ (Submodule.finrank_eq_zero.1 ?_)
    have := congrFun hval Θ
    rw [Borel.qCharacter, Borel.lClass, if_neg (by simpa using hne)] at this
    exact_mod_cast this
  by_cases hΦ : ∃ μ, Φ = QuantumAffine.Borel.constantLWeight μ
  · obtain ⟨μ, rfl⟩ := hΦ
    rw [(ofCharacter_value _).1, Prefundamental.character_eq_qCharacter_of_shape hC hind hq hV
      (Ψ := (1 : I → PowerSeries ℂ)) (fun _ => map_one _) hshape μ, one_mul]
  · push Not at hΦ
    rw [(ofCharacter_value _).2.1 Φ hΦ, hval, Borel.lClass, if_neg fun e => hΦ ω e]

end trivial

section cone

/-- The Cartan datum of type `B₂`, the first root long. -/
def typeBTwo : CartanDatum (Fin 2) where
  cartan := !![2, -1; -2, 2]
  d := ![2, 1]
  cartan_diag := by decide
  cartan_nonpos := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
  d_pos := by decide
  symm := by decide

/-- The weight `(2^{z i})_i` of `B₂`. -/
noncomputable def powerTwo (z : Fin 2 → ℤ) : Fin 2 → ℂˣ :=
  fun i => (Units.mk0 (2 : ℂ) two_ne_zero) ^ z i

/-- A product of inverses of the simple roots of `B₂`, in powers of `2`. -/
theorem prod_roots_bTwo (n : Fin 2 → ℕ) :
    ∏ i, (QuantumAffine.Borel.weightCharacter typeBTwo (Units.mk0 (2 : ℂ) two_ne_zero)
      (fun j => typeBTwo.cartan j i) ^ n i)⁻¹ =
      powerTwo ![2 * n 1 - 4 * n 0, 2 * n 0 - 2 * n 1] := by
  funext i
  have h0 : qPow typeBTwo (Units.mk0 (2 : ℂ) two_ne_zero) 0 = Units.mk0 2 two_ne_zero ^ (2 : ℤ) :=
    (zpow_natCast _ 2).symm
  have h1 : qPow typeBTwo (Units.mk0 (2 : ℂ) two_ne_zero) 1 = Units.mk0 2 two_ne_zero ^ (1 : ℤ) :=
    (zpow_natCast _ 1).symm
  fin_cases i <;>
    simp only [Fin.prod_univ_two, QuantumAffine.Borel.weightCharacter, powerTwo, Pi.mul_apply,
      Pi.pow_apply, Fin.zero_eta, Fin.mk_one, h0, h1, ← zpow_natCast, ← zpow_mul,
      ← zpow_neg, ← zpow_add] <;>
    refine congrArg _ ?_ <;> simp [typeBTwo] <;> ring

/-- Value. In type `B₂` the inverse of the short simple root is below `1`, and so is that of the
sum of the two simple roots, while the short simple root is not. -/
theorem weightsBelow_bTwo :
    powerTwo ![2, -2] ∈ Borel.weightsBelow typeBTwo (Units.mk0 (2 : ℂ) two_ne_zero) 1 ∧
    powerTwo ![-2, 0] ∈ Borel.weightsBelow typeBTwo (Units.mk0 (2 : ℂ) two_ne_zero) 1 ∧
    powerTwo ![-2, 2] ∉ Borel.weightsBelow typeBTwo (Units.mk0 (2 : ℂ) two_ne_zero) 1 := by
  refine ⟨⟨![0, 1], ?_⟩, ⟨![1, 1], ?_⟩, ?_⟩
  · rw [one_mul, prod_roots_bTwo]; simp
  · rw [one_mul, prod_roots_bTwo]; simp
  · rintro ⟨n, hn⟩
    rw [one_mul, prod_roots_bTwo] at hn
    have key : ∀ i,
        (![-2, 2] : Fin 2 → ℤ) i = ![2 * (n 1 : ℤ) - 4 * n 0, 2 * n 0 - 2 * n 1] i :=
      fun i => by
        have h := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (congrFun hn i)
        simp only [powerTwo, Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow,
          Complex.norm_ofNat] at h
        exact zpow_right_injective₀ (by norm_num) (by norm_num) h
    have h0 := key 0
    have h1 := key 1
    simp at h0 h1
    omega

/-- The weights below a weight are those allowed in category `O`. -/
theorem isCategoryO_iff {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
    (V : ModuleCat.{0} (borel C q)) :
    QuantumAffine.Borel.IsCategoryO C q V ↔
      (⨆ ω : I → ℂˣ, QuantumAffine.Borel.weightSpace C q V ω) = ⊤ ∧
        (∀ ω : I → ℂˣ, Module.Finite ℂ (QuantumAffine.Borel.weightSpace C q V ω)) ∧
        ∃ S : Finset (I → ℂˣ), ∀ ω : I → ℂˣ, QuantumAffine.Borel.weightSpace C q V ω ≠ ⊥ →
          ∃ top ∈ S, ω ∈ Borel.weightsBelow C q top :=
  Iff.rfl

end cone

end CategoryOSanity

end GarsideBaxter
