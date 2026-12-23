import Canon.AlgebraicTopology.AdamsSpectralSequence.HInfinity
import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.SteenrodOperation.Sanity
import Canon.RingTheory.HopfAlgebra.Graded.Module
import Mathlib.Algebra.Polynomial.AlgebraMap

universe u v w

open CategoryTheory TensorProduct Relation
open scoped DirectSum

noncomputable section

/-- `[x] = [-x]` in `Pᵐ`: the antipodal action of `Σ₂` is divided out. -/
theorem RealProjectiveSpace.mk_eq_of_eq_neg {m : ℕ∞} (x y : SphereSkeleton m) (h : y.1 = -x.1) :
    RealProjectiveSpace.mk m x = RealProjectiveSpace.mk m y :=
  Quot.sound h

/-- `P_0^m = Pᵐ₊`: `P^{-1} = ∅` collapses nothing, so `Pᵐ ⊔ * → P_0^m` is injective (the
basepoint is disjoint and no point of `Pᵐ` is identified with it or with another point). -/
theorem StuntedProjectiveSpace.mk_injective_zero (m : ℕ∞) :
    Function.Injective (Quot.mk (StuntedProjectiveSpace.Rel 0 m)) := by
  have hr : ∀ a b, ¬ StuntedProjectiveSpace.Rel 0 m a b := by
    rintro _ _ ⟨x, hx⟩
    have h1 := x.2.1
    rw [show x.1 = 0 from Finsupp.ext fun i => hx i (Nat.zero_le i),
      Finsupp.sum_zero_index] at h1
    exact zero_ne_one h1
  intro a b hab
  have hab' := Quot.eqvGen_exact hab
  clear hab
  induction hab' with
  | rel _ _ h => exact absurd h (hr _ _)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `T` generates `Σ₂ = Multiplicative (ZMod 2)`. -/
theorem sigma2_mem_zpowers (x : Multiplicative (ZMod 2)) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 2)) := by
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x.toAdd with h | h
  · rw [show x = 1 from congrArg Multiplicative.ofAdd h]; exact Subgroup.one_mem _
  · rw [show x = .ofAdd 1 from congrArg Multiplicative.ofAdd h]; exact Subgroup.mem_zpowers _

/-- `∂e₁ = (T - 1)e₀`: the odd differentials of `W_*` are `T - 1`. -/
theorem sigma2FreeResolution_d_one :
    (sigma2FreeResolution.d 1 0).hom
        (show sigma2FreeResolution.X 1 from
          (MonoidAlgebra.single 1 1 : MonoidAlgebra ℤ (Multiplicative (ZMod 2)))) =
      show sigma2FreeResolution.X 0 from
        (MonoidAlgebra.single (.ofAdd 1) 1 - MonoidAlgebra.single 1 1 :
          MonoidAlgebra ℤ (Multiplicative (ZMod 2))) := by
  change (Rep.applyAsHom (Rep.leftRegular ℤ _) (Multiplicative.ofAdd (1 : ZMod 2)) - 𝟙 _).hom
    (MonoidAlgebra.single 1 1 : MonoidAlgebra ℤ (Multiplicative (ZMod 2))) = _
  simp [Rep.sub_hom, Rep.applyAsHom]

/-- `∂e₂ = (T + 1)e₁`: the even differentials of `W_*` are the norm `1 + T`. -/
theorem sigma2FreeResolution_d_two :
    (sigma2FreeResolution.d 2 1).hom
        (show sigma2FreeResolution.X 2 from
          (MonoidAlgebra.single 1 1 : MonoidAlgebra ℤ (Multiplicative (ZMod 2)))) =
      show sigma2FreeResolution.X 1 from
        (MonoidAlgebra.single 1 1 + MonoidAlgebra.single (.ofAdd 1) 1 :
          MonoidAlgebra ℤ (Multiplicative (ZMod 2))) := by
  change (Rep.leftRegular ℤ (Multiplicative (ZMod 2))).norm.hom
    (MonoidAlgebra.single 1 1 : MonoidAlgebra ℤ (Multiplicative (ZMod 2))) = _
  change (∑ g : Multiplicative (ZMod 2), _ :
    Module.End ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))) _ = _
  rw [show (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, .ofAdd 1} from by decide,
    Finset.sum_pair (by decide)]
  simp [Representation.ofMulAction_single]

/-- `W_*` is exact in positive degrees: `H_{i+1}(W_*) = 0` (it computes the group homology of
`ℤ/2`, with period 2). -/
theorem sigma2FreeResolution_isZero_homology_succ (i : ℕ) :
    Limits.IsZero (sigma2FreeResolution.homology (i + 1)) :=
  ((Rep.FiniteCyclicGroup.resolution ℤ _ sigma2_mem_zpowers).complex_exactAt_succ i).isZero_homology

/-- The augmentation `ε : W_* → ℤ` (sum of coefficients) is a quasi-isomorphism: `W_*` resolves
the trivial representation `ℤ`. -/
theorem sigma2FreeResolution_quasiIso :
    QuasiIso (Rep.FiniteCyclicGroup.resolution.π ℤ (Multiplicative.ofAdd (1 : ZMod 2)) :
      sigma2FreeResolution ⟶ _) :=
  Rep.FiniteCyclicGroup.resolution_quasiIso ℤ _ sigma2_mem_zpowers

/-- The skeletal inclusions compose: `Pᵃ ⊆ Pᵇ ⊆ Pᶜ` is `Pᵃ ⊆ Pᶜ`. -/
theorem RealProjectiveSpace.inclusion_comp_inclusion {a b c : ℕ∞} (hab : a ≤ b) (hbc : b ≤ c) :
    (RealProjectiveSpace.inclusion hbc).comp (RealProjectiveSpace.inclusion hab) =
      RealProjectiveSpace.inclusion (hab.trans hbc) :=
  ContinuousMap.ext fun x => Quot.inductionOn x fun _ => rfl

/-- Downward closure: if the attaching map `S^{n-1} → P^{n-1}` compresses into `P^{n-v'}`, it
compresses into `P^{n-v}` for every `1 ≤ v ≤ v'`. -/
theorem RealProjectiveSpace.compresses_of_le {n v v' : ℕ} (hv : 1 ≤ v) (hvv' : v ≤ v')
    (h' : ((n - v' : ℕ) : ℕ∞) ≤ (n - 1 : ℕ))
    (g : C(SphereSkeleton (n - 1 : ℕ), RealProjectiveSpace (n - v' : ℕ)))
    (hg : ((RealProjectiveSpace.inclusion h').comp g).Homotopic (RealProjectiveSpace.mk _)) :
    ∃ (h : ((n - v : ℕ) : ℕ∞) ≤ (n - 1 : ℕ))
      (g : C(SphereSkeleton (n - 1 : ℕ), RealProjectiveSpace (n - v : ℕ))),
      ((RealProjectiveSpace.inclusion h).comp g).Homotopic (RealProjectiveSpace.mk _) := by
  have hle : ((n - v' : ℕ) : ℕ∞) ≤ (n - v : ℕ) := by exact_mod_cast Nat.sub_le_sub_left hvv' n
  have h : ((n - v : ℕ) : ℕ∞) ≤ (n - 1 : ℕ) := by exact_mod_cast Nat.sub_le_sub_left hv n
  refine ⟨h, (RealProjectiveSpace.inclusion hle).comp g, ?_⟩
  rwa [← ContinuousMap.comp_assoc, RealProjectiveSpace.inclusion_comp_inclusion]

/-- `P^{-1} = ∅`: the collapsing relation of `P_0^m` relates nothing. -/
theorem StuntedProjectiveSpace.not_rel_zero {m : ℕ∞} (a b : RealProjectiveSpace m ⊕ Unit) :
    ¬ StuntedProjectiveSpace.Rel 0 m a b := by
  rintro ⟨x, hx⟩
  have h1 := x.2.1
  rw [show x.1 = 0 from Finsupp.ext fun i => hx i (Nat.zero_le i),
    Finsupp.sum_zero_index] at h1
  exact zero_ne_one h1

/-- `P_0^m = Pᵐ₊` as spaces: `P_0^m` is homeomorphic to `Pᵐ` with a disjoint basepoint
(`P_0^∞ = P^∞₊` for `m = ⊤`). -/
def StuntedProjectiveSpace.homeomorphZero (m : ℕ∞) :
    StuntedProjectiveSpace 0 m ≃ₜ RealProjectiveSpace m ⊕ Unit where
  toFun := Quot.lift id fun a b h => absurd h (StuntedProjectiveSpace.not_rel_zero a b)
  invFun := Quot.mk _
  left_inv x := Quot.inductionOn x fun _ => rfl
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ continuous_id
  continuous_invFun := continuous_quot_mk

/-- Degenerate case: for `m < n`, `P_n^m = Pᵐ/Pᵐ` is a point (every class is collapsed). -/
theorem StuntedProjectiveSpace.subsingleton_of_lt {n : ℕ} {m : ℕ∞} (h : m < n) :
    Subsingleton (StuntedProjectiveSpace n m) := by
  have key : ∀ a : StuntedProjectiveSpace n m, a = StuntedProjectiveSpace.basepoint n m := by
    rintro ⟨p | u⟩
    · induction p using Quot.ind with | mk x => ?_
      exact Quot.sound (StuntedProjectiveSpace.Rel.collapse x fun i hi =>
        x.2.2 i (h.trans_le (by exact_mod_cast hi)))
    · rfl
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- A class `[x] ∈ Pᵐ` with a nonzero coordinate `i ≥ n` is not collapsed to the basepoint of
`P_n^m`. -/
theorem StuntedProjectiveSpace.mk_ne_basepoint {n : ℕ} {m : ℕ∞} (x : SphereSkeleton m) {i : ℕ}
    (hi : n ≤ i) (hx : x.1 i ≠ 0) :
    (Quot.mk _ (.inl (RealProjectiveSpace.mk m x)) : StuntedProjectiveSpace n m) ≠
      StuntedProjectiveSpace.basepoint n m := by
  let g : RealProjectiveSpace m → Prop := Quot.lift (fun y => ∃ i, n ≤ i ∧ y.1 i ≠ 0)
    fun y z hyz => by simp only [hyz, Finsupp.neg_apply, ne_eq, neg_eq_zero]
  let f : StuntedProjectiveSpace n m → Prop := Quot.lift (Sum.elim g fun _ => False) <| by
    rintro _ _ ⟨y, hy⟩
    simp only [Sum.elim_inl, Sum.elim_inr, eq_iff_iff, iff_false]
    rintro ⟨j, hj, hyj⟩
    exact hyj (hy j hj)
  intro h
  exact (congrArg f h).mp ⟨i, hi, hx⟩

/-- Non-degenerate case: `P_1^1 = P¹/P⁰ ≅ S¹` has a point besides the basepoint (the class of
`e₁`, not collapsed). -/
theorem StuntedProjectiveSpace.nontrivial_one_one : Nontrivial (StuntedProjectiveSpace 1 1) := by
  let e₁ : SphereSkeleton 1 := ⟨Finsupp.single 1 1, by simp [Finsupp.sum_single_index],
    fun i hi => Finsupp.single_eq_of_ne (by rintro rfl; exact lt_irrefl _ hi)⟩
  exact ⟨_, _, StuntedProjectiveSpace.mk_ne_basepoint e₁ le_rfl (by simp [e₁])⟩

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [IsUniverse U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {SH : Type*} [Category SH] {L : Spectrum.{u, v} 𝕌 ⥤ SH}

end CoordinateFree

open SteenrodAlgebra in
/-- `𝔽₂[x]` with the trivial coaction `ψ(m) = 1 ⊗ m` is an `A_*`-comodule algebra (as is
`H_*(S; 𝔽₂) = 𝔽₂`). -/
theorem ComoduleAlgebra.nonempty_trivial :
    Nonempty (ComoduleAlgebra (ZMod 2) DualTwo.comul DualTwo.counit (Polynomial (ZMod 2))) :=
  ⟨{ coaction := Algebra.TensorProduct.includeRight
     coassoc := Polynomial.algHom_ext (by simp [Algebra.TensorProduct.one_def])
     counit := Polynomial.algHom_ext (by simp) }⟩

open SteenrodAlgebra in
/-- The coassociative coaction `ψ(p) = 1 ⊗ p(0)` on `𝔽₂[x]` is not counital, so it is not an
`A_*`-comodule algebra. -/
theorem ComoduleAlgebra.not_exists_coaction_eval_zero :
    ¬ ∃ S : ComoduleAlgebra (ZMod 2) DualTwo.comul DualTwo.counit (Polynomial (ZMod 2)),
      S.coaction = Algebra.TensorProduct.includeRight.comp (Polynomial.aeval 0) := by
  rintro ⟨S, hS⟩
  have h : (0 : Polynomial (ZMod 2)) = Polynomial.X := by
    simpa [hS] using congrArg (fun f => f Polynomial.X) S.counit
  exact Polynomial.X_ne_zero h.symm

namespace ComoduleAlgebra.DualSteenrod

open SteenrodAlgebra

/-- Squaring `x ↦ x²` on a commutative `𝔽₂`-algebra is a ring map. -/
def sqHom (R : Type*) [CommRing R] [Algebra (ZMod 2) R] : R →+* R where
  toFun x := x ^ 2
  map_one' := one_pow 2
  map_mul' x y := mul_pow x y 2
  map_zero' := zero_pow two_ne_zero
  map_add' x y := by
    have h2 : (algebraMap (ZMod 2) R) 2 = 0 := by
      rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
    rw [map_ofNat] at h2
    show (x + y) ^ 2 = x ^ 2 + y ^ 2
    linear_combination (x * y) * h2

/-- `(Σ fᵢ)^{2ʲ} = Σ fᵢ^{2ʲ}` in a commutative `𝔽₂`-algebra. -/
theorem sum_pow_two_pow {R ι : Type*} [CommRing R] [Algebra (ZMod 2) R] (s : Finset ι)
    (f : ι → R) (j : ℕ) : (∑ i ∈ s, f i) ^ 2 ^ j = ∑ i ∈ s, f i ^ 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [pow_succ 2 j, pow_mul, ih]
    exact map_sum (sqHom R) (fun i => f i ^ 2 ^ j) s

/-- `ψ(ξₙ) = Σ_{j ≤ n} ξ_{n-j}^{2ʲ} ⊗ ξⱼ`, also for `ξ₀ = 1`. -/
theorem comul_xi (n : ℕ) : DualTwo.comul (DualTwo.xi n) =
    ∑ j ∈ Finset.range (n + 1), (DualTwo.xi (n - j) ^ 2 ^ j) ⊗ₜ[ZMod 2] DualTwo.xi j := by
  cases n with
  | zero => simp [DualTwo.xi, milnorXi, Algebra.TensorProduct.one_def]
  | succ k => rw [DualTwo.xi, milnorXi, id, DualTwo.comul, MvPolynomial.aeval_X]

/-- `ψ(ξₘ)^{2ʲ} = Σ_{a ≤ m} ξ_{m-a}^{2^{a+j}} ⊗ ξₐ^{2ʲ}`. -/
theorem comul_xi_pow (m j : ℕ) : DualTwo.comul (DualTwo.xi m) ^ 2 ^ j =
    ∑ a ∈ Finset.range (m + 1), (DualTwo.xi (m - a) ^ 2 ^ (a + j)) ⊗ₜ[ZMod 2]
      (DualTwo.xi a ^ 2 ^ j) := by
  rw [comul_xi, sum_pow_two_pow]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Algebra.TensorProduct.tmul_pow, ← pow_mul, ← pow_add]

/-- `ε(ξₘ) = 1` for `m = 0` and `0` otherwise. -/
theorem counit_xi (m : ℕ) : DualTwo.counit (DualTwo.xi m) = if m = 0 then 1 else 0 := by
  cases m <;> simp [DualTwo.counit, DualTwo.xi, milnorXi]

/-- Coassociativity of `ψ` on `ξₙ`. -/
theorem coassoc_xi (n : ℕ) :
    Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2) DualTwo DualTwo DualTwo
        (Algebra.TensorProduct.map DualTwo.comul (AlgHom.id (ZMod 2) DualTwo)
          (DualTwo.comul (DualTwo.xi n))) =
      Algebra.TensorProduct.map (AlgHom.id (ZMod 2) DualTwo) DualTwo.comul
        (DualTwo.comul (DualTwo.xi n)) := by
  rw [comul_xi]
  simp only [map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_pow]
  simp only [comul_xi_pow]
  simp only [comul_xi, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    Algebra.TensorProduct.assoc_tmul]
  conv_rhs => rw [Finset.sum_comm' (t' := Finset.range (n + 1))
      (s' := fun j => Finset.Ico j (n + 1))
      (fun i j => by simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [Finset.sum_Ico_eq_sum_range, show n + 1 - j = n - j + 1 by omega]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [show n - (j + a) = n - j - a by omega, show j + a - j = a by omega, add_comm j a]

/-- Counitality of `ψ` on `ξₙ`. -/
theorem counit_comul_xi (n : ℕ) :
    Algebra.TensorProduct.lid (ZMod 2) DualTwo
        (Algebra.TensorProduct.map DualTwo.counit (AlgHom.id (ZMod 2) DualTwo)
          (DualTwo.comul (DualTwo.xi n))) = DualTwo.xi n := by
  rw [comul_xi]
  simp only [map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_pow, counit_xi,
    Algebra.TensorProduct.lid_tmul]
  rw [Finset.sum_eq_single n]
  · simp
  · intro j hj hjn
    rw [Finset.mem_range] at hj
    rw [if_neg (by omega)]
    simp
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h

end ComoduleAlgebra.DualSteenrod

section
open SteenrodAlgebra

/-- The mod `2` dual Steenrod algebra `A_* = H_*(H𝔽₂; 𝔽₂)` as a commutative `A_*`-comodule
algebra over itself: the coaction is the Milnor coproduct `ψ(ξₖ) = Σ_{i+j=k} ξᵢ^{2ʲ} ⊗ ξⱼ`
(the comodule algebra `H_*(Y; 𝔽₂)` of the H∞ ring spectrum `Y = H𝔽₂`). -/
def ComoduleAlgebra.dualSteenrod :
    ComoduleAlgebra (ZMod 2) DualTwo.comul DualTwo.counit DualTwo where
  coaction := DualTwo.comul
  coassoc := MvPolynomial.algHom_ext fun k => DualSteenrod.coassoc_xi (k + 1)
  counit := MvPolynomial.algHom_ext fun k => DualSteenrod.counit_comul_xi (k + 1)

/-- The coaction of `A_*` on itself is not the trivial one: `ψ(ξ₁) ≠ 1 ⊗ ξ₁`. -/
theorem ComoduleAlgebra.dualSteenrod_coaction_xi_one_ne :
    ComoduleAlgebra.dualSteenrod.coaction (DualTwo.xi 1) ≠ 1 ⊗ₜ DualTwo.xi 1 := by
  intro h
  have h' := congrArg (fun t => Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) DualTwo
    (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) DualTwo) DualTwo.counit t)) h
  simp only [ComoduleAlgebra.dualSteenrod, DualSteenrod.comul_xi, Finset.sum_range_succ,
    Finset.sum_range_zero, map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    DualSteenrod.counit_xi,
    Algebra.TensorProduct.rid_tmul] at h'
  simp [DualTwo.xi, milnorXi] at h'

end

namespace ComoduleAlgebra

section Triv

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The grading of `M` concentrated in degree `0`. -/
def triv : ℤ → Submodule R M := fun n => if n = 0 then ⊤ else ⊥

variable {R M}

/-- Everything has degree `0`. -/
theorem mem_triv_zero (m : M) : m ∈ triv R M 0 := by simp [triv]

/-- Nothing nonzero has nonzero degree. -/
theorem eq_zero_of_mem_triv {n : ℤ} (hn : n ≠ 0) {m : M} (h : m ∈ triv R M n) : m = 0 := by
  simpa [triv, hn] using h

variable (R M) in
/-- The decomposition `M = M_0`. -/
def trivDecompose : M →ₗ[R] ⨁ n, triv R M n :=
  DirectSum.lof R ℤ (fun n => triv R M n) 0 ∘ₗ
    LinearMap.codRestrict (triv R M 0) LinearMap.id fun m => mem_triv_zero m

/-- The decomposition of the grading concentrated in degree `0`. -/
instance trivDecomposition : DirectSum.Decomposition (triv R M) where
  decompose' := trivDecompose R M
  left_inv m := by
    simp [trivDecompose, DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i y =>
      obtain ⟨y, hy⟩ := y
      rcases eq_or_ne i 0 with rfl | hi
      · simp [trivDecompose, DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of]
        rfl
      · obtain rfl := eq_zero_of_mem_triv hi hy
        simp
        exact (map_zero (DirectSum.of (fun n => triv R M n) i)).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- With both gradings in degree `0` the Koszul switch is the plain switch. -/
theorem koszulComm_triv {N P : Type*} [AddCommGroup N] [Module R N] [AddCommGroup P]
    [Module R P] (n : N) (p : P) :
    TensorProduct.koszulComm (triv R N) (triv R P) (n ⊗ₜ p) = p ⊗ₜ n := by
  simp only [TensorProduct.koszulComm, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  change (TensorProduct.congr _ _).symm
    (TensorProduct.gradedComm R (fun i => triv R N i) (fun i => triv R P i)
      (DirectSum.lof R ℤ (fun i => triv R N i) 0 ⟨n, mem_triv_zero n⟩ ⊗ₜ
        DirectSum.lof R ℤ (fun i => triv R P i) 0 ⟨p, mem_triv_zero p⟩)) = _
  rw [TensorProduct.gradedComm_of_tmul_of]
  simp [DirectSum.decomposeLinearEquiv, DirectSum.lof_eq_of]

end Triv

variable {R Γ M : Type*} [CommRing R] [CommRing Γ] [Bialgebra R Γ] [CommRing M] [Algebra R M]

/-- The product of `Γ ⊗ M` is `(φ_Γ ⊗ φ_M) ∘ (id ⊗ γ ⊗ id)` for the trivial gradings. -/
theorem mul_eq_diagonal (u v : Γ ⊗[R] M) :
    u * v = (LinearMap.mul' R M).lTensor Γ ((LinearMap.mul' R Γ).rTensor (M ⊗[R] M)
      (TensorProduct.koszulTensorTensorTensorComm (triv R M) (triv R Γ) (u ⊗ₜ v))) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' => rw [add_mul, hu, hu', add_tmul, map_add, map_add, map_add]
  | tmul a m =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v v' hv hv' => rw [mul_add, hv, hv', tmul_add, map_add, map_add, map_add]
    | tmul b n =>
      simp [TensorProduct.koszulTensorTensorTensorComm, koszulComm_triv]

/-- The grading `triv` vanishes outside degree `0`. -/
theorem eq_zero_of_mem_triv_ne {N : Type*} [AddCommGroup N] [Module R N] {n : ℤ} {x : N}
    (hx : x ∈ triv R N n) (hn : n ≠ 0) : x = 0 :=
  (DirectSum.decompose_of_mem_same (triv R N) (mem_triv_zero x)).symm.trans
    (DirectSum.decompose_of_mem_ne (triv R N) hx hn)

/-- A linear map kills the part of `triv` outside degree `0`. -/
theorem map_eq_zero_of_mem_triv_ne {N P : Type*} [AddCommGroup N] [Module R N] [AddCommGroup P]
    [Module R P] (f : N →ₗ[R] P) {n : ℤ} {x : N} (hx : x ∈ triv R N n) (hn : n ≠ 0) :
    f x = 0 := by
  rw [eq_zero_of_mem_triv_ne hx hn, map_zero]

/-- Every linear map into a tensor product is graded for the trivial gradings. -/
theorem map_mem_iSup_triv {L N P : Type*} [AddCommGroup L] [Module R L] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] (f : L →ₗ[R] N ⊗[R] P) {n : ℤ} {x : L}
    (hx : x ∈ triv R L n) :
    f x ∈ ⨆ (ij : ℤ × ℤ) (_ : ij.1 + ij.2 = n),
      Submodule.map₂ (TensorProduct.mk R N P) (triv R N ij.1) (triv R P ij.2) := by
  by_cases hn : n = 0
  · subst hn
    generalize f x = t
    induction t using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul a b =>
      have h : TensorProduct.mk R N P a b ∈
          Submodule.map₂ (TensorProduct.mk R N P) (triv R N 0) (triv R P 0) :=
        Submodule.apply_mem_map₂ _ (mem_triv_zero a) (mem_triv_zero b)
      refine Submodule.mem_iSup_of_mem ((0 : ℤ), (0 : ℤ)) ?_
      refine Submodule.mem_iSup_of_mem (by simp) ?_
      exact h
    | add s t hs ht => exact Submodule.add_mem _ hs ht
  · rw [eq_zero_of_mem_triv_ne hx hn, map_zero]
    exact Submodule.zero_mem _

/-- An algebra concentrated in degree `0` is graded. -/
instance : GradedAlgebra (triv R M) :=
  { (inferInstance : DirectSum.Decomposition (triv R M)) with
    one_mem := mem_triv_zero 1
    mul_mem := by
      intro i j x y hx hy
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · rw [hi, hj, add_zero]
          exact mem_triv_zero _
        · have h0 : y = 0 := eq_zero_of_mem_triv_ne hy hj
          rw [h0, mul_zero]
          exact Submodule.zero_mem _
      · have h0 : x = 0 := eq_zero_of_mem_triv_ne hx hi
        rw [h0, zero_mul]
        exact Submodule.zero_mem _ }

/-- A coalgebra concentrated in degree `0` is graded. -/
instance : GradedCoalgebra (triv R Γ) := by
  constructor
  all_goals
    intros
    first
      | exact map_mem_iSup_triv Coalgebra.comul (by assumption)
      | apply map_eq_zero_of_mem_triv_ne <;> assumption

/-- Agreement with the library's comodule algebras: for a bialgebra `Γ` and the gradings
concentrated in degree `0`, a `ComoduleAlgebra` over `(Δ, ε) = (comulAlgHom, counitAlgHom)` is
exactly a `LeftComodule R Γ M` satisfying `LeftComodule.IsComoduleAlgebra`. -/
def equivLeftComodule :
    ComoduleAlgebra R (Bialgebra.comulAlgHom R Γ) (Bialgebra.counitAlgHom R Γ) M ≃
      {U : LeftComodule R Γ M // U.IsComoduleAlgebra (triv R Γ) (triv R M)} where
  toFun S := ⟨{ coact := S.coaction.toLinearMap
                coassoc := congrArg AlgHom.toLinearMap S.coassoc
                counit_coact := congrArg AlgHom.toLinearMap S.counit },
    by
      intro n x hx
      exact map_mem_iSup_triv S.coaction.toLinearMap hx,
    fun x y => by
      change S.coaction (x * y) = _
      rw [map_mul, mul_eq_diagonal]
      rfl,
    map_one S.coaction⟩
  invFun U :=
    { coaction := AlgHom.ofLinearMap U.1.coact U.2.3 fun x y => by
        rw [U.2.2 x y, mul_eq_diagonal]
        rfl
      coassoc := AlgHom.toLinearMap_injective U.1.coassoc
      counit := AlgHom.toLinearMap_injective U.1.counit_coact }
  left_inv S := by
    obtain ⟨ψ, h₁, h₂⟩ := S
    rfl
  right_inv U := by
    obtain ⟨⟨π, h₁, h₂⟩, h⟩ := U
    rfl

/-- Under `equivLeftComodule` the coaction is unchanged. -/
theorem equivLeftComodule_coact
    (S : ComoduleAlgebra R (Bialgebra.comulAlgHom R Γ) (Bialgebra.counitAlgHom R Γ) M) :
    (equivLeftComodule S).1.coact = S.coaction.toLinearMap :=
  rfl

end ComoduleAlgebra

namespace Bialgebra.SquaringDiagonal

local notation "𝔽₂" => ZMod 2

variable {Γ : Type u} [Ring Γ] [Bialgebra 𝔽₂ Γ] {C K : ℕ → Type v} [∀ n, AddCommGroup (C n)]
  [∀ n, Module Γ (C n)] [∀ n, Module 𝔽₂ (C n)] [∀ n, IsScalarTower 𝔽₂ Γ (C n)]
  [∀ n, AddCommGroup (K n)] [∀ n, Module Γ (K n)] [∀ n, Module 𝔽₂ (K n)]
  [∀ n, IsScalarTower 𝔽₂ Γ (K n)] {𝒜 : ℕ → Submodule 𝔽₂ Γ} {L M : Type w} [AddCommGroup L]
  [Module 𝔽₂ L] [AddCommGroup M] [Module 𝔽₂ M] {ℒ : ℕ → Submodule 𝔽₂ L}
  {ℳ : ℕ → Submodule 𝔽₂ M} {ρL : Γ →ₐ[𝔽₂] Module.End 𝔽₂ L} {ρM : Γ →ₐ[𝔽₂] Module.End 𝔽₂ M}
  {P : Resolution 𝒜 C L ℒ ρL} {Q : Resolution 𝒜 K M ℳ ρM} {ψ : L →ₗ[𝔽₂] M ⊗[𝔽₂] M}

/-- `Q^j = 0` for `j > t`: it would be `Sq^{t-j}` with `t - j < 0`. -/
theorem q_of_lt (S : SquaringDiagonal P Q ψ) {j t s : ℕ} (x : K s →ₗ[𝔽₂] 𝔽₂) (h : t < j) :
    S.q j t x = 0 :=
  if_neg (by omega)

/-- `Q^j x = 0` when `t - j > s`: `Sq^i` vanishes on `Ext^s` for `i > s`. -/
theorem q_eq_zero_of_lt (S : SquaringDiagonal P Q ψ) {j t s : ℕ} (x : K s →ₗ[𝔽₂] 𝔽₂)
    (h : s < t - j) : S.q j t x = 0 := by
  unfold q
  split_ifs
  · rw [sq, S.support (s - (t - j)) (s + (t - j)) s s (by omega), LinearMap.comp_zero,
      LinearMap.comp_zero]
  · rfl

end Bialgebra.SquaringDiagonal

namespace Bialgebra.SquaringDiagonal

open Bialgebra.SteenrodOperationSanity

/-- `Q^0 = Sq^0` at `t = 0` fixes the unit class `1 ∈ Ext^0_Γ(𝔽₂, 𝔽₂)`: the `j ≤ t` branch is
`Sq^{t-j}`, here at `j = t` (so neither `0` nor the guard `j < t`). -/
theorem q_zero_zero_aug {Γ : Type*} [Ring Γ] [Bialgebra (ZMod 2) Γ]
    [Coalgebra.IsCocomm (ZMod 2) Γ] {𝒜 : ℕ → Submodule (ZMod 2) Γ} {C : ℕ → Type*}
    [∀ n, AddCommGroup (C n)] [∀ n, Module Γ (C n)] [∀ n, Module (ZMod 2) (C n)]
    [∀ n, IsScalarTower (ZMod 2) Γ (C n)] (S : ExtSquaring 𝒜 C) :
    S.diagonal.q 0 0 S.aug = S.aug := by
  rw [q, if_pos le_rfl]
  exact extSquaring_sq_zero_aug S

/-- Value of the `j ≤ t` branch at a witness: for `Γ = 𝔽₂[ℤ]` and the generator
`h ∈ Ext^1_Γ(𝔽₂, 𝔽₂)`, `Q^0 h = Sq^0 h = h` at `t = 0`, and `h ≠ 0`; so `Q^t ≠ 0`. -/
theorem ex_q_zero_zero_h : exSquaring.diagonal.q 0 0 exH = exH ∧ exH ≠ 0 := by
  refine ⟨?_, fun h => ex_h_not_coboundary.2 ⟨0, fun _ _ => by simp, ?_⟩⟩
  · rw [q, if_pos le_rfl]
    exact ex_sq_zero_h
  · rw [h, LinearMap.zero_comp]

end Bialgebra.SquaringDiagonal
