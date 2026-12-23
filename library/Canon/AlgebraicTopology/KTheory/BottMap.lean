import Mathlib.Algebra.Group.Commutator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.Topology.Instances.Matrix

open Matrix Complex
open scoped commutatorElement Real

noncomputable section

namespace Bott

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

local notation "U₂" ι => unitaryGroup (ι ⊕ ι) ℂ
local notation "SU₂" ι => specialUnitaryGroup (ι ⊕ ι) ℂ

/-- The grading `ε = 1 ⊕ (−1)` of `V₂ = V ⊕ V`, `V = ℂ^ι`; its centraliser is `U(V) × U(V)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-bott-map-2. -/
def grading : U₂ ι :=
  ⟨diagonal (Sum.elim 1 (-1)), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1; funext i; rcases i with i | i <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.one_apply, Pi.star_apply, star_neg,
        star_one, mul_neg, mul_one, neg_neg]⟩

/-- `U(V) × U(V) ⊆ U(V ⊕ V)`: the unitaries preserving both summands, i.e. commuting with `ε`.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-bott-map-2. -/
def blockSubgroup : Subgroup (U₂ ι) := Subgroup.centralizer {grading ι}

/-- The stage `U(V₂)/(U(V) × U(V))` of `BU = U/U×U`, with the quotient topology; the coset of `T`
is the subspace `T(V ⊕ 0)`, an `ι`-dimensional subspace of `ℂ^(ι ⊕ ι)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-bott-map-2. -/
abbrev BUStage : Type _ := (U₂ ι) ⧸ blockSubgroup ι

/-- `ν(θ)(z', z'') = (e^{iθ} z', e^{−iθ} z'')` on `V₂`; `ν(0) = 1`, `ν(π) = −1`.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-bott-map-2. -/
def nu (θ : ℝ) : U₂ ι :=
  ⟨diagonal (Sum.elim (fun _ => exp (θ * I)) (fun _ => exp ((-θ : ℝ) * I))), by
    have h (x : ℝ) : exp (x * I) * star (exp (x * I)) = 1 := by
      rw [Complex.star_def, mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; norm_num
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1; funext i; rcases i with i | i; exacts [h θ, h (-θ)]⟩

/-- The commutator `[T, ν(θ)] = T ν(θ) T⁻¹ ν(−θ)`, jointly continuous, in `SU(V₂)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-bott-map-2. -/
def bottCommutator : C((U₂ ι) × ℝ, SU₂ ι) where
  toFun p := ⟨(⁅p.1, nu ι p.2⁆ : U₂ ι), mem_specialUnitaryGroup_iff.2 ⟨SetLike.coe_mem _, by
    have h (S : U₂ ι) : (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ).det * (S⁻¹ : U₂ ι).1.det = 1 := by
      rw [UnitaryGroup.inv_val, ← det_mul, mem_unitaryGroup_iff.1 S.2, det_one]
    simp only [commutatorElement_def, Submonoid.coe_mul, det_mul]
    linear_combination ((nu ι p.2 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ).det * (nu ι p.2)⁻¹.1.det) * h p.1 +
      h (nu ι p.2)⟩⟩
  continuous_toFun := by
    have hν : Continuous (nu ι) := (Continuous.matrix_diagonal (continuous_pi fun i => by
      rcases i with i | i <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop)).subtype_mk _
    refine Continuous.subtype_mk
      (continuous_subtype_val.comp (f := fun p : (U₂ ι) × ℝ => ⁅p.1, nu ι p.2⁆) ?_) _
    simp only [commutatorElement_def]
    exact ((continuous_fst.mul (hν.comp continuous_snd)).mul continuous_fst.inv).mul
      (hν.comp continuous_snd).inv

/-- The Bott loop `β(T)(θ) = [T, ν(θ)]`, `0 ≤ θ ≤ π`, reparametrised by `θ = π t`: a loop at `1`
in `SU(V₂)`, since `ν(0) = 1` and `ν(π) = −1` is central.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-bott-map-2. -/
def bottLoop (T : U₂ ι) : Path (1 : SU₂ ι) 1 where
  toFun t := bottCommutator ι (T, π * t)
  continuous_toFun := by fun_prop
  source' := by
    have h0 : nu ι 0 = 1 := Subtype.ext <| by
      ext i j; rcases i with i | i <;>
        simp only [nu, ofReal_zero, zero_mul, exp_zero, neg_zero, Sum.elim_lam_const_lam_const,
          diagonal_one, one_apply, OneMemClass.coe_one]
    exact Subtype.ext (by
      simp only [bottCommutator, Set.Icc.coe_zero, mul_zero, ContinuousMap.coe_mk, h0,
        commutatorElement_one_right, OneMemClass.coe_one])
  target' := by
    have hπ : (nu ι π : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) = -1 := by
      show diagonal _ = -1; rw [← diagonal_one, diagonal_neg]
      congr 1; funext i; rcases i with i | i <;>
        simp only [exp_pi_mul_I, ofReal_neg, neg_mul, exp_neg, inv_neg, inv_one, Sum.elim_inl,
          Sum.elim_inr]
    have hc : ⁅T, nu ι π⁆ = 1 := commutatorElement_eq_one_iff_commute.2
      (Subtype.ext (by simp only [Submonoid.coe_mul, hπ, mul_neg_one, neg_one_mul]) :
        T * nu ι π = nu ι π * T)
    exact Subtype.ext (by
      simp only [bottCommutator, Set.Icc.coe_one, mul_one, ContinuousMap.coe_mk, hc,
        OneMemClass.coe_one])

/-- The Bott map `β : U(V₂)/(U(V) × U(V)) → Ω SU(V₂)`, `T ↦ β(T)`; well defined since block
unitaries commute with `ν(θ)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-bott-map-2. -/
def bottMap : C(BUStage ι, Path (1 : SU₂ ι) 1) :=
  Topology.IsQuotientMap.lift (f := ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩)
    (QuotientGroup.isQuotientMap_mk (blockSubgroup ι))
    ⟨bottLoop ι, Path.continuous_uncurry_iff.1 (by
      show Continuous fun p : (U₂ ι) × unitInterval => bottCommutator ι (p.1, π * (p.2 : ℝ))
      fun_prop)⟩
    (by
      intro S T h
      obtain ⟨R, hR, rfl⟩ : ∃ R ∈ blockSubgroup ι, T = S * R :=
        ⟨S⁻¹ * T, QuotientGroup.eq.1 h, by group⟩
      have hε := congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 hR)
      have k₁ (x : ℂ) (h : x * -1 = 1 * x) : x = 0 := by linear_combination (-1 / 2 : ℂ) * h
      have k₂ (x : ℂ) (h : x * 1 = -1 * x) : x = 0 := by linear_combination (1 / 2 : ℂ) * h
      have hc (θ : ℝ) : R * nu ι θ = nu ι θ * R := Subtype.ext <| by
        ext i j
        have h := congrFun (congrFun hε i) j
        simp only [Submonoid.coe_mul, grading, nu, mul_diagonal, diagonal_mul] at h ⊢
        rcases i with i | i <;> rcases j with j | j <;>
          simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.neg_apply] at h ⊢ <;>
          first
          | exact mul_comm _ _
          | simp only [k₁ _ h, ofReal_neg, neg_mul, zero_mul, mul_zero]
          | simp only [k₂ _ h, zero_mul, ofReal_neg, neg_mul, mul_zero]
      refine Path.ext (funext fun t => Subtype.ext ?_)
      show (⁅S, nu ι (π * t)⁆ : U₂ ι).1 = (⁅S * R, nu ι (π * t)⁆ : U₂ ι).1
      congr 1
      rw [commutatorElement_def, commutatorElement_def, _root_.mul_inv_rev, mul_assoc S R, hc]
      group)

/-- `(T₁, T₂) ↦ σ (T₁ ⊕ T₂) σ⁻¹`, `σ = id ⊕ γ ⊕ id` exchanging the middle summands of
`V ⊕ V ⊕ V ⊕ V`: a homomorphism `U(V₂) × U(V₂) → U(V₂ ⊕ V₂)`, the product on `BU` before `ξ`.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-h-space-multiplications-on-bu-and-su-used-for-the-bott-map. -/
def blockSum : (U₂ ι) × (U₂ ι) →* U₂ (ι ⊕ ι) where
  toFun p := ⟨reindex (Equiv.sumSumSumComm ι ι ι ι) (Equiv.sumSumSumComm ι ι ι ι)
      (fromBlocks p.1 0 0 p.2), by
    have h1 := mem_unitaryGroup_iff.1 p.1.2; have h2 := mem_unitaryGroup_iff.1 p.2.2
    rw [star_eq_conjTranspose] at h1 h2
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, reindex_apply, conjTranspose_submatrix,
      submatrix_mul_equiv, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp only [h1, conjTranspose_zero, mul_zero, add_zero, zero_mul, h2, zero_add, fromBlocks_one,
      Equiv.sumSumSumComm_symm, submatrix_one_equiv]⟩
  map_one' := Subtype.ext <| by
    simp only [Prod.fst_one, OneMemClass.coe_one, Prod.snd_one, fromBlocks_one, reindex_apply,
      Equiv.sumSumSumComm_symm, submatrix_one_equiv]
  map_mul' p q := Subtype.ext <| by
    simp only [Prod.fst_mul, Submonoid.coe_mul, Prod.snd_mul, reindex_apply,
      Equiv.sumSumSumComm_symm, Submonoid.mk_mul_mk, submatrix_mul_equiv, fromBlocks_multiply,
      mul_zero, add_zero, zero_mul, zero_add]

/-- The H-space product on the stages of `BU`: `(W₁, W₂) ↦ W₁ ⊕ W₂`, the coset of
`σ (T₁ ⊕ T₂) σ⁻¹`; well defined as `blockSum` carries `U(V)² × U(V)²` into `U(V₂) × U(V₂)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-h-space-multiplications-on-bu-and-su-used-for-the-bott-map. -/
def stageMul : C(BUStage ι × BUStage ι, BUStage (ι ⊕ ι)) :=
  Topology.IsQuotientMap.lift (f := ⟨Prod.map QuotientGroup.mk QuotientGroup.mk, by fun_prop⟩)
    (QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk).isQuotientMap
    ⟨fun p => (blockSum ι p : BUStage (ι ⊕ ι)), QuotientGroup.continuous_mk.comp <|
      (((continuous_fst.subtype_val.matrix_fromBlocks continuous_const
        continuous_const continuous_snd.subtype_val).matrix_reindex _ _).subtype_mk
        _ : Continuous fun p : (U₂ ι) × (U₂ ι) => blockSum ι p)⟩
    (by
      rintro ⟨S₁, S₂⟩ ⟨T₁, T₂⟩ h
      simp only [ContinuousMap.coe_mk, Prod.map_apply, Prod.mk.injEq, QuotientGroup.eq] at h
      show ((blockSum ι (S₁, S₂) : U₂ (ι ⊕ ι)) : BUStage (ι ⊕ ι)) = blockSum ι (T₁, T₂)
      have hε : blockSum ι (grading ι, grading ι) = grading (ι ⊕ ι) := Subtype.ext <| by
        show reindex _ _ (fromBlocks (diagonal _) 0 0 (diagonal _)) = diagonal _
        rw [fromBlocks_diagonal, reindex_apply, submatrix_diagonal_equiv]
        congr 1; funext x; rcases x with ((i | i) | (i | i)) <;> rfl
      rw [QuotientGroup.eq, ← map_inv, ← map_mul, blockSubgroup,
        Subgroup.mem_centralizer_singleton_iff, ← hε, ← map_mul, ← map_mul]
      exact congrArg (blockSum ι) (Prod.ext (Subgroup.mem_centralizer_singleton_iff.1 h.1)
        (Subgroup.mem_centralizer_singleton_iff.1 h.2)))

/-- The pointwise product `(ω₁ ω₂)(θ) = ω₁(θ) ω₂(θ)` of loops at `1` in `SU(V₂)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-h-space-multiplications-on-bu-and-su-used-for-the-bott-map. -/
def loopMul : C(Path (1 : SU₂ ι) 1 × Path (1 : SU₂ ι) 1, Path (1 : SU₂ ι) 1) where
  toFun p := (p.1.mul p.2).cast (mul_one 1).symm (mul_one 1).symm
  continuous_toFun := Path.continuous_uncurry_iff.1 <| by
    show Continuous fun q : (Path (1 : SU₂ ι) 1 × Path (1 : SU₂ ι) 1) × unitInterval =>
      q.1.1 q.2 * q.1.2 q.2
    fun_prop

/-- `Ω SU(V₂)` as an H-space under the pointwise product, unit the constant loop (the unit laws
hold on the nose). Not an instance: Mathlib's instance on `Path x x` is concatenation.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-h-space-multiplications-on-bu-and-su-used-for-the-bott-map. -/
@[instance_reducible] def loopHSpace : HSpace (Path (1 : SU₂ ι) 1) where
  hmul := loopMul ι
  e := Path.refl 1
  hmul_e_e := Path.ext <| funext fun t => by
    simp only [loopMul, ContinuousMap.coe_mk, Path.cast_coe, Path.mul_apply, Path.refl_apply,
      mul_one]
  eHmul := by
    rw [show (loopMul ι).comp ((ContinuousMap.const _ (Path.refl 1)).prodMk (.id _)) =
      .id _ from ContinuousMap.ext fun γ => Path.ext <| funext fun t => by
        simp only [loopMul, ContinuousMap.comp_apply, ContinuousMap.prod_eval,
          ContinuousMap.const_apply, ContinuousMap.id_apply, ContinuousMap.coe_mk, Path.cast_coe,
          Path.mul_apply, Path.refl_apply, one_mul]]
    exact .refl _ _
  hmulE := by
    rw [show (loopMul ι).comp ((ContinuousMap.id _).prodMk (.const _ (Path.refl 1))) =
      .id _ from ContinuousMap.ext fun γ => Path.ext <| funext fun t => by
        simp only [loopMul, ContinuousMap.comp_apply, ContinuousMap.prod_eval,
          ContinuousMap.id_apply, ContinuousMap.const_apply, ContinuousMap.coe_mk, Path.cast_coe,
          Path.mul_apply, Path.refl_apply, mul_one]]
    exact .refl _ _

section Stabilisation

variable (κ : Type*) [Fintype κ] [DecidableEq κ]

/-- Stabilisation `U(V₂) → U((V ⊕ W)₂)`, `W = ℂ^κ`: `T ↦ σ (T ⊕ 1) σ⁻¹`, where
`σ = id ⊕ γ ⊕ id` regroups `(V ⊕ V) ⊕ (W ⊕ W)` as `(V ⊕ W) ⊕ (V ⊕ W)`; a continuous
homomorphism, the bonding map `U(2n) → U(2n + 2m)` of the colimit `U`.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-bott-map-2. -/
def unitaryStab : (U₂ ι) →ₜ* U₂ (ι ⊕ κ) where
  toMonoidHom :=
    { toFun T := ⟨reindex (Equiv.sumSumSumComm ι ι κ κ) (Equiv.sumSumSumComm ι ι κ κ)
          (fromBlocks T 0 0 1), by
        have h := mem_unitaryGroup_iff.1 T.2
        rw [star_eq_conjTranspose] at h
        rw [mem_unitaryGroup_iff, star_eq_conjTranspose, reindex_apply, conjTranspose_submatrix,
          submatrix_mul_equiv, fromBlocks_conjTranspose, fromBlocks_multiply]
        simp only [h, conjTranspose_zero, Matrix.mul_zero, add_zero, conjTranspose_one,
          Matrix.mul_one, Matrix.zero_mul, mul_one, zero_add, fromBlocks_one,
          Equiv.sumSumSumComm_symm, submatrix_one_equiv]⟩
      map_one' := Subtype.ext <| by
        simp only [OneMemClass.coe_one, fromBlocks_one, reindex_apply, Equiv.sumSumSumComm_symm,
          submatrix_one_equiv]
      map_mul' S T := Subtype.ext <| by
        simp only [Submonoid.coe_mul, reindex_apply, Equiv.sumSumSumComm_symm,
          Submonoid.mk_mul_mk, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, add_zero,
          Matrix.mul_one, Matrix.zero_mul, mul_one, zero_add] }
  continuous_toFun := continuous_induced_rng.2 <| (continuous_subtype_val.matrix_fromBlocks
    continuous_const continuous_const continuous_const).matrix_reindex _ _

/-- Stabilisation `SU(V₂) → SU((V ⊕ W)₂)`, the restriction of `unitaryStab` (`det (T ⊕ 1) = det T`):
the bonding map `SU(2n) → SU(2n + 2m)` of the colimit `SU`.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-bott-map-2. -/
def specialUnitaryStab : (SU₂ ι) →ₜ* SU₂ (ι ⊕ κ) where
  toMonoidHom :=
    { toFun A := ⟨unitaryStab ι κ ⟨A, (mem_specialUnitaryGroup_iff.1 A.2).1⟩,
        mem_specialUnitaryGroup_iff.2 ⟨SetLike.coe_mem _, by
          show (reindex _ _ (fromBlocks (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) 0 0 1)).det = 1
          rw [det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]
          exact (mem_specialUnitaryGroup_iff.1 A.2).2⟩⟩
      map_one' := Subtype.ext <| by
        show (unitaryStab ι κ 1).1 = 1
        rw [map_one]; rfl
      map_mul' A B := Subtype.ext <| by
        show (unitaryStab ι κ (⟨A, (mem_specialUnitaryGroup_iff.1 A.2).1⟩ *
          ⟨B, (mem_specialUnitaryGroup_iff.1 B.2).1⟩)).1 = _
        rw [map_mul]; rfl }
  continuous_toFun := continuous_induced_rng.2 <| by
    show Continuous fun A : SU₂ ι => (unitaryStab ι κ ⟨A, (mem_specialUnitaryGroup_iff.1 A.2).1⟩).1
    exact continuous_subtype_val.comp <| (unitaryStab ι κ).continuous.comp <|
      continuous_induced_rng.2 continuous_subtype_val

/-- Stabilisation of the stages of `BU`, `W' ↦ W' ⊕ W` (`U(2n)/U(n) × U(n) → U(2n + 2m)/U(n + m) ×
U(n + m)`): the descent of `unitaryStab`, which carries `U(V) × U(V)` into `U(V ⊕ W) × U(V ⊕ W)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-bott-map-2. -/
def stageStab : C(BUStage ι, BUStage (ι ⊕ κ)) :=
  Topology.IsQuotientMap.lift (f := ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩)
    (QuotientGroup.isQuotientMap_mk (blockSubgroup ι))
    ⟨fun T => (unitaryStab ι κ T : BUStage (ι ⊕ κ)),
      QuotientGroup.continuous_mk.comp (unitaryStab ι κ).continuous⟩
    (by
      intro S T h
      show ((unitaryStab ι κ S : U₂ (ι ⊕ κ)) : BUStage (ι ⊕ κ)) = unitaryStab ι κ T
      have hR := Subgroup.mem_centralizer_singleton_iff.1 (QuotientGroup.eq.1 h)
      have hε : (grading (ι ⊕ κ) : Matrix ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ℂ) =
          reindex (Equiv.sumSumSumComm ι ι κ κ) (Equiv.sumSumSumComm ι ι κ κ)
            (fromBlocks (grading ι : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) 0 0 (grading κ)) := by
        show diagonal _ = reindex _ _ (fromBlocks (diagonal _) 0 0 (diagonal _))
        rw [fromBlocks_diagonal, reindex_apply, submatrix_diagonal_equiv]
        congr 1; funext x; rcases x with ((i | i) | (i | i)) <;> rfl
      rw [QuotientGroup.eq, ← map_inv, ← map_mul, blockSubgroup,
        Subgroup.mem_centralizer_singleton_iff]
      generalize S⁻¹ * T = R at hR ⊢
      have hR' := congrArg Subtype.val hR
      rw [Submonoid.coe_mul, Submonoid.coe_mul] at hR'
      refine Subtype.ext ?_
      rw [Submonoid.coe_mul, Submonoid.coe_mul, hε]
      show reindex _ _ (fromBlocks (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) 0 0 1) * _ =
        _ * reindex _ _ (fromBlocks (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) 0 0 1)
      rw [reindex_apply, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv,
        fromBlocks_multiply, fromBlocks_multiply, hR']
      simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, Matrix.one_mul, zero_add,
        Matrix.mul_one])

/-- Stabilisation of loops `Ω SU(V₂) → Ω SU((V ⊕ W)₂)`, `ω ↦ σ (ω ⊕ 1) σ⁻¹` pointwise: the map
`Ω(i)` induced by `specialUnitaryStab`.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-bott-map-2. -/
def loopStab : C(Path (1 : SU₂ ι) 1, Path (1 : SU₂ (ι ⊕ κ)) 1) where
  toFun γ := (γ.map (specialUnitaryStab ι κ).continuous).cast
    (map_one (specialUnitaryStab ι κ)).symm (map_one (specialUnitaryStab ι κ)).symm
  continuous_toFun := Path.continuous_uncurry_iff.1 <| by
    show Continuous fun q : Path (1 : SU₂ ι) 1 × unitInterval => specialUnitaryStab ι κ (q.1 q.2)
    fun_prop

end Stabilisation

section Reindex

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Transport `U(ℂ^(α ⊕ α)) → U(ℂ^(β ⊕ β))` along `e : α ≃ β` applied to both summands: a
continuous isomorphism of unitary groups carrying the grading `1 ⊕ (−1)` to itself.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-h-space-multiplications-on-bu-and-su-used-for-the-bott-map. -/
def unitaryReindex (e : α ≃ β) : (U₂ α) →ₜ* U₂ β where
  toMonoidHom :=
    { toFun T := ⟨reindex (e.sumCongr e) (e.sumCongr e) T, by
        rw [mem_unitaryGroup_iff, star_eq_conjTranspose, reindex_apply, conjTranspose_submatrix,
          submatrix_mul_equiv, ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 T.2,
          submatrix_one_equiv]⟩
      map_one' := Subtype.ext <| by
        simp only [OneMemClass.coe_one, reindex_apply, Equiv.sumCongr_symm, submatrix_one_equiv]
      map_mul' S T := Subtype.ext <| by
        simp only [Submonoid.coe_mul, reindex_apply, Equiv.sumCongr_symm, Submonoid.mk_mul_mk,
          submatrix_mul_equiv] }
  continuous_toFun := continuous_induced_rng.2 <| continuous_subtype_val.matrix_reindex _ _

/-- Transport of the stages of `BU` along `e : α ≃ β`, `W ↦ e(W)`: the descent of
`unitaryReindex e`. It identifies `BUStage ((ι ⊕ ι) ⊕ (κ ⊕ κ))` with `BUStage ((ι ⊕ κ) ⊕ (ι ⊕ κ))`,
the two ways of placing `V₁ ⊕ V₂ ⊕ W ⊕ W`.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-h-space-multiplications-on-bu-and-su-used-for-the-bott-map. -/
def stageReindex (e : α ≃ β) : C(BUStage α, BUStage β) :=
  Topology.IsQuotientMap.lift (f := ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩)
    (QuotientGroup.isQuotientMap_mk (blockSubgroup α))
    ⟨fun T => (unitaryReindex e T : BUStage β),
      QuotientGroup.continuous_mk.comp (unitaryReindex e).continuous⟩
    (by
      intro S T h
      show ((unitaryReindex e S : U₂ β) : BUStage β) = unitaryReindex e T
      have hε : unitaryReindex e (grading α) = grading β := Subtype.ext <| by
        show reindex _ _ (diagonal _) = diagonal _
        rw [reindex_apply, submatrix_diagonal_equiv]
        congr 1; funext x; rcases x with i | i <;> rfl
      rw [QuotientGroup.eq, ← map_inv, ← map_mul, blockSubgroup,
        Subgroup.mem_centralizer_singleton_iff, ← hε, ← map_mul, ← map_mul,
        Subgroup.mem_centralizer_singleton_iff.1 (QuotientGroup.eq.1 h)])

end Reindex

/-- `β` on the coset of `T` is the loop `β(T)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-bott-map-2. -/
@[simp] theorem bottMap_mk (T : U₂ ι) : bottMap ι T = bottLoop ι T := by
  change ((bottMap ι).comp ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩) T = _
  rw [bottMap]; exact DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp _ _ _) T

/-- Stabilisation on the coset of `T` is the coset of `σ (T ⊕ 1) σ⁻¹`.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-bott-map-2. -/
@[simp] theorem stageStab_mk (κ : Type*) [Fintype κ] [DecidableEq κ] (T : U₂ ι) :
    stageStab ι κ T = (unitaryStab ι κ T : BUStage (ι ⊕ κ)) := by
  change ((stageStab ι κ).comp ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩) T = _
  rw [stageStab]; exact DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp _ _ _) T

/-- Transport on the coset of `T` is the coset of the reindexed `T`.
Original citation: May, Ponto, More Concise Algebraic Topology, §21.6.
See more: May, Hopf algebra notes, Ch. 2, §6, after Theorem 6.1.
Catalogue: ht-con-h-space-multiplications-on-bu-and-su-used-for-the-bott-map. -/
@[simp] theorem stageReindex_mk {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (T : U₂ α) :
    stageReindex e T = (unitaryReindex e T : BUStage β) := by
  change ((stageReindex e).comp ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩) T = _
  rw [stageReindex]; exact DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp _ _ _) T

end Bott
