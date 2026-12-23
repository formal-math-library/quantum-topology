/-
Tests for the R-matrix of Rep_q(G) and the inverse square of the twist.
-/
import Canon.ChainFactorization.RMatrix
import Canon.Lemmas.ChainFactorization.CharacterVariety.SLTwoVector
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TransparentRMatrix
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiActionLowest
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiBraiding

/-!
# Tests for the R-matrix

The independence of the choice of the quasi-R-matrix, the values on highest and on lowest weight
vectors, the agreement with the inverse of every braiding that is Lusztig's, the agreement of the
inverse square of the twist with the ribbon structure and its value on lowest weight vectors, the
case of a torus with the balancing of the twist, the trivial R-matrix and twist of the modules that
the small quantum group fixes, and the values on the vector representation of `SL₂` at `q = 4`.
-/

noncomputable section

namespace ChainFactorization.RMatrixTests

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup

universe u

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (D : RibbonDatum G k q)

/-- On a vector of degree `x` and a highest weight vector of degree `y` the R-matrix is
`q^(-B (x, y))`: the second leg of the quasi-R-matrix is in `U⁺`. -/
theorem rMatrix_tmul_highest (V W : FreeLusztigRep G k q) {x y : Λ} {v : V.obj.V} {w : W.obj.V}
    (hv : v ∈ V.obj.weight x) (hw : w ∈ W.obj.weight y)
    (hE : ∀ i n, n ≠ 0 → W.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) w = 0) :
    rMatrix D V W (v ⊗ₜ[k] w) = (((D.bicharacter x y)⁻¹ : kˣ) : k) • (v ⊗ₜ[k] w) := by
  classical
  rw [rMatrix, Module.End.mul_apply, diagonalOperator_tmul _ V W hv hw, map_smul,
    quasiOperator_eq_conj, LinearEquiv.conjAlgEquiv_apply_apply, TensorProduct.comm_symm,
    TensorProduct.comm_tmul, FreeLusztigRep.finsum_flipAction_apply W V isQuasiRMatrix_quasiFamily,
    LusztigRep.finsum_flipAction_tmul_of_forall_E_eq_zero W.obj V.obj
      isQuasiRMatrix_quasiFamily hw hv hE, TensorProduct.comm_tmul]

/-- For a torus the R-matrix is `q^(-B)` on all homogeneous tensors. -/
theorem rMatrix_tmul_torus [IsEmpty I] (V W : FreeLusztigRep G k q) {x y : Λ} {v : V.obj.V}
    {w : W.obj.V} (hv : v ∈ V.obj.weight x) (hw : w ∈ W.obj.weight y) :
    rMatrix D V W (v ⊗ₜ[k] w) = (((D.bicharacter x y)⁻¹ : kˣ) : k) • (v ⊗ₜ[k] w) :=
  rMatrix_tmul_highest D V W hv hw fun i => isEmptyElim i

/-- The exchanged R-matrix on a homogeneous tensor whose first factor is a highest weight
vector. -/
theorem rMatrixOp_tmul_highest (V W : FreeLusztigRep G k q) {x y : Λ} {v : V.obj.V} {w : W.obj.V}
    (hv : v ∈ V.obj.weight x) (hw : w ∈ W.obj.weight y)
    (hE : ∀ i n, n ≠ 0 → V.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) :
    rMatrixOp D V W (v ⊗ₜ[k] w) = (((D.bicharacter y x)⁻¹ : kˣ) : k) • (v ⊗ₜ[k] w) := by
  simp [rMatrixOp, rMatrix_tmul_highest D W V hw hv hE]

/-- `rMatrixOpInv` is the inverse of `rMatrixOp`. -/
theorem rMatrixOp_mul_rMatrixOpInv (V W : FreeLusztigRep G k q) :
    rMatrixOp D V W * rMatrixOpInv D V W = 1 ∧ rMatrixOpInv D V W * rMatrixOp D V W = 1 := by
  constructor <;> refine LinearMap.ext fun t => ?_ <;>
    simp [rMatrixOp, rMatrixOpInv, ← Module.End.mul_apply (rMatrix D W V),
      ← Module.End.mul_apply (rMatrixInv D W V)]

/-- The exchange of the factors after `R` on `W ⊗ V` has the values of the inverse of Lusztig's
braiding of `q^B`. -/
theorem isLusztigBraidingInvAt_comm_comp_rMatrix (V W : FreeLusztigRep G k q) :
    LusztigRep.IsLusztigBraidingInvAt D (quasiFamily G q) V.obj W.obj
      ((TensorProduct.comm k W.obj.V V.obj.V).toLinearMap ∘ₗ rMatrix D W V) := by
  intro x y v w hv hw
  change TensorProduct.comm k W.obj.V V.obj.V
    (quasiOperator W V (diagonalOperator _ W V (w ⊗ₜ[k] v))) = _
  rw [diagonalOperator_tmul _ W V hw hv, map_smul, map_smul, quasiOperator_eq_conj,
    LinearEquiv.conjAlgEquiv_apply_apply, TensorProduct.comm_comm, TensorProduct.comm_symm,
    TensorProduct.comm_tmul,
    FreeLusztigRep.finsum_flipAction_apply V W isQuasiRMatrix_quasiFamily]
  congr 3
  exact congrArg (D.qRoot ^ ·) (D.form_symm y x)

/-- The R-matrix followed by the exchange of the factors is the inverse of every braiding of
`Rep_q(G)` that is Lusztig's braiding of `q^B`; so it is a morphism of `Rep_q(G)` and a
braiding. -/
theorem comm_comp_rMatrix [BraidedCategory (FreeLusztigRep G k q)]
    (h : FreeLusztigRep.IsLusztigBraiding D) (V W : FreeLusztigRep G k q) :
    (TensorProduct.comm k V.obj.V W.obj.V).toLinearMap ∘ₗ rMatrix D V W =
      (β_ W V).inv.hom.1 := by
  classical
  obtain ⟨Θ, hΘ, h⟩ := h
  obtain rfl := hΘ.eq G.isFiniteType isQuasiRMatrix_quasiFamily
  exact (isLusztigBraidingInvAt_comm_comp_rMatrix D W V).eq (h W V)

/-- The value of the Drinfeld operator: `f (d v) = ev (R (v ⊗ f))`. -/
theorem apply_drinfeldOperator (V : FreeLusztigRep G k q) (v : V.obj.V)
    (f : Module.Dual k V.obj.V) :
    f (drinfeldOperator D V v) = contractLeft k V.obj.V
      (TensorProduct.comm k V.obj.V (Module.Dual k V.obj.V)
        (rMatrix D V ⟨V.obj.dual, by
          haveI : Module.Finite k V.obj.V := V.property.1
          haveI : Module.Free k V.obj.V := V.property.2
          exact ⟨Module.dual_finite, Module.dual_free⟩⟩ (v ⊗ₜ[k] f))) := by
  haveI : Module.Finite k V.obj.V := V.property.1
  haveI : Module.Free k V.obj.V := V.property.2
  rw [drinfeldOperator, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact (Module.apply_evalEquiv_symm_apply k V.obj.V f _).trans rfl

/-- A map `θ` that preserves the degrees and followed by the Drinfeld operator is
`± q^B (x, 2ρ)` on degree `x`, as for the twists of a ribbon structure of `φ`, has inverse
square `twistSqInv`. -/
theorem twistSqInv_mul_mul (V : FreeLusztigRep G k q) (θ : Module.End k V.obj.V)
    (hθ : ∀ x, ∀ v ∈ V.obj.weight x, θ v ∈ V.obj.weight x)
    (h : ∀ x, ∀ v ∈ V.obj.weight x, drinfeldOperator D V (θ v) =
      (((-1) ^ (D.parity x).val * D.bicharacter x G.twoRho : kˣ) : k) • v) :
    twistSqInv D V * (θ * θ) = 1 := by
  classical
  refine V.obj.linearMap_ext fun x v hv => ?_
  obtain ⟨S, hS⟩ := V.obj.exists_finset_weight
  have hK : ∀ u ∈ V.obj.weight x, (∑ᶠ y : Λ, (((D.bicharacter y G.twoRho)⁻¹ : kˣ) : k) •
      V.obj.proj y) u = (((D.bicharacter x G.twoRho)⁻¹ : kˣ) : k) • u := by
    intro u hu
    have hsupp : (Function.support fun y : Λ =>
        (((D.bicharacter y G.twoRho)⁻¹ : kˣ) : k) • V.obj.proj y) ⊆ ↑(insert x S) := by
      intro y hy
      by_contra hyS
      refine hy ?_
      dsimp only
      rw [V.obj.linearMap_ext_of_finset (f := V.obj.proj y) (g := 0) hS fun z hz w hw =>
        V.obj.proj_of_mem_of_ne hw fun e => hyS (Finset.mem_insert_of_mem (e ▸ hz)), smul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsupp, LinearMap.sum_apply,
      Finset.sum_eq_single x (fun y _ hy => by
        rw [LinearMap.smul_apply, V.obj.proj_of_mem_of_ne hu hy.symm, smul_zero])
        (fun hx => absurd (Finset.mem_insert_self x S) hx), LinearMap.smul_apply,
      V.obj.proj_of_mem hu]
  simp only [twistSqInv, Module.End.mul_apply, Module.End.one_apply]
  simp only [h x _ (hθ x v hv), map_smul, hK _ (hθ x v hv), h x v hv, hK v hv, ← mul_smul]
  · have hs : (((-1 : kˣ) ^ (D.parity x).val : kˣ) : k) * (((-1 : kˣ) ^ (D.parity x).val : kˣ) :
        k) = 1 := by rw [← Units.val_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow, Units.val_one]
    simp only [Units.val_mul]
    calc _ = ((((-1 : kˣ) ^ (D.parity x).val : kˣ) : k) * (((-1 : kˣ) ^ (D.parity x).val : kˣ) : k) *
          ((((D.bicharacter x G.twoRho) : kˣ) : k) * (((D.bicharacter x G.twoRho)⁻¹ : kˣ) : k)) *
          ((((D.bicharacter x G.twoRho) : kˣ) : k) * (((D.bicharacter x G.twoRho)⁻¹ : kˣ) : k)))
            • v := by congr 1; ring
      _ = v := by simp [← mul_pow]

/-- The twist of every ribbon structure of `φ` for the braiding of the R-matrix has inverse
square `twistSqInv`. -/
theorem twistSqInv_mul_twist [BraidedCategory (FreeLusztigRep G k q)]
    (h : ∀ V W : FreeLusztigRep G k q, (β_ V W).hom.hom.1 =
      (TensorProduct.comm k V.obj.V W.obj.V).toLinearMap ∘ₗ rMatrix D V W) {θ : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 _}
    (hθ : FreeLusztigRep.IsDrinfeldTwist D θ) (V : FreeLusztigRep G k q) :
    ∀ t : Module.End k V.obj.V, t = (θ.hom.app V).hom.1 → twistSqInv D V * (t * t) = 1 := by
  rintro _ rfl
  haveI : Module.Finite k V.obj.V := V.property.1
  haveI : Module.Free k V.obj.V := V.property.2
  refine twistSqInv_mul_mul D V _ (fun x v hv => (θ.hom.app V).hom.2.2 x v hv)
    fun x v hv => ?_
  refine (Module.evalEquiv k V.obj.V).injective (LinearMap.ext fun f => ?_)
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, apply_drinfeldOperator, map_smul]
  refine Eq.trans ?_ (hθ V x v f hv)
  exact congrArg (fun g => contractLeft k V.obj.V g)
    (LinearMap.congr_fun (h V (Vᘁ : FreeLusztigRep G k q)).symm
      ((θ.hom.app V).hom.1 v ⊗ₜ[k] f))

open Classical in
/-- There is exactly one quasi-R-matrix: the chosen family is every family with the property. -/
theorem quasiFamily_eq {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
      RestrictedUq (RootDatum.rootLattice G.cartan) k q}
    (hΘ : RestrictedUq.IsQuasiRMatrix G.cartan k q Θ) : quasiFamily G q = Θ :=
  isQuasiRMatrix_quasiFamily.eq G.isFiniteType hΘ

open Classical in
/-- The R-matrix is `Θ Π` for every quasi-R-matrix `Θ`: the choice of `Θ` changes nothing. -/
theorem rMatrix_eq_of_isQuasiRMatrix {Θ : (I →₀ ℤ) →
      RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
        RestrictedUq (RootDatum.rootLattice G.cartan) k q}
    (hΘ : RestrictedUq.IsQuasiRMatrix G.cartan k q Θ) (V W : FreeLusztigRep G k q) :
    rMatrix D V W = (∑ᶠ ν, legAction V.obj W.obj (Θ ν)) *
      diagonalOperator (fun x y => (D.bicharacter x y)⁻¹) V W := by
  rw [rMatrix, quasiOperator, quasiFamily_eq hΘ]

/-- On a lowest weight vector of degree `x` and a vector of degree `y` the R-matrix is
`q^(-B (x, y))`: the first leg of the quasi-R-matrix is in `U⁻`. -/
theorem rMatrix_tmul_lowest (V W : FreeLusztigRep G k q) {x y : Λ} {v : V.obj.V} {w : W.obj.V}
    (hv : v ∈ V.obj.weight x) (hw : w ∈ W.obj.weight y)
    (hF : ∀ i n, n ≠ 0 → V.obj.ρ (RestrictedUq.F G.latticeDatum k q i n) v = 0) :
    rMatrix D V W (v ⊗ₜ[k] w) = (((D.bicharacter x y)⁻¹ : kˣ) : k) • (v ⊗ₜ[k] w) := by
  classical
  rw [rMatrix, Module.End.mul_apply, diagonalOperator_tmul _ V W hv hw, map_smul,
    quasiOperator_eq_conj, LinearEquiv.conjAlgEquiv_apply_apply, TensorProduct.comm_symm,
    TensorProduct.comm_tmul, FreeLusztigRep.finsum_flipAction_apply W V isQuasiRMatrix_quasiFamily,
    LusztigRep.finsum_flipAction_tmul_of_forall_F_apply_eq_zero W.obj V.obj
      isQuasiRMatrix_quasiFamily w hv hF, TensorProduct.comm_tmul]

/-- The Drinfeld operator is `q^B (x, x)` on a lowest weight vector of degree `x`. -/
theorem drinfeldOperator_lowest (V : FreeLusztigRep G k q) {x : Λ} {v : V.obj.V}
    (hv : v ∈ V.obj.weight x)
    (hF : ∀ i n, n ≠ 0 → V.obj.ρ (RestrictedUq.F G.latticeDatum k q i n) v = 0) :
    drinfeldOperator D V v = ((D.bicharacter x x : kˣ) : k) • v := by
  have : Module.Finite k V.obj.V := V.property.1
  have : Module.Free k V.obj.V := V.property.2
  refine (Module.evalEquiv k V.obj.V).injective ?_
  refine LusztigRep.linearMap_ext (V := V.obj.dual) fun y f hf => ?_
  simp only [Module.evalEquiv_apply, map_smul]
  refine (apply_drinfeldOperator D V v f).trans ?_
  rw [rMatrix_tmul_lowest D V _ hv hf hF]
  erw [map_smul, map_smul, TensorProduct.comm_tmul, contractLeft_apply]
  by_cases hy : y + x = 0
  · have e : (D.bicharacter x y)⁻¹ = D.bicharacter x x := by
      rw [eq_neg_of_add_eq_zero_left hy]
      simp [RibbonDatum.bicharacter, zpow_neg]
    rw [e]
    rfl
  · rw [V.obj.apply_eq_zero_of_mem_dualWeight hy hf hv, smul_zero]
    exact ((congrArg (_ * ·)
      (V.obj.apply_eq_zero_of_mem_dualWeight hy hf hv)).trans (mul_zero _)).symm

/-- The twist of the braiding of `rMatrix` is `± q^(-B (x, x - 2ρ))` on a lowest weight vector of
degree `x`, that is `± q^(-(λ, λ + 2ρ))` on a simple object of highest weight `λ`; so
`twistSqInv` is the inverse of its square there. -/
theorem twistSqInv_lowest (V : FreeLusztigRep G k q) {x : Λ} {v : V.obj.V}
    (hv : v ∈ V.obj.weight x)
    (hF : ∀ i n, n ≠ 0 → V.obj.ρ (RestrictedUq.F G.latticeDatum k q i n) v = 0) :
    twistSqInv D V v =
      (((D.bicharacter x (x - G.twoRho)) ^ 2 : kˣ) : k) • v := by
  classical
  obtain ⟨S, hS⟩ := V.obj.exists_finset_weight
  have hK : (∑ᶠ y : Λ, (((D.bicharacter y G.twoRho)⁻¹ : kˣ) : k) • V.obj.proj y) v =
      (((D.bicharacter x G.twoRho)⁻¹ : kˣ) : k) • v := by
    have hsupp : (Function.support fun y : Λ =>
        (((D.bicharacter y G.twoRho)⁻¹ : kˣ) : k) • V.obj.proj y) ⊆ ↑(insert x S) := by
      intro y hy
      by_contra hyS
      refine hy ?_
      dsimp only
      rw [V.obj.linearMap_ext_of_finset (f := V.obj.proj y) (g := 0) hS fun z hz w hw =>
        V.obj.proj_of_mem_of_ne hw fun e => hyS (Finset.mem_insert_of_mem (e ▸ hz)), smul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsupp, LinearMap.sum_apply,
      Finset.sum_eq_single x (fun y _ hy => by
        rw [LinearMap.smul_apply, V.obj.proj_of_mem_of_ne hv hy.symm, smul_zero])
        (fun hx => absurd (Finset.mem_insert_self x S) hx), LinearMap.smul_apply,
      V.obj.proj_of_mem hv]
  have e : D.bicharacter x (x - G.twoRho) =
      D.bicharacter x x * (D.bicharacter x G.twoRho)⁻¹ := by
    simp [RibbonDatum.bicharacter, zpow_sub]
  simp only [twistSqInv, Module.End.mul_apply, drinfeldOperator_lowest D V hv hF, map_smul, hK,
    smul_smul]
  congr 1
  rw [e, sq]
  simp only [Units.val_mul]

/-- For a torus, where `θ` is `± q^(-B (x, x))`, the inverse square is balanced against the double
braiding `R₂₁ R`: on degrees `x`, `y` with sum `z` one has
`θ⁻²(z) (R₂₁ R)² = θ⁻²(x) θ⁻²(y)`. -/
theorem twistSqInv_balanced [IsEmpty I] (V W U : FreeLusztigRep G k q) {x y : Λ} {v : V.obj.V}
    {w : W.obj.V} {u : U.obj.V} (hv : v ∈ V.obj.weight x) (hw : w ∈ W.obj.weight y)
    (hu : u ∈ U.obj.weight (x + y)) :
    ∃ a b c r : k, twistSqInv D V v = a • v ∧ twistSqInv D W w = b • w ∧
      twistSqInv D U u = c • u ∧ rMatrixOp D V W (rMatrix D V W (v ⊗ₜ[k] w)) = r • (v ⊗ₜ[k] w) ∧
      c * (r * r) = a * b := by
  refine ⟨_, _, _, (((D.bicharacter x y)⁻¹ * (D.bicharacter y x)⁻¹ : kˣ) : k),
    twistSqInv_lowest D V hv isEmptyElim, twistSqInv_lowest D W hw isEmptyElim,
    twistSqInv_lowest D U hu isEmptyElim, ?_, ?_⟩
  · rw [rMatrix_tmul_torus D V W hv hw, map_smul,
      rMatrixOp_tmul_highest D V W hv hw isEmptyElim, smul_smul, ← Units.val_mul]
  · simp only [← Units.val_mul]
    congr 1
    simp only [RibbonDatum.bicharacter, ReductiveDatum.twoRho, Finset.univ_eq_empty,
      Finset.sum_empty, sub_zero, map_add, AddMonoidHom.add_apply, ← zpow_add, ← zpow_neg, ← zpow_natCast,
      ← zpow_mul, D.form_symm y x]
    congr 1
    push_cast
    ring

/-- At a root of unity of order `ℓ`, with a root of it of `ℓ`-th power `1` in the braiding, the
R-matrix is the identity as soon as the small quantum group fixes one of the two factors, and the
twist of such a factor has square `1`. These are the modules pulled back along the quantum Frobenius
homomorphism. -/
theorem rMatrix_of_smallInvariants {ζ : ℂˣ} (hζ : G.IsFrobeniusOrder ζ) {E : RibbonDatum G ℂ ζ}
    (hE : E.qRoot ^ orderOf ζ = 1) {V : FreeLusztigRep G ℂ ζ} (hV : V.obj.smallInvariants = ⊤)
    (W : FreeLusztigRep G ℂ ζ) :
    rMatrix E V W = 1 ∧ rMatrix E W V = 1 ∧ twistSqInv E V = 1 :=
  ⟨rMatrix_eq_one_left hζ (RibbonDatum.bicharacter_nsmul_left hE) hV W,
    rMatrix_eq_one_right hζ (RibbonDatum.bicharacter_nsmul_left hE) hV W,
    twistSqInv_eq_one hζ hE hV⟩

section SLTwo

open SLTwoVector

/-- For `SL₂` at `q = 4`, `q^(1/2) = 2`: `R (w ⊗ e₁) = 2^x (w ⊗ e₁ - (q - q⁻¹) F w ⊗ e₀)` for `w` of
degree `x` in any object, so `q^(-B)` is read off the degrees before `Θ` acts. -/
theorem rMatrix_tmul_sl2Vector (W : FreeLusztigRep ReductiveDatum.sl2 ℚ (root ^ 2)) {x : ℤ}
    {w : W.obj.V} (hw : w ∈ W.obj.weight x) :
    rMatrix datum W V (w ⊗ₜ[ℚ] low) = (2 : ℚ) ^ x • (w ⊗ₜ[ℚ] low - (15 / 4 : ℚ) •
      (W.obj.ρ (RestrictedUq.F ReductiveDatum.sl2.latticeDatum ℚ (root ^ 2) 0 1) w ⊗ₜ[ℚ] high)) := by
  rw [rMatrix, Module.End.mul_apply, diagonalOperator_tmul _ W V hw low_mem, map_smul,
    quasiOperator_eq_conj, LinearEquiv.conjAlgEquiv_apply_apply, TensorProduct.comm_symm,
    TensorProduct.comm_tmul, finsum_flipAction_low isQuasiRMatrix_quasiFamily, map_sub, map_smul,
    TensorProduct.comm_tmul, TensorProduct.comm_tmul, Units.val_inv_eq_inv_val, bicharacter_val,
    mul_neg_one, zpow_neg, inv_inv]

/-- For `SL₂` at `q = 4`, `q^(1/2) = 2`: `R (e₀ ⊗ e₁) = 2 (e₀ ⊗ e₁ - (q - q⁻¹) e₁ ⊗ e₀)`. -/
theorem rMatrix_sl2Vector :
    rMatrix datum V V (high ⊗ₜ[ℚ] low) =
      (2 : ℚ) • (high ⊗ₜ[ℚ] low - (15 / 4 : ℚ) • (low ⊗ₜ[ℚ] high)) := by
  rw [rMatrix_tmul_sl2Vector V high_mem, zpow_one]
  exact congrArg (fun u => (2 : ℚ) • (high ⊗ₜ[ℚ] low - (15 / 4 : ℚ) • (u ⊗ₜ[ℚ] high)))
    (LusztigRep.sl2Vector_F_single_zero ℚ (root ^ 2) 0)

/-- For `SL₂` the vector `e₁` is killed by the lowering leg, so that the R-matrix only multiplies
its tensors by a scalar. -/
theorem rMatrix_tmul_low (W : FreeLusztigRep ReductiveDatum.sl2 ℚ (root ^ 2)) {y : ℤ}
    {w : W.obj.V} (hw : w ∈ W.obj.weight y) :
    rMatrix datum V W (low ⊗ₜ[ℚ] w) =
      (((datum.bicharacter (-1) y)⁻¹ : ℚˣ) : ℚ) • (low ⊗ₜ[ℚ] w) := by
  classical
  rw [rMatrix, Module.End.mul_apply, diagonalOperator_tmul _ V W low_mem hw, map_smul,
    quasiOperator_eq_conj, LinearEquiv.conjAlgEquiv_apply_apply, TensorProduct.comm_symm,
    TensorProduct.comm_tmul, FreeLusztigRep.finsum_flipAction_apply W V isQuasiRMatrix_quasiFamily,
    finsum_eq_single _ 0 fun ν hν => flipAction_low isQuasiRMatrix_quasiFamily W.obj w hν,
    isQuasiRMatrix_quasiFamily.zero, map_one, Module.End.one_apply, TensorProduct.comm_tmul]

/-- For `SL₂` at `q = 4` the inverse square of the twist is `q^(3/2)` squared on `e₁`. -/
theorem twistSqInv_sl2Vector : twistSqInv datum V low = (64 : ℚ) • low := by
  classical
  have hd : drinfeldOperator datum V low = (2 : ℚ) • low := by
    have : Module.Finite ℚ V.obj.V := V.property.1
    have : Module.Free ℚ V.obj.V := V.property.2
    refine (Module.evalEquiv ℚ V.obj.V).injective ?_
    refine LusztigRep.linearMap_ext (V := V.obj.dual) fun y f hf => ?_
    simp only [Module.evalEquiv_apply, map_smul]
    refine (apply_drinfeldOperator datum V low f).trans ?_
    rw [rMatrix_tmul_low _ hf]
    erw [map_smul, map_smul, TensorProduct.comm_tmul, contractLeft_apply]
    by_cases hy : y + (-1) = 0
    · rw [show y = 1 by omega, Units.val_inv_eq_inv_val, bicharacter_val]
      norm_num
      rfl
    · rw [V.obj.apply_eq_zero_of_mem_dualWeight hy hf low_mem]
      simp
      exact ((congrArg (_ * ·)
        (V.obj.apply_eq_zero_of_mem_dualWeight hy hf low_mem)).trans (mul_zero _)).symm
  obtain ⟨S, hS⟩ := V.obj.exists_finset_weight
  have hK : (∑ᶠ x : ℤ, (((datum.bicharacter x QuantumGroup.ReductiveDatum.sl2.twoRho)⁻¹ : ℚˣ) : ℚ) • V.obj.proj x) low =
      (4 : ℚ) • low := by
    rw [finsum_eq_sum_of_support_subset _ (s := insert (-1 : ℤ) S) fun y hy => ?_,
      LinearMap.sum_apply, Finset.sum_eq_single (-1 : ℤ)]
    · rw [LinearMap.smul_apply, V.obj.proj_of_mem low_mem, SLTwoVector.twoRho,
        Units.val_inv_eq_inv_val, bicharacter_val]
      norm_num
    · intro y _ hy
      rw [LinearMap.smul_apply, V.obj.proj_of_mem_of_ne low_mem (Ne.symm hy), smul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
    · by_contra hyS
      refine hy ?_
      dsimp only
      rw [V.obj.linearMap_ext_of_finset (f := V.obj.proj y) (g := 0) hS fun z hz w hw =>
        V.obj.proj_of_mem_of_ne hw fun e => hyS (Finset.mem_insert_of_mem (e ▸ hz)), smul_zero]
  simp only [twistSqInv, Module.End.mul_apply, hd, map_smul]
  rw [hK]
  simp only [map_smul, hd]
  rw [hK]
  simp only [smul_smul]
  norm_num

end SLTwo

end ChainFactorization.RMatrixTests

end
