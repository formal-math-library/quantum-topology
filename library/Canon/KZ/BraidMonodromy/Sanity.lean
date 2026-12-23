import Canon.KZ.BraidMonodromy
import Canon.KZ.Monodromy.Sanity
import Canon.Lemmas.KZ.ScalarTransport

/-!
# Tests for the braid group representation of the Knizhnik–Zamolodchikov equations

* `KZ.IsBraidMonodromyRep` is the condition of `KZ.IsMonodromyRep`, and it determines the
  representation.
* The loop of a generator starts at `(0, 1, …, n - 1)` and, on two points, ends with the points
  exchanged; on two points the connection along it is `(t_01 + t_10) / 4` at every time.
* For `ħ = 0` it is the permutation of the tensor factors; on at most one point the only
  condition is on the tensor. On three points, for `ħ = 0`, the representation exists, the
  generator `σ 0` exchanges the first two factors of a pure tensor and `σ 1` the last two.
* The base point may be moved by any map `z ↦ a z + b` of the plane with `a ≠ 0`, on any number
  of points; on two points it may be any pair of distinct points.
* The abelian Lie algebra `ℂ` acting on the line by multiplication, on two and on three points:
  every generator goes to the exchange times `exp (ħ / 2)`.
* The diagonal matrices acting on `ℂ²`, with the tensor `d ⊗ d` for `d = diag(1, -1)`, on three
  points: the representation exists for every `ħ`; each generator multiplies a tensor whose two
  moving factors are `e₀` by `exp (ħ / 2)`; for `ħ = πi` the generator `σ 0` sends
  `e₀ ⊗ e₁ ⊗ e₀` to `-(i / 2) e₁ ⊗ e₀ ⊗ e₀` and `σ 1` sends it to `-(i / 2) e₀ ⊗ e₀ ⊗ e₁`.
* `sl₂` with the Casimir tensor of the trace form acting on `ℂ²`, on two points: the generator
  has the eigenvalue `exp (ħ / 4)` on the symmetric tensors and `-exp (-3 ħ / 4)` on the
  antisymmetric ones; for `ħ = 4` it is not the exchange of the factors.
* The trivial representation on `ℂ² ⊗ ℂ²` is not the representation for `ħ = 0`.
* A tensor that is not symmetric, or not invariant, has no representation.
-/

namespace KZ

namespace BraidMonodromySanity

open scoped TensorProduct

open PiTensorProduct MonodromySanity

section General

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]
  [FiniteDimensional ℂ V]

/-- The loop of a generator is the half-turn path `KZ.halfTurn` of the two points. -/
theorem braidLoop_eq (i : Fin (n - 1)) : braidLoop i = halfTurn i := by
  funext s k
  simp only [braidLoop, halfTurn, Nat.succ_eq_add_one]
  split_ifs <;> ring

/-- The loop of a generator starts at the configuration `(0, 1, …, n - 1)`. -/
theorem braidLoop_zero (i : Fin (n - 1)) (k : Fin n) : braidLoop i 0 k = (k : ℕ) := by
  rw [braidLoop_eq, halfTurn_zero]

/-- On two points the loop of the generator ends with the two points exchanged: the point `0`
is at `1` and the point `1` is at `0`. -/
theorem braidLoop_two_end : braidLoop (n := 2) 0 1 0 = 1 ∧ braidLoop (n := 2) 0 1 1 = 0 := by
  rw [braidLoop_eq]
  exact halfTurn_two_end

omit [FiniteDimensional ℂ V] in
/-- The connection along a path is the operator `KZ.pathOperator` of the equations: the sum over
the ordered pairs `a ≠ b` of `γ_a' / (2πi (γ_a - γ_b))` times `t_ab`. -/
theorem connectionAlong_eq (t : 𝔤 ⊗[ℂ] 𝔤) (γ : ℝ → Fin n → ℂ) (s : ℝ) :
    connectionAlong V t γ s = pathOperator V t γ s := by
  rw [connectionAlong, pathOperator, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [pathCoeff]
  split_ifs with h
  · rw [zero_smul]
  · congr 1
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (γ s a - γ s b) =
      2 * (Real.pi * Complex.I * (γ s a - γ s b)) by ring, div_eq_mul_inv, div_eq_mul_inv,
      mul_inv (2 : ℂ)]
    ring

omit [FiniteDimensional ℂ V] in
/-- On two points the connection along the loop of the generator is `(t_01 + t_10) / 4`, at
every time. -/
theorem connectionAlong_braidLoop_two (t : 𝔤 ⊗[ℂ] 𝔤) (s : ℝ) :
    connectionAlong V t (braidLoop (n := 2) 0) s =
      (1 / 4 : ℂ) • (leg V t 0 1 + leg V t 1 0) := by
  rw [connectionAlong_eq, braidLoop_eq, pathOperator_halfTurn_two]

omit [FiniteDimensional ℂ V] in
/-- The horizontal sections of the connection are the horizontal sections `KZ.IsHorizontal` of
the equations. -/
theorem isParallel_iff (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤) (γ : ℝ → Fin n → ℂ) (G : ℝ → ⨂[ℂ]^n V) :
    IsParallel V ħ t γ G ↔ IsHorizontal V ħ t γ G := by
  simp only [IsParallel, IsHorizontal, connectionAlong_eq]
  exact Iff.rfl

/-- The braid group representation of the equations is the monodromy representation of
`KZ.IsMonodromyRep`: the two conditions are the same. -/
theorem isBraidMonodromyRep_iff (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤)
    (ρ : Braid.BraidGroup n →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) :
    IsBraidMonodromyRep V ħ t n ρ ↔ IsMonodromyRep V ħ t n ρ := by
  simp only [IsBraidMonodromyRep, IsMonodromyRep, isParallel_iff, braidLoop_eq]

/-- The equations determine the representation. -/
theorem isBraidMonodromyRep_unique {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ ρ' : Braid.BraidGroup n →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)}
    (h : IsBraidMonodromyRep V ħ t n ρ) (h' : IsBraidMonodromyRep V ħ t n ρ') : ρ = ρ' :=
  isMonodromyRep_unique ((isBraidMonodromyRep_iff ħ t ρ).1 h)
    ((isBraidMonodromyRep_iff ħ t ρ').1 h')

/-- The tensor of the equations is symmetric and invariant. -/
theorem IsBraidMonodromyRep.isSymmInvariantTensor {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ : Braid.BraidGroup n →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)}
    (h : IsBraidMonodromyRep V ħ t n ρ) : LieAlgebra.IsSymmInvariantTensor ℂ t :=
  h.1

/-- For `ħ = 0` the connection is trivial and the representation is the permutation of the
tensor factors: the generator `σ i` exchanges the factors `i` and `i + 1`. -/
theorem isBraidMonodromyRep_zero_iff (t : 𝔤 ⊗[ℂ] 𝔤)
    (ρ : Braid.BraidGroup n →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) :
    IsBraidMonodromyRep V 0 t n ρ ↔ LieAlgebra.IsSymmInvariantTensor ℂ t ∧
      ∀ i, (ρ (Braid.BraidGroup.σ i)).val = swapLeg V i :=
  (isBraidMonodromyRep_iff 0 t ρ).trans (isMonodromyRep_zero_iff t ρ)

/-- On at most one point the braid group is trivial and the only condition is that the tensor
is symmetric and invariant. -/
theorem isBraidMonodromyRep_iff_of_le_one (hn : n ≤ 1) (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤)
    (ρ : Braid.BraidGroup n →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) :
    IsBraidMonodromyRep V ħ t n ρ ↔ LieAlgebra.IsSymmInvariantTensor ℂ t :=
  (isBraidMonodromyRep_iff ħ t ρ).trans (isMonodromyRep_iff_of_le_one hn ħ t ρ)

/-- Independence of the base point, on two points: the representation is given in the same way
by the parallel transport along the counterclockwise half-turn of any two distinct points `a`
and `b` about their midpoint. -/
theorem isBraidMonodromyRep_two_iff_basePoint {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {a b : ℂ} (hab : a ≠ b)
    (ρ : Braid.BraidGroup 2 →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^2 V)) :
    IsBraidMonodromyRep V ħ t 2 ρ ↔ LieAlgebra.IsSymmInvariantTensor ℂ t ∧
      (∀ v, ∃ G, IsParallel V ħ t
        (fun u : ℝ => ![(a + b) / 2 - (b - a) / 2 * Complex.exp (Real.pi * Complex.I * u),
          (a + b) / 2 + (b - a) / 2 * Complex.exp (Real.pi * Complex.I * u)]) G ∧ G 0 = v) ∧
      ∀ G, IsParallel V ħ t
        (fun u : ℝ => ![(a + b) / 2 - (b - a) / 2 * Complex.exp (Real.pi * Complex.I * u),
          (a + b) / 2 + (b - a) / 2 * Complex.exp (Real.pi * Complex.I * u)]) G →
        (ρ (Braid.BraidGroup.σ 0)).val (G 0) = swapLeg V 0 (G 1) := by
  simp only [isParallel_iff]
  exact (isBraidMonodromyRep_iff ħ t ρ).trans (isMonodromyRep_two_iff_basePoint hab ρ)

/-- The coefficients of the equations along a path do not change when the plane is moved by a
map `z ↦ a z + b` with `a ≠ 0`. -/
private theorem pathCoeff_affine {a : ℂ} (ha : a ≠ 0) (b : ℂ) (γ : ℝ → Fin n → ℂ)
    (p : Fin n × Fin n) (s : ℝ) :
    pathCoeff (fun u k => a * γ u k + b) p s = pathCoeff γ p s := by
  unfold pathCoeff
  split_ifs with h
  · rfl
  · have hd : deriv (fun u => a * γ u p.1 + b) s = a * deriv (fun u => γ u p.1) s := by
      rw [deriv_add_const, deriv_const_mul_field]
    rw [hd, show 2 * (Real.pi : ℂ) * Complex.I * (a * γ s p.1 + b - (a * γ s p.2 + b)) =
      a * (2 * Real.pi * Complex.I * (γ s p.1 - γ s p.2)) by ring, mul_div_mul_left _ _ ha]

omit [FiniteDimensional ℂ V] in
/-- The horizontal sections along a path do not change when the plane is moved by a map
`z ↦ a z + b` with `a ≠ 0`. -/
private theorem isHorizontal_affine_iff {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {a : ℂ} (ha : a ≠ 0) (b : ℂ)
    (γ : ℝ → Fin n → ℂ) (G : ℝ → ⨂[ℂ]^n V) :
    IsHorizontal V ħ t (fun u k => a * γ u k + b) G ↔ IsHorizontal V ħ t γ G := by
  simp only [IsHorizontal, pathOperator, pathCoeff_affine ha]

/-- Independence of the base point, on any number of points, among the configurations of
equally spaced points on a line: the representation is given in the same way when the base
point `(0, 1, …, n - 1)` and the loops of the generators are moved by a map
`z ↦ a z + b` of the plane with `a ≠ 0`, to the points `b, b + a, …, b + (n - 1) a`. -/
theorem isBraidMonodromyRep_iff_basePoint {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤} {a : ℂ} (ha : a ≠ 0) (b : ℂ)
    (ρ : Braid.BraidGroup n →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) :
    IsBraidMonodromyRep V ħ t n ρ ↔ LieAlgebra.IsSymmInvariantTensor ℂ t ∧
      ∀ i : Fin (n - 1),
        (∀ v, ∃ G, IsParallel V ħ t (fun u k => a * braidLoop i u k + b) G ∧ G 0 = v) ∧
          ∀ G, IsParallel V ħ t (fun u k => a * braidLoop i u k + b) G →
            (ρ (Braid.BraidGroup.σ i)).val (G 0) = swapLeg V i (G 1) := by
  simp only [isParallel_iff, isHorizontal_affine_iff ha, braidLoop_eq]
  exact isBraidMonodromyRep_iff ħ t ρ

/-- Three points, `ħ = 0`, any module: the generator `σ 0` exchanges the first two factors of a
pure tensor and the generator `σ 1` the last two. -/
theorem isBraidMonodromyRep_zero_three_tprod {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ : Braid.BraidGroup 3 →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^3 V)}
    (h : IsBraidMonodromyRep V 0 t 3 ρ) (a b c : V) :
    (ρ (Braid.BraidGroup.σ 0)).val (tprod ℂ ![a, b, c]) = tprod ℂ ![b, a, c] ∧
      (ρ (Braid.BraidGroup.σ 1)).val (tprod ℂ ![a, b, c]) = tprod ℂ ![a, c, b] := by
  have h0 := ((isBraidMonodromyRep_zero_iff t ρ).1 h).2
  rw [h0 0, h0 1, swapLeg_tprod (n := 3) 0 0 1 rfl rfl, swapLeg_tprod (n := 3) 1 1 2 rfl rfl]
  constructor <;>
  · congr 1
    funext k
    fin_cases k <;> rfl

/-- Three points, `ħ = 0`, any module and any symmetric invariant tensor: the representation
exists. -/
theorem exists_isBraidMonodromyRep_zero_three {t : 𝔤 ⊗[ℂ] 𝔤}
    (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) :
    ∃ ρ : Braid.BraidGroup 3 →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^3 V),
      IsBraidMonodromyRep V 0 t 3 ρ := by
  refine ⟨Braid.BraidGroup.lift (fun i : Fin (3 - 1) =>
    (⟨swapLeg V i, swapLeg V i, swapLeg_mul_self i, swapLeg_mul_self i⟩ :
      LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^3 V))) (fun i j h => ?_) (fun i j h => ?_), ?_⟩
  · have := j.isLt
    omega
  · obtain rfl : i = 0 := Fin.ext (by have := j.isLt; change i.val = 0; omega)
    obtain rfl : j = 1 := Fin.ext (by have := j.isLt; change j.val = 1; simp at h; omega)
    refine Units.ext ?_
    change swapLeg V 0 * swapLeg V 1 * swapLeg V 0 = swapLeg V 1 * swapLeg V 0 * swapLeg V 1
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply]
    rw [swapLeg_tprod (n := 3) 0 0 1 rfl rfl, swapLeg_tprod (n := 3) 1 1 2 rfl rfl,
      swapLeg_tprod (n := 3) 0 0 1 rfl rfl, swapLeg_tprod (n := 3) 1 1 2 rfl rfl,
      swapLeg_tprod (n := 3) 0 0 1 rfl rfl, swapLeg_tprod (n := 3) 1 1 2 rfl rfl]
    congr 1
    funext k
    fin_cases k <;> rfl
  · rw [isBraidMonodromyRep_zero_iff]
    exact ⟨ht, fun i => by rw [Braid.BraidGroup.lift_σ]⟩

end General

section Scalars

attribute [local instance] LieRing.ofAssociativeRing LieRingModule.ofAssociativeModule
  LieModule.ofAssociativeModule

/-- The abelian Lie algebra `ℂ` with the tensor `1 ⊗ 1`, acting on the line by multiplication,
on two points: the connection along the loop of the generator is half the identity at every
time, so that the horizontal sections are `exp (ħ s / 2) v`. -/
theorem connectionAlong_braidLoop_two_scalars (s : ℝ) :
    connectionAlong (Fin 1 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) (braidLoop (n := 2) 0) s =
      (1 / 2 : ℂ) • 1 := by
  rw [connectionAlong_braidLoop_two, ScalarTransport.leg_scalars, ScalarTransport.leg_scalars,
    ← two_smul ℂ, smul_smul]
  norm_num

/-- The abelian Lie algebra `ℂ` with the tensor `1 ⊗ 1`, acting on the line by multiplication,
on two points: the representation exists for every `ħ`, and it sends the generator to the
exchange of the two factors times `exp (ħ / 2)`. -/
theorem isBraidMonodromyRep_scalars (ħ : ℂ) :
    (∃ ρ : Braid.BraidGroup 2 →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^2 (Fin 1 → ℂ)),
      IsBraidMonodromyRep (Fin 1 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 2 ρ) ∧
    ∀ ρ : Braid.BraidGroup 2 →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^2 (Fin 1 → ℂ)),
      IsBraidMonodromyRep (Fin 1 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 2 ρ →
        (ρ (Braid.BraidGroup.σ 0)).val = Complex.exp (ħ / 2) • swapLeg (Fin 1 → ℂ) 0 := by
  simp only [isBraidMonodromyRep_iff]
  exact isMonodromyRep_scalars ħ

/-- The same Lie algebra and module on three points: the representation exists for every `ħ`,
and it sends both generators to the exchange of two factors times `exp (ħ / 2)`. -/
theorem isBraidMonodromyRep_scalars_three (ħ : ℂ) :
    (∃ ρ : Braid.BraidGroup 3 →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^3 (Fin 1 → ℂ)),
      IsBraidMonodromyRep (Fin 1 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 3 ρ) ∧
    ∀ ρ : Braid.BraidGroup 3 →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^3 (Fin 1 → ℂ)),
      IsBraidMonodromyRep (Fin 1 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 3 ρ →
        ∀ i, (ρ (Braid.BraidGroup.σ i)).val = Complex.exp (ħ / 2) • swapLeg (Fin 1 → ℂ) i := by
  simp only [isBraidMonodromyRep_iff]
  exact isMonodromyRep_scalars_three ħ

/-- The abelian Lie algebra `ℂ` acting on `ℂ²` by multiplication, on three points, for `ħ = 0`:
the representation exists, its generator `σ 0` sends `a ⊗ b ⊗ c` to `b ⊗ a ⊗ c` and its
generator `σ 1` sends it to `a ⊗ c ⊗ b`. -/
theorem isBraidMonodromyRep_zero_three :
    (∃ ρ : Braid.BraidGroup 3 →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^3 (Fin 2 → ℂ)),
      IsBraidMonodromyRep (Fin 2 → ℂ) 0 ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 3 ρ) ∧
    ∀ ρ : Braid.BraidGroup 3 →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^3 (Fin 2 → ℂ)),
      IsBraidMonodromyRep (Fin 2 → ℂ) 0 ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 3 ρ →
        ∀ a b c : Fin 2 → ℂ,
          (ρ (Braid.BraidGroup.σ 0)).val (tprod ℂ ![a, b, c]) = tprod ℂ ![b, a, c] ∧
            (ρ (Braid.BraidGroup.σ 1)).val (tprod ℂ ![a, b, c]) = tprod ℂ ![a, c, b] :=
  ⟨exists_isBraidMonodromyRep_zero_three isSymmInvariantTensor_one_tmul_one,
    fun _ h => isBraidMonodromyRep_zero_three_tprod h⟩

/-- The trivial representation of the braid group on two strands on `ℂ² ⊗ ℂ²` is not the
representation for `ħ = 0`, which exchanges the two factors; here the abelian Lie algebra `ℂ`
acts on `ℂ²` by multiplication and the tensor is `1 ⊗ 1`. -/
theorem not_isBraidMonodromyRep_one :
    ¬ IsBraidMonodromyRep (Fin 2 → ℂ) 0 ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) 2 1 := by
  intro h
  have h1 := ((isBraidMonodromyRep_zero_iff _ _).1 h).2 0
  rw [MonoidHom.one_apply, Units.val_one] at h1
  have h2 := congrArg (fun f : Module.End ℂ (⨂[ℂ]^2 (Fin 2 → ℂ)) =>
    IteratedIntegral.coordProd 2 ![0, 1]
      (f (tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 1 1]))) h1
  simp only [Module.End.one_apply] at h2
  rw [swapLeg_two_apply, IteratedIntegral.coordProd_tprod, IteratedIntegral.coordProd_tprod]
    at h2
  simp [Fin.prod_univ_two] at h2

end Scalars

section DiagonalTensor

attribute [local instance] LieRing.ofAssociativeRing

/-- On the abelian Lie algebra of the diagonal matrices every tensor `d ⊗ d` is symmetric and
invariant. -/
private theorem isSymmInvariantTensor_diagonal :
    LieAlgebra.IsSymmInvariantTensor ℂ ((![1, -1] : Fin 2 → ℂ) ⊗ₜ[ℂ] (![1, -1] : Fin 2 → ℂ)) := by
  refine ⟨TensorProduct.comm_tmul ℂ _ _ _ _, fun x => ?_⟩
  rw [TensorProduct.LieModule.lie_tmul_right, Ring.lie_def, mul_comm, sub_self,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

end DiagonalTensor

section Transfer

attribute [local instance] LieRing.ofAssociativeRing LieRingModule.ofAssociativeModule
  LieModule.ofAssociativeModule

attribute [local instance] chargeLieRingModule chargeLieModule

/-- The diagonal matrix `diag(1, -1)` acts on `ℂ²` as the element `1` of the abelian Lie algebra
`ℂ` acting with the charges `1` and `-1`. -/
private theorem toEnd_diagonal :
    LieModule.toEnd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) ![1, -1] = LieModule.toEnd ℂ ℂ (Fin 2 → ℂ) 1 := by
  refine LinearMap.ext fun v => funext fun k => ?_
  rw [LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply, charge_lie_apply, one_mul]
  rfl

private theorem leg_diagonal {n : ℕ} (a b : Fin n) :
    leg (Fin 2 → ℂ) ((![1, -1] : Fin 2 → ℂ) ⊗ₜ[ℂ] (![1, -1] : Fin 2 → ℂ)) a b =
      leg (Fin 2 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) a b := by
  rw [leg_tmul, leg_tmul, toEnd_diagonal]

/-- The diagonal matrices acting on `ℂ²`, with the tensor `d ⊗ d` for `d = diag(1, -1)`, have
the monodromy representation of the abelian Lie algebra `ℂ` acting on `ℂ²` with the charges `1`
and `-1`, with the tensor `1 ⊗ 1`. -/
private theorem isBraidMonodromyRep_diagonal_iff {n : ℕ} (ħ : ℂ)
    (ρ : Braid.BraidGroup n →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n (Fin 2 → ℂ))) :
    IsBraidMonodromyRep (Fin 2 → ℂ) ħ
        ((![1, -1] : Fin 2 → ℂ) ⊗ₜ[ℂ] (![1, -1] : Fin 2 → ℂ)) n ρ ↔
      IsMonodromyRep (Fin 2 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) n ρ := by
  have hhor : ∀ (γ : ℝ → Fin n → ℂ) (G : ℝ → ⨂[ℂ]^n (Fin 2 → ℂ)),
      IsHorizontal (Fin 2 → ℂ) ħ ((![1, -1] : Fin 2 → ℂ) ⊗ₜ[ℂ] (![1, -1] : Fin 2 → ℂ)) γ G ↔
        IsHorizontal (Fin 2 → ℂ) ħ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) γ G := fun γ G => by
    simp only [IsHorizontal, pathOperator, leg_diagonal]
  rw [isBraidMonodromyRep_iff]
  simp only [IsMonodromyRep, hhor, isSymmInvariantTensor_diagonal,
    isSymmInvariantTensor_one_tmul_one]

end Transfer

section Diagonal

attribute [local instance] LieRing.ofAssociativeRing LieRingModule.ofAssociativeModule
  LieModule.ofAssociativeModule

/-- The tensor `e_{p 0} ⊗ e_{p 1} ⊗ e_{p 2}` of the basis of `(ℂ²)^{⊗3}`. -/
private theorem tensorBasis_three (p : Fin 3 → Fin 2) :
    tensorBasis 3 p = tprod ℂ ![(Pi.single (p 0) 1 : Fin 2 → ℂ), Pi.single (p 1) 1,
      Pi.single (p 2) 1] := by
  rw [tensorBasis_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- `exp (πi (-1 / 2 - 2 log 2 / (2πi))) = -i / 2`. -/
private theorem exp_pi_mul_I_mul :
    Complex.exp (Real.pi * Complex.I *
      ((-1 : ℂ) * 1 / 2 + (Real.log 2 : ℂ) / (2 * Real.pi * Complex.I) * ((-1 - 1) * 1))) =
      -(Complex.I / 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have e3 : (Real.pi : ℂ) * Complex.I *
      ((-1 : ℂ) * 1 / 2 + (Real.log 2 : ℂ) / (2 * Real.pi * Complex.I) * ((-1 - 1) * 1)) =
      -((Real.pi / 2 : ℝ) * Complex.I) + -((Real.log 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [e3, Complex.exp_add, Complex.exp_neg, Complex.exp_neg, ← Complex.ofReal_exp,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  rw [zero_add, one_mul, Complex.inv_I]
  ring

/-- The diagonal matrices `diag(x₀, x₁)`, an abelian Lie algebra, acting on `ℂ²`, with the
tensor `d ⊗ d` for `d = diag(1, -1)`, on three points. The matrix `d` acts on `e₀` by `1` and on
`e₁` by `-1`, so the module is not a scalar one, and the representation exists for every `ħ`. -/
theorem exists_isBraidMonodromyRep_diagonal_three :
    (⁅(![1, -1] : Fin 2 → ℂ), (Pi.single 0 1 : Fin 2 → ℂ)⁆ = Pi.single 0 1 ∧
      ⁅(![1, -1] : Fin 2 → ℂ), (Pi.single 1 1 : Fin 2 → ℂ)⁆ = -Pi.single 1 1) ∧
    ∀ ħ : ℂ, ∃ ρ : Braid.BraidGroup 3 →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^3 (Fin 2 → ℂ)),
      IsBraidMonodromyRep (Fin 2 → ℂ) ħ
        ((![1, -1] : Fin 2 → ℂ) ⊗ₜ[ℂ] (![1, -1] : Fin 2 → ℂ)) 3 ρ := by
  refine ⟨⟨?_, ?_⟩, fun ħ => ?_⟩
  · funext k
    fin_cases k <;> simp [lie_eq_smul]
  · funext k
    fin_cases k <;> simp [lie_eq_smul]
  · obtain ⟨ρ, hρ⟩ := exists_isMonodromyRep_charges ħ
    exact ⟨ρ, (isBraidMonodromyRep_diagonal_iff ħ ρ).2 hρ⟩

/-- In this case, for every `ħ`: the generator `σ 0` multiplies `e₀ ⊗ e₀ ⊗ e₁` by
`exp (ħ / 2)` and the generator `σ 1` multiplies `e₁ ⊗ e₀ ⊗ e₀` by `exp (ħ / 2)`. The tensor
acts on the two moving factors, the factors `0` and `1` for `σ 0` and the factors `1` and `2`
for `σ 1`, as on two points; the terms of the fixed point cancel, the two moving factors
being equal. -/
theorem isBraidMonodromyRep_diagonal_three_apply_same (ħ : ℂ)
    (ρ : Braid.BraidGroup 3 →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^3 (Fin 2 → ℂ)))
    (h : IsBraidMonodromyRep (Fin 2 → ℂ) ħ
      ((![1, -1] : Fin 2 → ℂ) ⊗ₜ[ℂ] (![1, -1] : Fin 2 → ℂ)) 3 ρ) :
    (ρ (Braid.BraidGroup.σ 0)).val
        (tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 0 1, Pi.single 1 1]) =
      Complex.exp (ħ / 2) •
        tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 0 1, Pi.single 1 1] ∧
    (ρ (Braid.BraidGroup.σ 1)).val
        (tprod ℂ ![(Pi.single 1 1 : Fin 2 → ℂ), Pi.single 0 1, Pi.single 0 1]) =
      Complex.exp (ħ / 2) •
        tprod ℂ ![(Pi.single 1 1 : Fin 2 → ℂ), Pi.single 0 1, Pi.single 0 1] := by
  have key := (isMonodromyRep_charges_iff ħ ρ).1 ((isBraidMonodromyRep_diagonal_iff ħ ρ).1 h)
  have k0 := (key ![0, 0, 1]).1
  have k1 := (key ![1, 0, 0]).2
  rw [tensorBasis_three, tensorBasis_three] at k0 k1
  have e0 : ħ * chargeExponent 1 0 2 ![0, 0, 1] = ħ / 2 := by
    simp only [chargeExponent, charge, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have e1 : ħ * chargeExponent 1 2 0 ![1, 0, 0] = ħ / 2 := by
    simp only [chargeExponent, charge, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  rw [e0] at k0
  rw [e1] at k1
  exact ⟨k0, k1⟩

/-- In this case, for `ħ = πi`: the generator `σ 0` sends `e₀ ⊗ e₁ ⊗ e₀` to
`-(i / 2) e₁ ⊗ e₀ ⊗ e₀` and the generator `σ 1` sends it to `-(i / 2) e₀ ⊗ e₀ ⊗ e₁`. Each
generator exchanges its own two factors. On two points the factor is `exp (-πi / 2) = -i`; the
factor `1 / 2` comes from the operators between the moving points and the fixed third point. -/
theorem isBraidMonodromyRep_diagonal_three_apply
    (ρ : Braid.BraidGroup 3 →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^3 (Fin 2 → ℂ)))
    (h : IsBraidMonodromyRep (Fin 2 → ℂ) (Real.pi * Complex.I)
      ((![1, -1] : Fin 2 → ℂ) ⊗ₜ[ℂ] (![1, -1] : Fin 2 → ℂ)) 3 ρ) :
    (ρ (Braid.BraidGroup.σ 0)).val
        (tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 1 1, Pi.single 0 1]) =
      (-(Complex.I / 2)) •
        tprod ℂ ![(Pi.single 1 1 : Fin 2 → ℂ), Pi.single 0 1, Pi.single 0 1] ∧
    (ρ (Braid.BraidGroup.σ 1)).val
        (tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 1 1, Pi.single 0 1]) =
      (-(Complex.I / 2)) •
        tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 0 1, Pi.single 1 1] := by
  have key := (isMonodromyRep_charges_iff _ ρ).1 ((isBraidMonodromyRep_diagonal_iff _ ρ).1 h)
    ![0, 1, 0]
  obtain ⟨k0, k1⟩ := key
  rw [tensorBasis_three, tensorBasis_three] at k0 k1
  have e0 : (Real.pi : ℂ) * Complex.I * chargeExponent 1 0 2 ![0, 1, 0] =
      Real.pi * Complex.I *
        ((-1 : ℂ) * 1 / 2 + (Real.log 2 : ℂ) / (2 * Real.pi * Complex.I) * ((-1 - 1) * 1)) := by
    simp only [chargeExponent, charge, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  have e1 : (Real.pi : ℂ) * Complex.I * chargeExponent 1 2 0 ![0, 1, 0] =
      Real.pi * Complex.I *
        ((-1 : ℂ) * 1 / 2 + (Real.log 2 : ℂ) / (2 * Real.pi * Complex.I) * ((-1 - 1) * 1)) := by
    simp only [chargeExponent, charge, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  rw [e0, exp_pi_mul_I_mul] at k0
  rw [e1, exp_pi_mul_I_mul] at k1
  exact ⟨k0, k1⟩

end Diagonal

section Sl2

open LieAlgebra

/-- `sl₂` with the Casimir tensor of the trace form, acting on `ℂ²`, on two points: the
representation exists for every `ħ`, and its generator has the eigenvalue `exp (ħ / 4)` on the
symmetric tensors and `-exp (-3 ħ / 4)` on the antisymmetric ones. -/
theorem isBraidMonodromyRep_sl2 (ħ : ℂ) :
    (∃ ρ : Braid.BraidGroup 2 →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^2 (Fin 2 → ℂ)),
      IsBraidMonodromyRep (Fin 2 → ℂ) ħ (casimirTensor (sl2TraceForm ℂ)) 2 ρ) ∧
    ∀ ρ : Braid.BraidGroup 2 →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^2 (Fin 2 → ℂ)),
      IsBraidMonodromyRep (Fin 2 → ℂ) ħ (casimirTensor (sl2TraceForm ℂ)) 2 ρ →
        (∀ x, swapLeg (n := 2) (Fin 2 → ℂ) 0 x = x →
          (ρ (Braid.BraidGroup.σ 0)).val x = Complex.exp (ħ / 4) • x) ∧
        ∀ x, swapLeg (n := 2) (Fin 2 → ℂ) 0 x = -x →
          (ρ (Braid.BraidGroup.σ 0)).val x = -(Complex.exp (-(3 * ħ) / 4) • x) := by
  simp only [isBraidMonodromyRep_iff]
  exact isMonodromyRep_sl2 ħ

/-- In this case, for `ħ = 4`, the generator does not go to the exchange of the two factors. -/
theorem isBraidMonodromyRep_sl2_ne_swapLeg
    (ρ : Braid.BraidGroup 2 →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^2 (Fin 2 → ℂ)))
    (h : IsBraidMonodromyRep (Fin 2 → ℂ) 4 (casimirTensor (sl2TraceForm ℂ)) 2 ρ) :
    (ρ (Braid.BraidGroup.σ 0)).val ≠ swapLeg (Fin 2 → ℂ) 0 :=
  isMonodromyRep_sl2_ne_swapLeg ρ ((isBraidMonodromyRep_iff _ _ ρ).1 h)

/-- In `sl₂` the tensor `e ⊗ f` is not symmetric: the equations written with it have no braid
group representation, on any number of points and for any `ħ`. -/
theorem not_isBraidMonodromyRep_sl2_tmul (ħ : ℂ) (n : ℕ)
    (ρ : Braid.BraidGroup n →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n (Fin 2 → ℂ))) :
    ¬ IsBraidMonodromyRep (Fin 2 → ℂ) ħ (sl2E ℂ ⊗ₜ[ℂ] sl2F ℂ) n ρ := fun h =>
  not_isMonodromyRep_sl2_tmul ħ n ρ ((isBraidMonodromyRep_iff _ _ ρ).1 h)

/-- In `sl₂` the tensor `h ⊗ h` is symmetric and not invariant: the equations written with it
have no braid group representation. -/
theorem not_isBraidMonodromyRep_sl2_tmul_self (ħ : ℂ) (n : ℕ)
    (ρ : Braid.BraidGroup n →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n (Fin 2 → ℂ))) :
    ¬ IsBraidMonodromyRep (Fin 2 → ℂ) ħ
      (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ) ⊗ₜ[ℂ]
        SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ)) n ρ := fun h =>
  not_isMonodromyRep_sl2_tmul_self ħ n ρ ((isBraidMonodromyRep_iff _ _ ρ).1 h)

end Sl2

end BraidMonodromySanity

end KZ
