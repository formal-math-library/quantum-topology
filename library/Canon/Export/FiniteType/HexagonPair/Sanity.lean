/-
Tests for hexagon pairs.
-/
import Canon.Export.FiniteType.HexagonPair
import Canon.Hopf.QuasitriangularQuasiHopf.Sanity
import Canon.Hopf.Quasitriangular
import Canon.Lemmas.Hopf.AbelianCocycle
import Canon.Lemmas.Hopf.SweedlerRMatrix
import Canon.Lemmas.FurtherNotions.HexagonPair

/-!
# Tests for `Export.IsHexagonPair`

Links: with `R Δ = Δᵒᵖ R` and the laws of a quasi-Hopf algebra, hexagon pairs give back the
quasitriangular quasi-Hopf algebras of the library, and with `Φ = 1` on a Hopf algebra they give
back its universal R-matrices. The axioms are written out in components. Examples: the function
algebras of the groups of order two and three with non-trivial associators, Sweedler's
non-commutative Hopf algebra, which tells the order of the factors, and enveloping algebras with
the R-matrix `exp (ħ t / 2)` modulo powers of `ħ`. Non-examples: the associator of the group of
order two over the rationals, which admits no `R`, `2 • 1` in place of `R = 1`, and two elements
`R` that satisfy one axiom each.
-/

namespace Export

namespace HexagonPairTest

open scoped TensorProduct

open Hopf

section Components

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- The axioms in components: for `R = ∑ a ⊗ b`, `Φ = ∑ X ⊗ Y ⊗ Z` and `Φ⁻¹ = ∑ X' ⊗ Y' ⊗ Z'` they
are two equations between sums of pure tensors. -/
theorem isHexagonPair_iff_sum {Δ : A →ₐ[k] A ⊗[k] A} {ι κ κ' : Type*} [Fintype ι] [Fintype κ]
    [Fintype κ'] (a b : ι → A) (X Y Z : κ → A) (X' Y' Z' : κ' → A) {Φ : ((A ⊗[k] A) ⊗[k] A)ˣ}
    (hΦ : Φ.val = ∑ j, (X j ⊗ₜ Y j) ⊗ₜ Z j) (hΦ' : Φ⁻¹.val = ∑ l, (X' l ⊗ₜ Y' l) ⊗ₜ Z' l) :
    IsHexagonPair Δ (∑ i, a i ⊗ₜ b i) Φ ↔
      (∑ i, Δ (a i) ⊗ₜ[k] b i = ∑ j', ∑ i', ∑ l, ∑ i, ∑ j,
        ((Y j * a i * X' l * X j') ⊗ₜ[k] (Z j * Z' l * a i' * Y j')) ⊗ₜ[k]
          (X j * b i * Y' l * b i' * Z j')) ∧
      ∑ i, (Algebra.TensorProduct.assoc k k k A A A).symm (a i ⊗ₜ[k] Δ (b i)) =
        ∑ l', ∑ i', ∑ j, ∑ i, ∑ l,
          ((Z' l * a i * Y j * a i' * X' l') ⊗ₜ[k] (X' l * X j * b i' * Y' l')) ⊗ₜ[k]
            (Y' l * b i * Z j * Z' l') :=
  FurtherNotions.HexagonPair.isHexagonPair_iff_sum a b X Y Z X' Y' Z' hΦ hΦ'

end Components

section Link

variable {k : Type*} [CommRing k] (I : Ideal k) {H : Type*} [Ring H]

/-- Link. A quasi-Hopf algebra over `k` with an invertible `R` commuting `Δ` into `Δᵒᵖ` is
quasitriangular in the sense of `Hopf.QuasitriangularQuasiHopfAlgebra` exactly when `(R, Φ)` is
a hexagon pair. -/
theorem quasitriangularQuasiHopf_iff [Algebra k H] [IsHausdorff I H]
    [IsHausdorff I (H ⊗[k] H)] [IsHausdorff I ((H ⊗[k] H) ⊗[k] H)] (Q : QuasiBialgebra k H)
    (hQ : Q.IsQuasiHopf) (R : (H ⊗[k] H)ˣ)
    (hR : ∀ h : H, R.val * Q.comul h =
      (Algebra.TensorProduct.comm k H H).toAlgHom (Q.comul h) * R.val) :
    (∃ T : QuasitriangularQuasiHopfAlgebra I H,
        T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofQuasiBialgebra I Q ∧
        T.rMatrix = Units.map (AdicAlgebra.of I (H ⊗[k] H)).toMonoidHom R) ↔
      IsHexagonPair Q.comul R.val Q.associator := by
  rw [QuasitriangularQuasiHopfAlgebra.exists_ofQuasiBialgebra_iff]
  exact ⟨fun ⟨_, _, h₂, h₃⟩ => ⟨h₂, h₃⟩, fun h => ⟨hQ, hR, h.hexagon_fst, h.hexagon_snd⟩⟩

/-- Link. On a Hopf algebra a universal R-matrix is an invertible `R` with `R Δ = Δᵒᵖ R` that
forms a hexagon pair with the associator `1`. -/
theorem isUniversalRMatrix_iff [HopfAlgebra k H] (R : H ⊗[k] H) :
    IsUniversalRMatrix k R ↔ IsUnit R ∧
      (∀ x : H, R * Coalgebra.comul (R := k) x =
        TensorProduct.comm k H H (Coalgebra.comul (R := k) x) * R) ∧
      IsHexagonPair (Bialgebra.comulAlgHom k H) R 1 := by
  have e₁ : ∀ r : H ⊗[k] H, Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H)
      (AlgHom.id k H) r = (Coalgebra.comul (R := k) (A := H)).rTensor H r := fun _ => rfl
  have e₂ : ∀ r : H ⊗[k] H, comulLast H (Bialgebra.comulAlgHom k H) r =
      (TensorProduct.assoc k H H H).symm ((Coalgebra.comul (R := k) (A := H)).lTensor H r) :=
    fun _ => rfl
  constructor
  · intro h
    refine ⟨h.isUnit, h.mul_comul, ⟨?_, ?_⟩⟩
    · simp only [inv_one, Units.val_one, map_one, one_mul, mul_one, e₁]
      exact h.comul_fst
    · simp only [inv_one, Units.val_one, map_one, one_mul, mul_one, e₂]
      exact h.comul_snd
  · rintro ⟨hu, hc, h₁, h₂⟩
    simp only [inv_one, Units.val_one, map_one, one_mul, mul_one, e₁] at h₁
    simp only [inv_one, Units.val_one, map_one, one_mul, mul_one, e₂] at h₂
    exact ⟨hu, hc, h₁, h₂⟩

end Link

section Function

variable {k : Type*} [CommRing k] {G : Type*} [Fintype G] [DecidableEq G] [Group G]

/-- On the functions on a finite group the pair is given by its values, which satisfy the two
hexagon equations of an abelian 3-cocycle. -/
theorem isHexagonPair_fun_iff (ω : G → G → G → kˣ) (r : G → G → kˣ) :
    IsHexagonPair (FunAlg.comul k (· * · : G → G → G)) (FunAlg.unitTwo r).val
        (FunAlg.unitThree ω) ↔
      (∀ a b c, r (a * b) c = ω c a b * r a c * (ω a c b)⁻¹ * r b c * ω a b c) ∧
      ∀ a b c, r a (b * c) = (ω b c a)⁻¹ * r a c * ω b a c * r a b * (ω a b c)⁻¹ := by
  have h₁ := FunAlg.hexagon_fst_iff (k := k) (· * · : G → G → G) (FunAlg.unitThree ω)
    (FunAlg.unitTwo r)
  have h₂ := FunAlg.hexagon_snd_iff (k := k) (· * · : G → G → G) (FunAlg.unitThree ω)
    (FunAlg.unitTwo r)
  simp only [FunAlg.evalTwo_unitTwo, FunAlg.evalThree_unitThree, FunAlg.evalThree_unitThree_inv,
    ← Units.val_mul, Units.val_inj] at h₁ h₂
  exact ⟨fun h => ⟨h₁.1 h.hexagon_fst, h₂.1 h.hexagon_snd⟩,
    fun h => ⟨h₁.2 h.1, h₂.2 h.2⟩⟩

/-- Example. The group of order two, associator `-1` at `(-1, -1, -1)` and `R(-1, -1) = i`. -/
theorem isHexagonPair_sign {i : kˣ} (hi : i * i = -1) :
    IsHexagonPair (FunAlg.comul k (· * · : ℤˣ → ℤˣ → ℤˣ)) (FunAlg.unitTwo (FunAlg.signBraid i)).val
      (FunAlg.unitThree (FunAlg.signCocycle k)) :=
  (isHexagonPair_fun_iff _ _).2
    ⟨FunAlg.signBraid_hexagon_fst hi, FunAlg.signBraid_hexagon_snd hi⟩

/-- Example. The group of order three with the twist of value `t`, whose associator and `R`
tell the slots apart. -/
theorem isHexagonPair_cocycleThree (t : kˣ) :
    IsHexagonPair (FunAlg.comul k (· * · : Multiplicative (ZMod 3) → _ → _))
      (FunAlg.unitTwo (FunAlg.braidThree t)).val (FunAlg.unitThree (FunAlg.cocycleThree t)) :=
  (isHexagonPair_fun_iff _ _).2
    ⟨FunAlg.braidThree_hexagon_fst t, FunAlg.braidThree_hexagon_snd t⟩

/-- Non-example. Over the rationals the associator of value `-1` on the group of order two has
no invertible hexagon partner: it would need a square root of `-1`. -/
theorem not_isHexagonPair_sign_rat (r : ℤˣ → ℤˣ → ℚˣ) :
    ¬ IsHexagonPair (FunAlg.comul ℚ (· * · : ℤˣ → ℤˣ → ℤˣ)) (FunAlg.unitTwo r).val
      (FunAlg.unitThree (FunAlg.signCocycle ℚ)) := by
  intro h
  have e := congrArg Units.val
    (FunAlg.sq_eq_neg_one_of_hexagon_fst ((isHexagonPair_fun_iff _ _).1 h).1)
  rw [Units.val_mul, Units.val_neg, Units.val_one] at e
  nlinarith [mul_self_nonneg ((r (-1) (-1) : ℚˣ) : ℚ)]

/-- Non-example. With the associator `1` on the trivial group, `R = 2` fails: both axioms ask
`R = R²` there. -/
theorem not_isHexagonPair_two :
    ¬ IsHexagonPair (FunAlg.comul ℚ (· * · : Unit → Unit → Unit))
      (FunAlg.unitTwo fun _ _ => Units.mk0 (2 : ℚ) two_ne_zero).val
      (FunAlg.unitThree fun _ _ _ => 1) := by
  intro h
  have e := (FunAlg.hexagon_fst_iff (k := ℚ) (· * · : Unit → Unit → Unit) _ _).1 h.hexagon_fst
    () () ()
  simp only [FunAlg.evalTwo_unitTwo, FunAlg.evalThree_unitThree,
    FunAlg.evalThree_unitThree_inv] at e
  norm_num at e

/-- Non-example. With the associator `1` on the group of order two, the sign of the second slot is
multiplicative in that slot alone, which is not enough for a hexagon pair. -/
theorem not_isHexagonPair_sign_second_slot :
    ¬ IsHexagonPair (FunAlg.comul ℚ (· * · : ℤˣ → ℤˣ → ℤˣ))
      (FunAlg.unitTwo fun _ b : ℤˣ => if b = -1 then (-1 : ℚˣ) else 1).val
      (FunAlg.unitThree fun _ _ _ : ℤˣ => (1 : ℚˣ)) := by
  intro h
  have e := ((isHexagonPair_fun_iff _ _).1 h).1 1 1 (-1)
  norm_num [Units.ext_iff] at e

/-- Non-example. The sign of the first slot is multiplicative in that slot alone, which is not
enough either. -/
theorem not_isHexagonPair_sign_first_slot :
    ¬ IsHexagonPair (FunAlg.comul ℚ (· * · : ℤˣ → ℤˣ → ℤˣ))
      (FunAlg.unitTwo fun a _ : ℤˣ => if a = -1 then (-1 : ℚˣ) else 1).val
      (FunAlg.unitThree fun _ _ _ : ℤˣ => (1 : ℚˣ)) := by
  intro h
  have e := ((isHexagonPair_fun_iff _ _).1 h).2 (-1) 1 1
  norm_num [Units.ext_iff] at e

end Function

/-- Example. Sweedler's non-commutative Hopf algebra, associator `1` and `R_a`, in which neither
axiom holds with the factors in the other order unless `a = 0`. -/
theorem isHexagonPair_sweedler (a : ℚ) :
    IsHexagonPair (Bialgebra.comulAlgHom ℚ (Sweedler ℚ)) (Sweedler.rMatrix 2⁻¹ a) 1 := by
  have hh : (2 : ℚ) * 2⁻¹ = 1 := by norm_num
  refine ((isUniversalRMatrix_iff _).1 ⟨?_, Sweedler.rMatrix_mul_comul _ a,
    Sweedler.rTensor_comul_rMatrix hh a, Sweedler.lTensor_comul_rMatrix hh a⟩).2.2
  exact ⟨⟨_, _, Sweedler.rMatrix_mul_comm hh a, Sweedler.comm_mul_rMatrix hh a⟩, rfl⟩

section Enveloping

open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [CommRing K] [Algebra ℚ K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {Δ : UniversalEnvelopingAlgebra K L →ₐ[K]
    UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L}

/-- Example. The R-matrix `exp (ħ t / 2)` of an enveloping algebra, for a symmetric invariant
tensor `t`, with the associator `1 + ħ ^ 2 / 24 [t₁₂, t₂₃]`, modulo `ħ ^ 3`. -/
theorem exists_isHexagonPair_enveloping
    (hΔ : ∀ x : L, Δ (ι K x) = ι K x ⊗ₜ 1 + 1 ⊗ₜ ι K x) {ħ : K} (hħ : ħ ^ 3 = 0) {τ : L ⊗[K] L}
    (hs : TensorProduct.comm K L L τ = τ) (hτ : ∀ z : L, ⁅z, τ⁆ = 0) :
    let t := TensorProduct.map (ι K : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L).toLinearMap
      (ι K : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L).toLinearMap τ
    let t₁₂ := t ⊗ₜ[K] (1 : UniversalEnvelopingAlgebra K L)
    let t₂₃ := (Algebra.TensorProduct.assoc K K K _ _ _).symm
      ((1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K] t)
    ∃ Φ : ((UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L) ⊗[K]
        UniversalEnvelopingAlgebra K L)ˣ,
      Φ.val = 1 + (algebraMap ℚ K 24⁻¹ * ħ ^ 2) • (t₁₂ * t₂₃ - t₂₃ * t₁₂) ∧
      IsHexagonPair Δ
        (1 + (algebraMap ℚ K 2⁻¹ * ħ) • t + (algebraMap ℚ K 8⁻¹ * ħ ^ 2) • t ^ 2) Φ := by
  have hc : Δ = hopfAlgebra.comul K L :=
    hopfAlgebra.algHom_ext K L fun x => (hΔ x).trans (hopfAlgebra.comul_ι K L x).symm
  have h₂₃ : ∀ u : UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L,
      FurtherNotions.HexagonPair.slots23 K _ u =
        (Algebra.TensorProduct.assoc K K K _ _ _).symm (1 ⊗ₜ u) := fun u => by
    induction u with
    | zero => rw [map_zero, TensorProduct.tmul_zero, map_zero]
    | tmul a b => rfl
    | add u v h h' => rw [map_add, TensorProduct.tmul_add, map_add, h, h']
  obtain ⟨Φ, h, h'⟩ := FurtherNotions.HexagonPair.exists_isHexagonPair_enveloping hħ hs hτ
  rw [h₂₃] at h
  exact hc ▸ ⟨Φ, h, h'⟩

/-- Example. The Lie algebra of matrices has the symmetric invariant tensor `∑ E_ij ⊗ E_ji`. -/
theorem exists_isHexagonPair_matrix (n : ℕ) {ħ : K} (hħ : ħ ^ 3 = 0) :
    let t := ∑ i : Fin n, ∑ j : Fin n,
      (ι K (Matrix.single i j 1) ⊗ₜ[K] ι K (Matrix.single j i 1) :
        UniversalEnvelopingAlgebra K (Matrix (Fin n) (Fin n) K) ⊗[K]
          UniversalEnvelopingAlgebra K (Matrix (Fin n) (Fin n) K))
    ∃ Δ Φ, (∀ x : Matrix (Fin n) (Fin n) K, Δ (ι K x) = ι K x ⊗ₜ 1 + 1 ⊗ₜ ι K x) ∧
      IsHexagonPair Δ
        (1 + (algebraMap ℚ K 2⁻¹ * ħ) • t + (algebraMap ℚ K 8⁻¹ * ħ ^ 2) • t ^ 2) Φ := by
  intro t
  obtain ⟨Φ, -, h⟩ := exists_isHexagonPair_enveloping
    (hopfAlgebra.comul_ι K (Matrix (Fin n) (Fin n) K)) hħ
    (FurtherNotions.HexagonPair.comm_matrixTensor n) (FurtherNotions.HexagonPair.lie_matrixTensor n)
  refine ⟨_, Φ, hopfAlgebra.comul_ι K (Matrix (Fin n) (Fin n) K), ?_⟩
  simp only [FurtherNotions.HexagonPair.matrixTensor, map_sum, TensorProduct.map_tmul] at h
  exact h

/-- Example. The R-matrix `exp (ħ t / 2)` of a commutative Lie algebra, with the associator `1`,
modulo any power of `ħ`. -/
theorem isHexagonPair_exp_enveloping [IsLieAbelian L]
    (hΔ : ∀ x : L, Δ (ι K x) = ι K x ⊗ₜ 1 + 1 ⊗ₜ ι K x) {n : ℕ} {ħ : K} (hħ : ħ ^ n = 0)
    (τ : L ⊗[K] L) :
    let t := TensorProduct.map (ι K : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L).toLinearMap
      (ι K : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L).toLinearMap τ
    IsHexagonPair Δ (∑ i ∈ Finset.range n, algebraMap ℚ K (i.factorial : ℚ)⁻¹ •
      ((algebraMap ℚ K 2⁻¹ * ħ) • t) ^ i) 1 := by
  have hc : Δ = hopfAlgebra.comul K L :=
    hopfAlgebra.algHom_ext K L fun x => (hΔ x).trans (hopfAlgebra.comul_ι K L x).symm
  exact hc ▸ FurtherNotions.HexagonPair.isHexagonPair_exp_enveloping hħ τ

end Enveloping
end HexagonPairTest

end Export
