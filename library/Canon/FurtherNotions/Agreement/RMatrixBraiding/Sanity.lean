import Canon.Lemmas.FurtherNotions.Agreement.MatrixBraiding
import Canon.Lemmas.FurtherNotions.Agreement.RankOneValues
import Canon.Lemmas.FurtherNotions.Agreement.RMatrixBraiding
import Canon.Lemmas.QuantumGroup.B2BraidingSeries
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.FurtherNotions.Agreement.RMatrixBraiding
import Canon.QuantumSl2.RMatrix

/-!
# Tests of the flip after the universal R-matrix

* The braiding of two modules of finite dimension and type 1 has the properties by which
  `QuantumGroup.IsRMatrixBraiding` describes it (`isRMatrixBraiding_rMatrixBraiding`).  So it does
  not depend on the reduced word (`rMatrixBraiding_eq`), it is a homomorphism of representations
  (`isRepHom_rMatrixBraiding`), and its values on the tensors with a highest weight vector are known
  (`rMatrixBraiding_tmul_of_E_smul_eq_zero`).
* The universal R-matrix carries the coproduct to the opposite one (`universalRMatrix_mul_comul`).
* `QuantumGroup.braiding`, for the opposite coproduct, is its matrix after an exchange of the
  factors (`braiding_eq_toMatrix`).
* For quantum `sl₂` the universal R-matrix is given by the formula of Etingof et al.
  (`universalRMatrix_slTwo`), and its matrix is `QuantumSl2.WeightModuleB.rMatrix`
  (`toMatrix_universalRMatrix_slTwo`).
* Values: the two-dimensional module in rank one, for any symmetrizer (`rMatrixBraiding_two`), where
  the flip is not the braiding (`rMatrixBraiding_ne_comm`); the three-dimensional module of quantum
  `sl₂` (`rMatrixBraiding_three`); the spin module of type `B₂` (`rMatrixBraiding_typeB2`).
-/

noncomputable section

namespace FurtherNotions.RMatrixBraidingSanity

open scoped Kronecker TensorProduct

open QuantumGroup RMatrixBraiding

section General

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {s : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  (w : {w : List I // C.IsLongestWord w}) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1)
  (hV : IsTypeOne (s ^ C.index) (RootDatum.rootLattice C) V)
  (hW : IsTypeOne (s ^ C.index) (RootDatum.rootLattice C) W)

include hs hV hW

section properties

variable [FiniteDimensional k V] [FiniteDimensional k W] (h2 : (2 : k) ≠ 0)

include h2

/-- **Link with `QuantumGroup.IsRMatrixBraiding`**, which describes the braiding of two modules by
its properties. -/
theorem isRMatrixBraiding_rMatrixBraiding : IsRMatrixBraiding C s (rMatrixBraiding C s V W w) :=
  (isRMatrixBraiding_iff_eq_rMatrixBraiding w hs h2 hV hW).2 rfl

/-- The braiding does not depend on the reduced word. -/
theorem rMatrixBraiding_eq (w' : {w : List I // C.IsLongestWord w}) :
    rMatrixBraiding C s V W w = rMatrixBraiding C s V W w' :=
  (isRMatrixBraiding_iff_eq_rMatrixBraiding w' hs h2 hV hW).1
    (isRMatrixBraiding_rMatrixBraiding w hs hV hW h2)

/-- The braiding is a homomorphism from the tensor product of the representations `V` and `W` of the
Hopf algebra to that of `W` and `V`. -/
theorem isRepHom_rMatrixBraiding :
    Hopf.IsRepHom (Hopf.tensorRep (action C s V) (action C s W))
      (Hopf.tensorRep (action C s W) (action C s V)) (rMatrixBraiding C s V W w) :=
  (isRMatrixBraiding_rMatrixBraiding w hs hV hW h2).2.2.2.2.1

/-- **The law of an R-matrix.**  The operator `R` carries the coproduct `Δ` to the opposite one:
`R Δ(u) = Δᵒᵖ(u) R` on the tensor product of the two modules. -/
theorem universalRMatrix_mul_comul (u : Uq k (s ^ C.index) (RootDatum.rootLattice C)) :
    universalRMatrix C s V W w *
        Hopf.extTensorRep (action C s V) (action C s W) (Coalgebra.comul (R := k) u) =
      Hopf.extTensorRep (action C s V) (action C s W)
          (TensorProduct.comm k _ _ (Coalgebra.comul (R := k) u)) *
        universalRMatrix C s V W w := by
  have key (x : Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C)) (z : V ⊗[k] W) :
      TensorProduct.comm k V W (Hopf.extTensorRep (action C s V) (action C s W)
        (TensorProduct.comm k _ _ x) z) =
      Hopf.extTensorRep (action C s W) (action C s V) x (TensorProduct.comm k V W z) := by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul a b => induction z with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul v w => simp
  refine LinearMap.ext fun z => (TensorProduct.comm k V W).injective ?_
  exact (LinearMap.congr_fun (isRepHom_rMatrixBraiding w hs hV hW h2 u) z).trans (key _ _).symm

/-- The value on `a ⊗ b`, for a vector `a` of weight `x` that is killed by every `E_i` and a vector
`b` of weight `y`, is `q ^ (x, y) b ⊗ a`. -/
theorem rMatrixBraiding_tmul_of_E_smul_eq_zero {x y : I → ℤ} {a : V} {b : W}
    (ha : a ∈ vectors C s V x)
    (hE : ∀ i, Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i • a = 0)
    (hb : b ∈ vectors C s W y) :
    rMatrixBraiding C s V W w (a ⊗ₜ[k] b) =
      ((s ^ C.scaledWeightForm x y : kˣ) : k) • b ⊗ₜ[k] a :=
  (isRMatrixBraiding_rMatrixBraiding w hs hV hW h2).2.2.2.2.2.1 x y a b ha hE hb

end properties

/-- **Link with `QuantumGroup.braiding`**, the matrix of the braiding for the opposite coproduct.
If `ρ` and `ρ'` are the matrices of two modules `V` and `W` in bases, it is the matrix of the
braiding of `W` and `V`, conjugated by the flip. -/
theorem braiding_eq_toMatrix {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (b : Module.Basis ι k V) (b' : Module.Basis ι' k W)
    {ρ : Uq k (s ^ C.index) (RootDatum.rootLattice C) →ₐ[k] Matrix ι ι k}
    (hρ : ∀ u, ρ u = LinearMap.toMatrix b b (action C s V u))
    {ρ' : Uq k (s ^ C.index) (RootDatum.rootLattice C) →ₐ[k] Matrix ι' ι' k}
    (hρ' : ∀ u, ρ' u = LinearMap.toMatrix b' b' (action C s W u)) :
    braiding C s ρ ρ' w = LinearMap.toMatrix (b.tensorProduct b') (b'.tensorProduct b)
      ((TensorProduct.comm k V W).toLinearMap ∘ₗ rMatrixBraiding C s W V w ∘ₗ
        (TensorProduct.comm k V W).toLinearMap) := by
  have hD := C.index_ne_zero w.2.isFiniteType
  have h := toMatrix_universalRMatrix hρ' hρ (index_pow_ne_one hD hs)
    (isInternal_vectors hD hs (iSup_vectors_eq_top_iff.2 hW))
    (isInternal_vectors hD hs (iSup_vectors_eq_top_iff.2 hV)) w
  rw [braiding_of_isLongestWord w.2]
  refine (congrArg (fun X => Matrix.submatrix X id Prod.swap) h).symm.trans ?_
  ext p q
  rw [Matrix.submatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply]
  refine congrArg (fun t => (b'.tensorProduct b).repr t p) ?_
  exact (TensorProduct.comm_comm _ _ _ _).symm

end General

/-- The reduced word of the longest element of the Weyl group of a Cartan datum with one index. -/
abbrev oneLetter (C : CartanDatum Unit) : {w : List Unit // C.IsLongestWord w} :=
  ⟨[()], C.isLongestWord_singleton ()⟩

section SlTwo

open Sl2Braiding (datum index_datum scaledWeightForm_datum)

variable {k : Type*} [Field k] {s : kˣ} {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]
  [Module (Uq k (s ^ datum.index) (RootDatum.rootLattice datum)) V]
  [IsScalarTower k (Uq k (s ^ datum.index) (RootDatum.rootLattice datum)) V]
  [Module (Uq k (s ^ datum.index) (RootDatum.rootLattice datum)) W]
  [IsScalarTower k (Uq k (s ^ datum.index) (RootDatum.rootLattice datum)) W]

/-- **The formula of Etingof et al.**  For quantum `sl₂` at `q = s ^ 2`, where the longest element
of the Weyl group has the reduced word of one letter, the universal R-matrix is
`R₀ ∑ q ^ (n (n - 1) / 2) (q - q⁻¹) ^ n / [n]_q! E ^ n ⊗ F ^ n`, where
`R₀ = ∑ q ^ (x y / 2) 1_x ⊗ 1_y`. -/
theorem universalRMatrix_slTwo :
    universalRMatrix datum s V W (oneLetter datum) =
      (∑ᶠ p : (Unit → ℤ) × (Unit → ℤ), ((s ^ (p.1 () * p.2 ()) : kˣ) : k) •
          TensorProduct.map (weightIdempotent datum s V p.1) (weightIdempotent datum s W p.2)) *
        ∑ᶠ n : ℕ, (((s ^ 2 : kˣ) : k) ^ (n * (n - 1) / 2) *
              (((s ^ 2 : kˣ) : k) - ((s ^ 2)⁻¹ : kˣ)) ^ n / qFactorial (s ^ 2) n) •
          TensorProduct.map
            (Algebra.lsmul k k V
              (Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ n))
            (Algebra.lsmul k k W
              (Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ n)) := by
  simp only [universalRMatrix, scaledWeightForm_datum]
  refine congrArg _ ((rankOne_prod_ofFn fun v n => (v : k) ^ (n * (n - 1) / 2) *
    ((v : k) - (v⁻¹ : kˣ)) ^ n / qFactorial v n).trans ?_)
  rw [show datum.d () = 1 from rfl, pow_one]

/-- **Link with the R-matrix of `QuantumSl2.WeightModuleB`.**  If `V` and `W` have bases of weight
vectors in which `E` and `F` act by the matrices of the weight modules `X` and `Y`, the matrix of
the operator `R` is `QuantumSl2.WeightModuleB.rMatrix X Y`. -/
theorem toMatrix_universalRMatrix_slTwo (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1)
    (X Y : QuantumSl2.WeightModuleB (s ^ 2)) (b : Module.Basis X.ι k V) (b' : Module.Basis Y.ι k W)
    (hb : ∀ i, b i ∈ vectors datum s V fun _ => X.wt i)
    (hb' : ∀ i, b' i ∈ vectors datum s W fun _ => Y.wt i)
    (hE : LinearMap.toMatrix b b
      (action datum s V (Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) ())) = X.E)
    (hF : LinearMap.toMatrix b' b'
      (action datum s W (Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) ())) = Y.F) :
    LinearMap.toMatrix (b.tensorProduct b') (b.tensorProduct b')
      (universalRMatrix datum s V W (oneLetter datum)) = X.rMatrix Y := by
  have h1 : s ^ datum.index = s ^ 2 := by
    rw [index_datum]
    rfl
  have hD : datum.index ≠ 0 := by rw [index_datum]; exact two_ne_zero
  have : FiniteDimensional k V := .of_basis b
  have : FiniteDimensional k W := .of_basis b'
  have hV : DirectSum.IsInternal (vectors datum s V) :=
    isInternal_vectors hD hs (top_le_iff.1 <| b.span_eq ▸ Submodule.span_le.2
      (Set.range_subset_iff.2 fun i => Submodule.mem_iSup_of_mem _ (hb i)))
  have hW : DirectSum.IsInternal (vectors datum s W) :=
    isInternal_vectors hD hs (top_le_iff.1 <| b'.span_eq ▸ Submodule.span_le.2
      (Set.range_subset_iff.2 fun i => Submodule.mem_iSup_of_mem _ (hb' i)))
  have h := finsum_weightIdempotent hV hW
  simp only [scaledWeightForm_datum] at h
  rw [universalRMatrix_slTwo, h, finsum_smul_map_eq_sum (N := Module.finrank k V) _ _ fun n hn =>
      LinearMap.ext fun v => E_pow_smul_eq_zero_of_le ()
        (E_pow_finrank_smul (Sl2Braiding.sq_pow_ne_one s hs) () v) hn,
    LinearMap.toMatrix_mul, QuantumSl2.WeightModuleB.rMatrix]
  congr 1
  · ext p q
    rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply,
      cartanPart_tmul hV hW (hb q.1) (hb' q.2), ← Module.Basis.tensorProduct_apply, map_smul,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, scaledWeightForm_datum,
      QuantumSl2.WeightModuleB.cartan, Matrix.diagonal_apply]
    by_cases h : q = p
    · simp [h]
    · simp [h, Ne.symm h]
  · have hpow (A : Matrix X.ι X.ι k) (B : Matrix Y.ι Y.ι k) (n : ℕ) :
        (A ⊗ₖ B) ^ n = (A ^ n) ⊗ₖ (B ^ n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ (A ⊗ₖ B), pow_succ A, pow_succ B, ih, Matrix.mul_kronecker_mul]
    rw [map_sum, QuantumSl2.WeightModuleB.theta, QuantumSl2.qExp, Module.finrank_eq_card_basis b]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, TensorProduct.toMatrix_map]
    change _ • (LinearMap.toMatrix b b (action datum s V (_ ^ n)) ⊗ₖ
      LinearMap.toMatrix b' b' (action datum s W (_ ^ n))) = _
    rw [map_pow (action datum s V), map_pow (action datum s W), ← LinearMap.toMatrix_pow,
      ← LinearMap.toMatrix_pow, hE, hF, smul_pow, hpow, smul_smul, QuantumSl2.qExpCoeff]
    congr 1
    ring

end SlTwo

section RankOne

variable {C : CartanDatum Unit} {k : Type*} [Field k] {s : kˣ} {V W : Type*} [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]

/-- The values of the braiding in rank one on the tensors of weight vectors, where `v = q ^ d` for
the symmetrizer `d`. -/
theorem rMatrixBraiding_rankOne_tmul [FiniteDimensional k V] [FiniteDimensional k W]
    (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) (hV : DirectSum.IsInternal (vectors C s V))
    (hW : DirectSum.IsInternal (vectors C s W)) {x y : ℤ} {a : V} {b : W} {N : ℕ}
    (ha : a ∈ vectors C s V fun _ => x) (hb : b ∈ vectors C s W fun _ => y)
    (hN : Uq.E k (s ^ C.index) (RootDatum.rootLattice C) () ^ N • a = 0) :
    let v : kˣ := (s ^ 2) ^ C.d ()
    rMatrixBraiding C s V W (oneLetter C) (a ⊗ₜ[k] b) =
      ∑ n ∈ Finset.range N,
        ((v : k) ^ (n * (n - 1) / 2) * ((v : k) - (v⁻¹ : kˣ)) ^ n / qFactorial v n *
          ((s ^ (C.d () * ((x + 2 * n) * (y - 2 * n))) : kˣ) : k)) •
        (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) () ^ n • b) ⊗ₜ[k]
          (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) () ^ n • a) := by
  refine (congrArg (TensorProduct.comm k V W) (rankOne_productFormula_tmul hs hV hW
    (weightIdempotent_eq hV) (weightIdempotent_eq hW) (fun v n => (v : k) ^ (n * (n - 1) / 2) *
      ((v : k) - (v⁻¹ : kˣ)) ^ n / qFactorial v n) ha hb hN)).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun n _ => map_smul _ _ _

end RankOne

section TwoDimensional

open RankOne

variable (C : CartanDatum Unit) {k : Type*} [Field k] (s : kˣ) (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1)

/-- The braiding of the two-dimensional module in rank one with itself, for `q = s ^ 2` and the
symmetrizer `d`: `e₀ ⊗ e₀ ↦ s ^ d e₀ ⊗ e₀`, `e₀ ⊗ e₁ ↦ s ^ (-d) e₁ ⊗ e₀`,
`e₁ ⊗ e₀ ↦ s ^ (-d) (e₀ ⊗ e₁ + (q ^ d - q ^ (-d)) e₁ ⊗ e₀)`, `e₁ ⊗ e₁ ↦ s ^ d e₁ ⊗ e₁`. -/
theorem rMatrixBraiding_two :
    let c := rMatrixBraiding C s (V C s hs) (V C s hs) (oneLetter C)
    let e := e C s hs
    let r : k := (s : k) ^ C.d ()
    c (e 0 ⊗ₜ[k] e 0) = r • e 0 ⊗ₜ[k] e 0 ∧ c (e 0 ⊗ₜ[k] e 1) = r⁻¹ • e 1 ⊗ₜ[k] e 0 ∧
      c (e 1 ⊗ₜ[k] e 0) = r⁻¹ • (e 0 ⊗ₜ[k] e 1 + (r ^ 2 - (r ^ 2)⁻¹) • e 1 ⊗ₜ[k] e 0) ∧
        c (e 1 ⊗ₜ[k] e 1) = r • e 1 ⊗ₜ[k] e 1 := by
  have : FiniteDimensional k (V C s hs) := .of_basis (basis C s hs)
  have h := isInternal C s hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rMatrixBraiding_rankOne_tmul hs h h (e_zero_mem C s hs) (e_zero_mem C s hs) (N := 1)
      (by rw [pow_one, E_smul_e_zero])]
    simp [qFactorial]
  · rw [rMatrixBraiding_rankOne_tmul hs h h (e_zero_mem C s hs) (e_one_mem C s hs) (N := 1)
      (by rw [pow_one, E_smul_e_zero])]
    simp [qFactorial]
  · rw [rMatrixBraiding_rankOne_tmul hs h h (e_one_mem C s hs) (e_zero_mem C s hs) (N := 2)
      (by rw [pow_two, mul_smul, E_smul_e_one, E_smul_e_zero])]
    simp [Finset.sum_range_succ, qFactorial, F_smul_e_zero, E_smul_e_one, smul_smul, mul_comm,
      pow_right_comm (s : k) 2]
  · rw [rMatrixBraiding_rankOne_tmul hs h h (e_one_mem C s hs) (e_one_mem C s hs) (N := 2)
      (by rw [pow_two, mul_smul, E_smul_e_one, E_smul_e_zero])]
    simp [Finset.sum_range_succ, qFactorial, F_smul_e_one, E_smul_e_one]

/-- The flip without the universal R-matrix is not the braiding of the two-dimensional module with
itself. -/
theorem rMatrixBraiding_ne_comm :
    rMatrixBraiding C s (V C s hs) (V C s hs) (oneLetter C) ≠
      (TensorProduct.comm k _ _).toLinearMap := by
  intro h
  have h1 := (rMatrixBraiding_two C s hs).1
  rw [h] at h1
  have h2 := congrArg (((basis C s hs).tensorProduct (basis C s hs)).coord (0, 0)) h1
  simp [← basis_apply] at h2
  refine hs (C.d ()) (C.d_pos _).ne' (Units.ext ?_)
  simpa using h2.symm

end TwoDimensional

section ThreeDimensional

open Sl2Braiding (datum)
open Sl2BraidingThree

variable {k : Type*} [Field k] (s : kˣ) (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1)

/-- The braiding of the three-dimensional module of quantum `sl₂` with itself, where `E ^ 2` and
`F ^ 2` are not zero: `e₂ ⊗ e₀` goes to
`q⁻² e₀ ⊗ e₂ + (q - q⁻¹) e₁ ⊗ e₁ + q⁻¹ (q - q⁻¹) ^ 2 [2]_q e₂ ⊗ e₀`, for `q = s ^ 2`. -/
theorem rMatrixBraiding_three :
    rMatrixBraiding datum s (V s hs) (V s hs) (oneLetter datum) (e s hs 2 ⊗ₜ[k] e s hs 0) =
      ((s : k) ^ 4)⁻¹ • e s hs 0 ⊗ₜ[k] e s hs 2 +
        ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) • e s hs 1 ⊗ₜ[k] e s hs 1 +
        (((s : k) ^ 2)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) ^ 2 *
          ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹)) • e s hs 2 ⊗ₜ[k] e s hs 0 := by
  have : FiniteDimensional k (V s hs) := .of_basis (basis s hs)
  have h := isInternal_three s hs
  rw [rMatrixBraiding_rankOne_tmul hs h h (e_two_mem_weightSpace s hs) (e_zero_mem_weightSpace s hs)
      (N := 3) (by rw [pow_succ, mul_smul, E_smul_e_two, pow_two, mul_smul, E_smul_e_one,
        smul_algebra_smul_comm, E_smul_e_zero, smul_zero])]
  have hF : Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ 2 • e s hs 0 =
      ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) • e s hs 2 := by
    rw [pow_two, mul_smul, F_smul_e_zero, F_smul_e_one]
  have hE : Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ 2 • e s hs 2 =
      ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) • e s hs 0 := by
    rw [pow_two, mul_smul, E_smul_e_two, E_smul_e_one]
  have h2 : qFactorial (s ^ 2) 2 = (s : k) ^ 2 + ((s : k) ^ 2)⁻¹ := by
    simp [qFactorial, Finset.prod_range_succ, one_add_one_eq_two, qInt_two]
  have h0 := Sl2BraidingThree.two_ne_zero s hs
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hE, hF,
    show datum.d () = 1 from rfl, pow_one, h2]
  simp [qFactorial, F_smul_e_zero, E_smul_e_two, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    smul_smul]
  congr 2
  generalize (s : k) ^ 2 + ((s : k) ^ 2)⁻¹ = b at h0
  field_simp

end ThreeDimensional

section B2

open CartanDatum (typeB2)
open B2Braiding

variable {k : Type*} [Field k] (s : kˣ) (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1)

/-- The braiding of the spin module of type `B₂`, of dimension four, with itself.  All its values
are in `B2Braiding.braid_tmul`. -/
theorem rMatrixBraiding_typeB2 (h2 : (2 : k) ≠ 0)
    (w : {w : List (Fin 2) // typeB2.IsLongestWord w}) :
    rMatrixBraiding typeB2 s (V s hs) (V s hs) w = braid s hs := by
  have : FiniteDimensional k (V s hs) := .of_basis (basis s hs)
  have hV : ⨆ x, vectors typeB2 s (V s hs) x = ⊤ := by
    rw [eq_top_iff, ← span_range_e s hs, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_iSup_of_mem (wt j) (e_mem_weightSpace j)
  have hV' := iSup_vectors_eq_top_iff.1 hV
  refine ((isRMatrixBraiding_iff_eq_rMatrixBraiding w hs h2 hV' hV').1
    ⟨typeB2.index_ne_zero w.2.isFiniteType, hs,
      RMatrixOperator.span_singular_eq_top h2 w.2.isFiniteType hs hV', hV,
      (isRepHom_tensorRep_iff typeB2 s _).2
        ⟨braid_comp_E s hs, braid_comp_F s hs, braid_comp_K s hs⟩,
      braid_highest s hs, fun i x y v w N hv hH hN hw => ?_⟩).symm
  rw [map_sum]
  refine (braid_series s hs i x y v w N hv hH hN hw).trans (Finset.sum_congr rfl fun n _ => ?_)
  rw [map_smul, TensorProduct.comm_tmul]
  rfl

/-- One value, along the reduced word of four letters: with `q = s ^ 2` the tensor `e₂ ⊗ e₁` goes to
`q⁻¹ e₁ ⊗ e₂ + q⁻¹ (q² - q⁻²) e₂ ⊗ e₁ - q⁻³ (q - q⁻¹) e₃ ⊗ e₀`. -/
theorem rMatrixBraiding_typeB2_tmul (h2 : (2 : k) ≠ 0) :
    rMatrixBraiding typeB2 s (V s hs) (V s hs) ⟨[0, 1, 0, 1], CartanDatum.isLongestWord_typeB2⟩
        (e s hs 2 ⊗ₜ[k] e s hs 1) =
      ((s : k) ^ 2)⁻¹ • e s hs 1 ⊗ₜ[k] e s hs 2 +
        (((s : k) ^ 2)⁻¹ * ((s : k) ^ 4 - ((s : k) ^ 4)⁻¹)) • e s hs 2 ⊗ₜ[k] e s hs 1 +
        (-(((s : k) ^ 6)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹))) • e s hs 3 ⊗ₜ[k] e s hs 0 := by
  rw [rMatrixBraiding_typeB2 s hs h2]
  exact braid_tmul s hs 2 1

end B2

end FurtherNotions.RMatrixBraidingSanity

end
