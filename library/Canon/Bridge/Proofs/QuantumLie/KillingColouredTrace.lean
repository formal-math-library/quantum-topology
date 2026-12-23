/-
The Killing normalised trace of a braid in one colour per component as a coloured invariant of
Weyl modules.
-/
import Canon.Bridge.Proofs.QuantumLie.KillingColouredBracket
import Canon.Lemmas.QuantumInvariant.DeformedHighestWeight
import Canon.Lemmas.QuantumInvariant.HighestWeightSumExists
import Canon.Lemmas.QuantumInvariant.LatticeBraiding
import Canon.Lemmas.QuantumInvariant.PermTensor

/-!
# The Killing normalised trace in one colour per component

For irreducible representations of a simple Lie algebra of highest weights `-w₀ (G j)`, the trace
of a braid word on a sum of them, with the projection to the colour of its component on every
strand, is the coloured invariant of the closed braid in the Weyl modules of the weights `G j`, at
the exponential parameter of the Killing form.

## Main results

* `QuantumInvariant.exists_conj_latticeSum`: the deformation of the sum is a sum of lattices.
* `QuantumInvariant.trace_permTensor_eq_of_intertwiner`: transport of the trace with projections.
* `QuantumInvariant.isColouredInvariant_colourTrace_of_isLift`: the coloured invariant.
-/

noncomputable section

open scoped Kronecker

namespace QuantumInvariant

attribute [local instance 100] LieRing.ofAssociativeRing

open QuantumGroup IsLinkValue IsKillingWordValue SiteMatrix

local instance charZero_laurentSeries : CharZero (LaurentSeries ℂ) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective

section Transport

variable {K : Type*} [Field K] {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β] {n : ℕ}

omit [DecidableEq α] [DecidableEq β] in
/-- A tensor power passes a product of matrices in the slots when it does so slotwise. -/
theorem tensorPow_mul_permTensor_one (M : Matrix α β K) {z : Fin n → Matrix α α K}
    {z' : Fin n → Matrix β β K} (h : ∀ s, M * z' s = z s * M) :
    (tensorPow n M * permTensor (1 : Equiv.Perm (Fin n)) z' :
      Matrix (Fin n → α) (Fin n → β) K) =
      permTensor (1 : Equiv.Perm (Fin n)) z * tensorPow n M := by
  ext f g
  change (∑ k : Fin n → β, (∏ j, M (f j) (k j)) * ∏ j, z' j (k j) (g j)) =
    ∑ k : Fin n → α, (∏ j, z j (f j) (k j)) * ∏ j, M (k j) (g j)
  simp only [← Finset.prod_mul_distrib]
  exact ((Fintype.prod_sum fun j k => M (f j) k * z' j k (g j)).symm.trans
    (Finset.prod_congr rfl fun j _ => congrFun (congrFun (h j) (f j)) (g j))).trans
    (Fintype.prod_sum fun j k => z j (f j) k * M k (g j))

/-- The trace of a word with a matrix in every slot does not change under an intertwiner. -/
theorem trace_permTensor_eq_of_intertwiner {M : Matrix α β K} {M' : Matrix β α K}
    (h1 : M' * M = 1) (h2 : M * M' = 1) {z : Fin n → Matrix α α K} {z' : Fin n → Matrix β β K}
    (hz : ∀ s, M * z' s = z s * M) {G : Matrix α α K} {G' : Matrix β β K}
    (hG : M * G' = G * M) {c : Matrix (α × α) (α × α) K} {c' : Matrix (β × β) (β × β) K}
    (hc : (M ⊗ₖ M) * c' = c * (M ⊗ₖ M)) (w : List (Fin (n - 1) × Bool)) :
    (permTensor (1 : Equiv.Perm (Fin n)) z * (powOp G * wordOp c w) :
        Matrix (Fin n → α) (Fin n → α) K).trace =
      (permTensor (1 : Equiv.Perm (Fin n)) z' * (powOp G' * wordOp c' w) :
        Matrix (Fin n → β) (Fin n → β) K).trace := by
  have hP : (tensorPow n M' * tensorPow n M : Matrix (Fin n → β) (Fin n → β) K) = 1 := by
    rw [tensorPow_mul, h1, tensorPow_one]
  have hP' : (tensorPow n M * tensorPow n M' : Matrix (Fin n → α) (Fin n → α) K) = 1 := by
    rw [tensorPow_mul, h2, tensorPow_one]
  have hGp : (tensorPow n M * powOp G' : Matrix (Fin n → α) (Fin n → β) K) =
      powOp G * tensorPow n M := by
    change (tensorPow n M * tensorPow n G' : Matrix (Fin n → α) (Fin n → β) K) =
      tensorPow n G * tensorPow n M
    rw [tensorPow_mul, tensorPow_mul, hG]
  refine (trace_eq_of_mul_eq_mul hP hP' ?_).symm
  rw [← Matrix.mul_assoc, tensorPow_mul_permTensor_one M hz, Matrix.mul_assoc,
    ← Matrix.mul_assoc (tensorPow n M) (powOp G')]
  erw [hGp]
  exact (congrArg (permTensor (1 : Equiv.Perm (Fin n)) z * ·) ((Matrix.mul_assoc _ _ _).trans
    ((congrArg (powOp G * ·) (tensorPow_mul_wordOp h1 h2 hc w)).trans
      (Matrix.mul_assoc _ _ _).symm))).trans (Matrix.mul_assoc _ _ _).symm

end Transport

section Sum

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] {I : Type}
  [Fintype I] [DecidableEq I] {C : CartanDatum I} {t : PowerSeries ℂ}
  (ψ : UhB ℂ C t ≃ₐ[PowerSeries ℂ] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))
  {J : Type*} [Fintype J] [DecidableEq J] {V : J → Type} [∀ j, AddCommGroup (V j)]
  [∀ j, Module ℂ (V j)] (ρ : ∀ j, g →ₗ⁅ℂ⁆ Module.End ℂ (V j))
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (Φ : W ≃ₗ[ℂ] ∀ j, V j)
  (ρsum : g →ₗ⁅ℂ⁆ Module.End ℂ W) (hsum : ∀ x v j, Φ (ρsum x v) j = ρ j x (Φ v j))
  {d : J → ℕ} (β : ∀ j, Module.Basis (Fin (d j)) ℂ (V j))
  (Λ : ∀ j, UhB ℂ C t →ₐ[PowerSeries ℂ] Matrix (Fin (d j)) (Fin (d j)) (PowerSeries ℂ))
  (T : ∀ j, (Matrix (Fin (d j)) (Fin (d j)) (PowerSeries ℂ))ˣ)
  (hT : ∀ j u, envelopeAction ((LinearMap.toMatrixAlgEquiv (β j)).toAlgHom.comp
    (UniversalEnvelopingAlgebra.lift ℂ (ρ j))) ψ u = (T j).val * Λ j u * (T j).inv)

include hsum hT in
omit [FiniteDimensional ℂ g] [Fintype I] [DecidableEq I] in
/-- The deformation of a sum is conjugate to the sum of the lattices, by a matrix that carries
the projections on the summands to the diagonal ones. -/
theorem exists_conj_latticeSum (p : J → Module.End ℂ W)
    (hp : ∀ j v l, Φ (p j v) l = if l = j then Φ v l else 0) :
    ∃ (ε : Fin (Module.finrank ℂ W) ≃ Σ j, Fin (d j))
      (U : (Matrix (Σ j, Fin (d j)) (Σ j, Fin (d j)) (PowerSeries ℂ))ˣ),
      (Matrix.reindexAlgEquiv (PowerSeries ℂ) (PowerSeries ℂ) ε).toAlgHom.comp
          (actionHom ρsum ψ) = (conjAlgHom U).comp (Matrix.blockDiagonalAlgHom Λ) ∧
      ∀ j, ((LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ W) (p j)).map PowerSeries.C).submatrix
          ε.symm ε.symm * U.val =
        U.val * Matrix.diagonal fun a : Σ j, Fin (d j) => if a.1 = j then 1 else 0 := by
  classical
  let e₀ := Module.finBasis ℂ W
  let b := (Pi.basis β).map Φ.symm
  let ε := e₀.indexEquiv b
  let e := e₀.reindex ε
  have hC : ∀ P Q : Matrix (Σ j, Fin (d j)) (Σ j, Fin (d j)) ℂ, P * Q = 1 →
      P.map (PowerSeries.C : ℂ →+* PowerSeries ℂ) * Q.map PowerSeries.C = 1 := fun P Q h => by
    rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  let P : (Matrix (Σ j, Fin (d j)) (Σ j, Fin (d j)) (PowerSeries ℂ))ˣ :=
    ⟨(e.toMatrix b).map PowerSeries.C, (b.toMatrix e).map PowerSeries.C,
      hC _ _ (e.toMatrix_mul_toMatrix_flip b), hC _ _ (b.toMatrix_mul_toMatrix_flip e)⟩
  let D : (Matrix (Σ j, Fin (d j)) (Σ j, Fin (d j)) (PowerSeries ℂ))ˣ :=
    ⟨Matrix.blockDiagonal' fun j => (T j).val, Matrix.blockDiagonal' fun j => (T j).inv,
      by
        rw [← Matrix.blockDiagonal'_mul, show (fun j => (T j).val * (T j).inv) = 1 from
          funext fun j => (T j).val_inv, Matrix.blockDiagonal'_one],
      by
        rw [← Matrix.blockDiagonal'_mul, show (fun j => (T j).inv * (T j).val) = 1 from
          funext fun j => (T j).inv_val, Matrix.blockDiagonal'_one]⟩
  refine ⟨ε, P * D, AlgHom.ext fun u => ?_, fun j => ?_⟩
  · change (actionHom ρsum ψ u).submatrix ε.symm ε.symm =
      (P * D).val * Matrix.blockDiagonalAlgHom Λ u * (P * D).inv
    have hP : (actionHom ρsum ψ u).submatrix ε.symm ε.symm =
        P.val * envelopeAction ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
          (UniversalEnvelopingAlgebra.lift ℂ ρsum)) ψ u * P.inv := by
      ext a a' k
      rw [coeff_map_C_mul_mul_map_C, Matrix.submatrix_apply]
      change PowerSeries.coeff k
        (envelopeAction (envelopingMatrix ρsum) ψ u (ε.symm a) (ε.symm a')) = _
      rw [coeff_envelopeAction, show (envelopeAction ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
          (UniversalEnvelopingAlgebra.lift ℂ ρsum)) ψ u).map (PowerSeries.coeff k) =
        LinearMap.toMatrix b b (UniversalEnvelopingAlgebra.lift ℂ ρsum
          (PowerSeries.coeff k (Hadic.FormalSeries.toPowerSeries (ψ u)))) from
        Matrix.ext fun p q => by rw [Matrix.map_apply, coeff_envelopeAction]; rfl,
        basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix, LinearMap.toMatrix_apply]
      simp [envelopingMatrix, LinearMap.toMatrixAlgEquiv_apply, e, e₀]
    rw [hP, toMatrixAlgEquiv_piBasis_lift ρ Φ ρsum hsum β,
      show envelopeAction (Matrix.blockDiagonalAlgHom fun j =>
          (LinearMap.toMatrixAlgEquiv (β j)).toAlgHom.comp
            (UniversalEnvelopingAlgebra.lift ℂ (ρ j))) ψ u =
        D.val * Matrix.blockDiagonalAlgHom Λ u * D.inv from ?_]
    · change P.val * _ * P.inv = P.val * D.val * _ * (D.inv * P.inv)
      simp only [Matrix.mul_assoc]
    change _ = Matrix.blockDiagonal' (fun j => (T j).val) *
      Matrix.blockDiagonal' (fun j => Λ j u) * Matrix.blockDiagonal' (fun j => (T j).inv)
    rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    simp only [← hT]
    ext ⟨l, a⟩ ⟨l', a'⟩ k
    rw [coeff_envelopeAction, Matrix.blockDiagonalAlgHom_apply]
    by_cases h : l = l'
    · subst h
      rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq, coeff_envelopeAction]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, Matrix.blockDiagonal'_apply_ne _ _ _ h, map_zero]
  · set q : Matrix (Σ j, Fin (d j)) (Σ j, Fin (d j)) ℂ :=
      Matrix.diagonal fun a => if a.1 = j then 1 else 0 with hq
    have hb : LinearMap.toMatrix b b (p j) = q := by
      ext ⟨l, a⟩ ⟨l', a'⟩
      rw [LinearMap.toMatrix_apply, Module.Basis.map_repr, LinearEquiv.symm_symm,
        LinearEquiv.trans_apply, Pi.basis_repr, hp, Module.Basis.map_apply,
        LinearEquiv.apply_symm_apply, Pi.basis_apply, hq]
      by_cases h : l = l'
      · subst h
        by_cases hj : l = j
        · subst hj
          simp [Matrix.diagonal_apply, Finsupp.single_apply, eq_comm]
        · simp [Matrix.diagonal_apply, hj]
      · simp [h]
    have he : (LinearMap.toMatrixAlgEquiv e₀ (p j)).submatrix ε.symm ε.symm * e.toMatrix b =
        e.toMatrix b * q := by
      rw [← hb, show (LinearMap.toMatrixAlgEquiv e₀ (p j)).submatrix ε.symm ε.symm =
        LinearMap.toMatrix e e (p j) from Matrix.ext fun a a' => by
          simp [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply, e],
        linearMap_toMatrix_mul_basis_toMatrix, basis_toMatrix_mul_linearMap_toMatrix]
    have hq' : q.map (PowerSeries.C : ℂ →+* PowerSeries ℂ) =
        Matrix.diagonal fun a => if a.1 = j then 1 else 0 := by
      rw [hq, Matrix.diagonal_map (map_zero _)]
      congr 1
      funext a
      split_ifs <;> simp [*]
    have hDq : D.val * q.map PowerSeries.C = q.map PowerSeries.C * D.val := by
      rw [hq']
      ext ⟨l, a⟩ ⟨l', a'⟩
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h : l = l'
      · subst h
        simp [mul_comm]
      · simp [D, Matrix.blockDiagonal'_apply_ne _ _ _ h]
    rw [Matrix.submatrix_map, ← hq']
    change _ * (P.val * D.val) = P.val * D.val * _
    rw [← Matrix.mul_assoc, show P.val = (e.toMatrix b).map PowerSeries.C from rfl,
      ← Matrix.map_mul, he, Matrix.map_mul, Matrix.mul_assoc, ← hDq, Matrix.mul_assoc]

end Sum

section Lattices

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) {J : Type*} [Fintype J]
  [DecidableEq J] {K : Type*} [Field K] (s : Kˣ) {d : J → ℕ}

/-- A sum of modules, each irreducible with its only highest weight vector at a basis vector, is
a sum of highest weight modules. -/
theorem isHighestWeightSum_of_lattices
    (ρq : ∀ j, Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K]
      Matrix (Fin (d j)) (Fin (d j)) K)
    (a₀ : ∀ j, Fin (d j)) (y : ∀ j, Fin (d j) → I → ℤ) {μ : J → I → ℤ}
    (hμ : Function.Injective μ) (hy : ∀ j k, y j (a₀ j) k = μ j k)
    (hK : ∀ j γ, ρq j (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ) =
      Matrix.diagonal fun a => (((s ^ C.index) ^ C.weight (y j a) γ : Kˣ) : K))
    (hE : ∀ j k a, ρq j (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) k) a (a₀ j) = 0)
    (hirr : ∀ j, ∀ v : Fin (d j) → K, v ≠ 0 → ∀ v', ∃ u, (ρq j u).mulVec v = v') :
    IsHighestWeightSum C s (blockSum ρq) fun a => μ a.1 := by
  refine isHighestWeightSum_blockSum C s ρq hμ fun j => ⟨fun z a a' h => absurd rfl h, fun _ =>
    ⟨⟨Pi.single (a₀ j) 1, by simp, fun a h => absurd rfl h, fun k => ?_, fun k => ?_⟩,
      fun v hv _ v' _ => hirr j v hv v'⟩⟩
  · rw [hK]
    funext a
    rw [Matrix.mulVec_diagonal]
    by_cases ha : a = a₀ j
    · subst ha
      simp [CartanDatum.weight_single, hy]
    · simp [ha]
  · rw [Matrix.mulVec_single_one]
    funext a
    exact hE j k a

end Lattices

section LatticeSum

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {J : Type*} [Fintype J]
  [DecidableEq J] {d : J → ℕ} {t t' : PowerSeries ℂ} {s : (LaurentSeries ℂ)ˣ}
  (Λ : ∀ j, UhB ℂ C t →ₐ[PowerSeries ℂ] Matrix (Fin (d j)) (Fin (d j)) (PowerSeries ℂ))
  (ρq : ∀ j, Uq (LaurentSeries ℂ) (s ^ C.index) (RootDatum.rootLattice C) →ₐ[LaurentSeries ℂ]
    Matrix (Fin (d j)) (Fin (d j)) (LaurentSeries ℂ))
  (y : ∀ j, Fin (d j) → I → ℤ)
  (hH : ∀ j k, Λ j (UhB.H ℂ C t k) =
    Matrix.diagonal fun a => ((y j a k : ℤ) : PowerSeries ℂ))
  (hE : ∀ j k, (Λ j (UhB.E ℂ C t k)).map (HahnSeries.ofPowerSeries ℤ ℂ) =
    ρq j (Uq.E (LaurentSeries ℂ) (s ^ C.index) (RootDatum.rootLattice C) k))
  (hF : ∀ j k, (Λ j (UhB.F ℂ C t k)).map (HahnSeries.ofPowerSeries ℤ ℂ) =
    ρq j (Uq.F (LaurentSeries ℂ) (s ^ C.index) (RootDatum.rootLattice C) k))
  (hK : ∀ j γ, ρq j (Uq.K (LaurentSeries ℂ) (s ^ C.index) (RootDatum.rootLattice C) γ) =
    Matrix.diagonal fun a =>
      (((s ^ C.index) ^ C.weight (y j a) γ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ))

include hH hE hF hK in
/-- In a sum of lattices, the R-matrix gives the braiding and the root `K` acts as `K`. -/
theorem braiding_and_rootK_of_lattices (hC : C.IsFiniteType)
    (ht : PowerSeries.constantCoeff t ≠ 0) (hu : t' * PowerSeries.C (C.index : ℂ) = t)
    (hs : s = Units.map (HahnSeries.ofPowerSeries ℤ ℂ : PowerSeries ℂ →* LaurentSeries ℂ)
      (UhB.q ℂ t')) {w₀ : List I} (hw₀ : C.IsLongestWord w₀) :
    ((Hadic.tensorRep ℂ (Matrix.blockDiagonalAlgHom Λ) (Matrix.blockDiagonalAlgHom Λ)
        (UhB.rMatrixOp ℂ C t hC w₀)).submatrix Prod.swap id).map (HahnSeries.ofPowerSeries ℤ ℂ) =
      braiding C s (blockSum ρq) (blockSum ρq) w₀ ∧
    ∀ γ, (Matrix.blockDiagonalAlgHom Λ (UhB.rootK ℂ C t γ : UhB ℂ C t)).map
        (HahnSeries.ofPowerSeries ℤ ℂ) =
      blockSum ρq (Uq.K (LaurentSeries ℂ) (s ^ C.index) (RootDatum.rootLattice C) γ) := by
  have hH' : ∀ k, Matrix.blockDiagonalAlgHom Λ (UhB.H ℂ C t k) =
      Matrix.diagonal fun a : Σ j, Fin (d j) => ((y a.1 a.2 k : ℤ) : PowerSeries ℂ) := fun k => by
    simp only [Matrix.blockDiagonalAlgHom_apply, hH, Matrix.blockDiagonal'_diagonal]
  have hblock : ∀ (z : UhB ℂ C t) (z' : Uq (LaurentSeries ℂ) (s ^ C.index)
      (RootDatum.rootLattice C)),
      (∀ j, (Λ j z).map (HahnSeries.ofPowerSeries ℤ ℂ) = ρq j z') →
      (Matrix.blockDiagonalAlgHom Λ z).map (HahnSeries.ofPowerSeries ℤ ℂ) = blockSum ρq z' :=
    fun z z' h => by
      simp only [Matrix.blockDiagonalAlgHom_apply, blockSum_apply]
      rw [Matrix.blockDiagonal'_map _ _ (map_zero _)]
      exact congrArg _ (funext h)
  have hroot : ∀ γ, (Matrix.blockDiagonalAlgHom Λ (UhB.rootK ℂ C t γ : UhB ℂ C t)).map
        (HahnSeries.ofPowerSeries ℤ ℂ) =
      blockSum ρq (Uq.K (LaurentSeries ℂ) (s ^ C.index) (RootDatum.rootLattice C) γ) := fun γ => by
    rw [UhB.map_rootK_of_map_H_diagonal ℂ C t _ _ hH', Matrix.diagonal_map (map_zero _)]
    simp only [blockSum_apply, hK, Matrix.blockDiagonal'_diagonal]
    have hqt : Units.map (HahnSeries.ofPowerSeries ℤ ℂ : PowerSeries ℂ →* LaurentSeries ℂ)
        (UhB.q ℂ t) = s ^ C.index := by
      rw [← hu, UhB.q_mul_C_intCast, map_zpow, hs]
    congr 1
    funext a
    rw [← hqt, ← map_zpow]
    rfl
  have hfib : UhB.IsGenericFibre (Matrix.blockDiagonalAlgHom Λ) (blockSum ρq) :=
    ⟨fun k => (hblock _ _ fun j => hE j k).symm, fun k => (hblock _ _ fun j => hF j k).symm,
      fun k => by
        rw [← hroot, UhB.rootK_lattice_single, zpow_one]
        rfl⟩
  exact ⟨(braiding_eq_map_tensorRep_rMatrixOp _ _ hfib hfib hC ht hu hs hw₀).symm, hroot⟩

end LatticeSum

section Intertwiner

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {I : Type} [Fintype I] [DecidableEq I]
  {C : CartanDatum I} {t : PowerSeries ℂ}
  (ψ : UhB ℂ C t ≃ₐ[PowerSeries ℂ] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))
  [FiniteDimensional ℂ g] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (ρsum : g →ₗ⁅ℂ⁆ Module.End ℂ W) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (Φl : UhB ℂ C t →ₐ[PowerSeries ℂ] Matrix ι ι (PowerSeries ℂ))
  {ε : Fin (Module.finrank ℂ W) ≃ ι} {U : (Matrix ι ι (PowerSeries ℂ))ˣ}
  (hU : (Matrix.reindexAlgEquiv (PowerSeries ℂ) (PowerSeries ℂ) ε).toAlgHom.comp
    (actionHom ρsum ψ) = (conjAlgHom U).comp Φl)

include hU in
omit [FiniteDimensional ℂ g] [Fintype I] [DecidableEq I] in
/-- A conjugation of the deformation gives a matrix of Laurent series that carries the actions,
the braidings and the matrices in one slot. -/
theorem exists_intertwiner_of_conj :
    ∃ (M : Matrix (Fin (Module.finrank ℂ W)) ι (LaurentSeries ℂ))
      (M' : Matrix ι (Fin (Module.finrank ℂ W)) (LaurentSeries ℂ)),
      M' * M = 1 ∧ M * M' = 1 ∧
      (∀ z, M * (Φl z).map (HahnSeries.ofPowerSeries ℤ ℂ) = actionMatrix ρsum ψ z * M) ∧
      (∀ R, (M ⊗ₖ M) * ((Hadic.tensorRep ℂ Φl Φl R).submatrix Prod.swap id).map
          (HahnSeries.ofPowerSeries ℤ ℂ) = braidingMatrix ρsum ψ R * (M ⊗ₖ M)) ∧
      ∀ (A : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ)
        (B : Matrix ι ι (PowerSeries ℂ)),
        (A.map PowerSeries.C).submatrix ε.symm ε.symm * U.val = U.val * B →
          M * B.map (HahnSeries.ofPowerSeries ℤ ℂ) =
            A.map (algebraMap ℂ (LaurentSeries ℂ)) * M := by
  set φ := HahnSeries.ofPowerSeries ℤ ℂ with hφ
  set S : Matrix ι ι (LaurentSeries ℂ) := U.val.map φ
  set S' : Matrix ι ι (LaurentSeries ℂ) := U.inv.map φ
  have hS : S' * S = 1 := by rw [← Matrix.map_mul, U.inv_val]; simp
  have hS2 : S * S' = 1 := by rw [← Matrix.map_mul, U.val_inv]; simp
  set M : Matrix (Fin (Module.finrank ℂ W)) ι (LaurentSeries ℂ) := S.submatrix ε id
  have key : ∀ (A : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) (LaurentSeries ℂ))
      (B : Matrix ι ι (LaurentSeries ℂ)),
      A.submatrix ε.symm ε.symm * S = S * B → M * B = A * M := fun A B h => by
    have e1 : M * B = (S * B).submatrix ε id := by
      rw [Matrix.submatrix_mul _ _ ε id id Function.bijective_id, Matrix.submatrix_id_id]
    rw [e1, ← h, Matrix.submatrix_mul _ _ ε ε id ε.bijective, Matrix.submatrix_submatrix,
      Equiv.symm_comp_self, Matrix.submatrix_id_id]
  refine ⟨M, S'.submatrix id ε, ?_, ?_, fun z => key _ _ ?_, fun R => ?_, fun A B h => key _ _ ?_⟩
  · rw [← Matrix.submatrix_mul _ _ id ε id ε.bijective, hS]
    simp
  · rw [← Matrix.submatrix_mul _ _ ε id ε Function.bijective_id, hS2,
      Matrix.submatrix_one _ ε.injective]
  · have hg' : (actionMatrix ρsum ψ z).submatrix ε.symm ε.symm =
        (conjAlgHom U (Φl z)).map φ := by
      rw [← AlgHom.comp_apply, ← hU]
      rfl
    rw [hg', ← Matrix.map_mul, ← Matrix.map_mul]
    congr 1
    change U.val * _ * U.inv * U.val = _
    rw [Matrix.mul_assoc _ U.inv, U.inv_val, Matrix.mul_one]
  · have h3 := tensorRep_comp (actionHom ρsum ψ)
      (Matrix.reindexAlgEquiv (PowerSeries ℂ) (PowerSeries ℂ) ε).toAlgHom
      (Matrix.reindexAlgEquiv (PowerSeries ℂ) (PowerSeries ℂ) (ε.prodCongr ε)).toAlgHom
      (fun M N => rfl)
    rw [hU, tensorRep_comp Φl (conjAlgHom U) (conjSquare U) (conjSquare_kronecker U)] at h3
    have hb' : (braidingMatrix ρsum ψ R).submatrix (Prod.map ε.symm ε.symm)
        (Prod.map ε.symm ε.symm) =
          ((conjSquare U (Hadic.tensorRep ℂ Φl Φl R)).submatrix Prod.swap id).map φ := by
      rw [← AlgHom.comp_apply, h3, AlgHom.comp_apply, ← seriesMatrix_pairMatrix_completedTensorMap]
      rfl
    set cl := ((Hadic.tensorRep ℂ Φl Φl R).submatrix Prod.swap id).map φ with hcl
    have e1 : (braidingMatrix ρsum ψ R).submatrix (Prod.map ε.symm ε.symm)
        (Prod.map ε.symm ε.symm) * (S ⊗ₖ S) = (S ⊗ₖ S) * cl := by
      rw [hb', hcl, ← map_ofPowerSeries_kronecker, ← Matrix.map_mul, ← Matrix.map_mul]
      exact congrArg (fun M => M.map φ) (conjSquare_submatrix_swap_mul U _)
    have hbij : Function.Bijective (Prod.map ε ε) := ε.bijective.prodMap ε.bijective
    have hsub : M ⊗ₖ M = (S ⊗ₖ S).submatrix (Prod.map ε ε) id := rfl
    rw [hsub, show (S ⊗ₖ S).submatrix (Prod.map ε ε) id * cl =
      ((S ⊗ₖ S) * cl).submatrix (Prod.map ε ε) id from by
        rw [Matrix.submatrix_mul _ _ (Prod.map ε ε) id id Function.bijective_id,
          Matrix.submatrix_id_id], ← e1,
      Matrix.submatrix_mul _ _ (Prod.map ε ε) (Prod.map ε ε) id hbij, Matrix.submatrix_submatrix,
      Prod.map_comp_map, Equiv.symm_comp_self, Prod.map_id, Matrix.submatrix_id_id]
  · have h' := congrArg (fun M => M.map φ) h
    simp only [Matrix.map_mul] at h'
    rw [← h']
    congr 1

end Intertwiner

section Parameter

/-- The powers of `q = e^{a h}` are exponentials. -/
theorem val_map_q_C (a : ℂ) :
    ((Units.map (HahnSeries.ofPowerSeries ℤ ℂ : PowerSeries ℂ →* LaurentSeries ℂ)
        (UhB.q ℂ (PowerSeries.C a)) : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale a (PowerSeries.exp ℂ)) := by
  rw [Units.coe_map, MonoidHom.coe_coe, UhB.q_val, PowerSeries.rescale_eq_subst,
    PowerSeries.smul_eq_C_mul, mul_comm]

/-- An `index`-th root of the exponential parameter `e^{c h}`, with its powers. -/
theorem exists_root_parameter {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsFiniteType) {c : ℂ} (hc : c ≠ 0) {T : PowerSeries ℂ} (hT : T = PowerSeries.C c) :
    ∃ (t : PowerSeries ℂ) (s : (LaurentSeries ℂ)ˣ),
      t * PowerSeries.C (C.index : ℂ) = T ∧
      s = Units.map (HahnSeries.ofPowerSeries ℤ ℂ : PowerSeries ℂ →* LaurentSeries ℂ)
        (UhB.q ℂ t) ∧
      Units.map (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)).toMonoidHom
        (UhB.q ℂ T) = s ^ C.index ∧
      Function.Injective (Canon.evalLaurent (s ^ C.index)) ∧
      ∀ {u : (LaurentSeries ℂ)ˣ} (L : ℕ), (u : LaurentSeries ℂ) = HahnSeries.ofPowerSeries ℤ ℂ
          (PowerSeries.rescale (c / (L : ℂ)) (PowerSeries.exp ℂ)) →
        (L : ℤ) * (C.index / (L : ℤ)) = C.index → u = s ^ (C.index / (L : ℤ)) := by
  subst hT
  have hidx : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.2 (C.index_pos hC).ne'
  refine ⟨PowerSeries.C (c / C.index), _, ?_, rfl, ?_⟩
  · rw [← map_mul, div_mul_cancel₀ _ hidx]
  generalize hs : Units.map (HahnSeries.ofPowerSeries ℤ ℂ : PowerSeries ℂ →* LaurentSeries ℂ)
    (UhB.q ℂ (PowerSeries.C (c / (C.index : ℂ)))) = s
  have hpow : ∀ z : ℤ, ((s ^ z : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) =
      HahnSeries.ofPowerSeries ℤ ℂ
        (PowerSeries.rescale (c / C.index * z) (PowerSeries.exp ℂ)) := fun z => by
    rw [← hs, ← map_zpow, ← UhB.q_mul_C_intCast, ← map_mul, val_map_q_C]
  refine ⟨Units.ext ?_, ?_, fun {u} L hu hL => Units.ext ?_⟩
  · rw [hpow, div_mul_cancel₀ _ hidx]
    exact val_map_q_C c
  · refine Canon.LusztigSpecialisation.evalLaurent_injective_of_transcendental fun h => ?_
    rw [hpow, div_mul_cancel₀ _ hidx] at h
    exact transcendental_rescale_exp hc
      ((isAlgebraic_algHom_iff (HahnSeries.ofPowerSeries ℤ ℂ).toRatAlgHom
        HahnSeries.ofPowerSeries_injective).1 h)
  · have hL0 : (L : ℂ) ≠ 0 := fun h => hidx (by
      rw [Nat.cast_eq_zero] at h
      rw [← hL, h]
      simp)
    rw [hu, hpow]
    congr 3
    have h1 : (L : ℂ) * ((C.index / (L : ℤ) : ℤ) : ℂ) = (C.index : ℂ) := by exact_mod_cast hL
    field_simp
    linear_combination -h1

end Parameter

/-- A projection of the states onto the colours of the components is a projection in every
slot. -/
theorem colourProj_eq_permTensor {K : Type*} [Field K] {J : Type*} [DecidableEq J] {d : J → ℕ}
    [Fintype J] {X : Type*} [DecidableEq X] {μ : J → X} (hμ : Function.Injective μ) {n : ℕ}
    (κ : Fin n → J) :
    (colourProj (fun a : Σ j, Fin (d j) => μ a.1) (μ ∘ κ) :
        Matrix (Fin n → Σ j, Fin (d j)) (Fin n → Σ j, Fin (d j)) K) =
      permTensor (1 : Equiv.Perm (Fin n)) fun s => Matrix.diagonal fun a : Σ j, Fin (d j) =>
        if a.1 = κ s then 1 else 0 := by
  ext f f'
  rw [colourProj, permTensor_apply, Matrix.diagonal_apply]
  by_cases hff : f = f'
  · subst hff
    simp only [Equiv.Perm.one_apply, Matrix.diagonal_apply_eq, if_true]
    by_cases hall : ∀ s, (f s).1 = κ s
    · rw [Finset.prod_eq_one fun s _ => if_pos (hall s), if_pos]
      funext s
      simp [Function.comp_apply, hall s]
    · obtain ⟨s, hs'⟩ := not_forall.1 hall
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs'), if_neg]
      exact fun h => hs' (hμ (congrFun h s))
  · obtain ⟨s, hs'⟩ := Function.ne_iff.1 hff
    rw [if_neg hff, Finset.prod_eq_zero (Finset.mem_univ s) (by
      rw [Matrix.diagonal_apply_ne]
      simpa using hs')]

section Weyl

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (s : (LaurentSeries ℂ)ˣ)
  {J : Type} [Fintype J] [DecidableEq J]

/-- One colour per component: the state sum in any sum of highest weight modules is the coloured
invariant of the Weyl modules. -/
theorem isColouredInvariant_of_braidValue {ι : Type} [Fintype ι] [DecidableEq ι]
    (hs : Function.Injective (Canon.evalLaurent (s ^ C.index))) (hd : ∃ i, C.d i = 1)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀)
    {ρ' : Uq (LaurentSeries ℂ) (s ^ C.index) (RootDatum.rootLattice C) →ₐ[LaurentSeries ℂ]
      Matrix ι ι (LaurentSeries ℂ)} {col : ι → I → ℤ} (hρ' : IsHighestWeightSum C s ρ' col)
    {G : J → I → ℕ} (hG : Function.Injective G) {μ : J → I → ℤ}
    (hμ : ∀ j, μ j = -C.weightWord w₀ fun l => (G j l : ℤ)) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (κ : ReshetikhinTuraev.Component w → J)
    (hr : ∀ c, μ (κ c) ∈ Set.range col) {u : (LaurentSeries ℂ)ˣ}
    (hus : u = s ^ (C.index / (C.toOther.weightDenominator : ℤ))) :
    Canon.LusztigSpecialisation.IsColouredInvariant C.toOther
      (u ^ C.toOther.weightDenominator) u
      (fun j => Canon.LusztigSpecialisation.WeylModule C.toOther
        (u ^ C.toOther.weightDenominator) (G j))
      (Canon.BraidGroup.ofWord w) (κ ∘ ReshetikhinTuraev.Component.mk w)
      (braidValue C s ρ' col (braiding C s ρ' ρ' w₀) w
        fun c ν => if μ (κ c) = ν then 1 else 0) := by
  classical
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw₀
  have hqn := pow_index_pow_ne_one_of_injective C s hs
  obtain ⟨N, bW, part, wt, hoff, hsurj, hbW, hsumW⟩ :=
    exists_basis_isHighestWeightSum_weylModule C s hs hw₀ G
  have hsum' := hsumW hG
  have hD := C.isFiniteType_toOther hC
  set L := C.toOther.weightDenominator with hLdef
  have huL : u ^ L = s ^ C.index := by
    rw [hus, ← zpow_natCast, ← zpow_mul, mul_comm, C.weightDenominator_mul_eq_index hC hd]
  obtain ⟨z, hz⟩ := Canon.LusztigSpecialisation.exists_isColouredInvariant_weylModule G hD huL
    (Canon.BraidGroup.ofWord w) (κ ∘ ReshetikhinTuraev.Component.mk w)
    (Braid.comp_mk_toPerm_ofWord w κ)
  obtain ⟨-, -, -, -, word, Rw, θ, hRw, hθ, -⟩ := hz.exists_eq_trace
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply C hw₀
  have hnameW : Function.Injective fun j => -C.weightWord w₀ fun l => (G j l : ℤ) := fun j j' h =>
    hG (funext fun l => by
      have h1 := congrFun h (σ.symm l)
      simpa [hσ] using h1)
  have key2 := isColouredInvariant_braidValue C s hs part hoff hbW
    (fun j => Canon.LusztigSpecialisation.isTypeOne_weylModule C.toOther _ (G j)) hnameW hsum'
    hw₀ hd hus hRw hθ w κ
  simp only [← hμ] at key2 hsum'
  have heq := braidValue_eq_of_isHighestWeightSum C s ρ' (dualRep C s hs bW) hqn hρ' hsum'
    hw₀ hw₀ w (fun c ν => if μ (κ c) = ν then (1 : LaurentSeries ℂ) else 0)
    fun c ν hν => by
      have hk : μ (κ c) = ν := by
        by_contra h
        exact hν (if_neg h)
      subst hk
      obtain ⟨a, ha⟩ := hsurj (κ c)
      exact ⟨hr c, a, by simp only [ha]⟩
  rw [heq]
  have hconv : ∀ {v : (LaurentSeries ℂ)ˣ} {z : LaurentSeries ℂ}, v = u ^ L →
      Canon.LusztigSpecialisation.IsColouredInvariant C.toOther v u
        (fun j => Canon.LusztigSpecialisation.WeylModule C.toOther v (G j))
        (Canon.BraidGroup.ofWord w) (κ ∘ ReshetikhinTuraev.Component.mk w) z →
      Canon.LusztigSpecialisation.IsColouredInvariant C.toOther (u ^ L) u
        (fun j => Canon.LusztigSpecialisation.WeylModule C.toOther (u ^ L) (G j))
        (Canon.BraidGroup.ofWord w) (κ ∘ ReshetikhinTuraev.Component.mk w) z := by
    rintro _ z rfl h
    exact h
  exact hconv huL.symm key2

end Weyl

/-- **The trace in one colour per component is a coloured invariant.**  Let `ψ` be a lift of
Chevalley generators, and let `ρ j` be irreducible of highest weight `-w₀ (G j)`.  On a sum of the
`ρ j`, the trace of a word with the projection `p (κ (lab s))` in the slot `s` is the coloured
invariant of the Weyl modules of the weights `G j` at `u = exp (c h / L)`, `c` the Killing
parameter and `L` the denominator of the weight form. -/
theorem isColouredInvariant_colourTrace_of_isLift {g : Type} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] {r : ℕ} {𝔥 : LieSubalgebra ℂ g}
    (b : LieAlgebra.Basis (Fin r) 𝔥) (C : CartanDatum (Fin r))
    (hb : ∀ i j, b.A i j = C.cartan j i) (hC : C.IsFiniteType) (hC' : C.IsIndecomposable)
    (hd : ∃ i, C.d i = 1) (w₀ : List (Fin r)) (hw₀ : C.IsLongestWord w₀) (i : Fin r)
    {ψ : UhB ℂ C (UhB.killingParameter b C i) ≃ₐ[PowerSeries ℂ]
      Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)}
    (hψ : IsKillingLinkValue.IsLift b ψ) {J : Type} [Fintype J] [DecidableEq J] {V : J → Type}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (ρ : ∀ j, g →ₗ⁅ℂ⁆ Module.End ℂ (V j))
    (hirr : ∀ j, ∀ U : Submodule ℂ (V j), (∀ x, ∀ v ∈ U, ρ j x v ∈ U) → U = ⊥ ∨ U = ⊤)
    (G : J → Fin r → ℕ) (hG : Function.Injective G)
    (hvec : ∀ j, ∃ v : V j, v ≠ 0 ∧ (∀ k, ρ j (b.e k) v = 0) ∧ ∀ k,
      ρ j (b.h k) v = (((-C.weightWord w₀ fun l => (G j l : ℤ)) k : ℤ) : ℂ) • v)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (Φ : W ≃ₗ[ℂ] ∀ j, V j)
    (ρsum : g →ₗ⁅ℂ⁆ Module.End ℂ W) (hsum : ∀ x v j, Φ (ρsum x v) j = ρ j x (Φ v j))
    (p : J → Module.End ℂ W) (hp : ∀ j v l, Φ (p j v) l = if l = j then Φ v l else 0)
    {n m : ℕ} (w : List (Fin (n - 1) × Bool)) {e : Fin m → ReshetikhinTuraev.Component w}
    (he : Function.Bijective e) {lab : Fin n → Fin m}
    (hlab : ∀ s, e (lab s) = ReshetikhinTuraev.Component.mk w s) (κ : Fin m → J)
    (u : (LaurentSeries ℂ)ˣ)
    (hu : (u : LaurentSeries ℂ) = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale
      (((C.d i : ℂ) * killingForm ℂ g (b.h i) (b.h i))⁻¹ / (C.toOther.weightDenominator : ℂ))
      (PowerSeries.exp ℂ))) :
    Canon.LusztigSpecialisation.IsColouredInvariant C.toOther
      (u ^ C.toOther.weightDenominator) u
      (fun j => Canon.LusztigSpecialisation.WeylModule C.toOther
        (u ^ C.toOther.weightDenominator) (G j))
      (Canon.BraidGroup.ofWord w) (κ ∘ lab)
      (permTensor (1 : Equiv.Perm (Fin n)) (fun s =>
          (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ W) (p (κ (lab s)))).map
            (algebraMap ℂ (LaurentSeries ℂ))) *
        (powOp (actionMatrix ρsum ψ
            (UhB.rootK ℂ C (UhB.killingParameter b C i) (-C.twoRho) :
              UhB ℂ C (UhB.killingParameter b C i))) *
          wordOp (braidingMatrix ρsum ψ
            (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.1) w :
          Matrix (Fin n → Fin (Module.finrank ℂ W)) (Fin n → Fin (Module.finrank ℂ W))
            (LaurentSeries ℂ))).trace := by
  classical
  have : LieAlgebra.IsKilling ℂ g := b.isKilling C hb hC
  have hc0 := UhB.KillingRibbon.inv_d_mul_killingForm_ne_zero b C i
  have ht : PowerSeries.constantCoeff (UhB.killingParameter b C i) ≠ 0 :=
    fun h => hc0 ((PowerSeries.constantCoeff_C _).symm.trans h)
  obtain ⟨t', s, hu', hsdef, hq, hs, hus⟩ :=
    exists_root_parameter C hC hc0 (T := UhB.killingParameter b C i) rfl
  have hqn := pow_index_pow_ne_one_of_injective C s hs
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply C hw₀
  let x : J → Fin r → ℕ := fun j k => G j (σ k)
  have hx : ∀ j, (-C.weightWord w₀ fun l => (G j l : ℤ)) = fun k => (x j k : ℤ) := fun j =>
    funext fun k => by rw [Pi.neg_apply, hσ, neg_neg]
  choose d a₀ y Λ ρq hy huniq hH hE hF hqE hqF hqK hqirr using fun j =>
    UhB.exists_highestLatticeRep ℂ C (UhB.killingParameter b C i) (K := LaurentSeries ℂ)
      hq hC hqn (x j)
  have hconj : ∀ j, ∃ (β : Module.Basis (Fin (d j)) ℂ (V j))
      (T : (Matrix (Fin (d j)) (Fin (d j)) (PowerSeries ℂ))ˣ),
      ∀ z, envelopeAction ((LinearMap.toMatrixAlgEquiv β).toAlgHom.comp
        (UniversalEnvelopingAlgebra.lift ℂ (ρ j))) ψ z = T.val * Λ j z * T.inv := fun j => by
    obtain ⟨v, hv, hev, hhv⟩ := hvec j
    refine exists_envelopeAction_conj_latticeRep b hψ (Λ j) (hy j) (huniq j) (hH j) (hE j) (hF j)
      (ρ j) (hirr j) hv hev fun k => ?_
    rw [hhv, hx, Int.cast_natCast]
  choose β T hT using hconj
  obtain ⟨ε, U, hU, hUp⟩ := exists_conj_latticeSum ψ ρ Φ ρsum hsum β Λ T hT p hp
  -- the sum of the lattices
  let Φl : UhB ℂ C (UhB.killingParameter b C i) →ₐ[PowerSeries ℂ]
      Matrix (Σ j, Fin (d j)) (Σ j, Fin (d j)) (PowerSeries ℂ) := Matrix.blockDiagonalAlgHom Λ
  let ρ' : Uq (LaurentSeries ℂ) (s ^ C.index) (RootDatum.rootLattice C) →ₐ[LaurentSeries ℂ]
      Matrix (Σ j, Fin (d j)) (Σ j, Fin (d j)) (LaurentSeries ℂ) := blockSum ρq
  have hname : Function.Injective fun j => fun k => (x j k : ℤ) := fun j j' h => hG (funext fun l =>
    by simpa [x] using congrFun h (σ.symm l))
  have hsumρ : IsHighestWeightSum C s ρ' fun a => fun k => (x a.1 k : ℤ) :=
    isHighestWeightSum_of_lattices C s ρq a₀ y hname hy hqK
      (fun j k a => by simp [← hqE, hE j k a]) hqirr
  obtain ⟨hbraid, hrootK⟩ :=
    braiding_and_rootK_of_lattices Λ ρq y hH hqE hqF hqK hC ht hu' hsdef hw₀
  obtain ⟨M, M', hM1, hM2, hMK, hMR, hMA⟩ := exists_intertwiner_of_conj ψ ρsum Φl hU
  have hMz : ∀ j, M * Matrix.diagonal (fun a : Σ j, Fin (d j) =>
      if a.1 = j then (1 : LaurentSeries ℂ) else 0) =
      (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ W) (p j)).map
        (algebraMap ℂ (LaurentSeries ℂ)) * M := fun j => by
    rw [← hMA _ _ (hUp j), Matrix.diagonal_map (map_zero (HahnSeries.ofPowerSeries ℤ ℂ))]
    congr 2
    funext a
    split_ifs <;> simp [*]
  have hMG := hMK (UhB.rootK ℂ C (UhB.killingParameter b C i) (-C.twoRho) :
    UhB ℂ C (UhB.killingParameter b C i))
  rw [hrootK] at hMG
  have hMc := hMR (UhB.rMatrixOp ℂ C (UhB.killingParameter b C i) hC w₀)
  rw [hbraid] at hMc
  -- the state sum
  let q : Fin m ≃ ReshetikhinTuraev.Component w := Equiv.ofBijective e he
  let κ' : ReshetikhinTuraev.Component w → J := κ ∘ q.symm
  have hκ : κ' ∘ ReshetikhinTuraev.Component.mk w = κ ∘ lab := funext fun p => by
    simp only [κ', Function.comp_apply, ← hlab]
    rw [show e (lab p) = q (lab p) from rfl, Equiv.symm_apply_apply]
  let μ : J → Fin r → ℤ := fun j k => (x j k : ℤ)
  have key := isColouredInvariant_of_braidValue C s hs hd hw₀ hsumρ hG
    (μ := μ) (fun j => (hx j).symm) w κ' (fun k => ⟨⟨κ' k, a₀ _⟩, rfl⟩) (u := u) ?_
  · rw [hκ] at key
    have hcol := braidValue_eq_trace_colourProj C s ρ'
      (col := fun a => μ a.1)
      (fun a a' h => by_contra fun hne => h (hsumρ.1 _ a a' hne))
      (braiding_exchange_and_isUnit C s ρ' hqn hsumρ w₀ hw₀).1 w (μ ∘ κ')
    rw [Function.comp_assoc, hκ, colourProj_eq_permTensor hname,
      ← trace_permTensor_eq_of_intertwiner hM1 hM2 (fun s => hMz _) hMG hMc w] at hcol
    exact hcol ▸ key
  exact hus _ hu (C.weightDenominator_mul_eq_index hC hd)

end QuantumInvariant

end
