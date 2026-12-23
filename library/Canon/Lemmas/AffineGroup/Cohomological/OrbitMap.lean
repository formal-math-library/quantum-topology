/-
The orbit map of a space of equations, read in minors.
-/
import Canon.Lemmas.AffineGroup.Cohomological.Equations

/-!
# Translates of a space of equations

The translates of a stable space of equations, read by functionals, are the coordinates of the
orbit map of the generic invertible matrix.  The group acts on them through the matrix of the
stable space, so a square minor is semi-invariant and ratios by an invertible minor are
invariant.

## Main results

* `AffineGroup.coordCoact_translateEntry`: the transformation rule.
* `AffineGroup.exists_minor_ne_zero`: some minor is not zero.
* `AffineGroup.map_vecMul_nonsingInv`: ratios by an invertible minor are invariant.
-/

noncomputable section

open TensorProduct Coalgebra MvPolynomial

namespace AffineGroup

variable {d : ℕ} {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {c : Fin d → Fin d → H} (hc : FDComod.IsComatrix (k := k) c)

omit [Field k] in
/-- The mapped inverse of an invertible matrix inverts the mapped matrix. -/
theorem map_inv_mul {ι S T : Type*} [Fintype ι] [DecidableEq ι] [CommRing S] [CommRing T]
    (f : S →+* T) {M : Matrix ι ι S} (hM : IsUnit M.det) :
    M⁻¹.map f * M.map f = 1 := by
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hM, Matrix.map_one _ (map_zero f) (map_one f)]

/-- The entries of the generic invertible matrix. -/
def entryFun : Fin d → Fin d → GLCoord d k := fun i j ↦ entry d k (i, j)

/-- The matrix of the generic invertible matrix is invertible. -/
theorem isUnit_det_entryFun : IsUnit (Matrix.of (entryFun (d := d) (k := k))).det := by
  have h := isUnit_toGLCoord_genDet (d := d) (k := k)
  rwa [toGLCoord_genDet] at h

/-- A translate of a function under the generic invertible matrix, read by a functional. -/
def translateEntry (ℓ : MvPolynomial (Fin d × Fin d) k →ₗ[k] k)
    (p : MvPolynomial (Fin d × Fin d) k) : GLCoord d k :=
  contractWith ℓ (polyCoact k entryFun p)

/-- The translates transform by the matrix of a stable space. -/
theorem coordCoact_translateEntry {m : ℕ} {b : Fin m → MvPolynomial (Fin d × Fin d) k}
    {γ : Fin m → Fin m → H} (hγ : ∀ j, polyCoact k c (b j) = ∑ i, b i ⊗ₜ[k] γ i j)
    (ℓ : MvPolynomial (Fin d × Fin d) k →ₗ[k] k) (j : Fin m) :
    coordCoact hc (translateEntry ℓ (b j)) = ∑ i, translateEntry ℓ (b i) ⊗ₜ[k] γ i j := by
  have hmul : (fun i j ↦ coordCoact hc (entryFun i j)) = fun i j : Fin d ↦ ∑ l,
      (Algebra.TensorProduct.includeLeft : GLCoord d k →ₐ[k] GLCoord d k ⊗[k] H) (entryFun i l) *
        (Algebra.TensorProduct.includeRight : H →ₐ[k] GLCoord d k ⊗[k] H) (c l j) := by
    funext i j
    simp [entryFun, coordCoact_entry]
  rw [translateEntry, contractWith_map, map_polyCoact, hmul, ← translateExt_polyCoact,
    ← map_polyCoact, hγ j]
  simp only [map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, translateExt_tmul,
    contractWith_mul, ← map_polyCoact, ← contractWith_map]
  simp [translateEntry]

/-- The minor of the translates cut out by a family of functionals. -/
def translateMinor {m : ℕ} (L : Fin m → MvPolynomial (Fin d × Fin d) k →ₗ[k] k)
    (b : Fin m → MvPolynomial (Fin d × Fin d) k) : Matrix (Fin m) (Fin m) (GLCoord d k) :=
  Matrix.of fun i j ↦ translateEntry (L i) (b j)

/-- The evaluation at the identity matrix. -/
theorem exists_evalOne : ∃ e : GLCoord d k →ₐ[k] k,
    ∀ i j, e (entryFun i j) = (1 : Matrix (Fin d) (Fin d) k) i j := by
  have hone : IsUnit (aeval (fun p : Fin d × Fin d ↦ (1 : Matrix (Fin d) (Fin d) k) p.1 p.2)
      (Matrix.genDet (Fin d) k)) := by
    refine (congrArg IsUnit ?_).mpr isUnit_one
    refine (AlgHom.map_det _ (Matrix.mvPolynomialX (Fin d) (Fin d) k)).trans ?_
    rw [← Matrix.det_one (R := k) (n := Fin d)]
    congr 1
    ext i j
    simp
  exact ⟨IsLocalization.Away.liftAlgHom (Matrix.genDet (Fin d) k) hone, fun i j ↦ by
    simp [entryFun, entry, toGLCoord_apply]⟩

/-- Linearly independent functions have a nonzero minor of translates. -/
theorem exists_minor_ne_zero {m : ℕ} {b : Fin m → MvPolynomial (Fin d × Fin d) k}
    (hli : LinearIndependent k b) :
    ∃ L : Fin m → MvPolynomial (Fin d × Fin d) k →ₗ[k] k, (translateMinor L b).det ≠ 0 := by
  classical
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination k b)
    (LinearMap.ker_eq_bot.mpr hli.fintypeLinearCombination_injective)
  have hLb : ∀ i j, ((LinearMap.proj i).comp L : _ →ₗ[k] k) (b j) = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (LinearMap.congr_fun hL (Pi.single j 1)) i
    simpa [Fintype.linearCombination_apply, Pi.single_apply] using this
  refine ⟨fun i ↦ (LinearMap.proj i).comp L, fun h0 ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_evalOne (d := d) (k := k)
  have h := congrArg e h0
  rw [AlgHom.map_det, map_zero] at h
  have hT : e.mapMatrix (translateMinor (fun i ↦ (LinearMap.proj i).comp L) b) = 1 := by
    ext i j
    have hfun : (fun i j ↦ e (entryFun i j)) =
        fun i j ↦ (1 : Matrix (Fin d) (Fin d) k) i j := funext₂ he
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, translateMinor, Matrix.of_apply,
      translateEntry, contractWith_map, map_polyCoact, hfun, polyCoact_one, contractWith_tmul,
      hLb, Matrix.one_apply]
    split_ifs <;> simp
  rw [hT, Matrix.det_one] at h
  exact one_ne_zero h

/-- The minor transforms by the matrix of the stable space. -/
theorem map_translateMinor {m : ℕ} {b : Fin m → MvPolynomial (Fin d × Fin d) k}
    {γ : Fin m → Fin m → H} (hγ : ∀ j, polyCoact k c (b j) = ∑ i, b i ⊗ₜ[k] γ i j)
    (L : Fin m → MvPolynomial (Fin d × Fin d) k →ₗ[k] k) :
    (translateMinor L b).map (coordCoact hc) =
      (translateMinor L b).map
          (Algebra.TensorProduct.includeLeft : GLCoord d k →ₐ[k] GLCoord d k ⊗[k] H) *
        (Matrix.of γ).map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] GLCoord d k ⊗[k] H) := by
  ext i j
  simp [translateMinor, coordCoact_translateEntry hc hγ, Matrix.mul_apply]

/-- The determinant of the minor is semi-invariant. -/
theorem isSemiInvariant_det_translateMinor {m : ℕ}
    {b : Fin m → MvPolynomial (Fin d × Fin d) k} {γ : Fin m → Fin m → H}
    (hγc : FDComod.IsComatrix (k := k) γ)
    (hγ : ∀ j, polyCoact k c (b j) = ∑ i, b i ⊗ₜ[k] γ i j)
    (L : Fin m → MvPolynomial (Fin d × Fin d) k →ₗ[k] k) :
    (coordComodule hc).IsSemiInvariant (translateMinor L b).det := by
  refine ⟨_, isUnit_det_comatrix hγc, ?_⟩
  rw [coordComodule_coact, AlgHom.map_det, AlgHom.mapMatrix_apply, map_translateMinor hc hγ,
    Matrix.det_mul, ← AlgHom.mapMatrix_apply, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det,
    ← AlgHom.map_det]
  simp

omit [Field k] in
/-- A row that transforms as an invertible matrix does has invariant ratios by it. -/
theorem map_vecMul_nonsingInv {ι S T : Type*} [Fintype ι] [DecidableEq ι] [CommRing S]
    [CommRing T] (δ i : S →+* T) {M : Matrix ι ι S} (hM : IsUnit M.det) (Γ : Matrix ι ι T)
    (hMδ : M.map δ = M.map i * Γ) {t : ι → S}
    (ht : (fun j ↦ δ (t j)) = Matrix.vecMul (fun j ↦ i (t j)) Γ) (j : ι) :
    δ (Matrix.vecMul t M⁻¹ j) = i (Matrix.vecMul t M⁻¹ j) := by
  have h1 : M.map i * (Γ * M⁻¹.map δ) = 1 := by
    rw [← Matrix.mul_assoc, ← hMδ, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hM,
      Matrix.map_one _ (map_zero δ) (map_one δ)]
  have h2 : Γ * M⁻¹.map δ = M⁻¹.map i := by
    calc Γ * M⁻¹.map δ = M⁻¹.map i * M.map i * (Γ * M⁻¹.map δ) := by
          rw [map_inv_mul i hM, Matrix.one_mul]
      _ = M⁻¹.map i := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [RingHom.map_vecMul, RingHom.map_vecMul]
  change Matrix.vecMul (fun j ↦ δ (t j)) _ j = _
  rw [ht, Matrix.vecMul_vecMul, h2]
  rfl

end AffineGroup
