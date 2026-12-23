/-
The diagonal torus of the general linear group and its Weyl group.
-/
import Canon.ClassicalLanglands.NilpotentCone
import Canon.Lemmas.AlgebraicGroup.GeneralLinearHopf
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.RootSpanned
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The Weyl group of the diagonal torus of `GL_n`

A matrix that normalises the diagonal torus has a nonzero entry in each column, and the positions of
these entries are those of a permutation matrix.  So the Weyl group of the torus is the group of
permutations of the diagonal entries.

## Main definitions and results

* `HopfAlgebra.TorusWeyl.diagonalTorus`: the diagonal torus.
* `HopfAlgebra.TorusWeyl.exists_mulEquiv_perm`: its Weyl group.
-/

noncomputable section

open Coalgebra Module.GeneralLinearBasis TensorProduct WithConv

universe u

namespace HopfAlgebra.TorusWeyl

open GeneralLinearQuotient

variable (k : Type u) [Field k] (n : ℕ)

/-- The entries of the generic diagonal matrix. -/
def diagEntry (i j : Fin n) : AddMonoidAlgebra k (Fin n → ℤ) :=
  if i = j then .single (Pi.single i 1) 1 else 0

/-- The generic diagonal matrix is a matrix of coefficients. -/
theorem isComatrix_diagEntry : FDComod.IsComatrix (k := k) (diagEntry k n) :=
  ⟨fun i j => by
    rw [Finset.sum_eq_single i (fun l _ h => by simp [diagEntry, h.symm]) (by simp)]
    by_cases h : i = j <;> simp [diagEntry, h],
   fun i j => by by_cases h : i = j <;> simp [diagEntry, h]⟩

/-- The diagonal torus of `GL_n`, on functions. -/
def diagonalTorus : CoordRing k n →ₐc[k] AddMonoidAlgebra k (Fin n → ℤ) :=
  have h : ∀ i j, (points k n _).symm (comatrixUnit (isComatrix_diagEntry k n)) (entry k n i j) =
      diagEntry k n i j := fun i j =>
    congrArg (fun U : (Matrix (Fin n) (Fin n) (AddMonoidAlgebra k (Fin n → ℤ)))ˣ => U.1 i j)
      ((points k n _).apply_symm_apply (comatrixUnit (isComatrix_diagEntry k n)))
  BialgHom.ofAlgHom ((points k n _).symm (comatrixUnit (isComatrix_diagEntry k n)))
    (GeneralLinearQuotient.algHom_ext fun i j => by
      simp [counit_entry, h, (isComatrix_diagEntry k n).2])
    (GeneralLinearQuotient.algHom_ext fun i j => by
      simp [comul_entry, h, (isComatrix_diagEntry k n).1])

/-- The diagonal torus on an entry. -/
theorem diagonalTorus_entry (i j : Fin n) :
    diagonalTorus k n (entry k n i j) = diagEntry k n i j :=
  congrArg (fun U : (Matrix (Fin n) (Fin n) (AddMonoidAlgebra k (Fin n → ℤ)))ˣ => U.1 i j)
    ((points k n _).apply_symm_apply (comatrixUnit (isComatrix_diagEntry k n)))

/-- The diagonal torus is closed in `GL_n`. -/
theorem diagonalTorus_surjective : Function.Surjective (diagonalTorus k n) := by
  let M : AddSubmonoid (Fin n → ℤ) :=
    { carrier := {x | ∃ a, diagonalTorus k n a = .single x 1}
      zero_mem' := ⟨1, map_one _⟩
      add_mem' := fun {x y} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by
        rw [map_mul, ha, hb, AddMonoidAlgebra.single_mul_single, mul_one]⟩ }
  have hpos : ∀ i, Pi.single i 1 ∈ M := fun i => ⟨entry k n i i, by
    rw [diagonalTorus_entry, diagEntry, if_pos rfl]⟩
  have hneg : ∀ i, -Pi.single i 1 ∈ M := fun i => by
    refine ⟨Ideal.Quotient.mk _ (MvPolynomial.X (true, i, i)), ?_⟩
    refine (points_symm_apply (k := k) _ _ true i i).trans ?_
    simp [comatrixUnit, diagEntry]
  have hM : ∀ x, x ∈ M := fun x => by
    rw [show x = ∑ i, x i • Pi.single i 1 by ext j; simp [Finset.sum_apply, Pi.single_apply]]
    refine sum_mem fun i _ => ?_
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (x i)
    · rw [hm, natCast_zsmul]
      exact nsmul_mem (hpos i) m
    · rw [hm, neg_smul, ← smul_neg, natCast_zsmul]
      exact nsmul_mem (hneg i) m
  intro f
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg =>
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨b, rfl⟩ := hg
    exact ⟨a + b, map_add _ _ _⟩
  | single x c =>
    obtain ⟨a, ha⟩ := hM x
    exact ⟨c • a, by rw [map_smul, ha, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]⟩

variable {k n}

/-- The adjoint action of a matrix carries a diagonal matrix to another one when the entries
commute. -/
theorem mul_characterDifferential (g : WithConv (CoordRing k n →ₐ[k] k))
    {ξ η : PointDerivation k (AddMonoidAlgebra k (Fin n → ℤ))}
    (h : PointDerivation.map (diagonalTorus k n) η =
      lieAdjointRepresentation k _ g (PointDerivation.map (diagonalTorus k n) ξ)) (i j : Fin n) :
    characterDifferential (Pi.single i 1) η * g.ofConv (entry k n i j) =
      g.ofConv (entry k n i j) * characterDifferential (Pi.single j 1) ξ := by
  have hg : toConv (pointInv g.ofConv).toLinearMap * toConv g.ofConv.toLinearMap = 1 :=
    (AlgHom.toLinearMap_convMul (g⁻¹) g).symm.trans
      ((congrArg (fun h : WithConv (CoordRing k n →ₐ[k] k) => toConv h.ofConv.toLinearMap)
        (inv_mul_cancel g)).trans AlgHom.toLinearMap_convOne)
  have h1 := congrArg
    (fun x => toConv (PointDerivation.toForm k _ x) * toConv g.ofConv.toLinearMap) h
  simp only [lieAdjointRepresentation_apply, PointDerivation.toConv_toForm_adjoint, mul_assoc, hg,
    mul_one] at h1
  have h2 := LinearMap.congr_fun (congrArg ofConv h1) (entry k n i j)
  simp only [LinearMap.convMul_apply, comul_entry, map_sum, TensorProduct.map_tmul,
    LinearMap.mul'_apply, PointDerivation.toForm_map, diagonalTorus_entry, diagEntry, apply_ite,
    map_zero, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h2
  exact h2

/-- The diagonal entries are different linear forms. -/
theorem eq_of_characterDifferential_eq {i j : Fin n}
    (h : ∀ ξ, characterDifferential (k := k) (Pi.single i 1 : Fin n → ℤ) ξ =
      characterDifferential (Pi.single j 1) ξ) : i = j := by
  have h1 := h (torusVector k (Fin n → ℤ) ((Int.castAddHom k).comp (Pi.evalAddMonoidHom _ i)))
  rw [characterDifferential_torusVector, characterDifferential_torusVector] at h1
  by_contra hij
  simp [hij] at h1

/-- A point of `GL_n` conjugates a diagonal matrix to another one when the entries commute. -/
theorem conj_diagonalTorus_iff (g : WithConv (CoordRing k n →ₐ[k] k))
    (s t : WithConv (AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] k)) :
    g * torusPointHom (diagonalTorus k n) s * g⁻¹ = torusPointHom (diagonalTorus k n) t ↔
      ∀ i j, g.ofConv (entry k n i j) * s.ofConv (.single (Pi.single j 1) 1) =
        t.ofConv (.single (Pi.single i 1) 1) * g.ofConv (entry k n i j) := by
  have hdiag : ∀ s : WithConv (AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] k),
      (pointsMulEquiv k n k (torusPointHom (diagonalTorus k n) s)).1 =
        Matrix.diagonal fun i => s.ofConv (.single (Pi.single i 1) 1) := fun s =>
    Matrix.ext fun i j => by
      rw [pointsMulEquiv_apply]
      change s.ofConv (diagonalTorus k n (entry k n i j)) = _
      rw [diagonalTorus_entry]
      by_cases h : i = j <;> simp [diagEntry, h]
  refine mul_inv_eq_iff_eq_mul.trans ((pointsMulEquiv k n k).injective.eq_iff.symm.trans ?_)
  rw [map_mul, map_mul, Units.ext_iff, Units.val_mul, Units.val_mul, hdiag, hdiag,
    pointsMulEquiv_apply, ← Matrix.ext_iff]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

variable (k n) in
/-- The permutation matrices as points of `GL_n`. -/
def permPoint : Equiv.Perm (Fin n) →* WithConv (CoordRing k n →ₐ[k] k) :=
  (pointsMulEquiv k n k).symm.toMonoidHom.comp (MonoidHom.toHomUnits Matrix.permMatrixHom)

/-- The entries of a permutation matrix. -/
theorem permPoint_entry (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    (permPoint k n π).ofConv (entry k n i j) = if i = π j then 1 else 0 := by
  have h := congrArg (fun V : (Matrix (Fin n) (Fin n) k)ˣ => V.1 i j)
    ((pointsMulEquiv k n k).apply_symm_apply (MonoidHom.toHomUnits Matrix.permMatrixHom π))
  simp only [pointsMulEquiv_apply] at h
  refine h.trans ?_
  by_cases hij : i = π j <;>
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.symm_apply_eq, hij]

/-- A permutation matrix normalises the diagonal torus. -/
theorem permPoint_mem_normalizer (π : Equiv.Perm (Fin n)) :
    permPoint k n π ∈ Subgroup.normalizer (Set.range (torusPointHom (diagonalTorus k n))) := by
  have h (τ : Equiv.Perm (Fin n)) (s) : permPoint k n τ * torusPointHom (diagonalTorus k n) s *
      (permPoint k n τ)⁻¹ ∈ Set.range (torusPointHom (diagonalTorus k n)) := by
    refine ⟨toConv (s.ofConv.comp (AddMonoidAlgebra.mapDomainAlgHom k k
      (LinearMap.funLeft ℤ ℤ τ).toAddMonoidHom)), ((conj_diagonalTorus_iff _ _ _).2 ?_).symm⟩
    intro i j
    rw [permPoint_entry]
    split_ifs with hij
    · subst hij
      have hs : (Pi.single (τ j) 1 : Fin n → ℤ) ∘ τ = Pi.single j 1 := by
        ext i
        simp [Pi.single_apply]
      rw [one_mul, mul_one, ← hs]
      simp [LinearMap.funLeft]
    · simp
  refine fun x => ⟨?_, ?_⟩
  · rintro ⟨s, rfl⟩
    exact h π s
  · rintro ⟨s, hs⟩
    have key {G : Type u} [Group G] (p x : G) : p⁻¹ * (p * x * p⁻¹) * p⁻¹⁻¹ = x := by group
    have h1 := h π⁻¹ s
    rw [hs, map_inv] at h1
    exact (congrArg (· ∈ Set.range _) (key (permPoint k n π) x)).mp h1

variable [IsAlgClosed k] [CharZero k]

/-- The Weyl group of the diagonal torus permutes the diagonal entries. -/
theorem exists_perm (w : torusWeylGroup (diagonalTorus k n)) :
    ∃ π : Equiv.Perm (Fin n), ∀ i ξ, characterDifferential (Pi.single (π i) 1) (w.1 ξ) =
      characterDifferential (k := k) (Pi.single i 1) ξ := by
  let K : Subgroup (PointDerivation k (AddMonoidAlgebra k (Fin n → ℤ)) ≃ₗ[k]
      PointDerivation k (AddMonoidAlgebra k (Fin n → ℤ))) :=
    { carrier := {σ | ∃ π : Equiv.Perm (Fin n), ∀ i ξ,
        characterDifferential (Pi.single (π i) 1) (σ ξ) =
          characterDifferential (k := k) (Pi.single i 1) ξ}
      one_mem' := ⟨1, fun _ _ => rfl⟩
      mul_mem' := fun {_ τ} ⟨π, hπ⟩ ⟨ρ, hρ⟩ =>
        ⟨π * ρ, fun i ξ => (hπ (ρ i) (τ ξ)).trans (hρ i ξ)⟩
      inv_mem' := fun {σ} ⟨π, hπ⟩ => ⟨π.symm, fun i ξ => by
        have h := hπ (π.symm i) (σ.symm ξ)
        rw [π.apply_symm_apply, σ.apply_symm_apply] at h
        exact h.symm⟩ }
  suffices hK : torusWeylGroup (diagonalTorus k n) ≤ K from (hK w.2 : w.1 ∈ K)
  intro w hw
  obtain ⟨g, hg⟩ : ∃ g : WithConv (CoordRing k n →ₐ[k] k), ∀ ξ,
      PointDerivation.map (diagonalTorus k n) (w ξ) =
        lieAdjointRepresentation k _ g (PointDerivation.map (diagonalTorus k n) ξ) := by
    have hφ := diagonalTorus_surjective k n
    first
      | (obtain ⟨g, -, hg⟩ := hw
         exact ⟨g, hg⟩)
      | (obtain ⟨g, hg⟩ := hw
         exact ⟨g.1, hg⟩)
      | (first
          | rw [torusWeylGroup, iSup_pos hφ] at hw
          | rw [torusWeylGroup, dif_pos hφ] at hw
         obtain ⟨q, rfl⟩ := hw
         obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
         exact ⟨g.1, fun ξ => map_torusAdjoint hφ g ξ⟩)
  have hcol : ∀ j, ∃ i, g.ofConv (entry k n i j) ≠ 0 := fun j => by
    by_contra! h
    have h1 := congrFun (congrFun (pointsMulEquiv k n k g).inv_mul j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    refine one_ne_zero (h1.symm.trans (Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ ?_))
    rw [pointsMulEquiv_apply]
    exact h l
  choose π hπ using hcol
  have h : ∀ i ξ, characterDifferential (Pi.single (π i) 1) (w ξ) =
      characterDifferential (k := k) (Pi.single i 1) ξ := fun i ξ =>
    mul_right_cancel₀ (hπ i) ((mul_characterDifferential g (hg ξ) (π i) i).trans (mul_comm _ _))
  have hinj : Function.Injective π := fun i j hij => eq_of_characterDifferential_eq fun ξ => by
    rw [← h, hij, h]
  exact ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), h⟩

/-- A diagonal matrix is determined by its entries. -/
private theorem ext_characterDifferential
    {ξ η : PointDerivation k (AddMonoidAlgebra k (Fin n → ℤ))}
    (h : ∀ i, characterDifferential (Pi.single i 1) ξ =
      characterDifferential (Pi.single i 1) η) : ξ = η := by
  obtain ⟨l, rfl⟩ := exists_torusVector_eq ξ
  obtain ⟨m, rfl⟩ := exists_torusVector_eq η
  refine congrArg _ (AddMonoidHom.functions_ext' _ _ _ fun i => AddMonoidHom.ext_int ?_)
  have hi := h i
  rwa [characterDifferential_torusVector, characterDifferential_torusVector] at hi

/-- The adjoint action of a permutation matrix permutes the entries of a diagonal matrix. -/
private theorem map_eq_adjoint_permPoint (π : Equiv.Perm (Fin n))
    {ξ η : PointDerivation k (AddMonoidAlgebra k (Fin n → ℤ))}
    (h : ∀ i, characterDifferential (Pi.single (π i) 1) η =
      characterDifferential (Pi.single i 1) ξ) :
    PointDerivation.map (diagonalTorus k n) η =
      lieAdjointRepresentation k _ (permPoint k n π)
        (PointDerivation.map (diagonalTorus k n) ξ) := by
  have hs (i : Fin n) : (Pi.single (π i) 1 : Fin n → ℤ) ∘ π = Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  obtain ⟨σ, hσ⟩ : ∃ σ : AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] AddMonoidAlgebra k (Fin n → ℤ),
      ∀ (x : Fin n → ℤ) (c : k), σ (.single x c) = .single (x ∘ π) c :=
    ⟨AddMonoidAlgebra.mapDomainAlgHom k k (LinearMap.funLeft ℤ ℤ π).toAddMonoidHom,
      fun x c => by simp [LinearMap.funLeft]⟩
  have hF : ∀ f, PointDerivation.toForm k _ η f = PointDerivation.toForm k _ ξ (σ f) := by
    obtain ⟨l, rfl⟩ := exists_torusVector_eq ξ
    obtain ⟨m, rfl⟩ := exists_torusVector_eq η
    have hlm : m = l.comp (LinearMap.funLeft ℤ ℤ π).toAddMonoidHom := by
      refine AddMonoidHom.functions_ext' _ _ _ fun i => AddMonoidHom.ext_int ?_
      obtain ⟨i, rfl⟩ := π.surjective i
      change m (Pi.single (π i) 1) = l ((Pi.single (π i) 1 : Fin n → ℤ) ∘ π)
      have hi := h i
      rw [characterDifferential_torusVector, characterDifferential_torusVector] at hi
      rw [hs]
      exact hi
    intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add f g hf hg => simp only [map_add, hf, hg]
    | single x c =>
      have hx : characterDifferential x (torusVector k _ m) =
          characterDifferential (x ∘ π) (torusVector k _ l) := by
        rw [characterDifferential_torusVector, characterDifferential_torusVector]
        exact DFunLike.congr_fun hlm x
      have hc : (AddMonoidAlgebra.single x c : AddMonoidAlgebra k (Fin n → ℤ)) =
          c • AddMonoidAlgebra.single x 1 := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hc]
      simp only [map_smul, hσ]
      exact congrArg (c • ·) hx
  obtain ⟨φ, hφ⟩ : ∃ φ : CoordRing k n →ₐ[k] AddMonoidAlgebra k (Fin n → ℤ),
      ∀ a, φ a = diagonalTorus k n a :=
    ⟨AlgHomClass.toAlgHom (diagonalTorus k n), fun _ => rfl⟩
  have hp := permPoint_entry (k := k) π
  generalize permPoint k n π = g at hp ⊢
  have hΦ : (Algebra.TensorProduct.productMap (σ.comp φ)
        ((Algebra.ofId k (AddMonoidAlgebra k (Fin n → ℤ))).comp g.ofConv)).comp
          (Bialgebra.comulAlgHom k (CoordRing k n)) =
      (Algebra.TensorProduct.productMap
        ((Algebra.ofId k (AddMonoidAlgebra k (Fin n → ℤ))).comp g.ofConv) φ).comp
          (Bialgebra.comulAlgHom k (CoordRing k n)) :=
    GeneralLinearQuotient.algHom_ext fun i j => by
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_entry, map_sum,
        Algebra.TensorProduct.productMap_apply_tmul, hφ, diagonalTorus_entry, diagEntry, hp,
        Algebra.ofId_apply]
      rw [Finset.sum_eq_single i (fun l _ h => by simp [h.symm]) (by simp),
        Finset.sum_eq_single j (fun l _ h => by simp [h]) (by simp)]
      by_cases hij : i = π j
      · subst hij
        simp [hσ, hs]
      · simp [hij]
  have h₁ (t : CoordRing k n ⊗[k] CoordRing k n) :
      LinearMap.mul' k k (TensorProduct.map
        (PointDerivation.toForm k _ (PointDerivation.map (diagonalTorus k n) η))
          g.ofConv.toLinearMap t) =
      PointDerivation.toForm k _ ξ (Algebra.TensorProduct.productMap (σ.comp φ)
        ((Algebra.ofId k (AddMonoidAlgebra k (Fin n → ℤ))).comp g.ofConv) t) := by
    induction t with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, PointDerivation.toForm_map, hF,
        Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply, hφ, Algebra.ofId_apply,
        AlgHom.toLinearMap_apply]
      rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have h₂ (t : CoordRing k n ⊗[k] CoordRing k n) :
      LinearMap.mul' k k (TensorProduct.map g.ofConv.toLinearMap
        (PointDerivation.toForm k _ (PointDerivation.map (diagonalTorus k n) ξ)) t) =
      PointDerivation.toForm k _ ξ (Algebra.TensorProduct.productMap
        ((Algebra.ofId k (AddMonoidAlgebra k (Fin n → ℤ))).comp g.ofConv) φ t) := by
    induction t with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, PointDerivation.toForm_map,
        Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply, hφ, Algebra.ofId_apply,
        AlgHom.toLinearMap_apply]
      rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have h1 : toConv (PointDerivation.toForm k _ (PointDerivation.map (diagonalTorus k n) η)) *
        toConv g.ofConv.toLinearMap =
      toConv g.ofConv.toLinearMap *
        toConv (PointDerivation.toForm k _ (PointDerivation.map (diagonalTorus k n) ξ)) := by
    refine Function.LeftInverse.injective (f := ofConv) (g := toConv) (fun _ => rfl)
      (LinearMap.ext fun a => ?_)
    simp only [LinearMap.convMul_apply]
    exact (h₁ _).trans ((congrArg (PointDerivation.toForm k _ ξ)
      (AlgHom.congr_fun hΦ a)).trans (h₂ _).symm)
  have hg : toConv g.ofConv.toLinearMap * toConv (pointInv g.ofConv).toLinearMap = 1 :=
    (AlgHom.toLinearMap_convMul g (g⁻¹)).symm.trans
      ((congrArg (fun h : WithConv (CoordRing k n →ₐ[k] k) => toConv h.ofConv.toLinearMap)
        (mul_inv_cancel g)).trans AlgHom.toLinearMap_convOne)
  have h2 : toConv (PointDerivation.toForm k _ (PointDerivation.map (diagonalTorus k n) η)) =
      toConv (PointDerivation.toForm k _ (lieAdjointRepresentation k _ g
        (PointDerivation.map (diagonalTorus k n) ξ))) := by
    simp only [lieAdjointRepresentation_apply, PointDerivation.toConv_toForm_adjoint, ← h1]
    simp only [mul_assoc, hg, mul_one]
  have h3 := LinearMap.congr_fun (congrArg ofConv h2)
  ext a
  exact h3 a

/-- Each permutation of the diagonal entries is in the Weyl group. -/
private theorem exists_weyl (π : Equiv.Perm (Fin n)) :
    ∃ w : torusWeylGroup (diagonalTorus k n), ∀ i ξ,
      characterDifferential (Pi.single (π i) 1) (w.1 ξ) =
        characterDifferential (k := k) (Pi.single i 1) ξ := by
  let c : PointDerivation k (AddMonoidAlgebra k (Fin n → ℤ)) →ₗ[k] (Fin n → k) :=
    LinearMap.pi fun i => characterDifferential (k := k) (Pi.single i 1 : Fin n → ℤ)
  have hc : Function.Bijective c := by
    refine ⟨fun ξ η h => ext_characterDifferential fun i => congrFun h i, fun v =>
      ⟨torusVector k (Fin n → ℤ) (AddMonoidHom.mk' (fun x => ∑ j, (x j : k) * v j)
        fun x y => by simp [add_mul, Finset.sum_add_distrib]), funext fun i => ?_⟩⟩
    have hi (ξ : PointDerivation k (AddMonoidAlgebra k (Fin n → ℤ))) :
        c ξ i = characterDifferential (k := k) (Pi.single i 1 : Fin n → ℤ) ξ := rfl
    refine (hi _).trans ?_
    rw [characterDifferential_torusVector]
    change ∑ j, (((Pi.single i 1 : Fin n → ℤ) j : ℤ) : k) * v j = v i
    simp [Pi.single_apply]
  let e := LinearEquiv.ofBijective c hc
  let w := (e.trans (LinearEquiv.funCongrLeft k k π.symm)).trans e.symm
  have hw (i ξ) : characterDifferential (Pi.single (π i) 1) (w ξ) =
      characterDifferential (k := k) (Pi.single i 1) ξ :=
    (congrFun (e.apply_symm_apply (LinearEquiv.funCongrLeft k k π.symm (e ξ))) (π i)).trans
      (congrArg (e ξ) (π.symm_apply_apply i))
  have hm (ξ) : PointDerivation.map (diagonalTorus k n) (w ξ) =
      lieAdjointRepresentation k _ (permPoint k n π)
        (PointDerivation.map (diagonalTorus k n) ξ) :=
    map_eq_adjoint_permPoint π fun i => hw i ξ
  refine ⟨⟨w, ?_⟩, hw⟩
  have hφ := diagonalTorus_surjective k n
  first
    | exact ⟨permPoint k n π, permPoint_mem_normalizer π, hm⟩
    | exact ⟨⟨permPoint k n π, permPoint_mem_normalizer π⟩, hm⟩
    | (first
        | rw [torusWeylGroup, iSup_pos hφ]
        | rw [torusWeylGroup, dif_pos hφ]
       refine ⟨QuotientGroup.mk ⟨permPoint k n π, permPoint_mem_normalizer π⟩,
         LinearEquiv.ext fun ξ => map_injective_of_surjective hφ ?_⟩
       exact (map_torusAdjoint hφ ⟨permPoint k n π, permPoint_mem_normalizer π⟩ ξ).trans
         (hm ξ).symm)

variable (k n) in
/-- **The Weyl group of the diagonal torus of `GL_n`** is the group of permutations of the diagonal
entries. -/
theorem exists_mulEquiv_perm :
    ∃ e : Equiv.Perm (Fin n) ≃* torusWeylGroup (diagonalTorus k n), ∀ π i ξ,
      characterDifferential (Pi.single (π i) 1) ((e π).1 ξ) =
        characterDifferential (k := k) (Pi.single i 1) ξ := by
  choose f hf using exists_weyl (k := k) (n := n)
  have hu (π : Equiv.Perm (Fin n)) {w w' : torusWeylGroup (diagonalTorus k n)}
      (h : ∀ i ξ, characterDifferential (Pi.single (π i) 1) (w.1 ξ) =
        characterDifferential (k := k) (Pi.single i 1) ξ)
      (h' : ∀ i ξ, characterDifferential (Pi.single (π i) 1) (w'.1 ξ) =
        characterDifferential (k := k) (Pi.single i 1) ξ) : w = w' :=
    Subtype.ext (LinearEquiv.ext fun ξ => ext_characterDifferential fun i => by
      obtain ⟨i, rfl⟩ := π.surjective i
      rw [h, h'])
  have hmul (π τ : Equiv.Perm (Fin n)) : f (π * τ) = f π * f τ :=
    hu (π * τ) (hf _) fun i ξ => (hf π (τ i) ((f τ).1 ξ)).trans (hf τ i ξ)
  have hinj : Function.Injective f := fun π τ h => Equiv.ext fun i =>
    eq_of_characterDifferential_eq (k := k) fun ξ => by
      obtain ⟨ξ, rfl⟩ := (f π).1.surjective ξ
      rw [hf, h, hf]
  have hsurj : Function.Surjective f := fun w => by
    obtain ⟨π, hπ⟩ := exists_perm w
    exact ⟨π, hu π (hf π) hπ⟩
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' f hmul) ⟨hinj, hsurj⟩, hf⟩

end HopfAlgebra.TorusWeyl
