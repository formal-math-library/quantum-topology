import Canon.AlgebraicTopology.Spectrum.Orthogonal.Examples
import Canon.Lemmas.ComplementaryLemmas.InvertedRing.Permute
import Canon.Lemmas.GlobalKTheory.ConfigurationTopology

/-!
# Connective K-theory is commutative

The product of connective K-theory is commutative, up to the exchange of the two blocks of
coordinates. So all maps from spheres to its levels are central, and the same holds for real
connective K-theory, whose levels lie in those of complex K-theory.
-/

open OnePoint
open scoped TensorProduct Matrix

namespace ComplementaryLemmas

variable (K : ConnectiveKTheory) {n m k : ℕ}

/-- The product of two elements of the labels of connective K-theory. -/
noncomputable def labelMul (n m : ℕ) : K.Sym n →ₗ[ℂ] K.Sym m →ₗ[ℂ] K.Sym (n + m) :=
  (TensorProduct.mk ℂ (K.Sym n) (K.Sym m)).compr₂
    ((K.symEquiv (n + m)).toLinearMap ∘ₗ (ConnectiveKTheory.symAppend n m).toLinearMap ∘ₗ
      TensorProduct.map (K.symEquiv n).symm.toLinearMap (K.symEquiv m).symm.toLinearMap)

/-- The subspaces of a product are the products of the subspaces. -/
theorem space_μ (x : K.X n) (y : K.X m) (v : Fin n → ℝ) (w : Fin m → ℝ) :
    OrthogonalConfiguration.space (K.level (n + m) (K.μ n m (n + m) rfl x y))
        ((Fin.append v w : Fin (n + m) → ℝ) : OnePoint (Fin (n + m) → ℝ)) =
      Submodule.map₂ (labelMul K n m) (OrthogonalConfiguration.space (K.level n x) v)
        (OrthogonalConfiguration.space (K.level m y) w) := by
  classical
  rw [K.level_μ]
  have h : OrthogonalConfiguration.space (LabelledConfiguration.mul ∞
      (fun a b => sphereSmash n m (a, b)) (K.level n x) (K.level m y))
      ((Fin.append v w : Fin (n + m) → ℝ) : OnePoint (Fin (n + m) → ℝ)) =
      Submodule.map₂ (TensorProduct.mk ℂ (K.Sym n) (K.Sym m))
        (OrthogonalConfiguration.space (K.level n x) v)
        (OrthogonalConfiguration.space (K.level m y) w) := by
    refine (if_neg (coe_ne_infty _)).trans (le_antisymm (iSup_le ?_) ?_)
    · rintro ⟨⟨a, c⟩, hac⟩
      induction a using OnePoint.rec with
      | infty => exact absurd hac.symm (coe_ne_infty _)
      | coe a =>
        induction c using OnePoint.rec with
        | infty => exact absurd hac.symm (coe_ne_infty _)
        | coe c =>
          have h : Fin.append a c = Fin.append v w := coe_injective hac
          obtain rfl : a = v := funext fun i => by simpa using congrFun h (Fin.castAdd m i)
          obtain rfl : c = w := funext fun i => by simpa using congrFun h (Fin.natAdd n i)
          exact le_rfl
    · exact le_iSup (fun p : {p : OnePoint (Fin n → ℝ) × OnePoint (Fin m → ℝ) //
        sphereSmash n m (p.1, p.2) = ((Fin.append v w : Fin (n + m) → ℝ) : OnePoint _)} =>
          Submodule.map₂ (TensorProduct.mk ℂ (K.Sym n) (K.Sym m))
            (OrthogonalConfiguration.space (K.level n x) p.1.1)
            (OrthogonalConfiguration.space (K.level m y) p.1.2)) ⟨(v, w), rfl⟩
  rw [h, Submodule.map_map₂]
  rfl

/-- A bijection of the variables of two symmetric algebras. -/
noncomputable def symReindex (e : Fin n ≃ Fin k) :
    SymmetricAlgebra ℂ (EuclideanSpace ℂ (Fin n)) →ₐ[ℂ]
      SymmetricAlgebra ℂ (EuclideanSpace ℂ (Fin k)) :=
  SymmetricAlgebra.lift (SymmetricAlgebra.ι ℂ _ ∘ₗ
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearEquiv.toLinearMap)

/-- A permutation matrix permutes the coordinates of a vector. -/
theorem permOrthogonal_mulVec (γ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    (permOrthogonal γ).1 *ᵥ v = v ∘ γ.symm := by
  simp only [permOrthogonal, Matrix.permMatrixHom_apply]
  exact Matrix.permMatrix_mulVec _

/-- A permutation matrix permutes the variables of the symmetric algebra. -/
theorem symMap_permOrthogonal (γ : Equiv.Perm (Fin n)) :
    ConnectiveKTheory.symMap (permOrthogonal γ).1 = symReindex γ := by
  refine congrArg SymmetricAlgebra.lift (congrArg (SymmetricAlgebra.ι ℂ _ ∘ₗ ·) ?_)
  refine LinearMap.ext fun v => WithLp.ofLp_injective _ (funext fun i => ?_)
  simp [permOrthogonal, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.Perm.inv_def, apply_ite]

/-- The subspaces of a moved point are the moved subspaces. -/
theorem space_permute (e : Fin n ≃ Fin k) (x : K.X n) (w : Fin k → ℝ) :
    OrthogonalConfiguration.space (K.level k (permute K.toMatrixGroupRingSpectrum e x))
        (w : OnePoint (Fin k → ℝ)) =
      (OrthogonalConfiguration.space (K.level n x) ((w ∘ e : Fin n → ℝ) : OnePoint _)).map
        ((K.symEquiv k).toLinearMap ∘ₗ (symReindex e).toLinearMap ∘ₗ
          (K.symEquiv n).symm.toLinearMap) := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
  rw [permute_perm]
  have h := K.level_act n (permOrthogonal e) x ((w ∘ e : Fin n → ℝ) : OnePoint _)
  rw [OnePoint.map_some, permOrthogonal_mulVec, symMap_permOrthogonal, Function.comp_assoc,
    Equiv.self_comp_symm, Function.comp_id] at h
  exact h

/-- The moved variables. -/
theorem symReindex_single (e : Fin n ≃ Fin k) (i : Fin n) :
    symReindex e (SymmetricAlgebra.ι ℂ _ (EuclideanSpace.single i 1)) =
      SymmetricAlgebra.ι ℂ _ (EuclideanSpace.single (e i) 1) := by
  simp [symReindex]

/-- The exchange of the two blocks of variables exchanges the two factors of a product. -/
theorem symReindex_symAppend (a : SymmetricAlgebra ℂ (EuclideanSpace ℂ (Fin n)))
    (c : SymmetricAlgebra ℂ (EuclideanSpace ℂ (Fin m))) :
    symReindex finAddFlip (ConnectiveKTheory.symAppend m n (c ⊗ₜ a)) =
      ConnectiveKTheory.symAppend n m (a ⊗ₜ c) := by
  have h₁ : ((symReindex (finAddFlip : Fin (m + n) ≃ Fin (n + m))).comp
      ((ConnectiveKTheory.symAppend m n).comp Algebra.TensorProduct.includeRight)) =
      (ConnectiveKTheory.symAppend n m).comp Algebra.TensorProduct.includeLeft :=
    SymmetricAlgebra.algHom_ext ((EuclideanSpace.basisFun (Fin n) ℂ).toBasis.ext fun i => by
      simp [ConnectiveKTheory.symAppend, symReindex_single])
  have h₂ : ((symReindex (finAddFlip : Fin (m + n) ≃ Fin (n + m))).comp
      ((ConnectiveKTheory.symAppend m n).comp Algebra.TensorProduct.includeLeft)) =
      (ConnectiveKTheory.symAppend n m).comp Algebra.TensorProduct.includeRight :=
    SymmetricAlgebra.algHom_ext ((EuclideanSpace.basisFun (Fin m) ℂ).toBasis.ext fun i => by
      simp [ConnectiveKTheory.symAppend, symReindex_single])
  have h₃ := DFunLike.congr_fun h₁ a
  have h₄ := DFunLike.congr_fun h₂ c
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply] at h₃ h₄
  rw [← mul_one c, ← one_mul a, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, map_mul, h₃, h₄,
    ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]

/-- Every point of connective K-theory is central. -/
theorem isCentralPoint_connective (x : K.X n) :
    IsCentralPoint (A := K.toMatrixGroupRingSpectrum) x := fun m y => by
  refine (K.level (n + m)).injective (OrthogonalConfiguration.ext (funext fun u => ?_))
  induction u using OnePoint.rec with
  | infty =>
    exact (OrthogonalConfiguration.space_basepoint _).trans
      (OrthogonalConfiguration.space_basepoint _).symm
  | coe u =>
    obtain ⟨v, w, rfl⟩ : ∃ (v : Fin n → ℝ) (w : Fin m → ℝ), Fin.append v w = u :=
      ⟨_, _, Fin.append_castAdd_natAdd⟩
    have e : Fin.append v w ∘ (finAddFlip : Fin (m + n) ≃ Fin (n + m)) = Fin.append w v := by
      funext i
      induction i using Fin.addCases <;> simp
    refine (space_μ K x y v w).trans (Eq.trans ?_ (space_permute K _ _ _).symm)
    rw [e]
    refine Eq.trans ?_ (congrArg (Submodule.map _) (space_μ K y x w v).symm)
    rw [Submodule.map_map₂, ← Submodule.map₂_flip]
    refine congrArg (fun f => Submodule.map₂ f _ _)
      (LinearMap.ext fun c => LinearMap.ext fun a => ?_)
    simp [labelMul, symReindex_symAppend]

/-- Maps of ring spectra preserve moved points. -/
theorem map_permute {A B : OrthogonalRingSpectrum.{0}} (φ : MatrixGroupRingSpectrum.Hom A B)
    (e : Fin n ≃ Fin k) (x : A.X n) : φ.f k (permute A e x) = permute B e (φ.f n x) := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
  exact φ.f_act _ _ _

variable {K} {ko : OrthogonalRingSpectrum.{0}}

/-- Every point of real connective K-theory is central. -/
theorem isCentralPoint_real (c : K.Complexification ko) (x : ko.X n) :
    IsCentralPoint x := fun m y => by
  refine (c.isEmbedding (n + m)).injective ?_
  rw [map_permute]
  refine (c.toHom.f_μ _ _ _ _ _ _).trans ((isCentralPoint_connective K _ _ _).trans ?_)
  exact congrArg (permute _ _) (c.toHom.f_μ _ _ _ _ _ _).symm

/-- The levels of real connective K-theory are Hausdorff. -/
theorem t2Space_real (c : K.Complexification ko) (n : ℕ) : T2Space (ko.X n) := by
  have : T2Space (LabelledConfiguration (K.Sym n) (OnePoint (Fin n → ℝ)) ∞) :=
    GlobalKTheory.Config.t2Space
  have : T2Space (K.X n) := (K.level n).symm.t2Space
  exact (c.isEmbedding n).t2Space

end ComplementaryLemmas
