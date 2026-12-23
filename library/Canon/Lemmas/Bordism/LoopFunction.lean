/-
Loop functions of a unitary surface theory: pure tensors, expansions, invariance and symmetry.
-/
import Canon.Lemmas.Bordism.CircleHilbertSpace
import Canon.Lemmas.Bordism.LoopSurface
import Canon.Lemmas.Bordism.PureTensor

/-!
# Loop functions: expansions, invariance and symmetry

Let `T` be a unitary topological quantum field theory in two dimensions and `H = T.H circle`.

* The pure tensors `x₁ ⊗ ⋯ ⊗ xₙ` of the vectors of an orthonormal basis of `H` form an
  orthonormal basis of the space of `n` circles, so the loop functions of genus zero are the
  sums of their coefficients times the pure tensors
  (`sum_discCoeff_smul`, `sum_cylinderCoeff_smul`, `sum_pantsCoeff_smul`), and the coefficients
  are determined by this (`discCoeff_eq_of_sum_smul` and its companions).
* The loop function `Z_{g,n}` is the partition function of every connected surface of genus `g`
  with `n` boundary circles (`Z_mk_eq_loopFunction`) and is fixed by the maps of all
  orientation-preserving diffeomorphisms of the `n` circles (`U_loopFunction`).
* Hence the coefficients `q_{ij}` and `C_{ijk}` do not change when two indices are exchanged
  (`cylinderCoeff_symm`, `pantsCoeff_swap_left`, `pantsCoeff_swap_right`), nor under any
  permutation of the indices (`apply_perm_two`, `apply_perm_three`).
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace BordismB

open ClosedOrientedManifold

namespace UnitarySurfaceTheory

variable (T : UnitarySurfaceTheory)

/-! ### Expansions of the loop functions of genus zero -/

section Coeff

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (T.H circle))

/-- The loop function of the disc is the sum of its coefficients times the basis vectors:
`Z_{0,1} = ∑ i, d_i x_i`. -/
theorem sum_discCoeff_smul :
    ∑ i, T.discCoeff b i • T.pureTensor ![b i] = T.loopFunction 0 1 :=
  T.sum_inner_pureTensor_one b _

/-- The loop function of the cylinder is the sum of its coefficients times the tensor products of
the basis vectors: `Z_{0,2} = ∑ i j, q_{ij} x_i ⊗ x_j`. -/
theorem sum_cylinderCoeff_smul :
    ∑ i, ∑ j, T.cylinderCoeff b i j • T.pureTensor ![b i, b j] = T.loopFunction 0 2 :=
  T.sum_inner_pureTensor_two b _

/-- The loop function of the sphere with three holes is the sum of its coefficients times the
tensor products of the basis vectors: `Z_{0,3} = ∑ i j k, C_{ijk} x_i ⊗ x_j ⊗ x_k`. -/
theorem sum_pantsCoeff_smul :
    ∑ i, ∑ j, ∑ k, T.pantsCoeff b i j k • T.pureTensor ![b i, b j, b k] =
      T.loopFunction 0 3 :=
  T.sum_inner_pureTensor_three b _

/-- The coefficients `d_i` are the only numbers with `Z_{0,1} = ∑ i, d_i x_i`. -/
theorem discCoeff_eq_of_sum_smul (c : ι → ℂ)
    (h : ∑ i, c i • T.pureTensor ![b i] = T.loopFunction 0 1) (i : ι) :
    T.discCoeff b i = c i := by
  rw [discCoeff, ← h, T.inner_pureTensor_sum_one]

/-- The coefficients `q_{ij}` are the only numbers with `Z_{0,2} = ∑ i j, q_{ij} x_i ⊗ x_j`. -/
theorem cylinderCoeff_eq_of_sum_smul (c : ι → ι → ℂ)
    (h : ∑ i, ∑ j, c i j • T.pureTensor ![b i, b j] = T.loopFunction 0 2) (i j : ι) :
    T.cylinderCoeff b i j = c i j := by
  rw [cylinderCoeff, ← h, T.inner_pureTensor_sum_two]

/-- The coefficients `C_{ijk}` are the only numbers with
`Z_{0,3} = ∑ i j k, C_{ijk} x_i ⊗ x_j ⊗ x_k`. -/
theorem pantsCoeff_eq_of_sum_smul (c : ι → ι → ι → ℂ)
    (h : ∑ i, ∑ j, ∑ k, c i j k • T.pureTensor ![b i, b j, b k] = T.loopFunction 0 3)
    (i j k : ι) : T.pantsCoeff b i j k = c i j k := by
  rw [pantsCoeff, ← h, T.inner_pureTensor_sum_three]

end Coeff

/-! ### Invariance -/

/-- **The loop function is the partition function of every connected surface of genus `g` with
`n` boundary circles.** -/
theorem Z_mk_eq_loopFunction {n : ℕ}
    (W : BordismB (ClosedOrientedManifold.empty 1) (BraidRep.tensorPow circle n))
    [ConnectedSpace W.carrier] {g : ℕ} (hg : ∀ c, genus W c = g) :
    T.Z (Hom.mk W) = T.loopFunction g n := by
  rw [Hom.mk_eq_loopSurface W hg, loopFunction]

/-- **The loop function is fixed by the maps of the orientation-preserving diffeomorphisms of
the `n` boundary circles**, in particular by those that permute the circles. -/
theorem U_loopFunction (g n : ℕ)
    (f : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (BraidRep.tensorPow circle n).carrier)
    (hf : (BraidRep.tensorPow circle n).orientation.Preserves
      (BraidRep.tensorPow circle n).orientation f) :
    T.U f hf (T.loopFunction g n) = T.loopFunction g n := by
  rw [loopFunction, T.U_Z_comp_ofDiffeo, loopSurface_comp_ofDiffeo]

/-! ### The disc -/

/-- The map of the diffeomorphism `S¹ ⊔ ∅ ≃ S¹` carries the loop function `Z_{0,1}` to the
partition function of the disc. -/
theorem U_sumEmpty_loopFunction :
    T.U (sumEmpty circle) (preserves_sumEmpty circle) (T.loopFunction 0 1) =
      T.Z (Hom.mk disc) := by
  have h : ((Hom.mk disc ≫ 𝟙 circle) ≫ (ρ_ circle).inv) ≫ (ρ_ circle).hom =
      (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) := by
    rw [Category.comp_id, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (T.U_Z_comp_ofDiffeo (sumEmpty circle) (preserves_sumEmpty circle)
    ((Hom.mk disc ≫ 𝟙 circle) ≫ (ρ_ circle).inv)).trans (congrArg T.Z h)

section Disc

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (T.H circle))

/-- The coefficient `d_i` is the inner product of `x_i` with the partition function of the
disc. -/
theorem discCoeff_eq_inner (i : ι) : T.discCoeff b i = inner ℂ (b i) (T.Z (Hom.mk disc)) := by
  have h := (T.U (sumEmpty circle) (preserves_sumEmpty circle)).inner_map_map
    (T.pureTensor ![b i]) (T.loopFunction 0 1)
  exact h.symm.trans
    (congrArg₂ (inner ℂ) (T.U_sumEmpty_pureTensor (b i)) T.U_sumEmpty_loopFunction)

/-- The partition function of the disc is `∑ i, d_i x_i` in the Hilbert space of the circle. -/
theorem sum_discCoeff_smul_basis : ∑ i, T.discCoeff b i • b i = T.Z (Hom.mk disc) := by
  simp only [discCoeff_eq_inner]
  exact b.sum_repr' _

/-- For a basis of vectors with `x_i* = x_i`, the coefficient `d_i` is the value of the bilinear
form of the circle on the partition function of the disc and `x_i`. -/
theorem discCoeff_eq_circleForm (hb : ∀ i, T.circleStar (b i) = b i) (i : ι) :
    T.discCoeff b i = T.circleForm (T.Z (Hom.mk disc)) (b i) := by
  have h : T.U circleInv preserves_circleInv (b i) = T.star circle (b i) := by
    conv_lhs => rw [← hb i]
    exact LinearIsometryEquiv.apply_symm_apply _ _
  rw [discCoeff_eq_inner]
  change _ = T.pairing circle (T.Z (Hom.mk disc)) (T.U circleInv preserves_circleInv (b i))
  rw [h, T.pairing_star]

end Disc

/-! ### Symmetry of the coefficients -/

section Symm

/-- The inner product of `x ⊗ y` with the loop function of two boundary circles does not change
when `x` and `y` are exchanged: a connected surface with two boundary circles is carried to a
surface of the same class by the exchange of the circles. -/
theorem inner_pureTensor_loopFunction_swap (g : ℕ) (x y : T.H circle) :
    inner ℂ (T.pureTensor ![x, y]) (T.loopFunction g 2) =
      inner ℂ (T.pureTensor ![y, x]) (T.loopFunction g 2) := by
  have h₁ : T.U (sumSwapFirst circle (empty 1)) (preserves_sumSwapFirst circle (empty 1))
      (T.pureTensor ![y, x]) = T.pureTensor ![x, y] :=
    T.U_sumSwapFirst circle (empty 1) y x (T.unit.symm 1)
  have h₂ : T.U (sumSwapFirst circle (empty 1)) (preserves_sumSwapFirst circle (empty 1))
      (T.loopFunction g 2) = T.loopFunction g 2 :=
    T.U_loopFunction g 2 _ _
  have h := (T.U (sumSwapFirst circle (empty 1))
    (preserves_sumSwapFirst circle (empty 1))).inner_map_map (T.pureTensor ![y, x])
      (T.loopFunction g 2)
  rw [h₁, h₂] at h
  exact h

/-- The inner product of `x ⊗ y ⊗ z` with the loop function of three boundary circles does not
change when `x` and `y` are exchanged. -/
theorem inner_pureTensor_loopFunction_swap_left (g : ℕ) (x y z : T.H circle) :
    inner ℂ (T.pureTensor ![x, y, z]) (T.loopFunction g 3) =
      inner ℂ (T.pureTensor ![y, x, z]) (T.loopFunction g 3) := by
  have h₁ : T.U (sumSwapFirst circle (BraidRep.tensorPow circle 1))
      (preserves_sumSwapFirst circle (BraidRep.tensorPow circle 1))
      (T.pureTensor ![y, x, z]) = T.pureTensor ![x, y, z] :=
    T.U_sumSwapFirst circle (BraidRep.tensorPow circle 1) y x (T.pureTensor ![z])
  have h₂ : T.U (sumSwapFirst circle (BraidRep.tensorPow circle 1))
      (preserves_sumSwapFirst circle (BraidRep.tensorPow circle 1))
      (T.loopFunction g 3) = T.loopFunction g 3 :=
    T.U_loopFunction g 3 _ _
  have h := (T.U (sumSwapFirst circle (BraidRep.tensorPow circle 1))
    (preserves_sumSwapFirst circle (BraidRep.tensorPow circle 1))).inner_map_map
      (T.pureTensor ![y, x, z]) (T.loopFunction g 3)
  rw [h₁, h₂] at h
  exact h

/-- The inner product of `x ⊗ y ⊗ z` with the loop function of three boundary circles does not
change when `y` and `z` are exchanged. -/
theorem inner_pureTensor_loopFunction_swap_right (g : ℕ) (x y z : T.H circle) :
    inner ℂ (T.pureTensor ![x, y, z]) (T.loopFunction g 3) =
      inner ℂ (T.pureTensor ![x, z, y]) (T.loopFunction g 3) := by
  have h₁ : T.U (sumCongr (Diffeomorph.refl (𝓡 1) circle.carrier ∞) (sumSwapFirst circle (empty 1)))
      (preserves_sumCongr (preserves_refl circle) (preserves_sumSwapFirst circle (empty 1)))
      (T.pureTensor ![x, z, y]) = T.pureTensor ![x, y, z] := by
    refine (T.U_sumCongr _ (preserves_refl circle) _ (preserves_sumSwapFirst circle (empty 1))
      x (T.pureTensor ![z, y])).trans ?_
    rw [T.U_refl]
    exact congrArg (fun v => T.tensor circle (BraidRep.tensorPow circle 2) (x ⊗ₜ[ℂ] v))
      (T.U_sumSwapFirst circle (empty 1) z y (T.unit.symm 1))
  have h₂ : T.U (sumCongr (Diffeomorph.refl (𝓡 1) circle.carrier ∞) (sumSwapFirst circle (empty 1)))
      (preserves_sumCongr (preserves_refl circle) (preserves_sumSwapFirst circle (empty 1)))
      (T.loopFunction g 3) = T.loopFunction g 3 :=
    T.U_loopFunction g 3 _ _
  have h := (T.U (sumCongr (Diffeomorph.refl (𝓡 1) circle.carrier ∞)
    (sumSwapFirst circle (empty 1))) (preserves_sumCongr (preserves_refl circle)
      (preserves_sumSwapFirst circle (empty 1)))).inner_map_map
        (T.pureTensor ![x, z, y]) (T.loopFunction g 3)
  rw [h₁, h₂] at h
  exact h

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (T.H circle))

/-- **The coefficients `q_{ij}` are symmetric**: the cylinder has a diffeomorphism that
exchanges its two boundary circles. -/
theorem cylinderCoeff_symm (i j : ι) : T.cylinderCoeff b i j = T.cylinderCoeff b j i :=
  T.inner_pureTensor_loopFunction_swap 0 (b i) (b j)

/-- **The coefficients `C_{ijk}` do not change when the first two indices are exchanged.** -/
theorem pantsCoeff_swap_left (i j k : ι) : T.pantsCoeff b i j k = T.pantsCoeff b j i k :=
  T.inner_pureTensor_loopFunction_swap_left 0 (b i) (b j) (b k)

/-- **The coefficients `C_{ijk}` do not change when the last two indices are exchanged.** -/
theorem pantsCoeff_swap_right (i j k : ι) : T.pantsCoeff b i j k = T.pantsCoeff b i k j :=
  T.inner_pureTensor_loopFunction_swap_right 0 (b i) (b j) (b k)

end Symm

end UnitarySurfaceTheory

/-! ### Functions that are unchanged by all permutations of their arguments -/

/-- A function of two arguments that is unchanged by their exchange is unchanged by every
permutation of them. -/
theorem apply_perm_two {α β : Type*} (q : α → α → β) (h : ∀ i j, q i j = q j i)
    (x : Fin 2 → α) (σ : Equiv.Perm (Fin 2)) : q (x (σ 0)) (x (σ 1)) = q (x 0) (x 1) := by
  have hσ : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
    revert σ
    decide
  rcases hσ with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [h₀, h₁]
  · rw [h₀, h₁, h]

/-- A function of three arguments that is unchanged by the exchange of the first two and by the
exchange of the last two is unchanged by every permutation of them. -/
theorem apply_perm_three {α β : Type*} (C : α → α → α → β) (h₁ : ∀ i j k, C i j k = C j i k)
    (h₂ : ∀ i j k, C i j k = C i k j) (x : Fin 3 → α) (σ : Equiv.Perm (Fin 3)) :
    C (x (σ 0)) (x (σ 1)) (x (σ 2)) = C (x 0) (x 1) (x 2) := by
  have hσ : (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨
      (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨ (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
      (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by
    revert σ
    decide
  rcases hσ with ⟨e₀, e₁, e₂⟩ | ⟨e₀, e₁, e₂⟩ | ⟨e₀, e₁, e₂⟩ | ⟨e₀, e₁, e₂⟩ | ⟨e₀, e₁, e₂⟩ |
    ⟨e₀, e₁, e₂⟩ <;> rw [e₀, e₁, e₂]
  · exact h₂ _ _ _
  · exact h₁ _ _ _
  · exact (h₂ _ _ _).trans (h₁ _ _ _)
  · exact (h₁ _ _ _).trans (h₂ _ _ _)
  · exact ((h₁ _ _ _).trans (h₂ _ _ _)).trans (h₁ _ _ _)

end BordismB
