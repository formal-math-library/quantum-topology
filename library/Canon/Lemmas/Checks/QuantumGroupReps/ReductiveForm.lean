/-
The Lie algebra of the maximal torus of a reductive group, with the forms of its quantum group.
-/
import Canon.Lemmas.RootSystem.CartanDet
import Canon.QuantumGroup.HadicWeightRep
import Canon.QuantumGroup.ReductiveDatum

/-!
# The torus of a reductive group and the forms on its weights

Let `G` be a connected reductive group with weight lattice `Λ`, given by its root datum.  The Lie
algebra of its maximal torus is the space `Λ →+ ℂ` of additive maps, on which a weight is a linear
form.  A bilinear form on the linear forms with `B (α_i, x) = (α_i · α_i / 2) ⟨x, α_i^∨⟩` makes the
weights and the simple roots the data of an h-adic quantum group.

* `Checks.QuantumGroupReps.weightForm`: a weight as a linear form on the Lie algebra of the torus.
* `Checks.QuantumGroupReps.IsRootForm G B`: the form `B` has these values.
* `Checks.QuantumGroupReps.isCartanForm_simpleRoot`: such a form has a symmetrized Cartan matrix.
* `Checks.QuantumGroupReps.exists_isSymm_apply_weightForm`: every form on the lattice extends.
* `Checks.QuantumGroupReps.exists_isRootForm_of_isFiniteType`: every reductive group has a form.
-/

open QuantumGroup

noncomputable section

namespace Checks.QuantumGroupReps

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]

/-- A weight as a linear form on the Lie algebra `Λ →+ ℂ` of the torus: the value at the weight. -/
def weightForm : Λ →+ Module.Dual ℂ (Λ →+ ℂ) where
  toFun x := { toFun := fun h => h x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_zero' := LinearMap.ext fun h => map_zero h
  map_add' x y := LinearMap.ext fun h => map_add h x y

/-- The linear form of a weight `x` takes `h` to its value at `x`. -/
@[simp]
theorem weightForm_apply (x : Λ) (h : Λ →+ ℂ) : weightForm x h = h x :=
  rfl

variable [Module.Free ℤ Λ]

/-- Different weights are different linear forms. -/
theorem weightForm_injective : Function.Injective (weightForm (Λ := Λ)) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  let b := Module.Free.chooseBasis ℤ Λ
  refine b.ext_elem fun i => ?_
  have h := LinearMap.congr_fun hx ((Int.castAddHom ℂ).comp (b.coord i).toAddMonoidHom)
  rw [map_zero, Finsupp.zero_apply]
  exact Int.cast_eq_zero.mp h

variable [Module.Finite ℤ Λ]

/-- The Lie algebra of the torus has finite dimension. -/
instance finiteDimensional_addMonoidHom : FiniteDimensional ℂ (Λ →+ ℂ) :=
  Module.Finite.equiv (addMonoidHomLequivInt ℂ).symm

variable (G : ReductiveDatum I Λ)

/-- The simple root `α_i` as a linear form on the Lie algebra of the torus. -/
abbrev simpleRoot (i : I) : Module.Dual ℂ (Λ →+ ℂ) :=
  weightForm (G.root i)

/-- The simple roots are weights. -/
instance fact_simpleRoot_mem : Fact (∀ i, simpleRoot G i ∈ (weightForm (Λ := Λ)).range) :=
  ⟨fun i => ⟨G.root i, rfl⟩⟩

/-- A symmetric bilinear form on the linear forms on the Lie algebra of the torus has the values
`B (α_i, x) = (α_i · α_i / 2) ⟨x, α_i^∨⟩` on the simple roots and the weights. -/
class IsRootForm (B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ))) : Prop where
  isSymm : B.IsSymm
  root_apply : ∀ i x, B (simpleRoot G i) (weightForm x) = G.rootPairing i x

variable {G} in
/-- The simple roots are linearly independent linear forms. -/
theorem linearIndependent_simpleRoot : LinearIndependent ℂ (simpleRoot G) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
  have h1 : (G.cartan.cartan.map (Int.cast : ℤ → ℂ)).mulVec g = 0 := by
    ext i
    have h := LinearMap.congr_fun hg ((Int.castAddHom ℂ).comp (G.coroot i))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, weightForm_apply, AddMonoidHom.comp_apply,
      G.coroot_root, Int.coe_castAddHom, LinearMap.zero_apply, smul_eq_mul] at h
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine congrFun (Matrix.eq_zero_of_mulVec_eq_zero ?_ h1)
  have h2 := G.isFiniteType.det_cartan_pos.ne'
  rw [← Int.cast_det]
  exact_mod_cast h2

/-- The square length of a simple root is `2 d_i`. -/
theorem apply_simpleRoot_self (B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ)))
    [IsRootForm G B] (i : I) : B (simpleRoot G i) (simpleRoot G i) = 2 * G.cartan.d i := by
  rw [IsRootForm.root_apply, G.rootPairing_root, G.cartan.cartan_diag]
  push_cast
  ring

/-- **The weights and the simple roots of a reductive group are the data of an h-adic quantum
group**, for every form with the values `(α_i · α_i / 2) ⟨x, α_i^∨⟩`. -/
instance isCartanForm_simpleRoot (B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ)))
    [h : IsRootForm G B] : IsCartanForm B (simpleRoot G) where
  isSymm := h.isSymm
  linearIndependent := linearIndependent_simpleRoot
  root_self_ne_zero i := by
    rw [apply_simpleRoot_self]
    exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (G.cartan.d_pos i).ne')
  exists_coroot i := exists_coroot_of_finiteDimensional B (by
    rw [apply_simpleRoot_self]
    exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (G.cartan.d_pos i).ne'))
  cartan_nonpos i j hij := by
    have hd : (G.cartan.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (G.cartan.d_pos i).ne'
    refine ⟨(-G.cartan.cartan i j).toNat, ?_⟩
    have h1 : (((-G.cartan.cartan i j).toNat : ℤ) : ℂ) = ((-G.cartan.cartan i j : ℤ) : ℂ) :=
      congrArg _ (Int.toNat_of_nonneg (neg_nonneg.mpr (G.cartan.cartan_nonpos i j hij)))
    rw [Int.cast_natCast] at h1
    rw [apply_simpleRoot_self, h.root_apply, G.rootPairing_root, h1]
    push_cast
    field_simp

/-- **Every form on the weight lattice extends.**  A symmetric bilinear form on `Λ` with values in
`(1/d) ℤ`, given by its multiple `d B`, is the restriction of a form on the linear forms on the Lie
algebra of the torus. -/
theorem exists_isSymm_apply_weightForm {d : ℤ} (hd : d ≠ 0) (form : Λ →+ Λ →+ ℤ)
    (hsymm : ∀ x y, form x y = form y x) :
    ∃ B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ)), B.IsSymm ∧
      ∀ x y, (d : ℂ) * B (weightForm x) (weightForm y) = form x y := by
  let b := Module.Free.chooseBasis ℤ Λ
  let e := fun i => (Int.castAddHom ℂ).comp (b.coord i).toAddMonoidHom
  let B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ)) :=
    ∑ i, ∑ j, ((form (b i) (b j) : ℂ) / d) •
      (LinearMap.mul ℂ ℂ).compl₁₂ (Module.Dual.eval ℂ _ (e i)) (Module.Dual.eval ℂ _ (e j))
  have hB : ∀ l m, B l m = ∑ i, ∑ j, (form (b i) (b j) : ℂ) / d * (l (e i) * m (e j)) :=
    fun l m => by simp [B]
  have hd' : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
  refine ⟨B, ⟨fun l m => ?_⟩, fun x y => ?_⟩
  · rw [hB, hB, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hsymm, mul_comm (l _)]
  have h1 : form x y = ∑ i, ∑ j, form (b i) (b j) * (b.repr x i * b.repr y j) := by
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, hB]
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (d : ℂ) * ((form (b i) (b j) : ℂ) / d * ((b.repr x i : ℂ) * (b.repr y j : ℂ))) = _
  field_simp

variable {G} in
/-- A form on the weight lattice with `B (x, α_i) = (α_i · α_i / 2) ⟨x, α_i^∨⟩` extends to such a
form. -/
theorem exists_isRootForm {d : ℤ} (hd : d ≠ 0) (form : Λ →+ Λ →+ ℤ)
    (hsymm : ∀ x y, form x y = form y x)
    (hroot : ∀ (x : Λ) (i : I), form x (G.root i) = d * G.rootPairing i x) :
    ∃ B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ)), IsRootForm G B ∧
      ∀ x y, (d : ℂ) * B (weightForm x) (weightForm y) = form x y := by
  obtain ⟨B, hB, hval⟩ := exists_isSymm_apply_weightForm hd form hsymm
  refine ⟨B, ⟨hB, fun i x => mul_left_cancel₀ (Int.cast_ne_zero.mpr hd : (d : ℂ) ≠ 0)
    ((hval _ _).trans ?_)⟩, hval⟩
  rw [hsymm, hroot]
  push_cast
  rfl

/-- **Every reductive group has such a form**, which need not have rational values. -/
theorem exists_isRootForm_of_isFiniteType :
    ∃ B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ)), IsRootForm G B := by
  classical
  let A : Matrix I I ℂ := G.cartan.cartan.map (Int.cast : ℤ → ℂ)
  let P : Matrix I I ℂ := Matrix.diagonal fun i => (G.cartan.d i : ℂ)
  let S : Matrix I I ℂ := P * A⁻¹
  have hA : IsUnit A.det := by
    have h := G.isFiniteType.det_cartan_pos.ne'
    rw [← Int.cast_det, isUnit_iff_ne_zero]
    exact_mod_cast h
  have hPA : P * A = A.transpose * P := by
    ext i j
    have h := congrArg (Int.cast : ℤ → ℂ) (G.cartan.symm i j)
    push_cast at h
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply, mul_comm (A j i)]
    exact h
  have hAS : A.transpose * S = P := by
    rw [← mul_assoc, ← hPA, mul_assoc, Matrix.mul_nonsing_inv A hA, mul_one]
  have hS : S.transpose = S := by
    have hA' : IsUnit A.transpose.det := by rwa [Matrix.det_transpose]
    have h1 : A.transpose * S.transpose = A.transpose * S := by
      rw [hAS, ← Matrix.transpose_mul, mul_assoc, Matrix.nonsing_inv_mul A hA, mul_one,
        Matrix.diagonal_transpose]
    rw [← Matrix.nonsing_inv_mul_cancel_left A.transpose S.transpose hA', h1,
      Matrix.nonsing_inv_mul_cancel_left A.transpose S hA']
  let e := fun i => (Int.castAddHom ℂ).comp (G.coroot i)
  let B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ)) := ∑ i, ∑ j, S i j •
    (LinearMap.mul ℂ ℂ).compl₁₂ (Module.Dual.eval ℂ _ (e i)) (Module.Dual.eval ℂ _ (e j))
  have hB : ∀ l m, B l m = ∑ i, ∑ j, S i j * (l (e i) * m (e j)) := fun l m => by simp [B]
  refine ⟨B, ⟨⟨fun l m => ?_⟩, fun k x => ?_⟩⟩
  · rw [hB, hB, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [mul_comm (l _), ← Matrix.transpose_apply S, hS]
  · have h1 : ∀ j, ∑ i, S i j * simpleRoot G k (e i) = P k j := fun j => by
      rw [← hAS, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Matrix.transpose_apply, weightForm_apply, AddMonoidHom.comp_apply,
        G.coroot_root]
      rfl
    rw [hB, Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, h1]
    have hP : ∀ j, P k j = if k = j then (G.cartan.d k : ℂ) else 0 := fun j =>
      Matrix.diagonal_apply ..
    simp [hP, ReductiveDatum.rootPairing, e]

end Checks.QuantumGroupReps

end
