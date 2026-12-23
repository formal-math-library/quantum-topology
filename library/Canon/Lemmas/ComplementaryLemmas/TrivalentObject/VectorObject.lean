/-
The vector representation of `SO(3)` is a trivalent object.
-/
import Canon.CategoryTheory.Monoidal.TrivalentObject
import Canon.Lemmas.ComplementaryLemmas.TrivalentObject.VectorRepresentation

/-!
# The vector representation of `SO(3)` as a trivalent object

In the representations of `SO(3)` over a field `k` of characteristic other than two the vector
representation `k³` is a trivalent object: the duality is the dot product and the product the cross
product.

* `ComplementaryLemmas.vectorTrivalent k`: this trivalent object.
-/

noncomputable section

namespace ComplementaryLemmas

open CategoryTheory MonoidalCategory Matrix TensorProduct

universe u

variable (k : Type u) [Field k]

/-- The vector representation as an object. -/
abbrev vectorObj : Rep.{u} k (specialOrthogonalGroup (Fin 3) k) := Rep.of (vectorRep k)

namespace VectorRep

variable {k}

/-- The dot product as a morphism. -/
def ev : vectorObj k ⊗ vectorObj k ⟶ 𝟙_ (Rep.{u} k (specialOrthogonalGroup (Fin 3) k)) :=
  Rep.ofHom ⟨TensorProduct.lift (dotProductBilin k k), fun A => TensorProduct.ext' fun v w =>
    dotProduct_apply A v w⟩

/-- The cross product as a morphism. -/
def cross : vectorObj k ⊗ vectorObj k ⟶ vectorObj k :=
  Rep.ofHom ⟨TensorProduct.lift crossProduct, fun A => TensorProduct.ext' fun v w =>
    cross_apply A v w⟩

/-- The sum of the squares of the standard basis is fixed. -/
theorem sum_single_apply (A : specialOrthogonalGroup (Fin 3) k) :
    ∑ i, vectorRep k A (Pi.single i 1) ⊗ₜ[k] vectorRep k A (Pi.single i 1) =
      ∑ i, Pi.single i (1 : k) ⊗ₜ[k] Pi.single i (1 : k) := by
  have h (i : Fin 3) : vectorRep k A (Pi.single i 1) = ∑ j, A.1 j i • Pi.single j (1 : k) := by
    ext l
    simp [apply, Finset.sum_apply, Pi.single_apply]
  have h1 (j l : Fin 3) : ∑ i, A.1 j i * A.1 l i = if j = l then 1 else 0 := by
    have := congrFun (congrFun (mul_transpose A) j) l
    rwa [mul_apply, one_apply] at this
  simp only [h, sum_tmul, tmul_sum, smul_tmul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h1, ite_smul, one_smul, zero_smul]
  simp

variable (k) in
/-- The sum of the squares of the standard basis. -/
def copairing : (Fin 3 → k) ⊗[k] (Fin 3 → k) := ∑ i, Pi.single i 1 ⊗ₜ[k] Pi.single i 1

/-- It is fixed. -/
theorem tprod_copairing (A : specialOrthogonalGroup (Fin 3) k) :
    (vectorRep k).tprod (vectorRep k) A (copairing k) = copairing k := by
  rw [copairing, map_sum]
  exact sum_single_apply A

/-- The sum of the squares of the standard basis as a morphism. -/
def coev : 𝟙_ (Rep.{u} k (specialOrthogonalGroup (Fin 3) k)) ⟶ vectorObj k ⊗ vectorObj k :=
  Rep.ofHom ⟨LinearMap.toSpanSingleton k _ (copairing k), fun A => LinearMap.ext_ring (by
    change (1 : k) • copairing k = (vectorRep k).tprod (vectorRep k) A ((1 : k) • copairing k)
    rw [one_smul, tprod_copairing])⟩

/-- The first triangle identity of the dot product. -/
theorem rTensor_copairing (v : Fin 3 → k) :
    LinearMap.rTensor (Fin 3 → k) (TensorProduct.lift (dotProductBilin k k))
      ((TensorProduct.assoc k _ _ _).symm (v ⊗ₜ[k] copairing k)) = (1 : k) ⊗ₜ[k] v := by
  rw [copairing, tmul_sum, map_sum, map_sum]
  have h (i : Fin 3) : LinearMap.rTensor (Fin 3 → k) (TensorProduct.lift (dotProductBilin k k))
      ((TensorProduct.assoc k _ _ _).symm
        (v ⊗ₜ[k] (Pi.single i (1 : k) ⊗ₜ[k] Pi.single i (1 : k)))) =
      (1 : k) ⊗ₜ[k] (Pi.single i (v i) : Fin 3 → k) := by
    rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, TensorProduct.lift.tmul,
      dotProductBilin_apply_apply, dotProduct_single, mul_one, ← mul_one (v i), ← smul_eq_mul (v i),
      smul_tmul, ← Pi.single_smul]
  rw [Finset.sum_congr rfl fun i _ => h i, ← tmul_sum, Finset.univ_sum_single]

/-- The second triangle identity of the dot product. -/
theorem lTensor_copairing (v : Fin 3 → k) :
    LinearMap.lTensor (Fin 3 → k) (TensorProduct.lift (dotProductBilin k k))
      (TensorProduct.assoc k _ _ _ (copairing k ⊗ₜ[k] v)) = v ⊗ₜ[k] (1 : k) := by
  rw [copairing, sum_tmul, map_sum, map_sum]
  have h (i : Fin 3) : LinearMap.lTensor (Fin 3 → k) (TensorProduct.lift (dotProductBilin k k))
      (TensorProduct.assoc k _ _ _
        ((Pi.single i (1 : k) ⊗ₜ[k] Pi.single i (1 : k)) ⊗ₜ[k] v)) =
      (Pi.single i (v i) : Fin 3 → k) ⊗ₜ[k] (1 : k) := by
    rw [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.lift.tmul,
      dotProductBilin_apply_apply, single_dotProduct, one_mul, ← mul_one (v i),
      ← smul_eq_mul (v i), ← smul_tmul, ← Pi.single_smul]
  rw [Finset.sum_congr rfl fun i _ => h i, ← sum_tmul, Finset.univ_sum_single]

/-- The dot product of the sum of the squares of the standard basis. -/
theorem coev_ev : coev (k := k) ≫ ev = (3 : k) • 𝟙 (𝟙_ _) := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext_ring ?_))
  have h : TensorProduct.lift (dotProductBilin k k) ((1 : k) • copairing k) = (3 : k) • (1 : k) := by
    rw [one_smul, copairing, map_sum]
    simp
  exact h

variable (k) in
/-- The vector representation is its own dual. -/
@[implicit_reducible]
def pairing : ExactPairing (vectorObj k) (vectorObj k) where
  coevaluation' := coev
  evaluation' := ev
  coevaluation_evaluation' := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun v a => ?_))
    change LinearMap.rTensor (Fin 3 → k) (TensorProduct.lift (dotProductBilin k k))
      ((TensorProduct.assoc k _ _ _).symm (v ⊗ₜ[k] (a • copairing k))) = (1 : k) ⊗ₜ[k] (a • v)
    rw [tmul_smul, map_smul, map_smul, rTensor_copairing, tmul_smul]
  evaluation_coevaluation' := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun a v => ?_))
    change LinearMap.lTensor (Fin 3 → k) (TensorProduct.lift (dotProductBilin k k))
      (TensorProduct.assoc k _ _ _ ((a • copairing k) ⊗ₜ[k] v)) = (a • v) ⊗ₜ[k] (1 : k)
    rw [← smul_tmul', map_smul, map_smul, lTensor_copairing, smul_tmul']

/-- The dual of the cross product as a morphism. -/
def cocross : vectorObj k ⟶ vectorObj k ⊗ vectorObj k :=
  (λ_ _).inv ≫ coev ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ cross

/-- The value of the dual of the cross product. -/
theorem cocross_apply (v : Fin 3 → k) :
    (cocross (k := k)).hom v = ∑ i, Pi.single i (1 : k) ⊗ₜ[k] (Pi.single i 1 ⨯₃ v) := by
  have h : (cocross (k := k)).hom v = LinearMap.lTensor (Fin 3 → k) (TensorProduct.lift crossProduct)
      (TensorProduct.assoc k _ _ _ (((1 : k) • copairing k) ⊗ₜ[k] v)) := rfl
  rw [h, one_smul, copairing, sum_tmul, map_sum, map_sum]
  rfl

/-- The cross product after its dual. -/
theorem cocross_cross : cocross (k := k) ≫ cross = (-2 : k) • 𝟙 (vectorObj k) := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
  have h : (cross (k := k)).hom ((cocross (k := k)).hom v) = (-2 : k) • v := by
    rw [cocross_apply, map_sum]
    have h1 (i : Fin 3) : (cross (k := k)).hom (Pi.single i (1 : k) ⊗ₜ[k] (Pi.single i 1 ⨯₃ v)) =
        Pi.single i (1 : k) ⨯₃ (Pi.single i 1 ⨯₃ v) := rfl
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three, _root_.cross_apply] <;> ring
  exact h

/-- The identity of the vector representation is not zero. -/
theorem id_ne_zero : 𝟙 (vectorObj k) ≠ 0 := fun h => by
  have h1 : (Pi.single 0 1 : Fin 3 → k) 0 = (0 : Fin 3 → k) 0 :=
    congrArg (fun f : vectorObj k ⟶ vectorObj k => f.hom (Pi.single 0 (1 : k)) 0) h
  rw [Pi.single_eq_same, Pi.zero_apply] at h1
  exact one_ne_zero h1

section Irreducible

variable [NeZero (2 : k)]

/-- The vector representation is simple. -/
theorem simple_vectorObj : Simple (vectorObj k) where
  mono_isIso_iff_nonzero {Y} f _ := by
    refine ⟨fun _ h => id_ne_zero ((IsIso.inv_hom_id f).symm.trans
      ((congrArg (fun g => inv f ≫ g) h).trans Limits.comp_zero)), fun h => ?_⟩
    have hW := eq_top_of_invariant (W := LinearMap.range f.hom.toLinearMap) (fun A v hv => by
      obtain ⟨y, rfl⟩ := hv
      exact ⟨Y.ρ A y, f.hom.isIntertwining _ _ A y⟩) (fun h0 => h
        (Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.range_eq_bot.1 h0))))
    have : Epi f := (Rep.epi_iff_surjective f).2 (LinearMap.range_eq_top.1 hW)
    exact isIso_of_mono_of_epi f

/-- The dual of the cross product is not zero. -/
theorem cocross_ne_zero : cocross (k := k) ≠ 0 := fun h => by
  have h1 := cocross_cross (k := k)
  rw [h, Limits.zero_comp] at h1
  exact id_ne_zero ((smul_eq_zero.1 h1.symm).resolve_left (neg_ne_zero.2 (NeZero.ne _)))

/-- The cross product is not zero. -/
theorem cross_ne_zero : cross (k := k) ≠ 0 := fun h => by
  have h1 := cocross_cross (k := k)
  rw [h, Limits.comp_zero] at h1
  exact id_ne_zero ((smul_eq_zero.1 h1.symm).resolve_left (neg_ne_zero.2 (NeZero.ne _)))

/-- There is no equivariant map from the trivial representation but zero. -/
theorem eq_zero_of_unit
    (f : 𝟙_ (Rep.{u} k (specialOrthogonalGroup (Fin 3) k)) ⟶ vectorObj k) : f = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext_ring ?_))
  exact eq_zero_of_fixed fun A => (f.hom.isIntertwining _ _ A (1 : k)).symm

/-- Every equivariant map from the square to the vector representation is a multiple of the cross
product. -/
theorem exists_smul_hom (f : vectorObj k ⊗ vectorObj k ⟶ vectorObj k) :
    ∃ a : k, f = a • cross := by
  obtain ⟨a, ha⟩ := exists_smul_cross (TensorProduct.curry f.hom.toLinearMap) fun A v w =>
    f.hom.isIntertwining _ _ A (v ⊗ₜ[k] w)
  exact ⟨a, Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun v w => ha v w))⟩

end Irreducible

end VectorRep

open VectorRep in
/-- The vector representation of `SO(3)` is a trivalent object. -/
def vectorTrivalent [NeZero (2 : k)] :
    TrivalentObject k (Rep.{u} k (specialOrthogonalGroup (Fin 3) k)) where
  X := vectorObj k
  simple := simple_vectorObj
  pairing := pairing k
  comul := cocross
  mul := cross
  comul_ne := cocross_ne_zero
  mul_ne := cross_ne_zero
  unit_hom := eq_zero_of_unit
  exists_smul_mul := exists_smul_hom

end ComplementaryLemmas

end
