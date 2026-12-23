/-
The point labels of the orbifold datum of a spherical fusion category and the F-matrix.
-/
import Canon.Lemmas.FurtherTheory.DefectTQFT.PointWeights
import Canon.Lemmas.StateSum.TwoThree
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# The weights of the points and the matrix of the associator

In chosen bases the associator of a spherical fusion category expresses a tree that opens on the
right by those that open on the left.  The coefficients are the F-matrix, and the weights of the
points of the orbifold datum are its entries divided by dimensions.

## Main results

* `DefectTQFT.eq_sum_smul_map_comp_iff`: the coefficients of a morphism in terms of traces.
* `DefectTQFT.associator_hom_comp_eq_sum_iff`, `DefectTQFT.associator_inv_comp_eq_sum_iff`: the
  weights and the matrices of the associator and its inverse.
-/

open CategoryTheory MonoidalCategory TensorNetwork StateSum
open FurtherTheory.AssociatorBlocks FurtherTheory.PointWeights

universe u u₁ v₁

namespace DefectTQFT

section Expansion

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {J : Type*} [Fintype J] {S : J → C}
  (hS : IsSplittingFamily k S) (hC : IsNonDegenerate C) (G : C ⥤ C) [G.Additive] [G.Linear k]
  {Z W : C} {ι κ : J → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Fintype (κ j)]
  [∀ j, DecidableEq (κ j)] {b : ∀ j, Module.Basis (ι j) k (S j ⟶ Z)} {b' : ∀ j, ι j → (Z ⟶ S j)}
  (hb : ∀ j, IsTraceDual (k := k) (b j) (b' j))
  {d : ∀ j, Module.Basis (κ j) k (W ⟶ G.obj (S j))} {d' : ∀ j, κ j → (G.obj (S j) ⟶ W)}
  (hd : ∀ j, IsTraceDual (k := k) (d j) (d' j))

include hS hC hb hd

/-- **Coordinates of a morphism out of the image of a functor.**  With bases of the morphisms from
the members of a splitting family and their trace duals, a morphism is a sum of composites of duals
in one way, and its coefficients are traces. -/
theorem eq_sum_smul_map_comp_iff (X : G.obj Z ⟶ W) (F : ∀ j, ι j → κ j → k) :
    X = ∑ j, ∑ i, ∑ m, F j i m • (G.map (b' j i) ≫ d' j m) ↔
      ∀ j i m, F j i m = sphericalTrace k (S j) (𝟙 (S j)) *
        sphericalTrace k W (d j m ≫ G.map (b j i) ≫ X) := by
  have hcomp (j i i') : sphericalTrace k (S j) (𝟙 (S j)) • (b j i ≫ b' j i') =
      (if i = i' then 1 else 0 : k) • 𝟙 (S j) := by
    obtain ⟨x, hx⟩ := hS.exists_smul_id_eq j (b j i ≫ b' j i')
    have h := hb j i i'
    rw [← hx, map_smul, smul_eq_mul] at h
    rw [← hx, smul_smul, mul_comm, h]
  refine ⟨fun h j i m => ?_, fun h => ?_⟩
  · have key : sphericalTrace k (S j) (𝟙 (S j)) • (G.map (b j i) ≫ X) =
        ∑ m, F j i m • d' j m := by
      rw [h, Preadditive.comp_sum, Finset.smul_sum, Finset.sum_eq_single j, Preadditive.comp_sum,
        Finset.smul_sum, Finset.sum_eq_single i, Preadditive.comp_sum, Finset.smul_sum]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Linear.comp_smul, smul_comm, ← G.map_comp_assoc, ← Linear.smul_comp, ← G.map_smul,
          hcomp, if_pos rfl, one_smul, G.map_id, Category.id_comp]
      · intro i' _ hi
        rw [Preadditive.comp_sum, Finset.smul_sum]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [Linear.comp_smul, smul_comm, ← G.map_comp_assoc, ← Linear.smul_comp, ← G.map_smul,
          hcomp, if_neg hi.symm, zero_smul, G.map_zero, Limits.zero_comp, smul_zero]
      · exact fun hi => absurd (Finset.mem_univ i) hi
      · intro j' _ hj
        simp only [Preadditive.comp_sum, Finset.smul_sum, Linear.comp_smul]
        refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun m _ => ?_
        rw [← G.map_comp_assoc, hS.eq_zero_of_ne hj.symm (b j i ≫ b' j' i'), G.map_zero,
          Limits.zero_comp, smul_zero, smul_zero]
      · exact fun hj => absurd (Finset.mem_univ j) hj
    rw [← smul_eq_mul, ← map_smul, ← Linear.comp_smul, key]
    simp only [Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul, hd j m, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · have h₁ := sum_tr_id_smul_sum_comp (sphericalTrace k) hS Z (fun j => b j) b' fun j =>
      isDualPair (hb j) hC
    calc X = G.map (𝟙 Z) ≫ X := by rw [G.map_id, Category.id_comp]
      _ = ∑ j, ∑ i, sphericalTrace k (S j) (𝟙 (S j)) • (G.map (b' j i) ≫ G.map (b j i) ≫ X) := by
        rw [← h₁]
        simp only [Functor.map_sum, Functor.map_smul, Functor.map_comp, Preadditive.sum_comp,
          Linear.smul_comp, Category.assoc, Finset.smul_sum]
      _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        conv_lhs => rw [← (isDualPair (hd j) hC).2 (G.map (b j i) ≫ X)]
        simp only [tracePairing_apply, Preadditive.comp_sum, Linear.comp_smul, Finset.smul_sum,
          smul_smul, h]

end Expansion

section Weights

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {N : ℕ} {S : Fin N → C}
  (hS : ∀ i, IsSimpleObject k (S i)) (hC : IsSemisimpleSpherical k C)
  (hne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
  (hall : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i))
  {δ : ∀ a b c, Fin (Module.finrank k (S b ⟶ S a ⊗ S c)) → (S a ⊗ S c ⟶ S b)}
  (hδ : ∀ a b c, IsTraceDual (k := k) (basis k S a b c) (δ a b c)) (a b c d e f : Fin N)

include hC hne hall hδ

/-- **The map `α` has the entries `d⁻¹ F`.**  The numbers `F` are the matrix of the associator in
the bases `δ`, that is, they express a tree that opens on the right by those that open on the left,
if and only if the weight of the positive point is `F` divided by the dimension of the inner edge of
the new tree. -/
theorem associator_hom_comp_eq_sum_iff (p q)
    (F : ∀ e, Fin (Module.finrank k (S e ⟶ S d ⊗ S c)) →
      Fin (Module.finrank k (S f ⟶ S e ⊗ S a)) → k) :
    (α_ (S d) (S c) (S a)).hom ≫ S d ◁ δ c b a q ≫ δ d f b p =
        ∑ e, ∑ r, ∑ t, F e r t • (δ d e c r ▷ S a ≫ δ e f a t) ↔
      ∀ e r t, sphericalPointWeight S hS 1
          ![⟨(d, e, c), r⟩, ⟨(d, f, b), p⟩, ⟨(e, f, a), t⟩, ⟨(c, b, a), q⟩] =
        (PivotalCategoryB.scalarDim k (S e))⁻¹ * F e r t := by
  refine (eq_sum_smul_map_comp_iff (hC.isSplittingFamily hS hne hall) hC.2.1 (tensorRight (S a))
    (fun e => hδ d e c) (fun e => hδ e f a) _ F).trans
      (forall_congr' fun e => forall_congr' fun r => forall_congr' fun t => ?_)
  have h := scalarDim_ne_zero_of_isSimpleObject k
    (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)) hC.2.1 (hS e)
  rw [weight_one hS hδ hC.2.1, eq_inv_mul_iff_mul_eq₀ h, sphericalTrace_id, eq_comm]
  rfl

/-- **The map `ᾱ` has the entries `d⁻¹ F⁻¹`.**  The numbers `F` are the matrix of the inverse
associator in the bases `δ` if and only if the weight of the negative point is `F` divided by the
dimension of the inner edge of the new tree. -/
theorem associator_inv_comp_eq_sum_iff (r t)
    (F : ∀ b, Fin (Module.finrank k (S b ⟶ S c ⊗ S a)) →
      Fin (Module.finrank k (S f ⟶ S d ⊗ S b)) → k) :
    (α_ (S d) (S c) (S a)).inv ≫ δ d e c r ▷ S a ≫ δ e f a t =
        ∑ b, ∑ q, ∑ p, F b q p • (S d ◁ δ c b a q ≫ δ d f b p) ↔
      ∀ b q p, sphericalPointWeight S hS (-1)
          ![⟨(d, e, c), r⟩, ⟨(d, f, b), p⟩, ⟨(e, f, a), t⟩, ⟨(c, b, a), q⟩] =
        (PivotalCategoryB.scalarDim k (S b))⁻¹ * F b q p := by
  refine (eq_sum_smul_map_comp_iff (hC.isSplittingFamily hS hne hall) hC.2.1 (tensorLeft (S d))
    (fun b => hδ c b a) (fun b => hδ d f b) _ F).trans
      (forall_congr' fun b => forall_congr' fun q => forall_congr' fun p => ?_)
  have h := scalarDim_ne_zero_of_isSimpleObject k
    (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)) hC.2.1 (hS b)
  rw [weight_neg_one hS hδ hC.2.1, eq_inv_mul_iff_mul_eq₀ h, sphericalTrace_id, eq_comm]
  rfl

end Weights

end DefectTQFT
