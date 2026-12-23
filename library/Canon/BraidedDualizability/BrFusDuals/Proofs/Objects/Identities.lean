import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.UnitProducts

/-!
# Points and copoints tensored with identities

The product of an identity with a point is the identity of the product restricted along an
inclusion, and the product of a point or a copoint with the identity of the vector spaces is that
point or copoint, in the products that are unit constraints.

## Main results

* `BraidedDualizability.Objects.product_id_point`, `product_point_id`, `product_id_copoint`,
  `product_copoint_id`
* `BraidedDualizability.Objects.product_point_vect`, `product_vect_point`,
  `product_copoint_vect`, `product_vect_copoint`
-/

open CategoryTheory Limits MonoidalCategory
open Canon.Bridge.PrTensorCells PrTensor

namespace BraidedDualizability.Objects

universe u

variable {k : Type u} [Field k] {X Y P : BrTensCat k} (π : BrTensCat.Product X Y P)
  {U : BrTensCat.Product X (BrTensCat.vect k) X} (hU : IsRightUnitProduct U.functor)
  {W : BrTensCat.Product (BrTensCat.vect k) Y Y} (hW : IsLeftUnitProduct W.functor)

attribute [local instance] brBraided PrTensor.sectLMonoidal PrTensor.sectRMonoidal

/-- The identity functor is cocontinuous and linear. -/
theorem isCocontinuousLinear_id (Z : BrTensCat k) :
    Canon.IsCocontinuousLinear k (𝟭 (br Z).carrier) :=
  ⟨inferInstanceAs (𝟭 (br Z).carrier).Additive, inferInstanceAs ((𝟭 (br Z).carrier).Linear k),
    inferInstanceAs (PreservesColimitsOfSize.{u, u} (𝟭 (br Z).carrier))⟩

/-- The translated identity is the regular central algebra. -/
theorem algBack_id (Z : BrTensCat k) :
    algBack (Canon.CentralAlgebra.id (br Z)) = CentralAlg.regular Z :=
  rfl

include hU

/-- An identity times a point is the identity of the product restricted to the first factor. -/
theorem product_id_point : Nonempty (CentralAlg.Product (CentralAlg.regular X)
    (algBack (point Y)) U π
    (algBack (restrictSource (Canon.CentralAlgebra.id (br P)) (inFst π)
      (isCocontinuousLinear_inFst π)))) := by
  obtain ⟨e, he⟩ := exists_inFst_iso hU
  obtain ⟨b, hb⟩ := exists_vect_iso (inSnd U ⋙ inFst π) (scalars Y ⋙ inSnd π)
    ((isCocontinuousLinear_inSnd U).comp (isCocontinuousLinear_inFst π))
    ((isCocontinuousLinear_scalars Y).comp (isCocontinuousLinear_inSnd π))
  exact exists_product_source U π (F := 𝟭 (br X).carrier) (F' := scalars Y) (H := inFst π)
    (isCocontinuousLinear_id X) (isCocontinuousLinear_scalars Y) (isCocontinuousLinear_inFst π)
    (Functor.isoWhiskerRight e (inFst π)) b (by dsimp; infer_instance) hb
    (restrictSourceIdIso _ _) (CentralStructureIso.refl _)

/-- An identity times a copoint is the identity of the product restricted to the first
factor. -/
theorem product_id_copoint : Nonempty (CentralAlg.Product (CentralAlg.regular X)
    (algBack (copoint Y)) π U
    (algBack (restrictTarget (Canon.CentralAlgebra.id (br P)) (inFst π)
      (isCocontinuousLinear_inFst π)))) := by
  obtain ⟨e, he⟩ := exists_inFst_iso hU
  obtain ⟨b, hb⟩ := exists_vect_iso (inSnd U ⋙ inFst π) (scalars Y ⋙ inSnd π)
    ((isCocontinuousLinear_inSnd U).comp (isCocontinuousLinear_inFst π))
    ((isCocontinuousLinear_scalars Y).comp (isCocontinuousLinear_inSnd π))
  exact exists_product_target U π (F := 𝟭 (br X).carrier) (F' := scalars Y) (H := inFst π)
    (isCocontinuousLinear_id X) (isCocontinuousLinear_scalars Y) (isCocontinuousLinear_inFst π)
    (Functor.isoWhiskerRight e (inFst π)) b (by dsimp; infer_instance) hb
    (restrictTargetIdIso _ _) (CentralStructureIso.refl _)

omit hU in
/-- A point times the identity of vector spaces is the point. -/
theorem product_point_vect {V : BrTensCat.Product (BrTensCat.vect k) (BrTensCat.vect k)
      (BrTensCat.vect k)} : Nonempty (CentralAlg.Product (algBack (point X))
    (CentralAlg.regular (BrTensCat.vect k)) V U (algBack (point X))) := by
  rw [← algBack_id]
  obtain ⟨a, ha⟩ := exists_vect_iso (inFst V ⋙ scalars X) (scalars X ⋙ inFst U)
    ((isCocontinuousLinear_inFst V).comp (isCocontinuousLinear_scalars X))
    ((isCocontinuousLinear_scalars X).comp (isCocontinuousLinear_inFst U))
  obtain ⟨b, hb⟩ := exists_vect_iso (inSnd V ⋙ scalars X) (𝟭 _ ⋙ inSnd U)
    ((isCocontinuousLinear_inSnd V).comp (isCocontinuousLinear_scalars X))
    ((isCocontinuousLinear_id _).comp (isCocontinuousLinear_inSnd U))
  exact exists_product_source V U (F := scalars X) (F' := 𝟭 (br (BrTensCat.vect k)).carrier)
    (H := scalars X) (isCocontinuousLinear_scalars X) (isCocontinuousLinear_id _)
    (isCocontinuousLinear_scalars X) a b ha hb (CentralStructureIso.refl _)
    (restrictSourceIdIso _ _)

omit hU in
/-- A copoint times the identity of vector spaces is the copoint. -/
theorem product_copoint_vect {V : BrTensCat.Product (BrTensCat.vect k) (BrTensCat.vect k)
      (BrTensCat.vect k)} : Nonempty (CentralAlg.Product (algBack (copoint X))
    (CentralAlg.regular (BrTensCat.vect k)) U V (algBack (copoint X))) := by
  rw [← algBack_id]
  obtain ⟨a, ha⟩ := exists_vect_iso (inFst V ⋙ scalars X) (scalars X ⋙ inFst U)
    ((isCocontinuousLinear_inFst V).comp (isCocontinuousLinear_scalars X))
    ((isCocontinuousLinear_scalars X).comp (isCocontinuousLinear_inFst U))
  obtain ⟨b, hb⟩ := exists_vect_iso (inSnd V ⋙ scalars X) (𝟭 _ ⋙ inSnd U)
    ((isCocontinuousLinear_inSnd V).comp (isCocontinuousLinear_scalars X))
    ((isCocontinuousLinear_id _).comp (isCocontinuousLinear_inSnd U))
  exact exists_product_target V U (F := scalars X) (F' := 𝟭 (br (BrTensCat.vect k)).carrier)
    (H := scalars X) (isCocontinuousLinear_scalars X) (isCocontinuousLinear_id _)
    (isCocontinuousLinear_scalars X) a b ha hb (CentralStructureIso.refl _)
    (restrictTargetIdIso _ _)

omit hU

include hW

/-- A point times an identity is the identity of the product restricted to the second factor. -/
theorem product_point_id : Nonempty (CentralAlg.Product (algBack (point X))
    (CentralAlg.regular Y) W π
    (algBack (restrictSource (Canon.CentralAlgebra.id (br P)) (inSnd π)
      (isCocontinuousLinear_inSnd π)))) := by
  obtain ⟨e, he⟩ := exists_inSnd_iso hW
  obtain ⟨a, ha⟩ := exists_vect_iso (inFst W ⋙ inSnd π) (scalars X ⋙ inFst π)
    ((isCocontinuousLinear_inFst W).comp (isCocontinuousLinear_inSnd π))
    ((isCocontinuousLinear_scalars X).comp (isCocontinuousLinear_inFst π))
  exact exists_product_source W π (F := scalars X) (F' := 𝟭 (br Y).carrier) (H := inSnd π)
    (isCocontinuousLinear_scalars X) (isCocontinuousLinear_id Y) (isCocontinuousLinear_inSnd π)
    a (Functor.isoWhiskerRight e (inSnd π)) ha (by dsimp; infer_instance)
    (CentralStructureIso.refl _) (restrictSourceIdIso _ _)

/-- A copoint times an identity is the identity of the product restricted to the second
factor. -/
theorem product_copoint_id : Nonempty (CentralAlg.Product (algBack (copoint X))
    (CentralAlg.regular Y) π W
    (algBack (restrictTarget (Canon.CentralAlgebra.id (br P)) (inSnd π)
      (isCocontinuousLinear_inSnd π)))) := by
  obtain ⟨e, he⟩ := exists_inSnd_iso hW
  obtain ⟨a, ha⟩ := exists_vect_iso (inFst W ⋙ inSnd π) (scalars X ⋙ inFst π)
    ((isCocontinuousLinear_inFst W).comp (isCocontinuousLinear_inSnd π))
    ((isCocontinuousLinear_scalars X).comp (isCocontinuousLinear_inFst π))
  exact exists_product_target W π (F := scalars X) (F' := 𝟭 (br Y).carrier) (H := inSnd π)
    (isCocontinuousLinear_scalars X) (isCocontinuousLinear_id Y) (isCocontinuousLinear_inSnd π)
    a (Functor.isoWhiskerRight e (inSnd π)) ha (by dsimp; infer_instance)
    (CentralStructureIso.refl _) (restrictTargetIdIso _ _)

omit hW in
/-- The identity of vector spaces times a point is the point. -/
theorem product_vect_point {V : BrTensCat.Product (BrTensCat.vect k) (BrTensCat.vect k)
      (BrTensCat.vect k)} : Nonempty (CentralAlg.Product (CentralAlg.regular (BrTensCat.vect k))
    (algBack (point Y)) V W (algBack (point Y))) := by
  rw [← algBack_id]
  obtain ⟨a, ha⟩ := exists_vect_iso (inFst V ⋙ scalars Y) (𝟭 _ ⋙ inFst W)
    ((isCocontinuousLinear_inFst V).comp (isCocontinuousLinear_scalars Y))
    ((isCocontinuousLinear_id _).comp (isCocontinuousLinear_inFst W))
  obtain ⟨b, hb⟩ := exists_vect_iso (inSnd V ⋙ scalars Y) (scalars Y ⋙ inSnd W)
    ((isCocontinuousLinear_inSnd V).comp (isCocontinuousLinear_scalars Y))
    ((isCocontinuousLinear_scalars Y).comp (isCocontinuousLinear_inSnd W))
  exact exists_product_source V W (F := 𝟭 (br (BrTensCat.vect k)).carrier) (F' := scalars Y)
    (H := scalars Y) (isCocontinuousLinear_id _) (isCocontinuousLinear_scalars Y)
    (isCocontinuousLinear_scalars Y) a b ha hb (restrictSourceIdIso _ _)
    (CentralStructureIso.refl _)

omit hW in
/-- The identity of vector spaces times a copoint is the copoint. -/
theorem product_vect_copoint {V : BrTensCat.Product (BrTensCat.vect k) (BrTensCat.vect k)
      (BrTensCat.vect k)} : Nonempty (CentralAlg.Product (CentralAlg.regular (BrTensCat.vect k))
    (algBack (copoint Y)) W V (algBack (copoint Y))) := by
  rw [← algBack_id]
  obtain ⟨a, ha⟩ := exists_vect_iso (inFst V ⋙ scalars Y) (𝟭 _ ⋙ inFst W)
    ((isCocontinuousLinear_inFst V).comp (isCocontinuousLinear_scalars Y))
    ((isCocontinuousLinear_id _).comp (isCocontinuousLinear_inFst W))
  obtain ⟨b, hb⟩ := exists_vect_iso (inSnd V ⋙ scalars Y) (scalars Y ⋙ inSnd W)
    ((isCocontinuousLinear_inSnd V).comp (isCocontinuousLinear_scalars Y))
    ((isCocontinuousLinear_scalars Y).comp (isCocontinuousLinear_inSnd W))
  exact exists_product_target V W (F := 𝟭 (br (BrTensCat.vect k)).carrier) (F' := scalars Y)
    (H := scalars Y) (isCocontinuousLinear_id _) (isCocontinuousLinear_scalars Y)
    (isCocontinuousLinear_scalars Y) a b ha hb (restrictTargetIdIso _ _)
    (CentralStructureIso.refl _)

end BraidedDualizability.Objects
