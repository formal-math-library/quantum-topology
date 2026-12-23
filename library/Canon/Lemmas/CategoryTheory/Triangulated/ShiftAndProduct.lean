import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TriangleShift

/-!
# Shifts and finite products of triangulated functors

The shift by `n` commutes with the shift by `a` up to the sign `(-1) ^ (n * a)`, and is then
triangulated. A functor which is a finite product of triangulated functors is triangulated.

## Main results

* `CategoryTheory.Pretriangulated.isTriangulated_shiftFunctor`
* `CategoryTheory.Functor.isTriangulated_of_isLimit_fan`
-/

noncomputable section

universe t

namespace CategoryTheory

open Category Limits Preadditive Pretriangulated

variable {C : Type*} [Category C] [HasShift C ℤ]

namespace Pretriangulated

variable [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]

variable (C) in
/-- The commutation of the shift by `n` with the shift by `a`, with the sign `(-1) ^ (n * a)`. -/
def signedShiftFunctorComm (n a : ℤ) :
    shiftFunctor C a ⋙ shiftFunctor C n ≅ shiftFunctor C n ⋙ shiftFunctor C a :=
  NatIso.ofComponents (fun X =>
    { hom := (n * a).negOnePow • (shiftFunctorComm C a n).hom.app X
      inv := (n * a).negOnePow • (shiftFunctorComm C a n).inv.app X
      hom_inv_id := by simp [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul]
      inv_hom_id := by simp [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul] })
    fun f => by
      simp only [Linear.units_smul_comp, Linear.comp_units_smul]
      exact congrArg _ ((shiftFunctorComm C a n).hom.naturality f)

variable (C) in
/-- The shift by `n` commutes with the shifts, with signs. -/
abbrev shiftFunctorCommShift (n : ℤ) : (shiftFunctor C n).CommShift ℤ where
  commShiftIso := signedShiftFunctorComm C n
  commShiftIso_zero := by
    ext X
    have h := congr_app (congrArg Iso.hom (shiftFunctorComm_symm C n (0 : ℤ))) X
    simp only [Iso.symm_hom] at h
    simp only [signedShiftFunctorComm, NatIso.ofComponents_hom_app, mul_zero, Int.negOnePow_zero,
      one_smul, Functor.CommShift.isoZero_hom_app, shiftFunctorZero_inv_app_shift, ← h]
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, Functor.map_id, id_comp]
  commShiftIso_add a b := by
    ext X
    simp only [signedShiftFunctorComm, NatIso.ofComponents_hom_app, mul_add, Int.negOnePow_add,
      Functor.CommShift.isoAdd_hom_app, Functor.map_units_smul, Linear.units_smul_comp,
      Linear.comp_units_smul, smul_smul]
    congr 1
    have h := shiftFunctorComm_hom_app_comp_shift_shiftFunctorAdd_hom_app n a b X
    have e (i j : ℤ) (Y : C) :
        (shiftFunctorComm C i j).hom.app Y = (shiftFunctorComm C j i).inv.app Y :=
      congr_app (congrArg Iso.hom (shiftFunctorComm_symm C j i)).symm Y
    rw [e (a + b) n, e b n, e a n, ← cancel_epi ((shiftFunctorComm C n (a + b)).hom.app X),
      Iso.hom_inv_id_app, reassoc_of% h, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
      Iso.hom_inv_id_app]
    dsimp
    rw [Functor.map_id, id_comp, Iso.hom_inv_id_app]

variable [HasZeroObject C] [Pretriangulated C]

/-- The shift by `n` is triangulated. -/
theorem isTriangulated_shiftFunctor (n : ℤ) :
    letI := shiftFunctorCommShift C n
    (shiftFunctor C n).IsTriangulated := by
  let := shiftFunctorCommShift C n
  refine ⟨fun T hT => isomorphic_distinguished _ (Triangle.shift_distinguished _ hT n) _
    (Triangle.isoMk _ _ (Iso.refl _)
      { hom := n.negOnePow • 𝟙 (T.obj₂⟦n⟧)
        inv := n.negOnePow • 𝟙 (T.obj₂⟦n⟧)
        hom_inv_id := by
          change (n.negOnePow • 𝟙 (T.obj₂⟦n⟧)) ≫ (n.negOnePow • 𝟙 _) = 𝟙 _
          simp [smul_smul]
        inv_hom_id := by
          change (n.negOnePow • 𝟙 (T.obj₂⟦n⟧)) ≫ (n.negOnePow • 𝟙 _) = 𝟙 _
          simp [smul_smul] }
      (Iso.refl _) ?_ ?_ ?_)⟩
  · change T.mor₁⟦n⟧' ≫ (n.negOnePow • 𝟙 (T.obj₂⟦n⟧)) =
      𝟙 _ ≫ (n.negOnePow • (shiftFunctor C n).map T.mor₁)
    simp [Linear.comp_units_smul]
  · change T.mor₂⟦n⟧' ≫ 𝟙 _ =
      (n.negOnePow • 𝟙 (T.obj₂⟦n⟧)) ≫ (n.negOnePow • (shiftFunctor C n).map T.mor₂)
    simp [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul]
  · change (T.mor₃⟦n⟧' ≫ ((n * 1).negOnePow • (shiftFunctorComm C 1 n).hom.app T.obj₁)) ≫
        (shiftFunctor C (1 : ℤ)).map (𝟙 (T.obj₁⟦n⟧)) =
      𝟙 _ ≫ (n.negOnePow • (T.mor₃⟦n⟧' ≫ (shiftFunctorComm C 1 n).hom.app T.obj₁))
    simp [Linear.comp_units_smul]

end Pretriangulated

namespace Functor

variable {D : Type*} [Category D] [HasShift D ℤ] {J : Type t} (G : C ⥤ D) {F : J → C ⥤ D}
  [∀ j, (F j).CommShift ℤ] (π : ∀ j, G ⟶ F j)
  (hπ : ∀ X, IsLimit (Fan.mk (G.obj X) fun j => (π j).app X))

/-- The shift of a product of functors is the product of their shifts. -/
def fanShiftIso (a : ℤ) (X : C) : G.obj (X⟦a⟧) ≅ (G.obj X)⟦a⟧ :=
  IsLimit.conePointsIsoOfNatIso (hπ (X⟦a⟧))
    (isLimitFanMkObjOfIsLimit (shiftFunctor D a) _ _ (hπ X))
    (Discrete.natIso fun j => ((F j.as).commShiftIso a).app X)

@[reassoc]
lemma fanShiftIso_hom_map (a : ℤ) (X : C) (j : J) :
    (G.fanShiftIso π hπ a X).hom ≫ ((π j).app X)⟦a⟧' =
      (π j).app (X⟦a⟧) ≫ ((F j).commShiftIso a).hom.app X :=
  IsLimit.conePointsIsoOfNatIso_hom_comp (hπ (X⟦a⟧))
    (isLimitFanMkObjOfIsLimit (shiftFunctor D a) _ _ (hπ X))
    (Discrete.natIso fun j => ((F j.as).commShiftIso a).app X) ⟨j⟩

omit [HasShift C ℤ] [∀ j, (F j).CommShift ℤ] in
include hπ in
lemma hom_ext_shift_fan {a : ℤ} {X : C} {Z : D} {f g : Z ⟶ (G.obj X)⟦a⟧}
    (h : ∀ j, f ≫ ((π j).app X)⟦a⟧' = g ≫ (shiftFunctor D a).map ((π j).app X)) : f = g :=
  Fan.IsLimit.hom_ext (isLimitFanMkObjOfIsLimit (shiftFunctor D a) _ _ (hπ X)) _ _ h

/-- A product of functors commuting with shifts commutes with them, projection by projection. -/
abbrev commShiftOfIsLimitFan : G.CommShift ℤ where
  commShiftIso a := NatIso.ofComponents (G.fanShiftIso π hπ a) fun {X Y} f => by
    refine G.hom_ext_shift_fan π hπ fun j => ?_
    dsimp
    rw [assoc, assoc, fanShiftIso_hom_map, ← Functor.map_comp, (π j).naturality, Functor.map_comp,
      fanShiftIso_hom_map_assoc, (π j).naturality_assoc, commShiftIso_hom_naturality]
  commShiftIso_zero := by
    ext X
    refine G.hom_ext_shift_fan π hπ fun j => ?_
    simp only [NatIso.ofComponents_hom_app, fanShiftIso_hom_map, CommShift.isoZero_hom_app,
      commShiftIso_zero, assoc]
    have h := (shiftFunctorZero D ℤ).inv.naturality ((π j).app X)
    dsimp at h
    rw [← h, NatTrans.naturality_assoc]
  commShiftIso_add a b := by
    ext X
    refine G.hom_ext_shift_fan π hπ fun j => ?_
    simp only [NatIso.ofComponents_hom_app, fanShiftIso_hom_map, CommShift.isoAdd_hom_app,
      commShiftIso_add, assoc]
    have h := (shiftFunctorAdd D a b).inv.naturality ((π j).app X)
    dsimp at h
    rw [← h, ← Functor.map_comp_assoc, fanShiftIso_hom_map, Functor.map_comp, assoc,
      fanShiftIso_hom_map_assoc]
    exact ((π j).naturality_assoc ((shiftFunctorAdd C a b).hom.app X) _).symm

variable [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [HasZeroObject C]
  [Pretriangulated C] [HasZeroObject D] [Pretriangulated D] [Finite J]

include π hπ in
/-- A finite product of triangulated functors is triangulated. -/
theorem isTriangulated_of_isLimit_fan [∀ j, (F j).IsTriangulated] :
    letI := G.commShiftOfIsLimitFan π hπ
    G.IsTriangulated := by
  let := G.commShiftOfIsLimitFan π hπ
  refine ⟨fun T hT => isomorphic_distinguished _
    (productTriangle_distinguished (fun j => (F j).mapTriangle.obj T)
      fun j => (F j).map_distinguished T hT) _ ?_⟩
  let φ : G.mapTriangle.obj T ⟶ productTriangle fun j => (F j).mapTriangle.obj T :=
    productTriangle.lift _ fun j =>
      { hom₁ := (π j).app T.obj₁
        hom₂ := (π j).app T.obj₂
        hom₃ := (π j).app T.obj₃
        comm₁ := (π j).naturality T.mor₁
        comm₂ := (π j).naturality T.mor₂
        comm₃ := by
          change (G.map T.mor₃ ≫ (G.fanShiftIso π hπ 1 T.obj₁).hom) ≫ ((π j).app T.obj₁)⟦(1:ℤ)⟧' =
            (π j).app T.obj₃ ≫ (F j).map T.mor₃ ≫ ((F j).commShiftIso (1 : ℤ)).hom.app T.obj₁
          rw [assoc, fanShiftIso_hom_map, (π j).naturality_assoc] }
  have h (X : C) : IsIso (Pi.lift fun j => (π j).app X) := by
    have e : Pi.lift (fun j => (π j).app X) =
        ((hπ X).conePointUniqueUpToIso (productIsProduct fun j => (F j).obj X)).hom :=
      Pi.hom_ext _ _ fun j => (Pi.lift_π _ _).trans
        (IsLimit.conePointUniqueUpToIso_hom_comp (hπ X) (productIsProduct _) ⟨j⟩).symm
    rw [e]
    infer_instance
  have : IsIso φ.hom₁ := h T.obj₁
  have : IsIso φ.hom₂ := h T.obj₂
  have : IsIso φ.hom₃ := h T.obj₃
  have : IsIso φ := Triangle.isIso_of_isIsos φ inferInstance inferInstance inferInstance
  exact asIso φ

end Functor

end CategoryTheory
