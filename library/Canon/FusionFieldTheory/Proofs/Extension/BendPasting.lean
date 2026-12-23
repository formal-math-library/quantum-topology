/-
The value on a bent endomorphism as a pasting.
-/
import Canon.FusionFieldTheory.Proofs.Extension.BoundaryBend

/-!
# The value on a bent endomorphism as a pasting

The value on an endomorphism of the first object bent by an elbow is the pasting of the tensor
product of its value with the unit triangle of the boundary of the last object and of the value
of the elbow.

## Main results

* `FusionFieldTheory.Extension.bendValue_eq_pasting`: the bent value is a pasting.
* `FusionFieldTheory.Extension.pasting_tensor_eq_bendValue`: with an idle second factor the
  pasting of a tensor product of values is a bent value.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {e P z T o : LabelBicat hC oneLabel} (ue : TensorObj hC e e e) (wP : TensorObj hC P z T)
  (R : T ⟶ o) {fz : e ⟶ z} (fP : e ⟶ P) {fo : e ⟶ o} (α : (sideBend ue wP R fz).obj fP ⟶ fo)
  {θ : P ⟶ P}

set_option maxHeartbeats 1000000 in
/-- **The bent value is a pasting**: the tensor product of the value with the unit triangle of the
last boundary, then the value of the elbow. -/
theorem bendValue_eq_pasting (Y : fP ≫ θ ⟶ fP) :
    bendValue ue wP R fP α Y =
      (α_ ((TensorObj.tensor ue wP).obj (fP, fz)) ((TensorObj.tensor wP wP).obj (θ, 𝟙 z)) R).inv ≫
        ((TensorObj.interchangeApp ue wP wP fP fz θ (𝟙 z)).hom ≫
          (TensorObj.tensor ue wP).map (((Y, (ρ_ fz).hom)) : (fP ≫ θ, fz ≫ 𝟙 z) ⟶ (fP, fz))) ▷ R ≫
          α := by
  let W := TensorObj.tensor ue wP
  let A := (α_ (W.obj (fP, fz)) ((TensorObj.tensor wP wP).obj (θ, 𝟙 z)) R).inv
  let I := (TensorObj.interchangeApp ue wP wP fP fz θ (𝟙 z)).hom
  have hν : (precompSideBendIso (fz := fz) ue wP R fP).inv.app θ =
      (A ≫ ((_ ◁ 𝟙 R) ≫ (((𝟙 (W.obj (fP, fz)) ▷ (TensorObj.tensor wP wP).obj (θ, 𝟙 z) ≫
        W.obj (fP, fz) ◁ 𝟙 _) ≫ I) ≫
          W.map ((𝟙 (fP ≫ θ) ≫ 𝟙 _, (ρ_ fz).hom) : (fP ≫ θ, fz ≫ 𝟙 z) ⟶ (fP ≫ θ, fz))) ▷ R)) ≫
        𝟙 _ := by
    rfl
  have hY : (sideBend ue wP R fz).map Y =
      (W.map ((Y, 𝟙 fz) : (fP ≫ θ, fz) ⟶ (fP, fz))) ▷ R ≫ W.obj (fP, fz) ◁ 𝟙 R := rfl
  have hc : W.map ((Y, (ρ_ fz).hom) : (fP ≫ θ, fz ≫ 𝟙 z) ⟶ (fP, fz)) =
      W.map ((𝟙 (fP ≫ θ) ≫ 𝟙 _, (ρ_ fz).hom) : (fP ≫ θ, fz ≫ 𝟙 z) ⟶ (fP ≫ θ, fz)) ≫
        W.map ((Y, 𝟙 fz) : (fP ≫ θ, fz) ⟶ (fP, fz)) := by
    rw [← W.map_comp]
    congr 1
    simp
  refine (congrArg₂ (fun a b ↦ a ≫ b ≫ α) hν hY).trans ?_
  change _ = A ≫ (I ≫ W.map _) ▷ R ≫ α
  rw [hc]
  simp
  exact (Category.assoc _ _ _).trans (congrArg (A ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (I ▷ R ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)))

/-- **An idle second factor.** When the second factor `θz` is joined to the identity by `q`, along
which its value is the unit triangle, the pasting of the tensor product of the values and of the
elbow is the bent value, after `q` beside the boundaries. -/
theorem pasting_tensor_eq_bendValue {θz : z ⟶ z} (q : θz ⟶ 𝟙 z) (Y : fP ≫ θ ⟶ fP) :
    (α_ ((TensorObj.tensor ue wP).obj (fP, fz)) ((TensorObj.tensor wP wP).obj (θ, θz)) R).inv ≫
        ((TensorObj.interchangeApp ue wP wP fP fz θ θz).hom ≫
          (TensorObj.tensor ue wP).map
            (((Y, fz ◁ q ≫ (ρ_ fz).hom)) : (fP ≫ θ, fz ≫ θz) ⟶ (fP, fz))) ▷ R ≫ α =
      (TensorObj.tensor ue wP).obj (fP, fz) ◁ ((TensorObj.tensor wP wP).map
          (((𝟙 θ, q)) : (θ, θz) ⟶ (θ, 𝟙 z)) ▷ R) ≫ bendValue ue wP R fP α Y := by
  let W := TensorObj.tensor ue wP
  let I := fun x ↦ (TensorObj.interchangeApp ue wP wP fP fz θ x).hom
  let m : (θ, θz) ⟶ (θ, 𝟙 z) := (𝟙 θ, q)
  have hI : W.obj (fP, fz) ◁ (TensorObj.tensor wP wP).map m ≫ I (𝟙 z) =
      I θz ≫ W.map ((𝟙 (fP ≫ θ), fz ◁ q) : (fP ≫ θ, fz ≫ θz) ⟶ (fP ≫ θ, fz ≫ 𝟙 z)) := by
    have h := (TensorObj.interchange ue wP wP).hom.naturality
      (X := ((fP, fz), (θ, θz))) (Y := ((fP, fz), (θ, 𝟙 z))) ((𝟙 (fP, fz), m))
    simp only [Functor.comp_map, Functor.prod_map, Bicategory.compFunctor, TensorObj.pairComp,
      Functor.prod'_map, CategoryTheory.Prod.fst_map, CategoryTheory.Prod.snd_map, m] at h
    simp at h
    exact h
  have hW : W.map (((Y, fz ◁ q ≫ (ρ_ fz).hom)) : (fP ≫ θ, fz ≫ θz) ⟶ (fP, fz)) =
      W.map ((𝟙 (fP ≫ θ), fz ◁ q) : (fP ≫ θ, fz ≫ θz) ⟶ (fP ≫ θ, fz ≫ 𝟙 z)) ≫
        W.map ((Y, (ρ_ fz).hom) : (fP ≫ θ, fz ≫ 𝟙 z) ⟶ (fP, fz)) := by
    rw [← W.map_comp]
    congr 1
    simp
  rw [bendValue_eq_pasting]
  change _ ≫ (I θz ≫ W.map _) ▷ R ≫ _ = _
  rw [hW, ← Category.assoc (I θz), ← hI]
  simp [W, I, m]
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Iso.inv_hom_id_assoc _ _).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

end FusionFieldTheory.Extension
