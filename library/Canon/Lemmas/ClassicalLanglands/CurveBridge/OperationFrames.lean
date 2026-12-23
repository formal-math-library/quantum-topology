import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.CurveBridge.SheafifyFrame
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Frames of tensor products, duals and determinants

Frames of two modules give the frame of products in their tensor product, a frame gives the dual
frame of the dual, and a frame of `r` members gives a frame of one member of the determinant.

## Main definitions

* `CurveBridge.IsFrame.basis`, `CurveBridge.IsFrame.dualFrame`.

## Main results

* `CurveBridge.IsFrame.tmul`, `CurveBridge.IsFrame.isFrame_dualFrame`,
  `CurveBridge.IsFrame.det`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Module

noncomputable section

namespace ClassicalLanglands.CurveBridge

open Scheme.Modules (Presheaves sectionRes resRing functionals tmul wedge)

variable {X : Scheme.{u}} {M : X.Modules} {ι : Type*} [Fintype ι] {U : X.Opens}
  {e : ι → Γ(M, U)}

namespace IsFrame

/-- The basis of the sections over a smaller open given by a frame. -/
def basis (he : IsFrame M e) {V : X.Opens} (h : V ≤ U) : Basis ι Γ(X, V) Γ(M, V) :=
  Basis.ofEquivFun (LinearEquiv.ofBijective
    { toFun := frameMap M e h
      map_add' := fun a b ↦ by simp [frameMap, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by simp [frameMap, Finset.smul_sum, smul_smul] }
    (he V h)).symm

/-- Combinations in the basis of a frame. -/
theorem equivFun_symm_basis (he : IsFrame M e) {V : X.Opens} (h : V ≤ U) (a : ι → Γ(X, V)) :
    (he.basis h).equivFun.symm a = frameMap M e h a := by
  rw [basis, Basis.equivFun_ofEquivFun]
  rfl

/-- The members of the basis of a frame. -/
theorem basis_apply (he : IsFrame M e) {V : X.Opens} (h : V ≤ U) (i : ι) :
    he.basis h i = sectionRes M h (e i) := by
  classical
  rw [basis, Basis.coe_ofEquivFun]
  change frameMap M e h (Pi.single i 1) = _
  simp [frameMap, Pi.single_apply, ite_smul]

/-- The coordinates in a frame commute with restriction. -/
theorem resRing_coord (he : IsFrame M e) {V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (i : ι)
    (m : Γ(M, V)) :
    resRing h' ((he.basis h).coord i m) = (he.basis (h'.trans h)).coord i (sectionRes M h' m) := by
  classical
  conv_rhs => rw [← (he.basis h).sum_repr m]
  simp only [map_sum, Scheme.Modules.sectionRes_smul, basis_apply, Scheme.Modules.sectionRes_sectionRes]
  simp only [← basis_apply he (h'.trans h), map_smul, Basis.coord_apply, Basis.repr_self,
    smul_eq_mul]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj.symm])
    (by simp), Finsupp.single_eq_same, mul_one]

/-- The restrictions of a frame form a frame. -/
theorem restrict (he : IsFrame M e) {V : X.Opens} (h : V ≤ U) :
    IsFrame M fun i ↦ sectionRes M h (e i) := fun W hW ↦ by
  convert! he W (hW.trans h) using 1
  funext a
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg (a i • ·) (Scheme.Modules.sectionRes_sectionRes M h hW (e i))

variable {N : X.Modules} {κ : Type*} [Fintype κ] {e' : κ → Γ(N, U)}

/-- The products of the members of two frames form a frame of the tensor product. -/
theorem tmul (he : IsFrame M e) (he' : IsFrame N e') :
    IsFrame (Scheme.Modules.tensorObj M N)
      fun p : ι × κ ↦ Scheme.Modules.tmul (e p.1) (e' p.2) := by
  refine isFrame_toSheafify
    (P := MonoidalCategory.tensorObj (C := Presheaves X) M.val N.val)
    (e := fun p : ι × κ ↦ e p.1 ⊗ₜ[Γ(X, U)] e' p.2) fun V h ↦ ?_
  convert! ((he.basis h).tensorProduct (he'.basis h)).equivFun.symm.bijective using 1
  funext a
  rw [Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg (a p • ·) ?_
  rw [Basis.tensorProduct_apply, basis_apply, basis_apply]
  exact PresheafOfModules.Monoidal.tensorObj_map_tmul (homOfLE h).op (e p.1) (e' p.2)

/-- The dual frame: the coordinates in a frame. -/
def dualFrame (he : IsFrame M e) (i : ι) : functionals M U :=
  ⟨fun V ↦ (he.basis V.2).coord i, fun _ _ hV h m ↦ he.resRing_coord hV h i m⟩

/-- The dual frame takes the value one on its own member and zero on the others. -/
theorem dualFrame_apply [DecidableEq ι] (he : IsFrame M e) (i j : ι)
    (V : {V : X.Opens // V ≤ U}) :
    (he.dualFrame i).1 V (sectionRes M V.2 (e j)) = if j = i then 1 else 0 := by
  change (he.basis V.2).coord i (sectionRes M V.2 (e j)) = _
  rw [← he.basis_apply V.2 j, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]

/-- The dual frame is a frame of the dual. -/
theorem isFrame_dualFrame (he : IsFrame M e) :
    IsFrame (Scheme.Modules.dual M)
      fun i ↦ (show Γ(Scheme.Modules.dual M, U) from he.dualFrame i) := by
  classical
  intro V h
  let comb (a : ι → Γ(X, V)) : functionals M V :=
    ∑ i, a i • Scheme.Modules.restrictFunctionals h (he.dualFrame i)
  suffices Function.Bijective comb from this
  have hval (a : ι → Γ(X, V)) (W : {W : X.Opens // W ≤ V}) (j : ι) :
      (comb a).1 W ((he.basis (W.2.trans h)) j) = resRing W.2 (a j) := by
    rw [basis_apply]
    simp only [comb, AddSubgroup.val_finsetSum, Finset.sum_apply, LinearMap.coe_sum,
      Scheme.Modules.functionals_smul_apply]
    rw [Finset.sum_eq_single j (fun i _ hi ↦ ?_) (by simp)]
    · change _ * (he.dualFrame j).1 ⟨W.1, W.2.trans h⟩ _ = _
      rw [dualFrame_apply, if_pos rfl, mul_one]
    · change _ * (he.dualFrame i).1 ⟨W.1, W.2.trans h⟩ _ = _
      rw [dualFrame_apply, if_neg (Ne.symm hi), mul_zero]
  refine ⟨fun a b hab ↦ funext fun j ↦ ?_, fun φ ↦ ?_⟩
  · have h0 := congrArg (fun ψ : functionals M V ↦
      ψ.1 ⟨V, le_rfl⟩ ((he.basis (le_rfl.trans h)) j)) hab
    simp only [hval] at h0
    exact ((ConcreteCategory.congr_hom (X.presheaf.map_id (op V)) (a j)).symm.trans h0).trans
      (ConcreteCategory.congr_hom (X.presheaf.map_id (op V)) (b j))
  · refine ⟨fun j ↦ φ.1 ⟨V, le_rfl⟩ (sectionRes M h (e j)),
      Subtype.ext <| funext fun W ↦ (he.basis (W.2.trans h)).ext fun j ↦ ?_⟩
    rw [hval, basis_apply, φ.2 V W.1 le_rfl W.2, Scheme.Modules.sectionRes_sectionRes]

/-- A frame of `r` members gives a frame of one member of the determinant. -/
theorem det {r : ℕ} {e : Fin r → Γ(M, U)} (he : IsFrame M e) :
    IsFrame (Scheme.Modules.det M r)
      fun _ : Fin 1 ↦ wedge (exteriorPower.ιMulti Γ(X, U) r e) := by
  refine isFrame_toSheafify (P := _root_.PresheafOfModules.exteriorPower (R := X.presheaf) M.val r)
    (e := fun _ : Fin 1 ↦ exteriorPower.ιMulti Γ(X, U) r e) fun V h ↦ ?_
  let b := he.basis h
  let s₀ : Set.powersetCard (Fin r) r := ⟨Finset.univ, by simp⟩
  have hs : ∀ s : Set.powersetCard (Fin r) r, s = s₀ := fun s ↦
    Subtype.ext (Finset.eq_univ_of_card _ (by simp [Set.powersetCard.card_eq s]))
  have hω : b.exteriorPower r s₀ = exteriorPower.ιMulti Γ(X, V) r fun i ↦ sectionRes M h (e i) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    congr 1
    funext i
    have hid := Finset.orderEmbOfFin_unique' (s := (Finset.univ : Finset (Fin r))) (Finset.card_fin r)
      (f := RelEmbedding.refl _) (fun _ ↦ Finset.mem_univ _)
    rw [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply, ← hid]
    exact he.basis_apply h i
  let E : Set.powersetCard (Fin r) r ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ s₀
      left_inv := fun s ↦ (hs s).symm
      right_inv := fun j ↦ Subsingleton.elim _ _ }
  refine (congrArg Function.Bijective (funext fun a ↦ ?_)).mp
    ((b.exteriorPower r).reindex E).equivFun.symm.bijective
  refine Eq.trans (Basis.equivFun_symm_apply ((b.exteriorPower r).reindex E) a) ?_
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (a i • ·) ?_
  rw [Basis.reindex_apply]
  exact hω.trans (_root_.PresheafOfModules.exteriorPower_map_ιMulti (R := X.presheaf) M.val r
    (homOfLE h).op e).symm

end IsFrame

end ClassicalLanglands.CurveBridge
