import Canon.Lemmas.DerivedGeometry.NegatedSheaves.LoopAction
import Canon.Lemmas.DerivedGeometry.StableSheaves.Colimits
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.Stable.InvolutiveTransformation

/-!
# Colimits of sheaves negated by an involutive loop

When the square of a loop of dg points is homotopic to the constant loop, as for the loops of a
gerbe banded by the second roots of unity, the sheaves that it negates are closed under small
colimits.

## Main definitions and results

* `DerivedGeometry.Prestack.IsInvolutiveLoop`: loops whose square is homotopic to the constant one.
* `DerivedGeometry.Prestack.isClosedUnderSmallColimits_negatedSheaves`: closure under colimits.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Twice the identity of a module is invertible. -/
theorem StableSheaves.isIso_id_add_id (v : (DGAlgebra k) _⦋0⦌)
    [Preadditive (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
    (X : hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) : IsIso (𝟙 X + 𝟙 X) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  have := quasicategory_moduleCategory R
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    hasBinaryBiproducts_hoFunctor (isStableCategory_moduleCategory R)
  let _ : Algebra k R.1.zeroHomology :=
    inferInstanceAs (Algebra k (CommDGAlgCat.zeroCycles R.1 ⧸ CommDGAlgCat.zeroBoundaries R.1))
  have h : IsUnit (1 + 1 : R.1.zeroHomology) := by
    rw [show (1 + 1 : R.1.zeroHomology) = algebraMap k _ (algebraMap ℚ k (1 + 1)) by
      simp only [map_add, map_one]]
    exact ((IsUnit.mk0 _ (by norm_num)).map _).map _
  obtain ⟨u, hu⟩ := h.map (scalarCenter R)
  rw [map_add, map_one] at hu
  have hX : 𝟙 X + 𝟙 X = u.1.app X := by rw [hu]; rfl
  refine ⟨(u⁻¹ : (CatCenter _)ˣ).1.app X, ?_, ?_⟩
  · rw [hX, ← CatCenter.mul_app, u.mul_inv]
    rfl
  · rw [hX, ← CatCenter.mul_app, u.inv_mul]
    rfl

/-- The modules over a vertex of the semifree algebras are cocomplete. -/
theorem StableSheaves.isCocomplete_underlying (v : (DGAlgebra k) _⦋0⦌) :
    SSet.IsCocomplete.{u} (underlying (modProj v) : SSet.{u + 1}) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  exact isCocomplete_moduleCategory R

namespace Prestack

variable {Y : Prestack k} {e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌}

/-- A loop of dg points over one algebra whose square is homotopic to the constant loop. -/
def IsInvolutiveLoop (e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌) : Prop :=
  ∃ t : (dgPoints Y : SSet.{u + 1}) _⦋2⦌,
    (dgPoints Y : SSet.{u + 1}).δ 2 t = e ∧ (dgPoints Y : SSet.{u + 1}).δ 0 t = e ∧
      (dgPoints Y : SSet.{u + 1}).δ 1 t =
        (dgPoints Y : SSet.{u + 1}).σ 0 ((dgPoints Y : SSet.{u + 1}).δ 1 e) ∧
      (dgPoints.algebra Y).app _ t = (DGAlgebra k).σ 0 ((DGAlgebra k).σ 0
        ((dgPoints.algebra Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 1 e)))

namespace IsInvolutiveLoop

omit [Algebra ℚ k] in
/-- An involutive loop ends where it starts. -/
theorem target (h : IsInvolutiveLoop e) :
    (dgPoints Y : SSet.{u + 1}).δ 0 e = (dgPoints Y : SSet.{u + 1}).δ 1 e := by
  obtain ⟨t, -, h₀, h₁, -⟩ := h
  refine (congrArg _ h₀.symm).trans (Eq.trans ?_ ((congrArg _ h₁).trans
    (SSet.δ_comp_σ_self_apply (0 : Fin 1) _)))
  exact (SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl t).symm

omit [Algebra ℚ k] in
/-- An involutive loop lies over one algebra. -/
theorem algebra (h : IsInvolutiveLoop e) : (dgPoints.algebra Y).app _ e = (DGAlgebra k).σ 0
    ((dgPoints.algebra Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 1 e)) := by
  obtain ⟨t, h₂, -, -, ha⟩ := h
  refine (congrArg _ h₂.symm).trans ((SSet.δ_naturality_apply _ 2 t).trans
    ((congrArg _ ha).trans ?_))
  refine (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans ?_
  exact congrArg _ (SSet.δ_comp_σ_succ_apply (0 : Fin 1) _)

variable [Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _
  ((dgPoints Y : SSet.{u + 1}).δ 1 e))) : SSet.{u + 1})]

/-- The action of an involutive loop on the values of sheaves squares to the identity. -/
theorem cls_comp_cls (h : IsInvolutiveLoop e) :
    MapEdge.cls (loopEvaluation h.algebra) (ι₀_loopEvaluation h.algebra rfl)
        (ι₁_loopEvaluation h.algebra h.target) ≫
      MapEdge.cls (loopEvaluation h.algebra) (ι₀_loopEvaluation h.algebra rfl)
        (ι₁_loopEvaluation h.algebra h.target) = 𝟙 _ := by
  obtain ⟨t, h₂, h₀, h₁, ha⟩ := id h
  let y := (dgPoints Y : SSet.{u + 1}).δ 1 e
  have ht : SSet.yonedaEquiv.symm t ≫ dgPoints.algebra Y =
      SSet.const ((dgPoints.algebra Y).app _ y) := by
    rw [SSet.yonedaEquiv_symm_comp, ha]
    refine (Equiv.symm_apply_eq _).2 (((DGAlgebra k).map_comp_apply (SimplexCategory.σ 0).op
      (SimplexCategory.σ 0).op _).symm.trans ?_)
    exact congrArg (fun φ : op ⦋0⦌ ⟶ op ⦋2⦌ => (DGAlgebra k).map φ
      ((dgPoints.algebra Y).app _ y)) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  let τ : (QCoh Y : SSet.{u + 1}) ⊗ Δ[2] ⟶
      (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1}) :=
    toModules (lift (snd _ _ ≫ SSet.yonedaEquiv.symm t) (fst _ _)) (by
      rw [lift_fst_assoc, Category.assoc, ht, SSet.comp_const])
  have hτ (i : Fin 3) : ((QCoh Y : SSet.{u + 1}) ◁ stdSimplex.δ i) ≫ τ ≫
      (underlying (modProj _)).ι ≫ (Mod _).ι = lift (snd _ _ ≫ SSet.yonedaEquiv.symm
        ((dgPoints Y : SSet.{u + 1}).δ i t)) (fst _ _) ≫ qcohFamily Y := by
    rw [toModules_ι, comp_lift_assoc, whiskerLeft_snd_assoc, whiskerLeft_fst,
      SSet.δ_comp_yonedaEquiv_symm]
  have face (i : Fin 3) (hi : (dgPoints Y : SSet.{u + 1}).δ i t = e) :
      ((QCoh Y : SSet.{u + 1}) ◁ stdSimplex.δ i) ≫ τ = loopEvaluation h.algebra := by
    rw [← cancel_mono ((underlying (modProj _)).ι ≫ (Mod _).ι), Category.assoc, hτ, hi,
      loopEvaluation, toModules_ι]
  refine ((MapEdge.cls_comp_cls_iff _ _ (fst _ Δ[1] ≫ underlyingEvaluation Y y) _ _ _ _
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).2 ⟨τ, face 2 h₂, face 0 h₀, ?_⟩).trans
      (MapEdge.cls_fst _ _ _)
  rw [← cancel_mono ((underlying (modProj _)).ι ≫ (Mod _).ι), Category.assoc, hτ, h₁,
    ← toModules_const, Category.assoc, toModules_ι, comp_lift_assoc, Category.comp_id,
    SSet.comp_const, show SSet.yonedaEquiv.symm ((dgPoints Y : SSet.{u + 1}).σ 0 y) = SSet.const y
      from (Equiv.symm_apply_eq _).2 (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ =>
        (dgPoints Y : SSet.{u + 1}).map φ.op y) (Subsingleton.elim _ _)), SSet.comp_const]

end IsInvolutiveLoop

/-- **Colimits of sheaves that an involutive loop negates are negated by it.** -/
theorem IsInvolutiveLoop.isNegatedBy_of_isColimitCocone {k : Type u} [Field k] [CharZero k]
    {Y : Prestack k} {e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌} (he : IsInvolutiveLoop e)
    {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n))
    {h : K ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})} {G : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hh : InfinityCat.IsColimitCocone h G) (hF : ∀ v, IsNegatedBy Y ((ι₀ ≫ h).app _ v) e) :
    IsNegatedBy Y G e := by
  let y := (dgPoints Y : SSet.{u + 1}).δ 1 e
  have hM := StableSheaves.isStableCategory_underlying ((dgPoints.algebra Y).app _ y)
  have := hM.quasicategory
  let _ := hoPreadditive hM
  refine (isNegatedBy_iff rfl he.target he.algebra G).2 ?_
  refine component_eq_neg_of_isColimitCocone.{u} hM (StableSheaves.isCocomplete_underlying _)
    (StableSheaves.isIso_id_add_id _) _ _ he.cls_comp_cls hh.1
    (((StableSheaves.exists_colimits_qcoh Y).2 hK hh.1).1 hh y) fun v => ?_
  exact (isNegatedBy_iff rfl he.target he.algebra _).1 (hF v)

/-- **The sheaves negated by involutive loops are closed under small colimits.** -/
theorem isClosedUnderSmallColimits_negatedSheaves {k : Type u} [Field k] [CharZero k]
    {Y : Prestack k} {loops : Set ((dgPoints Y : SSet.{u + 1}) _⦋1⦌)}
    (hl : ∀ e ∈ loops, IsInvolutiveLoop e) :
    IsClosedUnderSmallColimits.{u} (QCoh Y : SSet.{u + 1}) {F | ∀ e ∈ loops, IsNegatedBy Y F e} :=
  have := (StableSheaves.isStableCategory_qcoh Y).quasicategory
  fun _ hK _ _ hp hc e he => (hl e he).isNegatedBy_of_isColimitCocone hK
    (isColimitCocone_of_sset hc) fun v => by
      rw [ι₀_coconeCylinder]
      exact hp v e he

end Prestack

end DerivedGeometry

end
