/-
External products with a module that is one line on an open.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductColimit

/-!
# External products with a line

If on an open `V` a module `N` has a line of weight `j` and nothing in the other weights, the
sections of weight `i + j` of `M ⊠ N` on `U × V` are those of weight `i` of `M` on `U`.

## Main results

* `GradedRingDiagram.External.bijective_weightTmul_line`
* `GradedRingDiagram.externalLineValueIso`
-/

open CategoryTheory CategoryTheory.Linear TensorProduct DirectSum

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {N : Y.Modules} {A : (X.prod Y).Site} {i j : ℤ}
  (h : i + j = A.wt) (e : N.obj.obj (⟨A.pos.2, j⟩ : Y.Site))
  (he : Function.Bijective fun c : ℂ => c • e)
  (h0 : ∀ j' ≠ j, Subsingleton (N.obj.obj (⟨A.pos.2, j'⟩ : Y.Site)))

namespace External

/-- The multiples of a generator. -/
def lineEquiv : ℂ ≃ₗ[ℂ] N.obj.obj (⟨A.pos.2, j⟩ : Y.Site) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ (N.obj.obj (⟨A.pos.2, j⟩ : Y.Site)) e) he

variable (i) in
open scoped Classical in
/-- The coefficient of the generator in a tensor of sections. -/
def lineCoeff (M : X.Modules) : PairTot M N A.pos →ₗ[ℂ] M.obj.obj (⟨A.pos.1, i⟩ : X.Site) :=
  TensorProduct.lift ((LinearMap.lsmul ℂ (M.obj.obj (⟨A.pos.1, i⟩ : X.Site))).flip.compl₁₂
    (DirectSum.component ℂ ℤ (fun k => M.obj.obj (⟨A.pos.1, k⟩ : X.Site)) i)
    ((lineEquiv e he).symm.toLinearMap ∘ₗ
      DirectSum.component ℂ ℤ (fun k => N.obj.obj (⟨A.pos.2, k⟩ : Y.Site)) j))

theorem lineCoeff_weightTmul (M : X.Modules) (x : M.obj.obj (⟨A.pos.1, i⟩ : X.Site)) :
    lineCoeff i e he M (weightTmul M N A h x e).1 = x := by
  classical
  have h1 : (lineEquiv e he).symm e = 1 :=
    (LinearEquiv.symm_apply_eq _).2 (one_smul ℂ e).symm
  rw [coe_weightTmul, lineCoeff, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.flip_apply, LinearMap.lsmul_apply, LinearMap.comp_apply, DirectSum.component.lof_self,
    DirectSum.component.lof_self, LinearEquiv.coe_coe, h1, one_smul]

include he h0 in
/-- **Tensoring with the generator of the line is bijective.** -/
theorem bijective_weightTmul_line (M : X.Modules) :
    Function.Bijective fun x => weightTmul M N A h x e := by
  let L := lineCoeff i e he M ∘ₗ (weightPart M N A).subtype
  have hL (x : M.obj.obj (⟨A.pos.1, i⟩ : X.Site)) : L (weightTmul M N A h x e) = x :=
    lineCoeff_weightTmul h e he M x
  refine ⟨fun x y hxy => (hL x).symm.trans ((congrArg L hxy).trans (hL y)), fun z =>
    ⟨L z, ?_⟩⟩
  have key : (weightTmul M N A h).flip e ∘ₗ L = LinearMap.id := by
    refine weightPart_ext M N (A := A) (W := weightPart M N A) fun i' j' hij x y => ?_
    show weightTmul M N A h (L (weightTmul M N A hij x y)) e = weightTmul M N A hij x y
    by_cases hj : j' = j
    · subst hj
      obtain rfl : i' = i := by omega
      obtain ⟨c, rfl⟩ := he.2 y
      rw [map_smul, map_smul, hL, map_smul, LinearMap.smul_apply]
    · have := h0 j' hj
      rw [Subsingleton.elim y 0, map_zero, map_zero, map_zero, LinearMap.zero_apply]
  exact LinearMap.congr_fun key z

theorem map_id_weightTmul {M M' : X.Modules} (φ : M ⟶ M') (x : M.obj.obj (⟨A.pos.1, i⟩ : X.Site)) :
    (map φ (𝟙 N)).hom.app A (weightTmul M N A h x e) =
      weightTmul M' N A h (φ.hom.app _ x) e :=
  Subtype.ext (pairTotMap_totOf φ (𝟙 N) A.pos i j x e)

end External

/-- **The value of the external product with a line.** -/
def externalLineValueIso :
    RightModule.valueAt ℂ (⟨A.pos.1, i⟩ : X.Site) ≅
      (externalProduct X Y).flip.obj N ⋙ RightModule.valueAt ℂ A :=
  NatIso.ofComponents
    (fun M => (LinearEquiv.ofBijective ((External.weightTmul M N A h).flip e)
      (External.bijective_weightTmul_line h e he h0 M)).toModuleIso)
    fun {M M'} φ => ModuleCat.hom_ext <| LinearMap.ext fun x => by
      exact (External.map_id_weightTmul (M := M) (M' := M') h e φ x).symm

end AlgebraicGeometry.GradedRingDiagram

end
