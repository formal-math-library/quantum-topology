import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.Representation
import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.Weight

/-!
# The representation on the sections of an equivariant sheaf

Let an affine group scheme `G` over `ℂ` act on `X`. The points of `G` act on the sections of an
equivariant quasi-coherent module over an affine open that `G` preserves: semilinearly, compatibly
with restriction, and regularly in the point.

## Main definitions

* `ComplementaryLemmas.pointRep`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules MatrixFactorization

noncomputable section

namespace ComplementaryLemmas

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section General

universe u

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X] {E : X.left.Modules}
  (φ : (pullback (γ[G, X] : G ⊗ X ⟶ X).left).obj E ⟶ (pullback (snd G X).left).obj E)
  {U V : X.left.Opens} (hU : IsStableOpen G X U) (hV : IsStableOpen G X V)

/-- The action of the points is semilinear. -/
theorem actionAtPoint_smul (t : 𝟙_ (Over S) ⟶ G) (a : Γ(X.left, U)) (m : Γ(E, U)) :
    actionAtPoint φ hU t (a • m) =
      (pointSection X t ≫ γ[G, X]).left.appLE U U (le_preimage_pointSection_smul hU t) a •
        actionAtPoint φ hU t m := by
  have e : (γ[G, X] : G ⊗ X ⟶ X).left.appLE U ((snd G X).left ⁻¹ᵁ U) hU.ge ≫
      (pointSection X t).left.appLE _ U (le_preimage_pointSection t U) =
        (pointSection X t ≫ γ[G, X]).left.appLE U U (le_preimage_pointSection_smul hU t) := by
    rw [Scheme.Hom.appLE_comp_appLE]
    rfl
  exact (congrArg _ (coaction_smul φ hU a m)).trans
    ((valueAtSection_smul E (pointSection_left_snd X t) _ _ _).trans
      (congrArg (· • _) (ConcreteCategory.congr_hom e a)))

/-- The action of the points commutes with restriction. -/
theorem res_actionAtPoint (t : 𝟙_ (Over S) ⟶ G) (h : V ≤ U) (m : Γ(E, U)) :
    E.res h (actionAtPoint φ hU t m) = actionAtPoint φ hV t (E.res h m) := by
  have h' : (snd G X).left ⁻¹ᵁ V ≤ (snd G X).left ⁻¹ᵁ U := (snd G X).left.preimage_mono h
  have e : φ.app _ (pullbackSectionHom _ E hV.ge (E.res h m)) =
      ((pullback (snd G X).left).obj E).res h' (φ.app _ (pullbackSectionHom _ E hU.ge m)) := by
    rw [pullbackSection_res]
    exact (congrArg _ (res_pullbackSection E hU.ge h' m).symm).trans
      (QuasicoherentCharts.app_res φ h' _)
  exact (valueAtSection_res E (pointSection_left_snd X t) _ _ h h' _).symm.trans
    (congrArg _ e.symm)

end General

variable {G X : Over (Spec (CommRingCat.of ℂ))} [GrpObj G] [ModObj G X] {E : X.left.Modules}
  (φ : (pullback (γ[G, X] : G ⊗ X ⟶ X).left).obj E ⟶ (pullback (snd G X).left).obj E)
  {V : X.left.Opens} (hW : IsStableOpen G X V) [Module ℂ Γ(E, V)]
  (hc : ∀ (c : ℂ) (m : Γ(E, V)), c • m = constants V c • m)

/-- The action of a point on the sections over a stable open. -/
def pointLinearMap (t : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ G) : Γ(E, V) →ₗ[ℂ] Γ(E, V) :=
  { actionAtPoint φ hW t with
    map_smul' c m := by
      refine (congrArg _ (hc c m)).trans ((actionAtPoint_smul _ hW _ _ _).trans ?_)
      rw [appLE_constants]
      exact (hc c _).symm }

include hc in
/-- The action of the points is regular. -/
theorem actionAtPoint_mem_regularMaps {I : Type} {R : Subalgebra ℂ (I → ℂ)}
    {x : I → (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ G)} (e : Γ(G.left, ⊤) ≃+* R)
    (he : ∀ h t, (e h).1 t = pointValue (x t) h) [IsAffine G.left] [E.IsQuasicoherent]
    (hV : IsAffineOpen V) (m : Γ(E, V)) :
    (fun t => actionAtPoint φ hW (x t) m) ∈ regularMaps R Γ(E, V) :=
  (hasValues_valueAtSection E e he hc hV).mem_regularMaps (coaction φ hW m)

variable {T : Type} [Monoid T] {pt : T → (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ G)}
  (hpt₁ : pt 1 = 1) (hpt : ∀ s t, pt (s * t) = pt t * pt s)
  (h₁ : ∀ m : Γ(E, V), actionAtPoint φ hW 1 m = m)
  (hmul : ∀ s t (m : Γ(E, V)), actionAtPoint φ hW (s * t) m =
    actionAtPoint φ hW t (actionAtPoint φ hW s m))

/-- **The representation of the points** of `G` on the sections over a stable open. As a point acts
by its inverse, products are reversed. -/
def pointRep : Representation ℂ T Γ(E, V) where
  toFun t := pointLinearMap φ hW hc (pt t)
  map_one' := LinearMap.ext fun m =>
    (congrArg (fun t => actionAtPoint φ hW t m) hpt₁).trans (h₁ m)
  map_mul' s t := LinearMap.ext fun m =>
    (congrArg (fun t => actionAtPoint φ hW t m) (hpt s t)).trans (hmul (pt t) (pt s) m)

end ComplementaryLemmas
