/-
The colouring theory on extended surfaces, and its symmetry under permutations of the colours.
-/
import Canon.Bordism.ExtendedTQFT
import Canon.Lemmas.Bordism.Colouring

/-!
# The colouring theory on extended surfaces

For a finite set `κ` of colours the functions on the colourings of surfaces, with the maps of
colourings of bordisms, are a theory on extended surfaces: weights and Lagrangian subspaces are
ignored.  A permutation of the colours commutes with the whole theory.

## Main definitions

* `BordismB.Colouring.extended κ`: the theory.
* `BordismB.Colouring.recolour g M`: the action of a permutation `g` of the colours.

## Main results

* `BordismB.Colouring.colourMap_comp_recolour`, `tensorMap_recolour`: it commutes with the maps of
  bordisms and with the tensor comparison.
-/

open scoped Manifold ContDiff TensorProduct
open Manifold

noncomputable section

namespace BordismB.Colouring

variable {m : ℕ} {M N M' : ClosedOrientedManifold m} {κ : Type}

/-- The permutation `g` of the colours, on functions of colourings. -/
def recolour (g : Equiv.Perm κ) (M : ClosedOrientedManifold m) :
    (LocallyConstant M.carrier κ → ℂ) →ₗ[ℂ] (LocallyConstant M.carrier κ → ℂ) :=
  LinearMap.funLeft ℂ ℂ (LocallyConstant.congrRight g)

@[simp]
theorem recolour_apply (g : Equiv.Perm κ) (f : LocallyConstant M.carrier κ → ℂ)
    (c : LocallyConstant M.carrier κ) : recolour g M f c = f (c.map g) :=
  rfl

/-- Recolouring commutes with the maps of bordisms. -/
theorem colourMap_comp_recolour [Finite κ] (g : Equiv.Perm κ) (W : BordismB M N) :
    colourMap ℂ κ W ∘ₗ recolour g M = recolour g N ∘ₗ colourMap ℂ κ W := by
  let e : LocallyConstant N.carrier κ ≃ LocallyConstant N.carrier κ :=
    LocallyConstant.congrRight g
  unfold colourMap recolour
  rw [← LinearMap.spanMap_comp_left, ← LinearMap.spanMap_comp_right _ _ e]
  refine LinearMap.spanMap_congr (LocallyConstant.congrRight g) (fun _ => rfl) fun c => ?_
  exact (e.symm_apply_apply (resOut W c))

/-- Recolouring commutes with the tensor comparison. -/
theorem tensorMap_recolour (g : Equiv.Perm κ) (f : LocallyConstant M.carrier κ → ℂ)
    (f' : LocallyConstant M'.carrier κ → ℂ) :
    tensorMap ℂ κ M M' (recolour g M f ⊗ₜ recolour g M' f') =
      recolour g (M.sum M') (tensorMap ℂ κ M M' (f ⊗ₜ f')) :=
  rfl

/-- Recolouring fixes the space of the empty manifold. -/
theorem recolour_of_isEmpty [IsEmpty M.carrier] (g : Equiv.Perm κ)
    (f : LocallyConstant M.carrier κ → ℂ) : recolour g M f = f :=
  funext fun c => congrArg f (LocallyConstant.ext fun x => isEmptyElim x)

variable [Finite κ]

/-- The map of an extended mapping cylinder is the pushforward. -/
theorem colourMap_mappingCylinder {S S' : ExtendedSurface}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f) :
    colourMap ℂ κ (ExtendedBordismB.mappingCylinder f hf).toBordismB =
      pushforward ℂ κ ⟨f, f.continuous⟩ := by
  refine (colourMap_relabelIn (BordismB.cylinder S'.surface) f hf).trans ?_
  rw [colourMap_cylinder, LinearMap.id_comp]

variable (κ)

/-- **The colouring theory on extended surfaces**: functions on the colourings of the components
of a surface, the maps of colourings of bordisms. -/
def extended : ExtendedTQFTB fun S : ExtendedSurface =>
    LocallyConstant S.surface.carrier κ → ℂ where
  map W := colourMap ℂ κ W.toBordismB
  tensor S S' := LinearEquiv.ofBijective (tensorMap ℂ κ S.surface S'.surface) tensorMap_bijective
  unit := (LinearEquiv.ofBijective (unitMap ℂ κ 2) unitMap_bijective).symm
  map_congr _ _ ψ hψ hin hout _ := colourMap_eq_of_equiv ⟨ψ, hψ, hin, hout⟩
  map_gluing _ _ _ _ _ h := h.1.colourMap_comp.symm
  map_cylinder S := colourMap_cylinder S.surface
  map_sum W W' x y := LinearMap.congr_fun (colourMap_sum W.toBordismB W'.toBordismB) (x ⊗ₜ y)
  map_associator S S' S'' x y z := by
    refine (LinearMap.congr_fun (colourMap_mappingCylinder _ _) _).trans ?_
    exact LinearMap.congr_fun
      (pushforward_sumAssoc_comp_tensorMap S.surface S'.surface S''.surface) ((x ⊗ₜ y) ⊗ₜ z)
  map_leftUnitor S v x := by
    obtain ⟨r, rfl⟩ := (unitMap_bijective (k := ℂ) (κ := κ) (m := 2)).2 v
    refine (LinearMap.congr_fun (colourMap_mappingCylinder _ _) _).trans ?_
    refine (LinearMap.congr_fun (pushforward_emptySum_comp_tensorMap S.surface)
      (r ⊗ₜ x)).trans ?_
    refine (TensorProduct.lid_tmul _ _).trans (congrArg (· • x) ?_)
    exact ((LinearEquiv.ofBijective (unitMap ℂ κ 2) unitMap_bijective).symm_apply_apply r).symm
  map_rightUnitor S x v := by
    obtain ⟨r, rfl⟩ := (unitMap_bijective (k := ℂ) (κ := κ) (m := 2)).2 v
    refine (LinearMap.congr_fun (colourMap_mappingCylinder _ _) _).trans ?_
    refine (LinearMap.congr_fun (pushforward_sumEmpty_comp_tensorMap S.surface)
      (x ⊗ₜ r)).trans ?_
    refine (TensorProduct.rid_tmul _ _).trans (congrArg (· • x) ?_)
    exact ((LinearEquiv.ofBijective (unitMap ℂ κ 2) unitMap_bijective).symm_apply_apply r).symm
  map_braiding S S' x y := by
    refine (LinearMap.congr_fun (colourMap_mappingCylinder _ _) _).trans ?_
    exact LinearMap.congr_fun
      (pushforward_sumComm_comp_tensorMap S.surface S'.surface) (x ⊗ₜ y)

@[simp]
theorem extended_map {S S' : ExtendedSurface} (W : ExtendedBordismB S S') :
    (extended κ).map W = colourMap ℂ κ W.toBordismB :=
  rfl

/-- The space of a connected surface has one dimension for every colour. -/
theorem finrank_of_connectedSpace (M : ClosedOrientedManifold m) [ConnectedSpace M.carrier] :
    Module.finrank ℂ (LocallyConstant M.carrier κ → ℂ) = Nat.card κ := by
  classical
  let _ := Fintype.ofFinite (LocallyConstant M.carrier κ)
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun c => c (Classical.arbitrary M.carrier)
      invFun := LocallyConstant.const M.carrier
      left_inv := fun c => (c.eq_const _).symm
      right_inv := fun _ => rfl }

/-- A closed connected bordism acts as the number of colours. -/
theorem extended_map_closed
    (W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    [ConnectedSpace W.toBordismB.carrier] :
    (extended κ).unit ((extended κ).map W ((extended κ).unit.symm 1)) = (Nat.card κ : ℂ) := by
  let _ := Fintype.ofFinite κ
  have : IsEmpty ExtendedSurface.empty.surface.carrier := ExtendedSurface.isEmpty_surface_empty
  refine ((extended κ).unit.eq_symm_apply).1 ?_
  funext ψ
  refine (colourMap_apply_of_isEmpty W.toBordismB _ ψ).trans ?_
  show ∑ _a : κ, (1 : ℂ) = (Nat.card κ : ℂ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_one, Nat.card_eq_fintype_card]

end BordismB.Colouring

end
