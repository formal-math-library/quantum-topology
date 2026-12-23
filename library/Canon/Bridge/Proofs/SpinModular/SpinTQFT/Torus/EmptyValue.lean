/-
The plain value of the closed trace of a spin surface.
-/
import Canon.Bridge.Proofs.BHMV.LinkedSum
import Canon.Bridge.Proofs.Bordism.EmptyEnds
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Category
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.Dimension
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.Model
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Universal.ClosedTrace
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Colour
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.GenusOneCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Union
import Canon.Other.Proofs.TQFT.BHMV.UniversalConstruction.Proofs
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# The plain value of a closed trace

A field theory on linked bordisms gives, spin structures forgotten, linear maps for the morphisms
of spin surfaces that respect composition, disjoint unions and the structural isomorphisms.  So
the closed trace of the identity of a spin surface with a dual has for `θ_p` the dimension of the
space of its surface; for the torus at a spin root this is `r - 1`.

## Main definitions

* `Canon.LinkedFieldTheory.spinMap F f`: the linear map of a morphism of spin surfaces.

## Main results

* `Canon.bhmvSpace.thetaValue_closedTrace_id`
* `Canon.SpinTQFT.thetaValue_closedTrace_lieTorus`
-/

open scoped Manifold ContDiff Topology TensorProduct
open CategoryTheory MonoidalCategory Module
open BordismB.ExtendedSpinSurface (SpinIso ofIso homMk)

noncomputable section

namespace Canon

namespace SpinLinkedBordism

/-- Equivalent spin linked bordisms are equivalent without their spin structures. -/
theorem IsEquivalent.toLinkedBordism_isEquivalent {S T : BordismB.ExtendedSpinSurface}
    {M N : SpinLinkedBordism S T} (h : M.IsEquivalent N) :
    M.toLinkedBordism.IsEquivalent N.toLinkedBordism := by
  obtain ⟨hw, φ, -, hφ, hin, hout, hl, -⟩ := h
  exact LinkedBordism.isEquivalent_of_support_eq hw φ
    ((_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).1 hφ) hin hout hl

end SpinLinkedBordism

namespace LinkedFieldTheory

variable {k : Type*} [Field k] {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)]
  [∀ S, Module k (V S)] (F : LinkedFieldTheory k V)

/-- Linked bordisms equivalent after moving have the moved maps. -/
theorem map_castSurfaces {S S' T T' : ExtendedSurface} (hS : S = S') (hT : T = T')
    {x : LinkedBordism S T} {y : LinkedBordism S' T'}
    (h : (cast (congrArg₂ LinkedBordism hS hT) x).IsEquivalent y) (v : V S') :
    F.map x ((LinearEquiv.cast (R := k) hS).symm v) =
      (LinearEquiv.cast (R := k) hT).symm (F.map y v) := by
  subst hS hT
  exact LinearMap.congr_fun (F.map_congr h) v

/-- Cylinders of one map between equal surfaces have the moved maps. -/
theorem map_cylinder_cast {S S' T T' : ExtendedSurface} (hS : S = S') (hT : T = T')
    (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hφ : IsOrientationPreserving S.surface.orientation T.surface.orientation φ)
    (φ' : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier)
    (hφ' : IsOrientationPreserving S'.surface.orientation T'.surface.orientation φ')
    (e : ∀ x y, HEq x y → HEq (φ x) (φ' y)) (v : V S') :
    F.map (LinkedBordism.cylinder φ hφ) ((LinearEquiv.cast (R := k) hS).symm v) =
      (LinearEquiv.cast (R := k) hT).symm (F.map (LinkedBordism.cylinder φ' hφ') v) := by
  subst hS hT
  obtain rfl : φ = φ' := Diffeomorph.ext fun x => eq_of_heq (e x x HEq.rfl)
  rfl

/-- Tensors of moved vectors are moved tensors. -/
theorem tensor_cast {S S' T T' : ExtendedSurface} (hS : S = S') (hT : T = T') (v : V S')
    (w : V T') :
    F.tensor S T ((LinearEquiv.cast (R := k) hS).symm v ⊗ₜ
        (LinearEquiv.cast (R := k) hT).symm w) =
      (LinearEquiv.cast (R := k) (congrArg₂ ExtendedSurface.disjointUnion hS hT)).symm
        (F.tensor S' T' (v ⊗ₜ w)) := by
  subst hS hT
  rfl

/-- Two moves are one. -/
theorem cast_symm_cast_symm {S S' S'' : ExtendedSurface} (h : S = S') (h' : S' = S'') (v : V S'') :
    (LinearEquiv.cast (R := k) h).symm ((LinearEquiv.cast (R := k) h').symm v) =
      (LinearEquiv.cast (R := k) (h.trans h')).symm v := by
  subst h h'
  rfl

variable {S T U : BordismB.ExtendedSpinSurface}

/-- The linear map of a morphism of spin surfaces, spin structures forgotten. -/
def spinMap (f : S ⟶ T) : (V S.toExtendedSurface.toOther) →ₗ[k] (V T.toExtendedSurface.toOther) :=
  Quotient.lift (fun M : SpinLinkedBordism S T => F.map M.toLinkedBordism)
    (fun M N (h : M.IsEquivalent N) => F.map_congr h.toLinkedBordism_isEquivalent) f

theorem spinMap_id (S : BordismB.ExtendedSpinSurface) : F.spinMap (𝟙 S) = LinearMap.id :=
  F.map_id S.toExtendedSurface.toOther

theorem spinMap_comp_apply (f : S ⟶ T) (g : T ⟶ U) (v : V S.toExtendedSurface.toOther) :
    F.spinMap (f ≫ g) v = F.spinMap g (F.spinMap f v) := by
  obtain ⟨M, rfl⟩ := BordismB.ExtendedSpinSurface.homMk_surjective f
  obtain ⟨N, rfl⟩ := BordismB.ExtendedSpinSurface.homMk_surjective g
  exact LinearMap.congr_fun (F.map_comp M.toLinkedBordism N.toLinkedBordism) v

/-- An isomorphism acts by its cylinder. -/
theorem spinMap_ofIso (g : SpinIso S T) (v : V S.toExtendedSurface.toOther) :
    F.spinMap (ofIso g) v =
      F.map (LinkedBordism.cylinder g.toDiffeomorph g.isOrientationPreserving) v := by
  show F.map ((LinkedBordism.unitCylinder S.toExtendedSurface).postcomp
    (T' := T.toExtendedSurface.toOther) g.toDiffeomorph g.isOrientationPreserving) v = _
  refine (LinearMap.congr_fun (F.map_congr
    ((LinkedBordism.unitCylinder S.toExtendedSurface).comp_cylinder
      (T' := T.toExtendedSurface.toOther) g.toDiffeomorph g.isOrientationPreserving
      g.preservesLagrangian).symm) v).trans ?_
  rw [F.map_comp, F.map_id]
  rfl

/-- The tensor of the spaces of two spin surfaces into the space of their union. -/
def spinTensor (S T : BordismB.ExtendedSpinSurface) :
    (V S.toExtendedSurface.toOther) ⊗[k] (V T.toExtendedSurface.toOther) ≃ₗ[k]
      (V (S.disjointUnion T).toExtendedSurface.toOther) :=
  (F.tensor _ _).trans (LinearEquiv.cast (R := k)
    (BordismB.ExtendedSurface.toOther_sum S.toExtendedSurface T.toExtendedSurface)).symm

/-- Side by side morphisms act on tensors factor by factor. -/
theorem spinMap_tensorHom {S' T' : BordismB.ExtendedSpinSurface} (f : S ⟶ T) (g : S' ⟶ T')
    (u : V S.toExtendedSurface.toOther)
    (v : V S'.toExtendedSurface.toOther) :
    F.spinMap (f ⊗ₘ g) (F.spinTensor S S' (u ⊗ₜ v)) =
      F.spinTensor T T' (F.spinMap f u ⊗ₜ F.spinMap g v) := by
  obtain ⟨M, rfl⟩ := BordismB.ExtendedSpinSurface.homMk_surjective f
  obtain ⟨N, rfl⟩ := BordismB.ExtendedSpinSurface.homMk_surjective g
  refine (F.map_castSurfaces (BordismB.ExtendedSurface.toOther_sum _ _)
    (BordismB.ExtendedSurface.toOther_sum _ _) (x := M.toLinkedBordism.sumOver N.toLinkedBordism)
    (y := M.toLinkedBordism.sum N.toLinkedBordism) ?_ _).trans (congrArg _ ?_)
  · exact LinkedBordism.isEquivalent_castSurfaces (BordismB.ExtendedSurface.toOther_sum _ _)
      (BordismB.ExtendedSurface.toOther_sum _ _) rfl (Diffeomorph.refl _ _ _)
      (isOrientationPreserving_id _) (eS := id) (fun _ => HEq.rfl) (eT := id) (fun _ => HEq.rfl)
      (fun _ => Filter.Eventually.of_forall fun _ => rfl)
      (fun _ => Filter.Eventually.of_forall fun _ => rfl)
      ((congrArg (fun f => f '' _) tangentMap_id).trans (Set.image_id _))
  · exact LinearMap.congr_fun (F.map_sum M.toLinkedBordism N.toLinkedBordism) (u ⊗ₜ v)

/-- The exchange acts by exchanging the factors. -/
theorem spinMap_braiding (u : V S.toExtendedSurface.toOther) (v : V T.toExtendedSurface.toOther) :
    F.spinMap (β_ S T).hom (F.spinTensor S T (u ⊗ₜ v)) = F.spinTensor T S (v ⊗ₜ u) := by
  refine (F.spinMap_ofIso _ _).trans ((F.map_cylinder_cast
    (BordismB.ExtendedSurface.toOther_sum _ _) (BordismB.ExtendedSurface.toOther_sum _ _) _ _
    (Diffeomorph.sumComm (𝓡 2) _ ∞ _) (isOrientationPreserving_sumComm _ _ (n := ∞))
    (fun x y h => by
      obtain rfl := eq_of_heq h
      exact HEq.rfl) _).trans (congrArg _ ?_))
  exact F.map_sumComm _ _ u v

/-- Reassociation acts by reassociating the factors. -/
theorem spinMap_associator (u : V S.toExtendedSurface.toOther) (v : V T.toExtendedSurface.toOther)
    (w : V U.toExtendedSurface.toOther) :
    F.spinMap (α_ S T U).hom
        (F.spinTensor (S ⊗ T) U (F.spinTensor S T (u ⊗ₜ v) ⊗ₜ w)) =
      F.spinTensor S (T ⊗ U) (u ⊗ₜ F.spinTensor T U (v ⊗ₜ w)) := by
  refine (F.spinMap_ofIso _ _).trans ?_
  have hl := F.tensor_cast (BordismB.ExtendedSurface.toOther_sum S.toExtendedSurface
    T.toExtendedSurface) (T := U.toExtendedSurface.toOther) rfl (F.tensor _ _ (u ⊗ₜ v)) w
  have hr := F.tensor_cast (S := S.toExtendedSurface.toOther) rfl
    (BordismB.ExtendedSurface.toOther_sum T.toExtendedSurface U.toExtendedSurface) u
    (F.tensor _ _ (v ⊗ₜ w))
  have h := F.map_cylinder_cast
    ((BordismB.ExtendedSurface.toOther_sum (S.disjointUnion T).toExtendedSurface
      U.toExtendedSurface).trans (congrArg₂ ExtendedSurface.disjointUnion
      (BordismB.ExtendedSurface.toOther_sum S.toExtendedSurface T.toExtendedSurface) rfl))
    ((BordismB.ExtendedSurface.toOther_sum S.toExtendedSurface
      (T.disjointUnion U).toExtendedSurface).trans (congrArg₂ ExtendedSurface.disjointUnion rfl
      (BordismB.ExtendedSurface.toOther_sum T.toExtendedSurface U.toExtendedSurface)))
    (SpinIso.sumAssoc S T U).toDiffeomorph (SpinIso.sumAssoc S T U).isOrientationPreserving
    (Diffeomorph.sumAssoc (𝓡 2) _ ∞ _ _)
    (isOrientationPreserving_sumAssoc _ _ _ (n := ∞) (by simp))
    (fun x y h => by
      obtain rfl := eq_of_heq h
      exact HEq.rfl)
    (F.tensor _ _ (F.tensor _ _ (u ⊗ₜ v) ⊗ₜ w))
  rw [F.map_sumAssoc] at h
  refine (congrArg (F.map _) ((congrArg (LinearEquiv.cast (R := k)
      (BordismB.ExtendedSurface.toOther_sum (S.disjointUnion T).toExtendedSurface
        U.toExtendedSurface)).symm hl).trans (cast_symm_cast_symm _ _ _))).trans (h.trans ?_)
  exact (cast_symm_cast_symm _ _ _).symm.trans (congrArg (LinearEquiv.cast (R := k)
    (BordismB.ExtendedSurface.toOther_sum S.toExtendedSurface
      (T.disjointUnion U).toExtendedSurface)).symm hr.symm)

/-- The covector of the empty spin surface. -/
def spinUnit : (V BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther) ≃ₗ[k] k :=
  (LinearEquiv.cast (R := k) BordismB.ExtendedSurface.toOther_empty).trans F.unit

/-- The right unitor acts by the covector. -/
theorem spinMap_rightUnitor (v : V S.toExtendedSurface.toOther)
    (w : V BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther) :
    F.spinMap (ρ_ S).hom (F.spinTensor S BordismB.ExtendedSpinSurface.empty (v ⊗ₜ w)) =
      F.spinUnit w • v := by
  obtain ⟨w, rfl⟩ :=
    (LinearEquiv.cast (R := k) BordismB.ExtendedSurface.toOther_empty).symm.surjective w
  refine (F.spinMap_ofIso _ _).trans ?_
  have hl := F.tensor_cast (S := S.toExtendedSurface.toOther) rfl
    BordismB.ExtendedSurface.toOther_empty v w
  have h := F.map_cylinder_cast
    ((BordismB.ExtendedSurface.toOther_sum S.toExtendedSurface
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface).trans
      (congrArg₂ ExtendedSurface.disjointUnion rfl BordismB.ExtendedSurface.toOther_empty))
    (T' := S.toExtendedSurface.toOther) rfl
    (SpinIso.sumEmpty S).toDiffeomorph (SpinIso.sumEmpty S).isOrientationPreserving
    (Diffeomorph.sumEmpty (𝓡 2) _ (M' := ExtendedSurface.empty.surface.carrier) ∞)
    (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))
    (fun x y h => by
      obtain rfl := eq_of_heq h
      exact HEq.rfl)
    (F.tensor _ _ (v ⊗ₜ w))
  rw [F.map_sumEmpty] at h
  refine (congrArg (F.map _) ((congrArg (LinearEquiv.cast (R := k)
    (BordismB.ExtendedSurface.toOther_sum S.toExtendedSurface
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface)).symm hl).trans
        (cast_symm_cast_symm _ _ _))).trans (h.trans ?_)
  exact (congrArg (fun z => F.unit z • v) (LinearEquiv.apply_symm_apply
    (LinearEquiv.cast (R := k) BordismB.ExtendedSurface.toOther_empty) w)).symm

/-- The left unitor acts by the covector. -/
theorem spinMap_leftUnitor (v : V S.toExtendedSurface.toOther)
    (w : V BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther) :
    F.spinMap (λ_ S).hom (F.spinTensor BordismB.ExtendedSpinSurface.empty S (w ⊗ₜ v)) =
      F.spinUnit w • v := by
  rw [show (λ_ S).hom = (β_ (𝟙_ BordismB.ExtendedSpinSurface) S).hom ≫ (ρ_ S).hom by
    simp [braiding_tensorUnit_left]]
  exact (F.spinMap_comp_apply _ _ _).trans
    ((congrArg _ (F.spinMap_braiding _ _)).trans (F.spinMap_rightUnitor v w))

/-- **The closed trace of the identity is the dimension.** -/
theorem spinUnit_spinMap_closedTrace_id (S T : BordismB.ExtendedSpinSurface) [ExactPairing S T] :
    F.spinUnit (F.spinMap (SpinTQFT.closedTrace S T (𝟙 S)) (F.spinUnit.symm 1)) =
      (finrank k (V S.toExtendedSurface.toOther) : k) := by
  have := F.finite S.toExtendedSurface.toOther
  let e : (V BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther) := F.spinUnit.symm 1
  obtain ⟨t, ht⟩ : ∃ t, F.spinTensor S T t = F.spinMap (η_ S T) e :=
    (F.spinTensor S T).surjective _
  obtain ⟨I, hI⟩ := TensorProduct.exists_finset t
  let b : (V T.toExtendedSurface.toOther) ⊗[k] (V S.toExtendedSurface.toOther) →ₗ[k] k :=
    F.spinUnit.toLinearMap ∘ₗ F.spinMap (ε_ S T) ∘ₗ (F.spinTensor T S).toLinearMap
  -- the zigzag writes the identity as a sum of rank one maps
  have hid : LinearMap.id = ∑ i ∈ I, (TensorProduct.curry b i.2).smulRight i.1 := by
    refine LinearMap.ext fun x => ?_
    have h : F.spinMap (((η_ S T ⊗ₘ 𝟙 S) ≫ (α_ S T S).hom ≫ (𝟙 S ⊗ₘ ε_ S T)) ≫ (ρ_ S).hom)
        (F.spinTensor BordismB.ExtendedSpinSurface.empty S (e ⊗ₜ x)) = x := by
      rw [tensorHom_id, id_tensorHom, ExactPairing.evaluation_coevaluation, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
      refine (F.spinMap_leftUnitor x e).trans ?_
      rw [show F.spinUnit e = 1 from F.spinUnit.apply_symm_apply 1, one_smul]
    replace h := ((F.spinMap_comp_apply _ _ _).trans (congrArg (F.spinMap (ρ_ S).hom)
      ((F.spinMap_comp_apply _ _ _).trans ((F.spinMap_comp_apply _ _ _).trans
        (congrArg (fun z => F.spinMap (𝟙 S ⊗ₘ ε_ S T) (F.spinMap (α_ S T S).hom z))
          (F.spinMap_tensorHom (η_ S T) (𝟙 S) e x)))))).symm.trans h
    rw [spinMap_id, LinearMap.id_apply, ← ht, hI] at h
    simp only [_root_.map_sum, TensorProduct.sum_tmul] at h
    rw [LinearMap.id_apply, LinearMap.sum_apply]
    refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (congrArg (fun z => F.spinMap (ρ_ S).hom (F.spinMap (𝟙 S ⊗ₘ ε_ S T) z))
      (F.spinMap_associator i.1 i.2 x)).trans ?_
    refine (congrArg (F.spinMap (ρ_ S).hom) (F.spinMap_tensorHom (𝟙 S) (ε_ S T) i.1 _)).trans ?_
    refine (F.spinMap_rightUnitor _ _).trans ?_
    rw [spinMap_id]
    rfl
  rw [SpinTQFT.closedTrace, id_whiskerRight, Category.id_comp]
  refine (congrArg F.spinUnit ((F.spinMap_comp_apply _ _ _).trans
    (F.spinMap_comp_apply _ _ _))).trans ?_
  rw [← ht, hI, ← LinearMap.trace_id, hid]
  simp only [_root_.map_sum, LinearMap.trace_smulRight]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun z => F.spinUnit (F.spinMap (ε_ S T) z)) (F.spinMap_braiding i.1 i.2)

end LinkedFieldTheory

namespace bhmvSpace

variable {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}

/-- **The closed trace of the identity has for `θ_p` the dimension of the space.** -/
theorem thetaValue_closedTrace_id (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W)) {S T : BordismB.ExtendedSpinSurface}
    [ExactPairing S T]
    {W : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty BordismB.ExtendedSpinSurface.empty}
    (hW : homMk W = SpinTQFT.closedTrace S T (𝟙 S)) :
    θ W.toLinkedBordism.withEmptySource.withEmptyTarget =
      (finrank ℂ (bhmvSpace θ S.toExtendedSurface.toOther) : ℂ) := by
  obtain ⟨huniq, hF⟩ := exists_bhmv_tqft_proved p hp a ha
  obtain ⟨-, ⟨F, -, hunit, hmap, -, -⟩, -⟩ := hF θ hθ
  have hclosed : ∀ {E : ExtendedSurface} [IsEmpty E.surface.carrier]
      (hE : E = ExtendedSurface.empty) (X : LinkedBordism E E),
      θ X.withEmptySource.withEmptyTarget = F.unit (LinearEquiv.cast (R := ℂ) hE
        (F.map X ((LinearEquiv.cast (R := ℂ) hE).symm (F.unit.symm 1)))) := by
    intro E _ hE X
    subst hE
    refine (hunit _).symm.trans ((congrArg F.unit (hmap _)).symm.trans ?_)
    exact congrArg (fun f => F.unit (f (F.unit.symm 1)))
      (F.map_congr ((LinkedBordism.withEmptyTarget_isEquivalent _).trans
        X.withEmptySource_isEquivalent))
  refine (hclosed BordismB.ExtendedSurface.toOther_empty W.toLinkedBordism).trans ?_
  show F.spinUnit (F.spinMap (homMk W) (F.spinUnit.symm 1)) = _
  rw [hW]
  exact F.spinUnit_spinMap_closedTrace_id S T

end bhmvSpace

namespace SpinTQFT

/-- The space of the torus has dimension `r - 1`. -/
theorem finrank_bhmvSpace_lieTorus {r : ℕ} {a : ℂˣ} (ha : SpinModular.IsSpinRoot r a)
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, LinkedBordism.IsThetaValue (2 * r) a W (θ W)) :
    finrank ℂ (bhmvSpace θ lieTorus.toExtendedSurface.toOther) = r - 1 := by
  have hr : 4 ≤ r := Nat.le_of_dvd ha.pos ha.four_dvd
  let X := lieTorus.toExtendedSurface.toOther
  have hX : IsSurfaceOfType 1 0 X.surface.reverse.carrier :=
    isSurfaceOfType_circle_prod.of_homeomorph circleProdHomeomorph.symm
  have : ConnectedSpace X.surface.carrier := hX.connectedSpace
  obtain ⟨e₁, he₁⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType X.surface.reverse hX
  obtain ⟨e₂, he₂⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType FlatTorus.orientedTorus
    (g := 1) (isSurfaceOfType_circle_prod.of_homeomorph circleProdHomeomorph.symm)
  have hd : 2 * (2 * r) = 4 * r := by ring
  rw [bhmvSpace.finrank_eq_of_collar (by omega) (hd ▸ ha.primitive) hθ
    (IsBoundaryCollar.comp_diffeomorph GenusOneCollar.isBoundaryCollar_collar
      (e₁.trans e₂.symm) (he₁.trans_diffeomorph he₂.symm_diffeomorph))]
  exact GenusOneSpace.finrank_eq_sub_one (by omega) ha.primitive

/-- **The closed trace of the identity of the torus has plain value `r - 1`.** -/
theorem thetaValue_closedTrace_lieTorus {r : ℕ} {a : ℂˣ} (ha : SpinModular.IsSpinRoot r a)
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, LinkedBordism.IsThetaValue (2 * r) a W (θ W)) {Y : BordismB.ExtendedSpinSurface}
    [ExactPairing lieTorus Y]
    {W : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty BordismB.ExtendedSpinSurface.empty}
    (hW : homMk W = closedTrace lieTorus Y (𝟙 lieTorus)) :
    θ W.toLinkedBordism.withEmptySource.withEmptyTarget = ((r - 1 : ℕ) : ℂ) := by
  have hr : 4 ≤ r := Nat.le_of_dvd ha.pos ha.four_dvd
  have hd : 2 * (2 * r) = 4 * r := by ring
  rw [bhmvSpace.thetaValue_closedTrace_id (by omega) (hd ▸ ha.primitive) hθ hW,
    finrank_bhmvSpace_lieTorus ha hθ]

end SpinTQFT

end Canon

end
