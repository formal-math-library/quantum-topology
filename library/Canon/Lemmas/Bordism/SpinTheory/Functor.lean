/-
Functors on spin bordisms are symmetric monoidal functors.
-/
import Canon.Bordism.SpinExtendedTQFT
import Canon.Lemmas.Bordism.SpinTheory.Representatives
import Canon.Lemmas.Bordism.SpinTheory.SuperSpace

/-!
# Functors on spin bordisms as functors

A functor on spin bordisms is given by linear maps for the extended spin bordisms themselves.  These
maps are those of a symmetric monoidal functor from the category of extended spin surfaces, whose
morphisms are the classes of extended spin bordisms, to complex super vector spaces, and every such
functor arises from exactly one.

## Main definitions

* `BordismB.SpinFunctor.functor`: the functor.
-/

open CategoryTheory MonoidalCategory Manifold Set TensorProduct
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.SpinFunctor

attribute [local instance] ExtendedSpinBordism.category ExtendedSpinBordism.monoidalCategory
  ExtendedSpinBordism.symmetricCategory

variable (Z : SpinFunctor) {S T U S' T' : ExtendedSpinSurface}

/-- The super vector space of an extended spin surface. -/
def superSpace (S : ExtendedSpinSurface) : SuperSpace :=
  ⟨Z.space S, Z.parity S, Z.parity_parity S⟩

/-- The linear map of a class of extended spin bordisms. -/
def homMap (f : ExtendedSpinBordism.Hom S T) : Z.space S →ₗ[ℂ] Z.space T :=
  Quot.lift (fun W : SpinBordism S.toSpinSurface T.toSpinSurface =>
      Z.map (.ofSpinBordism W f.extended.weight))
    (fun _ _ ⟨ψ, h, h₁, h₂, hs⟩ => Z.map_congr _ _ ψ h h₁ h₂ rfl hs) f.spin

/-- The linear map of the class of an extended spin bordism is its map. -/
theorem homMap_of (W : ExtendedSpinBordism S T) : Z.homMap (.of W) = Z.map W := rfl

/-- The linear map of a composite. -/
theorem homMap_comp (f : ExtendedSpinBordism.Hom S T) (g : ExtendedSpinBordism.Hom T U) :
    Z.homMap (f.comp g) = Z.homMap g ∘ₗ Z.homMap f := by
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  obtain ⟨X, j₁, j₂, h⟩ := W₁.exists_isGluing W₂
  rw [h.of_comp_of]
  exact Z.map_gluing W₁ W₂ X j₁ j₂ h

/-- The linear map of an identity. -/
theorem homMap_id (S : ExtendedSpinSurface) : Z.homMap (𝟙 S) = LinearMap.id := by
  obtain ⟨W, hW, h⟩ := Z.map_cylinder S
  exact (congrArg Z.homMap hW.of_eq_id).symm.trans h

/-- The linear map of a disjoint union. -/
theorem homMap_tensor (f : ExtendedSpinBordism.Hom S T) (g : ExtendedSpinBordism.Hom S' T')
    (x : Z.space S) (y : Z.space S') :
    Z.homMap (f.tensor g) (Z.tensor S S' _ (isSum_union S S') (x ⊗ₜ[ℂ] y)) =
      Z.tensor T T' _ (isSum_union T T') (Z.homMap f x ⊗ₜ[ℂ] Z.homMap g y) := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨W', rfl⟩ := g.exists_rep
  exact Z.map_sum W W' _ (isSum_union S S') _ (isSum_union T T')
    (W.toSpinBordism.union W'.toSpinBordism).spin
    (W.toSpinBordism.union W'.toSpinBordism).restricts_in
    (W.toSpinBordism.union W'.toSpinBordism).restricts_out
    ((W.toSpinBordism.isPullback_inl W'.toSpinBordism).mono (subset_univ _))
    ((W.toSpinBordism.isPullback_inr W'.toSpinBordism).mono (subset_univ _)) x y

/-- The functor from extended spin surfaces to super vector spaces. -/
def functor : ExtendedSpinSurface ⥤ SuperSpace where
  obj := Z.superSpace
  map f := ⟨Z.homMap f, fun x => by
    obtain ⟨W, rfl⟩ := f.exists_rep
    exact Z.map_parity W x⟩
  map_id S := SuperSpace.Hom.ext (Z.homMap_id S)
  map_comp f g := SuperSpace.Hom.ext (Z.homMap_comp f g)

/-- The monoidal structure of the functor. -/
def coreMonoidal : Z.functor.CoreMonoidal where
  εIso := SuperSpace.isoMk (X := 𝟙_ SuperSpace) (Y := Z.superSpace .empty) Z.unit.symm fun c =>
    (Z.parity_empty _).symm
  μIso S T := SuperSpace.isoMk (X := Z.superSpace S ⊗ Z.superSpace T)
    (Y := Z.superSpace (S.union T)) (Z.tensor S T _ (isSum_union S T)) (LinearMap.congr_fun
      (f := (Z.tensor S T _ (isSum_union S T)).toLinearMap ∘ₗ
        TensorProduct.map (Z.parity S) (Z.parity T))
      (g := Z.parity (S.union T) ∘ₗ (Z.tensor S T _ (isSum_union S T)).toLinearMap)
      (TensorProduct.ext' (Z.tensor_parity S T _ (isSum_union S T))))
  μIso_hom_natural_left {S T} f U := SuperSpace.Hom.ext <| TensorProduct.ext' fun x y =>
    ((Z.homMap_tensor f (𝟙 U) x y).trans (by rw [Z.homMap_id]; rfl)).symm
  μIso_hom_natural_right {S T} U f := SuperSpace.Hom.ext <| TensorProduct.ext' fun x y =>
    ((Z.homMap_tensor (𝟙 U) f x y).trans (by rw [Z.homMap_id]; rfl)).symm
  associativity S T U := SuperSpace.Hom.ext <| TensorProduct.ext_threefold fun x y z => by
    obtain ⟨W, hW, h⟩ := Z.map_associator S T U _ (isSum_union S T) _ (isSum_union T U) _
      (isSum_union (S.union T) U) _ (isSum_union S (T.union U))
    exact (LinearMap.congr_fun (congrArg Z.homMap (hW.of_eq_ofDiffeo (S := (S.union T).union U)
      (T := S.union (T.union U)) (f := .sumAssoc S.toSpinSurface T.toSpinSurface U.toSpinSurface)))
      _).symm.trans (h x y z)
  left_unitality S := SuperSpace.Hom.ext <| TensorProduct.ext' fun c x => by
    obtain ⟨W, hW, h⟩ := Z.map_leftUnitor S _ (isSum_union .empty S)
    refine ((LinearMap.congr_fun (congrArg Z.homMap (hW.of_eq_ofDiffeo
      (S := ExtendedSpinSurface.empty.union S) (f := .emptySum S.toSpinSurface))) _).symm.trans
      ((h (Z.unit.symm c) x).trans (congrArg (· • x) (Z.unit.apply_symm_apply c)))).symm
  right_unitality S := SuperSpace.Hom.ext <| TensorProduct.ext' fun x c => by
    obtain ⟨W, hW, h⟩ := Z.map_rightUnitor S _ (isSum_union S .empty)
    refine ((LinearMap.congr_fun (congrArg Z.homMap (hW.of_eq_ofDiffeo
      (S := S.union ExtendedSpinSurface.empty) (f := .sumEmpty S.toSpinSurface))) _).symm.trans
      ((h x (Z.unit.symm c)).trans (congrArg (· • x) (Z.unit.apply_symm_apply c)))).symm

/-- **The functor is symmetric monoidal.** -/
@[instance_reducible]
def braided : Z.functor.Braided :=
  { Z.coreMonoidal.toMonoidal with
    braided := fun S T => SuperSpace.Hom.ext <| SuperSpace.tensor_ext fun a b x y hx hy => by
      obtain ⟨W, hW, h⟩ := Z.map_braiding S T _ (isSum_union S T) _ (isSum_union T S)
      refine ((LinearMap.congr_fun (congrArg Z.homMap (hW.of_eq_ofDiffeo (S := S.union T)
        (T := T.union S) (f := .sumComm S.toSpinSurface T.toSpinSurface))) _).symm.trans
        (h a b x y hx hy)).trans ?_
      exact ((congrArg (Z.tensor T S _ (isSum_union T S)) (SuperSpace.braiding_hom_tmul
        (X := Z.superSpace S) (Y := Z.superSpace T) hx hy)).trans (map_smul _ _ _)).symm }

end BordismB.SpinFunctor
