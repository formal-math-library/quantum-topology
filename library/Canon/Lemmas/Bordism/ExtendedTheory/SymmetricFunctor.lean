/-
Theories on extended surfaces are symmetric monoidal functors.
-/
import Canon.Bordism.ExtendedTQFT
import Canon.Published2.ExtendedSurface.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Theories on extended surfaces as functors

A topological quantum field theory on extended surfaces is given by linear maps for the extended
bordisms themselves.  These maps are those of a symmetric monoidal functor on the category of
extended surfaces, whose morphisms are the classes of extended bordisms, and every such functor
gives a theory.

## Main results

* `BordismB.exists_extendedTQFTB_iff_exists_braided`.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory Published2.ExtendedSurface Functor.LaxMonoidal

noncomputable section

namespace BordismB

attribute [local instance] Published2.ExtendedSurface.category
  Published2.ExtendedSurface.monoidalCategory Published2.ExtendedSurface.symmetricCategory

variable {S T U : ExtendedSurface}

/-- A gluing of two extended bordisms represents the composite of their classes. -/
theorem ExtendedBordismB.IsGluing.of_comp_of {W₁ : ExtendedBordismB S T}
    {W₂ : ExtendedBordismB T U} {X : ExtendedBordismB S U}
    {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier} (h : W₁.IsGluing W₂ X j₁ j₂) :
    (Hom.of W₁).comp (Hom.of W₂) = Hom.of X := by
  obtain ⟨h, β, hβ, hX⟩ := h
  refine Hom.ext (BordismB.Hom.comp_eq_of_isComp ⟨_, _, _, j₁, j₂, rfl, rfl, rfl, h⟩) ?_
  show W₁.weight + W₂.weight - T.intersectionForm.maslovIndexB _ _ _ = X.weight
  rw [hX, T.isIntersectionForm_intersectionForm.eq (k := 1) hβ]

variable {V : ExtendedSurface → Type} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]

namespace ExtendedTQFTB

variable (Z : ExtendedTQFTB V)

/-- The linear map of a morphism of the category of extended surfaces. -/
def homMap (f : Published2.ExtendedSurface.Hom S T) : V S →ₗ[ℂ] V T :=
  Quotient.lift (fun W : BordismB S.surface T.surface => Z.map ⟨W, f.weight⟩)
    (fun W W' (h : W.Equiv W') => by
      obtain ⟨ψ, h, h₁, h₂⟩ := h
      exact Z.map_congr _ _ ψ h h₁ h₂ rfl) f.bordism

/-- The linear map of a composite. -/
theorem homMap_comp (f : Published2.ExtendedSurface.Hom S T)
    (g : Published2.ExtendedSurface.Hom T U) : Z.homMap (f.comp g) = Z.homMap g ∘ₗ Z.homMap f := by
  obtain ⟨f, m⟩ := f
  obtain ⟨g, n⟩ := g
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  have h : ExtendedBordismB.IsGluing (M := S) (N := T) (P := U) ⟨W₁, m⟩ ⟨W₂, n⟩
      ⟨glue W₁ W₂, m + n - T.intersectionForm.maslovIndexB (W₁.pushLagrangian S.lagrangian)
        T.lagrangian (W₂.pullLagrangian U.lagrangian)⟩ (glueInl W₁ W₂) (glueInr W₁ W₂) :=
    ⟨isGluing_glue W₁ W₂, _, T.isIntersectionForm_intersectionForm, rfl⟩
  exact (congrArg Z.homMap h.of_comp_of).trans (Z.map_gluing _ _ _ _ _ h)

/-- The linear map of a disjoint union. -/
theorem homMap_tensor {S' T' : ExtendedSurface} (f : Published2.ExtendedSurface.Hom S T)
    (g : Published2.ExtendedSurface.Hom S' T') (x : V S) (y : V S') :
    Z.homMap (f.tensor g) (Z.tensor S S' (x ⊗ₜ[ℂ] y)) =
      Z.tensor T T' (Z.homMap f x ⊗ₜ[ℂ] Z.homMap g y) := by
  obtain ⟨f, m⟩ := f
  obtain ⟨g, n⟩ := g
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  exact Z.map_sum (⟨W₁, m⟩ : ExtendedBordismB S T) (⟨W₂, n⟩ : ExtendedBordismB S' T') x y

/-- The linear map of the identity. -/
theorem homMap_id (S : ExtendedSurface) : Z.homMap (𝟙 S) = LinearMap.id :=
  Z.map_cylinder S

/-- The functor of a theory. -/
def functor : ExtendedSurface ⥤ ModuleCat.{0} ℂ where
  obj S := ModuleCat.of ℂ (V S)
  map f := ModuleCat.ofHom (Z.homMap f)
  map_id S := congrArg ModuleCat.ofHom (Z.map_cylinder S)
  map_comp f g := congrArg ModuleCat.ofHom (Z.homMap_comp f g)

/-- The monoidal structure of the functor of a theory. -/
def coreMonoidal : Z.functor.CoreMonoidal where
  εIso := Z.unit.symm.toModuleIso
  μIso S T := (Z.tensor S T).toModuleIso
  μIso_hom_natural_left f U := ModuleCat.MonoidalCategory.tensor_ext fun x y =>
    ((Z.homMap_tensor f (𝟙 U) x y).trans (by rw [Z.homMap_id]; rfl)).symm
  μIso_hom_natural_right U f := ModuleCat.MonoidalCategory.tensor_ext fun x y =>
    ((Z.homMap_tensor (𝟙 U) f x y).trans (by rw [Z.homMap_id]; rfl)).symm
  associativity S T U := ModuleCat.MonoidalCategory.tensor_ext₃' fun x y z =>
    Z.map_associator S T U x y z
  left_unitality S := ModuleCat.MonoidalCategory.tensor_ext fun c x =>
    ((Z.map_leftUnitor S (Z.unit.symm c) x).trans
      (congrArg (· • x) (Z.unit.apply_symm_apply c))).symm
  right_unitality S := ModuleCat.MonoidalCategory.tensor_ext fun x c =>
    ((Z.map_rightUnitor S x (Z.unit.symm c)).trans
      (congrArg (· • x) (Z.unit.apply_symm_apply c))).symm

end ExtendedTQFTB

/-- **Theories on extended surfaces are the symmetric monoidal functors** from the category of
extended surfaces to complex vector spaces.  Linear maps for the extended bordisms, with
isomorphisms for the disjoint unions and the empty surface, form a theory on the spaces `V S`
exactly if they are those of a symmetric monoidal functor `F`, for some identifications `e S` of the
values of `F` with the spaces `V S`. -/
theorem exists_extendedTQFTB_iff_exists_braided
    {map : ∀ S T : ExtendedSurface, ExtendedBordismB S T → (V S →ₗ[ℂ] V T)}
    {tensor : ∀ S T : ExtendedSurface, V S ⊗[ℂ] V T ≃ₗ[ℂ] V (S.sum T)}
    {unit : V ExtendedSurface.empty ≃ₗ[ℂ] ℂ} :
    (∃ Z : ExtendedTQFTB V, (∀ S T (W : ExtendedBordismB S T), Z.map W = map S T W) ∧
        Z.tensor = tensor ∧ Z.unit = unit) ↔
      ∃ (F : ExtendedSurface ⥤ ModuleCat.{0} ℂ) (_ : F.Braided) (e : ∀ S, F.obj S ≃ₗ[ℂ] V S),
        (∀ S T (W : ExtendedBordismB S T) (x : F.obj S),
          e T (F.map (Hom.of W) x) = map S T W (e S x)) ∧
        (∀ S T (x : F.obj S) (y : F.obj T),
          e (S.sum T) (μ F S T (x ⊗ₜ[ℂ] y)) = tensor S T (e S x ⊗ₜ e T y)) ∧
        ∀ c : ℂ, unit (e ExtendedSurface.empty (ε F c)) = c := by
  constructor
  · rintro ⟨Z, hZ, rfl, rfl⟩
    let m : Z.functor.Monoidal := Z.coreMonoidal.toMonoidal
    refine ⟨Z.functor, { m with braided := fun S T => ?_ }, fun S => LinearEquiv.refl ℂ (V S),
      fun S T W x => ?_, fun S T x y => rfl, fun c => Z.unit.apply_symm_apply c⟩
    · exact ModuleCat.MonoidalCategory.tensor_ext fun x y => Z.map_braiding S T x y
    · exact LinearMap.congr_fun (hZ S T W) x
  · rintro ⟨F, _, e, he, hμ, hε⟩
    have hu : ∀ v, e ExtendedSurface.empty (ε F (unit v)) = v := fun v => unit.injective (hε _)
    refine ⟨{
      map := fun {S T} => map S T
      tensor := tensor
      unit := unit
      map_congr := fun {S T} W W' ψ h h₁ h₂ hw => ?_
      map_gluing := fun {S T U} W₁ W₂ X j₁ j₂ h => ?_
      map_cylinder := fun S => ?_
      map_sum := fun {S S' T T'} W W' x y => ?_
      map_associator := fun S T U x y z => ?_
      map_leftUnitor := fun S v x => ?_
      map_rightUnitor := fun S x v => ?_
      map_braiding := fun S T x y => ?_ }, fun _ _ _ => rfl, rfl, rfl⟩
    · refine LinearMap.ext fun x => ?_
      obtain ⟨x, rfl⟩ := (e S).surjective x
      rw [← he, ← he, show Hom.of W = Hom.of W' from
        Hom.ext (BordismB.Hom.mk_eq_mk ⟨ψ, h, h₁, h₂⟩) hw]
    · refine LinearMap.ext fun x => ?_
      obtain ⟨x, rfl⟩ := (e S).surjective x
      rw [LinearMap.comp_apply, ← he, ← he, ← he, ← h.of_comp_of]
      exact congrArg (e U) (congrArg (· x) (F.map_comp (Hom.of W₁) (Hom.of W₂)))
    · refine LinearMap.ext fun x => ?_
      obtain ⟨x, rfl⟩ := (e S).surjective x
      rw [← he]
      exact congrArg (e S) (congrArg (· x) (F.map_id S))
    · obtain ⟨x, rfl⟩ := (e S).surjective x
      obtain ⟨y, rfl⟩ := (e S').surjective y
      rw [← hμ, ← he, ← he, ← he, ← hμ]
      exact congrArg (e _) (congrArg (· (x ⊗ₜ[ℂ] y)) (μ_natural F (Hom.of W) (Hom.of W'))).symm
    · obtain ⟨x, rfl⟩ := (e S).surjective x
      obtain ⟨y, rfl⟩ := (e T).surjective y
      obtain ⟨z, rfl⟩ := (e U).surjective z
      rw [← hμ, ← hμ, ← hμ, ← hμ, ← he]
      exact congrArg (e _) (congrArg (· ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) (associativity F S T U))
    · obtain ⟨x, rfl⟩ := (e S).surjective x
      conv_lhs => rw [← hu v, ← hμ, ← he]
      exact (congrArg (e S) (congrArg (· (unit v ⊗ₜ[ℂ] x)) (left_unitality F S))).symm.trans
        (map_smul (e S) _ _)
    · obtain ⟨x, rfl⟩ := (e S).surjective x
      conv_lhs => rw [← hu v, ← hμ, ← he]
      exact (congrArg (e S) (congrArg (· (x ⊗ₜ[ℂ] unit v)) (right_unitality F S))).symm.trans
        (map_smul (e S) _ _)
    · obtain ⟨x, rfl⟩ := (e S).surjective x
      obtain ⟨y, rfl⟩ := (e T).surjective y
      rw [← hμ, ← hμ, ← he]
      exact congrArg (e _) (congrArg (· (x ⊗ₜ[ℂ] y)) (Functor.LaxBraided.braided (F := F) S T))

end BordismB
