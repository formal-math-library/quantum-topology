/-
Braided functors on weighted bordism classes as theories on extended surfaces.
-/
import Canon.Bridge.Proofs.BHMV.CylinderCopy
import Canon.Bridge.Proofs.BHMV.LinkedSum
import Canon.Bordism.ExtendedTQFT
import Canon.Other.Proofs.TQFT.Weighted.MaslovExtension
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# A braided functor on weighted bordism classes as a theory on extended surfaces

The other part of the library has the symmetric monoidal category of extended surfaces and classes of
weighted bordisms.  A braided strong monoidal functor from it to complex vector spaces is a theory
on the extended surfaces and extended bordisms of this library, with the same closed values.

## Main definitions

* `BordismB.ExtendedBordismB.toOtherHom`: the class of an extended bordism.
* `BordismB.ExtendedBordismB.closedClass`: that of a closed one, an endomorphism of the unit.

## Main results

* `BordismB.exists_extendedTQFT_of_braidedFunctor`: the theory.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct

namespace Canon

/-- The two linked bordisms of an equivalence have the same class. -/
theorem LinkedBordism.IsEquivalent.homMk_eq {S T : ExtendedSurface} {x y : LinkedBordism S T}
    (h : x.IsEquivalent y) : x.toWeightedBordism.homMk = y.toWeightedBordism.homMk := by
  obtain ⟨hw, φ, hφ, hin, hout, -⟩ := h
  exact ExtendedSurface.hom_ext (Bord.homMk_sound ⟨φ, hφ, hin, hout⟩) hw

/-- The class of a linked bordism moved to equal surfaces. -/
theorem LinkedBordism.homMk_cast {S S' T T' : ExtendedSurface} (hS : S = S') (hT : T = T')
    (x : LinkedBordism S T) :
    ((cast (congrArg₂ LinkedBordism hS hT) x).toWeightedBordism.homMk : S' ⟶ T') =
      eqToHom hS.symm ≫ x.toWeightedBordism.homMk ≫ eqToHom hT := by
  subst hS hT
  simp

/-- The class of the cylinder of a diffeomorphism moved to equal surfaces. -/
theorem ExtendedSurface.ofDiffeomorph_eq_of_heq {S S' T T' : ExtendedSurface} (hS : S = S')
    (hT : T = T') (g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hg : IsOrientationPreserving S.surface.orientation T.surface.orientation g)
    (g' : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier)
    (hg' : IsOrientationPreserving S'.surface.orientation T'.surface.orientation g')
    (h : ∀ x y, HEq x y → HEq (g x) (g' y)) :
    ExtendedSurface.ofDiffeomorph g hg =
      eqToHom hS ≫ ExtendedSurface.ofDiffeomorph g' hg' ≫ eqToHom hT.symm := by
  subst hS hT
  obtain rfl : g = g' := Diffeomorph.ext fun x => eq_of_heq (h x x HEq.rfl)
  simp

end Canon

namespace BordismB

namespace ExtendedBordismB

variable {S S' S'' T T' : ExtendedSurface}

/-- The class of an extended bordism in the category of the other part of the library. -/
def toOtherHom (W : ExtendedBordismB S S') : S.toOther ⟶ S'.toOther :=
  W.toOtherWeighted.homMk

/-- The class of a closed extended bordism, an endomorphism of the unit. -/
def closedClass (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) :
    𝟙_ Canon.ExtendedSurface ⟶ 𝟙_ Canon.ExtendedSurface :=
  eqToHom ExtendedSurface.toOther_empty.symm ≫ X.toOtherHom ≫
    eqToHom ExtendedSurface.toOther_empty

/-- The class of a closed extended bordism is that of its bordism, with its weight. -/
theorem closedClass_eq (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) :
    X.closedClass = ⟨Canon.Bord.homMk (X := (Canon.ExtendedSurface.empty).toBord)
      (Y := (Canon.ExtendedSurface.empty).toBord) X.toBordismB.toOther, X.weight⟩ := by
  have key : ∀ (A : Canon.ExtendedSurface) (h : A = Canon.ExtendedSurface.empty)
      (W : Canon.WeightedBordism A A) (W' : Canon.WeightedBordism Canon.ExtendedSurface.empty
        Canon.ExtendedSurface.empty), HEq W W' →
      eqToHom h.symm ≫ (W.homMk : A ⟶ A) ≫ eqToHom h = W'.homMk := by
    rintro A rfl W W' hW
    cases eq_of_heq hW
    simp
  have key' : ∀ (A B : Canon.ExtendedSurface) (h : A = B) (W : Canon.WeightedBordism A A)
      (b : Canon.Bordism B.surface B.surface), HEq W.bordism b →
      HEq W (⟨b, W.weight⟩ : Canon.WeightedBordism B B) := by
    rintro A B rfl W b hb
    cases eq_of_heq hb
    exact HEq.rfl
  exact key _ ExtendedSurface.toOther_empty X.toOtherWeighted ⟨X.toBordismB.toOther, X.weight⟩
    (key' _ _ ExtendedSurface.toOther_empty _ _ HEq.rfl)

/-- Diffeomorphic extended bordisms have one class. -/
theorem toOtherHom_congr {W W' : ExtendedBordismB S S'}
    (ψ : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.toBordismB.carrier)
    (hψ : W.toBordismB.orientation.Preserves W'.toBordismB.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < ε →
      ψ (W.toBordismB.inCollar p) = W'.toBordismB.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S'.surface.carrier, p.1.1 0 < ε →
      ψ (W.toBordismB.outCollar p) = W'.toBordismB.outCollar p)
    (hw : W.weight = W'.weight) : W.toOtherHom = W'.toOtherHom :=
  (toLinked_isEquivalent ψ hψ hin hout hw (K := ∅) (K' := ∅)
    (by simp [Skein.FramedLink.coe_empty])).homMk_eq

/-- Gluing goes to composition of classes. -/
theorem IsGluing.toOtherHom_comp {W₁ : ExtendedBordismB S S'} {W₂ : ExtendedBordismB S' S''}
    {X : ExtendedBordismB S S''} {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier} (h : W₁.IsGluing W₂ X j₁ j₂) :
    W₁.toOtherHom ≫ W₂.toOtherHom = X.toOtherHom :=
  (h.toLinked_comp_isEquivalent (K₁ := ∅) (K₂ := ∅) (K := ∅)
    (by simp [Skein.FramedLink.coe_empty])).homMk_eq

/-- The mapping cylinder goes to the class of the diffeomorphism. -/
theorem toOtherHom_mappingCylinder (g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hg : S.surface.orientation.Preserves S'.surface.orientation g) :
    (mappingCylinder g hg).toOtherHom = Canon.ExtendedSurface.ofDiffeomorph
      (S := S.toOther) (T := S'.toOther) g
      ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hg) :=
  (cylinder_isEquivalent_toLinked_mappingCylinder g hg).homMk_eq.symm

/-- The cylinder goes to the identity. -/
theorem toOtherHom_cylinder (S : ExtendedSurface) :
    (cylinder S.surface S.isLagrangian S.isLagrangian).toOtherHom = 𝟙 S.toOther :=
  (cylinder_isEquivalent_toLinked_cylinder S).homMk_eq.symm.trans
    (Canon.ExtendedSurface.hom_ext (Canon.Bord.ofDiffeomorph_eq_id (X := S.toOther.toBord)
      (hφ := Canon.isOrientationPreserving_id _) fun _ => rfl) rfl)

/-- Disjoint union goes to the tensor product of classes. -/
theorem toOtherHom_sum (W : ExtendedBordismB S T) (W' : ExtendedBordismB S' T') :
    eqToHom (ExtendedSurface.toOther_sum S S').symm ≫ (W.sum W').toOtherHom ≫
        eqToHom (ExtendedSurface.toOther_sum T T') =
      (W.toOtherHom ⊗ₘ W'.toOtherHom :) := by
  refine (Canon.LinkedBordism.homMk_cast (ExtendedSurface.toOther_sum S S')
    (ExtendedSurface.toOther_sum T T') ((W.sum W').toLinked ∅)).symm.trans ?_
  refine (toLinked_sum_isEquivalent W W' (K := ∅) (K' := ∅) (K'' := ∅) ?_).homMk_eq.trans rfl
  simp [Skein.FramedLink.coe_empty]
  rfl

end ExtendedBordismB

open Functor.LaxMonoidal ExtendedBordismB

/-- The tensor isomorphism of the theory of a braided functor. -/
def tensorOfBraided (F : Canon.ExtendedSurface ⥤ ModuleCat.{0} ℂ) [F.Braided]
    (S S' : ExtendedSurface) :
    F.obj S.toOther ⊗[ℂ] F.obj S'.toOther ≃ₗ[ℂ] F.obj (S.sum S').toOther :=
  (Functor.Monoidal.μIso F S.toOther S'.toOther ≪≫
    F.mapIso (eqToIso (ExtendedSurface.toOther_sum S S').symm)).toLinearEquiv

/-- The unit isomorphism of the theory of a braided functor. -/
def unitOfBraided (F : Canon.ExtendedSurface ⥤ ModuleCat.{0} ℂ) [F.Braided] :
    F.obj ExtendedSurface.empty.toOther ≃ₗ[ℂ] ℂ :=
  (F.mapIso (eqToIso ExtendedSurface.toOther_empty) ≪≫
    (Functor.Monoidal.εIso F).symm).toLinearEquiv

variable (F : Canon.ExtendedSurface ⥤ ModuleCat.{0} ℂ) [F.Braided]

/-- The tensor isomorphism on a pure tensor. -/
theorem tensorOfBraided_tmul {S S' : ExtendedSurface} (x : F.obj S.toOther)
    (y : F.obj S'.toOther) : tensorOfBraided F S S' (x ⊗ₜ y) =
      F.map (eqToHom (ExtendedSurface.toOther_sum S S').symm) (μ F S.toOther S'.toOther (x ⊗ₜ y)) :=
  rfl

omit [F.Braided] in
/-- The functor applied twice to an element is the functor of the composite. -/
theorem map_map_apply {A B C : Canon.ExtendedSurface} (f : A ⟶ B) (g : B ⟶ C) (x : F.obj A) :
    F.map g (F.map f x) = F.map (f ≫ g) x := by
  rw [F.map_comp, ModuleCat.comp_apply]

/-- The tensor structure is natural on pure tensors. -/
theorem map_tensorHom_tmul {A B A' B' : Canon.ExtendedSurface} (f : A ⟶ B) (f' : A' ⟶ B')
    (x : F.obj A) (y : F.obj A') :
    F.map (f ⊗ₘ f') (μ F A A' (x ⊗ₜ y)) = μ F B B' (F.map f x ⊗ₜ F.map f' y) :=
  (ConcreteCategory.congr_hom (μ_natural F f f') (x ⊗ₜ y)).symm

/-- The tensor structure commutes with an equality of objects on the left. -/
theorem μ_map_eqToHom_left {A B C : Canon.ExtendedSurface} (h : A = B) (x : F.obj A)
    (y : F.obj C) :
    μ F B C (F.map (eqToHom h) x ⊗ₜ y) =
      F.map (eqToHom (congrArg (fun P => P ⊗ C) h)) (μ F A C (x ⊗ₜ y)) := by
  subst h
  simp

/-- The tensor structure commutes with an equality of objects on the right. -/
theorem μ_map_eqToHom_right {A B C : Canon.ExtendedSurface} (h : B = C) (x : F.obj A)
    (y : F.obj B) :
    μ F A C (x ⊗ₜ F.map (eqToHom h) y) =
      F.map (eqToHom (congrArg (fun P => A ⊗ P) h)) (μ F A B (x ⊗ₜ y)) := by
  subst h
  simp

/-- A vector of the empty surface is the unit structure applied to its scalar. -/
theorem eq_map_ε_unitOfBraided (v : F.obj ExtendedSurface.empty.toOther) :
    v = F.map (eqToHom ExtendedSurface.toOther_empty.symm) (ε F (unitOfBraided F v)) :=
  ((unitOfBraided F).symm_apply_apply v).symm

/-- **A braided functor is a theory.**  A braided strong monoidal functor from the weighted
bordism classes to complex vector spaces, with values of finite dimension, whose value on a closed
class is multiplication by `τ`, gives a theory on extended surfaces with the closed values `τ`. -/
theorem exists_extendedTQFT_of_braidedFunctor [∀ P, Module.Finite ℂ (F.obj P)]
    (τ : (𝟙_ Canon.ExtendedSurface ⟶ 𝟙_ Canon.ExtendedSurface) → ℂ)
    (hτ : ∀ f, F.map f = τ f • 𝟙 _) :
    ∃ (V : ExtendedSurface → ModuleCat.{0} ℂ) (Z : ExtendedTQFTB fun S => V S),
      (∀ S, Module.Finite ℂ (V S)) ∧
      ∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty,
        Z.unit (Z.map X (Z.unit.symm 1)) = τ X.closedClass := by
  let Z : ExtendedTQFTB fun S : ExtendedSurface => F.obj S.toOther :=
    { map := fun W => (F.map W.toOtherHom).hom
      tensor := tensorOfBraided F
      unit := unitOfBraided F
      map_congr := fun W W' ψ hψ hin hout hw => by
        rw [toOtherHom_congr ψ hψ hin hout hw]
      map_gluing := fun W₁ W₂ X j₁ j₂ h => by
        rw [← h.toOtherHom_comp, F.map_comp]
        rfl
      map_cylinder := fun S => by
        rw [toOtherHom_cylinder, F.map_id]
        rfl
      map_sum := fun W W' x y => by
        simp only [tensorOfBraided_tmul]
        rw [map_map_apply, ← map_tensorHom_tmul, ← toOtherHom_sum, map_map_apply]
        simp
      map_associator := fun S S' S'' x y z => by
        have hA : ((S.sum S').sum S'').toOther =
            (S.toOther.disjointUnion S'.toOther).disjointUnion S''.toOther := by
          rw [ExtendedSurface.toOther_sum, ExtendedSurface.toOther_sum]
        have hB : (S.sum (S'.sum S'')).toOther =
            S.toOther.disjointUnion (S'.toOther.disjointUnion S''.toOther) := by
          rw [ExtendedSurface.toOther_sum, ExtendedSurface.toOther_sum]
        have hm : (mappingCylinder (S := (S.sum S').sum S'') (S' := S.sum (S'.sum S''))
            (ClosedOrientedManifold.sumAssoc S.surface S'.surface S''.surface)
            (ClosedOrientedManifold.preserves_sumAssoc S.surface S'.surface
              S''.surface)).toOtherHom =
              eqToHom hA ≫ (α_ S.toOther S'.toOther S''.toOther).hom ≫ eqToHom hB.symm := by
          refine (toOtherHom_mappingCylinder _ _).trans
            (Canon.ExtendedSurface.ofDiffeomorph_eq_of_heq hA hB _ _ _ _ fun a b h => ?_)
          obtain rfl := eq_of_heq h
          rcases a with (a | a) | a <;> exact HEq.rfl
        simp only [tensorOfBraided_tmul, μ_map_eqToHom_left, μ_map_eqToHom_right]
        rw [hm]
        simp only [map_map_apply, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        rw [F.map_comp, ModuleCat.comp_apply]
        congr 1
        exact ConcreteCategory.congr_hom
          (associativity (F := F) S.toOther S'.toOther S''.toOther) ((x ⊗ₜ y) ⊗ₜ z)
      map_leftUnitor := fun S v x => by
        have hA : (ExtendedSurface.empty.sum S).toOther =
            Canon.ExtendedSurface.empty.disjointUnion S.toOther := by
          rw [ExtendedSurface.toOther_sum, ExtendedSurface.toOther_empty]
        have hm : (mappingCylinder (S := ExtendedSurface.empty.sum S) (S' := S)
            (ClosedOrientedManifold.emptySum S.surface)
            (ClosedOrientedManifold.preserves_emptySum S.surface)).toOtherHom =
              eqToHom hA ≫ (λ_ S.toOther).hom := by
          refine (toOtherHom_mappingCylinder _ _).trans
            ((Canon.ExtendedSurface.ofDiffeomorph_eq_of_heq hA rfl _ _ _ _ fun a b h => ?_).trans
              (by simp; rfl))
          obtain rfl := eq_of_heq h
          rcases a with a | a
          · exact isEmptyElim a
          · exact HEq.rfl
        conv_lhs => rw [eq_map_ε_unitOfBraided F v]
        simp only [tensorOfBraided_tmul, μ_map_eqToHom_left]
        rw [hm]
        simp only [map_map_apply, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        exact (ConcreteCategory.congr_hom (left_unitality F S.toOther)
          (unitOfBraided F v ⊗ₜ x)).symm.trans rfl
      map_rightUnitor := fun S x v => by
        have hA : (S.sum ExtendedSurface.empty).toOther =
            S.toOther.disjointUnion Canon.ExtendedSurface.empty := by
          rw [ExtendedSurface.toOther_sum, ExtendedSurface.toOther_empty]
        have hm : (mappingCylinder (S := S.sum ExtendedSurface.empty) (S' := S)
            (ClosedOrientedManifold.sumEmpty S.surface)
            (ClosedOrientedManifold.preserves_sumEmpty S.surface)).toOtherHom =
              eqToHom hA ≫ (ρ_ S.toOther).hom := by
          refine (toOtherHom_mappingCylinder _ _).trans
            ((Canon.ExtendedSurface.ofDiffeomorph_eq_of_heq hA rfl _ _ _ _ fun a b h => ?_).trans
              (by simp; rfl))
          obtain rfl := eq_of_heq h
          rcases a with a | a
          · exact HEq.rfl
          · exact isEmptyElim a
        conv_lhs => rw [eq_map_ε_unitOfBraided F v]
        simp only [tensorOfBraided_tmul, μ_map_eqToHom_right]
        rw [hm]
        simp only [map_map_apply, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        exact (ConcreteCategory.congr_hom (right_unitality F S.toOther)
          (x ⊗ₜ unitOfBraided F v)).symm.trans rfl
      map_braiding := fun S S' x y => by
        have hm : (mappingCylinder (S := S.sum S') (S' := S'.sum S)
            (ClosedOrientedManifold.sumComm S.surface S'.surface)
            (ClosedOrientedManifold.preserves_sumComm S.surface S'.surface)).toOtherHom =
              eqToHom (ExtendedSurface.toOther_sum S S') ≫ (β_ S.toOther S'.toOther).hom ≫
                eqToHom (ExtendedSurface.toOther_sum S' S).symm := by
          refine (toOtherHom_mappingCylinder _ _).trans
            (Canon.ExtendedSurface.ofDiffeomorph_eq_of_heq (ExtendedSurface.toOther_sum S S')
              (ExtendedSurface.toOther_sum S' S) _ _ _ _ fun a b h => ?_)
          obtain rfl := eq_of_heq h
          rcases a with a | a <;> exact HEq.rfl
        simp only [tensorOfBraided_tmul]
        rw [hm]
        simp only [map_map_apply, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [F.map_comp, ModuleCat.comp_apply]
        congr 1
        exact ConcreteCategory.congr_hom (Functor.LaxBraided.braided (F := F) S.toOther S'.toOther)
          (x ⊗ₜ y) }
  refine ⟨fun S => F.obj S.toOther, Z, fun S => inferInstance, fun X => ?_⟩
  show unitOfBraided F (F.map X.toOtherHom ((unitOfBraided F).symm 1)) = _
  show (Functor.Monoidal.εIso F).inv (F.map (eqToHom ExtendedSurface.toOther_empty)
    (F.map X.toOtherHom (F.map (eqToHom ExtendedSurface.toOther_empty.symm) (ε F (1 : ℂ))))) = _
  rw [map_map_apply, map_map_apply]
  show (Functor.Monoidal.εIso F).inv (F.map X.closedClass (ε F (1 : ℂ))) = _
  rw [hτ]
  have h : (Functor.Monoidal.εIso F).inv (ε F (1 : ℂ)) = 1 :=
    (Functor.Monoidal.εIso F).toLinearEquiv.symm_apply_apply 1
  simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
    map_smul, h, smul_eq_mul, mul_one]

end BordismB

end
