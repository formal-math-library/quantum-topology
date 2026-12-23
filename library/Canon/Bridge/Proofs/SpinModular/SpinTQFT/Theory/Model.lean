/-
Spin bordisms realised in the category of spin linked bordisms.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.BordismMorphism
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Theory.Realisation
import Canon.Lemmas.SpinTQFT.Rigid.CylinderEnds

/-!
# The realisation of spin bordisms

A spin bordism is a spin linked bordism without link.  This sends gluings to composites, disjoint
unions to tensor products and mapping cylinders to the isomorphisms of spin surfaces, so with
duals for the evaluations it is a realisation of spin bordisms in the category of spin surfaces.

## Main definitions

* `Canon.SpinTQFT.sumObjIso`, `Canon.SpinTQFT.model hev`.
-/

noncomputable section

open CategoryTheory MonoidalCategory BordismB
open BordismB.ExtendedSpinSurface (homMk ofIso)
open scoped Manifold ContDiff

namespace Canon.SpinTQFT

variable {S T : ExtendedSpinSurface}

/-- The disjoint union with its spin structure given by restrictions. -/
def sumObjIso (S S' : ExtendedSpinSurface) (σ) (h : SpinSurface.IsSum S S' σ) :
    S ⊗ S' ≅ ⟨S.toExtendedSurface.sum S'.toExtendedSurface, σ⟩ :=
  eqToIso (congrArg (ExtendedSpinSurface.mk _) (ExtendedSpinSurface.eq_of_isSum S S' h).symm)

/-- An isomorphism is the morphism of a mapping cylinder of its diffeomorphism. -/
theorem exists_toHom_eq_ofIso (g : ExtendedSpinSurface.SpinIso S T)
    (f : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.toExtendedSurface.surface.carrier)
    (hf : S.toExtendedSurface.surface.orientation.Preserves T.toExtendedSurface.surface.orientation
      f) (e : ∀ x, f x = g.toDiffeomorph x) :
    ∃ W : ExtendedSpinBordism S T, W.IsMappingCylinder f hf ∧ W.toHom = ofIso g := by
  obtain rfl : f = g.toDiffeomorph := Diffeomorph.ext e
  obtain ⟨W, hW⟩ := ExtendedSpinBordism.exists_isCylinder T
  obtain ⟨q, h₀, h₁, hq, rfl⟩ := ExtendedSpinBordism.isCylinder_iff.1 hW
  let C : ExtendedSpinBordism T T := ⟨ExtendedBordismB.cylinder T.toExtendedSurface.surface
    T.toExtendedSurface.isLagrangian T.toExtendedSurface.isLagrangian, q, h₀, h₁⟩
  have h : (C.relabelIn g).IsMappingCylinder g.toDiffeomorph g.preserves :=
    ⟨q, (C.relabelIn g).restricts_in, h₁, hq, rfl⟩
  exact ⟨_, h, h.toHom_eq_ofIso⟩

/-- **Spin bordisms realised in the category of spin surfaces**, once the evaluations are duals. -/
def model
    (hev : ∀ S : ExtendedSpinSurface,
      ∃ (σbar : Manifold.RigidSpinStructure S.toExtendedSurface.reverse.surface.orientation)
        (σ : Manifold.RigidSpinStructure
          (S.toExtendedSurface.reverse.sum S.toExtendedSurface).surface.orientation)
        (h : SpinSurface.IsSum ⟨S.toExtendedSurface.reverse, σbar⟩ S σ)
        (q : Manifold.RigidSpinStructure
          (BordismB.cylinder S.toExtendedSurface.surface).orientation),
        ∃ h₀ h₁, IsProductSpin S.spin q ∧
          ∃ P : ExactPairing S ⟨S.toExtendedSurface.reverse, σbar⟩,
            (sumObjIso _ S σ h).hom ≫ ExtendedSpinBordism.toHom (S := ⟨_, σ⟩) (T := ExtendedSpinSurface.empty)
              ⟨ExtendedBordismB.evaluation S.toExtendedSurface, q, h₀, h₁⟩ = P.evaluation') :
    Realisation ExtendedSpinSurface where
  obj S := S
  mor W := W.toHom
  sumIso := sumObjIso
  unitIso := Iso.refl _
  mor_congr W W' ψ hψ hin hout hw hq :=
    W.toHom_congr W' ψ hψ hin hout hw hq
  mor_gluing W₁ W₂ X _ _ h := h.toHom_eq
  exists_cylinder S := by
    obtain ⟨W, hW⟩ := ExtendedSpinBordism.exists_isCylinder S
    exact ⟨W, hW, hW.toHom_eq_id⟩
  mor_sum {S S' T T'} W W' σ₀ h₀ σ₁ h₁ q hin hout hq hq' := by
    obtain rfl := ExtendedSpinSurface.eq_of_isSum S S' h₀
    obtain rfl := ExtendedSpinSurface.eq_of_isSum T T' h₁
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    exact (Quotient.sound (ExtendedSpinBordism.toLinked_sum_isEquivalent W W' ⟨_, q, hin, hout⟩ rfl q
      HEq.rfl hq hq')).symm
  exists_associator S S' S'' σ h σ' h' ρ k ρ' k' := by
    obtain rfl := ExtendedSpinSurface.eq_of_isSum S S' h
    obtain rfl := ExtendedSpinSurface.eq_of_isSum S' S'' h'
    obtain rfl := ExtendedSpinSurface.eq_of_isSum (S.disjointUnion S') S'' k
    obtain rfl := ExtendedSpinSurface.eq_of_isSum S (S'.disjointUnion S'') k'
    obtain ⟨W, hW, e⟩ := exists_toHom_eq_ofIso
      (ExtendedSpinSurface.SpinIso.sumAssoc S S' S'')
      (ClosedOrientedManifold.sumAssoc S.toExtendedSurface.surface
        S'.toExtendedSurface.surface S''.toExtendedSurface.surface)
      (ClosedOrientedManifold.preserves_sumAssoc S.toExtendedSurface.surface
        S'.toExtendedSurface.surface S''.toExtendedSurface.surface) fun _ => rfl
    refine ⟨W, hW, ?_⟩
    show (𝟙 (S ⊗ S') ▷ S'') ≫ 𝟙 ((S ⊗ S') ⊗ S'') ≫ W.toHom =
      (α_ S S' S'').hom ≫ (S ◁ 𝟙 (S' ⊗ S'')) ≫ 𝟙 (S ⊗ S' ⊗ S'')
    rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, Category.comp_id]
    exact (Category.id_comp _).trans e
  exists_leftUnitor S σ h := by
    obtain rfl := ExtendedSpinSurface.eq_of_isSum ExtendedSpinSurface.empty S h
    obtain ⟨W, hW, e⟩ := exists_toHom_eq_ofIso (ExtendedSpinSurface.SpinIso.emptySum S)
      (ClosedOrientedManifold.emptySum S.toExtendedSurface.surface)
      (ClosedOrientedManifold.preserves_emptySum S.toExtendedSurface.surface) (by
        rintro (x | x)
        · exact isEmptyElim (α := ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier) x
        · rfl)
    refine ⟨W, hW, ?_⟩
    show (𝟙 (𝟙_ ExtendedSpinSurface) ▷ S) ≫ 𝟙 (𝟙_ ExtendedSpinSurface ⊗ S) ≫ W.toHom = (λ_ S).hom
    rw [id_whiskerRight, Category.id_comp]
    exact (Category.id_comp _).trans e
  exists_rightUnitor S σ h := by
    obtain rfl := ExtendedSpinSurface.eq_of_isSum S ExtendedSpinSurface.empty h
    obtain ⟨W, hW, e⟩ := exists_toHom_eq_ofIso (ExtendedSpinSurface.SpinIso.sumEmpty S)
      (ClosedOrientedManifold.sumEmpty S.toExtendedSurface.surface)
      (ClosedOrientedManifold.preserves_sumEmpty S.toExtendedSurface.surface) fun _ => rfl
    refine ⟨W, hW, ?_⟩
    show (S ◁ 𝟙 (𝟙_ ExtendedSpinSurface)) ≫ 𝟙 (S ⊗ 𝟙_ ExtendedSpinSurface) ≫ W.toHom = (ρ_ S).hom
    rw [whiskerLeft_id, Category.id_comp]
    exact (Category.id_comp _).trans e
  exists_braiding S S' σ h σ' h' := by
    obtain rfl := ExtendedSpinSurface.eq_of_isSum S S' h
    obtain rfl := ExtendedSpinSurface.eq_of_isSum S' S h'
    obtain ⟨W, hW, e⟩ := exists_toHom_eq_ofIso (ExtendedSpinSurface.SpinIso.sumComm S S')
      (ClosedOrientedManifold.sumComm S.toExtendedSurface.surface
        S'.toExtendedSurface.surface)
      (ClosedOrientedManifold.preserves_sumComm S.toExtendedSurface.surface
        S'.toExtendedSurface.surface) fun _ => rfl
    refine ⟨W, hW, ?_⟩
    exact ((Category.id_comp _).trans e).trans (Category.comp_id _).symm
  exists_evaluation S := by
    obtain ⟨σbar, σ, h, q, h₀, h₁, hq, P, hP⟩ := hev S
    refine ⟨σbar, σ, h, q, h₀, h₁, hq, P, ?_⟩
    exact (congrArg _ (Category.comp_id _)).trans hP

end Canon.SpinTQFT

end
