/-
Functors on spin bordisms are the symmetric monoidal functors.
-/
import Canon.Lemmas.Bordism.SpinTheory.Functor

/-!
# Functors on spin bordisms are the symmetric monoidal functors

A functor on spin bordisms is given by linear maps for the extended spin bordisms themselves.  It
amounts to a symmetric monoidal functor from the category of extended spin surfaces, whose morphisms
are the classes of extended spin bordisms, to complex super vector spaces.

## Main definitions

* `BordismB.SpinFunctor.equivBraided`: functors on spin bordisms are symmetric monoidal functors.
-/

open CategoryTheory MonoidalCategory Manifold Set TensorProduct Functor.LaxMonoidal
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.SpinFunctor

attribute [local instance] ExtendedSpinBordism.category ExtendedSpinBordism.monoidalCategory
  ExtendedSpinBordism.symmetricCategory

variable {F : ExtendedSpinSurface ⥤ SuperSpace} [F.Braided]

variable (F) in
/-- The isomorphism of a symmetric monoidal functor for the disjoint union of two extended spin
surfaces, with any spin structure that is the disjoint union of the two. -/
def tensorOf (S S' : ExtendedSpinSurface) (σ : RigidSpinStructure
    (S.toExtendedSurface.sum S'.toExtendedSurface).surface.orientation)
    (h : SpinSurface.IsSum S S' σ) :
    F.obj S ⊗[ℂ] F.obj S' ≃ₗ[ℂ] F.obj ⟨S.toExtendedSurface.sum S'.toExtendedSurface, σ⟩ :=
  (isSum_union S S').unique h ▸ SuperSpace.toLinearEquiv (Functor.Monoidal.μIso F S S')

variable (F) in
/-- The functor on spin bordisms of a symmetric monoidal functor. -/
def ofFunctor : SpinFunctor where
  space S := F.obj S
  parity S := (F.obj S).parity
  map W := (F.map (ExtendedSpinBordism.Hom.of W)).hom
  tensor := tensorOf F
  unit := (SuperSpace.toLinearEquiv (Functor.Monoidal.εIso F)).symm
  parity_parity S := (F.obj S).parity_parity
  parity_empty x := by
    obtain ⟨c, rfl⟩ := (SuperSpace.toLinearEquiv (Functor.Monoidal.εIso F)).surjective x
    exact ((ε F).map_parity c).symm
  map_parity W x := (F.map (ExtendedSpinBordism.Hom.of W)).map_parity x
  tensor_parity S S' σ h x y := by
    obtain rfl := (isSum_union S S').unique h
    exact (μ F S S').map_parity (x ⊗ₜ[ℂ] y)
  map_congr W W' ψ h h₁ h₂ hw hs := congrArg (fun f => (F.map f).hom) (ExtendedSpinBordism.Hom.ext
    (SpinBordism.Hom.mk_eq_mk ⟨ψ, h, h₁, h₂, hs⟩)
    (Published2.ExtendedSurface.Hom.ext (BordismB.Hom.mk_eq_mk ⟨ψ, h, h₁, h₂⟩) hw))
  map_gluing W₁ W₂ X j₁ j₂ h := (congrArg (fun f => (F.map f).hom) h.of_comp_of).symm.trans
    (congrArg SuperSpace.Hom.hom (F.map_comp (.of W₁) (.of W₂)))
  map_cylinder S := by
    obtain ⟨W, hW⟩ := ExtendedSpinBordism.exists_isCylinder S
    exact ⟨W, hW, (congrArg (fun f => (F.map f).hom) hW.of_eq_id).trans
      (congrArg SuperSpace.Hom.hom (F.map_id S))⟩
  map_sum {S S' T T'} W W' σ₀ h₀ σ₁ h₁ q hin hout h h' x y := by
    obtain rfl := (isSum_union S S').unique h₀
    obtain rfl := (isSum_union T T').unique h₁
    exact (congrArg (fun f => (F.map f).hom (μ F S S' |>.hom (x ⊗ₜ[ℂ] y)))
      (ExtendedSpinBordism.of_sum W W' hin hout h h')).trans
        (congrArg (fun f => f.hom (x ⊗ₜ[ℂ] y)) (μ_natural F (.of W) (.of W'))).symm
  map_associator S S' S'' σ h σ' h' ρ k ρ' k' := by
    obtain rfl := (isSum_union S S').unique h
    obtain rfl := (isSum_union S' S'').unique h'
    obtain rfl := (isSum_union (S.union S') S'').unique k
    obtain rfl := (isSum_union S (S'.union S'')).unique k'
    obtain ⟨W, hW, e⟩ := ExtendedSpinBordism.exists_isMappingCylinder (S := (S.union S').union S'')
      (T := S.union (S'.union S'')) (.sumAssoc S.toSpinSurface S'.toSpinSurface S''.toSpinSurface)
    exact ⟨W, hW, fun x y z => (congrArg (fun g => (F.map g).hom _) e).trans
      (congrArg (fun g => g.hom ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) (associativity F S S' S''))⟩
  map_leftUnitor S σ h := by
    obtain rfl := (isSum_union .empty S).unique h
    obtain ⟨W, hW, e⟩ := ExtendedSpinBordism.exists_isMappingCylinder
      (S := ExtendedSpinSurface.empty.union S) (.emptySum S.toSpinSurface)
    refine ⟨W, hW, fun v x => ?_⟩
    obtain ⟨(c : ℂ), rfl⟩ := (SuperSpace.toLinearEquiv (Functor.Monoidal.εIso F)).surjective v
    refine (congrArg (fun g => (F.map g).hom _) e).trans
      ((congrArg (fun g => g.hom (c ⊗ₜ[ℂ] x)) (left_unitality F S)).symm.trans ?_)
    exact congrArg (fun a : ℂ => a • x)
      ((SuperSpace.toLinearEquiv (Functor.Monoidal.εIso F)).symm_apply_apply c).symm
  map_rightUnitor S σ h := by
    obtain rfl := (isSum_union S .empty).unique h
    obtain ⟨W, hW, e⟩ := ExtendedSpinBordism.exists_isMappingCylinder
      (S := S.union ExtendedSpinSurface.empty) (.sumEmpty S.toSpinSurface)
    refine ⟨W, hW, fun x v => ?_⟩
    obtain ⟨(c : ℂ), rfl⟩ := (SuperSpace.toLinearEquiv (Functor.Monoidal.εIso F)).surjective v
    refine (congrArg (fun g => (F.map g).hom _) e).trans
      ((congrArg (fun g => g.hom (x ⊗ₜ[ℂ] c)) (right_unitality F S)).symm.trans ?_)
    exact congrArg (fun a : ℂ => a • x)
      ((SuperSpace.toLinearEquiv (Functor.Monoidal.εIso F)).symm_apply_apply c).symm
  map_braiding S S' σ h σ' h' := by
    obtain rfl := (isSum_union S S').unique h
    obtain rfl := (isSum_union S' S).unique h'
    obtain ⟨W, hW, e⟩ := ExtendedSpinBordism.exists_isMappingCylinder (S := S.union S')
      (T := S'.union S) (.sumComm S.toSpinSurface S'.toSpinSurface)
    refine ⟨W, hW, fun a b x y hx hy => (congrArg (fun g => (F.map g).hom _) e).trans
      ((congrArg (fun g => g.hom (x ⊗ₜ[ℂ] y)) (Functor.LaxBraided.braided (F := F) S S')).trans ?_)⟩
    exact (congrArg (μ F S' S).hom (SuperSpace.braiding_hom_tmul hx hy)).trans (map_smul _ _ _)

/-- A functor on spin bordisms is that of its symmetric monoidal functor. -/
theorem ofFunctor_functor (Z : SpinFunctor) :
    letI := Z.braided
    ofFunctor Z.functor = Z := by
  let := Z.braided
  have h : tensorOf Z.functor = Z.tensor := by
    funext S S' σ h
    obtain rfl := (isSum_union S S').unique h
    exact LinearEquiv.ext fun _ => rfl
  have key : ∀ t, t = Z.tensor → ∀ h₁ h₂ h₃ h₄ h₅ h₆ h₇, SpinFunctor.mk Z.space Z.parity Z.map t
      Z.unit Z.parity_parity Z.parity_empty Z.map_parity h₁ Z.map_congr Z.map_gluing Z.map_cylinder
      h₂ h₃ h₄ h₅ h₆ h₇ = Z := by
    rintro t rfl _ _ _ _ _ _ _
    rfl
  exact key _ h _ _ _ _ _ _ _

/-- A symmetric monoidal functor is that of its functor on spin bordisms. -/
theorem functor_ofFunctor (F : ExtendedSpinSurface ⥤ SuperSpace) [F.Braided] :
    (ofFunctor F).functor = F :=
  Functor.hext (fun _ => rfl) fun S T f => by
    obtain ⟨W, rfl⟩ := ExtendedSpinBordism.Hom.exists_rep f
    rfl

/-- Symmetric monoidal functors are equal if all their data are. -/
theorem sigma_braided_ext {F G : ExtendedSpinSurface ⥤ SuperSpace} (b : F.Braided) (b' : G.Braided)
    (h : F = G) (hε : b.ε ≍ b'.ε) (hμ : b.μ ≍ b'.μ) (hη : b.η ≍ b'.η) (hδ : b.δ ≍ b'.δ) :
    (⟨F, b⟩ : Σ F : ExtendedSpinSurface ⥤ SuperSpace, F.Braided) = ⟨G, b'⟩ := by
  subst h
  obtain @⟨m, hm⟩ := b
  obtain @⟨m', hm'⟩ := b'
  obtain rfl : m = m' := Functor.Monoidal.ext (eq_of_heq hε) (eq_of_heq hμ) (eq_of_heq hη)
    (eq_of_heq hδ)
  rfl

/-- **Functors on spin bordisms are the symmetric monoidal functors** from the category of extended
spin surfaces and classes of extended spin bordisms to complex super vector spaces.  The functor `Z`
goes to the one with the spaces `Z.space S`, their parities, and the linear map `Z.map W` for the
class of `W`. -/
def equivBraided : SpinFunctor ≃ Σ F : ExtendedSpinSurface ⥤ SuperSpace, F.Braided where
  toFun Z := ⟨Z.functor, Z.braided⟩
  invFun F := letI := F.2; ofFunctor F.1
  left_inv := ofFunctor_functor
  right_inv := fun ⟨F, b⟩ =>
    sigma_braided_ext (ofFunctor F).braided b (functor_ofFunctor F) .rfl .rfl .rfl .rfl

end BordismB.SpinFunctor
