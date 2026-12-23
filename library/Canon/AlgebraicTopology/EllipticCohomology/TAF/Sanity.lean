import Canon.AlgebraicTopology.EllipticCohomology.TAF
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.RingHom.Etale

noncomputable section

universe u u'

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry

set_option quotPrecheck false in
/-- The constant diagram `Ho(C) → Ho(Fun(J, C))`, as in the module. -/
local notation "cst[" M ", " J "]" =>
  Localization.lift (Functor.const J ⋙ ((EInfinityModel.W M).functorCategory J).Q)
    (fun _ _ f hf => Localization.inverts ((EInfinityModel.W M).functorCategory J).Q
      ((EInfinityModel.W M).functorCategory J) ((Functor.const J).map f) fun _ => hf)
    (EInfinityModel.W M).Q

namespace CategoryTheory.Pseudofunctor

/-- The constant stack over `Y` with fibre `C`. -/
abbrev constStack (Y : Scheme.{u}) (C : Cat.{u, u}) : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u} :=
  ((Functor.const (Over Y)ᵒᵖ).obj C).toPseudofunctor'

/-- The empty stack over `Y`: every fibre is empty. -/
abbrev emptyStack (Y : Scheme.{u}) : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u} :=
  constStack Y (Cat.of (Discrete PEmpty.{u + 1}))

/-- The stack `Y` itself: every fibre is a point. -/
abbrev pointStack (Y : Scheme.{u}) : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u} :=
  constStack Y (Cat.of (Discrete PUnit.{u + 1}))

/-- Degenerate case: the affine étale site of the empty stack is empty. This would fail if the
site were indexed by affine schemes étale over the base `Y` without a point of the stack.
Catalogue: ht-def-topological-automorphic-forms. -/
theorem isEmpty_affineEtaleSite_emptyStack (Y : Scheme.{u}) :
    IsEmpty (emptyStack Y).AffineEtaleSite :=
  ⟨fun X => PEmpty.elim (X.obj.fiber : Discrete PEmpty.{u + 1}).as⟩

/-- For the stack `Y` itself, if the point `x` over `X → Y` classifies a representable
étale morphism, then `X → Y` is étale. The fibre product `X ×_Y Y` is `X`, and the representing
scheme is that fibre product up to isomorphism. -/
theorem etale_hom_of_pointStack {Y : Scheme.{u}} (X : Over Y)
    (x : (pointStack Y).obj ⟨op X⟩) (hR : (pointStack Y).IsRepresentableWith @Etale x) :
    Etale X.hom := by
  obtain ⟨W, rep, hW⟩ := hR (Over.mk (𝟙 Y)) (Discrete.mk PUnit.unit)
  have hsub : ∀ Z, Subsingleton (Z ⟶ W) := fun Z =>
    @Equiv.subsingleton _ _ rep.homEquiv (Discrete.instSubsingletonDiscreteHom _ _)
  have s : Over.mk (𝟙 _) ⟶ W := rep.homEquiv.symm (Discrete.eqToHom (Subsingleton.elim _ _))
  have hs : s.left ≫ W.hom = 𝟙 _ := Over.w s
  have hg : W.hom ≫ s.left = 𝟙 _ := by
    have h := congrArg Over.Hom.left ((hsub W).elim (Over.mkIdTerminal.from W ≫ s) (𝟙 W))
    rw [Over.comp_left, Over.id_left, Over.mkIdTerminal_from_left] at h
    exact h
  have : IsIso W.hom := ⟨⟨s.left, hg, hs⟩⟩
  have : IsIso (prod.fst : X ⨯ Over.mk (𝟙 Y) ⟶ X) :=
    (BinaryFan.isLimit_iff_isIso_fst Over.mkIdTerminal
      (BinaryFan.mk (prod.fst : X ⨯ Over.mk (𝟙 Y) ⟶ X) prod.snd)).mp ⟨prodIsProd _ _⟩
  have : IsIso W.hom.left := (Over.forget _).map_isIso W.hom
  have : IsIso (prod.fst : X ⨯ Over.mk (𝟙 Y) ⟶ X).left := (Over.forget _).map_isIso _
  have h1 : (prod.snd : X ⨯ Over.mk (𝟙 Y) ⟶ _).left ≫ 𝟙 (Over.mk (𝟙 Y)).left =
      (X ⨯ Over.mk (𝟙 Y)).hom := Over.w _
  have h2 : (prod.fst : X ⨯ Over.mk (𝟙 Y) ⟶ X).left ≫ X.hom = (X ⨯ Over.mk (𝟙 Y)).hom :=
    Over.w _
  have hsnd : (prod.snd : X ⨯ Over.mk (𝟙 Y) ⟶ _).left =
      (prod.fst : X ⨯ Over.mk (𝟙 Y) ⟶ X).left ≫ X.hom :=
    (Category.comp_id _).symm.trans (h1.trans h2.symm)
  have key : (W.hom.left ≫ (prod.fst : X ⨯ Over.mk (𝟙 Y) ⟶ X).left) ≫ X.hom =
      W.hom.left ≫ (prod.snd : X ⨯ Over.mk (𝟙 Y) ⟶ _).left :=
    (Category.assoc _ _ _).trans (congrArg (W.hom.left ≫ ·) hsnd.symm)
  have hc : Etale ((W.hom.left ≫ (prod.fst : X ⨯ Over.mk (𝟙 Y) ⟶ X).left) ≫ X.hom) := by
    rw [key]; exact hW
  have hc' : Etale (inv (W.hom.left ≫ (prod.fst : X ⨯ Over.mk (𝟙 Y) ⟶ X).left) ≫
      (W.hom.left ≫ (prod.fst : X ⨯ Over.mk (𝟙 Y) ⟶ X).left) ≫ X.hom) := inferInstance
  rwa [IsIso.inv_hom_id_assoc] at hc'

/-- Non-instance: the closed point `Spec 𝔽₂ → Spec ℤ` is not an object of the affine étale site of
the stack `Spec ℤ`. It is representable (every fibre product is a scheme) but not flat, so it is
not étale. This fails if the étale condition is dropped or replaced by any condition that
closed immersions satisfy.
Catalogue: ht-def-topological-automorphic-forms. -/
theorem not_exists_affineEtaleSite_zmod_two :
    ¬ ∃ X : (pointStack (Spec (CommRingCat.of ℤ))).AffineEtaleSite,
      X.obj.base = Over.mk (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))) := by
  rintro ⟨X, hB⟩
  revert hB
  rcases X with ⟨⟨B, x⟩, -, hR⟩
  intro hB
  change B = _ at hB
  subst hB
  have hE : Etale (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))) :=
    etale_hom_of_pointStack _ x hR
  have hF : Flat (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))) := inferInstance
  have hφ := (HasRingHomProperty.Spec_iff (P := @Flat)).mp hF
  have hreg := @Module.Flat.isSMulRegular_of_isRegular ℤ (ZMod 2) _ _
    (Int.castRingHom (ZMod 2)).toAlgebra.toModule 2
    (isRegular_iff_ne_zero.mpr two_ne_zero) hφ
  have h10 : (1 : ZMod 2) = 0 := hreg (by
    change (Int.castRingHom (ZMod 2)) 2 * 1 = (Int.castRingHom (ZMod 2)) 2 * 0
    decide)
  exact absurd h10 (by decide)

/-- Instance: for the stack `Y` itself, every affine `X → Y` that is étale is an object of the
affine étale site (the converse of `etale_hom_of_pointStack`). The fibre product with any
`T → Y` is the pullback `X ×_Y T`, étale over `T` by base change. This fails if the site
admits no object at all, for example if the site condition is conjoined with `False`. It
also fails if the étale condition is replaced by the open-immersion condition of a Zariski site: the fold map below is étale but not an open immersion.
Catalogue: ht-def-topological-automorphic-forms. -/
theorem mem_affineEtaleSite_pointStack {Y : Scheme.{u}} (X : Over Y) [IsAffine X.left]
    [Etale X.hom] : ∃ Z : (pointStack Y).AffineEtaleSite, Z.obj.base = X := by
  refine ⟨⟨⟨X, Discrete.mk PUnit.unit⟩, ‹_›, fun T t => ?_⟩, rfl⟩
  refine ⟨Over.mk (𝟙 _),
    { homEquiv :=
        { toFun := fun _ => Discrete.eqToHom (Subsingleton.elim _ _)
          invFun := fun _ => Over.mkIdTerminal.from _
          left_inv := fun _ => Over.mkIdTerminal.hom_ext _ _
          right_inv := fun _ => (Discrete.instSubsingletonDiscreteHom _ _).elim _ _ }
      homEquiv_comp := fun _ _ => (Discrete.instSubsingletonDiscreteHom _ _).elim _ _ }, ?_⟩
  have h : (prod.snd : X ⨯ T ⟶ T).left =
      (Over.prodLeftIsoPullback X T).hom ≫ pullback.snd _ _ :=
    (Over.prodLeftIsoPullback_hom_snd X T).symm
  change Etale (𝟙 _ ≫ (prod.snd : X ⨯ T ⟶ T).left)
  rw [Category.id_comp, h]
  infer_instance

/-- Instance, étale but not Zariski: for the stack `Spec ℤ` itself, the fold map
`Spec (ℤ × ℤ) → Spec ℤ` (here `ℤ × ℤ = Fin 2 → ℤ`) is an object of the affine étale site. It is
étale, but not an open immersion (each prime has two preimages). The statement is false if the
site admits no object, and if the étale condition is replaced by the open-immersion
condition of a Zariski site.
Catalogue: ht-def-topological-automorphic-forms. -/
theorem exists_affineEtaleSite_pointStack_fold :
    ∃ Z : (pointStack (Spec (CommRingCat.of ℤ))).AffineEtaleSite,
      Z.obj.base = Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Fin 2 → ℤ)))) := by
  have : Etale (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Fin 2 → ℤ))))).hom :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have : IsAffine (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Fin 2 → ℤ))))).left :=
    inferInstanceAs (IsAffine (Spec _))
  exact mem_affineEtaleSite_pointStack _

variable {Y : Scheme.{u}} {F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}} {M : EInfinityModel.{u}}
  {O : F.AffineEtaleSiteᵒᵖ ⥤ M.Obj}

end CategoryTheory.Pseudofunctor
