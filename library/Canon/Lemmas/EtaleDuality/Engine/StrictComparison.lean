import Canon.Lemmas.EtaleDuality.Engine.GermStalk
import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.Functors

/-!
# Comparison of étale sheaves at strict localisations

Let `P` be a presheaf on the schemes over the spectrum of a ring `A` that commutes with filtered
colimits of `A`-algebras, and let `A'` be an `A`-algebra. The étale sheaf on the spectrum of `A'`
given by `P` is the inverse image of the one on the spectrum of `A` if `P` has the same values at
the strict localisations of `A` and `A'`: see `EtaleDuality.isIso_restrictHom`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open StatementNotions StatementNotions.EtaleCohomology

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace EtaleDuality

variable (A : Type u) [CommRing A]

section BaseChange

open scoped TensorProduct

variable (A' : Type u) [CommRing A'] [Algebra A A']

theorem specMap_restrictScalars (E : CommAlgCat.{u} A') :
    Spec.map (CommRingCat.ofHom (algebraMap A ((restrictScalars A A').obj E))) =
      Spec.map (CommRingCat.ofHom (algebraMap A' E)) ≫ specMap A A' := by
  have h : CommRingCat.ofHom (algebraMap A ((restrictScalars A A').obj E)) =
    CommRingCat.ofHom (algebraMap A A') ≫ CommRingCat.ofHom (algebraMap A' E) := rfl
  rw [h, Spec.map_comp]

/-- The spectrum of an algebra after restriction of scalars. -/
def specOverApp (E : CommAlgCat.{u} A') : (Over.map (specMap A A')).obj
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A' E)))) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A ((restrictScalars A A').obj E)))) :=
  Over.isoMk (Iso.refl (Spec (.of E)))
    ((Category.id_comp _).trans (specMap_restrictScalars A A' E))

/-- Restriction of scalars is composition with the morphism of spectra. -/
def specOverIso : restrictScalars A A' ⋙ specOver A ≅
    specOver A' ⋙ (Over.map (specMap A A')).op :=
  NatIso.ofComponents (fun E ↦ (specOverApp A A' E).op) fun f ↦
    Quiver.Hom.unop_inj (Over.OverMorphism.ext
      ((Category.id_comp (Spec.map (CommRingCat.ofHom f.hom.toRingHom))).trans
        (Category.comp_id (Spec.map (CommRingCat.ofHom f.hom.toRingHom))).symm))

variable {A A'} {Ω : Type u} [Field Ω] [Algebra A Ω] [Algebra A' Ω] [IsScalarTower A A' Ω]

/-- The base change of an étale neighbourhood. -/
def neighbourhoodBaseChange (A') [CommRing A'] [Algebra A A'] [Algebra A' Ω] [IsScalarTower A A' Ω]
    (N : Neighbourhood (CommAlgCat.of A Ω)) : Neighbourhood (CommAlgCat.of A' Ω) :=
  .of (E := A' ⊗[A] N.left.obj) (Algebra.TensorProduct.lift (Algebra.ofId A' Ω) N.hom.hom
    fun _ _ ↦ .all _ _)

theorem neighbourhoodBaseChange_hom_one_tmul (N : Neighbourhood (CommAlgCat.of A Ω))
    (x : N.left.obj) : (neighbourhoodBaseChange A' N).hom.hom (1 ⊗ₜ x) = N.hom.hom x :=
  (Algebra.TensorProduct.lift_tmul (Algebra.ofId A' Ω) N.hom.hom (fun _ _ ↦ .all _ _) 1 x).trans
    ((congrArg (· * _) (map_one _)).trans (one_mul _))

/-- An étale neighbourhood maps to its base change. -/
def toBaseChange (N : Neighbourhood (CommAlgCat.of A Ω)) :
    N.left.obj ⟶ (restrictScalars A A').obj (neighbourhoodBaseChange A' N).left.obj :=
  CommAlgCat.ofHom (X := N.left.obj)
    (Y := (restrictScalars A A').obj (neighbourhoodBaseChange A' N).left.obj)
    { (Algebra.TensorProduct.includeRight : N.left.obj →ₐ[A] A' ⊗[A] N.left.obj).toRingHom with
      commutes' := fun a ↦ (Algebra.TensorProduct.includeRight :
        N.left.obj →ₐ[A] A' ⊗[A] N.left.obj).commutes a }

/-- A morphism of étale neighbourhoods gives one of their base changes. -/
def mapBaseChange {N N' : Neighbourhood (CommAlgCat.of A Ω)} (f : N ⟶ N') :
    neighbourhoodBaseChange A' N ⟶ neighbourhoodBaseChange A' N' :=
  Neighbourhood.homOf (Algebra.TensorProduct.map (AlgHom.id A' A') f.left.hom.hom) <|
    Algebra.TensorProduct.ext (by ext) <| by
      ext x
      exact (neighbourhoodBaseChange_hom_one_tmul (A' := A') N' (f.left.hom.hom x)).trans
        ((DFunLike.congr_fun (Neighbourhood.hom_comp f) x).trans
          (neighbourhoodBaseChange_hom_one_tmul (A' := A') N x).symm)

theorem toBaseChange_naturality {N N' : Neighbourhood (CommAlgCat.of A Ω)}
    (f : N ⟶ N') : f.left.hom ≫ toBaseChange (A' := A') N' =
      toBaseChange N ≫ (restrictScalars A A').map (mapBaseChange f).left.hom := by
  ext x
  rfl

variable (A A' Ω) in
/-- The map of the rings of germs. -/
def germsMap : germs (CommAlgCat.of A Ω) ⟶
    (restrictScalars A A').obj (germs (CommAlgCat.of A' Ω)) :=
  colimit.desc _
    { pt := _
      ι :=
        { app N := toBaseChange N ≫ (restrictScalars A A').map
            (colimit.ι (Neighbourhood.diagram _) (neighbourhoodBaseChange A' N))
          naturality N N' f := by
            have h := (restrictScalars A A').congr_map
              (colimit.w (Neighbourhood.diagram (CommAlgCat.of A' Ω)) (mapBaseChange f))
            rw [Functor.map_comp] at h
            refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
              (toBaseChange_naturality f)).trans ((Category.assoc _ _ _).trans ?_))
            exact (congrArg (toBaseChange N ≫ ·) h).trans (Category.comp_id _).symm } }

theorem ι_germsMap (N : Neighbourhood (CommAlgCat.of A Ω)) :
    colimit.ι (Neighbourhood.diagram _) N ≫ germsMap A A' Ω = toBaseChange N ≫
      (restrictScalars A A').map (colimit.ι (Neighbourhood.diagram _)
        (neighbourhoodBaseChange A' N)) :=
  colimit.ι_desc _ _

theorem germsMap_ι (N : Neighbourhood (CommAlgCat.of A Ω)) (y : N.left.obj) :
    (germsMap A A' Ω).hom (germs.ι N y) = germs.ι (neighbourhoodBaseChange A' N) (1 ⊗ₜ y) :=
  congr(($(ι_germsMap (A' := A') N)).hom y)

variable (A A' Ω) in
/-- The field `Ω` over `A` and over `A'`. -/
def toRestrictField : CommAlgCat.of A Ω ⟶ (restrictScalars A A').obj (.of A' Ω) :=
  CommAlgCat.ofHom (X := Ω) (Y := (restrictScalars A A').obj (.of A' Ω))
    { RingHom.id Ω with commutes' := fun a ↦ IsScalarTower.algebraMap_apply A A' Ω a }

theorem toBaseChange_comp_hom (N : Neighbourhood (CommAlgCat.of A Ω)) :
    toBaseChange N ≫ (restrictScalars A A').map (neighbourhoodBaseChange A' N).hom =
      N.hom ≫ toRestrictField A A' Ω := by
  ext x
  exact neighbourhoodBaseChange_hom_one_tmul (A' := A') N x

theorem germsMap_comp_eval :
    germsMap A A' Ω ≫ (restrictScalars A A').map (colimit.desc _ (Neighbourhood.cocone _)) =
      colimit.desc _ (Neighbourhood.cocone _) ≫ toRestrictField A A' Ω := by
  refine colimit.hom_ext fun N ↦ ?_
  have h := (restrictScalars A A').congr_map
    (colimit.ι_desc (Neighbourhood.cocone (CommAlgCat.of A' Ω)) (neighbourhoodBaseChange A' N))
  rw [Functor.map_comp] at h
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ι_germsMap N)).trans
    ((Category.assoc _ _ _).trans ((congrArg (toBaseChange N ≫ ·) h).trans
      ((toBaseChange_comp_hom N).trans ?_))))
  exact (congrArg (· ≫ _) (colimit.ι_desc (Neighbourhood.cocone (CommAlgCat.of A Ω)) N).symm).trans
    (Category.assoc _ _ _)

/-- The map of the rings of germs keeps the values. -/
theorem eval_germsMap (x : germs (CommAlgCat.of A Ω)) :
    (germs.eval (CommAlgCat.of A' Ω) ((germsMap A A' Ω).hom x) : Ω) =
      germs.eval (CommAlgCat.of A Ω) x :=
  congr(($(germsMap_comp_eval (A := A) (A' := A') (Ω := Ω))).hom x)

theorem isUnit_of_isUnit_eval (X : CommAlgCat.{u} A) (x : germs X)
    (h : IsUnit (germs.eval X x)) : IsUnit x :=
  IsLocalHom.map_nonunit (f := germs.eval X) x h

instance : IsLocalHom (germsMap A A' Ω).hom where
  map_nonunit x hx := by
    have h₁ : IsUnit (germs.eval (CommAlgCat.of A' Ω) ((germsMap A A' Ω).hom x) : Ω) :=
      IsUnit.map (germs.eval (CommAlgCat.of A' Ω)) hx
    rw [eval_germsMap] at h₁
    exact isUnit_of_isUnit_eval (CommAlgCat.of A Ω) x h₁

section Comparison

variable {κ : Type u} [CommRing κ] (P : (Over (Spec (.of A)))ᵒᵖ ⥤ ModuleCat.{u} κ)
  [PreservesFilteredColimitsOfSize.{u, u} (specOver A ⋙ P)]

instance : PreservesFilteredColimitsOfSize.{u, u}
    (specOver A' ⋙ (Over.map (specMap A A')).op ⋙ P) where
  preserves_filtered_colimits J _ _ := by
    have h : PreservesColimitsOfShape J (restrictScalars A A' ⋙ specOver A ⋙ P) := inferInstance
    have : PreservesColimitsOfShape J ((restrictScalars A A' ⋙ specOver A) ⋙ P) := h
    exact preservesColimitsOfShape_of_natIso (Functor.isoWhiskerRight (specOverIso A A') P)

variable (A' Ω) in
/-- The map of stalks. -/
def stalkComparison [IsSepClosed Ω] :
    (pointSmallEtale (specMap A Ω)).presheafFiber.obj ((Etale.forget _).op ⋙ P) ⟶
      (pointSmallEtale (specMap A' Ω)).presheafFiber.obj
        ((Etale.forget _).op ⋙ (Over.map (specMap A A')).op ⋙ P) :=
  have : IsIso (germsToStalk Ω P) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_germsToStalk P)
  inv (germsToStalk Ω P) ≫ (specOver A ⋙ P).map (germsMap A A' Ω) ≫
    P.map ((specOverIso A A').hom.app _) ≫
      germsToStalk Ω ((Over.map (specMap A A')).op ⋙ P)

variable (A') in
/-- A morphism from the spectrum of an étale neighbourhood to an étale scheme gives one from the
base change. -/
def liftBaseChange {V : (Spec (.of A)).Etale} {N : Neighbourhood (CommAlgCat.of A Ω)}
    (k : etaleSpec A N.left.obj ⟶ V) : etaleSpec A' (neighbourhoodBaseChange A' N).left.obj ⟶
      (specMap A A').etaleBaseChange.obj V :=
  MorphismProperty.Over.homMk (pullback.lift
    (Spec.map (CommRingCat.ofHom (toBaseChange (A' := A') N).hom.toRingHom) ≫ k.left)
    (Spec.map (CommRingCat.ofHom (algebraMap A' (neighbourhoodBaseChange A' N).left.obj))) (by
      rw [Category.assoc, MorphismProperty.Over.w k]
      exact (Over.w ((specOver A).map (toBaseChange (A' := A') N)).unop).trans
        (specMap_restrictScalars A A' _)))
    (pullback.lift_snd _ _ _)

/-- The geometric point of the base change of a neighbourhood. -/
theorem fiber_map_liftBaseChange [IsSepClosed Ω] {V : (Spec (.of A)).Etale}
    {N : Neighbourhood (CommAlgCat.of A Ω)} (k : etaleSpec A N.left.obj ⟶ V)
    (z : (pointSmallEtale (specMap A' Ω)).fiber.obj ((specMap A A').etaleBaseChange.obj V))
    (h : z.left ≫ pullback.fst V.hom (specMap A A') =
      (Spec.map (CommRingCat.ofHom N.hom.hom.toRingHom) : Spec (.of Ω) ⟶ _) ≫ k.left) :
    (pointSmallEtale (specMap A' Ω)).fiber.map (liftBaseChange A' k)
      (neighbourhoodPoint (neighbourhoodBaseChange A' N)) = z := by
  have h₁ : Spec.map (CommRingCat.ofHom (neighbourhoodBaseChange A' N).hom.hom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (toBaseChange (A' := A') N).hom.toRingHom) =
        Spec.map (CommRingCat.ofHom N.hom.hom.toRingHom) := by
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    ext x
    exact neighbourhoodBaseChange_hom_one_tmul (A' := A') N x
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · refine Eq.trans ?_ h.symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ k.left) h₁)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    exact (Over.w (neighbourhoodPoint (neighbourhoodBaseChange A' N))).trans (Over.w z).symm

/-- The map of stalks at the germs of sections over neighbourhoods. -/
theorem toPresheafFiber_comp_stalkComparison [IsSepClosed Ω]
    (N : Neighbourhood (CommAlgCat.of A Ω)) :
    (pointSmallEtale (specMap A Ω)).toPresheafFiber (etaleSpec A N.left.obj)
        (neighbourhoodPoint N) ((Etale.forget _).op ⋙ P) ≫ stalkComparison A' Ω P =
      P.map ((specOver A).map (toBaseChange N) ≫ (specOverIso A A').hom.app _) ≫
        (pointSmallEtale (specMap A' Ω)).toPresheafFiber
          (etaleSpec A' (neighbourhoodBaseChange A' N).left.obj)
          (neighbourhoodPoint (neighbourhoodBaseChange A' N))
          ((Etale.forget _).op ⋙ (Over.map (specMap A A')).op ⋙ P) := by
  have : IsIso (germsToStalk Ω P) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_germsToStalk P)
  have h₁ := map_ι_comp_germsToStalk P N
  have h₂ := map_ι_comp_germsToStalk ((Over.map (specMap A A')).op ⋙ P)
    (neighbourhoodBaseChange A' N)
  have h₃ := (specOver A).congr_map (ι_germsMap (A' := A') N)
  have h₄ := (specOverIso A A').hom.naturality
    (colimit.ι (Neighbourhood.diagram _) (neighbourhoodBaseChange A' N))
  rw [Functor.map_comp, Functor.map_comp] at h₃
  have h₅ : (specOver A).map (colimit.ι (Neighbourhood.diagram _) N) ≫
      (specOver A).map (germsMap A A' Ω) ≫ (specOverIso A A').hom.app _ =
        ((specOver A).map (toBaseChange N) ≫ (specOverIso A A').hom.app _) ≫
          (specOver A' ⋙ (Over.map (specMap A A')).op).map
            (colimit.ι (Neighbourhood.diagram _) (neighbourhoodBaseChange A' N)) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₄).trans (Category.assoc _ _ _).symm)
  have h₆ := P.congr_map h₅
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h₆
  rw [← h₁, ← h₂, stalkComparison, Category.assoc, IsIso.hom_inv_id_assoc]
  have h₇ := congrArg (· ≫ germsToStalk Ω ((Over.map (specMap A A')).op ⋙ P)) h₆
  rw [Category.assoc, Category.assoc, Category.assoc] at h₇
  exact h₇

/-- The map of stalks is an isomorphism if `P` has the same values at strict localisations. -/
theorem isIso_stalkComparison [IsSepClosed Ω]
    (h : ∀ (B B' : Type u) [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'] [Algebra A' B']
      [IsScalarTower A A' B'] (f : B →ₐ[A] B') [IsLocalHom f], IsStrictLocalization A B →
        IsStrictLocalization A' B' →
          Function.Bijective ((specOver A ⋙ P).map (CommAlgCat.ofHom f))) :
    IsIso (stalkComparison A' Ω P) := by
  have h₁ : IsIso (germsToStalk Ω P) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_germsToStalk P)
  have h₂ : IsIso (germsToStalk Ω ((Over.map (specMap A A')).op ⋙ P)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_germsToStalk _)
  have h₃ : IsIso ((specOver A ⋙ P).map (germsMap A A' Ω)) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    let : Algebra A (germs (CommAlgCat.of A' Ω)) :=
      ((algebraMap A' (germs (CommAlgCat.of A' Ω))).comp (algebraMap A A')).toAlgebra
    have : IsScalarTower A A' (germs (CommAlgCat.of A' Ω)) := .of_algebraMap_eq fun _ ↦ rfl
    have : IsLocalRing (CommAlgCat.of A Ω) := inferInstanceAs (IsLocalRing Ω)
    have : HasEtaleSections (CommAlgCat.of A Ω) := inferInstanceAs (HasEtaleSections Ω)
    have : IsLocalRing (CommAlgCat.of A' Ω) := inferInstanceAs (IsLocalRing Ω)
    have : HasEtaleSections (CommAlgCat.of A' Ω) := inferInstanceAs (HasEtaleSections Ω)
    let f : germs (CommAlgCat.of A Ω) →ₐ[A] germs (CommAlgCat.of A' Ω) := (germsMap A A' Ω).hom
    have : IsLocalHom f := inferInstanceAs (IsLocalHom (germsMap A A' Ω).hom)
    exact h _ _ f (germs.isStrictLocalization _) (germs.isStrictLocalization _)
  rw [stalkComparison]
  infer_instance

end Comparison

section Restriction

variable {κ : Type u} [CommRing κ] {X X' : Scheme.{u}} (P : (Over X)ᵒᵖ ⥤ ModuleCat.{u} κ)
  (g : X' ⟶ X)

/-- The restriction of a presheaf on the schemes over `X` to the étale schemes over `X'`. -/
abbrev restrictEtale : X'.Etaleᵒᵖ ⥤ ModuleCat.{u} κ := (Etale.forget X').op ⋙ (Over.map g).op ⋙ P

variable {P} (hP : Presheaf.IsSheaf X.smallEtaleTopology ((Etale.forget X).op ⋙ P))
  (hP' : Presheaf.IsSheaf X'.smallEtaleTopology (restrictEtale P g))

/-- The restriction map. -/
def restrictHom : (⟨_, hP⟩ : EtaleSheaf κ X) ⟶ (EtaleSheaf.push κ g).obj ⟨_, hP'⟩ :=
  ⟨{ app V := P.map (Over.homMk (V := (Etale.forget X).obj V.unop) (pullback.fst V.unop.hom g)
        pullback.condition : (Over.map g).obj ((Etale.forget X').obj
          (g.etaleBaseChange.obj V.unop)) ⟶ (Etale.forget X).obj V.unop).op
     naturality V W f := by
      refine (P.map_comp _ _).symm.trans (Eq.trans (congrArg P.map
        (Quiver.Hom.unop_inj (Over.OverMorphism.ext ?_))) (P.map_comp _ _))
      exact (pullback.lift_fst _ _ _).symm }⟩

end Restriction

section Comparison

variable {κ : Type u} [CommRing κ] {P : (Over (Spec (.of A)))ᵒᵖ ⥤ ModuleCat.{u} κ}
  [PreservesFilteredColimitsOfSize.{u, u} (specOver A ⋙ P)]

/-- The map of stalks extends the restriction map. -/
theorem toPresheafFiber_comp_stalkComparison_eq [IsSepClosed Ω]
    (hP : Presheaf.IsSheaf (Spec (.of A)).smallEtaleTopology ((Etale.forget _).op ⋙ P))
    (hP' : Presheaf.IsSheaf (Spec (.of A')).smallEtaleTopology
      (restrictEtale P (specMap A A')))
    {V : (Spec (.of A)).Etale} (v : (pointSmallEtale (specMap A Ω)).fiber.obj V)
    (z : (pointSmallEtale (specMap A' Ω)).fiber.obj ((specMap A A').etaleBaseChange.obj V))
    (h : z.left ≫ pullback.fst V.hom (specMap A A') = v.left) :
    (pointSmallEtale (specMap A Ω)).toPresheafFiber V v ((Etale.forget _).op ⋙ P) ≫
        stalkComparison A' Ω P =
      (restrictHom _ hP hP').hom.app (op V) ≫ (pointSmallEtale (specMap A' Ω)).toPresheafFiber _
        z (restrictEtale P (specMap A A')) := by
  obtain ⟨N, k, rfl⟩ := exists_neighbourhood v
  have hz := fiber_map_liftBaseChange k z h
  have h₁ := (pointSmallEtale (specMap A Ω)).toPresheafFiber_w k (neighbourhoodPoint N)
    ((Etale.forget _).op ⋙ P)
  have h₂ := (pointSmallEtale (specMap A' Ω)).toPresheafFiber_w (liftBaseChange A' k)
    (neighbourhoodPoint (neighbourhoodBaseChange A' N)) (restrictEtale P (specMap A A'))
  rw [hz] at h₂
  have h₃ := toPresheafFiber_comp_stalkComparison (A' := A') P N
  have h₄ : ((Etale.forget _).map k).op ≫ (specOver A).map (toBaseChange N) ≫
      (specOverIso A A').hom.app _ =
        (Over.homMk (V := (Etale.forget _).obj V) (pullback.fst V.hom (specMap A A'))
          pullback.condition : (Over.map (specMap A A')).obj ((Etale.forget _).obj
            ((specMap A A').etaleBaseChange.obj V)) ⟶ (Etale.forget _).obj V).op ≫
          ((Over.map (specMap A A')).map ((Etale.forget _).map (liftBaseChange A' k))).op := by
    refine Quiver.Hom.unop_inj (Over.OverMorphism.ext ?_)
    refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
    exact congrArg (· ≫ k.left) (Category.id_comp _)
  have h₅ := (P.map_comp _ _).symm.trans ((P.congr_map h₄).trans (P.map_comp _ _))
  rw [← h₁, ← h₂, Category.assoc, h₃]
  have h₆ := congrArg (· ≫ (pointSmallEtale (specMap A' Ω)).toPresheafFiber _
    (neighbourhoodPoint (neighbourhoodBaseChange A' N)) (restrictEtale P (specMap A A'))) h₅
  exact (Category.assoc _ _ _).symm.trans (h₆.trans (Category.assoc _ _ _))

/-- Let `P` be a presheaf on the schemes over the spectrum of `A` that commutes with filtered
colimits of algebras and restricts to étale sheaves on the spectra of `A` and of an `A`-algebra
`A'`. If `P` has the same values at the strict localisations, then the inverse image of the one
sheaf is the other. -/
theorem isIso_restrictHom
    (hP : Presheaf.IsSheaf (Spec (.of A)).smallEtaleTopology ((Etale.forget _).op ⋙ P))
    (hP' : Presheaf.IsSheaf (Spec (.of A')).smallEtaleTopology
      (restrictEtale P (specMap A A')))
    (h : ∀ (B B' : Type u) [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'] [Algebra A' B']
      [IsScalarTower A A' B'] (f : B →ₐ[A] B') [IsLocalHom f], IsStrictLocalization A B →
        IsStrictLocalization A' B' →
          Function.Bijective ((specOver A ⋙ P).map (CommAlgCat.ofHom f))) :
    IsIso (((EtaleSheaf.pullPushAdj κ (specMap A A')).homEquiv _ _).symm
      (restrictHom _ hP hP')) := by
  refine EtaleSheaf.isIso_homEquiv_symm _ fun y ↦ ?_
  obtain ⟨Ω, _, _, _, hΩ⟩ : ∃ (Ω : Type u) (_ : Field Ω) (_ : IsSepClosed Ω) (_ : Algebra A' Ω),
      ∀ a, algebraMap A' Ω a = 0 ↔ a ∈ y.asIdeal :=
    ⟨AlgebraicClosure y.asIdeal.ResidueField, inferInstance, inferInstance, inferInstance, by
      simp [IsScalarTower.algebraMap_apply A' y.asIdeal.ResidueField (AlgebraicClosure _),
        Ideal.algebraMap_residueField_eq_zero]⟩
  let : Algebra A Ω := ((algebraMap A' Ω).comp (algebraMap A A')).toAlgebra
  have : IsScalarTower A A' Ω := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨Ω, inferInstance, inferInstance, specMap A' Ω, specMap A Ω, stalkComparison A' Ω P,
    ?_, ?_, isIso_stalkComparison P h, fun V v z hz ↦
      toPresheafFiber_comp_stalkComparison_eq hP hP' v z hz⟩
  · refine PrimeSpectrum.ext (Ideal.ext fun a ↦ Iff.trans ?_ (hΩ a))
    let z : PrimeSpectrum Ω := (default : Spec (.of Ω))
    have hz : z.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    exact (Ideal.ext_iff.1 hz (algebraMap A' Ω a)).trans Ideal.mem_bot
  · exact (Spec.map_comp _ _).symm

end Comparison

end BaseChange

end EtaleDuality
