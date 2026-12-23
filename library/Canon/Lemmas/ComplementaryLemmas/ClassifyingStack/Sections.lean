import Canon.AlgebraicGeometry.FarguesFontaine.BunG.ClassifyingStack
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Sites.Descent.IsStack

/-!
# Sections of the torsors of a classifying stack

The objects of the classifying stack of a presheaf of groups `𝒢` over `S` are torsors over `S`. This
file describes its morphisms and the comparison isomorphisms of its pullbacks by their maps on
sections.

## Main definitions

* `ComplementaryLemmas.SheafTorsor.pseudofunctor`: the classifying stack as a pseudofunctor.
* `ComplementaryLemmas.SheafTorsor.sectionMap`: the map on sections of a morphism of torsors.
* `ComplementaryLemmas.SheafTorsor.evaluation`: the same for a morphism between pullbacks of torsors.

## Main results

* `ComplementaryLemmas.SheafTorsor.evaluation_pullHom`: the map on sections of the pullback of a morphism.
-/

noncomputable section

universe w v u

open CategoryTheory Bicategory Opposite CategoryTheory.PresheafOfGroups Pseudofunctor
  Pseudofunctor.LocallyDiscreteOpToCat

namespace ComplementaryLemmas.SheafTorsor

attribute [local instance] groupoid

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {𝒢 : Cᵒᵖ ⥤ GrpCat.{w}}

/-- The isomorphism given by an equality of torsors, on sections. -/
theorem eqToHom_iso_hom_app {P Q : SheafTorsor J 𝒢} (h : P = Q) (U : Cᵒᵖ) :
    (SheafTorsor.Iso.iso (eqToHom h)).hom.app U =
      eqToHom (congrArg (fun R : SheafTorsor J 𝒢 ↦ R.obj.obj U) h) := by
  subst h
  rfl

/-- The comparison isomorphisms of a functor, as a pseudofunctor, are equalities. -/
theorem toPseudofunctor'_mapComp' {I B : Type*} [Category* I] [Bicategory B] [Bicategory.Strict B]
    (F : I ⥤ B) {i j k : LocallyDiscrete I} (f : i ⟶ j) (g : j ⟶ k) (fg : i ⟶ k)
    (h : f ≫ g = fg) :
    F.toPseudofunctor'.mapComp' f g fg h = eqToIso (by subst h; exact F.map_comp f.as g.as) := by
  subst h
  rw [mapComp'_eq_mapComp]
  rfl

variable (J 𝒢) in
/-- The classifying stack of `𝒢` as a pseudofunctor. -/
abbrev pseudofunctor : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat := (stack J 𝒢).toPseudofunctor'

variable {S X X₁ X₂ X₃ Y Z : C}

/-- The torsor over `S` that an object of the classifying stack over `S` is. -/
def torsor (M : (pseudofunctor J 𝒢).obj (.mk (op S))) :
    SheafTorsor (J.over S) ((Over.forget S).op ⋙ 𝒢) := M

/-- The action of the sections of `𝒢` over `U` on those of a torsor. -/
@[implicit_reducible]
def mulActionSections (M : (pseudofunctor J 𝒢).obj (.mk (op S))) (U : Over S) :
    MulAction (𝒢.obj (op U.left)) ((torsor M).obj.obj (op U)) :=
  (torsor M).mulAction (op U)

attribute [local instance] mulActionSections

section Morphisms

variable {M N : (pseudofunctor J 𝒢).obj (.mk (op S))}

/-- The restriction of sections is equivariant. -/
theorem map_smul_sections {U V : Over S} (g : V ⟶ U) (γ : 𝒢.obj (op U.left))
    (x : (torsor M).obj.obj (op U)) :
    (torsor M).obj.map g.op (γ • x) =
      𝒢.map (Quiver.Hom.op g.left) γ • (torsor M).obj.map g.op x :=
  (torsor M).map_smul g.op γ x

/-- The sections of `𝒢` act simply transitively on those of a torsor. -/
theorem existsUnique_smul {U : Over S} (x x' : (torsor M).obj.obj (op U)) :
    ∃! γ : 𝒢.obj (op U.left), γ • x = x' := by
  have := (torsor M).isPretransitive (op U)
  obtain ⟨γ, hγ⟩ : ∃ γ : 𝒢.obj (op U.left), γ • x = x' :=
    MulAction.exists_smul_eq (((Over.forget S).op ⋙ 𝒢).obj (op U)) x x'
  refine ⟨γ, hγ, fun γ' hγ' ↦ ?_⟩
  have h := (torsor M).eq_one_of_smul_eq (U := op U) (γ⁻¹ * γ') x
    ((mul_smul γ⁻¹ γ' x).trans (inv_smul_eq_iff.2 (hγ'.trans hγ.symm)))
  exact (inv_mul_eq_one.1 h).symm

/-- The map on sections of a morphism of torsors. -/
def sectionMap (e : M ⟶ N) (U : Over S) :
    (torsor M).obj.obj (op U) ⟶ (torsor N).obj.obj (op U) :=
  (SheafTorsor.Iso.iso e).hom.app (op U)

/-- Morphisms of torsors commute with the restriction of sections. -/
theorem sectionMap_naturality (e : M ⟶ N) {U V : Over S} (g : V ⟶ U) :
    (torsor M).obj.map g.op ≫ sectionMap e V = sectionMap e U ≫ (torsor N).obj.map g.op :=
  (SheafTorsor.Iso.iso e).hom.naturality g.op

/-- Morphisms of torsors are equivariant. -/
theorem sectionMap_smul (e : M ⟶ N) (U : Over S) (γ : 𝒢.obj (op U.left))
    (x : (torsor M).obj.obj (op U)) : sectionMap e U (γ • x) = γ • sectionMap e U x :=
  SheafTorsor.Iso.hom_smul e (op U) γ x

/-- Morphisms of torsors with the same maps on sections are equal. -/
theorem hom_ext {e e' : M ⟶ N} (h : ∀ U x, sectionMap e U x = sectionMap e' U x) : e = e' :=
  SheafTorsor.Iso.ext (Iso.ext (NatTrans.ext (funext fun U ↦
    ConcreteCategory.hom_ext _ _ (h U.unop))))

/-- The morphism of torsors that an equivariant isomorphism of their sheaves gives. -/
def homMk (e : (torsor M).obj ≅ (torsor N).obj)
    (h : ∀ (U : Over S) (γ : 𝒢.obj (op U.left)) (x : (torsor M).obj.obj (op U)),
      e.hom.app (op U) (γ • x) = γ • e.hom.app (op U) x) : M ⟶ N :=
  SheafTorsor.Iso.mk e fun U ↦ h U.unop

/-- All morphisms of torsors are isomorphisms. -/
theorem isIso (e : M ⟶ N) : IsIso e :=
  ⟨SheafTorsor.Iso.symm e, SheafTorsor.Iso.ext (Iso.self_symm_id (SheafTorsor.Iso.iso e)),
    SheafTorsor.Iso.ext (Iso.symm_self_id (SheafTorsor.Iso.iso e))⟩

end Morphisms

section Pullback

variable (f : Y ⟶ X) (g : Z ⟶ Y) (gf : Z ⟶ X) (h : g ≫ f = gf)
  (M : (pseudofunctor J 𝒢).obj (.mk (op X))) (U : Over Z)

/-- The isomorphism of the pullback along a composite with the iterated pullback, on sections. -/
theorem mapComp'_hom_app :
    (SheafTorsor.Iso.iso (((pseudofunctor J 𝒢).mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
      (by subst h; rfl)).hom.toNatTrans.app M)).hom.app (op U) =
      (torsor M).obj.map (Over.homMk (𝟙 U.left) :
        (Over.map f).obj ((Over.map g).obj U) ⟶ (Over.map gf).obj U).op := by
  subst h
  have h : (Over.map (g ≫ f)).obj U = (Over.map f).obj ((Over.map g).obj U) :=
    congrArg (fun F : Over Z ⥤ Over X ↦ F.obj U) (Over.mapComp_eq g f)
  have h' : (Over.homMk (𝟙 U.left) : (Over.map f).obj ((Over.map g).obj U) ⟶
      (Over.map (g ≫ f)).obj U) = eqToHom h.symm := by
    ext
    simp
  rw [toPseudofunctor'_mapComp', eqToIso.hom, Cat.eqToHom_app, h', eqToHom_op, eqToHom_map]
  exact eqToHom_iso_hom_app _ _

/-- The isomorphism of the iterated pullback with the pullback along a composite, on sections. -/
theorem mapComp'_inv_app :
    (SheafTorsor.Iso.iso (((pseudofunctor J 𝒢).mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
      (by subst h; rfl)).inv.toNatTrans.app M)).hom.app (op U) =
      (torsor M).obj.map (Over.homMk (𝟙 U.left) :
        (Over.map gf).obj U ⟶ (Over.map f).obj ((Over.map g).obj U)).op := by
  subst h
  have h : (Over.map (g ≫ f)).obj U = (Over.map f).obj ((Over.map g).obj U) :=
    congrArg (fun F : Over Z ⥤ Over X ↦ F.obj U) (Over.mapComp_eq g f)
  have h' : (Over.homMk (𝟙 U.left) : (Over.map (g ≫ f)).obj U ⟶
      (Over.map f).obj ((Over.map g).obj U)) = eqToHom h := by
    ext
    simp
  rw [toPseudofunctor'_mapComp', eqToIso.inv, Cat.eqToHom_app, h', eqToHom_op, eqToHom_map]
  exact eqToHom_iso_hom_app _ _

end Pullback

variable {M₁ : (pseudofunctor J 𝒢).obj (.mk (op X₁))} {M₂ : (pseudofunctor J 𝒢).obj (.mk (op X₂))}
  {M₃ : (pseudofunctor J 𝒢).obj (.mk (op X₃))} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {f₃ : Y ⟶ X₃}
  (φ : ((pseudofunctor J 𝒢).map f₁.op.toLoc).toFunctor.obj M₁ ⟶
    ((pseudofunctor J 𝒢).map f₂.op.toLoc).toFunctor.obj M₂)

/-- The map on sections of a morphism between pullbacks of torsors. -/
def evaluation (W : Over Y) : (torsor M₁).obj.obj (op ((Over.map f₁).obj W)) ⟶
    (torsor M₂).obj.obj (op ((Over.map f₂).obj W)) :=
  (SheafTorsor.Iso.iso φ).hom.app (op W)

/-- Morphisms between pullbacks of torsors commute with the restriction of sections. -/
theorem evaluation_naturality {W W' : Over Y} (g : W' ⟶ W) :
    (torsor M₁).obj.map ((Over.map f₁).map g).op ≫ evaluation φ W' =
      evaluation φ W ≫ (torsor M₂).obj.map ((Over.map f₂).map g).op :=
  (SheafTorsor.Iso.iso φ).hom.naturality g.op

/-- The map on sections of a composite. -/
theorem evaluation_comp (ψ : ((pseudofunctor J 𝒢).map f₂.op.toLoc).toFunctor.obj M₂ ⟶
      ((pseudofunctor J 𝒢).map f₃.op.toLoc).toFunctor.obj M₃) (W : Over Y) :
    evaluation (φ ≫ ψ) W = evaluation φ W ≫ evaluation ψ W :=
  rfl

/-- The map on sections of an identity. -/
theorem evaluation_id (W : Over Y) :
    evaluation (𝟙 (((pseudofunctor J 𝒢).map f₁.op.toLoc).toFunctor.obj M₁)) W = 𝟙 _ :=
  rfl

/-- Morphisms between pullbacks of torsors are equivariant. -/
theorem evaluation_smul (W : Over Y) (γ : 𝒢.obj (op W.left))
    (x : (torsor M₁).obj.obj (op ((Over.map f₁).obj W))) :
    evaluation φ W ((show 𝒢.obj (op ((Over.map f₁).obj W).left) from γ) • x) =
      (show 𝒢.obj (op ((Over.map f₂).obj W).left) from γ) • evaluation φ W x :=
  SheafTorsor.Iso.hom_smul φ (op W) γ x

/-- The map on sections of the pullback of a morphism. -/
theorem evaluation_pullHom (g : Z ⟶ Y) (gf₁ : Z ⟶ X₁) (gf₂ : Z ⟶ X₂) (h₁ : g ≫ f₁ = gf₁)
    (h₂ : g ≫ f₂ = gf₂) (U : Over Z) :
    evaluation (pullHom φ g gf₁ gf₂ h₁ h₂) U =
      (torsor M₁).obj.map (Over.homMk (𝟙 U.left) :
        (Over.map f₁).obj ((Over.map g).obj U) ⟶ (Over.map gf₁).obj U).op ≫
      evaluation φ ((Over.map g).obj U) ≫
      (torsor M₂).obj.map (Over.homMk (𝟙 U.left) :
        (Over.map gf₂).obj U ⟶ (Over.map f₂).obj ((Over.map g).obj U)).op := by
  rw [← mapComp'_hom_app f₁ g gf₁ h₁, ← mapComp'_inv_app f₂ g gf₂ h₂]
  rfl

end ComplementaryLemmas.SheafTorsor
