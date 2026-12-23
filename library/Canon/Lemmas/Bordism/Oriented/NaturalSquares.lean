/-
Natural families of squares in the bordism bicategory, from natural diffeomorphisms of bordisms.
-/
import Canon.Lemmas.Bordism.Oriented.SquareCalculus
import Canon.Lemmas.Bicategory.Companions.Natural

/-!
# Natural squares of bordisms

Let two pseudofunctors into the bordism bicategory send every object to closed manifolds related
by a diffeomorphism and every 1-morphism to bordisms related by a diffeomorphism over these, such
that classes of bordisms between bordisms correspond and such that the comparisons of identities
and composites are mapping cylinders of isomorphisms which commute with the diffeomorphisms.
Then the diffeomorphisms and their inverses are inverse natural families of squares.

## Main definitions

* `Oriented.CobBicat.SquareFamily F G`: the data.
* `Oriented.CobBicat.SquareFamily.naturalEquiv`: the inverse natural families of squares.
-/

universe w v u

open scoped ContDiff
open CategoryTheory Bicategory

namespace Oriented

noncomputable section

open BordismB BordismB.TwoBordism

namespace CobBicat

variable {m : ℕ} {X X' Y Y' : CobBicat m}

open scoped Manifold in
/-- Two classes of bordisms between bordisms correspond over two squares: they have
representatives related by a diffeomorphism over them. -/
def Related (φ : Tight X X') (ψ : Tight Y Y') {f f₂ : X ⟶ Y} {g g₂ : X' ⟶ Y'}
    (p : CoreDiffeo f g) (q : CoreDiffeo f₂ g₂) (η : f ⟶ f₂) (θ : g ⟶ g₂) : Prop :=
  ∃ (W : TwoBordism f f₂) (W' : TwoBordism g g₂)
    (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier),
    Class.mk W = η ∧ Class.mk W' = θ ∧ TwoBordism.IsOver φ.1 ψ.1 p q e

theorem Related.symm {φ : Tight X X'} {ψ : Tight Y Y'} {f f₂ : X ⟶ Y} {g g₂ : X' ⟶ Y'}
    {p : CoreDiffeo f g} {q : CoreDiffeo f₂ g₂} {η : f ⟶ f₂} {θ : g ⟶ g₂}
    (h : Related φ ψ p q η θ) :
    Related (f := g) (f₂ := g₂) (g := f) (g₂ := f₂) φ.symm ψ.symm p.symm q.symm θ η := by
  obtain ⟨W, W', e, hW, hW', he⟩ := h
  exact ⟨W', W, e.symm, hW', hW, isOver_symm he⟩

variable {C : Type u} [Bicategory.{w, v} C]

/-- Diffeomorphisms between the values of two pseudofunctors, natural in classes and compatible
with the comparisons of identities and composites. -/
structure SquareFamily (F G : C ⥤ᵖ CobBicat m) where
  /-- The diffeomorphism at an object. -/
  app (a : C) : Tight (F.obj a) (G.obj a)
  /-- The diffeomorphism at a 1-morphism. -/
  core {a b : C} (f : a ⟶ b) : CoreDiffeo (F.map f) (G.map f)
  isOver {a b : C} (f : a ⟶ b) : BordismB.IsOver (app a).1 (app b).1 (core f)
  related {a b : C} {f g : a ⟶ b} (η : f ⟶ g) :
    Related (app a) (app b) (core f) (core g) (F.map₂ η) (G.map₂ η)
  mapId (a : C) : ∃ (P : CollarDiffeo (F.map (𝟙 a)) (BordismB.cylinder (F.obj a)))
    (P' : CollarDiffeo (G.map (𝟙 a)) (BordismB.cylinder (G.obj a))),
      (F.mapId a).hom = (mapCyl P).hom ∧ (G.mapId a).hom = (mapCyl P').hom ∧
        ∀ w, P' (core (𝟙 a) w) = cylinderCongrDiffeomorph (app a).1 (P w)
  mapComp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    ∃ (P : CollarDiffeo (F.map (f ≫ g)) (glue (F.map f) (F.map g)))
      (P' : CollarDiffeo (G.map (f ≫ g)) (glue (G.map f) (G.map g))),
      (F.mapComp f g).hom = (mapCyl P).hom ∧ (G.mapComp f g).hom = (mapCyl P').hom ∧
        (∀ w, core (f ≫ g) (P.symm (glueL (F.map f) (F.map g) w)) =
          P'.symm (glueL (G.map f) (G.map g) (core f w))) ∧
        ∀ w, core (f ≫ g) (P.symm (glueR (F.map f) (F.map g) w)) =
          P'.symm (glueR (G.map f) (G.map g) (core g w))

namespace SquareFamily

variable {F G : C ⥤ᵖ CobBicat m} (D : SquareFamily F G)

/-- The family of the inverse diffeomorphisms. -/
def symm : SquareFamily G F where
  app a := (D.app a).symm
  core f := (D.core f).symm
  isOver f := isCellMap_symm (D.isOver f)
  related η := (D.related η).symm
  mapId a := by
    obtain ⟨P, P', hP, hP', h⟩ := D.mapId a
    refine ⟨P', P, hP', hP, fun w => ?_⟩
    obtain ⟨v, rfl⟩ : ∃ v, D.core (𝟙 a) v = w := (D.core (𝟙 a)).surjective w
    rw [(D.core (𝟙 a)).symm_apply_apply, h v]
    exact ((cylinderCongrDiffeomorph (D.app a).1).symm_apply_apply (P v)).symm
  mapComp f g := by
    obtain ⟨P, P', hP, hP', hL, hR⟩ := D.mapComp f g
    refine ⟨P', P, hP', hP, fun w => ?_, fun w => ?_⟩
    · obtain ⟨v, rfl⟩ : ∃ v, D.core f v = w := (D.core f).surjective w
      rw [(D.core f).symm_apply_apply, ← hL v, (D.core (f ≫ g)).symm_apply_apply]
    · obtain ⟨v, rfl⟩ : ∃ v, D.core g v = w := (D.core g).surjective w
      rw [(D.core g).symm_apply_apply, ← hR v, (D.core (f ≫ g)).symm_apply_apply]

/-- The natural family of the squares of the diffeomorphisms. -/
def natural : (companions m).Natural F G where
  app := D.app
  core f := (D.core f : _ → _)
  isOver f := isCellMap_of_isOver (D.isOver f)
  naturality₂ η := natural_of_related (D.isOver _) (D.isOver _) (D.related η)
  naturality_id a := by
    obtain ⟨P, P', hP, hP', h⟩ := D.mapId a
    exact Companions.cell_comm_id (K := companions m) (c := (P : _ → _)) (c' := (P' : _ → _))
      (isCellMap_of_isOver (D.isOver _)) (isTwoCell_of_hom P hP)
      (isTwoCell_of_hom P' hP') (funext h)
  naturality_comp f g := by
    obtain ⟨P, P', hP, hP', hL, hR⟩ := D.mapComp f g
    refine Companions.cell_comm_comp (K := companions m) f g (c := (P : _ → _))
      (c' := (P' : _ → _)) (isCellMap_of_isOver (D.isOver _)) (isCellMap_of_isOver (D.isOver _))
      (isCellMap_of_isOver (D.isOver _)) (isTwoCell_of_hom P hP)
      (isTwoCell_of_hom P' hP') (funext fun x => ?_)
    have e := mapGlue_eq (p := D.core f) (q := D.core g)
      (e := fun y => P' (D.core (f ≫ g) (P.symm y)))
      (fun w => (congrArg P' (hL w)).trans (P'.apply_symm_apply _))
      fun w => (congrArg P' (hR w)).trans (P'.apply_symm_apply _)
    exact ((congrFun e (P x)).trans
      (congrArg (fun y => P' (D.core (f ≫ g) y)) (P.symm_apply_apply x))).symm

/-- The diffeomorphisms and their inverses, as inverse natural families of squares. -/
def naturalEquiv : (companions m).NaturalEquiv F G where
  hom := D.natural
  inv := D.symm.natural
  hom_inv_app a := ClosedOrientedManifold.OrientedDiffeo.ext (D.app a).1.symm_apply_apply
  inv_hom_app a := ClosedOrientedManifold.OrientedDiffeo.ext (D.app a).1.apply_symm_apply
  hom_inv_core f := funext (D.core f).symm_apply_apply
  inv_hom_core f := funext (D.core f).apply_symm_apply

theorem natural_core {a b : C} (f : a ⟶ b) : D.natural.core f = ⇑(D.core f) :=
  rfl

end SquareFamily

end CobBicat

end

end Oriented
