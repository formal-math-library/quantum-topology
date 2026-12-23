import Canon.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Hecke
import Canon.AlgebraicGeometry.Perfectoid.ProEtale
import Mathlib.CategoryTheory.Sites.Over

/-!
# Classifying stacks

* `ComplementaryLemmas.SheafTorsor.stack J 𝒢`: the stack of the torsors under a presheaf of groups `𝒢` on
  a site `(C, J)`.
-/

noncomputable section

universe w v v' u u'

open CategoryTheory Opposite CategoryTheory.PresheafOfGroups

namespace ComplementaryLemmas.SheafTorsor

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {𝒢 : Cᵒᵖ ⥤ GrpCat.{w}}

/-- The groupoid of the torsors under `𝒢` on a site `(C, J)` and their isomorphisms.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §III.2.3. -/
@[reducible]
def groupoid : Groupoid (SheafTorsor J 𝒢) where
  Hom := SheafTorsor.Iso
  id := SheafTorsor.Iso.refl
  comp := SheafTorsor.Iso.trans
  inv := SheafTorsor.Iso.symm
  id_comp _ := SheafTorsor.Iso.ext (Iso.refl_trans _)
  comp_id _ := SheafTorsor.Iso.ext (Iso.trans_refl _)
  assoc _ _ _ := SheafTorsor.Iso.ext (Iso.trans_assoc _ _ _)
  inv_comp e := SheafTorsor.Iso.ext (Iso.symm_self_id e.iso)
  comp_inv e := SheafTorsor.Iso.ext (Iso.self_symm_id e.iso)

attribute [local instance] groupoid

/-- The restriction of a torsor along a functor of sites `F`: its sections over `U` are those over
`F(U)`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §III.2.3. -/
def restrict (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J] (P : SheafTorsor J 𝒢) :
    SheafTorsor K (F.op ⋙ 𝒢) :=
  letI inst : ∀ U, MulAction ((F.op ⋙ 𝒢).obj U) ((F.op ⋙ P.obj).obj U) :=
    fun U ↦ P.mulAction (F.op.obj U)
  { obj := F.op ⋙ P.obj
    isSheaf := F.op_comp_isSheaf K J ⟨P.obj, P.isSheaf⟩
    mulAction := inst
    map_smul f g q := P.map_smul (F.op.map f) g q
    isPretransitive U := P.isPretransitive (F.op.obj U)
    eq_one_of_smul_eq g q h := P.eq_one_of_smul_eq g q h
    locallyNonempty X := by
      refine K.superset_covering ?_ (F.cover_lift K J (P.locallyNonempty (F.obj X)))
      rintro Y f ⟨Z, g, h, ⟨q⟩, e⟩
      exact ⟨Y, 𝟙 Y, f, ⟨P.obj.map g.op q⟩, Category.id_comp f⟩ }

/-- The restriction of torsors along `F`, as torsors under a presheaf of groups that is equal to the
restriction of `𝒢`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §III.2.3. -/
def restriction (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J] {ℋ : Dᵒᵖ ⥤ GrpCat.{w}}
    (h : F.op ⋙ 𝒢 = ℋ) : SheafTorsor J 𝒢 ⥤ SheafTorsor K ℋ :=
  h ▸
  { obj P := restrict F P
    map e := ⟨Functor.isoWhiskerLeft F.op e.iso, fun V g q ↦ e.hom_smul (F.op.obj V) g q⟩
    map_id _ := rfl
    map_comp _ _ := rfl }

theorem restriction_congr {F F' : D ⥤ C} [F.IsContinuous K J] [F.IsCocontinuous K J]
    [F'.IsContinuous K J] [F'.IsCocontinuous K J] {ℋ : Dᵒᵖ ⥤ GrpCat.{w}} (e : F = F')
    (h : F.op ⋙ 𝒢 = ℋ) (h' : F'.op ⋙ 𝒢 = ℋ) :
    restriction (K := K) (J := J) F h = restriction F' h' := by
  subst e
  rfl

variable (J 𝒢)

/-- The stack of `𝒢`-torsors on a site `(C, J)`, the classifying stack `[*/𝒢]`: its value at `S` is
the groupoid of all torsors over `S`, that is, of the torsors on the slice site `C/S` under the
restriction of `𝒢`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §III.2.3. -/
def stack : Cᵒᵖ ⥤ Cat where
  obj S := Cat.of (SheafTorsor (J.over S.unop) ((Over.forget S.unop).op ⋙ 𝒢))
  map f := (restriction (Over.map f.unop) rfl).toCatHom
  map_id S := congrArg Functor.toCatHom (restriction_congr (J := J.over S.unop)
    (K := J.over S.unop) (Over.mapId_eq S.unop) rfl rfl)
  map_comp {S₁ S₂ S₃} f g := by
    have := Functor.isContinuous_comp (Over.map g.unop) (Over.map f.unop) (J.over S₃.unop)
      (J.over S₂.unop) (J.over S₁.unop)
    have : (Over.map g.unop ⋙ Over.map f.unop).IsCocontinuous (J.over S₃.unop) (J.over S₁.unop) :=
      isCocontinuous_comp _ _ _ (J.over S₂.unop)
    exact congrArg Functor.toCatHom (restriction_congr (J := J.over S₁.unop)
      (K := J.over S₃.unop) (Over.mapComp_eq g.unop f.unop) rfl rfl)

end ComplementaryLemmas.SheafTorsor
