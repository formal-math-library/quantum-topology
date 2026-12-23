import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Transition

/-!
# Maps of torsors in sections on two pieces

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_points_of_isBaseChange`: a map of torsors with sections on
  two pieces is a pair of points of the group, which the transitions relate.
* `AlgebraicGeometry.SchemeTorsor.exists_isBaseChange_of_sections`: a map of torsors of a group
  comes from torsors of a subgroup if it takes their sections to points of them.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits BeilinsonDrinfeldGrassmannian
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {Q G : Over B} [GrpObj Q] [GrpObj G] {Y Y' : Over B} {f : Y' ⟶ Y}
  {P : SchemeTorsor G Y} {P' : SchemeTorsor G Y'} {v : P'.tot ⟶ P.tot}

/-- **Maps of torsors in sections on two pieces**: pairs of points of the group, which are related
by the transitions. -/
theorem exists_points_of_isBaseChange (hv : IsBaseChange P' P f v) {V₀ V₁ D V₀' V₁' D' : Over B}
    {i₀ : D ⟶ V₀} {i₁ : D ⟶ V₁} {i₀' : D' ⟶ V₀'} {i₁' : D' ⟶ V₁'} {m₀ : V₀' ⟶ V₀} {m₁ : V₁' ⟶ V₁}
    {m : D' ⟶ D} (hm₀ : i₀' ≫ m₀ = m ≫ i₀) (hm₁ : i₁' ≫ m₁ = m ≫ i₁)
    {s₀ : V₀ ⟶ P.tot} {s₁ : V₁ ⟶ P.tot} {a : D ⟶ G} (ha : i₁ ≫ s₁ = lift (i₀ ≫ s₀) a ≫ P.act)
    {s₀' : V₀' ⟶ P'.tot} {s₁' : V₁' ⟶ P'.tot} {a' : D' ⟶ G}
    (ha' : i₁' ≫ s₁' = lift (i₀' ≫ s₀') a' ≫ P'.act)
    (h₀ : (m₀ ≫ s₀) ≫ P.proj = (s₀' ≫ v) ≫ P.proj)
    (h₁ : (m₁ ≫ s₁) ≫ P.proj = (s₁' ≫ v) ≫ P.proj) :
    ∃ (p₀ : V₀' ⟶ G) (p₁ : V₁' ⟶ G), lift (m₀ ≫ s₀) p₀ ≫ P.act = s₀' ≫ v ∧
      lift (m₁ ≫ s₁) p₁ ≫ P.act = s₁' ≫ v ∧ (i₀' ≫ p₀) * a' = (m ≫ a) * (i₁' ≫ p₁) := by
  obtain ⟨p₀, hp₀, -⟩ := existsUnique_translation P _ _ h₀
  obtain ⟨p₁, hp₁, -⟩ := existsUnique_translation P _ _ h₁
  refine ⟨p₀, p₁, hp₀, hp₁, ?_⟩
  have e₀ : lift (i₀' ≫ m₀ ≫ s₀) ((i₀' ≫ p₀) * a') ≫ P.act = i₁' ≫ s₁' ≫ v := by
    rw [P.action.act_mul, ← comp_lift_assoc, hp₀, reassoc_of% ha', hv.act, comp_lift_assoc,
      lift_fst_assoc, lift_snd, Category.assoc]
  have e₁ : lift (i₀' ≫ m₀ ≫ s₀) ((m ≫ a) * (i₁' ≫ p₁)) ≫ P.act = i₁' ≫ s₁' ≫ v := by
    rw [P.action.act_mul, ← hp₁, comp_lift_assoc, reassoc_of% hm₁, ha, reassoc_of% hm₀,
      comp_lift_assoc]
  refine (existsUnique_translation P _ _ ?_).unique e₀ e₁
  rw [← e₀, Category.assoc _ P.act, lift_act_proj]

/-- **A map of torsors of `G` comes from torsors of `Q`** that lie in them if it takes sections of
these on two pieces to points of them. -/
theorem exists_isBaseChange_of_sections [Flat Q.hom] [LocallyOfFinitePresentation Q.hom]
    {j : Q ⟶ G} [IsMonHom j] {E : SchemeTorsor Q Y} {E' : SchemeTorsor Q Y'} {w : E.tot ⟶ P.tot}
    [Mono w] {w' : E'.tot ⟶ P'.tot} (hv : IsBaseChange P' P f v)
    (hw : E.act ≫ w = lift (fst E.tot Q ≫ w) (snd E.tot Q ≫ j) ≫ P.act) (hp : w ≫ P.proj = E.proj)
    (hw' : E'.act ≫ w' = lift (fst E'.tot Q ≫ w') (snd E'.tot Q ≫ j) ≫ P'.act)
    (hp' : w' ≫ P'.proj = E'.proj) {V₀ V₁ D : Over B} {i₀ : D ⟶ V₀} {i₁ : D ⟶ V₁}
    {j₀ : V₀ ⟶ Y'} {j₁ : V₁ ⟶ Y'} (hD : IsPullback i₀ i₁ j₀ j₁) (hV : IsOpenPair j₀ j₁)
    {e₀ : V₀ ⟶ E'.tot} {e₁ : V₁ ⟶ E'.tot} (he₀ : e₀ ≫ E'.proj = j₀) (he₁ : e₁ ≫ E'.proj = j₁)
    {a : D ⟶ Q} (ha : i₁ ≫ e₁ = lift (i₀ ≫ e₀) a ≫ E'.act) {z₀ : V₀ ⟶ E.tot} {z₁ : V₁ ⟶ E.tot}
    (hz₀ : z₀ ≫ w = e₀ ≫ w' ≫ v) (hz₁ : z₁ ≫ w = e₁ ≫ w' ≫ v) :
    ∃ u, IsBaseChange E' E f u ∧ u ≫ w = w' ≫ v := by
  have hv' : E'.act ≫ w' ≫ v = lift (fst E'.tot Q ≫ w' ≫ v) (snd E'.tot Q ≫ j) ≫ P.act := by
    rw [reassoc_of% hw', hv.act, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]
  have hx : i₁ ≫ e₁ ≫ w' ≫ v = lift (i₀ ≫ e₀ ≫ w' ≫ v) (a ≫ j) ≫ P.act := by
    rw [reassoc_of% ha, hv', comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc]
  obtain ⟨u, ⟨hu, hu₀, hu₁⟩, -⟩ := existsUnique_desc_sections E' hD hV he₀ he₁ ha E.action z₀ z₁ (by
    rw [← cancel_mono w, Category.assoc, hz₁, hx, Category.assoc, hw, comp_lift_assoc,
      lift_fst_assoc, lift_snd_assoc, Category.assoc, hz₀])
  have huw : u ≫ w = w' ≫ v := by
    refine (existsUnique_desc_sections E' hD hV he₀ he₁ ha (P.action.comap j) (e₀ ≫ w' ≫ v)
      (e₁ ≫ w' ≫ v) ?_).unique ⟨?_, ?_, ?_⟩ ⟨?_, rfl, rfl⟩
    · rw [GrpObj.RightAction.lift_comap, hx]
    · rw [GrpObj.RightAction.lift_comap, reassoc_of% hu, hw, comp_lift_assoc, lift_fst_assoc,
        lift_snd_assoc, Category.assoc]
    · rw [reassoc_of% hu₀, hz₀]
    · rw [reassoc_of% hu₁, hz₁]
    · rw [GrpObj.RightAction.lift_comap, hv']
  refine ⟨u, .of_equivariant ?_ hu, huw⟩
  rw [← hp, reassoc_of% huw, hv.isPullback.w, reassoc_of% hp']

end AlgebraicGeometry.SchemeTorsor
