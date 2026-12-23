/-
Base changes of torsors as maps.
-/
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Gluing
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant

/-!
# Maps of torsors over maps of their bases

Base changes of torsors factor uniquely through one another, and out of a torsor glued from two
pieces they are given by their restrictions to the pieces.

## Main results

* `BeilinsonDrinfeldGrassmannian.IsBaseChange.exists_lift`, `IsBaseChange.eq_of_comp_eq`: unique
  factorisation.
* `BeilinsonDrinfeldGrassmannian.IsBaseChange.existsUnique_desc`: base changes glue.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry
open scoped MonObj

namespace BeilinsonDrinfeldGrassmannian

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' Y'' V₁ V₂ D : Over B}

/-- An equivariant map of torsors over a map of their bases is a base change. -/
theorem IsBaseChange.of_equivariant {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {f : Y' ⟶ Y}
    {q : Q.tot ⟶ P.tot} (hq : q ≫ P.proj = Q.proj ≫ f)
    (ha : Q.act ≫ q = lift (fst _ _ ≫ q) (snd _ _) ≫ P.act) : IsBaseChange Q P f q :=
  ⟨SchemeTorsor.isPullback_of_equivariant q hq ha, ha⟩

/-- A map of torsors on one base is a base change. -/
theorem isBaseChange_hom {P Q : SchemeTorsor G Y} (φ : P ⟶ Q) :
    IsBaseChange P Q (𝟙 Y) φ.hom :=
  .of_equivariant (by rw [φ.hom_proj, Category.comp_id]) φ.act_hom

/-- A base change over a composite factors through the base change over the second map. -/
theorem IsBaseChange.exists_lift {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'}
    {R : SchemeTorsor G Y''} {f : Y' ⟶ Y} {f' : Y'' ⟶ Y} {q : Q.tot ⟶ P.tot} {r : R.tot ⟶ P.tot}
    (h : IsBaseChange Q P f q) (h' : IsBaseChange R P f' r) (g : Y'' ⟶ Y') (w : g ≫ f = f') :
    ∃ a : R.tot ⟶ Q.tot, IsBaseChange R Q g a ∧ a ≫ q = r := by
  have hw : r ≫ P.proj = (R.proj ≫ g) ≫ f := by rw [h'.isPullback.w, Category.assoc, w]
  refine ⟨h.isPullback.lift r (R.proj ≫ g) hw,
    .of_equivariant (IsPullback.lift_snd _ _ _ _) (h.isPullback.hom_ext ?_ ?_),
    IsPullback.lift_fst _ _ _ _⟩
  · simp only [Category.assoc, IsPullback.lift_fst, h.act, h'.act, comp_lift_assoc,
      lift_fst_assoc, lift_snd]
  · simp only [Category.assoc, IsPullback.lift_snd, Q.act_proj, lift_fst_assoc,
      reassoc_of% R.act_proj]

/-- Base changes over one map into the source of a base change agree when their composites do. -/
theorem IsBaseChange.eq_of_comp_eq {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'}
    {R : SchemeTorsor G Y''} {f : Y' ⟶ Y} {g : Y'' ⟶ Y'} {q : Q.tot ⟶ P.tot}
    {a a' : R.tot ⟶ Q.tot} (h : IsBaseChange Q P f q) (ha : IsBaseChange R Q g a)
    (ha' : IsBaseChange R Q g a') (e : a ≫ q = a' ≫ q) : a = a' :=
  h.isPullback.hom_ext e (ha.isPullback.w.trans ha'.isPullback.w.symm)

/-- **Base changes out of a torsor glue along an open pair of its base.** -/
theorem IsBaseChange.existsUnique_desc {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'}
    {g : Y ⟶ Y'} {P₁ : SchemeTorsor G V₁} {P₂ : SchemeTorsor G V₂} {R : SchemeTorsor G D}
    {j₁ : V₁ ⟶ Y} {j₂ : V₂ ⟶ Y} {i₁ : D ⟶ V₁} {i₂ : D ⟶ V₂} {q₁ : P₁.tot ⟶ P.tot}
    {q₂ : P₂.tot ⟶ P.tot} {a : R.tot ⟶ P₁.tot} {b : R.tot ⟶ P₂.tot}
    (h₁ : IsBaseChange P₁ P j₁ q₁) (h₂ : IsBaseChange P₂ P j₂ q₂)
    (ha : IsBaseChange R P₁ i₁ a) (hb : IsBaseChange R P₂ i₂ b) (hD : IsPullback i₁ i₂ j₁ j₂)
    (w : a ≫ q₁ = b ≫ q₂) (hV : IsOpenPair j₁ j₂) {f₁ : P₁.tot ⟶ Q.tot} {f₂ : P₂.tot ⟶ Q.tot}
    (hf₁ : IsBaseChange P₁ Q (j₁ ≫ g) f₁) (hf₂ : IsBaseChange P₂ Q (j₂ ≫ g) f₂)
    (wf : a ≫ f₁ = b ≫ f₂) :
    ∃! u : P.tot ⟶ Q.tot, IsBaseChange P Q g u ∧ q₁ ≫ u = f₁ ∧ q₂ ≫ u = f₂ := by
  obtain ⟨f₁', hf₁', e₁⟩ := (isBaseChange_pullbackFst Q g).exists_lift hf₁ j₁ rfl
  obtain ⟨f₂', hf₂', e₂⟩ := (isBaseChange_pullbackFst Q g).exists_lift hf₂ j₂ rfl
  have wf' : a ≫ f₁' = b ≫ f₂' := by
    refine (isBaseChange_pullbackFst Q g).eq_of_comp_eq (ha.comp hf₁') ?_ ?_
    · rw [hD.w]
      exact hb.comp hf₂'
    · rw [Category.assoc, e₁, Category.assoc, e₂, wf]
  obtain ⟨φ, hφ₁, hφ₂⟩ := IsBaseChange.exists_hom h₁ h₂ ha hb hD w hV f₁' f₂'
    hf₁'.isPullback.w hf₂'.isPullback.w hf₁'.act hf₂'.act wf'
  refine ⟨φ.hom ≫ Q.pullbackFst g, ⟨?_, ?_, ?_⟩, ?_⟩
  · have := (isBaseChange_hom φ).comp (isBaseChange_pullbackFst Q g)
    rwa [Category.id_comp] at this
  · rw [← Category.assoc, hφ₁, e₁]
  · rw [← Category.assoc, hφ₂, e₂]
  · rintro u ⟨-, hu₁, hu₂⟩
    refine (h₁.isOpenPair h₂ hV).hom_ext ?_ ?_
    · rw [hu₁, ← Category.assoc, hφ₁, e₁]
    · rw [hu₂, ← Category.assoc, hφ₂, e₂]

end BeilinsonDrinfeldGrassmannian
