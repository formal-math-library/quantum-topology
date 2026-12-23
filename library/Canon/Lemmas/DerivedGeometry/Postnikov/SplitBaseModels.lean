import Canon.Lemmas.DerivedGeometry.MappingPrestack.FibreProductMaps
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitSquareZero

/-!
# The base of a square of the Postnikov tower, with its zero section, as a split extension

The base of the square at the stage `n` is `T ⊕ N[n + 2]`.  Under such an identification the zero
section and the retraction of the base are the section and the projection of the split extension.

## Main results

* `DerivedGeometry.exists_splitModel_base`
-/

universe u

open CategoryTheory DirectSum

noncomputable section

namespace DerivedGeometry

open DGQuotient SquareZeroIdeals

variable {k : Type u} [CommRing k]

/-- Maps agreeing on homogeneous elements are equal. -/
private theorem hom_ext_of_deg {X Y : CommDGAlgCat.{u} k} {f g : X ⟶ Y}
    (h : ∀ i, ∀ x ∈ X.obj.deg i, f.hom.toAlgHom x = g.hom.toAlgHom x) : f = g := by
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_))
  induction x using DirectSum.Decomposition.inductionOn X.obj.deg with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous i x => exact h i _ x.2

/-- The quotient of a stage by its augmentation is discrete. -/
private theorem eq_zero_of_mem_quotient {A : CommDGAlgCat.{u} k}
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (n : ℕ) {i : ℤ} (hi : i ≠ 0)
    {x : (commQuotient (postnikovSquareZero hA n).isDGIdeal_ann).obj.carrier}
    (hx : x ∈ (commQuotient (postnikovSquareZero hA n).isDGIdeal_ann).obj.deg i) : x = 0 := by
  obtain ⟨a, ha, rfl⟩ := exists_commQuotientMap_eq hx
  exact commQuotientMap_eq_zero_iff.2 (mem_ann_of_ne_zero hA hi ha)

/-- In degree zero the base of a square is its zero section. -/
private theorem bottom_baseRetraction_apply {A : CommDGAlgCat.{u} k}
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (n : ℕ) {x : (postnikovSquareZero hA n).base.obj.carrier}
    (hx : x ∈ (postnikovSquareZero hA n).base.obj.deg 0) :
    (postnikovSquareZero hA n).bottom.hom.toAlgHom
      ((postnikovSquareZero hA n).baseRetraction.hom.toAlgHom x) = x := by
  obtain ⟨c, hc, rfl⟩ :=
    exists_commQuotientMap_eq (h := (postnikovSquareZero hA n).isDGIdeal_coverAnn) hx
  have hb : ((postnikovSquareZero hA n).coverVal c).snd = 0 :=
    eq_zero_of_connective (postnikov_connective hA (n + 1)) (by omega) hc.2
  exact congrArg (commQuotientMap (postnikovSquareZero hA n).isDGIdeal_coverAnn).hom.toAlgHom
    ((postnikovSquareZero hA n).cover_ext rfl hb.symm)

variable (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
  [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]

/-- In degree zero a split extension is its section. -/
private theorem splitSection_commQuotientMap_apply {m : ℤ} (hm : m ≠ 0)
    {x : (squareZeroShift k T N m).obj.carrier} (hx : x ∈ (squareZeroShift k T N m).obj.deg 0) :
    (splitSection k T N m).hom.toAlgHom
      ((commQuotientMap (splitSquareZero k T N m).isDGIdeal_ann).hom.toAlgHom x) = x := by
  refine (desc_commQuotientMap _ _ _).trans ((squareZeroShiftBase_apply k T N m x).trans ?_)
  refine TrivSqZeroExt.ext (TrivSqZeroExt.fst_inl N _) ?_
  exact (TrivSqZeroExt.snd_inl N _).trans (hx.2 (Ne.symm hm)).symm

/-- **The base as a split extension with its section and projection.** -/
theorem exists_splitModel_base {A : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥) (n : ℕ) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra k T) (N : Type u) (_ : AddCommGroup N)
      (_ : Module k N) (_ : Module T N) (_ : Module Tᵐᵒᵖ N) (_ : IsCentralScalar T N)
      (_ : IsScalarTower k T N)
      (g : squareZeroShift k T N ((n : ℤ) + 2) ≅ (postnikovSquareZero hA n).base)
      (j : commQuotient (splitSquareZero k T N ((n : ℤ) + 2)).isDGIdeal_ann ≅
        commQuotient (postnikovSquareZero hA n).isDGIdeal_ann),
      splitSection k T N ((n : ℤ) + 2) = j.hom ≫ (postnikovSquareZero hA n).bottom ≫ g.inv ∧
        commQuotientMap (splitSquareZero k T N ((n : ℤ) + 2)).isDGIdeal_ann =
          g.hom ≫ (postnikovSquareZero hA n).baseRetraction ≫ j.inv := by
  obtain ⟨T, i₁, i₂, N, i₃, i₄, i₅, i₆, i₇, i₈, g, hg⟩ := exists_squareZeroShift_bijective_base hA n
  have := isIso_of_bijective_toAlgHom g hg
  generalize hj' : splitSection k T N ((n : ℤ) + 2) ≫ g ≫
    (postnikovSquareZero hA n).baseRetraction = j
  have hj : commQuotientMap (splitSquareZero k T N ((n : ℤ) + 2)).isDGIdeal_ann ≫ j =
      g ≫ (postnikovSquareZero hA n).baseRetraction := by
    refine hom_ext_of_deg fun i x hx => ?_
    by_cases hi : i = 0
    · subst hi hj'
      exact congrArg (g ≫ (postnikovSquareZero hA n).baseRetraction).hom.toAlgHom
        (splitSection_commQuotientMap_apply T N (by omega) hx)
    · exact (eq_zero_of_mem_quotient hA n hi
        ((commQuotientMap _ ≫ j).hom.map_mem hx)).trans
        (eq_zero_of_mem_quotient hA n hi ((g ≫ _).hom.map_mem hx)).symm
  have hs : j ≫ (postnikovSquareZero hA n).bottom = splitSection k T N ((n : ℤ) + 2) ≫ g := by
    refine hom_ext_of_deg fun i q hq => ?_
    by_cases hi : i = 0
    · subst hi hj'
      exact bottom_baseRetraction_apply hA n ((splitSection k T N _ ≫ g).hom.map_mem hq)
    · rw [(Submodule.eq_bot_iff _).1 (splitSquareZero_quotient_discrete k T N _ i hi) q hq,
        map_zero, map_zero]
  have h₁ : j ≫ (postnikovSquareZero hA n).bottom ≫ inv g ≫
      commQuotientMap (splitSquareZero k T N ((n : ℤ) + 2)).isDGIdeal_ann = 𝟙 _ := by
    rw [← Category.assoc, hs, Category.assoc, IsIso.hom_inv_id_assoc,
      splitSection_commQuotientMap]
  have h₂ : ((postnikovSquareZero hA n).bottom ≫ inv g ≫
      commQuotientMap (splitSquareZero k T N ((n : ℤ) + 2)).isDGIdeal_ann) ≫ j = 𝟙 _ := by
    simp only [Category.assoc, hj, IsIso.inv_hom_id_assoc, bottom_baseRetraction]
  refine ⟨T, i₁, i₂, N, i₃, i₄, i₅, i₆, i₇, i₈, asIso g, ⟨j, _, h₁, h₂⟩, ?_, ?_⟩
  · show splitSection k T N _ = j ≫ (postnikovSquareZero hA n).bottom ≫ inv g
    rw [← Category.assoc, hs, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · show _ = g ≫ (postnikovSquareZero hA n).baseRetraction ≫ _
    rw [← Category.assoc, ← hj, Category.assoc, h₁, Category.comp_id]

end DerivedGeometry

end
