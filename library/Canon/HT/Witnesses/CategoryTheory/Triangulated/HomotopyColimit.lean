import Canon.CategoryTheory.Triangulated.HomotopyColimit
import Canon.CategoryTheory.Triangulated.HomotopyColimit.Sanity

namespace HT.Witnesses.CategoryTheory.Triangulated.HomotopyColimit

open _root_.CategoryTheory _root_.CategoryTheory.Limits

/-- The quotient functor `C(Ab) ⥤ K(Ab)` from cochain complexes of abelian groups. -/
noncomputable abbrev quot :=
  HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)

/-- Homotopies on the summands of a coproduct of complexes assemble, degreewise, into a homotopy
on the coproduct. -/
noncomputable def homotopyOfSummands {J : Type} (X : J → CochainComplex AddCommGrpCat.{0} ℤ)
    {Y : CochainComplex AddCommGrpCat.{0} ℤ} (m₁ m₂ : ∐ X ⟶ Y)
    (h : ∀ j, Homotopy (Sigma.ι X j ≫ m₁) (Sigma.ι X j ≫ m₂)) : Homotopy m₁ m₂ := by
  let c := colimit.cocone (Discrete.functor X)
  have hi : ∀ p, IsColimit ((HomologicalComplex.eval _ _ p).mapCocone c) :=
    fun p => isColimitOfPreserves _ (colimit.isColimit _)
  let s : ∀ p q, Cocone (Discrete.functor X ⋙ HomologicalComplex.eval _ _ p) := fun p q =>
    { pt := Y.X q
      ι := Discrete.natTrans fun j => (h j.as).hom p q }
  let H : ∀ p q, (∐ X).X p ⟶ Y.X q := fun p q => (hi p).desc (s p q)
  have e : ∀ j, (fun a b => (Sigma.ι X j).f a ≫ H a b) = (h j).hom :=
    fun j => funext fun a => funext fun b => (hi a).fac (s a b) ⟨j⟩
  exact
  { hom := H
    zero := fun p q hpq => (hi p).hom_ext fun ⟨j⟩ =>
      ((hi p).fac (s p q) ⟨j⟩).trans (((h j).zero p q hpq).trans comp_zero.symm)
    comm := fun p => (hi p).hom_ext fun ⟨j⟩ => by
      change (Sigma.ι X j).f p ≫ _ = (Sigma.ι X j).f p ≫ _
      rw [Preadditive.comp_add, Preadditive.comp_add, ← dNext_comp_left, ← prevD_comp_left,
        e j, ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f]
      exact (h j).comm p }

/-- The quotient functor `C(Ab) ⥤ K(Ab)` takes a coproduct of complexes to a coproduct: a map out
of the sum is determined up to homotopy by its restrictions (`homotopyOfSummands`). -/
noncomputable def isColimitQuotientMapCocone {J : Type}
    (X : J → CochainComplex AddCommGrpCat.{0} ℤ) :
    IsColimit (quot.mapCocone (colimit.cocone (Discrete.functor X))) where
  desc t := quot.map (Sigma.desc fun j => quot.preimage (t.ι.app ⟨j⟩))
  fac t := fun ⟨j⟩ => by
    change quot.map (Sigma.ι X j) ≫ quot.map _ = _
    rw [← quot.map_comp, Sigma.ι_desc]
    exact quot.map_preimage _
  uniq t m hm := by
    obtain ⟨m', rfl⟩ := quot.map_surjective m
    exact HomotopyCategory.eq_of_homotopy _ _ (homotopyOfSummands X _ _ fun j =>
      HomotopyCategory.homotopyOfEq _ _ (by
        refine (quot.map_comp _ _).trans ?_
        rw [Sigma.ι_desc]
        exact (hm ⟨j⟩).trans (quot.map_preimage _).symm))

/-- The abelian group `ℤ`, as a cochain complex concentrated in degree `0`. -/
noncomputable abbrev intComplex : CochainComplex AddCommGrpCat.{0} ℤ :=
  (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).obj (AddCommGrpCat.of ℤ)

/-- The constant sequence `n ↦ ℤ` (in degree `0`) in `K(Ab)`. -/
noncomputable abbrev telescopeObj : ℕ → HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ) :=
  fun _ => quot.obj intComplex

/-- Multiplication by `2`, the maps of the telescope `ℤ --2--> ℤ --2--> ⋯` in `K(Ab)`. -/
noncomputable def twoMap (n : ℕ) : telescopeObj n ⟶ telescopeObj (n + 1) :=
  (2 : ℤ) • 𝟙 (quot.obj intComplex)

/-- The sum `∐ₙ ℤ` of the telescope exists in `K(Ab)`. -/
noncomputable instance hasCoproduct_telescopeObj : HasCoproduct telescopeObj :=
  haveI : HasColimit (Discrete.functor (fun _ : ℕ => intComplex) ⋙ quot) :=
    ⟨⟨⟨_, isColimitQuotientMapCocone _⟩⟩⟩
  hasColimit_of_iso (F := Discrete.functor (fun _ : ℕ => intComplex) ⋙ quot)
    (Discrete.natIso fun _ => Iso.refl _)

/-- The homotopy colimit `ℤ[1/2]` of `ℤ --2--> ℤ --2--> ⋯` in `K(Ab)` (chosen cone of `1 - 2`). -/
noncomputable def telescopeHocolim : HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ) :=
  (exists_isHomotopyColimit twoMap).choose

/-- The canonical maps `ℤ ⟶ hocolim` of the telescope. -/
noncomputable def telescopeHocolimι : ∀ n, telescopeObj n ⟶ telescopeHocolim :=
  (exists_isHomotopyColimit twoMap).choose_spec.choose

/-- `telescopeHocolim` is a homotopy colimit of the telescope. -/
theorem isHomotopyColimit_telescope :
    Pretriangulated.IsHomotopyColimit twoMap telescopeHocolimι :=
  (exists_isHomotopyColimit twoMap).choose_spec.choose_spec

/-- Inhabitant: the homotopy colimit of `ℤ --2--> ℤ --2--> ⋯` in the homotopy category `K(Ab)`
of cochain complexes of abelian groups is a weak colimit of the telescope (Schwede, *Symmetric
spectra*, Chapter II, Remark 5.9: homotopy colimits are weak colimits).
Catalogue: ht-def-weak-colimit. -/
theorem isWeakSequentialColimit_telescope :
    IsWeakSequentialColimit twoMap telescopeHocolimι :=
  IsHomotopyColimit.isWeakSequentialColimit twoMap isHomotopyColimit_telescope

end HT.Witnesses.CategoryTheory.Triangulated.HomotopyColimit

