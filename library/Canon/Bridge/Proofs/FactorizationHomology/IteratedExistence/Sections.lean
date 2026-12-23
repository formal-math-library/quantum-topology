import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.BoxGrid
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Descent
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.RestrictionAdditivity

/-!
# Sections on grids of boxes and iterated algebras

A section on grids of boxes that inverts the arrows over inert maps is the pullback of an
iterated algebra, which its restriction to small grids determines.

## Main results

* `FactorizationHomology.Iterated.exists_algebra_of_section`
* `FactorizationHomology.Iterated.isEquivalentTo_of_smallGrid`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open Canon (MultiSimplex SegalGamma NerveSection SymmetricMonoidalQuasicategory EnAlgebra
  SmallGrid)
open Canon.DiscAlgebra (labelledSection isEquivalentTo_of_labelledSection)

universe u

namespace FactorizationHomology.Iterated

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

/-- The pointed sets of boxes of grids. -/
noncomputable abbrev boxCells (n : ℕ) : BoxGrid n ⥤ SegalGamma :=
  BoxGrid.toBase n ⋙ SegalGamma.ofSimplices n

/-- Every map of multi-simplices lifts to grids. -/
theorem BoxGrid.exists_lift {b b' : (MultiSimplex n)ᵒᵖ} (g : b ⟶ b') :
    ∃ (X Y : BoxGrid n) (f : X ⟶ Y) (hX : (BoxGrid.toBase n).obj X = b)
      (hY : (BoxGrid.toBase n).obj Y = b'),
      (BoxGrid.toBase n).map f = eqToHom hX ≫ g ≫ eqToHom hY.symm := by
  obtain ⟨z, hz⟩ := BoxGrid.exists_isGrid b.unop
  let X := BoxGrid.ofEnds z hz
  obtain ⟨z', hz', hc⟩ := BoxGrid.exists_isGrid_contains X (b := b'.unop) g.unop
  exact ⟨X, BoxGrid.ofEnds z' hz', ⟨g.unop, hc⟩, rfl, rfl,
    ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- An identification is inert. -/
theorem isInert_eqToHom {a b : MultiSimplex n} (h : a = b) : MultiSimplex.IsInert (eqToHom h) := by
  subst h
  intro i j
  rfl

/-- A section on grids of boxes that inverts the arrows over inert maps is equivalent to the
pullback of an iterated algebra. -/
theorem exists_algebra_of_section {s : NerveSection (nerveMap (boxCells n)) S.diagram}
    (hs : ∀ {X Y : BoxGrid n} (f : X ⟶ Y), MultiSimplex.IsInert f.1 →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.arrowValue f))) :
    ∃ A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1)),
      s.IsEquivalentTo fun {_} x ↦
        ((labelledSection A.1).pullback (nerveMap (BoxGrid.toBase n))).app x := by
  have hfib : ∀ e : ComposableArrows (BoxGrid n) 1, BoxGrid.fibreClass n e.hom →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e)) := fun e he ↦ by
    obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨h, hf⟩ : ∃ h : (BoxGrid.toBase n).obj X = (BoxGrid.toBase n).obj Y,
      (BoxGrid.toBase n).map f = eqToHom h := he
    have h' : f.1 = eqToHom (congrArg unop h).symm :=
      (congrArg Quiver.Hom.unop hf).trans (eqToHom_unop h)
    exact hs f (h' ▸ isInert_eqToHom _)
  obtain ⟨a, ha, hedge⟩ := NerveSection.exists_descent (G := SegalGamma.ofSimplices n)
    (fun i ↦ S.isQuasicategory i) (BoxGrid.isVerticalData_toBase n) hfib
  let t : NerveSection (nerveMap (𝟭 (MultiSimplex n)ᵒᵖ))
      ((S.gridDiagram n).obj (SegalGamma.mk 1)) :=
    (NerveSection.toComp (q := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ))
      (G₀ := SegalGamma.ofSimplices n) a).push (inv (S.oneLabel n))
  have ht : labelledSection t = a := NerveSection.ext (funext fun m ↦ funext fun x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app (IsIso.inv_hom_id (S.oneLabel n)) _) m) (a.app x))
  have hin : t.PreservesCocartesian (MultiSimplex.inert n) := fun e _ he ↦ by
    obtain ⟨b, b', g, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨X, Y, f, hX, hY, hf⟩ := BoxGrid.exists_lift g
    subst hX hY
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf
    subst hf
    exact SSet.isEquivalenceEdge_mk'_app (hedge f (hs f he)) ((inv (S.oneLabel n)).app _)
  exact ⟨⟨t, hin⟩, ht ▸ ha⟩

/-- A small grid as a grid of boxes, a box of half side `side` around each centre. -/
noncomputable def ofSmallGrid (hn : 0 < n) (X : SmallGrid n) : BoxGrid n where
  index := X.index
  lo i e := X.coord i e - X.side
  hi i e := X.coord i e + X.side
  lo_gt i e := by
    have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    have h₂ : 1 / (n + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith [neg_abs_le (X.coord i e), X.small i e, X.side_pos]
  lo_lt_hi i e := by linarith [X.side_pos]
  hi_lt i e := by
    have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    have h₂ : 1 / (n + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith [le_abs_self (X.coord i e), X.small i e, X.side_pos]
  gap i e e' h := by
    have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    nlinarith [X.spaced i e e' h, X.side_pos]

/-- Small grids as grids of boxes, functorially. -/
noncomputable def smallToBox (hn : 0 < n) : SmallGrid n ⥤ BoxGrid n where
  obj := ofSmallGrid hn
  map {X Y} f := ⟨f.1, fun i e γ h ↦ by
    have h₁ : |X.coord i e - Y.coord i γ| + X.side ≤ Y.side := f.2.2 i e γ h
    have h₂ := abs_le.1 (show |X.coord i e - Y.coord i γ| ≤ Y.side - X.side by linarith)
    show Y.coord i γ - Y.side ≤ X.coord i e - X.side ∧ X.coord i e + X.side ≤ Y.coord i γ + Y.side
    constructor <;> linarith [h₂.1, h₂.2]⟩

/-- Equivalence on small grids of sections pulled back from multi-simplices gives it on them. -/
theorem isEquivalentTo_of_smallGrid
    {a a' : NerveSection (nerveMap (SegalGamma.ofSimplices n)) S.diagram}
    (h : (a.pullback (nerveMap (SmallGrid.toBase n))).IsEquivalentTo fun {_} x ↦
      (a'.pullback (nerveMap (SmallGrid.toBase n))).app x) :
    a.IsEquivalentTo fun {_} x ↦ a'.app x :=
  NerveSection.isEquivalentTo_of_pullback (SmallGrid.toBase n) (fun i ↦ S.isQuasicategory i)
    (SmallGrid.toBase_surjective n) SmallGrid.isWeakEquivalence_nerve_structuredArrow_toOver h

/-- A section on grids of boxes that is the pullback of some section on multi-simplices is the
pullback of any other with which it agrees on small grids. -/
theorem isEquivalentTo_pullback_of_smallGrid (hn : 0 < n)
    {s : NerveSection (nerveMap (boxCells n)) S.diagram}
    {a a' : NerveSection (nerveMap (SegalGamma.ofSimplices n)) S.diagram}
    {b₀ b : NerveSection (nerveMap (boxCells n)) S.diagram}
    (hb₀ : ∀ {m} (x : (nerve (BoxGrid n)).obj m),
      b₀.app x = a.app ((nerveMap (BoxGrid.toBase n)).app m x))
    (hb : ∀ {m} (x : (nerve (BoxGrid n)).obj m),
      b.app x = a'.app ((nerveMap (BoxGrid.toBase n)).app m x))
    (hs : s.IsEquivalentTo b₀.app)
    (h : (s.pullback (nerveMap (smallToBox hn))).IsEquivalentTo
      fun {_} x ↦ (b.pullback (nerveMap (smallToBox hn))).app x) :
    s.IsEquivalentTo b.app := by
  have hF := fun i ↦ S.isQuasicategory i
  have h' : (s.pullback (nerveMap (smallToBox hn))).IsEquivalentTo
      (b₀.pullback (nerveMap (smallToBox hn))).app := hs.pullback (nerveMap (smallToBox hn))
  have hsm := (h'.symm hF).trans hF (t := s.pullback (nerveMap (smallToBox hn))) h
  let p := SmallGrid.toBase n
  let c₀ : NerveSection (nerveMap (p ⋙ SegalGamma.ofSimplices n)) S.diagram :=
    a.pullback (nerveMap p)
  let c₁ : NerveSection (nerveMap (p ⋙ SegalGamma.ofSimplices n)) S.diagram :=
    a'.pullback (nerveMap p)
  have hc : c₀.IsEquivalentTo c₁.app := by
    obtain ⟨K, k₀, k₁, hK⟩ := hsm
    exact ⟨K, fun x ↦ (k₀ x).trans (hb₀ _), fun x ↦ (k₁ x).trans (hb _), hK⟩
  have haa := (isEquivalentTo_of_smallGrid (S := S) hc).pullback (nerveMap (BoxGrid.toBase n))
  obtain ⟨K, k₀, k₁, hK⟩ := haa
  exact hs.trans hF ⟨K, fun x ↦ (k₀ x).trans (hb₀ x).symm, fun x ↦ (k₁ x).trans (hb x).symm, hK⟩

end FactorizationHomology.Iterated
