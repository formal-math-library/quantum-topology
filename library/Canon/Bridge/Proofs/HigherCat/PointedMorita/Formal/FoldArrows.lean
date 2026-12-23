import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaCalculus
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaFold

/-!
# Arrows between folds by their arrows of homotopy categories

Arrows of totals of arrows between folds are determined by their ends and by the underlying
arrows of homotopy categories, and at one entry they are the arrows of totals of arrows.

## Main results

* `HigherCat.HoPoint.arrow_congr`
* `HigherCat.GammaFibred.arrow_hoFunctor_map`
* `HigherCat.GammaFibred.ofFold_congr_arrow`, `HigherCat.GammaFibred.ofArrow_congr_arrow`,
  `HigherCat.GammaFibred.ofArrow_eq_ofFold`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace HoPoint

variable {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z} {p q p' q' : HoPoint hZ}

/-- Identifications of the ends do not change the arrow. -/
theorem arrow_congr (hp : p' = p) (f : p ⟶ q) (hq : q = q') :
    arrow (eqToHom hp ≫ f ≫ eqToHom hq) = arrow f := by
  subst hp hq
  simp

/-- Identifications of the ends do not change the arrow of the image under a functor. -/
theorem arrow_map_congr {C : Type*} [Category C] (F : C ⥤ HoPoint hZ) {x y x' y' : C}
    (hx : x' = x) (f : x ⟶ y) (hy : y = y') :
    arrow (F.map (eqToHom hx ≫ f ≫ eqToHom hy)) = arrow (F.map f) := by
  subst hx hy
  simp

/-- An identification of the source does not change the arrow. -/
theorem arrow_eqToHom_comp (hp : p' = p) (f : p ⟶ q) : arrow (eqToHom hp ≫ f) = arrow f := by
  subst hp
  simp

/-- Morphisms with one arrow have equal sources. -/
theorem eq_of_arrow_eq_left {f : p ⟶ q} {g : p' ⟶ q'} (h : arrow f = arrow g) : p = p' := by
  obtain ⟨a⟩ := p
  obtain ⟨b⟩ := p'
  exact congrArg HoPoint.mk (congrArg Sigma.fst h)

/-- Morphisms with one arrow have equal targets. -/
theorem eq_of_arrow_eq_right {f : p ⟶ q} {g : p' ⟶ q'} (h : arrow f = arrow g) : q = q' := by
  obtain ⟨a⟩ := q
  obtain ⟨b⟩ := q'
  exact congrArg HoPoint.mk (congrArg (fun w : HoArrow Z => w.tgt) h)

end HoPoint

namespace GammaFibred

variable {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})} (hA : IsSegalDiagram A)

/-- The arrow of an image in the family of homotopy categories. -/
theorem arrow_hoFunctor_map {c d : SegalGamma × SimplexCategoryᵒᵖ} (f : c ⟶ d)
    {p q : (hoFunctor hA).obj c} (v : p ⟶ q) :
    HoPoint.arrow (((hoFunctor hA).map f).toFunctor.map v) =
      (HoPoint.arrow v).map ((A.map f.1).app c.2 ≫ (A.obj d.1).map f.2) :=
  HoPoint.arrow_map _ v

variable (hP : HasSegalEquivalences (hoFunctor hA)) {k l : ℕ} {n : SimplexCategoryᵒᵖ}

/-- Arrows of totals of arrows between folds of the same entries with one arrow are equal. -/
theorem ofFold_congr_arrow {z z' : (hoFunctor hA).obj ((k : SegalGamma), n)}
    {w w' : (hoFunctor hA).obj ((l : SegalGamma), n)} (v : Fam.fold z ⟶ Fam.fold w)
    (v' : Fam.fold z' ⟶ Fam.fold w') (hz : z = z') (hw : w = w')
    (h : HoPoint.arrow v = HoPoint.arrow v') : Mor.ofFold hP v = Mor.ofFold hP v' := by
  subst hz hw
  exact congrArg (Mor.ofFold hP) (HoPoint.arrow_injective h)

/-- Commutative squares of arrows between folds give commutative squares of arrows of totals. -/
theorem ofFold_comp_eq_comp {k' l' : ℕ} {x : (hoFunctor hA).obj ((k : SegalGamma), n)}
    {y : (hoFunctor hA).obj ((l : SegalGamma), n)} {x' : (hoFunctor hA).obj ((k' : SegalGamma), n)}
    {y' : (hoFunctor hA).obj ((l' : SegalGamma), n)} {f : Fam.fold x ⟶ Fam.fold y}
    {v : Fam.fold y ⟶ Fam.fold y'} {u : Fam.fold x ⟶ Fam.fold x'}
    {g : Fam.fold x' ⟶ Fam.fold y'} {F V U G : Mor hP n} (hF : F = Mor.ofFold hP f)
    (hV : V = Mor.ofFold hP v) (hU : U = Mor.ofFold hP u) (hG : G = Mor.ofFold hP g)
    (e : f ≫ v = u ≫ g) (h : F.tgt = V.src) (h' : U.tgt = G.src) :
    Mor.comp F V h = Mor.comp U G h' := by
  subst hF hV hU hG
  rw [← Mor.ofFold_comp, ← Mor.ofFold_comp, e]

/-- Arrows of totals of morphisms with one arrow are equal. -/
theorem ofArrow_congr_arrow {z z' w w' : (hoFunctor hA).obj ((k : SegalGamma), n)} (v : z ⟶ w)
    (v' : z' ⟶ w') (h : HoPoint.arrow v = HoPoint.arrow v') :
    Mor.ofArrow hP v = Mor.ofArrow hP v' := by
  obtain rfl : z = z' := HoPoint.eq_of_arrow_eq_left h
  obtain rfl : w = w' := HoPoint.eq_of_arrow_eq_right h
  exact congrArg (Mor.ofArrow hP) (HoPoint.arrow_injective h)

/-- At one entry the arrow of totals of an arrow is that of the arrow between the folds. -/
theorem ofArrow_eq_ofFold {z w : (hoFunctor hA).obj (((1 : ℕ) : SegalGamma), n)} (v : z ⟶ w)
    (v' : Fam.fold z ⟶ Fam.fold w) (h : HoPoint.arrow v' = HoPoint.arrow v) :
    Mor.ofArrow hP v = Mor.ofFold hP v' := by
  rw [← Mor.ofFold_ofArrow]
  refine congrArg (Mor.ofFold hP) (HoPoint.arrow_injective (Eq.trans ?_ h.symm))
  refine (arrow_hoFunctor_map hA _ v).trans ?_
  have e : SegalGamma.foldMorphism 1 = (𝟙 _ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) :=
    SegalGamma.hom_ext (by decide)
  simp [e, HoPoint.map_id_arrow_eq]

end GammaFibred

end HigherCat
