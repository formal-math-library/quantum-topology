import Canon.Bordism.Higher.BordFrGamma
import Canon.Lemmas.AdditionalLemmas.FramedCurves.Cells
import Canon.Lemmas.HigherCat.DiscretePullback

/-!
# Zigzags of framed curves and duals

A symmetric monoidal category of framed bordisms of dimension one has duals once every framed object
is the common cup of two zigzags of framed curves.

## Main results

* `AdditionalLemmas.FramedCurves.exists_nonempty_iso`: all objects are equivalent to framed manifolds.
* `AdditionalLemmas.FramedCurves.hasDuals_of_isZigzag`: zigzags give duals.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord NUpleSimplicialSpace CobordismLow

noncomputable section

namespace AdditionalLemmas.FramedCurves

/-- The framed bordisms, mapped to their lift to the same universe. -/
def liftUnit : PBordFrGamma 1 1 ⟶
    PBordFrGamma 1 1 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} where
  app _ := { app := fun _ => { app := fun _ => ↾ULift.up } }

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
  {k : PBordFrGamma 1 1 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B}

/-- Every object of a category of framed bordisms is equivalent to a framed manifold. -/
theorem exists_nonempty_iso (hk : IsFramedBordismCategory k) (z : (B.obj (1 : ℕ)).Obj) :
    ∃ x : NUpleSimplicialSpace.Obj ((PBordFrGamma 1 1).obj (1 : ℕ)),
      Nonempty (hoCat.mk (objMap ((liftUnit ≫ k).app (1 : ℕ)) x) ≅ hoCat.mk z) := by
  obtain ⟨P, j, i, rfl, hj, hi⟩ := hk
  obtain ⟨p, hp⟩ := (hi (1 : ℕ)).2.2.1 z
  obtain ⟨c, hc⟩ := (IsWeakEquivalence.bijective_mapπ₀ (hj (1 : ℕ) (op (zeroIndex 1)))).2
    (SSet.π₀.mk p)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨e⟩ := nonempty_hoCat_iso_of_π₀_mk_eq (X := P.obj (1 : ℕ)) hc
  obtain ⟨e'⟩ := DualLink.nonempty_iso_of_isEquivalentObj hp
  exact ⟨x.down, ⟨(hoCat.map (i.app (1 : ℕ))).mapIso e ≪≫ e'⟩⟩

/-- A symmetric monoidal category of framed bordisms of dimension one has duals if every framed
object is, up to paths, the second of four places at which two zigzags have their common cup. -/
theorem hasDuals_of_isZigzag (hk : IsFramedBordismCategory k) (hB : IsSymmetricMonoidal B)
    (h : ∀ x : FrTuple 1 0 0, ∃ (w : FrTuple 4 0 0) (f g f' g' : FrTuple 2 1 0),
      SSet.π₀.mk (X := ((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op (zeroIndex 1))) x =
        SSet.π₀.mk (X := ((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op (zeroIndex 1)))
          (w.gamma (SegalGamma.segalMorphism 4 1).hom.toFun) ∧
      AdditionalLemmas.IsZigzag (PBordFrGamma 1 1) (cell w) (SegalGamma.ofFun ![1, 2, 2, 0])
        (SegalGamma.ofFun ![1, 1, 2, 0]) 0 (cell f) (cell g) ∧
      AdditionalLemmas.IsZigzag (PBordFrGamma 1 1) (cell w) (SegalGamma.ofFun ![0, 1, 1, 2])
        (SegalGamma.ofFun ![0, 1, 2, 2]) 1 (cell f') (cell g') ∧
      f.gamma (SegalGamma.segalMorphism 2 1).hom.toFun =
        f'.gamma (SegalGamma.segalMorphism 2 0).hom.toFun) :
    HasDuals B := by
  refine AdditionalLemmas.hasDuals_of_isZigzag (liftUnit ≫ k) hB fun z => ?_
  obtain ⟨x, ⟨i⟩⟩ := exists_nonempty_iso hk z
  obtain ⟨w, f, g, f', g', hx, hfg, hfg', hcup⟩ := h x
  obtain ⟨e⟩ := nonempty_hoCat_iso_of_π₀_mk_eq (n := 0) (X := (PBordFrGamma 1 1).obj (1 : ℕ)) hx
  refine ⟨w.gamma (SegalGamma.segalMorphism 4 1).hom.toFun, cell w, cell f, cell g, cell f',
    cell g', ⟨(hoCat.map ((liftUnit ≫ k).app (1 : ℕ))).mapIso e.symm ≪≫ i⟩, ?_, hfg, hfg', ?_⟩
  · rw [push_cell]
    exact objZero_eq_cell _
  · rw [push_cell, push_cell, hcup]

end AdditionalLemmas.FramedCurves
