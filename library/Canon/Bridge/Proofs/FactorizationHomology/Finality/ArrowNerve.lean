import Canon.Bridge.Proofs.FactorizationHomology.Finality.LandingChains

/-!
# Recognising the simplex of a chain of arrows

A simplex of the slice whose maps to the last vertex are the arrows of a chain is the simplex of
the chain, as the arrows cancel.  A chain of composable maps gives such a simplex.

## Main results

* `SSet.coneSlice.eq_arrowChain`
* `SSet.coneSlice.value_ofNerve`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite CoherentNerve
open CategoryTheory.SimplicialNerve.HornFilling (pt le_of_chain mkChain concat)

universe w v

noncomputable section

namespace SSet.coneSlice

variable {C : Type w} [Category.{v} C] [SimplicialCategory C] {m L : SimplexCategoryᵒᵖ}

/-- The values of the simplex of a chain of composable maps are constant at its maps. -/
theorem value_ofNerve (c : (CategoryTheory.nerve C).obj m) {a b : Fin (m.unop.len + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a b L) :
    value ((ofNerve C).app m c) p =
      constSimplex ((show ComposableArrows C m.unop.len from c).map (homOfLE (le_of_chain p))) L :=
  rfl

/-- The constant chain on the path with two vertices. -/
def edgeChain {n : ℕ} {a b : Fin (n + 1)} (h : a ≤ b) (L : SimplexCategoryᵒᵖ) :
    SimplicialNerve.HornFilling.Chain.{v} a b L :=
  mkChain (fun _ ↦ edgePath (ULift.up a) (ULift.up b) h) fun _ _ _ ↦ subset_rfl

variable {y : (SimplicialNerve C) _⦋0⦌} {G : Fin (m.unop.len + 1) → Arrow (point y)}

theorem arrowChain_obj (hG : IsArrowChain G) (a : Fin (m.unop.len + 1)) :
    (arrowChain G hG).1.obj (pt a.castSucc) = (G a).obj :=
  obj_eq_of_heq (G a) (base_obj_of_eq_last _
      ((overVertex.collapseExtend_castSucc _ a).trans (if_neg (by simp [oneTime]))))
    (chainCorner_moved ((overVertex.collapseExtend_castSucc _ a).trans
      (if_neg (by simp [oneTime]))))

/-- The maps of the simplex of a chain to the last vertex are the arrows. -/
theorem leg_arrowChain (hG : IsArrowChain G) (a : Fin (m.unop.len + 1))
    (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc (Fin.last (m.unop.len + 1)) L) :
    leg (arrowChain G hG) p ≍ constSimplex (G a).hom L := by
  let σ₀ : (overVertex y).obj m :=
    (overVertex y).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (overVertex.idVertex y)
  have hl := lifts_chainCorner hG (factorsChain_oneTime G σ₀)
  have hc : collapseAt (stdSimplex.objEquiv (oneTime.{max w v} m)) a.castSucc = Fin.last _ :=
    (overVertex.collapseExtend_castSucc _ a).trans (if_neg (by simp [oneTime]))
  have hlast : collapseAt (stdSimplex.objEquiv (oneTime.{max w v} m)) (Fin.last _) = Fin.last _ :=
    overVertex.collapseExtend_last _
  refine (leg_heq _ p).trans ?_
  have key : ∀ {A B : C} (hA : A = point y) (hB : B = point y) {D : Arrow A} {D' : Arrow B}
      {E : Arrow (point y)} (_ : D ≍ E) (_ : D' = Arrow.refl B)
      (u : (SimplicialCategory.sHom A B).obj L) (_ : u ≍ sId A L)
      (f : (SimplicialCategory.sHom D.obj D'.obj).obj L),
      sComp f (constSimplex D'.hom L) = sComp (constSimplex D.hom L) u →
      f ≍ constSimplex E.hom L := by
    intro A B hA hB D D' E hD hD' u hu f hf
    subst hA hB hD'
    obtain rfl := eq_of_heq hD
    obtain rfl := eq_of_heq hu
    exact heq_of_eq (((sComp_id f).symm.trans
      (congrArg (sComp f) (constSimplex_id _ L)).symm).trans (hf.trans (sComp_id _)))
  refine key (base_obj_of_eq_last σ₀ hc) (base_obj_of_eq_last σ₀ hlast) (chainCorner_moved hc)
    chainCorner_last _ ?_ (hl.app p) (hl.app_spec p)
  have key' : ∀ {c c' : Fin (m.unop.len + 1 + 1)} (_ : c = c')
      (q : SimplicialNerve.HornFilling.Chain.{v} c c' L),
      value σ₀.1 q ≍ sId (σ₀.1.obj (pt c)) L := by
    rintro c _ rfl q
    exact heq_of_eq (value_self σ₀.1 q)
  exact key' (hc.trans hlast.symm)
    (((SimplicialThickening.functor
      (collapseAt (stdSimplex.objEquiv (oneTime.{max w v} m))).uliftMap).map
        (pt _) (pt _)).app L p)

/-- A simplex of the slice with the arrows of a chain as its maps to the last vertex is the
simplex of the chain. -/
theorem eq_arrowChain {σ : (overVertex y).obj m} (hG : IsArrowChain G)
    (ho : ∀ a : Fin (m.unop.len + 1), σ.1.obj (pt a.castSucc) = (G a).obj)
    (hl : ∀ (a : Fin (m.unop.len + 1)) (L : SimplexCategoryᵒᵖ)
      (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc (Fin.last (m.unop.len + 1)) L),
      leg σ p ≍ constSimplex (G a).hom L) :
    σ = arrowChain G hG := by
  let τ := arrowChain G hG
  have hobj : ∀ b, σ.1.obj (pt b) = τ.1.obj (pt b) := fun b ↦ by
    induction b using Fin.lastCases with
    | last => exact (last_obj σ).trans (last_obj τ).symm
    | cast a => exact (ho a).trans (arrowChain_obj hG a).symm
  refine Subtype.ext (simplex_ext hobj fun a b L p ↦ ?_)
  induction a using Fin.lastCases with
  | last =>
    obtain rfl : b = Fin.last _ := le_antisymm (Fin.le_last _) (le_of_chain p)
    exact ((heq_of_eq (value_self σ.1 p)).trans (sId_heq (hobj _))).trans
      (heq_of_eq (value_self τ.1 p).symm)
  | cast a =>
    induction b using Fin.lastCases with
    | last =>
      exact ((leg_heq σ p).symm.trans (hl a L p)).trans
        ((leg_arrowChain hG a p).symm.trans (leg_heq τ p))
    | cast b =>
      let q : SimplicialNerve.HornFilling.Chain.{v} b.castSucc (Fin.last (m.unop.len + 1)) L :=
        edgeChain (Fin.le_last _) L
      have hσ : sComp (value σ.1 p) (value σ.1 q) ≍ constSimplex (G a).hom L :=
        (heq_of_eq (value_concat σ.1 p q).symm).trans ((leg_heq σ _).symm.trans (hl a L _))
      have hτ : sComp (value τ.1 p) (value τ.1 q) ≍ constSimplex (G a).hom L :=
        (heq_of_eq (value_concat τ.1 p q).symm).trans
          ((leg_heq τ _).symm.trans (leg_arrowChain hG a _))
      have key : ∀ {A A' B B' Y Y' : C} (eA : A = A') (eB : B = (G b).obj) (eB' : B' = (G b).obj)
          (eY : Y = point y) (eY' : Y' = point y)
          {f : (SimplicialCategory.sHom A B).obj L} {f' : (SimplicialCategory.sHom A' B').obj L}
          {g : (SimplicialCategory.sHom B Y).obj L} {g' : (SimplicialCategory.sHom B' Y').obj L},
          g ≍ constSimplex (G b).hom L → g' ≍ constSimplex (G b).hom L →
          sComp f g ≍ sComp f' g' → f ≍ f' := by
        intro A A' B B' Y Y' eA eB eB' eY eY' f f' g g' hg hg' h
        subst eA eB eB' eY eY'
        obtain rfl := eq_of_heq hg
        obtain rfl := eq_of_heq hg'
        exact heq_of_eq ((G b).injective _ L (eq_of_heq h))
      exact key (hobj _) (ho b) (arrowChain_obj hG b) (last_obj σ) (last_obj τ)
        ((leg_heq σ q).symm.trans (hl b L q)) ((leg_heq τ q).symm.trans (leg_arrowChain hG b q))
        (hσ.trans hτ.symm)

end SSet.coneSlice

end
