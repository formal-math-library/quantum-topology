import Canon.CobordismGeneral.Algebras.Proofs.EndsFibre
import Canon.CobordismGeneral.Algebras.Proofs.HomSpaceFibre
import Canon.CobordismGeneral.Algebras.Proofs.Nerve
import Canon.CobordismGeneral.Algebras.Proofs.Pulls
import Canon.HigherCat.Gamma.Witnesses.GammaNerve
import Canon.Lemmas.HigherCat.HomSpaceDiscrete
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# The spaces of arrows of the nerve of a simplicial category

In the 2-uple simplicial space of a simplicial category `G` whose arrows lift pairs of
isomorphisms at their two vertices, the space of arrows from `a` to `b` receives a levelwise weak
equivalence from the classification diagram of the category of the arrows with these ends.  So
it is a complete Segal space, with homotopically discrete spaces of arrows.

## Main definitions and results

* `CobordismGeneral.Algebras.HomFibre G a b`: the category of arrows from `a` to `b`.
* `CobordismGeneral.Algebras.homNerveMap G a b`: the comparison with the space of arrows.
* `CobordismGeneral.Algebras.isWeakEquivalence_homNerveMap_app`
* `CobordismGeneral.Algebras.isCompleteNFoldSegal_homSpace_doubleNerve`
* `CobordismGeneral.Algebras.isHomotopicallyDiscrete_homSpace_homSpace_doubleNerve`
-/

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat.NUpleSimplicialSpace (ofSimplicial)

namespace CobordismGeneral.Algebras

universe u

variable (G : SimplexCategoryᵒᵖ ⥤ Cat.{u, u})

/-- The category of arrows from `a` to `b` and their maps that fix both ends. -/
abbrev HomFibre (a b : G.obj (op ⦋0⦌)) : Type u :=
  EndsFibre (vertexPull G 1 0) (vertexPull G 1 1) a b

variable (a b : G.obj (op ⦋0⦌))

/-- The chains of maps of arrows from `a` to `b`, inside those of all arrows. -/
def homNerveIncl :
    ofSimplicial.obj (isoNerve (HomFibre G a b)) ⟶ (doubleNerve G).curry _⦋1⦌ where
  app K := (isoNerveMap (EndsFibre.forget (vertexPull G 1 0) (vertexPull G 1 1) a b)).app
    (op (K.unop 0))
  naturality K L φ := by
    change _ = _ ≫ (isoNerveMap (G.map (𝟙 (op ⦋1⦌))).toFunctor).app _ ≫
      (isoNerve (G.obj (op ⦋1⦌))).map (φ.unop 0).op
    rw [G.map_id]
    exact (isoNerveMap _).naturality (φ.unop 0).op

/-- The degenerate image of an object at a level of the objects is its constant chain. -/
theorem objPoint_doubleNerve_app (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    ((doubleNerve G).objPoint (doubleNervePoint G a)).app K =
      SSet.const (constVertex (K.unop 0).len a) := by
  refine congrArg SSet.const ?_
  change ((isoNerve (G.obj (op ⦋0⦌))).map ((K.unop 0).const ⦋0⦌ 0).op).app (op ⦋0⦌)
    (((isoNerveMap (G.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).toFunctor).app (op ⦋0⦌)).app
      (op ⦋0⦌) (isoNervePoint a)) = _
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id, G.map_id]
  refine ComposableArrows.ext₀ (congrArg Core.mk ?_)
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- At every level the ends of the arrows are given by the two vertex functors. -/
theorem arrowEnds_doubleNerve_app (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (arrowEnds (doubleNerve G)).app K =
      lift ((isoNerveMap (vertexPull G 1 0)).app (op (K.unop 0)))
        ((isoNerveMap (vertexPull G 1 1)).app (op (K.unop 0))) := by
  have h : ∀ i : Fin 2,
      ((doubleNerve G).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app K =
        (isoNerveMap (vertexPull G 1 i)).app (op (K.unop 0)) := fun i => by
    change (isoNerveMap (vertexPull G 1 i)).app _ ≫
      (isoNerve (G.obj (op ⦋0⦌))).map (𝟙 (op (K.unop 0))) = _
    rw [(isoNerve (G.obj (op ⦋0⦌))).map_id]
    exact Category.comp_id _
  rw [← h 0, ← h 1]
  rfl

/-- At every level the chains of maps of arrows from `a` to `b` are a fibre of the ends. -/
theorem isPullback_homNerveIncl_app (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsPullback ((homNerveIncl G a b).app K) ((toPoint _).app K)
      ((arrowEnds (doubleNerve G)).app K)
      ((lift ((doubleNerve G).objPoint (doubleNervePoint G a))
        ((doubleNerve G).objPoint (doubleNervePoint G b))).app K) := by
  have h := isPullback_isoNerveMap_forget (vertexPull G 1 0) (vertexPull G 1 1) a b (K.unop 0).len
  rw [arrowEnds_doubleNerve_app]
  have e : (lift ((doubleNerve G).objPoint (doubleNervePoint G a))
      ((doubleNerve G).objPoint (doubleNervePoint G b))).app K =
      lift (((doubleNerve G).objPoint (doubleNervePoint G a)).app K)
        (((doubleNerve G).objPoint (doubleNervePoint G b)).app K) := rfl
  rw [e, objPoint_doubleNerve_app, objPoint_doubleNerve_app]
  rw [show (toPoint (ofSimplicial.obj (isoNerve (HomFibre G a b)))).app K =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) from
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _]
  exact h

/-- The ends of the chains of maps of arrows from `a` to `b` are `a` and `b`. -/
theorem homNerveIncl_arrowEnds :
    homNerveIncl G a b ≫ arrowEnds (doubleNerve G) =
      toPoint _ ≫ lift ((doubleNerve G).objPoint (doubleNervePoint G a))
        ((doubleNerve G).objPoint (doubleNervePoint G b)) :=
  NatTrans.ext (funext fun K => (isPullback_homNerveIncl_app G a b K).w)

/-- The comparison from the classification diagram of the category of arrows from `a` to `b` to
the space of arrows. -/
noncomputable def homNerveMap :
    ofSimplicial.obj (isoNerve (HomFibre G a b)) ⟶
      (doubleNerve G).homSpace (doubleNervePoint G a) (doubleNervePoint G b) :=
  fibreToHomSpace (homNerveIncl G a b) (homNerveIncl_arrowEnds G a b)

variable {G}

/-- When pairs of isomorphisms lift, the comparison is a levelwise weak equivalence. -/
theorem isWeakEquivalence_homNerveMap_app (hG : LiftsIsoPairs (vertexPull G 1 0) (vertexPull G 1 1))
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((homNerveMap G a b).app K) := by
  have : Fibration ((arrowEnds (doubleNerve G)).app K) := by
    rw [arrowEnds_doubleNerve_app]
    exact fibration_lift_isoNerveMap (K.unop 0).len hG
  exact isWeakEquivalence_fibreToHomSpace _ _ K (isPullback_homNerveIncl_app G a b K)

/-- The space of arrows is a complete Segal space. -/
theorem isCompleteNFoldSegal_homSpace_doubleNerve
    (hG : LiftsIsoPairs (vertexPull G 1 0) (vertexPull G 1 1)) (x y : (doubleNerve G).Obj) :
    IsCompleteNFoldSegal ((doubleNerve G).homSpace x y) := by
  obtain ⟨a, rfl⟩ := (bijective_doubleNervePoint G).2 x
  obtain ⟨b, rfl⟩ := (bijective_doubleNervePoint G).2 y
  exact (isCompleteNFoldSegal_iff_of_isWeakEquivalence (homNerveMap G a b)
    (isWeakEquivalence_homNerveMap_app a b hG) (fun _ => kanComplex_isoNerve_obj _ _)
    (kanComplex_homSpace_obj (fun _ => kanComplex_doubleNerve_obj G _) _ _)).1
    (isCompleteNFoldSegal_gammaNerve_obj
      ((Functor.const SegalGamma).obj (Cat.of (HomFibre G a b))) (1 : ℕ))

/-- Between two arrows the space of 2-arrows is homotopically discrete. -/
theorem isHomotopicallyDiscrete_homSpace_homSpace_doubleNerve
    (hG : LiftsIsoPairs (vertexPull G 1 0) (vertexPull G 1 1)) {x y : (doubleNerve G).Obj}
    (f g : ((doubleNerve G).homSpace x y).Obj) :
    IsHomotopicallyDiscrete (((doubleNerve G).homSpace x y).homSpace f g).core := by
  obtain ⟨a, rfl⟩ := (bijective_doubleNervePoint G).2 x
  obtain ⟨b, rfl⟩ := (bijective_doubleNervePoint G).2 y
  exact isHomotopicallyDiscrete_homSpace_of_isWeakEquivalence (homNerveMap G a b)
    (fun _ => kanComplex_isoNerve_obj _ _)
    (kanComplex_homSpace_obj (fun _ => kanComplex_doubleNerve_obj G _) _ _)
    (isWeakEquivalence_homNerveMap_app a b hG)
    (isHomotopicallyDiscrete_homSpace_ofSimplicial_isoNerve _) f g

end CobordismGeneral.Algebras
