import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Active
import Canon.Bridge.Proofs.FactorizationHomology.Finality.WideParts
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened

/-!
# The active cubes as a slice of the active part

The maps of pointed sets sending no point to the base point cut out the active parts of the
simplicial sets over pointed finite sets.  The active cubes over a family are the simplices of
the slice with cubes as their other vertices which lie in the active part.

## Main definitions

* `FactorizationHomology.totalArrows`
* `FactorizationHomology.CubeCollage.toPointed`

## Main results

* `FactorizationHomology.CubeCollage.toFrOp_comp_proj`
* `FactorizationHomology.CubeCollage.mem_activeSlice_iff`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace FactorizationHomology

/-- The maps of pointed sets which send no point to the base point. -/
def totalArrows : MorphismProperty InfinityCat.FinPtd.{0} := fun _ _ φ => ∀ a, φ a ≠ none

instance isMultiplicative_totalArrows : totalArrows.IsMultiplicative where
  id_mem _ a := Option.some_ne_none a
  comp_mem f g hf hg a := by
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hf a)
    exact (congrArg (fun o => Option.bind o g) hb).trans_ne (hg b)

theorem totalArrows_of_comp {A B C : InfinityCat.FinPtd.{0}} {g : A ⟶ B} {h : B ⟶ C}
    (hgh : totalArrows (g ≫ h)) : totalArrows g :=
  fun a ha => hgh a (congrArg (fun o => Option.bind o h) ha)

theorem totalArrows_of_comp_eq_id {A B : InfinityCat.FinPtd.{0}} (g : A ⟶ B) (h : B ⟶ A)
    (e : g ≫ h = 𝟙 A) : totalArrows g :=
  totalArrows_of_comp (h := h) (e ▸ totalArrows.id_mem A)

/-- All arrows of a chain are total when those to its last object from the others are. -/
theorem totalArrows_map_of_last {k : ℕ}
    (c : ComposableArrows InfinityCat.FinPtd.{0} (k + 1))
    (hc : ∀ i : Fin (k + 1), totalArrows (c.map (homOfLE (Fin.le_last i.castSucc))))
    (i j : Fin (k + 1 + 1)) (h : i ≤ j) : totalArrows (c.map (homOfLE h)) := by
  refine totalArrows_of_comp (h := c.map (homOfLE (Fin.le_last j))) ?_
  rw [← Functor.map_comp]
  induction i using Fin.lastCases with
  | last =>
    rw [Subsingleton.elim (homOfLE h ≫ homOfLE (Fin.le_last j)) (𝟙 _)]
    exact (c.map_id (Fin.last _ : Fin (k + 1 + 1))).symm ▸ totalArrows.id_mem _
  | cast l => exact hc l

namespace CubeCollage

open Canon Canon.coherentNerve InfinityCat

variable {n : ℕ}

/-- The map to pointed finite sets. -/
def toPointed (n : ℕ) : nerve n ⟶ CategoryTheory.nerve FinPtd.{0} :=
  (toGamma n).toNerve ≫ CategoryTheory.nerveMap FinPtd.ofSegal.{0}

/-- Forgetting the sides is over pointed finite sets. -/
theorem toFrOp_comp_proj : toFrOp n ≫ FrOp.proj n = toPointed n :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun S =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (upToFrOp_proj.{0} (n := n)) d) ⟨S⟩

theorem toPointed_map {m : SimplexCategoryᵒᵖ} (σ : (nerve n).obj m) {i j : Fin (m.unop.len + 1)}
    (h : i ≤ j) :
    ((toPointed n).app m σ).map (homOfLE h) =
      ((toGamma n).ofPath σ (CoherentProjection.twoPointPath ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ h)).toFun :=
  rfl

/-- The arrow of a vertex to the vertex of a slice sends no point to the base point exactly when
the arrow of the chain does. -/
theorem arrowToPoint_total_iff {v : (nerve n) _⦋0⦌} {m : SimplexCategoryᵒᵖ}
    (x : (SSet.overVertex v).obj m)
    (z : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))) :
    (∀ a, (arrowToPoint (toGamma n) x z).toFun a ≠ none) ↔
      totalArrows (((toPointed n).app _ x.1).map (homOfLE (Fin.le_last z.as.down))) := by
  rw [toPointed_map]
  have key : ∀ {A B B' : Canon.SegalGamma} (f : A ⟶ B) (e : B = B'),
      (∀ a, (f ≫ eqToHom e).toFun a ≠ none) ↔ ∀ a, f.toFun a ≠ none := by
    rintro A B _ f rfl
    rw [eqToHom_refl, Category.comp_id]
  exact key _ _

/-- The active cubes are the cubes of the slice in the active part. -/
theorem mem_activeSlice_iff (X : FrFam.{0} n) {m : SimplexCategoryᵒᵖ}
    (x : (SSet.overVertex (familyVertex X)).obj m) :
    x ∈ (activeSlice X).obj m ↔
      x.1 ∈ (SSet.widePart (toPointed n) totalArrows).obj (op ⦋m.unop.len + 1⦌) ∧
        ∀ i : Fin (m.unop.len + 1), IsCubes (objAt x.1 ⟨⟨i.castSucc⟩⟩) := by
  refine ((activeRetraction (familyVertex X)).mem_fixedSlice_iff x).trans ?_
  constructor
  · intro h
    constructor
    · have h' := fun l => (arrowToPoint_total_iff x ⟨⟨l⟩⟩).1
      show ∀ (i j : Fin (m.unop.len + 1 + 1)) (e : i ≤ j),
        totalArrows (((toPointed n).app (op ⦋m.unop.len + 1⦌) x.1).map (homOfLE e))
      exact totalArrows_map_of_last ((toPointed n).app (op ⦋m.unop.len + 1⦌) x.1)
        fun l => h' l.castSucc (h l).2
    · exact fun i => (h i).1
  · intro h i
    constructor
    · exact h.2 i
    · have h' : totalArrows
          (((toPointed n).app (op ⦋m.unop.len + 1⦌) x.1).map (homOfLE (Fin.le_last i.castSucc))) :=
        h.1 i.castSucc (Fin.last (m.unop.len + 1)) (Fin.le_last _)
      exact (arrowToPoint_total_iff x ⟨⟨i.castSucc⟩⟩).2 h'

end CubeCollage

end FactorizationHomology
