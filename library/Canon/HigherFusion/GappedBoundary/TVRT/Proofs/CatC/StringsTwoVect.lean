import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.LoopTransfer
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.ReadingTransfer
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StrictReading
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.TwoVectModel

/-!
# The endomorphisms of the unit are 2-vector spaces

## Main results

* `FurtherProofs.CatC.exists_isTwoVect_strings`: when the 1-morphisms from a unit to itself are
  semisimple linear categories, the bicategory of the strings in a model of the endomorphisms of the
  unit consists of 2-vector spaces.
-/

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion TensorCat Simplicial Opposite Bicategory
open FusionFieldTheory.Dualizable
open CobordismLow.DimensionTwo.DualPart (MarkedBicat)

universe u

noncomputable section

namespace FurtherProofs.CatC

/-- Images of objects along maps of finite pointed sets. -/
theorem map_stringPoint (L : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2) {m k : SegalGamma} (g : m ⟶ k)
    (x : (L.obj m).Obj) :
    ((stringCats L).map ((g, 𝟙 _) : (m, op ⦋0⦌) ⟶ (k, op ⦋0⦌))).toFunctor.obj
      (stringPoint (L.obj m) x) = stringPoint (L.obj k) (objMap (L.map g) x) := by
  refine congrArg hoCat.mk (Subtype.ext ?_)
  have h : (stringRows L).map ((g, 𝟙 _) : (m, op ⦋0⦌) ⟶ (k, op ⦋0⦌)) =
      (curryMap (strictPart.map (L.map g))).app (op ⦋0⦌) :=
    (congrArg (_ ≫ ·) ((strictPart.obj (L.obj k)).curry.map_id (op ⦋0⦌))).trans (Category.comp_id _)
  have key (f : (stringRows L).obj (m, op ⦋0⦌) ⟶ (stringRows L).obj (k, op ⦋0⦌))
      (hf : f = (curryMap (strictPart.map (L.map g))).app (op ⦋0⦌))
      (s : ((strictPart.obj (L.obj m)).curry.obj (op ⦋0⦌)).Obj) :
      (show ((strictPart.obj (L.obj k)).curry.obj (op ⦋0⦌)).Obj from objMap f s).1 =
        ((L.map g).app _).app _ s.1 := by
    subst hf
    rfl
  exact (key _ h _).trans (app_constSimplex (L.map g) _ _ x)

/-- **The endomorphisms of the unit** are 2-vector spaces when they are semisimple linear
categories: so is the bicategory of the strings in a complete model of them. -/
theorem exists_isTwoVect_strings {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {hA : IsSymmetricMonoidalComplete A} (hT : FurtherNotions.HasVectorLoops hA)
    (e : ((symmMonoidalFun.resolution A).obj (0 : ℕ)).Obj)
    {L : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hL : ∀ m, IsCompleteNFoldSegal (L.obj m))
    (hf : ∀ m, HasVertexFibrations (L.obj m)) [IsStringGamma (stringCats L)]
    {r : loopGamma 1 (symmMonoidalFun.resolution A) e ⟶ L}
    (hr : ∀ m K, IsWeakEquivalence ((r.app m).app K))
    (b : Simplices (stringCats L) 0 (0 : ℕ)) {u : StringBicat (stringCats L) (1 : ℕ)}
    (hu : (Images.push (SegalGamma.unitHom (1 : ℕ))).obj b = u) :
    ∃ (_ : Preadditive (u ⟶ u)) (_ : Linear ℂ (u ⟶ u)), IsTwoVect u := by
  let ev (m : SegalGamma) := Images.eval ((Functor.curry.obj (stringCats L)).flip.obj (op ⦋0⦌)) m
  obtain ⟨b₀, hb₀⟩ := (bijective_stringPoint (X := L.obj (0 : ℕ))).2 ((ev (0 : ℕ)).obj b)
  choose q hq using (bijective_stringPoint (X := L.obj (1 : ℕ))).2
  obtain ⟨M, hM, hMu, ⟨Φ⟩⟩ := hasVectorObjects_loops hT e hL hr b₀
    fun x : StringBicat (stringCats L) (1 : ℕ) => q ((ev (1 : ℕ)).obj x)
  have key (D : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}) (hD : D = stringColumn (L.obj (1 : ℕ)))
      (p : D.obj (op ⦋0⦌) → MarkedBicat (isMarked_cells (hL (1 : ℕ))))
      (hp : HEq p fun x => pt (hL (1 : ℕ)) (q x)) : Nonempty (StringReading D p) := by
    subst hD hp
    exact exists_stringReading (hf (1 : ℕ)) (hL (1 : ℕ)) hq
  obtain ⟨R⟩ := key _ (curry_stringCats L (1 : ℕ)) (fun x => pt (hL (1 : ℕ)) (q x)) HEq.rfl
  obtain ⟨Ψ⟩ := R.nonempty_transfer
  obtain ⟨Θ⟩ := nonempty_transfer_comap Φ Ψ
  refine exists_isTwoVect_of_transfer hM (hMu u ?_) Θ
  refine bijective_stringPoint.1 ((hq _).trans ?_)
  subst hu
  refine Eq.trans ?_ (map_stringPoint L (SegalGamma.unitHom (1 : ℕ)) b₀)
  rw [hb₀]
  exact (b.map_val (𝟙 _) (SegalGamma.unitHom (1 : ℕ))).symm

end FurtherProofs.CatC
