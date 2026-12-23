import Canon.HigherCat.PicardSubgroupoid
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherCat.InvertibleComponent

/-!
# Invertibility and symmetric monoidal functors of the targets

A natural transformation of functors out of Segal's category preserves invertible objects and
invertible morphisms, hence the invertible theories and the cells of the maximal Picard
subgroupoid.

## Main statements

* `CobordismProgram.isInvertibleTheory_postcomp`: invertible theories go to invertible theories.
* `CobordismProgram.app_mem_picardLevel`: so do the cells of the maximal Picard subgroupoid.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

universe u

namespace CobordismProgram

variable {n : ℕ} {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- A symmetric monoidal functor carries invertible objects to invertible objects. -/
theorem isInvertibleObj_app (G : B ⟶ B') {x : (B.obj (1 : ℕ)).Obj} (h : IsInvertibleObj B x) :
    IsInvertibleObj B' (NUpleSimplicialSpace.objMap (G.app (1 : ℕ)) x) := by
  obtain ⟨y, p, e, h0, h1, hf⟩ := h
  have key : ∀ {a b : SegalGamma} (f : a ⟶ b) (q : (B.obj a).Obj),
      NUpleSimplicialSpace.objMap (B'.map f) (NUpleSimplicialSpace.objMap (G.app a) q) =
        NUpleSimplicialSpace.objMap (G.app b) (NUpleSimplicialSpace.objMap (B.map f) q) :=
    fun f q => congrArg (fun α => NUpleSimplicialSpace.objMap α q) (G.naturality f).symm
  refine ⟨NUpleSimplicialSpace.objMap (G.app (1 : ℕ)) y,
    NUpleSimplicialSpace.objMap (G.app (2 : ℕ)) p,
    NUpleSimplicialSpace.objMap (G.app (0 : ℕ)) e, ?_, ?_, ?_⟩
  · rw [key]; exact isEquivalentObj_objMap _ h0
  · rw [key]; exact isEquivalentObj_objMap _ h1
  · rw [key, key]; exact isEquivalentObj_objMap _ hf

/-- A symmetric monoidal functor carries invertible `j`-morphisms to invertible `j`-morphisms. -/
theorem isInvertible_app (G : B ⟶ B') {j : ℕ}
    {f : (((B.obj (1 : ℕ)).cellLine j) _⦋1⦌) _⦋0⦌}
    (h : IsInvertible ((B.obj (1 : ℕ)).cellLine j) f) :
    IsInvertible ((B'.obj (1 : ℕ)).cellLine j)
      (((G.app (1 : ℕ)).app (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌) f) :=
  h.map (Functor.whiskerRight
    (Functor.curry.map (Functor.whiskerLeft (prodOpEquiv SimplexCategory).inverse
      (Functor.whiskerLeft (cellIndexFunctor j n).op (G.app (1 : ℕ)))))
    ((evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)))

/-- An invertible theory followed by a symmetric monoidal functor of the targets is invertible. -/
theorem isInvertibleTheory_postcomp {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (G : B ⟶ B')
    {Z : (symmMonoidalFun A B).Obj} (h : symmMonoidalFun.IsInvertibleTheory Z) :
    symmMonoidalFun.IsInvertibleTheory
      (((coherentNat.postcomp _ (Functor.uncurry.map G) :
        (symmMonoidalFun A B).core ⟶ (symmMonoidalFun A B').core).app (op ⦋0⦌) Z :
          (symmMonoidalFun A B').Obj)) := by
  have key : ∀ (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌),
      (symmMonoidalFun.evalAt B' k p).app (op ⦋0⦌)
        ((coherentNat.postcomp _ (Functor.uncurry.map G) :
          (symmMonoidalFun A B).core ⟶ (symmMonoidalFun A B').core).app (op ⦋0⦌) Z) =
        ((G.app (1 : ℕ)).app k).app (op ⦋0⦌) ((symmMonoidalFun.evalAt B k p).app (op ⦋0⦌) Z) := by
    intro k p
    have e : (coherentNat.postcomp _ (Functor.uncurry.map G) :
        (symmMonoidalFun A B).core ⟶ (symmMonoidalFun A B').core) ≫
          symmMonoidalFun.evalAt B' k p =
        symmMonoidalFun.evalAt B k p ≫ (G.app (1 : ℕ)).app k :=
      coherentNat.postcomp_evalAt _ _ _
    exact congrArg (fun t => t.app (op ⦋0⦌) Z) e
  refine ⟨fun x => ?_, fun j hj hjn f => ?_⟩
  · change IsInvertibleObj B' ((symmMonoidalFun.evalAt B' (op (zeroIndex n)) x).app (op ⦋0⦌) _)
    rw [key]
    exact isInvertibleObj_app G (h.1 x)
  · exact (congrArg (IsInvertible _) (key _ f)).mpr (isInvertible_app G (h.2 j hj hjn f))

/-- Cutting a point out of the image of a simplex is cutting it out and then mapping it. -/
theorem picardPart_app (G : B ⟶ B') {k : SegalGamma} {m : (Fin n → SimplexCategory)ᵒᵖ}
    {Δ : SimplexCategoryᵒᵖ} (φ : @Quiver.Hom SegalGamma _ k (1 : ℕ)) {i : Fin n → SimplexCategory}
    (g : i ⟶ m.unop) (v : ⦋0⦌ ⟶ Δ.unop) (s : ((B.obj k).obj m).obj Δ) :
    picardSubgroupoid.part B' φ g v (((G.app k).app m).app Δ s) =
      ((G.app (1 : ℕ)).app (op i)).app (op ⦋0⦌) (picardSubgroupoid.part B φ g v s) := by
  unfold picardSubgroupoid.part
  rw [← NatTrans.naturality_apply ((G.app k).app m) v.op s]
  have h1 := fun t => congrArg (fun α => (α.app m).app (op ⦋0⦌) t) (G.naturality φ)
  refine (congrArg (((B'.obj (1 : ℕ)).map g.op).app (op ⦋0⦌))
    (h1 (((B.obj k).obj m).map v.op s)).symm).trans ?_
  exact congrArg (fun α => α.app (op ⦋0⦌)
    (((B.map φ).app m).app (op ⦋0⦌) (((B.obj k).obj m).map v.op s)))
    ((G.app (1 : ℕ)).naturality g.op).symm

/-- A symmetric monoidal functor sends the cells of the maximal Picard subgroupoid of its source
to cells of that of its target. -/
theorem app_mem_picardLevel (G : B ⟶ B') {k : SegalGamma} {m : (Fin n → SimplexCategory)ᵒᵖ}
    {Δ : SimplexCategoryᵒᵖ} {s : ((B.obj k).obj m).obj Δ}
    (hs : s ∈ (picardSubgroupoid.level B k m).obj Δ) :
    ((G.app k).app m).app Δ s ∈ (picardSubgroupoid.level B' k m).obj Δ := by
  intro φ v
  refine ⟨fun g => ?_, fun j hj hjn g => ?_⟩
  · rw [picardPart_app]
    exact isInvertibleObj_app G ((hs φ v).1 g)
  · rw [picardPart_app]
    exact isInvertible_app G ((hs φ v).2 j hj hjn g)

end CobordismProgram
