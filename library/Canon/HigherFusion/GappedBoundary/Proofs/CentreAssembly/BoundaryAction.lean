/-
The action on the transposes at the triple of a boundary value.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.BoundarySplitting
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.BoundaryTransposition
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.EndRead
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.TargetLoops
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.TargetTranspose
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.SimpleTransposes
import Canon.Lemmas.HigherFusion.GappedBoundary.InductionAction

/-!
# The action on the transposes

At the triple of a boundary value the endomorphisms of `p` act on the transposes of the arrows from
`p` through families indexed by the simples, which are the transposed inclusions of a splitting.

* `HigherFusion.nonempty_postcomp_markedHom`: composition last, in the homotopy bicategory.
* `HigherFusion.nonempty_targetArrow_iso_id`: the target arrow is an identity.
* `HigherFusion.BoundaryTriple.exists_boundaryAction`: the data of the centre.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading BraidedDualizability.ThreeCells
  TensorCat
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable HigherCat.Bridge
open scoped Bicategory

noncomputable section

namespace HigherFusion

universe v' w'

section Composition

variable {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2)} (hY : IsCompleteNFoldSegal Y)
  {x p o : Y.Obj}

/-- Composition last in the homotopy bicategory is composition with a fixed arrow. -/
theorem nonempty_postcomp_markedHom (e : hoCat (Y.homSpace p o)) :
    Nonempty (Bicategory.postcomp (markedObj hY x) ((markedHom hY p o).obj e) ≅
      (markedHom hY x p).inv ⋙ compRight hY x e ⋙ markedHom hY x o) := by
  obtain ⟨J⟩ := nonempty_compRight_markedHom hY (a := x) e
  exact ⟨(Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (markedHom hY x p).asEquivalence.counitIso.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ J.symm⟩

end Composition

/-- Points go the same way along both sides of a commuting square. -/
theorem objMap_comm {m : ℕ} {A B B' C : NUpleSimplicialSpace.{0} m} {g : A ⟶ B} {g' : B ⟶ C}
    {k : A ⟶ B'} {k' : B' ⟶ C} (e : g ≫ g' = k ≫ k') (x : A.Obj) :
    objMap g' (objMap g x) = objMap k' (objMap k x) :=
  congrArg (fun q => objMap q x) e

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X) {a b : X.Obj}

/-- The second arrow at the target is an identity. -/
theorem nonempty_targetArrow_iso_id (h : (ArrowOver a b).Obj) :
    Nonempty ((arrowHom hX b b).obj (hoCat.mk (targetArrow h)) ≅ 𝟙 _) := by
  let E := endChainSpace X b ⦋0⦌
  let z : E.Obj := objMap (targetChain a b) (objMap (hoPullbackFunctor.fst _ _) h)
  have hL : IsNFoldSegal E := isNFoldSegal_endChainSpace hX.1 b _
  have hw := isWeakEquivalence_toPoint_endChainSpace_zero (Y := X) b
  obtain ⟨-, -, ⟨c⟩, -⟩ := trivial_homSpace_of_contractible (n := n) hL hw z (idChain X b ⦋0⦌)
  have := isIso_homMk_of_contractible (n := n) hL hw c.as
  obtain ⟨j⟩ := nonempty_iso_id_markedHom_idHom (n := n + 1) hX b
  have h₁ : targetArrow h = objMap (chainEdge b (SimplexCategory.σ (0 : Fin 1))) z := by
    exact (congrArg (objMap (X.compSecond a b b))
      (objMap_comm (hoPullbackFunctor.map_fst ..) h)).trans
      (objMap_comm (arrowWitness_comp_second a b) (objMap (hoPullbackFunctor.fst _ _) h))
  exact ⟨(arrowHom hX b b).mapIso (eqToIso (congrArg hoCat.mk h₁) ≪≫
    (hoCat.map (chainEdge b (SimplexCategory.σ (0 : Fin 1)))).mapIso
      (@asIso _ _ _ _ (hoCat.homMk c.as) this) ≪≫
    eqToIso (congrArg hoCat.mk (objMap_chainEdge_idChain b _))) ≪≫ j⟩

variable {hX} {f : (X.homSpace a b).Obj}

namespace BoundaryTriple

variable (D : BoundaryTriple hX f) {o : (X.homSpace b b).Obj}
  (σx : (arrowSpan hX a b b).Point f o f)
  (io : (arrowHom hX b b).obj (hoCat.mk o) ≅ 𝟙 _)
  {Φ : Type w'} [Category.{v'} Φ] [Preadditive Φ] [Linear ℂ Φ] [MonoidalCategory Φ]
  [IsMultifusion ℂ Φ] [MonoidalPreadditive Φ] [MonoidalLinear ℂ Φ] [RigidCategory Φ]
  [HasFiniteBiproducts Φ] (EC : EndComparisons (X.homSpace a b) f Φ)

/-- Composition last before transposition is whiskering at the triple, then composition last. -/
theorem nonempty_postcomp_transpose (L : hoCat ((X.homSpace a b).homSpace f D.r))
    (k : markedObj (isCompleteNFoldSegal_homSpace hX b b) D.p ⟶
      markedObj (isCompleteNFoldSegal_homSpace hX b b) o) :
    Nonempty (Bicategory.postcomp _ k ⋙
        ((markedHom (isCompleteNFoldSegal_homSpace hX b b) D.p o).inv ⋙ D.transpose σx L ⋙
          markedHom (isCompleteNFoldSegal_homSpace hX a b) f f) ≅
      ((markedHom (isCompleteNFoldSegal_homSpace hX b b) D.p D.p).inv ⋙
        ((arrowSpan hX a b b).whiskerFst D.τ₂ D.τ₂ (hoCat.mk ((X.homSpace a b).idHom D.f₁)) ⋙
          compLeft (isCompleteNFoldSegal_homSpace hX a b) D.r L) ⋙
        markedHom (isCompleteNFoldSegal_homSpace hX a b) f D.r) ⋙
        Bicategory.postcomp _ ((markedHom (isCompleteNFoldSegal_homSpace hX a b) D.r f).obj
          ((D.whisker σx).obj
            ((markedHom (isCompleteNFoldSegal_homSpace hX b b) D.p o).inv.obj k)))) := by
  let hA := isCompleteNFoldSegal_homSpace hX a b
  let hY := isCompleteNFoldSegal_homSpace hX b b
  let H' := markedHom hY D.p o
  let k₀ := H'.inv.obj k
  obtain ⟨J⟩ := nonempty_postcomp_markedHom hY (x := D.p) k₀
  obtain ⟨K⟩ := nonempty_compRight_markedHom hA (a := f) ((D.whisker σx).obj k₀)
  obtain ⟨v⟩ := nonempty_compFunctor_leftUnit hA (a := D.f₁) (b := f)
  obtain ⟨I⟩ := (arrowSpan hX a b b).nonempty_whiskerFst_compRight hA D.τ₂ D.τ₂ σx
    (v.app D.k₁) k₀
  obtain ⟨M⟩ := nonempty_compLeft_compRight hA L ((D.whisker σx).obj k₀)
  let J' : Bicategory.postcomp _ k ≅ _ :=
    (Bicategory.postcomposing _ _ _).mapIso (H'.asEquivalence.counitIso.app k).symm ≪≫ J
  let N : compRight hY D.p k₀ ⋙ D.transpose σx L ≅
      ((arrowSpan hX a b b).whiskerFst D.τ₂ D.τ₂ (hoCat.mk ((X.homSpace a b).idHom D.f₁)) ⋙
        compLeft hA D.r L) ⋙ compRight hA f ((D.whisker σx).obj k₀) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight I.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ M.symm ≪≫
        (Functor.associator _ _ _).symm
  exact ⟨Functor.isoWhiskerRight J' _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight H'.asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight N _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ K ≪≫
      (Functor.associator _ _ _).symm) ≪≫ (Functor.associator _ _ _).symm⟩

include io in
/-- **The data of the centre at a boundary triple.** -/
theorem exists_boundaryAction (hab : AdmitsAdjointCells ((X.homSpace a b).cells 1))
    (haa : AdmitsAdjointCells ((X.homSpace a a).cells 1))
    (S : UnitSplitting (markedObj (isCompleteNFoldSegal_homSpace hX a a) (X.idHom a))
      (markedObj (isCompleteNFoldSegal_homSpace hX a a) D.q)) :
    ∃ (L : hoCat ((X.homSpace a b).homSpace f D.r))
      (e : hoCat ((X.homSpace b b).homSpace D.p o)),
      Nonempty ((D.transpose σx L).obj e ≅ hoCat.mk ((X.homSpace a b).idHom f)) ∧
      (D.transpose σx L).IsEquivalence ∧
      ∃ (m : ℕ) (t t' : Fin m → Φ) (_ : ∀ i, ExactPairing (t' i) (t i)),
        CenterInduction.IsSplitSemisimple ℂ t' ∧
        ∃ Te : (markedObj (isCompleteNFoldSegal_homSpace hX b b) D.p ⟶
            markedObj (isCompleteNFoldSegal_homSpace hX b b) D.p) ⥤ (Fin m → Φ),
          Te.Full ∧ Te.Faithful ∧
          (∀ (i : Fin m) (x : Φ), ∃ k, Nonempty ((Te.obj k) i ≅ x) ∧
            ∀ j, j ≠ i → IsZero ((Te.obj k) j)) ∧
          ∀ k, Nonempty ((Bicategory.postcomposing _ _ _).obj k ⋙
              D.transposeReading σx L EC.realize ≅
            Te ⋙ (actionSum t).obj ((D.transposeReading σx L EC.realize).obj k)) := by
  let hA := isCompleteNFoldSegal_homSpace hX a b
  let hU := isCompleteNFoldSegal_homSpace hX a a
  let hY := isCompleteNFoldSegal_homSpace hX b b
  let H := markedHom hA
  let E := endRead hA EC
  have := isEquivalence_endRead hA EC
  obtain ⟨L, e, hε, hT, hS, hclass, G, hG, hGs⟩ := D.exists_transposeData σx io
  obtain ⟨S', s, hs, P, c, ⟨hc⟩, hd, hz⟩ :=
    D.exists_splitting (adjoints_of_admitsAdjointCells hU haa) S
  let G' := (markedHom hU _ _).inv ⋙ G ⋙ H f f
  have : G'.IsEquivalence := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ inferInstance
    (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hG inferInstance)
  have ht : CenterInduction.IsSplitSemisimple ℂ fun j => (G' ⋙ E).obj (S'.s j) :=
    S'.isSplitSemisimple_map (G' ⋙ E)
  refine ⟨L, e, hε, hT, S'.n, fun j => (G' ⋙ E).obj (S'.s j),
    fun j => ᘁ((G' ⋙ E).obj (S'.s j)), fun j => inferInstance,
    isSplitSemisimple_of_exactPairing _ ht, ?_⟩
  let S₂ := (markedHom hY D.p D.p).inv ⋙
    ((arrowSpan hX a b b).whiskerFst D.τ₂ D.τ₂ (hoCat.mk ((X.homSpace a b).idHom D.f₁)) ⋙
      compLeft hA D.r L) ⋙ H f D.r
  have : S₂.IsEquivalence := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ inferInstance
    (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hS inferInstance)
  let T' := (markedHom hY D.p o).inv ⋙ D.transpose σx L ⋙ H f f
  obtain ⟨Te, hfull, hfaith, hTe, act⟩ := exists_splitting_action P
    (fun j => (H f D.r).obj (D.inclusion (s j))) c hc
    (fun x => by
      obtain ⟨⟨l, hl⟩, r, hr⟩ := adjoints_of_admitsAdjointCells hA hab x
      exact ⟨l, r, hl, hr⟩)
    E (nonempty_postcomposing_endRead hA EC) (fun j => (hd j).some)
    (fun k l h => isZero_obj_of_isEquivalence E (hz k l h))
    S₂ T' (fun k => (H D.r f).obj ((D.whisker σx).obj ((markedHom hY D.p o).inv.obj k)))
    (fun k => Bicategory.postcomp _ k) (D.nonempty_postcomp_transpose σx L)
    (fun j => G'.obj (S'.s j)) fun k j => by
      obtain ⟨g⟩ := hGs (s j)
      obtain ⟨z⟩ := hclass (s j) ((markedHom hY D.p o).inv.obj k)
      exact ⟨(markedCompIsoApp hA _ _).symm ≪≫ (H f f).mapIso z ≪≫ markedCompIsoApp hA _ _ ≪≫
        Bicategory.whiskerLeftIso _ (G'.mapIso (hs j).some.symm ≪≫ (H f f).mapIso (G.mapIso
          ((markedHom hU _ _).asEquivalence.unitIso.app (s j)).symm ≪≫ g)).symm⟩
  refine ⟨Te, hfull, hfaith, hTe, fun k => (act k).map fun A => ?_⟩
  let R : T' ⋙ E ≅ D.transposeReading σx L EC.realize :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (endReadIso hA EC))
  exact Functor.isoWhiskerLeft _ R.symm ≪≫ A ≪≫
    Functor.isoWhiskerLeft Te ((actionSum _).mapIso (R.app k))

end BoundaryTriple

end HigherFusion

end
