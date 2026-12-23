import Canon.CobordismGeneral.DualPart.Proofs.Completion
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.CoherentLift
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.Strictification

/-!
# The universal property of a part containing all images of targets with duals

Let `C` map by a levelwise weak equivalence to a diagram `P`, and let `ι : D ⟶ C` be levelwise an
inclusion of path components that contains every point over an image of a map to `P` from a
symmetric monoidal complete space with duals. Every symmetric monoidal functor to `C` from such a
space then takes its values in `D`, so postcomposition with `ι` is an isomorphism, and the objects
of `C` equivalent to one in `D` are the fully dualizable ones.

## Main results

* `CobordismLurie.DualizablePart.hasDualCells_of_hasDuals`: duals up to paths from duals, for a
  complete source.
* `CobordismLurie.DualizablePart.isIso_postcomp_of_containsImages`
* `CobordismLurie.DualizablePart.exists_isEquivalentObj_iff_isFullyDualizable`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DualLink (IsComponentInclusion)

namespace CobordismLurie.DualizablePart

/-- A symmetric monoidal complete space with duals has duals up to paths. -/
theorem hasDualCells_of_hasDuals {n : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (hB : IsSymmetricMonoidalComplete B) (hd : HasDuals B) : HasDualCells B :=
  ⟨CobordismGeneral.DualPart.admitsAdjointCells_of_surjective
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (X := deloopingSpace B)
        (show 1 < n + 2 by omega)
        (CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ (i := 0)
          fun m => (hB.2 m).2.2 0) _)
      (𝟙 _) (fun c => ⟨c, SSet.mapπ₀_id_apply c⟩) hd.1,
    fun j hj hjn => CobordismGeneral.DualPart.admitsAdjointCells_of_surjective
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hjn ((hB.2 (1 : ℕ)).2.2 _) _)
      (𝟙 _) (fun c => ⟨c, SSet.mapπ₀_id_apply c⟩) (hd.2 j hj hjn)⟩

variable {n : ℕ} {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
  {P : Canon.GammaSpace.{0} (n + 1)} (s : symmMonoidalFun.resolution C ⟶ ofGammaSpace P)
  {ι : D ⟶ C}
  (hland : ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) (f : B ⟶ ofGammaSpace P),
    IsSymmetricMonoidalComplete B → HasDuals B →
    ∀ m K (x : ((B.obj m).obj K) _⦋0⦌) (c : ((C.obj m).obj K) _⦋0⦌),
      SSet.π₀.mk ((((symmMonoidalFun.resolutionUnit C ≫ s).app m).app K).app (op ⦋0⦌) c) =
        SSet.π₀.mk (((f.app m).app K).app (op ⦋0⦌) x) →
      c ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)))
include hland

/-- The values of a symmetric monoidal functor from a complete space with duals lie in the part. -/
theorem value_mem_range {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (hB : IsSymmetricMonoidalComplete B) (hd : HasDuals B) (Z : (symmMonoidalFun B C).Obj)
    (m : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (p : ((B.obj m).obj K) _⦋0⦌) :
    (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin (n + 1) → SimplexCategory)ᵒᵖ)
      (F := Functor.uncurry.obj B) (G := Functor.uncurry.obj C)
      ((m, K) : SegalGamma × _) p).app (op ⦋0⦌) Z ∈
        Set.range (((ι.app m).app K).app (op ⦋0⦌)) := by
  refine hland B (symmMonoidalFun.strictify Z ≫ s) hB hd m K p _ ?_
  have e := congrArg (SSet.mapπ₀ ((s.app m).app K))
    (symmMonoidalFun.π₀_mk_strictify Z m K p)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  exact e.symm

variable (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K))
include hι

/-- **Clause (2) for a part containing all images.** Postcomposition with the inclusion is an
isomorphism of spaces of symmetric monoidal functors out of a complete space with duals. -/
theorem isIso_postcomp_of_containsImages
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} (hB : IsSymmetricMonoidalComplete B)
    (hd : HasDuals B) :
    IsIso (coherentNat.postcomp (Functor.uncurry.obj B ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin (n + 1) → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{0} (n + 1)).obj (zeroIndex (n + 1))))
      (Functor.uncurry.map ι)) := by
  refine CobordismLow.DimensionTwo.DualPart.isIso_postcomp (fun d => hι d.1 d.2) fun Z d x => ?_
  obtain ⟨m, K⟩ := d
  obtain ⟨p, ⟨c⟩⟩ := x
  obtain ⟨f, rfl⟩ := Quot.mk_surjective c
  obtain rfl : f = toZero K.unop := hom_zeroIndex_ext _ _
  exact value_mem_range s hland hB hd Z m K p

omit hι in
/-- **Clause (3) for a part containing all images.** An object is equivalent to one in the part
exactly when it is fully dualizable. -/
theorem exists_isEquivalentObj_iff_isFullyDualizable (hC : IsSymmetricMonoidalComplete C)
    (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D) (x : (C.obj (1 : ℕ)).Obj) :
    (∃ d : (D.obj (1 : ℕ)).Obj, IsEquivalentObj (C.obj (1 : ℕ))
        (((ι.app (1 : ℕ)).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) d) x) ↔
      IsFullyDualizable C x := by
  refine ⟨fun ⟨d, e⟩ => ⟨D, ι, d, hD.1, hd, e⟩, fun h => ?_⟩
  obtain ⟨B₀, F₀, b₀, hB₀, hd₀, e₀⟩ := h
  obtain ⟨B, F, hB, -, hBd, hb⟩ :=
    CobordismGeneral.DualPart.exists_complete_hasDualCells_over hC hB₀ hd₀ F₀
  obtain ⟨b, hb⟩ := hb (1 : ℕ) (op (zeroIndex (n + 1))) b₀
  obtain ⟨d, hd'⟩ := hland B (F ≫ symmMonoidalFun.resolutionUnit C ≫ s) hB hBd
    (1 : ℕ) (op (zeroIndex (n + 1))) b _ rfl
  refine ⟨d, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).2 ?_⟩
  rw [hd']
  exact hb.trans ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).1 e₀)

end CobordismLurie.DualizablePart
