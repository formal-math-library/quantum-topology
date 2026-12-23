import Canon.Bordism.Higher.Stabilisation
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.Truncation
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Reindex
import Canon.CobordismLurie.AnyUniverse
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.Checks.FunctorSpace.Complete
import Canon.Lemmas.FusionFieldTheory.Stabilisation.TruncationPrecomp
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Truncation

/-!
# Restricted field theories take their values in the truncation

Calaque and Scheimbauer restrict an `(n + 1)`-dimensional field theory `Bord_{n+1} → B` to the
`n`-dimensional one `Bord_n → τ_n Bord_{n+1} → τ_n B`, with values in the truncation of `B`.
`HigherBord.PBordFrGamma.IsRestriction` compares theories with values in `B` itself, on the
bordisms extended by a constant last direction and not completed.  Both say the same.

## Main results

* `Checks.TruncatedTheories.bijective_up`: up to equivalence, functors from an extended diagram to
  `B` are functors from the diagram to the truncation of `B`.
* `Checks.TruncatedTheories.isRestriction_iff`: restriction is restriction along
  `PBord_n → τ_n PBord_{n+1} → τ_n Bord_{n+1}` with values in the truncation.
-/

open CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.FFTEngine FusionFieldTheory.Stabilise
open HigherBord CobordismLurie

universe u

namespace Checks.TruncatedTheories

variable {n : ℕ} {A Q : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
  {C Q' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- The truncation of a diagram of complete Segal spaces is one. -/
theorem isCompleteNFoldSegal_trunc (hB : ∀ m, IsCompleteNFoldSegal (B.obj m)) (m : SegalGamma) :
    IsCompleteNFoldSegal ((trunc B).obj m) :=
  Bridge.isCompleteNFoldSegal_of_canon (Bridge.isCompleteNFoldSegalSpace_truncation_obj
    (fun q => Bridge.canon_isCompleteNFoldSegalSpace (hB q)) m)

/-- The map `A → τ_n C` that corresponds to a map from the extension of `A` to `C`. -/
def toTruncation (ι : A ⋙ extensionFunctor n ⟶ C) : A ⟶ C ⋙ truncation n 1 :=
  Functor.whiskerLeft A (truncationUnit n) ≫ Functor.whiskerRight ι (truncation n 1)

/-- Restriction along `ι`, read in the truncation of the target, is restriction along the map into
the truncation of the source that corresponds to `ι`. -/
theorem precomp_up (ι : A ⋙ extensionFunctor n ⟶ C) :
    (symmMonoidalFun.precomp ι B).app (op (zeroIndex (n + 1))) ≫ up (X := A) (A := B) =
      truncationPrecomp (toTruncation ι) B := by
  ext q φ
  refine Subtype.ext (funext fun k => funext fun σ => ?_)
  ext e x
  refine congrArg (fun w => (φ.1 k (σ ⋙ appendZeroShape n)).app e (w, x.2)) (Prod.ext ?_ ?_)
  · have h : (initAppend (n := n)).app σ.left.2 =
        (eqToHom (congrArg Functor.op (appendZeroFunctor_comp_initFunctor n).symm) :
          (𝟭 (Fin n → SimplexCategory)).op ⟶
            (appendZeroFunctor n 1 ⋙ initFunctor n).op).app σ.left.2 := by
      refine Quiver.Hom.unop_inj ?_
      simp [initAppend, eqToHom_app, eqToHom_unop]
    exact congrArg (fun g => ((ι.app σ.left.1).app ((appendZeroFunctor n 1).op.obj σ.left.2)).app e
      (((A.obj σ.left.1).map g).app e x.1.1)) h
  · exact ULift.ext _ _ (congrArg (Quot.mk _) (funext fun _ => Subsingleton.elim _ _))

/-- Restriction along a map into a truncation followed by the truncation of a map. -/
theorem precomp_truncationPrecomp (T : A ⟶ C ⋙ truncation n 1) (c : C ⟶ Q') :
    (symmMonoidalFun.precomp c B).app (op (zeroIndex (n + 1))) ≫ truncationPrecomp T B =
      truncationPrecomp (T ≫ Functor.whiskerRight c (truncation n 1)) B :=
  rfl

/-- Forgetting a zero that has been appended to an index gives the index back. -/
def indexUnit (n : ℕ) : 𝟭 (Index n) ⟶ appendIndex n ⋙ forgetIndex n where
  app d := Prod.mkHom (𝟙 _) (initAppend.app d.2)
  naturality _ _ f := Prod.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)
    (initAppend.naturality f.2)

/-- The unit followed by the degeneracy of an appended zero is the identity. -/
theorem appendIndex_map_indexUnit (d : Index n) :
    (appendIndex n).map ((indexUnit n).app d) ≫ (degeneracy n).app ((appendIndex n).obj d) = 𝟙 _ :=
  Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj
    ((CobordismLow.Slices.initAppendAdjunction n).right_triangle_components d.2.unop))

/-- On the sources the two passages compose to the unit. -/
theorem sourceUp_sourceDown :
    sourceUp A ≫ Functor.whiskerLeft (appendIndex n) (sourceDown A) =
      Functor.whiskerRight (indexUnit n) (sourceDiagram A) := by
  ext d q a
  refine Prod.ext ?_ ((subsingleton_cellZero n _ q).elim _ _)
  exact (congrArg (fun f => ((A.obj d.1).map (initAppend.app d.2)).app q ((f.app d.2).app q a.1))
    (A.map_id d.1)).symm

/-- Going down and then up changes a map only by a homotopy. -/
theorem π₀_mk_up_down (W : (symmMonoidalFun A (trunc B)).Obj) :
    SSet.π₀.mk ((up (X := A) (A := B)).app (op ⦋0⦌) ((down (X := A) (A := B)).app (op ⦋0⦌) W)) =
      SSet.π₀.mk W := by
  let F := sourceDiagram A
  obtain ⟨e⟩ := nonempty_edge_reindex (indexUnit n) (F := F) (G := Functor.uncurry.obj (trunc B)) W
  let δ := Functor.whiskerLeft (appendIndex n)
    (Functor.whiskerRight (degeneracy n) (Functor.uncurry.obj B))
  have h := congrArg (SSet.mapπ₀ (coherentNat.postcomp F δ)) (SSet.π₀.sound e)
  refine Eq.trans (congrArg SSet.π₀.mk (Subtype.ext ?_)) (h.symm.trans
    (congrArg SSet.π₀.mk (Subtype.ext ?_)))
  · refine funext fun k => funext fun σ => ?_
    ext q x
    exact congrArg (fun w => (δ.app σ.right).app q
      ((W.1 k (σ ⋙ appendIndex n ⋙ forgetIndex n)).app q (w, x.2)))
      (congrArg (fun f => (f.app σ.left).app q x.1) (sourceUp_sourceDown (A := A)))
  · refine funext fun k => funext fun σ => ?_
    ext q x
    let y : ((Functor.uncurry.obj B).obj ((appendIndex n).obj σ.right)).obj q := (W.1 k σ).app q x
    exact congrArg (fun f => f.app q y) (((Functor.uncurry.obj B).map_comp _ _).symm.trans
      ((congrArg _ (appendIndex_map_indexUnit σ.right)).trans ((Functor.uncurry.obj B).map_id _)))

/-- **Extension and truncation are adjoint** for symmetric monoidal functors: up to equivalence,
those from an extended diagram to `B` are those from the diagram to the truncation of `B`. -/
theorem bijective_up : Function.Bijective (SSet.mapπ₀ (up (X := A) (A := B))) := by
  refine ⟨fun a b h => ?_, fun b => ?_⟩
  · obtain ⟨a, rfl⟩ := a.mk_surjective
    obtain ⟨b, rfl⟩ := b.mk_surjective
    exact (π₀_mk_down_up a).symm.trans
      ((congrArg (SSet.mapπ₀ (down (X := A) (A := B))) h).trans (π₀_mk_down_up b))
  · obtain ⟨b, rfl⟩ := b.mk_surjective
    exact ⟨SSet.π₀.mk ((down (X := A) (A := B)).app (op ⦋0⦌) b), π₀_mk_up_down b⟩

/-- A functor on an extended diagram is the restriction of a functor `Z'` along `ι` exactly when
its reading in the truncation is the restriction of `Z'` to the truncation. -/
theorem isEquivalentObj_precomp_iff (hB : ∀ m, IsCompleteNFoldSegal (B.obj m))
    (ι : A ⋙ extensionFunctor n ⟶ C) (Z' : (symmMonoidalFun C B).Obj)
    (W : (symmMonoidalFun A (trunc B)).Obj) :
    IsEquivalentObj _ (objMap (symmMonoidalFun.precomp ι B) Z')
        ((down (X := A) (A := B)).app (op ⦋0⦌) W) ↔
      IsEquivalentObj (symmMonoidalFun A (trunc B))
        ((truncationPrecomp (toTruncation ι) B).app (op ⦋0⦌) Z') W := by
  refine (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun _ hB) _ _).trans (Iff.trans ?_
      (isEquivalentObj_iff_of_isCompleteNFoldSegal
        (FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun _ (isCompleteNFoldSegal_trunc hB))
          _ _).symm)
  refine (bijective_up (A := A) (B := B)).1.eq_iff.symm.trans
    (iff_of_eq (congrArg₂ (· = ·) ?_ (π₀_mk_up_down W)))
  exact congrArg (fun f => SSet.π₀.mk (f.app (op ⦋0⦌) Z')) (precomp_up ι)

/-- **Restriction as in the source.**  Let `c` and `c'` be the maps of the framed bordisms of
dimensions `n` and `n + 1` to their completions `Q` and `Q'`, and `B` the complete target.  A
framed theory `Y' : Q' → B` restricts to `Y : Q → τ_n B`, in the sense that `Y` and
`PBord_n → τ_n PBord_{n+1} → τ_n Q' → τ_n B` agree on `PBord_n`, exactly when the theories on the
uncompleted bordisms are related by `HigherBord.PBordFrGamma.IsRestriction`. -/
theorem isRestriction_iff (hB : ∀ m, IsCompleteNFoldSegal (B.obj m))
    (c : liftGamma (PBordFrGamma n n) ⟶ Q) (c' : liftGamma (PBordFrGamma (n + 1) (n + 1)) ⟶ Q')
    (Y' : (symmMonoidalFun Q' B).Obj) (Y : (symmMonoidalFun Q (B ⋙ truncation n 1)).Obj) :
    PBordFrGamma.IsRestriction (objMap (symmMonoidalFun.precomp c' B) Y')
        ((@down n (liftGamma (PBordFrGamma n n)) B).app (op ⦋0⦌)
          (objMap (symmMonoidalFun.precomp c _) Y)) ↔
      ∃ ι : PBordFrGamma n n ⋙ extensionFunctor n ⟶ PBordFrGamma (n + 1) (n + 1),
        PBordFrGamma.IsStabilisation ι ∧
          IsEquivalentObj (symmMonoidalFun (liftGamma (PBordFrGamma n n)) (B ⋙ truncation n 1))
            ((truncationPrecomp (@toTruncation n (liftGamma (PBordFrGamma n n)) _
              (Functor.whiskerRight ι ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor)) ≫
                Functor.whiskerRight c' (truncation n 1)) B).app (op ⦋0⦌) Y')
            (objMap (symmMonoidalFun.precomp c _) Y) :=
  exists_congr fun ι => and_congr_right fun _ =>
    isEquivalentObj_precomp_iff hB (A := liftGamma (PBordFrGamma n n))
      (Functor.whiskerRight ι ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor))
      (objMap (symmMonoidalFun.precomp c' B) Y') (objMap (symmMonoidalFun.precomp c _) Y)

end Checks.TruncatedTheories
