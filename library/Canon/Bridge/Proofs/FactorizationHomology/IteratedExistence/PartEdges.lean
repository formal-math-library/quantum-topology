import Canon.Bridge.Proofs.FactorizationHomology.Agree.Triangle
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.BallsPart
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Transfer
import Canon.Bridge.Proofs.FactorizationHomology.Properties.Assembly
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.SubDiscs

/-!
# Projections among families of cubes and balls

An equivalence of the cube with the ball gives, for any number of members, a square of the
projections of cubes and of balls.  A section over families of cubes and balls that inverts
equivalences therefore inverts the projections of cubes once it inverts those of discs.

## Main results

* `FactorizationHomology.Iterated.isEquivalenceEdge_partProj_cubes`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon (LittleDiscs SegalGamma NerveSection RectilinearFamily coherentEdge)

universe u

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

namespace Iterated

/-- A number of balls. -/
abbrev ballsFam (n k : ℕ) : FrFam.{0} n :=
  FrFam.of fun _ : Fin k ↦ (Sum.inr (FramedManifold.ball n) : Piece n)

/-- A number of cubes sent to as many balls. -/
def cubesToBalls (n k : ℕ) : CubeCollage.cubes n k ⟶ ballsFam n k :=
  FrFam.mapPieces fun _ ↦ Emb1.cubeToBall n

/-- A chain of families of cubes and balls as a simplex of the part. -/
def partChain {m : SimplexCategoryᵒᵖ} (x : ComposableArrows (FrFam.{0} n) m.unop.len)
    (hx : ∀ i j, ((x.obj i).piece j).IsCubeOrBall) : (ballsPart n : SSet.{0}).obj m :=
  ⟨(FrOp.ofNerve n).app m x, fun i ↦ by
    refine (congrArg IsCubeOrBallVertex (NatTrans.naturality_apply (FrOp.ofNerve n)
      (SimplexCategory.const ⦋0⦌ m.unop i).op x)).mp ?_
    exact fun j ↦ hx i j⟩

theorem isCubeOrBall_cubes (k : ℕ) (j) : ((CubeCollage.cubes n k).piece j).IsCubeOrBall :=
  Or.inl rfl

theorem isCubeOrBall_ballsFam (k : ℕ) (j) : ((ballsFam n k).piece j).IsCubeOrBall :=
  Or.inr rfl

theorem isCubeOrBall_mk₁ {X Y : FrFam.{0} n} (f : X ⟶ Y) (hX : ∀ j, (X.piece j).IsCubeOrBall)
    (hY : ∀ j, (Y.piece j).IsCubeOrBall) :
    ∀ i j, (((ComposableArrows.mk₁ f).obj i).piece j).IsCubeOrBall := fun i ↦ by
  fin_cases i
  exacts [hX, hY]

theorem isCubeOrBall_mk₂ {X Y Z : FrFam.{0} n} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hX : ∀ j, (X.piece j).IsCubeOrBall) (hY : ∀ j, (Y.piece j).IsCubeOrBall)
    (hZ : ∀ j, (Z.piece j).IsCubeOrBall) :
    ∀ i j, (((ComposableArrows.mk₂ f g).obj i).piece j).IsCubeOrBall := fun i ↦ by
  fin_cases i
  exacts [hX, hY, hZ]

variable {k m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e)

/-- Projections commute with sending cubes to balls. -/
theorem partProj_comp_cubesToBalls :
    FrFam.partProj (CubeCollage.cubes n k) he ≫ cubesToBalls n m =
      cubesToBalls n k ≫ FrFam.partProj (ballsFam n k) he := by
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [FrFam.comp_val, FrFam.comp_val]
  show FrFam.Slot.comp (Y := CubeCollage.cubes n m) (Z := ballsFam n m) _ _ =
    FrFam.Slot.comp (Y := ballsFam n k) (Z := ballsFam n m) _
      (Sum.inr ⟨i, Emb1.cubeToBall n⟩ :
        FrFam.Slot (Sum.inl 1 : Piece n) (ballsFam n k))
  by_cases h : ∃ a, e a = i
  · obtain ⟨a, rfl⟩ := h
    rw [FrFam.partProj_apply (CubeCollage.cubes n k) he a]
    refine (FrFam.Slot.comp_inr_inr (Y := CubeCollage.cubes n m) (Z := ballsFam n m) _ a _
      (rfl : (cubesToBalls n m).1 a = _)).trans ?_
    refine Eq.trans ?_ (FrFam.Slot.comp_inr_inr (Y := ballsFam n k) (Z := ballsFam n m) _ (e a) _
      (FrFam.partProj_apply (ballsFam n k) he a)).symm
    rw [Emb1.comp_id, Emb1.id_comp]
  · rw [FrFam.partProj_apply_of_forall (CubeCollage.cubes n k) he (not_exists.1 h),
      FrFam.Slot.comp_inl]
    exact (FrFam.Slot.comp_inr_inl (Y := ballsFam n k) (Z := ballsFam n m) _ i _
      (FrFam.partProj_apply_of_forall (ballsFam n k) he (not_exists.1 h))).symm

/-- The disc arrow of a projection. -/
def discProj (n : ℕ) {k m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e) :
    (LittleDiscs.of (n := n) (SegalGamma.mk k) ⟶[SSet.{0}]
      LittleDiscs.of (SegalGamma.mk m)).obj (op ⦋0⦌) :=
  RectilinearFamily.ofMap n (SegalGamma.partProj (X := SegalGamma.mk k) e)
    (SegalGamma.isInjOff_partProj he) _

/-- Its morphism of balls is the projection. -/
theorem toBalls_discProj (t : stdSimplex ℝ (Fin 1)) :
    RectilinearFamily.toBalls (discProj n he) t = FrFam.partProj (ballsFam n k) he := by
  refine Subtype.ext (funext fun i ↦ ?_)
  by_cases h : ∃ a, e a = i
  · obtain ⟨a, rfl⟩ := h
    refine ((discProj n he).toBalls_of_some t (j := a)
      (Function.partialInv_left he a)).trans ?_
    refine Eq.trans ?_ (FrFam.partProj_apply (ballsFam n k) he a).symm
    refine congrArg (fun x ↦ (Sum.inr ⟨a, x⟩ :
      FrFam.Slot (Sum.inr (FramedManifold.ball n) : Piece n) (ballsFam n m))) ?_
    exact (congrArg Emb1.ballAffine (Subtype.ext rfl)).trans Emb1.ballAffine_id
  · refine ((discProj n he).toBalls_of_none t ?_).trans
      (FrFam.partProj_apply_of_forall (ballsFam n k) he (not_exists.1 h)).symm
    exact SegalGamma.partProj_eq_none (X := SegalGamma.mk k) he (not_exists.1 h)

/-- The edge of a projection of balls comes from discs. -/
theorem discsToPart_discProj :
    (discsToPart n).app (op ⦋1⦌) (coherentEdge (discProj n he)) =
      partChain (m := op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.partProj (ballsFam n k) he))
        (isCubeOrBall_mk₁ _ (isCubeOrBall_ballsFam k) (isCubeOrBall_ballsFam m)) := by
  refine Subtype.ext (Canon.edge_ext (C := FrFam.{0} n) rfl rfl (heq_of_eq ?_))
  refine (congrArg (fun v ↦ ((LittleDiscs.toFrFam n).map _ _).app (op ⦋0⦌) v)
    (Canon.edgeMap_coherentEdge (discProj n he))).trans ?_
  refine (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun t ↦ ?_)
  exact (LittleDiscs.toFrFam_simplexMap (discProj n he) t).trans (toBalls_discProj he t)

variable {F : SegalGamma ⥤ SSet.{u}} (G : NerveSection (partToGamma n) F)

/-- A section over families of cubes and balls that inverts equivalences and inert edges of discs
inverts projections of cubes. -/
theorem isEquivalenceEdge_partProj_cubes (hF : ∀ c, SSet.Quasicategory (F.obj c))
    (hG : ∀ x : (ballsPart n : SSet.{0}) _⦋1⦌, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' x) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (G.app (m := op ⦋1⦌) x)))
    (hd : ∀ x : (LittleDiscs.nerve n) _⦋1⦌,
      SegalGamma.IsInert (NerveSection.chain (LittleDiscs.toGamma n) x).hom →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
        (G.app (m := op ⦋1⦌) ((discsToPart n).app _ x)))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (G.app (m := op ⦋1⦌)
      ((cubesToPart n).app _ (CubeCollage.projEdge n he)))) := by
  let b : Emb1 (Sum.inr (FramedManifold.ball n) : Piece n) (Sum.inl 1) :=
    Emb1.partToCube (Emb1.mapsPart_one_ball n)
  have hb₁ : Joined (b.comp (Emb1.cubeToBall n)) (Emb1.id _) := (Emb1.joined_cubeToBall n).2
  have hb₂ : Joined ((Emb1.cubeToBall n).comp b) (Emb1.id _) := (Emb1.joined_cubeToBall n).1
  have heq : ∀ l, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (G.app (m := op ⦋1⦌)
      (partChain (m := op ⦋1⦌) (ComposableArrows.mk₁ (cubesToBalls n l))
        (isCubeOrBall_mk₁ _ (isCubeOrBall_cubes l) (isCubeOrBall_ballsFam l))))) := by
    intro l
    refine hG _ (SSet.isEquivalenceEdge_fullSubcomplex _ ?_)
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) rfl
      (FrFam.isEquivalenceEdge_ofNerve_mk₁ (cubesToBalls n l) (FrFam.mapPieces fun _ ↦ b) ?_ ?_)
    · rw [cubesToBalls, FrFam.mapPieces_comp]
      exact FrFam.joined_mapPieces fun _ ↦ hb₁
    · rw [cubesToBalls, FrFam.mapPieces_comp]
      exact FrFam.joined_mapPieces fun _ ↦ hb₂
  let X : (ballsPart n : SSet.{0}) _⦋2⦌ := partChain (m := op ⦋2⦌)
    (ComposableArrows.mk₂ (FrFam.partProj (CubeCollage.cubes n k) he) (cubesToBalls n m))
    (isCubeOrBall_mk₂ _ _ (isCubeOrBall_cubes k) (isCubeOrBall_cubes m) (isCubeOrBall_ballsFam m))
  let Y : (ballsPart n : SSet.{0}) _⦋2⦌ := partChain (m := op ⦋2⦌)
    (ComposableArrows.mk₂ (cubesToBalls n k) (FrFam.partProj (ballsFam n k) he))
    (isCubeOrBall_mk₂ _ _ (isCubeOrBall_cubes k) (isCubeOrBall_ballsFam k)
      (isCubeOrBall_ballsFam m))
  have face : ∀ {a : ComposableArrows (FrFam.{0} n) 2} (ha) (j : Fin 3)
      {c : ComposableArrows (FrFam.{0} n) 1} (hc), (CategoryTheory.nerve _).δ j a = c →
      (ballsPart n : SSet.{0}).δ j (partChain (m := op ⦋2⦌) a ha) =
        partChain (m := op ⦋1⦌) c hc := by
    rintro a ha j c hc rfl
    exact Subtype.ext (SSet.δ_naturality_apply (FrOp.ofNerve n) j a).symm
  have hY : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (G.app (m := op ⦋1⦌)
      ((ballsPart n : SSet.{0}).δ 1 Y))) := by
    refine (NerveSection.isEquivalenceEdge_δ_zero_iff hF G Y
      (NerveSection.isEquivalenceEdge_app_congr (s := G)
        (face _ 2 (isCubeOrBall_mk₁ _ (isCubeOrBall_cubes k) (isCubeOrBall_ballsFam k))
          (nerve.δ₂_mk₂_eq _ _)).symm (heq k))).1 ?_
    refine NerveSection.isEquivalenceEdge_app_congr (s := G)
      (face _ 0 (isCubeOrBall_mk₁ _ (isCubeOrBall_ballsFam k) (isCubeOrBall_ballsFam m))
        (nerve.δ₀_mk₂_eq _ _)).symm ?_
    refine NerveSection.isEquivalenceEdge_app_congr (s := G) (discsToPart_discProj he) (hd _ ?_)
    intro j
    have hmap : (NerveSection.chain (LittleDiscs.toGamma n) (coherentEdge (discProj n he))).hom =
        SegalGamma.partProj (X := SegalGamma.mk k) e :=
      congrArg RectilinearFamily.map (Canon.edgeMap_coherentEdge (discProj n he))
    rw [hmap]
    exact ⟨e j, Function.partialInv_left he j, fun i hi ↦ ((he.isPartialInv j i).1 hi).symm⟩
  have hXY : (ballsPart n : SSet.{0}).δ 1 X = (ballsPart n : SSet.{0}).δ 1 Y := by
    have hc := isCubeOrBall_mk₁ (cubesToBalls n k ≫ FrFam.partProj (ballsFam n k) he)
      (isCubeOrBall_cubes k) (isCubeOrBall_ballsFam m)
    exact (face _ 1 hc ((nerve.δ₁_mk₂_eq _ _).trans
      (congrArg ComposableArrows.mk₁ (partProj_comp_cubesToBalls he)))).trans
        (face _ 1 hc (nerve.δ₁_mk₂_eq _ _)).symm
  have hX := (NerveSection.isEquivalenceEdge_δ_one_iff hF G X
    (NerveSection.isEquivalenceEdge_app_congr (s := G)
      (face _ 0 (isCubeOrBall_mk₁ _ (isCubeOrBall_cubes m) (isCubeOrBall_ballsFam m))
        (nerve.δ₀_mk₂_eq _ _)).symm (heq m))).1
    (NerveSection.isEquivalenceEdge_app_congr (s := G) hXY.symm hY)
  have : IsIso (NerveSection.lastHom (partToGamma n) (SimplexCategory.δ (2 : Fin 3)).op X) := by
    have : IsIso ((NerveSection.chain (partToGamma n) X).map
        (homOfLE (Fin.le_last ((SimplexCategory.δ (2 : Fin 3)).toOrderHom (Fin.last 1))))) := by
      refine (congrArg IsIso (SegalGamma.Hom.ext (funext fun i ↦ ?_) :
        _ = 𝟙 (SegalGamma.mk m))).mpr (IsIso.id _)
      rfl
    exact IsIso.comp_isIso
  have h := (NerveSection.isEquivalenceEdge_map_iff _ _).1 hX
  refine NerveSection.isEquivalenceEdge_app_congr (s := G) ?_ h
  refine (face _ 2 (isCubeOrBall_mk₁ _ (isCubeOrBall_cubes k) (isCubeOrBall_cubes m))
    (nerve.δ₂_mk₂_eq _ _)).trans (Subtype.ext ?_)
  symm
  refine Canon.edge_ext (C := FrFam.{0} n) rfl rfl (heq_of_eq ?_)
  refine (congrArg (fun v ↦ (TopCat.toSSet.map (CubeCollage.homMap (CubeCollage.cubesObj n k)
    (CubeCollage.cubesObj n m))).app _ v) (Canon.edgeMap_coherentEdge (CubeCollage.homVertex
      (CubeCollage.partProjHom (CubeCollage.cubesObj n k) he)))).trans ?_
  exact (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun _ ↦ rfl)

end Iterated

end FactorizationHomology
