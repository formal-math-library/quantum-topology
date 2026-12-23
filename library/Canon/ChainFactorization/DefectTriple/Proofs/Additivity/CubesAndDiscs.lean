import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.DiscsToCubes
import Canon.Bridge.Proofs.FactorizationHomology.Properties.Restriction
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.LittleDiscsInert
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyEdge

/-!
# Numbers of cubes and little discs among families of cubes and balls

Numbers of cubes, like little discs, are equivalent to the families of single cubes and balls.
A section over these families which inverts equivalences and the projections of cubes inverts
the edges of little discs over inert maps: such an edge is joined to a projection of discs, which
a cube sent to the ball compares with a projection of cubes.

## Main results

* `FactorizationHomology.Iterated.isHomEquivalence_cubesToPart`
* `FactorizationHomology.Iterated.isEssentiallySurjective_cubesToPart`
* `FactorizationHomology.Iterated.isEquivalenceEdge_discsToPart_of_isInert`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon (LittleDiscs SegalGamma NerveSection RectilinearFamily coherentEdge)

universe u

noncomputable section

namespace FactorizationHomology.Iterated

variable {n : ℕ}

instance quasicategory_cubesPart : SSet.Quasicategory (CubeCollage.cubesPart n : SSet.{0}) :=
  SSet.quasicategory_fullSubcomplex _

instance mono_cubesToPart : Mono (cubesToPart n) := by
  have : ∀ d, Mono ((cubesToPart n).app d) := fun d ↦ (mono_iff_injective _).2 fun a b h ↦ by
    refine congrArg ULift.down
      (CubeCollage.toSingleCubes_app_injective.{0} (n := n) d (a₁ := ⟨a⟩) (a₂ := ⟨b⟩) ?_)
    exact Subtype.ext (Subtype.ext (congrArg (fun z ↦ EnrichedFunctor.comp SSet z CubeCollage.liftFunctor)
      (congrArg Subtype.val h)))
  exact NatTrans.mono_of_mono_app _

/-- Numbers of cubes map to the part by equivalences on spaces of maps. -/
theorem isHomEquivalence_cubesToPart : SSet.IsHomEquivalence (cubesToPart n) := by
  intro x y
  obtain ⟨a, rfl⟩ : ∃ a, x = SSet.yonedaEquiv.symm a :=
    ⟨_, (SSet.yonedaEquiv.symm_apply_apply x).symm⟩
  have h₁ : Canon.IsWeakEquivalence
      (SSet.fibreMap (CubeCollage.cubesPart n).ι (SSet.yonedaEquiv.symm a) y) :=
    SSet.isHomEquivalence_fullSubcomplex_ι CubeCollage.IsCubesVertex _ _
  have ha : CubeCollage.IsCubesVertex a.1 := SSet.prop_of_mem_fullSubcomplex a.2
  have h₂ := CubeCollage.isWeakEquivalence_fibreMap_toFrOp ha y.1
  have hι := SSet.isHomEquivalence_fullSubcomplex_ι (X := FrOp.{0} n) IsCubeOrBallVertex
    (SSet.yonedaEquiv.symm a ≫ cubesToPart n) ((cubesToPart n).app _ y)
  refine (Canon.IsWeakEquivalence.comp_iff_left hι).1 ?_
  exact (congrArg Canon.IsWeakEquivalence (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _
    fun z ↦ Subtype.ext (Subtype.ext rfl))).mpr (h₁.comp h₂)

/-- Every family of cubes and balls is equivalent to one of cubes. -/
theorem isEssentiallySurjective_cubesToPart : SSet.IsEssentiallySurjective (cubesToPart n) := by
  intro z
  obtain ⟨a, ha, e, he⟩ :=
    CubeCollage.exists_isEquivalenceEdge_toFrOp (SSet.prop_of_mem_fullSubcomplex z.2)
  have hv : a ∈ (CubeCollage.cubesPart n).obj (op ⦋0⦌) := fun i ↦ by
    refine (congrArg CubeCollage.IsCubesVertex ?_).mpr ha
    exact (congrArg (fun g ↦ (CubeCollage.nerve n).map (Quiver.Hom.op g) a)
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans
        ((CubeCollage.nerve n).map_id_apply _ _)
  have hmem : e.edge ∈ (ballsPart n).obj (op ⦋1⦌) := fun i ↦ by
    fin_cases i
    · refine (congrArg IsCubeOrBallVertex ?_).mpr (SSet.prop_of_mem_fullSubcomplex z.2)
      refine Eq.trans (congrArg (fun φ ↦ (FrOp.{0} n).map (Quiver.Hom.op φ) e.edge)
        (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) by
          ext i; fin_cases i; rfl)) e.src_eq
    · refine (congrArg IsCubeOrBallVertex ?_).mpr (CubeCollage.isCubeOrBallVertex_toFrOp ha)
      refine Eq.trans (congrArg (fun φ ↦ (FrOp.{0} n).map (Quiver.Hom.op φ) e.edge)
        (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) by
          ext i; fin_cases i; rfl)) e.tgt_eq
  exact ⟨⟨a, hv⟩, SSet.Edge.mk (⟨e.edge, hmem⟩ : (ballsPart n : SSet.{0}) _⦋1⦌)
      (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq),
    SSet.isEquivalenceEdge_fullSubcomplex _ (SSet.isEquivalenceEdge_of_edge_eq rfl he)⟩

variable {F : SegalGamma ⥤ SSet.{u}} (G : NerveSection (partToGamma n) F)

/-- In a commuting square of families of cubes and balls whose verticals are inverted, the lower
side is inverted if the upper one is. -/
theorem isEquivalenceEdge_of_square (hF : ∀ c, SSet.Quasicategory (F.obj c))
    {A B A' B' : FrFam.{0} n} {f : A ⟶ B} {f' : A' ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'}
    (w : f ≫ b = a ≫ f') (hA : ∀ j, (A.piece j).IsCubeOrBall)
    (hB : ∀ j, (B.piece j).IsCubeOrBall) (hA' : ∀ j, (A'.piece j).IsCubeOrBall)
    (hB' : ∀ j, (B'.piece j).IsCubeOrBall)
    (ha : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (G.app (m := op ⦋1⦌)
      (partChain (m := op ⦋1⦌) (ComposableArrows.mk₁ a) (isCubeOrBall_mk₁ a hA hA')))))
    (hb : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (G.app (m := op ⦋1⦌)
      (partChain (m := op ⦋1⦌) (ComposableArrows.mk₁ b) (isCubeOrBall_mk₁ b hB hB')))))
    (hf : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (G.app (m := op ⦋1⦌)
      (partChain (m := op ⦋1⦌) (ComposableArrows.mk₁ f) (isCubeOrBall_mk₁ f hA hB))))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (G.app (m := op ⦋1⦌)
      (partChain (m := op ⦋1⦌) (ComposableArrows.mk₁ f') (isCubeOrBall_mk₁ f' hA' hB')))) := by
  let X : (ballsPart n : SSet.{0}) _⦋2⦌ :=
    partChain (m := op ⦋2⦌) (ComposableArrows.mk₂ f b) (isCubeOrBall_mk₂ f b hA hB hB')
  let Y : (ballsPart n : SSet.{0}) _⦋2⦌ :=
    partChain (m := op ⦋2⦌) (ComposableArrows.mk₂ a f') (isCubeOrBall_mk₂ a f' hA hA' hB')
  have face : ∀ {t : ComposableArrows (FrFam.{0} n) 2} (ht) (j : Fin 3)
      {c : ComposableArrows (FrFam.{0} n) 1} (hc), (CategoryTheory.nerve _).δ j t = c →
      (ballsPart n : SSet.{0}).δ j (partChain (m := op ⦋2⦌) t ht) =
        partChain (m := op ⦋1⦌) c hc := by
    rintro t ht j c hc rfl
    exact Subtype.ext (SSet.δ_naturality_apply (FrOp.ofNerve n) j t).symm
  have hXY : (ballsPart n : SSet.{0}).δ 1 X = (ballsPart n : SSet.{0}).δ 1 Y :=
    have hc := isCubeOrBall_mk₁ (a ≫ f') hA hB'
    (face _ 1 hc ((nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁ w))).trans
      (face _ 1 hc (nerve.δ₁_mk₂_eq _ _)).symm
  have hX := (NerveSection.isEquivalenceEdge_δ_one_iff hF G X
    (NerveSection.isEquivalenceEdge_app_congr (s := G)
      (face _ 0 (isCubeOrBall_mk₁ b hB hB') (nerve.δ₀_mk₂_eq _ _)).symm hb)).2
    (SSet.isEquivalenceEdge_mk'_app (NerveSection.isEquivalenceEdge_app_congr (s := G)
      (face _ 2 (isCubeOrBall_mk₁ f hA hB) (nerve.δ₂_mk₂_eq _ _)).symm hf) _)
  exact NerveSection.isEquivalenceEdge_app_congr (s := G)
    (face _ 0 (isCubeOrBall_mk₁ f' hA' hB') (nerve.δ₀_mk₂_eq _ _))
    ((NerveSection.isEquivalenceEdge_δ_zero_iff hF G Y
      (NerveSection.isEquivalenceEdge_app_congr (s := G)
        (face _ 2 (isCubeOrBall_mk₁ a hA hA') (nerve.δ₂_mk₂_eq _ _)).symm ha)).2
      (NerveSection.isEquivalenceEdge_app_congr (s := G) hXY hX))

variable (hF : ∀ c, SSet.Quasicategory (F.obj c))
  (hG : ∀ x : (ballsPart n : SSet.{0}) _⦋1⦌, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' x) →
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (G.app (m := op ⦋1⦌) x)))
  (hp : ∀ {k m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e),
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (G.app (m := op ⦋1⦌)
      ((cubesToPart n).app _ (CubeCollage.projEdge n he)))))

include hF hG hp in
/-- A section over families of cubes and balls that inverts equivalences and projections of
cubes inverts projections of discs. -/
theorem isEquivalenceEdge_discProj {k m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (G.app (m := op ⦋1⦌)
      ((discsToPart n).app _ (coherentEdge (discProj n he))))) := by
  let b : Emb1 (Sum.inr (FramedManifold.ball n) : Piece n) (Sum.inl 1) :=
    Emb1.partToCube (Emb1.mapsPart_one_ball n)
  have heq : ∀ l, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (G.app (m := op ⦋1⦌)
      (partChain (m := op ⦋1⦌) (ComposableArrows.mk₁ (cubesToBalls n l))
        (isCubeOrBall_mk₁ _ (isCubeOrBall_cubes l) (isCubeOrBall_ballsFam l))))) := by
    intro l
    refine hG _ (SSet.isEquivalenceEdge_fullSubcomplex _ ?_)
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) rfl
      (FrFam.isEquivalenceEdge_ofNerve_mk₁ (cubesToBalls n l) (FrFam.mapPieces fun _ ↦ b) ?_ ?_)
    · rw [cubesToBalls, FrFam.mapPieces_comp]
      exact FrFam.joined_mapPieces fun _ ↦ (Emb1.joined_cubeToBall n).2
    · rw [cubesToBalls, FrFam.mapPieces_comp]
      exact FrFam.joined_mapPieces fun _ ↦ (Emb1.joined_cubeToBall n).1
  have hproj : (cubesToPart n).app _ (CubeCollage.projEdge n he) =
      partChain (m := op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.partProj (CubeCollage.cubes n k) he))
        (isCubeOrBall_mk₁ _ (isCubeOrBall_cubes k) (isCubeOrBall_cubes m)) := by
    refine Subtype.ext (Canon.edge_ext (C := FrFam.{0} n) rfl rfl (heq_of_eq ?_))
    refine (congrArg (fun v ↦ (TopCat.toSSet.map (CubeCollage.homMap (CubeCollage.cubesObj n k)
      (CubeCollage.cubesObj n m))).app _ v) (Canon.edgeMap_coherentEdge (CubeCollage.homVertex
        (CubeCollage.partProjHom (CubeCollage.cubesObj n k) he)))).trans ?_
    exact (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun _ ↦ rfl)
  exact NerveSection.isEquivalenceEdge_app_congr (s := G) (discsToPart_discProj he).symm
    (isEquivalenceEdge_of_square G hF (partProj_comp_cubesToBalls he) (isCubeOrBall_cubes k)
      (isCubeOrBall_cubes m) (isCubeOrBall_ballsFam k) (isCubeOrBall_ballsFam m) (heq k) (heq m)
      (NerveSection.isEquivalenceEdge_app_congr (s := G) hproj (hp he)))

include hF hG hp in
/-- A section over families of cubes and balls that inverts equivalences and projections of
cubes inverts the edges of little discs over inert maps. -/
theorem isEquivalenceEdge_discsToPart_of_isInert (x : (LittleDiscs.nerve n) _⦋1⦌)
    (hx : SegalGamma.IsInert (NerveSection.chain (LittleDiscs.toGamma n) x).hom) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (G.app (m := op ⦋1⦌) ((discsToPart n).app _ x))) := by
  obtain ⟨X, Y, a, rfl⟩ : ∃ (X Y : SegalGamma) (a : (LittleDiscs.of (n := n) X ⟶[SSet.{0}]
      LittleDiscs.of Y).obj (op ⦋0⦌)), coherentEdge a = x :=
    ⟨_, _, Canon.exists_coherentEdge_eq x rfl rfl⟩
  have hmap : SegalGamma.IsInert (RectilinearFamily.map a) :=
    (congrArg RectilinearFamily.map (Canon.edgeMap_coherentEdge a)) ▸ hx
  choose e he he' using hmap
  have hinj : Function.Injective e := fun i j h ↦ Option.some.inj ((he i).symm.trans (h ▸ he j))
  have hφ : RectilinearFamily.map a = SegalGamma.partProj e := by
    refine SegalGamma.Hom.ext (funext fun i ↦ ?_)
    by_cases h : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := h
      exact (he j).trans (Function.partialInv_left hinj j).symm
    · refine Eq.trans ?_ (SegalGamma.partProj_eq_none hinj (not_exists.1 h)).symm
      by_contra hne
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hne
      exact h ⟨j, (he' j i hj).symm⟩
  let b : (LittleDiscs.of (n := n) X ⟶[SSet.{0}] LittleDiscs.of Y).obj (op ⦋0⦌) :=
    discProj n hinj
  let P := LittleDiscs.mapPart n X Y (· = RectilinearFamily.map a)
  have hin : SegalGamma.IsInert (RectilinearFamily.map a) := fun j ↦ ⟨e j, he j, he' j⟩
  have hπ := (Canon.IsWeakEquivalence.bijective_mapπ₀
    (LittleDiscs.isContractibleSSet_mapPart_eq n hin)).1
      (a₁ := SSet.π₀.mk (⟨a, rfl⟩ : (P : SSet.{0}) _⦋0⦌))
      (a₂ := SSet.π₀.mk (⟨b, hφ.symm⟩ : (P : SSet.{0}) _⦋0⦌))
      (congrArg SSet.π₀.mk (SSet.eq_of_isTerminal SSet.stdSimplex.isTerminalObj₀ _ _))
  obtain ⟨E⟩ := Canon.nonempty_edge_of_π₀_mk_eq hπ
  let H : SSet.Edge (X := (LittleDiscs.of (n := n) X ⟶[SSet.{0}] LittleDiscs.of Y)) a b :=
    E.map P.ι
  let t : (LittleDiscs.nerve n) _⦋2⦌ := Canon.coherentNerve.compositeTriangle
    ((eId SSet.{0} (LittleDiscs.of (n := n) X)).app (op ⦋0⦌) PUnit.unit) b
    (H.ofEq rfl (Canon.coherentTriangle.eId_comp_apply _).symm)
  let s : NerveSection (discsToPart n ≫ partToGamma n) F := G.pullback (discsToPart n)
  have h₀ : SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (s.app (m := op ⦋1⦌) ((LittleDiscs.nerve n).δ 0 t))) :=
    NerveSection.isEquivalenceEdge_app_congr (s := s)
      (Canon.coherentNerve.δ_zero_compositeTriangle _ _ _).symm
      (isEquivalenceEdge_discProj G hF hG hp hinj)
  have h₂ : SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (s.app (m := op ⦋1⦌) ((LittleDiscs.nerve n).δ 2 t))) := by
    refine NerveSection.isEquivalenceEdge_app_congr (s := s) ?_
      (NerveSection.isEquivalenceEdge_app_degenerate s
        ((LittleDiscs.nerve n).δ 1 (coherentEdge b)))
    refine Eq.trans ?_ (Canon.coherentNerve.δ_two_compositeTriangle _ _ _).symm
    refine Eq.trans ?_ (Canon.coherentNerve.σ_δ_one_coherentEdge b)
    exact congrArg (fun g ↦ (LittleDiscs.nerve n).map (Quiver.Hom.op g) _)
      (SimplexCategory.isTerminalZero.hom_ext _ _)
  exact NerveSection.isEquivalenceEdge_app_congr (s := s)
    (Canon.coherentNerve.δ_one_compositeTriangle _ _ _)
    ((NerveSection.isEquivalenceEdge_δ_zero_iff hF s t h₂).1 h₀)

end FactorizationHomology.Iterated
