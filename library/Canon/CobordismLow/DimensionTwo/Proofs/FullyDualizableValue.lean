import Canon.Bridge.Proofs.HigherBord.Smoothing.FramedTuples
import Canon.Bridge.Proofs.HigherCat.Duals.Completion
import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Monoidal
import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow
import Canon.Lemmas.HigherCat.HoPullbackEnds

/-!
# Values of framed field theories come from an object with duals

A field theory is, up to a weak equivalence of its target, a natural map out of the completion of
the framed bordisms, which has duals. Pulled back to the target, this completion is an object with
duals over the target, whose image meets the component of every value of the theory.

## Main results

* `CobordismLow.DimensionTwo.exists_hasDualCells_value`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord

namespace CobordismLow.DimensionTwo

variable {n : ℕ}

section Pullback

variable {B C T : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (r : C ⟶ T) (g : B ⟶ T)

/-- The homotopy fibre products, at every value and level, of two natural maps into one functor. -/
noncomputable def levelwiseHoPullback : SegalGamma ⥤ NUpleSimplicialSpace.{u} n where
  obj m := hoPullbackFunctor (r.app m) (g.app m)
  map a := hoPullbackFunctor.map (C.map a) (B.map a) (T.map a) (r.naturality a).symm
    (g.naturality a).symm
  map_id m := by
    ext K : 2
    simp [hoPullbackFunctor.map, hoPullbackFunctor]
  map_comp a b := by
    ext K : 2
    dsimp only [hoPullbackFunctor.map, hoPullbackFunctor, NatTrans.comp_app]
    rw [hoPullback.map_comp]
    simp only [CategoryTheory.Functor.map_comp, NatTrans.comp_app]

/-- The first projection of the levelwise homotopy fibre product. -/
noncomputable def levelwiseHoPullback.fst : levelwiseHoPullback r g ⟶ C where
  app m := hoPullbackFunctor.fst (r.app m) (g.app m)
  naturality m k a := by
    ext K : 2
    exact hoPullback.map_fst ((C.map a).app K) ((B.map a).app K) ((T.map a).app K)
      (by rw [← NatTrans.comp_app, ← NatTrans.comp_app, r.naturality])
      (by rw [← NatTrans.comp_app, ← NatTrans.comp_app, g.naturality])

/-- The second projection of the levelwise homotopy fibre product. -/
noncomputable def levelwiseHoPullback.snd : levelwiseHoPullback r g ⟶ B where
  app m := hoPullbackFunctor.snd (r.app m) (g.app m)
  naturality m k a := by
    ext K : 2
    exact hoPullback.map_snd ((C.map a).app K) ((B.map a).app K) ((T.map a).app K)
      (by rw [← NatTrans.comp_app, ← NatTrans.comp_app, r.naturality])
      (by rw [← NatTrans.comp_app, ← NatTrans.comp_app, g.naturality])

end Pullback

/-- For a framed field theory `Z` in a symmetric monoidal complete `(n + 1)`-fold Segal space `C`
some symmetric monoidal object with duals over `C` meets the components of all the values of
`Z`. -/
theorem exists_hasDualCells_value (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1))
    (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) C).Obj) :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) (F : D ⟶ C),
      IsSymmetricMonoidal D ∧ HasDualCells D ∧
        ∀ m K (p : (((PBordFrGamma (n + 1) (n + 1)).obj m).obj K) _⦋0⦌), ∃ d,
          SSet.π₀.mk (((F.app m).app K).app (op ⦋0⦌) d) = SSet.π₀.mk
            ((coherentHom.evalAt
              (CategoryTheory.Prod.snd SegalGamma (Fin (n + 1) → SimplexCategory)ᵒᵖ)
              (F := Functor.uncurry.obj (PBordFrGamma (n + 1) (n + 1)))
              (G := Functor.uncurry.obj C) ((m, K) : SegalGamma × _) p).app (op ⦋0⦌) Z) := by
  have hY := Canon.isSymmetricMonoidalNFoldSegalSpace_pBordFr (n + 1)
  obtain ⟨B, η, hη⟩ := Canon.GammaSpace.exists_isCompletion hY.isNFold
  have hB := hη.isSymmetricMonoidalCompleteNFoldSegalSpace hY
  have kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K) := fun m K => (hC.2 m).2.1 K.unop
  obtain ⟨T, s, hs, hT, kT⟩ := exists_isInjectivelyFibrant (symmMonoidalFun.resolution C)
    fun _ _ => inferInstance
  let r := symmMonoidalFun.resolutionUnit C ≫ s
  have hr : ∀ m K, IsWeakEquivalence ((r.app m).app K) :=
    fun m K => (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app C m K).comp (hs m K)
  obtain ⟨g, -, hg, -⟩ := exists_extension_of_isCompletion (framedComparison (n + 1))
    (Functor.whiskerLeft toCanonGamma (Functor.curry.map η))
    (isWeakEquivalence_framedComparison_app (n + 1))
    (fun m => ⟨isNFoldSegal_of_canon (hY.isNFold m),
      isCompleteNFoldSegal_of_canon (hη.level m).isComplete,
      isDwyerKanEquivalence_of_universal (hη.level m)⟩)
    (fun m => (canon_isCompleteNFoldSegalSpace (hC.2 m)).of_levelwise
      (F := (symmMonoidalFun.resolutionUnit C ≫ s).app m)
      (fun K => (isWeakEquivalence_iff _).2 (hr m K)) (kT m))
    hT (symmMonoidalFun.strictify Z ≫ s)
  have kB : ∀ m K, SSet.KanComplex (((toCanonGamma ⋙ Functor.curry.obj B).obj m).obj K) :=
    fun m K =>
    (hB.isNFold _).isKan K
  have kD : ∀ m K, SSet.KanComplex (((levelwiseHoPullback r g).obj m).obj K) := fun m K =>
    have := kB m K
    have := kC m K
    have := kT m K
    kanComplex_hoPullback _ _
  have hsnd : ∀ m K, IsWeakEquivalence (((levelwiseHoPullback.snd r g).app m).app K) := fun m K =>
    have := kB m K
    have := kC m K
    have := kT m K
    isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence (hr m K) _
  refine ⟨_, levelwiseHoPullback.fst r g,
    (isSymmetricMonoidal_iff_of_levelwise (levelwiseHoPullback.snd r g) kD kB hsnd).2
      (isSymmetricMonoidalComplete_ofGammaSpace hB).1,
    (hasDualCells_iff_of_isWeakEquivalence (levelwiseHoPullback.snd r g) kD kB hsnd).2
      (hasDualCells_pBordFr hη), fun m K p => ?_⟩
  let b := (((Functor.whiskerLeft toCanonGamma (Functor.curry.map η)).app m).app K).app (op ⦋0⦌)
    ((((framedComparison (n + 1)).app m).app K).app (op ⦋0⦌) p)
  obtain ⟨c, hc⟩ := (hsnd m K).bijective_mapπ₀.2 (SSet.π₀.mk b)
  obtain ⟨v, rfl⟩ := c.mk_surjective
  refine ⟨v, ?_⟩
  have := kC m K
  refine (hr m K).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine (π₀_mk_app_fst_eq _ _ v).trans ?_
  refine ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ ((g.app m).app K))
    ((SSet.mapπ₀_mk _ v).symm.trans hc)).trans (SSet.mapπ₀_mk _ b))).trans ?_
  have e₁ := Canon.IsHomotopic.π₀_mk_eq (hg m K) p
  have e₂ := congrArg (SSet.mapπ₀ ((s.app m).app K))
    (symmMonoidalFun.π₀_mk_strictify Z m K p)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e₂
  exact e₁.trans e₂

end CobordismLow.DimensionTwo
