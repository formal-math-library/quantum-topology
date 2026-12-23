import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.RoundTrip
import Canon.Bridge.Proofs.HigherCat.Completion.Comparison
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.Completion
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells
import Canon.CobordismLow.DimensionTwo.Proofs.FullyDualizableValue

/-!
# Completing an object with duals over a target

A symmetric monoidal `(n + 1)`-fold Segal space has a completion, value by value, which is
symmetric monoidal. If it has duals then the completion has them up to paths: in a complete space
an invertible higher morphism is a path, and the completion meets every component. So a map from
an object with duals to a complete target reaches, up to paths, the same objects as a map from a
complete one with duals.

## Main results

* `CobordismGeneral.DualPart.exists_isCompletion_isSymmetricMonoidalComplete`
* `CobordismGeneral.DualPart.hasDualCells_of_isCompletion`
* `CobordismGeneral.DualPart.exists_complete_hasDualCells_over`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace CobordismGeneral.DualPart

variable {n : ℕ}

section Adjoints

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

/-- A map to a bisimplicial space with complete rows of 1-morphisms which meets every component of
them carries adjoint pairs to adjunctions up to paths. -/
theorem admitsAdjointCells_of_surjective (hc : IsCompleteSegalSpace (Y' _⦋1⦌)) (φ : Y ⟶ Y')
    (hφ : Function.Surjective (SSet.mapπ₀ ((φ.app (op ⦋1⦌)).app (op ⦋0⦌))))
    (h : ∀ f, (∃ l, AdmitsAdjoints.IsAdjointPair Y l f) ∧
      ∃ r, AdmitsAdjoints.IsAdjointPair Y f r) :
    AdmitsAdjointCells Y' := fun f => by
  obtain ⟨c, hcf⟩ := hφ (SSet.π₀.mk f)
  obtain ⟨g, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hcf
  refine HasAdjointCells.congr hcf ?_
  have key : ∀ (a b : Fin 5) (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌) (e : HoArrow (Y _⦋1⦌)), e.IsIso →
      e.src = g → e.tgt = edgeOf Y ω a b →
      SSet.π₀.mk (edgeOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) a b) =
        SSet.π₀.mk (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) g) := fun a b ω e he hs ht => by
    rw [edgeOf_map, ← hs, ← ht]
    exact (CobordismLow.DimensionTwo.DualPart.π₀_eq_of_isIso_arrow hc (e.map (φ.app (op ⦋1⦌)))
      (he.map _)).symm
  obtain ⟨⟨l, ω₁, h₁, -, e₁, he₁, hs₁, ht₁⟩, r, ω₂, h₂, ⟨e₂, he₂, hs₂, ht₂⟩, -⟩ := h g
  exact ⟨⟨_, UnitCounitCell.map φ h₂, key 1 2 ω₂ e₂ he₂ hs₂ ht₂⟩,
    ⟨_, UnitCounitCell.map φ h₁, key 2 3 ω₁ e₁ he₁ hs₁ ht₁⟩⟩

end Adjoints

/-- A symmetric monoidal functor on Segal's category with Kan levels, read as a diagram, is a
symmetric monoidal `n`-fold Segal space. -/
theorem isSymmetricMonoidalNFoldSegalSpace_toGammaSpace
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hB : IsSymmetricMonoidal B)
    (kB : ∀ m K, SSet.KanComplex ((B.obj m).obj K)) :
    (toGammaSpace B).IsSymmetricMonoidalNFoldSegalSpace := by
  refine ⟨fun m => (canon_isNFoldSegalSpace (hB.1 m) (kB m)).of_levelwise
    (F := (toGammaSpaceLevel B m).inv)
    (fun K => Canon.IsWeakEquivalence.of_isIso ((toGammaSpaceLevel B m).inv.app K))
    fun K => kB m K, fun m k => ?_⟩
  have e : (fun β : Fin m => ((toGammaSpace B).levelMap (Canon.SegalGamma.proj m β)).app k) =
      fun β : Fin m => (B.map (SegalGamma.segalMorphism m β)).app k := funext fun β => by
    rw [← toCanonGamma_map_segalMorphism]
    change (B.map (fromCanonGamma.map (toCanonGamma.map _))).app k ≫ (B.obj (1 : ℕ)).map (𝟙 k) = _
    rw [fromCanonGamma_map_toCanonGamma, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  refine (isWeakEquivalence_iff _).2 ?_
  rw [Canon.GammaSpace.segalMap, e]
  exact hB.2 m k

/-- A symmetric monoidal `(n + 1)`-fold Segal space has a replacement with a completion at every
value, which is symmetric monoidal complete. -/
theorem exists_isCompletion_isSymmetricMonoidalComplete
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hB : IsSymmetricMonoidal B) :
    ∃ (B₂ : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (i : B ⟶ B₂),
      (∀ m, HigherCat.IsCompletion (i.app m)) ∧ IsSymmetricMonoidalComplete B₂ := by
  have hY := isSymmetricMonoidalNFoldSegalSpace_toGammaSpace hB
    fun m K => (hB.1 m).1.kanComplex_obj 0 K.unop
  obtain ⟨B₂, η, hη⟩ := Canon.GammaSpace.exists_isCompletion hY.isNFold
  refine ⟨ofGammaSpace B₂,
    (HigherBord.fromToGammaSpace B).inv ≫
      Functor.whiskerLeft toCanonGamma (Functor.curry.map η), fun m => ?_,
    isSymmetricMonoidalComplete_ofGammaSpace
      (hη.isSymmetricMonoidalCompleteNFoldSegalSpace hY)⟩
  exact HigherCat.IsCompletion.levelwise_comp
    ⟨isNFoldSegal_of_canon (hY.isNFold m), isCompleteNFoldSegal_of_canon (hη.level m).isComplete,
      isDwyerKanEquivalence_of_universal (hη.level m)⟩
    (fun K => (hB.1 m).1.kanComplex_obj 0 K.unop) (fun K => (hY.isNFold m).isKan K)
    fun K => isWeakEquivalence_of_isIso (((HigherBord.fromToGammaSpace B).inv.app m).app K)

/-- A completion, value by value, of an object with duals has duals up to paths. -/
theorem hasDualCells_of_isCompletion {B B₂ : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (i : B ⟶ B₂) (hi : ∀ m, HigherCat.IsCompletion (i.app m)) (hd : HasDuals B) :
    HasDualCells B₂ :=
  ⟨admitsAdjointCells_of_surjective
      (isCompleteSegalSpace_cells_row (X := deloopingSpace B₂) (show 1 < n + 2 by omega)
        (satisfiesCSS_deloopingSpace_succ (i := 0) fun m => (hi m).2.1.2.2 0) _)
      (cellsMap 1 ((deloopingSpaceFunctor (n + 1)).map i)) ((hi _).surjective_mapπ₀ _) hd.1,
    fun j hj hjn => admitsAdjointCells_of_surjective
      (isCompleteSegalSpace_cells_row hjn ((hi (1 : ℕ)).2.1.2.2 _) _)
      (cellsMap j (i.app (1 : ℕ))) ((hi _).surjective_mapπ₀ _) (hd.2 j hj hjn)⟩

/-- Every map from a symmetric monoidal `(n + 1)`-fold Segal space with duals to a symmetric
monoidal complete one reaches, up to paths, the same objects as a map from a symmetric monoidal
complete one with duals. -/
theorem exists_complete_hasDualCells_over {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (hC : IsSymmetricMonoidalComplete C) {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (hB : IsSymmetricMonoidal B) (hd : HasDuals B) (F : B ⟶ C) :
    ∃ (B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (F' : B' ⟶ C),
      IsSymmetricMonoidalComplete B' ∧ HasDualCells B' ∧ HasDuals B' ∧
        ∀ m K (b : ((B.obj m).obj K) _⦋0⦌), ∃ b',
          SSet.π₀.mk (((F'.app m).app K).app (op ⦋0⦌) b') =
            SSet.π₀.mk (((F.app m).app K).app (op ⦋0⦌) b) := by
  obtain ⟨B₂, i, hi, hB₂⟩ := exists_isCompletion_isSymmetricMonoidalComplete hB
  have kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K) := fun m K => (hC.2 m).2.1 K.unop
  have kB : ∀ m K, SSet.KanComplex ((B₂.obj m).obj K) := fun m K => (hB₂.2 m).2.1 K.unop
  obtain ⟨T, s, hs, hT, kT⟩ := exists_isInjectivelyFibrant (symmMonoidalFun.resolution C)
    fun _ _ => inferInstance
  let r := symmMonoidalFun.resolutionUnit C ≫ s
  have hr : ∀ m K, IsWeakEquivalence ((r.app m).app K) :=
    fun m K => (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app C m K).comp (hs m K)
  obtain ⟨g, -, hg, -⟩ := exists_extension_of_isCompletion (𝟙 B) i
    (fun _ _ => isWeakEquivalence_of_isIso _) hi
    (fun m => (canon_isCompleteNFoldSegalSpace (hC.2 m)).of_levelwise (F := r.app m)
      (fun K => (isWeakEquivalence_iff _).2 (hr m K)) (kT m))
    hT (F ≫ r)
  have kD : ∀ m K, SSet.KanComplex
      (((CobordismLow.DimensionTwo.levelwiseHoPullback r g).obj m).obj K) := fun m K =>
    have := kB m K
    have := kC m K
    have := kT m K
    kanComplex_hoPullback _ _
  let snd := CobordismLow.DimensionTwo.levelwiseHoPullback.snd r g
  have hsnd : ∀ m K, IsWeakEquivalence ((snd.app m).app K) := fun m K =>
    have := kB m K
    have := kC m K
    have := kT m K
    isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence (hr m K) _
  have hD : HasDualCells (CobordismLow.DimensionTwo.levelwiseHoPullback r g) :=
    (hasDualCells_iff_of_isWeakEquivalence snd kD kB hsnd).2
      (hasDualCells_of_isCompletion i hi hd)
  refine ⟨_, CobordismLow.DimensionTwo.levelwiseHoPullback.fst r g,
    ⟨(isSymmetricMonoidal_iff_of_levelwise snd kD kB hsnd).2 hB₂.1, fun m =>
      (isCompleteNFoldSegal_iff_of_levelwise (snd.app m) (kD m) (kB m) (hsnd m)).2 (hB₂.2 m)⟩,
    hD, hD.hasDuals kD, fun m K b => ?_⟩
  obtain ⟨c, hc⟩ := (hsnd m K).bijective_mapπ₀.2
    (SSet.π₀.mk (((i.app m).app K).app (op ⦋0⦌) b))
  obtain ⟨v, rfl⟩ := c.mk_surjective
  refine ⟨v, ?_⟩
  have := kC m K
  refine (hr m K).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine (π₀_mk_app_fst_eq _ _ v).trans ?_
  refine ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ ((g.app m).app K))
    ((SSet.mapπ₀_mk _ v).symm.trans hc)).trans (SSet.mapπ₀_mk _ _))).trans ?_
  exact Canon.IsHomotopic.π₀_mk_eq (hg m K) b

end CobordismGeneral.DualPart
