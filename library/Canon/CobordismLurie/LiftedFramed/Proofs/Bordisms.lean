import Canon.Bridge.Proofs.HigherCat.SegalSpaceUlift
import Canon.CobordismLurie.Completion.Proofs.Universe
import Canon.CobordismLurie.DualizablePart.Proofs.Universal
import Canon.CobordismLurie.Framed.Proofs.Bordisms
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.UniverseLift

/-!
# Completions of lifted bordisms

A completion of a small `n`-fold Segal space stays one in every universe, as its universal
property does.  So the lift of a small `Γ`-object that receives a levelwise weak equivalence from
the framed bordisms has a completion which is the lift of one with duals, and every completion of
the lift is symmetric monoidal complete and has duals.

## Main results

* `CobordismLurie.LiftedFramed.isCompletion_uliftFunctor`
* `CobordismLurie.LiftedFramed.exists_isCompletion_liftGamma_of_framed`
* `CobordismLurie.LiftedFramed.isSymmetricMonoidalComplete_and_hasDuals_of_framed`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord
open CobordismLurie.AnyUniverse

noncomputable section

namespace CobordismLurie.LiftedFramed

/-- A universal completion of a small `n`-fold Segal space is a completion in every universe. -/
theorem isCompletion_uliftFunctor {n : ℕ} {X Y : Canon.MultiSimplicialSpace.{0} n} {η : X ⟶ Y}
    (hη : Canon.MultiSimplicialSpace.IsCompletion η) :
    HigherCat.IsCompletion (Functor.whiskerRight η SSet.uliftFunctor.{w, 0}) := by
  have hX := hη.isNFold.uliftFunctor
  have hY := isCompleteNFoldSegal_uliftFunctor.{w}
    (isCompleteNFoldSegal_of_canon hη.isComplete)
  exact ⟨isNFoldSegal_of_canon hX, hY, isDwyerKanEquivalence_of_universal
    ⟨hX, canon_isCompleteNFoldSegalSpace hY,
      fun _ hZ hZ' => hη.isWeakEquivalence_precomp_ulift hZ hZ'⟩⟩

/-- The lift keeps adjoints up to paths. -/
theorem admitsAdjointCells_uliftFunctor {N j : ℕ} {Z : NUpleSimplicialSpace.{0} N}
    (h : AdmitsAdjointCells (Z.cells j)) :
    AdmitsAdjointCells (NUpleSimplicialSpace.cells j (Z ⋙ SSet.uliftFunctor.{w})) := by
  rintro ⟨f⟩
  obtain ⟨⟨ω, hω, e⟩, ω', hω', e'⟩ := h f
  exact ⟨⟨ULift.up ω, isAdjunctionCell_ulift.{w} _ hω, congrArg uliftπ₀.{w} e⟩,
    ULift.up ω', isAdjunctionCell_ulift.{w} _ hω', congrArg uliftπ₀.{w} e'⟩

/-- A small symmetric monoidal complete `Γ`-object with duals lifts to one with duals up to
paths. -/
theorem hasDualCells_liftGamma {d : ℕ} {Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)}
    (hZ : IsSymmetricMonoidalComplete Z) (hd : HasDuals Z) : HasDualCells (liftGamma.{w} Z) :=
  have h := DualizablePart.hasDualCells_of_hasDuals hZ hd
  ⟨admitsAdjointCells_uliftFunctor h.1,
    fun j hj hjn => admitsAdjointCells_uliftFunctor (h.2 j hj hjn)⟩

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- A `Γ`-object that receives a levelwise weak equivalence from the framed bordisms has a
symmetric monoidal replacement with Kan levels. -/
theorem exists_replacement_of_framed (t : PBordFrGamma n n ⟶ A)
    (ht : ∀ m K, IsWeakEquivalence ((t.app m).app K)) (hn : 1 ≤ n) :
    ∃ (S : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (c : A ⟶ S),
      (∀ m K, IsWeakEquivalence ((c.app m).app K)) ∧ IsSymmetricMonoidal S ∧
        ∀ m K, SSet.KanComplex ((S.obj m).obj K) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨P, B, j, i, hj, hi⟩ := Framed.exists_isCompletion_of_framed t ht hn
  have kP : ∀ m K, SSet.KanComplex ((P.obj m).obj K) :=
    fun m K => (hi m).1.1.kanComplex_obj 0 K.unop
  have hP : IsSymmetricMonoidal P :=
    (HigherBord.isSymmetricMonoidal_of_isCompletion_pBordGamma_proved (d + 1)).2.2.2.1 P (t ≫ j)
      (fun m K => (ht m K).comp (hj m K)) kP
  exact ⟨P, j, hj, hP, kP⟩

/-- The lift of a `Γ`-object that receives a levelwise weak equivalence from the framed bordisms
has a completion that is the lift of a symmetric monoidal complete one with duals. -/
theorem exists_isCompletion_liftGamma_of_framed (t : PBordFrGamma n n ⟶ A)
    (ht : ∀ m K, IsWeakEquivalence ((t.app m).app K)) (hn : 1 ≤ n) :
    ∃ (B₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : liftGamma.{w} A ⟶ liftGamma.{w} B₀),
      IsCompletionOfGamma k ∧ IsSymmetricMonoidalComplete B₀ ∧ HasDuals B₀ := by
  obtain ⟨S, c, hc, hS, kS⟩ := exists_replacement_of_framed t ht hn
  have hY := Completion.isSymmetricMonoidal_toGammaSpace hS kS
  obtain ⟨B, η, hη⟩ := Canon.GammaSpace.exists_isCompletion hY.isNFold
  let L := (Functor.whiskeringRight SegalGamma _ _).obj
    ((Functor.whiskeringRight (Fin n → SimplexCategory)ᵒᵖ _ _).obj SSet.uliftFunctor.{w, 0})
  let j : A ⟶ ofGammaSpace (toGammaSpace S) := c ≫ Completion.toDiagramAndBack S
  let i : ofGammaSpace (toGammaSpace S) ⟶ ofGammaSpace B :=
    Functor.whiskerLeft toCanonGamma (Functor.curry.map η)
  have hj := Completion.isWeakEquivalence_comp_toDiagramAndBack c hc
  have hi : ∀ m, HigherCat.IsCompletion (i.app m) := fun m =>
    ⟨isNFoldSegal_of_canon (hY.isNFold m), isCompleteNFoldSegal_of_canon (hη.level m).isComplete,
      isDwyerKanEquivalence_of_universal (hη.level m)⟩
  obtain ⟨hB, hd⟩ := Framed.isSymmetricMonoidalComplete_and_hasDuals_of_framed t ht hn j i hj hi
  exact ⟨_, L.map j ≫ L.map i, ⟨_, L.map j, L.map i, rfl,
    fun m K => CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map (hj m K),
    fun m => isCompletion_uliftFunctor (hη.level m)⟩, hB, hd⟩

/-- Every completion of the lift of a `Γ`-object that receives a levelwise weak equivalence from
the framed bordisms is a symmetric monoidal complete `n`-fold Segal space with duals. -/
theorem isSymmetricMonoidalComplete_and_hasDuals_of_framed (t : PBordFrGamma n n ⟶ A)
    (ht : ∀ m K, IsWeakEquivalence ((t.app m).app K)) (hn : 1 ≤ n)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} {k : liftGamma.{w} A ⟶ B}
    (hk : IsCompletionOfGamma k) : IsSymmetricMonoidalComplete B ∧ HasDuals B := by
  obtain ⟨S, c, hc, hS, kS⟩ := exists_replacement_of_framed t ht hn
  have hB := Completion.isSymmetricMonoidalComplete_of_isCompletionOfGamma_liftGamma c hc hS kS hk
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨B₀, k₀, ⟨P₀, j₀, i₀, -, hj₀, hi₀⟩, hB₀, hd₀⟩ :=
    exists_isCompletion_liftGamma_of_framed.{w} t ht hn
  obtain ⟨P, j, i, -, hj, hi⟩ := hk
  have hd : HasDualCells B :=
    (iff_of_isCompletion (H := HasDualCells)
      (fun f kX kY hf => hasDualCells_iff_of_isWeakEquivalence f kX kY hf)
      j i j₀ i₀ hj hi hj₀ hi₀).2 (hasDualCells_liftGamma hB₀ hd₀)
  exact ⟨hB, hd.hasDuals fun m K => (hB.2 m).2.1 K.unop⟩

end CobordismLurie.LiftedFramed
