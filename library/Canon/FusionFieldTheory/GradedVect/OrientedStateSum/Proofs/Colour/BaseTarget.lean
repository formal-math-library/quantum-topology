/-
The base change to the model of the truncation of a target.
-/
import Canon.Bridge.Proofs.HigherCat.Completion.Extension
import Canon.CobordismGeneral.Slices.Proofs.Reindex
import Canon.CobordismGeneral.Slices.Proofs.TruncationDuals
import Canon.CobordismGeneral.Values.Proofs.Reverse.Duals
import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.CobordismLow.Powers.Proofs.Transfer
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ForgetFibres
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.Target

/-!
# The model of the truncation as a base

A symmetric monoidal complete target `D` with three directions maps by a levelwise injective weak
equivalence `Φ` to an injectively fibrant one, and the base of the two-stage undercategory of
the latter maps to the model of the truncation of `D`, extending the unit of that model. The
model is again complete and has duals when `D` has, its objects fill the boundaries of dimension
at least five when `D` lies in a presented target as a union of components, and forgetting to it
has homotopy fibres on objects filling those of dimension at least four.

## Main results

* `FusionFieldTheory.Colour.hasDuals_of_isWeakEquivalence`: duals along levelwise equivalences.
* `FusionFieldTheory.Colour.hasDuals_curry_model`, `exists_filler_objectIndex_model`: the model.
* `FusionFieldTheory.Colour.exists_injectivelyFibrant_mono`: the fibrant replacement.
* `FusionFieldTheory.Colour.exists_baseRetraction`: **the base over the model.**
* `FusionFieldTheory.Colour.isInjectivelyFibrant_uncurry_firstTwo`, `exists_targetRetraction`:
  the target over the model.
* `FusionFieldTheory.Colour.unit_targetRetraction_comp`: the model pushed to the base change.
* `FusionFieldTheory.Colour.liftsFrom_forget_baseRetraction`: forgetting to the model.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.Local (Index model)
open CobordismLow.DualLink (IsComponentInclusion)
open HigherCat.NUpleSimplicialSpace (truncation)
open FusionFieldTheory.Extension (modelUnit isWeakEquivalence_modelUnit)

noncomputable section

namespace FusionFieldTheory.Colour

/-- In a complete target duals are duals up to paths. -/
theorem hasDualCells_of_hasDuals {n : ℕ} (hn : 0 < n)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) : HasDualCells C :=
  ⟨CobordismGeneral.Values.admitsAdjointCells_of_forall_isAdjointPair
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (j := 1) (by omega)
      (CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ (i := ⟨0, hn⟩)
        fun m ↦ (hC.2 m).2.2 _) _) hd.1,
    fun j hj hjn ↦ CobordismGeneral.Values.admitsAdjointCells_of_forall_isAdjointPair
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hjn ((hC.2 _).2.2 _) _)
      (hd.2 j hj hjn)⟩

/-- Duals pass along levelwise weak equivalences of complete targets. -/
theorem hasDuals_of_isWeakEquivalence {n : ℕ} (hn : 0 < n)
    {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : IsSymmetricMonoidalComplete C)
    (hC' : IsSymmetricMonoidalComplete C') (F : C ⟶ C')
    (hF : ∀ m K, HigherCat.IsWeakEquivalence ((F.app m).app K)) (hd : HasDuals C) :
    HasDuals C' :=
  ((hasDualCells_iff_of_isWeakEquivalence F (fun m K ↦ (hC.2 m).2.1 K.unop)
    (fun m K ↦ (hC'.2 m).2.1 K.unop) hF).1 (hasDualCells_of_hasDuals hn hC hd)).hasDuals
    fun m K ↦ (hC'.2 m).2.1 K.unop

/-- The model of a target with duals has duals. -/
theorem hasDuals_curry_model {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) :
    HasDuals (Functor.curry.obj (model C)) :=
  hasDuals_of_isWeakEquivalence two_pos hC
    (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) (modelUnit C)
    (isWeakEquivalence_modelUnit C) hd

variable {k : Type} [Field k] [PerfectField k] {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The objects of the model of the truncation of a union of components of a presented target
fill the boundaries of dimension at least five. -/
theorem exists_filler_objectIndex_model (P : TensorCat.TCPresentation k A) {ι : D ⟶ A}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K)) (hD : IsSymmetricMonoidalComplete D) :
    ∀ n, 5 ≤ n → ∀ F : (∂Δ[n] : SSet.{0}) ⟶ (Functor.uncurry.obj (Functor.curry.obj
        (model (D ⋙ truncation 2 1)))).obj (CobordismLow.objectIndex 2),
      ∃ s, ∂Δ[n].ι ≫ s = F := by
  intro n hn
  let C := D ⋙ truncation 2 1
  have hC := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hD
  have : SSet.KanComplex ((Functor.uncurry.obj C).obj (CobordismLow.objectIndex 2)) :=
    (hC.2 _).2.1 _
  have : SSet.KanComplex ((Functor.uncurry.obj (Functor.curry.obj (model C))).obj
      (CobordismLow.objectIndex 2)) :=
    ((CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC).2 _).2.1 _
  exact ((isWeakEquivalence_modelUnit C (CobordismLow.objectIndex 2).1
    (CobordismLow.objectIndex 2).2).exists_comp_eq_iff
      (K := (Functor.uncurry.obj C).obj (CobordismLow.objectIndex 2))
      (L := (Functor.uncurry.obj (Functor.curry.obj (model C))).obj (CobordismLow.objectIndex 2))
      _).1
    (TwoDim.exists_filler_objectIndex hι (Core.isTruncatedSpace_core P) n hn)

/-- A complete target maps by a levelwise injective weak equivalence to one whose diagram is
injectively fibrant. -/
theorem exists_injectivelyFibrant_mono (hD : IsSymmetricMonoidalComplete D) :
    ∃ (Z : Canon.GammaSpace.{0} 3) (Φ : D ⟶ ofGammaSpace Z),
      Z.IsSymmetricMonoidalCompleteNFoldSegalSpace ∧ Canon.IsInjectivelyFibrant Z ∧
        (∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K)) ∧
        ∀ m K, Mono ((Φ.app m).app K) := by
  let B := toGammaSpace D
  let η : B ⟶ Canon.InjectiveReplacement.obj B := Canon.InjectiveReplacement.unit B
  have hη : Canon.IsLevelwiseWeakEquivalence η :=
    Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit B
  have hZ : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj B) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun p ↦ (hD.2 _).2.1 p.2.unop
  have hB := CobordismLow.Powers.isSymmetricMonoidalCompleteNFoldSegalSpace_toGammaSpace hD
  let e : D ≅ ofGammaSpace B :=
    NatIso.ofComponents (fun m ↦ (toGammaSpaceLevel D m).symm) fun {m l} f ↦ by
      refine NatTrans.ext (funext fun K ↦ ?_)
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change _ = (D.map (fromCanonGamma.map (toCanonGamma.map f))).app K ≫ (D.obj l).map (𝟙 K)
      rw [fromCanonGamma_map_toCanonGamma, CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm
  refine ⟨_, e.hom ≫ Functor.whiskerLeft toCanonGamma (Functor.curry.map η),
    ⟨hB.toIsSymmetricMonoidalNFoldSegalSpace.of_levelwise hη hZ.kanComplex_obj,
      fun m ↦ (hB.isComplete m).of_levelwise
        (F := (Functor.curry.map η).app (Canon.SegalGamma.mk m))
        (fun K ↦ hη (Canon.SegalGamma.mk m, K)) fun _ ↦ hZ.kanComplex_obj _⟩, hZ,
    fun m K ↦ (isWeakEquivalence_of_isIso _).comp
      ((isWeakEquivalence_iff _).1 (hη (toCanonGamma.obj m, K))), fun m K ↦ ?_⟩
  have : Mono η := Canon.InjectiveReplacement.mono_unit B
  have : IsIso ((e.hom.app m).app K) := NatIso.isIso_app_of_isIso (e.hom.app m) K
  exact mono_comp' (IsIso.mono_of_iso ((e.hom.app m).app K))
    ((NatTrans.mono_iff_mono_app η).1 ‹_› (toCanonGamma.obj m, K))

variable {Z : Canon.GammaSpace.{0} 3}

/-- **The base over the model.** The base of the two-stage undercategory maps to the model of the
truncation of the target, extending its unit. -/
theorem exists_baseRetraction (hD : IsSymmetricMonoidalComplete D)
    (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (Φ : D ⟶ ofGammaSpace Z)
    (hΦ : ∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K))
    (hmono : ∀ m K, Mono ((Φ.app m).app K)) :
    ∃ r : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj Z) ⟶
        Functor.curry.obj (model (D ⋙ truncation 2 1)),
      Functor.whiskerRight Φ (truncation 2 1) ≫
        CosliceTwo.doubleUnit (CosliceTwo.firstTwo.obj Z) ≫ r =
        modelUnit (D ⋙ truncation 2 1) := by
  let C := D ⋙ truncation 2 1
  let φ : C ⟶ CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj Z) :=
    Functor.whiskerRight Φ (truncation 2 1) ≫ CosliceTwo.doubleUnit (CosliceTwo.firstTwo.obj Z)
  have hC : CobordismLow.Local.IsTarget C :=
    CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hD)
  have hZ₂ : CobordismLow.Local.IsTarget (CosliceTwo.firstTwo.obj Z) :=
    CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
        (isSymmetricMonoidalComplete_ofGammaSpace hZ))
  let i := Functor.uncurry.map φ
  have : ∀ d, Mono (i.app d) := fun d ↦
    have := hmono d.1 ((appendZeroFunctor 2 1).op.obj d.2)
    mono_comp' (hmono d.1 ((appendZeroFunctor 2 1).op.obj d.2))
      (CosliceTwo.mono_doubleUnit_app (CosliceTwo.firstTwo.obj Z) d.1 d.2)
  obtain ⟨v, hv⟩ := CobordismLow.Local.isInjectivelyFibrant_model hC i
    (NatTrans.mono_of_mono_app _)
    (fun d ↦ (isWeakEquivalence_iff _).2
      ((hΦ _ _).comp (CosliceTwo.isWeakEquivalence_doubleUnit hZ₂ d.1 d.2)))
    (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))
  refine ⟨Functor.currying.unitIso.hom.app _ ≫ Functor.curry.map v, ?_⟩
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [modelUnit, ← hv, Functor.map_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Functor.curry.map v)
    (Functor.currying.unitIso.hom.naturality φ)).trans (Category.assoc _ _ _))

/-- The diagram of the first two directions of an injectively fibrant diagram is injectively
fibrant. -/
theorem isInjectivelyFibrant_uncurry_firstTwo (hZ' : Canon.IsInjectivelyFibrant Z) :
    Canon.IsInjectivelyFibrant (Functor.uncurry.obj (CosliceTwo.firstTwo.obj Z)) := by
  have h := hZ'.comp_equivalence (CobordismLow.Powers.indexEquivalence 3)
  have e : Functor.uncurry.obj (CosliceTwo.firstTwo.obj Z) ≅
      CobordismGeneral.Slices.appendLast 2 ⋙ (CobordismLow.Powers.indexEquivalence 3).functor ⋙ Z :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {p q} f ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change Z.map (X := (toCanonGamma.obj p.1, (appendZeroFunctor 2 1).op.obj p.2))
          (Y := (toCanonGamma.obj q.1, (appendZeroFunctor 2 1).op.obj p.2))
          (toCanonGamma.map f.1, 𝟙 _) ≫
        Z.map (X := (toCanonGamma.obj q.1, (appendZeroFunctor 2 1).op.obj p.2))
          (Y := (toCanonGamma.obj q.1, (appendZeroFunctor 2 1).op.obj q.2))
          (𝟙 _, (appendZeroFunctor 2 1).op.map f.2) = _
      rw [← Z.map_comp]
      exact congrArg Z.map (Prod.ext (Category.comp_id _) (Category.id_comp _))
  exact (Canon.IsInjectivelyFibrant.of_adjunction
    ((CobordismGeneral.Slices.appendLastAdjunction 2).whiskerLeft SSet.{0}) h).of_diagramIso e.symm

/-- **The target over the model.** The model of the truncation of a target maps to the first two
directions of an injectively fibrant target, extending the map of the targets. -/
theorem exists_targetRetraction (Φ : D ⟶ ofGammaSpace Z) (hZ' : Canon.IsInjectivelyFibrant Z) :
    ∃ ρ : model (D ⋙ truncation 2 1) ⟶ Functor.uncurry.obj (CosliceTwo.firstTwo.obj Z),
      Canon.InjectiveReplacement.unit (Functor.uncurry.obj (D ⋙ truncation 2 1)) ≫ ρ =
        Functor.uncurry.map (Functor.whiskerRight Φ (truncation 2 1)) :=
  isInjectivelyFibrant_uncurry_firstTwo hZ' _ (Canon.InjectiveReplacement.mono_unit _)
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _) _

/-- A map extending the unit of the model is a weak equivalence on the cells. -/
theorem isWeakEquivalence_baseRetraction {Φ : D ⟶ ofGammaSpace Z}
    (hΦ : ∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K))
    {r : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj Z) ⟶
      Functor.curry.obj (model (D ⋙ truncation 2 1))}
    (hr : Functor.whiskerRight Φ (truncation 2 1) ≫
      CosliceTwo.doubleUnit (CosliceTwo.firstTwo.obj Z) ≫ r = modelUnit (D ⋙ truncation 2 1))
    (m : SegalGamma) (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence
      (((CosliceTwo.doubleUnit (CosliceTwo.firstTwo.obj Z) ≫ r).app m).app K) := by
  have h := isWeakEquivalence_modelUnit (D ⋙ truncation 2 1) m K
  rw [← hr] at h
  exact HigherCat.IsWeakEquivalence.of_comp_left (hΦ m ((appendZeroFunctor 2 1).op.obj K)) h

/-- Pushed through the first two directions, the model goes to the base change extending the
unit of the model. -/
theorem unit_targetRetraction_comp {Φ : D ⟶ ofGammaSpace Z}
    {ρ : model (D ⋙ truncation 2 1) ⟶ Functor.uncurry.obj (CosliceTwo.firstTwo.obj Z)}
    (hρ : Canon.InjectiveReplacement.unit (Functor.uncurry.obj (D ⋙ truncation 2 1)) ≫ ρ =
      Functor.uncurry.map (Functor.whiskerRight Φ (truncation 2 1)))
    {r : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj Z) ⟶
      Functor.curry.obj (model (D ⋙ truncation 2 1))}
    (hr : Functor.whiskerRight Φ (truncation 2 1) ≫
      CosliceTwo.doubleUnit (CosliceTwo.firstTwo.obj Z) ≫ r = modelUnit (D ⋙ truncation 2 1)) :
    Canon.InjectiveReplacement.unit (Functor.uncurry.obj (D ⋙ truncation 2 1)) ≫
        ρ ≫ Functor.uncurry.map (CosliceTwo.doubleUnit (CosliceTwo.firstTwo.obj Z) ≫ r) ≫
          Canon.InjectiveReplacement.unit _ =
      Functor.uncurry.map (modelUnit (D ⋙ truncation 2 1)) ≫
        Canon.InjectiveReplacement.unit _ := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hρ).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (Functor.uncurry.map_comp _ _).symm.trans (congrArg Functor.uncurry.map hr)

/-- Forgetting to the model of the truncation of the target has homotopy fibres on objects filling
the boundaries of dimension at least four. -/
theorem liftsFrom_forget_baseRetraction (P : TensorCat.TCPresentation k A)
    (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : Canon.IsInjectivelyFibrant Z)
    (hD : IsSymmetricMonoidalComplete D) {ι : D ⟶ A}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K)) (Φ : D ⟶ ofGammaSpace Z)
    (hΦ : ∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K))
    {r : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj Z) ⟶
      Functor.curry.obj (model (D ⋙ truncation 2 1))}
    (hr : Functor.whiskerRight Φ (truncation 2 1) ≫
      CosliceTwo.doubleUnit (CosliceTwo.firstTwo.obj Z) ≫ r = modelUnit (D ⋙ truncation 2 1)) :
    LiftsFrom (hoPullback.snd ((Functor.uncurry.map (CosliceTwo.forget Z ≫ r)).app
      (CobordismLow.objectIndex 2)) (𝟙 _)) 4 :=
  liftsFrom_forget P hZ hZ' hD hι Φ hΦ
    (fun m K ↦ ((CobordismLow.Local.isSymmetricMonoidalComplete_curry_model
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hD)).2 m).2.1 K.unop)
    r (isWeakEquivalence_baseRetraction hΦ hr)

end FusionFieldTheory.Colour
