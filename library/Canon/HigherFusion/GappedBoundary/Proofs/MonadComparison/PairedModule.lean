import Canon.CobordismProgram.UnitSourceArrows
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.BarDiagram
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.ModuleMap
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PairMap

/-!
# A right module paired with an arrow out of the unit

An arrow is a right module over the identity monad of its source: a cell goes to the arrow along
the map of strings that sends the vertices at `2` to `1`. When the source is a unit, pairing a
right module with it gives pairs whose fold has the same monad.

## Main definitions

* `HigherFusion.collapseModule`: the right module given by an arrow.

## Main results

* `HigherFusion.exists_pairedModule`
-/

open CategoryTheory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat
open CobordismProgram BraidedDualizability.Reading HigherFusion.BarResolution

noncomputable section

namespace HigherFusion

/-- The map of indices of a cell onto that of arrows: `2` goes to the target. -/
def collapseIndex {K : Fin 3 → SimplexCategory} (w : (moduleCells {0}ᶜ).obj (op K)) :
    K ⟶ arrowIndex 2 :=
  Fin.cases (moduleCut w)
    fun _ => SimplexCategory.const _ ⦋0⦌ 0

theorem collapseIndex_map {K K' : Fin 3 → SimplexCategory} (g : K' ⟶ K)
    (w : (moduleCells {0}ᶜ).obj (op K)) :
    collapseIndex ((moduleCells {0}ᶜ).map g.op w) = g ≫ collapseIndex w := by
  funext j
  induction j using Fin.cases with
  | zero => rfl
  | succ j => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _))

variable {X : NUpleSimplicialSpace.{0} 3} (v : (X.obj (op (arrowIndex 2))) _⦋0⦌)

/-- An arrow as a right module over the identity monad of its source. -/
def collapseModule : rightModuleShape ⟶ X where
  app K :=
    { app := fun m => ↾fun (w : (moduleCells {0}ᶜ).obj K) =>
        (X.obj K).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
          ((X.map (collapseIndex (K := K.unop) w).op).app (op ⦋0⦌) v)
      naturality := fun m m' ψ => ConcreteCategory.hom_ext _ _ fun w => by
        change (X.obj K).map _ _ = (X.obj K).map ψ ((X.obj K).map _ _)
        exact ConcreteCategory.congr_hom ((X.obj K).map_comp
          (SimplexCategory.const m.unop ⦋0⦌ 0).op ψ) _ }
  naturality K K' g := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
    fun (w : (moduleCells {0}ᶜ).obj K) => by
      change (X.obj K').map _ ((X.map _).app _ v) = (X.map g).app m ((X.obj K).map _ _)
      rw [NatTrans.naturality_apply (X.map g)]
      refine congrArg ((X.obj K').map _) ?_
      refine (congrArg (fun h => (X.map h.op).app (op ⦋0⦌) v)
        (collapseIndex_map g.unop (K := K.unop) (K' := K'.unop) w)).trans ?_
      rw [op_comp, X.map_comp]
      rfl

/-- On the monad an arrow is constant at its source, strictly. -/
theorem monadToRightModule_collapseModule :
    monadToRightModule ≫ collapseModule v =
      toPointShape monadShape ≫ pointMap X ((sourceMap X).app (op ⦋0⦌) v) := by
  refine BarResolution.discreteShape_hom_ext fun K w => ?_
  change (X.obj K).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ =
    (SSet.stdSimplex.isTerminalObj₀.from (monadShape.obj K) ≫
      SSet.const ((X.map (toZero K.unop).op).app (op ⦋0⦌)
      ((sourceMap X).app (op ⦋0⦌) v))).app (op ⦋0⦌) w
  have hc : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
    Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _)))
  rw [SSet.comp_const, hc, (X.obj K).map_id]
  refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
  refine (congrArg (fun h => (X.map h).app (op ⦋0⦌) v) (?_ : _ = (sourceHom 2).op ≫
    (toZero K.unop).op)).trans (by rw [X.map_comp]; rfl)
  refine Quiver.Hom.unop_inj (funext fun j => ?_)
  induction j using Fin.cases with
  | zero =>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    exact if_neg (ne_of_eq_of_ne (w.2 i) (by decide))
  | succ j => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _))

/-- On the monad an arrow is constant at its source. -/
theorem monad_collapseModule :
    (coherentNat.precomp monadToRightModule X).app (op ⦋0⦌)
        (coherentNat.ofNatTrans (collapseModule v)) =
      constDiagram monadShape X ((sourceMap X).app (op ⦋0⦌) v) :=
  (coherentNat.precomp_ofNatTrans _ _).trans
    (congrArg coherentNat.ofNatTrans (monadToRightModule_collapseModule v))

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **A right module paired with an arrow out of the unit.** -/
theorem exists_pairedModule (hD : IsSymmetricMonoidalComplete D)
    (a : CoherentMap rightModuleShape (D.obj (1 : ℕ)))
    (v : ((D.obj (1 : ℕ)).obj (op (arrowIndex 2))) _⦋0⦌)
    (hv : IsUnitObj D ((sourceMap (D.obj (1 : ℕ))).app (op ⦋0⦌) v)) :
    ∃ R : CoherentMap rightModuleShape (D.obj (2 : ℕ)),
      SSet.π₀.mk ((coherentNat.postcomp rightModuleShape
        (D.map (SegalGamma.segalMorphism 2 0))).app (op ⦋0⦌) R) = SSet.π₀.mk a ∧
      SSet.π₀.mk ((coherentNat.postcomp rightModuleShape
        (D.map (SegalGamma.segalMorphism 2 1))).app (op ⦋0⦌) R) =
          SSet.π₀.mk (coherentNat.ofNatTrans (collapseModule v)) ∧
      SSet.π₀.mk ((coherentNat.precomp monadToRightModule _).app (op ⦋0⦌)
        ((coherentNat.postcomp rightModuleShape (D.map foldMorphism)).app (op ⦋0⦌) R)) =
          SSet.π₀.mk ((coherentNat.precomp monadToRightModule _).app (op ⦋0⦌) a) := by
  have hp := isPairSpan_segal hD
  have k₁ := (hD.2 (1 : ℕ)).1.kanComplex_level
  have k₂ := (hD.2 (2 : ℕ)).1.kanComplex_level
  obtain ⟨R, h₀, h₁⟩ := exists_coherentMap_pair hp k₁ k₁ k₂ a
    (coherentNat.ofNatTrans (collapseModule v))
  refine ⟨R, h₀, h₁, ?_⟩
  let μ := (coherentNat.precomp monadToRightModule (D.obj (1 : ℕ))).app (op ⦋0⦌) a
  let ρ := (coherentNat.precomp monadToRightModule (D.obj (2 : ℕ))).app (op ⦋0⦌) R
  -- a map and a restriction commute
  have comm : ∀ {Z : NUpleSimplicialSpace.{0} 3} (γ : D.obj (2 : ℕ) ⟶ Z),
      (coherentNat.precomp monadToRightModule Z).app (op ⦋0⦌)
          ((coherentNat.postcomp rightModuleShape γ).app (op ⦋0⦌) R) =
        (coherentNat.postcomp monadShape γ).app (op ⦋0⦌) ρ := fun {Z} γ =>
    congrArg (fun t => t.app (op ⦋0⦌) R) (coherentNat.precomp_postcomp monadToRightModule γ).symm
  have compose : ∀ {Y Z W : NUpleSimplicialSpace.{0} 3} (g : Y ⟶ Z) (g' : Z ⟶ W)
      (p : CoherentMap monadShape Y),
      (coherentNat.postcomp monadShape g').app (op ⦋0⦌)
          ((coherentNat.postcomp monadShape g).app (op ⦋0⦌) p) =
        (coherentNat.postcomp monadShape (g ≫ g')).app (op ⦋0⦌) p := fun g g' p =>
    congrArg (fun t => t.app (op ⦋0⦌) p) (coherentNat.postcomp_comp _ g g').symm
  have compose' : ∀ {i j k : SegalGamma} (g : i ⟶ j) (g' : j ⟶ k)
      (p : CoherentMap monadShape (D.obj i)),
      (coherentNat.postcomp monadShape (D.map g')).app (op ⦋0⦌)
          ((coherentNat.postcomp monadShape (D.map g)).app (op ⦋0⦌) p) =
        (coherentNat.postcomp monadShape (D.map (g ≫ g'))).app (op ⦋0⦌) p := fun g g' p => by
    rw [D.map_comp, compose]
  have e₀ : inclFirst ≫ SegalGamma.segalMorphism 2 0 = 𝟙 _ := SegalGamma.hom_ext (by decide)
  have e₁ : inclFirst ≫ SegalGamma.segalMorphism 2 1 = toZeroHom ≫ SegalGamma.unitHom (1 : ℕ) :=
    SegalGamma.hom_ext (by decide)
  have ef : inclFirst ≫ foldMorphism = 𝟙 _ := SegalGamma.hom_ext (by decide)
  have hid : ∀ {i : SegalGamma} (p : CoherentMap monadShape (D.obj i)),
      (coherentNat.postcomp monadShape (D.map (𝟙 i))).app (op ⦋0⦌) p = p := fun {i} p => by
    rw [D.map_id, coherentNat.postcomp_id]
    rfl
  have key : SSet.π₀.mk ρ = SSet.π₀.mk
      ((coherentNat.postcomp monadShape (D.map inclFirst)).app (op ⦋0⦌) μ) := by
    refine π₀_eq_of_pair hp k₁ k₁ k₂ ?_ ?_
    · rw [compose', e₀, hid, ← comm]
      exact congrArg (SSet.mapπ₀ (coherentNat.precomp monadToRightModule _)) h₀
    · rw [compose', e₁, ← compose', ← comm]
      refine (congrArg (SSet.mapπ₀ (coherentNat.precomp monadToRightModule _)) h₁).trans ?_
      rw [SSet.mapπ₀_mk, monad_collapseModule]
      obtain ⟨e, -⟩ := hv.2
      refine (π₀_constDiagram_congr (π₀_eq_unitHom_of_isUnitObj (hD.2 _) hv e)).trans ?_
      rw [← postcomp_constDiagram]
      exact congrArg (SSet.mapπ₀ (coherentNat.postcomp monadShape
        (D.map (SegalGamma.unitHom (1 : ℕ))))) (π₀_obj_zero_eq hD.1 _ _ _)
  rw [comm]
  refine (congrArg (SSet.mapπ₀ (coherentNat.postcomp monadShape (D.map foldMorphism))) key).trans ?_
  rw [SSet.mapπ₀_mk, compose', ef, hid]

end HigherFusion
