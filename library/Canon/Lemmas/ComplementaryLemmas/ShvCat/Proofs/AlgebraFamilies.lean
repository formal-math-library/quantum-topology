import Canon.Lemmas.ComplementaryLemmas.ShvCat.Proofs.FamilyDiagram
import Canon.Lemmas.InfinityCat.UnitalLifts.AlgebrasWithUnit

/-!
# Maps to an infinity-category of commutative algebras

A map from a simplicial set to the commutative algebras in `V` is a map to `V` of two variables,
one of them a pointed finite set, that lies over the pointed finite sets and takes the inert maps
in this variable to coCartesian edges.

## Main results

* `ComplementaryLemmas.FamilyAlgebras.exists_map_commutativeAlgebras`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.LocalizationExistence

noncomputable section

namespace ComplementaryLemmas.FamilyAlgebras

/-- A family of maps of operads is a map to the infinity-category of algebras. -/
theorem range_curry_le_operadAlgebras {O P T : SSet.{u}} {p : O ⟶ NFin.{u}} {q : P ⟶ NFin.{u}}
    {F : O ⊗ T ⟶ P} (hF : F ≫ q = fst O T ≫ p)
    (h : ∀ t : T _⦋0⦌, IsOperadMap p q (lift (𝟙 O) (SSet.const t) ≫ F)) :
    Subcomplex.range (MonoidalClosed.curry F) ≤ operadAlgebras p q := by
  refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun t => ?_)
  · rw [← MonoidalClosed.curry_natural_right, hF, ← uncurry_const_homVertexEquiv,
      MonoidalClosed.curry_uncurry]
  · change IsOperadMap _ _ _
    rw [homVertexEquiv_symm_app_curry]
    exact h t

/-- **A map of two variables that takes inert maps to coCartesian edges is a map to the
commutative algebras.** -/
theorem exists_map_commutativeAlgebras {K : SSet.{u}} {V : SSet.{u + 1}} {p : V ⟶ NFin.{u + 1}}
    (d : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ NFin.{u}) ⟶ V)
    (hd : d ≫ p = SSet.uliftFunctor.map (snd K NFin.{u}) ≫ NFin.ofULift)
    (hc : ∀ (s : K _⦋0⦌) {v v' : NFin.{u} _⦋0⦌} (a : Edge v v'), NFin.IsInertEdge a.edge →
      IsCoCartesianEdge p (d.app _ (liftedEdge (pairEdge (Edge.id s) a)).edge)) :
    ∃ g : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ commutativeAlgebras p,
      lift (SSet.uliftFunctor.map (fst K NFin.{u}) ≫ g)
        (SSet.uliftFunctor.map (snd K NFin.{u}) ≫ NFin.ofULift) ≫ algebraEval p = d := by
  obtain ⟨j, hj, hj'⟩ := NFin.exists_inv_ofULift.{u}
  let h : NFin.{u + 1} ⊗ SSet.uliftFunctor.{u + 1, u}.obj K ⟶
      SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ NFin.{u}) :=
    { app := fun m => ↾fun x => ULift.up (x.2.down, (j.app m x.1).down)
      naturality := fun m m' θ => by
        ext x
        exact congrArg (fun z => ULift.up ((K.map θ x.2.down, z.down) :
          (K ⊗ NFin.{u} : SSet.{u}).obj m')) (NatTrans.naturality_apply j θ x.1) }
  have hF : (h ≫ d) ≫ p = fst _ _ ≫ 𝟙 NFin.{u + 1} := by
    rw [Category.assoc, hd, Category.comp_id]
    ext m x
    exact congrArg (fun φ => φ.app m x.1) hj
  have hop : ∀ t, IsOperadMap (𝟙 NFin.{u + 1}) p (lift (𝟙 _) (SSet.const t) ≫ h ≫ d) := by
    intro t
    have hp : (lift (𝟙 _) (SSet.const t) ≫ h ≫ d) ≫ p = 𝟙 NFin.{u + 1} := by
      rw [Category.assoc, hF, lift_fst_assoc, Category.comp_id]
    refine ⟨hp, fun e he => ⟨?_, ?_⟩⟩
    · rw [← NatTrans.comp_app_apply, hp]
      exact he.1
    · refine (congrArg (IsCoCartesianEdge p) ?_).mp (hc t.down (Edge.mk' (j.app _ e).down)
        ((congrArg (fun φ => NFin.IsInertEdge (φ.app _ e)) hj).mpr he.1))
      refine congrArg (d.app (op ⦋1⦌)) ?_
      exact congrArg (fun z : (SSet.uliftFunctor.{u + 1, u}.obj K) _⦋1⦌ => ULift.up
        ((z.down, (j.app _ e).down) : (K ⊗ NFin.{u} : SSet.{u}) _⦋1⦌))
          (InfinityCat.const_app_edge t e).symm
  refine ⟨Subcomplex.lift (MonoidalClosed.curry (h ≫ d))
    (range_curry_le_operadAlgebras hF hop), ?_⟩
  have hh : lift (SSet.uliftFunctor.map (snd K NFin.{u}) ≫ NFin.ofULift)
      (SSet.uliftFunctor.map (fst K NFin.{u})) ≫ h = 𝟙 _ := by
    ext m x
    exact congrArg (fun φ => ULift.up ((x.down.1, (φ.app m (ULift.up x.down.2)).down) :
      (K ⊗ NFin.{u} : SSet.{u}).obj m)) hj'
  rw [algebraEval, comp_lift_assoc, lift_snd, lift_fst_assoc, Category.assoc, Subcomplex.lift_ι]
  rw [← lift_whiskerLeft, Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
    reassoc_of% hh]

end ComplementaryLemmas.FamilyAlgebras
