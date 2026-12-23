import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConeComparison
import Canon.InfinityCat.CatInfty

/-!
# The legs of the limit of a diagram of infinity-categories

The limit of a diagram of infinity-categories has as apex the infinity-category of cones, and
its legs are, up to natural equivalence, the evaluations of cones at the vertices.

## Main results

* `InfinityCat.CatInfty.functor_eq_of_sigma`: the functor of an edge from its value at the chain
  without intermediate vertex.
* `InfinityCat.CatLimits.universalLimit_apex`
* `InfinityCat.CatLimits.areNaturallyEquivalent_universalLimit_leg`

See more: Lurie, *Higher topos theory*, Corollary 3.3.3.2.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

namespace InfinityCat

/-- The functor of an edge of infinity-categories is given by the value of the edge at the chain
without intermediate vertex. -/
theorem CatInfty.functor_eq_of_sigma {x y : CatInfty.{u} _⦋0⦌} (e : Edge x y)
    (v : (sHom (x.obj ⟨⟨0⟩⟩) (y.obj ⟨⟨0⟩⟩)).obj (op ⦋0⦌))
    (h : (⟨EnrichedFunctor.obj e.edge ⟨⟨0⟩⟩, EnrichedFunctor.obj e.edge ⟨⟨1⟩⟩,
        (EnrichedFunctor.map e.edge ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
          (Chains.edge (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)) (op ⦋0⦌))⟩ :
        Σ X Y : CatObj.{u}, (sHom X Y).obj (op ⦋0⦌)) = ⟨x.obj ⟨⟨0⟩⟩, y.obj ⟨⟨0⟩⟩, v⟩) :
    (CatInfty.functor e).hom = ((homEquiv' _ _).symm v : x.obj ⟨⟨0⟩⟩ ⟶ y.obj ⟨⟨0⟩⟩) := by
  obtain ⟨e, rfl, rfl⟩ := e
  refine (congrArg InducedCategory.Hom.hom
    ((Category.id_comp _).trans (Category.comp_id _))).trans ?_
  have hu := CoherentNerve.underlying_map e
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  refine Eq.trans hu (congrArg (fun w => ((homEquiv' _ _).symm w : _ ⟶ _)) ?_)
  exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2

namespace CatLimits

variable {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})

/-- The apex of the universal limit is the infinity-category of cones. -/
theorem universalLimit_apex : (universalLimit p).apex = coneVertex p := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (StrictCone.coneMap_snd (a := coneVertex p) (coneStrictCone p)) (op ⦋0⦌))
      (overVertex.idVertex (coneVertex p))).trans ?_
  exact overVertex.forget_idVertex _

/-- An edge from the infinity-category of cones with the value of the universal strict cone
has a functor naturally equivalent to the evaluation. -/
theorem areNaturallyEquivalent_functor_of_sigma (k : K _⦋0⦌) {x : CatInfty.{u} _⦋0⦌}
    (hx : x = coneVertex p) (e : Edge x (p.app _ ⟨k⟩))
    (h : (⟨EnrichedFunctor.obj e.edge ⟨⟨0⟩⟩, EnrichedFunctor.obj e.edge ⟨⟨1⟩⟩,
        (EnrichedFunctor.map e.edge ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
          (Chains.edge (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)) (op ⦋0⦌))⟩ :
        Σ X Y : CatObj.{u}, (sHom X Y).obj (op ⦋0⦌)) =
      ⟨coneApex p, (p.app _ ⟨k⟩).obj ⟨⟨0⟩⟩, (coneStrictCone p).app k ⟨0⟩
        (Chains.edge (⊥ : WithBot (ULift.{u} (Fin 1))) ↑(⟨0⟩ : ULift.{u} (Fin 1)) bot_le
          (op ⦋0⦌))⟩) :
    AreNaturallyEquivalent
      (eqToHom (congrArg (fun v => (CatInfty.obj v).obj) hx) ≫ coneEval p k)
      (CatInfty.functor e).hom := by
  subst hx
  have h₁ : coneEval p k = coneEvalAt p k ⟨0⟩
      (BotStages.vertexStage (⟨0⟩ : Idx.{u} (op ⦋0⦌)) (op ⦋0⦌)) := by
    ext d t
    exact congrArg (fun v => (coneUniv p).leg k ⟨0⟩ v t)
      (BotStages.ext (fun _ => rfl) fun _ => rfl)
  have h₂ : (CatInfty.functor e).hom = coneEvalAt p k ⟨0⟩ edgeStage := by
    refine (CatInfty.functor_eq_of_sigma e _ h).trans ?_
    ext d t
    rfl
  refine (congrArg₂ AreNaturallyEquivalent ((Category.id_comp _).trans h₁) h₂).mpr
    (areNaturallyEquivalent_coneEvalAt p k ⟨0⟩ ?_).symm
  refine ⟨bot_le, fun t ht hle => ?_⟩
  exact le_antisymm ((edgeStage.obj 0).path.le_right _ ht) hle

/-- **The legs of the limit of a diagram of infinity-categories are the evaluations of cones**,
up to natural equivalence. -/
theorem areNaturallyEquivalent_universalLimit_leg (k : K _⦋0⦌) :
    AreNaturallyEquivalent
      (eqToHom (congrArg (fun v => (CatInfty.obj v).obj) (universalLimit_apex p)) ≫ coneEval p k)
      (CatInfty.functor ((universalLimit p).leg ⟨k⟩)).hom :=
  areNaturallyEquivalent_functor_of_sigma p k (universalLimit_apex p) _
    (StrictCone.coneLeg_coneMap_idVertex (a := coneVertex p) (coneStrictCone p) k (op ⦋0⦌))

end CatLimits

end InfinityCat
