import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConeEvalSimplex
import Canon.Bridge.Proofs.InfinityCat.CatLimits.PointFibre
import Canon.Bridge.Proofs.InfinityCat.CatLimits.SpacesInCat
import Canon.Bridge.Proofs.InfinityCat.PathObjectLocalization.CoreEquivalence
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# The universal cone over a single infinity-category

Evaluations of cones at comparable stages are naturally equivalent, and an equivalence of
infinity-categories gives weak equivalences of the mapping spaces into them.  So over a diagram
on a point the universal strict cone gives weak equivalences from the mapping spaces to the cones
with a given apex.

## Main definitions and results

* `InfinityCat.areNaturallyEquivalent_coneEvalAt`: comparable stages.
* `InfinityCat.CatObj.postcomp`, `InfinityCat.CatObj.isWeakEquivalence_postcomp`.
* `InfinityCat.isEquivalence_coneEvalAt_point`.
* `InfinityCat.isWeakEquivalence_toConeFibre_point`: the point case.
* `InfinityCat.isEquivalence_coneRestrict_firstVertex`: restriction to the first vertex.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve
open SSet.coneSlice (point homSpace)

namespace InfinityCat

section Stages

variable {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})

/-- The chain of stages along the interval between two comparable vertices. -/
def intervalStage {m : SimplexCategoryᵒᵖ} {j : Idx.{u} m} {a b : (BotStages m j) _⦋0⦌}
    (hab : a.obj 0 ≤ b.obj 0) : (Δ[1] : SSet.{u}) ⟶ BotStages m j where
  app d := ↾fun r => Monotone.functor
    (f := fun k => if stdSimplex.asOrderHom r k = 0 then a.obj 0 else b.obj 0) fun k l hkl => by
      have hr : stdSimplex.asOrderHom r k ≤ stdSimplex.asOrderHom r l :=
        (stdSimplex.asOrderHom r).monotone hkl
      dsimp only
      split_ifs with hk hl hl
      · exact le_rfl
      · exact hab
      · exact absurd (le_antisymm (hr.trans_eq hl) (Fin.zero_le _)) hk
      · exact le_rfl
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun r => ?_
    exact BotStages.ext (fun _ => rfl) fun _ => rfl

/-- Evaluations of cones at comparable stages are naturally equivalent. -/
theorem areNaturallyEquivalent_coneEvalAt {m : SimplexCategoryᵒᵖ} (σ : K.obj m) (j : Idx.{u} m)
    {a b : (BotStages m j) _⦋0⦌} (hab : a.obj 0 ≤ b.obj 0) :
    AreNaturallyEquivalent (coneEvalAt p σ j a) (coneEvalAt p σ j b) := by
  let h : coneLim p ⊗ Δ[1] ⟶ ((simplexValue p σ).obj ⟨j⟩).carrier :=
    { app := fun d => ↾fun x => (coneUniv p).leg σ j ((intervalStage hab).app d x.2) x.1
      naturality := fun d d' θ => by
        ext ⟨t, r⟩
        refine Eq.trans ?_ ((coneUniv p).leg_map σ j θ _ t)
        exact congrArg (fun v => (coneUniv p).leg σ j v ((coneLim p).map θ t))
          (NatTrans.naturality_apply (intervalStage hab) θ r) }
  refine ⟨h, ?_, ?_, fun x => ?_⟩
  · ext d t
    exact congrArg (fun v => (coneUniv p).leg σ j v t)
      (BotStages.ext (fun _ => rfl) fun _ => rfl)
  · ext d t
    exact congrArg (fun v => (coneUniv p).leg σ j v t)
      (BotStages.ext (fun _ => rfl) fun _ => rfl)
  · refine (isInvertibleEdge_iff_edge (X := ((simplexValue p σ).obj ⟨j⟩).carrier) _).2 ?_
    refine cast (congrArg (SSet.IsInvertibleEdge _) ?_) ((isInvertibleEdge_iff_edge _).1
      ((coneUniv p).leg_mem_core σ j
        ((intervalStage hab).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) x (𝟙 _)))
    exact Functor.map_id_apply _ _ _

end Stages

namespace CatObj

/-- The mapping spaces of infinity-categories are Kan complexes. -/
theorem kanComplex_sHom (X Y : CatObj.{u}) : KanComplex (sHom X Y) :=
  have : Quasicategory (sHom X.carrier Y.carrier) :=
    inferInstanceAs (Quasicategory ((ihom X.carrier).obj Y.carrier))
  kanComplex_core (sHom X.carrier Y.carrier)

variable (T : CatObj.{u}) {A B : CatObj.{u}}

/-- Composition with a map, on mapping spaces. -/
noncomputable def postcomp (g : A ⟶ B) : sHom T A ⟶ sHom T B :=
  coreMap ((ihom T.carrier).map (g : A.carrier ⟶ B.carrier))

/-- Composition with a map is composition with its constant simplices. -/
theorem postcomp_app (g : A ⟶ B) (d : SimplexCategoryᵒᵖ) (w : (sHom T A).obj d) :
    (postcomp T g).app d w = sComp w (constSimplex g d) := by
  refine CatObj.ext_act fun d' θ x => ?_
  rfl

/-- Composition with an equivalence is a weak equivalence of mapping spaces. -/
theorem isWeakEquivalence_postcomp {g : A ⟶ B}
    (hg : IsEquivalence (g : A.carrier ⟶ B.carrier)) :
    Canon.IsWeakEquivalence (postcomp T g) :=
  isWeakEquivalence_coreMap_of_isEquivalence (hg.ihom_map T.carrier)

end CatObj

open CoherentNerve.StrictCone (pointVertex)

variable (p : SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}) ⟶ CatInfty.{u})

/-- The stage at the new least element along the edge to the vertex of a point. -/
noncomputable abbrev edgeStage : (BotStages (op ⦋0⦌) (⟨0⟩ : Idx.{u} (op ⦋0⦌))) _⦋0⦌ :=
  BotStages.ofChain (Chains.edge (⊥ : WithBot (Idx.{u} (op ⦋0⦌))) ↑(⟨0⟩ : Idx.{u} (op ⦋0⦌))
    bot_le (op ⦋0⦌))

/-- The evaluation of the cones over an infinity-category along the edge to it is an
equivalence. -/
theorem isEquivalence_coneEvalAt_point (σ : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsEquivalence (coneEvalAt p σ ⟨0⟩ edgeStage) := by
  obtain rfl : σ = topSimplex (op ⦋0⦌) :=
    stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  have h : coneEvalStart p = coneEvalAt p (topSimplex (op ⦋0⦌)) ⟨0⟩
      (BotStages.vertexStage (⟨0⟩ : Idx.{u} (op ⦋0⦌)) (op ⦋0⦌)) := by
    ext d t
    exact congrArg (fun v => (coneUniv p).leg (topSimplex (op ⦋0⦌)) ⟨0⟩ v t)
      (BotStages.ext (fun _ => rfl) fun _ => rfl)
  refine (h ▸ isEquivalence_coneEvalStart p).of_areNaturallyEquivalent
    (areNaturallyEquivalent_coneEvalAt p _ _ ?_).symm
  refine ⟨bot_le, fun t ht hle => ?_⟩
  exact le_antisymm ((edgeStage.obj 0).path.le_right _ ht) hle

/-- The morphism of the universal strict cone over an infinity-category. -/
noncomputable def pointEval : coneApex p ⟶ (p.app (op ⦋0⦌) ⟨pointVertex⟩).obj ⟨⟨0⟩⟩ :=
  (homEquiv' _ _).symm ((coneStrictCone p).app (e := op ⦋0⦌) pointVertex ⟨0⟩
    (Chains.edge (⊥ : WithBot (Idx.{u} (op ⦋0⦌))) ↑(⟨0⟩ : Idx.{u} (op ⦋0⦌)) bot_le (op ⦋0⦌)))

/-- The morphism of the universal strict cone over an infinity-category is an equivalence. -/
theorem isEquivalence_pointEval :
    IsEquivalence (pointEval p : (coneApex p).carrier ⟶
      ((p.app (op ⦋0⦌) ⟨pointVertex⟩).obj ⟨⟨0⟩⟩).carrier) := by
  refine (congrArg IsEquivalence ?_).mpr (isEquivalence_coneEvalAt_point p pointVertex)
  ext d t
  rfl

/-- The universal strict cone over a diagram on a point gives weak equivalences from the mapping
spaces to the cones with a given apex. -/
theorem isWeakEquivalence_toConeFibre_point (x : CatInfty.{u} _⦋0⦌) :
    Canon.IsWeakEquivalence ((coneStrictCone p).toConeFibre (a := coneVertex p) x) := by
  have : KanComplex (homSpace x (p.app (op ⦋0⦌) ⟨pointVertex⟩)) :=
    (SSet.Ulift.kanComplex_iff _).2 (CatObj.kanComplex_sHom _ _)
  have : Quasicategory (SimplicialNerve CatObj.{u}) := quasicategory_catInfty
  refine CoherentNerve.StrictCone.isWeakEquivalence_toConeFibre_of_point (a := coneVertex p) p
    (coneStrictCone p) x (CatObj.postcomp (point x) (pointEval p))
    (CatObj.postcomp_app (point x) (pointEval p)) ?_
  rw [HigherCat.Bridge.isWeakEquivalence_iff, ← Ulift.isWeakEquivalence_iff_higherCat,
    Ulift.isWeakEquivalence_map_iff, Ulift.isWeakEquivalence_iff_higherCat,
    ← HigherCat.Bridge.isWeakEquivalence_iff]
  exact CatObj.isWeakEquivalence_postcomp _ (isEquivalence_pointEval p)

/-- Maps with the same values in equal infinity-categories are equivalences together. -/
theorem IsEquivalence.of_sigma_eq {A : SSet.{u}} {X Y : CatObj.{u}} (h : X = Y)
    {F : A ⟶ X.carrier} {G : A ⟶ Y.carrier}
    (hFG : ∀ (d : SimplexCategoryᵒᵖ) (a : A.obj d),
      (⟨X, F.app d a⟩ : Σ Z : CatObj.{u}, Z.carrier.obj d) = ⟨Y, G.app d a⟩)
    (hF : IsEquivalence F) : IsEquivalence G := by
  subst h
  have : F = G := by
    ext d a
    exact CatObj.eq_of_sigma_eq (hFG d a)
  exact this ▸ hF

variable {K : SSet.{u}} (r : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})

/-- The first vertex of a standard simplex, as a map. -/
abbrev firstVertexMap (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)

/-- Restriction of cones from a simplex to its first vertex is an equivalence. -/
theorem isEquivalence_coneRestrict_firstVertex {n : ℕ} (q : (Δ[n] : SSet.{u}) ⟶ K) :
    IsEquivalence (coneRestrict r (firstVertexMap n) q) := by
  refine IsEquivalence.of_comp_right (isEquivalence_coneEvalStart (pullDiagram r
    (firstVertexMap n ≫ q))) ?_
  let φ : op ⦋n⦌ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
  have hσ : (firstVertexMap.{u} n).app (op ⦋0⦌) (topSimplex (op ⦋0⦌)) =
      (Δ[n] : SSet.{u}).map φ (topSimplex (op ⦋n⦌)) := by
    apply SSet.stdSimplex.objEquiv.injective
    ext k
    rfl
  have hobj : (simplexValue (pullDiagram r q) (topSimplex (op ⦋n⦌))).obj ⟨firstIdx n⟩ =
      (simplexValue (pullDiagram r (firstVertexMap n ≫ q)) (topSimplex (op ⦋0⦌))).obj
        ⟨firstIdx 0⟩ := by
    change _ = (simplexValue (pullDiagram r q)
      ((firstVertexMap.{u} n).app (op ⦋0⦌) (topSimplex (op ⦋0⦌)))).obj ⟨firstIdx 0⟩
    rw [hσ, simplexValue_map]
    rfl
  refine IsEquivalence.of_sigma_eq hobj (fun d t => ?_)
    (isEquivalence_coneEvalStart (pullDiagram r q))
  let L : ConeData (pullDiagram r q) (coneLim (pullDiagram r q)) := coneUniv _
  have hv : (⟨idxMap φ ⟨0⟩, BotStages.push φ
      (BotStages.vertexStage (⟨0⟩ : Idx.{u} (op ⦋0⦌)) d)⟩ :
        Σ k : Idx.{u} (op ⦋n⦌), (BotStages (op ⦋n⦌) k).obj d) =
      ⟨firstIdx n, BotStages.vertexStage (firstIdx n) d⟩ :=
    BotStages.sigma_ext rfl (fun _ => rfl) fun _ => Set.image_singleton
  exact ((L.leg_congr hσ rfl t).trans ((L.leg_push φ (topSimplex (op ⦋n⦌)) ⟨0⟩
    (BotStages.vertexStage (⟨0⟩ : Idx.{u} (op ⦋0⦌)) d) t).trans (L.leg_congr rfl hv t))).symm

end InfinityCat
