import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConeLimIsofibration
import Canon.Lemmas.InfinityCat.CatLimits.StageReindex
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# Cones on a simplex are objects at its first vertex

The evaluation of the cones over a diagram on `Δ[n]` at the first vertex is an equivalence of
infinity-categories: its inverse transports an object along the paths from that vertex.

## Main definitions and results

* `InfinityCat.coneEvalStart`: the evaluation at the first vertex of the top simplex.
* `InfinityCat.isEquivalence_coneEvalStart`: it is an equivalence.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

variable {n : ℕ} (p : SSet.uliftFunctor.{u + 1, u}.obj (Δ[n] : SSet.{u}) ⟶ CatInfty.{u})

/-- The evaluation of cones at the first vertex of the top simplex. -/
noncomputable def coneEvalStart :
    coneLim p ⟶ ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨firstIdx n⟩).carrier where
  app d := ↾fun t => (coneUniv p).leg (topSimplex (op ⦋n⦌)) (firstIdx n)
    (BotStages.vertexStage (firstIdx n) d) t
  naturality d d' θ := by
    ext t
    exact (coneUniv p).leg_map (topSimplex (op ⦋n⦌)) (firstIdx n) θ
      (BotStages.vertexStage (firstIdx n) d) t

/-- Transport from the first vertex, as a map into cones. -/
noncomputable def coneOfStart :
    ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨firstIdx n⟩).carrier ⟶ coneLim p :=
  (coneLimEquiv _).symm (TopLegs.ofStart p).toCone

/-- The endomorphism of cones given by a map of stages. -/
noncomputable def coneReindex (f : StageMap.{u} n) : coneLim p ⟶ coneLim p :=
  (coneLimEquiv _).symm ((TopLegs.ofCone (coneUniv p)).reindex f).toCone

/-- Maps into cones with the same values at the top simplex are equal. -/
theorem coneLim_hom_ext_top {B : SSet.{u}} {F G : B ⟶ coneLim p}
    (h : ∀ (j : Idx.{u} (op ⦋n⦌)) (d : SimplexCategoryᵒᵖ)
      (v : (BotStages (op ⦋n⦌) j).obj d) (t : B.obj d),
      (coneLimEquiv _ F).leg (topSimplex (op ⦋n⦌)) j v t =
        (coneLimEquiv _ G).leg (topSimplex (op ⦋n⦌)) j v t) : F = G := by
  apply (coneLimEquiv _).injective
  rw [← TopLegs.toCone_ofCone (coneLimEquiv _ F), ← TopLegs.toCone_ofCone (coneLimEquiv _ G)]
  congr 1
  unfold TopLegs.ofCone
  congr 1
  funext j d v t
  exact h j d v t

/-- The values at the top simplex of the cone given by top values. -/
theorem leg_toCone_top {B : SSet.{u}} (L : TopLegs p B) (j : Idx.{u} (op ⦋n⦌))
    {d : SimplexCategoryᵒᵖ} (v : (BotStages (op ⦋n⦌) j).obj d) (t : B.obj d) :
    L.toCone.leg (topSimplex (op ⦋n⦌)) j v t = L.leg j v t :=
  CatObj.eq_of_sigma_eq ((CatObj.mk_castPt
    (simplexValue_obj_top (topSimplex (op ⦋n⦌)) j).symm _).trans
      (L.leg_congr (BotStages.sigma_push_eq (simplexOperator (topSimplex (op ⦋n⦌))) v
        fun _ _ => rfl) t))

/-- Reindexing along the identical map is the identity. -/
theorem coneReindex_id : coneReindex p (StageMap.id n) = 𝟙 _ := by
  rw [coneReindex, TopLegs.reindex_id, TopLegs.toCone_ofCone]
  exact (coneLimEquiv _).symm_apply_apply _

/-- Evaluation followed by transport is reindexing to the stages at the first vertex. -/
theorem coneEvalStart_comp_coneOfStart :
    coneEvalStart p ≫ coneOfStart p = coneReindex p (StageMap.fromStart n) := by
  refine coneLim_hom_ext_top p fun j d v t => ?_
  rw [coneLimEquiv_comp, coneOfStart, coneReindex, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, ConeData.comap_leg, leg_toCone_top, leg_toCone_top]
  refine Eq.trans ?_ (congrArg (fun a => (coneUniv p).leg (topSimplex (op ⦋n⦌)) j a t)
    (comp_vertexStage_startPath v))
  exact ((coneUniv p).leg_comp _ _ _ _ _ t).symm

/-- Transport followed by evaluation is the identity. -/
theorem coneOfStart_comp_coneEvalStart : coneOfStart p ≫ coneEvalStart p = 𝟙 _ := by
  ext d x
  change (coneLimEquiv _ (coneOfStart p)).leg (topSimplex (op ⦋n⦌)) (firstIdx n)
    (BotStages.vertexStage (firstIdx n) d) x = x
  rw [coneOfStart, Equiv.apply_symm_apply, leg_toCone_top]
  refine (congrArg (fun w => CatObj.act (((simplexValue p (topSimplex (op ⦋n⦌))).map
    ⟨firstIdx n⟩ ⟨firstIdx n⟩).app d w) x) (Chains.eq_id _)).trans ?_
  rw [map_app_chainsId, CatObj.act_sId]

/-- Comparable maps of stages give naturally equivalent endomorphisms of cones. -/
theorem areNaturallyEquivalent_coneReindex {f g : StageMap.{u} n}
    (hle : ∀ j a, f.fn j a ≤ g.fn j a) :
    AreNaturallyEquivalent (coneReindex p f) (coneReindex p g) := by
  let L := (TopLegs.ofCone (coneUniv p)).cylinder hle
  refine ⟨(coneLimEquiv _).symm L.toCone, ?_, ?_, fun x => ?_⟩
  · refine coneLim_hom_ext_top p fun j d v t => ?_
    rw [coneLimEquiv_comp, coneReindex, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ConeData.comap_leg, leg_toCone_top, leg_toCone_top]
    exact congrArg (fun a => (coneUniv p).leg (topSimplex (op ⦋n⦌)) j a t)
      (StageMap.mix_of_eq_zero hle _ (fun _ => rfl) v)
  · refine coneLim_hom_ext_top p fun j d v t => ?_
    rw [coneLimEquiv_comp, coneReindex, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ConeData.comap_leg, leg_toCone_top, leg_toCone_top]
    exact congrArg (fun a => (coneUniv p).leg (topSimplex (op ⦋n⦌)) j a t)
      (StageMap.mix_of_eq_one hle _ (fun _ => rfl) v)
  · refine (isInvertibleEdge_iff_edge (X := coneLim p) _).2
      ((isInvertibleEdge_coneLim_iff p _).2 fun m σ j v => ?_)
    refine CatObj.isInvertibleEdge_castPt (simplexValue_obj_top σ j).symm ?_
    refine cast (congrArg (SSet.IsInvertibleEdge _) ?_) ((isInvertibleEdge_iff_edge _).1
      ((TopLegs.ofCone (coneUniv p)).leg_mem_core _ (StageMap.mix hle
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
        (BotStages.push (simplexOperator σ) ((BotStages m j).map
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v))) x (𝟙 _)))
    exact Functor.map_id_apply _ _ _

/-- The evaluation of cones over a diagram on a simplex at its first vertex is an equivalence. -/
theorem isEquivalence_coneEvalStart : IsEquivalence (coneEvalStart p) := by
  refine ⟨inferInstance, inferInstance, coneOfStart p, ?_, ?_⟩
  · rw [coneEvalStart_comp_coneOfStart, ← coneReindex_id p]
    exact ((areNaturallyEquivalent_coneReindex p id_le_withStart).trans
      (areNaturallyEquivalent_coneReindex p viaBot_le_withStart).symm).trans
        (areNaturallyEquivalent_coneReindex p viaBot_le_fromStart)
  · rw [coneOfStart_comp_coneEvalStart]
    exact areNaturallyEquivalent_of_iso (Iso.refl _)

end InfinityCat
