import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConePoint
import Canon.Bridge.Proofs.InfinityCat.CatLimits.SectionsFunctor
import Canon.Lemmas.InfinityCat.CatElements.FibreEquivalence
import Canon.Lemmas.InfinityCat.CatElements.TransportLifts
import Canon.Lemmas.InfinityCat.CatLimits.ConeSections

/-!
# Cones are coCartesian sections

The map from the cones over a diagram of infinity-categories to the coCartesian sections of its
elements is natural in the shape.  Over a simplex both sides are the infinity-category at the
first vertex, by evaluation, and both are glued from simplices with isofibrations to boundaries.
So the map is an equivalence for every shape.

## Main definitions and results

* `InfinityCat.CatLimits.coneSectionsNatTrans`: the map, natural in the shape.
* `InfinityCat.CatLimits.isEquivalence_coneSections`: it is an equivalence.

See more: Lurie, *Higher topos theory*, Section 3.3.3.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat.CatLimits

variable {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})

/-- The inclusion of a value of a pulled back diagram is that of the diagram. -/
theorem inclusion_elementsPull {L : SSet.{u}} (r : L ⟶ K) (l : L _⦋0⦌) :
    catElements.inclusion (pullDiagram p r) l ≫ elementsPull CatObj.forget r p =
      catElements.inclusion p (r.app _ l) := by
  ext d x
  refine elements.Simplex.ext CatObj.forget p
    (show r.app d (L.map (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op l) =
        K.map (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op (r.app _ l) from
      NatTrans.naturality_apply r (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op l) ?_
  exact (eqRec_heq _ _).trans (eqRec_heq _ _).symm

/-- The map from cones to coCartesian sections, natural in the simplicial set over the shape. -/
noncomputable def coneSectionsNatTrans :
    coneLimFunctor p ⟶ sectionsFunctor (catElements.proj p) where
  app A := coneSectionsOver p A.unop.hom
  naturality A B g := by
    refine coCartesianFamilies_hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine congrArg MonoidalClosed.uncurry ?_
    have h := coneSectionsOver_coneLimMap A.unop.hom g.unop.left (Over.w g.unop)
      (uliftMap_comp_pullDiagram p g.unop)
    refine ((Category.assoc _ _ _).trans h).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (coneSectionsOver p A.unop.hom ≫ ·) ?_
    refine Eq.trans ?_ ((congrArg (· ≫ fst _ _) (Subcomplex.lift_ι _
      (range_sectionsFunctorMap_le (catElements.proj p) g.unop))).symm.trans (Category.assoc _ _ _))
    rw [Category.assoc, whiskerRight_fst]

/-- The evaluation of cones over a diagram on a simplex at the first vertex is an
equivalence. -/
theorem isEquivalence_coneEval_first {n : ℕ}
    (P : SSet.uliftFunctor.{u + 1, u}.obj (Δ[n] : SSet.{u}) ⟶ CatInfty.{u}) :
    IsEquivalence (coneEval P (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1)))) := by
  let φ : op ⦋n⦌ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
  have hσ : (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1)) : (Δ[n] : SSet.{u}) _⦋0⦌) =
      (Δ[n] : SSet.{u}).map φ (topSimplex (op ⦋n⦌)) := by
    apply SSet.stdSimplex.objEquiv.injective
    ext k
    rfl
  have hobj : (simplexValue P (topSimplex (op ⦋n⦌))).obj ⟨firstIdx n⟩ =
      (simplexValue P (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1)))).obj ⟨⟨0⟩⟩ := by
    rw [hσ, simplexValue_map]
    rfl
  refine IsEquivalence.of_sigma_eq hobj (fun d t => ?_) (isEquivalence_coneEvalStart P)
  have hv : (⟨idxMap φ ⟨0⟩, BotStages.push φ
      (BotStages.vertexStage (⟨0⟩ : Idx.{u} (op ⦋0⦌)) d)⟩ :
        Σ k : Idx.{u} (op ⦋n⦌), (BotStages (op ⦋n⦌) k).obj d) =
      ⟨firstIdx n, BotStages.vertexStage (firstIdx n) d⟩ :=
    BotStages.sigma_ext rfl (fun _ => rfl) fun _ => Set.image_singleton
  exact (((coneUniv P).leg_congr hσ rfl t).trans (((coneUniv P).leg_push φ (topSimplex (op ⦋n⦌))
    ⟨0⟩ (BotStages.vertexStage (⟨0⟩ : Idx.{u} (op ⦋0⦌)) d) t).trans
      ((coneUniv P).leg_congr rfl hv t))).symm

/-- Over a simplex cones are coCartesian sections. -/
theorem isEquivalence_coneSectionsOver_simplex {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ K) :
    IsEquivalence (coneSectionsOver p s) := by
  have hq := isCoCartesianFibration_catElementsProj p
  let v : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1))
  let θ : coneLim (pullDiagram p s) ⟶
      (sectionsFunctor (catElements.proj p)).obj (op (Over.mk s)) := coneSectionsOver p s
  refine IsEquivalence.of_comp_right (F := θ)
    (isEquivalence_sectionsEvalStart hq s) ?_
  have h : θ ≫ sectionsEvalStart (catElements.proj p) s =
      coneEval (pullDiagram p s) v ≫ elements.fibreInclusion CatObj.forget p (s.app _ v) := by
    refine (cancel_mono (fibre (catElements.proj p) (s.app _ v)).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (θ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_)
    refine (coneSectionsOver_eval p s v).trans ?_
    exact (congrArg (coneEval (pullDiagram p s) v ≫ ·) (inclusion_elementsPull p s v)).trans
      (Category.assoc _ _ _).symm
  rw [h]
  exact (isEquivalence_coneEval_first (pullDiagram p s)).comp (isEquivalence_fibreInclusion p _)

/-- Restriction of cones to the boundary of a simplex is an isofibration. -/
theorem isIsofibration_coneLimFunctor_boundary {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ K) :
    IsIsofibration ((coneLimFunctor p).map (boundaryOver s).op) := by
  have h : (coneLimFunctor p).map (boundaryOver s).op =
      coneRestrict p (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι s := by
    ext d c
    exact coneLim_ext fun e σ j d' v t =>
      coneLimMap_leg _ (uliftMap_comp_pullDiagram p (boundaryOver s)) c σ j v t
  exact h ▸ isIsofibration_coneRestrict p s _

/-- Cones are coCartesian sections over every simplicial set over the shape. -/
theorem isEquivalence_coneSectionsOver (A : Over K) :
    IsEquivalence (coneSectionsOver p A.hom) := by
  have hq := isCoCartesianFibration_catElementsProj p
  have := hq.1
  have : ∀ C, Quasicategory ((sectionsFunctor (catElements.proj p)).obj C) :=
    fun C => quasicategory_sectionsFunctor_obj C
  exact isEquivalence_app_of_simplices (coneSectionsNatTrans p)
    (isGluedOnSimplices_coneLimFunctor p) (isGluedOnSimplices_sectionsFunctor _)
    (fun n s => isIsofibration_coneLimFunctor_boundary p s)
    (fun n s => isIsofibration_sectionsFunctor_boundary hq s)
    (fun n s => isEquivalence_coneSectionsOver_simplex p s) A

/-- Restriction of cones along the identity is an isomorphism. -/
theorem isIso_coneLimMap_id {P P' : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
    (h : SSet.uliftFunctor.{u + 1, u}.map (𝟙 K) ≫ P = P') : IsIso (coneLimMap (𝟙 K) h) := by
  obtain rfl : P = P' := by rw [← h, CategoryTheory.Functor.map_id, Category.id_comp]
  have hid : coneLimMap (𝟙 K) h = 𝟙 (coneLim P) := by
    ext d c
    exact coneLim_ext fun e σ j d' v t => coneLimMap_leg _ h c σ j v t
  rw [hid]
  infer_instance

/-- The elements given by the cones over a diagram are those given by the cones over its pullback
along the identity. -/
theorem whiskerLeft_coneLimMap_elementsOfCones :
    K ◁ coneLimMap (𝟙 K) (rfl : _ = pullDiagram p (𝟙 K)) ≫ elementsOfCones p (𝟙 K) =
      coneElements p := by
  ext m ⟨σ, t⟩
  refine elements.Simplex.ext CatObj.forget p rfl ?_
  refine ElementCone.hext rfl fun j => CatObj.heq_of_sigma_eq rfl fun d v => ?_
  change (⟨_, (coneUniv (pullDiagram p (𝟙 K))).leg σ j.as (stageIncl v)
      ((coneLim (pullDiagram p (𝟙 K))).map (ElementCone.indexMap (startChain v)).op
        ((coneLimMap (𝟙 K) (rfl : _ = pullDiagram p (𝟙 K))).app m t))⟩ :
      Σ Y : CatObj.{u}, Y.carrier.obj d) = _
  rw [← NatTrans.naturality_apply (coneLimMap (𝟙 K) (rfl : _ = pullDiagram p (𝟙 K)))]
  exact coneUniv_leg_coneLimMap (𝟙 K) rfl σ j.as (stageIncl v) _

/-- **The infinity-category of cones over a diagram of infinity-categories is that of the
coCartesian sections of its elements.** -/
theorem isEquivalence_coneSections : IsEquivalence (coneSections p) := by
  have hb : coCartesianSections (catElements.proj p) (fst K (Δ[0] : SSet.{u}) ≫ 𝟙 K) =
      coCartesianSections (catElements.proj p) (fst K (Δ[0] : SSet.{u})) := by
    rw [Category.comp_id]
  let c := Subcomplex.homOfLE hb.le
  have : IsIso c := ⟨Subcomplex.homOfLE hb.ge, rfl, rfl⟩
  have := isIso_coneLimMap_id (rfl : _ = pullDiagram p (𝟙 K))
  have hr := isEquivalence_coneSectionsOver p (Over.mk (𝟙 K))
  have h : coneSections p =
      coneLimMap (𝟙 K) (rfl : _ = pullDiagram p (𝟙 K)) ≫ coneSectionsOver p (𝟙 K) ≫ c := by
    refine CatTransfer.sections_hom_ext ?_
    rw [coneSections_ι, Category.assoc, Category.assoc, Subcomplex.homOfLE_ι_assoc,
      coneSectionsOver_ι, ← MonoidalClosed.curry_natural_left,
      whiskerLeft_coneLimMap_elementsOfCones]
  rw [h]
  have : Quasicategory (coCartesianSections (catElements.proj p)
      (fst K (Δ[0] : SSet.{u}) ≫ 𝟙 K) : SSet.{u}) :=
    have := (isCoCartesianFibration_catElementsProj p).1
    quasicategory_coCartesianSections_point _ _
  exact (isEquivalence_of_isIso _).comp (hr.comp (isEquivalence_of_isIso c))

end InfinityCat.CatLimits
